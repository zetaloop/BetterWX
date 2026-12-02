use std::{collections::BTreeMap, ops::Range};

use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions, locate},
    login,
    progress::Progress,
    xlog,
};

mod arm64;
mod x64;

const CLEAR: &str = "kernel::KernelPrivate::ClearAutoLoginInfo";
const GET: &str = "kernel::KernelPrivate::GetAutoLoginInfo";
const REQUEST: &str = "kernel::manager::LoginManager::PushLoginURL";
const INIT: &str = "mmui::LoginViewModel::Init()::(lambda)::operator()";
const CANCEL: &str = "mmui::LoginViewModel::OnCancelButtonClick";
const BACK: &str = "mmui::LoginViewModel::OnBackButtonClick";
const MENU: &str = "mmui::LoginViewModel::OnMenuLoginButtonClick";
const AUTO: &str = "OnAutoLoginButtonClick";
const DELAY: &str = "mmui::LoginViewModel::DelayCheckQrCode";
const FILE: &str = "login_service.cc";
const VIEW: &str = "login_view_model.cc";
const MANAGER: &str = "login_manager.cc";
const KERNEL: &str = "kernel.cc";
const FUNCTIONS: &[&str] = &[CLEAR, GET, REQUEST, INIT, CANCEL, BACK, MENU, AUTO, DELAY];
const SERVER_BUSY: i32 = -446;
const GET_SERVICE: &str = "kernel::service::LoginService::GetAutoLoginInfo";
const REQUEST_SERVICE: &str = "kernel::service::LoginService::PushLoginURL";
const WORKER: &str = "登录信息清理请求";

pub const FEATURE: Feature = Feature {
    id: "keep-login",
    name: "保留登录信息",
    description: "登录失败时不要清理登录信息，除非登录信息真的失效",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Functions {
    init: Range<u64>,
    callback: Range<u64>,
    request: Range<u64>,
    back: Range<u64>,
    get: u64,
    clear: u64,
    delay: u64,
    notify: u64,
}

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
    initialized: Option<(Range<u64>, u64)>,
    callback: Option<Range<u64>>,
    emitted: bool,
}

fn names(image: &Image<'_>) -> Result<Vec<(&'static str, Option<&'static str>)>> {
    match image.format() {
        BinaryFormat::Pe => Ok(FUNCTIONS.iter().map(|name| (*name, None)).collect()),
        BinaryFormat::MachO => Ok(vec![
            (INIT, Some(VIEW)),
            (GET, Some(KERNEL)),
            (CLEAR, Some(KERNEL)),
            (REQUEST, Some(MANAGER)),
            (AUTO, None),
            (CANCEL, Some(VIEW)),
            (BACK, Some(VIEW)),
            (DELAY, Some(VIEW)),
            (GET_SERVICE, Some(FILE)),
            (REQUEST_SERVICE, Some(FILE)),
        ]),
        _ => Err("无法分析该映像的登录信息".into()),
    }
}

fn symbol<'a>(image: &Image<'_>, name: &'a str) -> &'a str {
    if image.format() == BinaryFormat::MachO && name == INIT {
        "Init"
    } else {
        xlog::names(image, [name])[0]
    }
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    match image.format() {
        BinaryFormat::Pe => {
            let mut names = FUNCTIONS.to_vec();
            names.push(FILE);
            xlog::find(image, &names, progress)
        }
        BinaryFormat::MachO => {
            let mut names: Vec<_> = FUNCTIONS
                .iter()
                .filter(|name| **name != MENU)
                .map(|name| symbol(image, name))
                .collect();
            names.extend([FILE, VIEW, MANAGER, KERNEL]);
            xlog::methods(image, &names, progress)
        }
        _ => Err("无法分析该映像的登录信息".into()),
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: BTreeMap::new(),
        initialized: None,
        callback: None,
        emitted: false,
    })
}

impl Analysis for Scan {
    fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Edit>> {
        let mut edits = Vec::new();
        for (name, source) in names(image)? {
            if functions(symbol(image, name), &self.symbols, references)
                .contains_key(&function.start)
                && source.is_none_or(|source| {
                    functions(source, &self.symbols, references).contains_key(&function.start)
                })
                && locate(&mut self.found, name, function, image, progress)?
                && name == REQUEST
                && image.format() == BinaryFormat::Pe
            {
                edits.extend(x64::request(image, function, progress)?);
            }
        }
        match (image.format(), image.architecture()) {
            (BinaryFormat::Pe, Architecture::X86_64) => {
                if let Some(clear) = self.found.get(CLEAR) {
                    let sources = functions(FILE, &self.symbols, references);
                    for worker in references
                        .get(clear.start)
                        .into_iter()
                        .flatten()
                        .filter(|function| sources.contains_key(&function.start))
                    {
                        locate(&mut self.found, WORKER, worker, image, progress)?;
                    }
                }
                if !self.emitted
                    && let Some(worker) = self.found.get(WORKER)
                    && FUNCTIONS
                        .iter()
                        .filter(|name| **name != REQUEST)
                        .all(|name| self.found.contains_key(name))
                {
                    edits.extend(x64::pe(image, &self.found, worker, progress)?);
                    self.emitted = true;
                }
            }
            (BinaryFormat::MachO, architecture) => {
                if self.initialized.is_none()
                    && let (Some(init), Some(auto), Some(get_service)) = (
                        self.found.get(INIT),
                        self.found.get(AUTO),
                        self.found.get(GET_SERVICE),
                    )
                {
                    let methods = login::methods(image, auto)?;
                    let mut initialized = Vec::new();
                    for callback in login::callbacks(image, init, get_service.start)?.values() {
                        for target in login::methods(image, callback)?.keys() {
                            if methods.contains_key(target)
                                && image
                                    .function(*target)?
                                    .is_some_and(|function| function.start == *target)
                            {
                                initialized.push((callback.clone(), *target));
                            }
                        }
                    }
                    let [(init, notify)] = &initialized[..] else {
                        return Err("无法唯一定位账号信息初始化回调".into());
                    };
                    progress.activity("定位登录回调").finish(format!(
                        "账号信息初始化；RVA 0x{:08X}；界面通知 → 0x{:08X}",
                        init.start - image.base(),
                        notify - image.base(),
                    ));
                    self.initialized = Some((init.clone(), *notify));
                }
                if self.callback.is_none()
                    && let (Some(auto), Some(request), Some(cancel), Some(delay)) = (
                        self.found.get(AUTO),
                        self.found.get(REQUEST_SERVICE),
                        self.found.get(CANCEL),
                        self.found.get(DELAY),
                    )
                {
                    let mut callbacks = Vec::new();
                    for callback in login::callbacks(image, auto, request.start)?.values() {
                        let calls = image.calls(callback)?;
                        if [cancel, delay].iter().all(|function| {
                            calls.iter().any(|(_, target)| *target == function.start)
                        }) {
                            callbacks.push(callback.clone());
                        }
                    }
                    let [callback] = &callbacks[..] else {
                        return Err("无法唯一定位登录响应回调".into());
                    };
                    progress.activity("定位登录回调").finish(format!(
                        "登录响应回调；RVA 0x{:08X}",
                        callback.start - image.base(),
                    ));
                    self.callback = Some(callback.clone());
                }
                if !self.emitted
                    && let (Some((init, notify)), Some(callback)) =
                        (&self.initialized, &self.callback)
                    && [REQUEST, BACK, GET, CLEAR, DELAY]
                        .iter()
                        .all(|name| self.found.contains_key(name))
                {
                    let native = Functions {
                        init: init.clone(),
                        callback: callback.clone(),
                        request: self.found[REQUEST].clone(),
                        back: self.found[BACK].clone(),
                        get: self.found[GET].start,
                        clear: self.found[CLEAR].start,
                        delay: self.found[DELAY].start,
                        notify: *notify,
                    };
                    let step = progress.activity("准备登录信息补丁");
                    edits.extend(match architecture {
                        Architecture::X86_64 => x64::macho(image, &native)?,
                        Architecture::Aarch64 => arm64::prepare(image, &native)?,
                        _ => return Err("无法分析该架构的登录信息".into()),
                    });
                    step.finish(format!(
                        "登录响应回调；RVA 0x{:08X}",
                        native.callback.start - image.base()
                    ));
                    self.emitted = true;
                }
            }
            _ => return Err("无法分析该架构的登录信息".into()),
        }
        Ok(edits)
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        _references: &References,
        _progress: &Progress,
    ) -> Result<Vec<Mode>> {
        for (name, _) in names(image)? {
            if !self.found.contains_key(name) {
                let name = symbol(image, name);
                return Err(format!("无法唯一定位{name}").into());
            }
        }
        if !self.emitted {
            return Err("找不到登录信息恢复流程".into());
        }
        Ok(vec![Mode::enabled(Vec::new())])
    }
}
