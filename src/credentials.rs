use std::{collections::BTreeMap, ops::Range};

use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions},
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

pub const FEATURE: Feature = Feature {
    id: "keep-login",
    name: "保留登录信息",
    description: "登录失败时不要清理登录信息，除非登录信息真的失效",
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
            xlog::literals(image, &names, progress)
        }
        _ => Err("无法分析该映像的登录信息".into()),
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan { symbols })
}

impl Analysis for Scan {
    fn visit(
        &mut self,
        _image: &Image<'_>,
        _function: &Range<u64>,
        _references: &References,
        _progress: &Progress,
    ) -> Result<Vec<Edit>> {
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let named = |name: &str, source: Option<&str>| -> Result<Range<u64>> {
            let name = symbol(image, name);
            let sources = source.map(|source| functions(source, &self.symbols, references));
            let found: Vec<_> = functions(name, &self.symbols, references)
                .values()
                .filter(|function| {
                    sources
                        .as_ref()
                        .is_none_or(|sources| sources.contains_key(&function.start))
                })
                .cloned()
                .collect();
            let [function] = &found[..] else {
                return Err(format!("无法唯一定位{name}").into());
            };
            Ok(function.clone())
        };
        let names: Vec<_> = match image.format() {
            BinaryFormat::Pe => FUNCTIONS.iter().map(|name| (*name, None)).collect(),
            BinaryFormat::MachO => vec![
                (INIT, Some(VIEW)),
                (GET, Some(KERNEL)),
                (CLEAR, Some(KERNEL)),
                (REQUEST, Some(MANAGER)),
                (AUTO, None),
                (CANCEL, Some(VIEW)),
                (BACK, Some(VIEW)),
                (DELAY, Some(VIEW)),
            ],
            _ => return Err("无法分析该映像的登录信息".into()),
        };
        let mut found = BTreeMap::new();
        for (name, source) in names {
            found.insert(name, named(name, source)?);
        }
        let edits = match (image.format(), image.architecture()) {
            (BinaryFormat::Pe, Architecture::X86_64) => {
                let sources = functions(FILE, &self.symbols, references);
                let callers: Vec<_> = references
                    .get(found[CLEAR].start)
                    .into_iter()
                    .flatten()
                    .filter(|function| sources.contains_key(&function.start))
                    .collect();
                let [worker] = callers[..] else {
                    return Err("无法唯一定位登录信息清理请求".into());
                };
                x64::pe(image, &found, worker, progress)?
            }
            (BinaryFormat::MachO, architecture) => {
                let get_service = named(GET, Some(FILE))?;
                let request_service = named(REQUEST, Some(FILE))?;
                let methods = login::methods(image, &found[AUTO])?;
                let mut initialized = Vec::new();
                for callback in login::callbacks(image, &found[INIT], get_service.start)?.values() {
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
                let mut callbacks = Vec::new();
                for callback in
                    login::callbacks(image, &found[AUTO], request_service.start)?.values()
                {
                    let calls = image.calls(callback)?;
                    if [CANCEL, DELAY]
                        .iter()
                        .all(|name| calls.iter().any(|(_, target)| *target == found[name].start))
                    {
                        callbacks.push(callback.clone());
                    }
                }
                let [callback] = &callbacks[..] else {
                    return Err("无法唯一定位登录响应回调".into());
                };
                let native = Functions {
                    init: init.clone(),
                    callback: callback.clone(),
                    request: found[REQUEST].clone(),
                    back: found[BACK].clone(),
                    get: found[GET].start,
                    clear: found[CLEAR].start,
                    delay: found[DELAY].start,
                    notify: *notify,
                };
                let step = progress.activity("准备登录信息补丁");
                let edits = match architecture {
                    Architecture::X86_64 => x64::macho(image, &native)?,
                    Architecture::Aarch64 => arm64::prepare(image, &native)?,
                    _ => return Err("无法分析该架构的登录信息".into()),
                };
                step.finish(format!(
                    "登录响应回调；RVA 0x{:08X}",
                    native.callback.start - image.base()
                ));
                edits
            }
            _ => return Err("无法分析该架构的登录信息".into()),
        };
        Ok(vec![Mode::enabled(edits)])
    }
}
