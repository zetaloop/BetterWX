use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    ops::Range,
};

use iced_x86::{Code, Encoder, Instruction, OpKind, Register};
use niceasm::aarch64;
use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, arm64, functions, locate},
    instance,
    progress::Progress,
    xlog,
};

const INIT: &str = "mmui::LoginViewModel::Init()::(lambda)::operator()";
const BUTTON: &str = "mmui::LoginWindow::initActions()::(lambda)::operator()";
const REQUEST: &str = "kernel::service::LoginService::PushLoginURL";
const GET: &str = "GetAutoLoginInfo";
const VIEW: &str = "login_view_model.cc";
const SERVICE: &str = "login_service.cc";
const HANDLER: &str = "登录按钮处理函数";

pub const FEATURE: Feature = Feature {
    id: "login",
    name: "自动登录",
    description: "启动时自动点击登录按钮，为防止自动登录顶号，重复启动将唤起已有的窗口",
    modes: &[Mode::enabled(())],
    targets: &[
        Target {
            file: None,
            find,
            scan,
        },
        instance::TARGET,
    ],
};

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
    buttons: BTreeMap<u64, Range<u64>>,
    checked: BTreeSet<u64>,
    initialized: Option<BTreeMap<u64, Vec<u64>>>,
    handler: Option<BTreeMap<u64, Vec<u64>>>,
    done: bool,
}

fn names(image: &Image<'_>) -> Result<[&'static str; 3]> {
    match image.format() {
        BinaryFormat::Pe => Ok([INIT, BUTTON, REQUEST]),
        BinaryFormat::MachO => Ok(["Init", "OnAutoLoginButtonClick", "PushLoginURL"]),
        _ => Err("无法分析该映像的登录流程".into()),
    }
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let names = names(image)?;
    match image.format() {
        BinaryFormat::Pe => xlog::find(image, &names, progress),
        BinaryFormat::MachO => {
            let mut names = names.to_vec();
            names.extend([GET, VIEW, SERVICE]);
            xlog::methods(image, &names, progress)
        }
        _ => Err("无法分析该映像的登录流程".into()),
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: BTreeMap::new(),
        buttons: BTreeMap::new(),
        checked: BTreeSet::new(),
        initialized: None,
        handler: None,
        done: false,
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
        let [init, button, request] = names(image)?;
        for (key, name, source) in [(INIT, init, VIEW), (REQUEST, request, SERVICE)]
            .into_iter()
            .chain((image.format() == BinaryFormat::MachO).then_some((GET, GET, SERVICE)))
        {
            if functions(name, &self.symbols, references).contains_key(&function.start)
                && (image.format() != BinaryFormat::MachO
                    || functions(source, &self.symbols, references).contains_key(&function.start))
            {
                locate(&mut self.found, key, function, image, progress)?;
            }
        }
        if functions(button, &self.symbols, references).contains_key(&function.start) {
            match image.format() {
                BinaryFormat::Pe => {
                    for instruction in image.instructions(function)? {
                        if !matches!(instruction.code(), Code::Jmp_rel32_64 | Code::Jmp_rel8_64)
                            || function.contains(&instruction.near_branch_target())
                        {
                            continue;
                        }
                        let target = instruction.near_branch_target();
                        if let Entry::Vacant(entry) = self.buttons.entry(target)
                            && let Some(function) = image.function(target)?
                            && function.start == target
                        {
                            entry.insert(function);
                        }
                    }
                }
                BinaryFormat::MachO => {
                    self.buttons.insert(function.start, function.clone());
                }
                _ => return Err("无法分析该映像的登录流程".into()),
            }
        }
        if let Some(request) = self.found.get(REQUEST).cloned() {
            for function in self.buttons.values() {
                if self.checked.insert(function.start)
                    && image
                        .calls(function)?
                        .iter()
                        .any(|(_, target)| *target == request.start)
                    && locate(&mut self.found, HANDLER, function, image, progress)?
                {
                    self.handler = Some(methods(image, function)?);
                }
            }
        }
        if self.initialized.is_none()
            && let Some(init) = self.found.get(INIT)
            && (image.format() == BinaryFormat::Pe || self.found.contains_key(GET))
        {
            let callbacks = match image.format() {
                BinaryFormat::Pe => BTreeMap::from([(init.start, init.clone())]),
                BinaryFormat::MachO => callbacks(image, init, self.found[GET].start)?,
                _ => return Err("无法分析该映像的登录流程".into()),
            };
            let mut initialized: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
            for callback in callbacks.values() {
                progress.check()?;
                progress.activity("定位登录回调").finish(format!(
                    "账号信息初始化回调；RVA 0x{:08X}",
                    callback.start - image.base(),
                ));
                for (target, sites) in methods(image, callback)? {
                    if image.format() == BinaryFormat::Pe
                        || image
                            .function(target)?
                            .is_some_and(|function| function.start == target)
                    {
                        initialized.entry(target).or_default().extend(sites);
                    }
                }
            }
            self.initialized = Some(initialized);
        }
        if self.done {
            return Ok(Vec::new());
        }
        let (Some(initialized), Some(login)) = (&self.initialized, &self.handler) else {
            return Ok(Vec::new());
        };
        let found: Vec<_> = initialized
            .iter()
            .filter(|(target, _)| login.contains_key(target))
            .flat_map(|(target, sites)| sites.iter().map(|site| (*site, *target)))
            .collect();
        let [(site, _)] = found[..] else {
            return Err("无法唯一定位初始化完成后的界面通知".into());
        };
        let handler = &self.found[HANDLER];
        let step = progress.activity("准备补丁");
        // The login handler already publishes the new view state.
        let bytes = match image.architecture() {
            Architecture::X86_64 => {
                let instruction = Instruction::with_branch(Code::Call_rel32_64, handler.start)?;
                let mut encoder = Encoder::new(64);
                encoder.encode(&instruction, site)?;
                encoder.take_buffer()
            }
            Architecture::Aarch64 => aarch64::assemble(
                aarch64::Mnemonic::BL,
                &[aarch64::Operand::Address(handler.start)],
                site,
            )?
            .to_le_bytes()
            .to_vec(),
            _ => return Err("无法改写该架构的登录调用".into()),
        };
        step.finish(format!(
            "RVA 0x{:08X}；{} → {}",
            site - image.base(),
            image.assembly(image.data(site, bytes.len())?, site),
            image.assembly(&bytes, site),
        ));
        let offset = image.offset(site)?;
        self.done = true;
        Ok(vec![Edit {
            range: offset..offset + bytes.len(),
            bytes,
        }])
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        _references: &References,
        _progress: &Progress,
    ) -> Result<Vec<Mode>> {
        for name in [INIT, HANDLER, REQUEST]
            .into_iter()
            .chain((image.format() == BinaryFormat::MachO).then_some(GET))
        {
            if !self.found.contains_key(name) {
                let [init, _, request] = names(image)?;
                let name = match name {
                    INIT => init,
                    REQUEST => request,
                    name => name,
                };
                return Err(format!("无法唯一定位{name}").into());
            }
        }
        if !self.done {
            return Err("无法唯一定位登录界面初始化完成的通知".into());
        }
        Ok(vec![Mode::enabled(Vec::new())])
    }
}

pub fn callbacks(
    image: &Image<'_>,
    function: &Range<u64>,
    target: u64,
) -> Result<BTreeMap<u64, Range<u64>>> {
    let calls = image.calls(function)?;
    let found: Vec<_> = calls
        .iter()
        .enumerate()
        .filter(|(_, (_, callee))| *callee == target)
        .map(|(index, (address, _))| (index, *address))
        .collect();
    let [(index, start)] = found[..] else {
        return Err("无法唯一定位异步请求调用".into());
    };
    let end = calls
        .get(index + 1)
        .map_or(function.end, |(address, _)| *address);
    let pointers = image.pointers()?;
    let mut callbacks = BTreeMap::new();
    for address in image.addresses(&(start..end))? {
        let Some(&target) = pointers.get(&(address + 0x30)) else {
            continue;
        };
        if let Some(function) = image.function(target)?
            && function.start == target
        {
            callbacks.insert(target, function);
        }
    }
    Ok(callbacks)
}

pub fn methods(image: &Image<'_>, function: &Range<u64>) -> Result<BTreeMap<u64, Vec<u64>>> {
    let mut found: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    match image.architecture() {
        Architecture::X86_64 => {
            let (receiver, saved): (Register, &[Register]) = match image.format() {
                BinaryFormat::Pe => (
                    Register::RCX,
                    &[
                        Register::RBX,
                        Register::RBP,
                        Register::RSI,
                        Register::RDI,
                        Register::R12,
                        Register::R13,
                        Register::R14,
                        Register::R15,
                    ],
                ),
                BinaryFormat::MachO => (
                    Register::RDI,
                    &[
                        Register::RBX,
                        Register::RBP,
                        Register::R12,
                        Register::R13,
                        Register::R14,
                        Register::R15,
                    ],
                ),
                _ => return Err("无法分析该映像的登录调用".into()),
            };
            let body = image.instructions(function)?;
            for pair in body.windows(2) {
                if matches!(pair[0].code(), Code::Mov_r64_rm64 | Code::Mov_rm64_r64)
                    && pair[0].op0_register() == receiver
                    && pair[0].op1_kind() == OpKind::Register
                    && saved.contains(&pair[0].op1_register())
                    && pair[1].code() == Code::Call_rel32_64
                {
                    found
                        .entry(pair[1].near_branch_target())
                        .or_default()
                        .push(pair[1].ip());
                }
            }
        }
        Architecture::Aarch64 => {
            use arm64::Op;
            let body: Vec<_> = arm64::decoder(image, function)?.records().collect();
            for pair in body.array_windows() {
                if let [Ok(receiver), Ok(call)] = pair
                    && let Some(target) = call.call_target()
                    && receiver.mnemonic() == aarch64::Mnemonic::MOV
                    && receiver.register(0) == Some(aarch64::Register::X0)
                    && matches!(receiver.reg(1), Some(19..=29))
                {
                    found.entry(target).or_default().push(call.ip());
                }
            }
        }
        _ => return Err("无法分析该架构的登录调用".into()),
    }
    Ok(found)
}
