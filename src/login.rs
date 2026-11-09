use std::{
    collections::{BTreeMap, btree_map::Entry},
    ops::Range,
};

use dynasmrt::{DynasmLabelApi, VecAssembler, aarch64::Aarch64Relocation, dynasm};
use iced_x86::{Code, Encoder, Instruction, OpKind, Register};
use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions},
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

pub const FEATURE: Feature = Feature {
    id: "login",
    name: "自动登录",
    description: "启动时自动点击登录按钮，为防止自动登录顶号，重复启动将唤起已有的窗口",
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
            xlog::literals(image, &names, progress)
        }
        _ => Err("无法分析该映像的登录流程".into()),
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
        let [init, button, request] = names(image)?;
        let named = |name: &str, source: &str| -> Result<Range<u64>> {
            let sources = (image.format() == BinaryFormat::MachO)
                .then(|| functions(source, &self.symbols, references));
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
        let init = named(init, VIEW)?;
        let request = named(request, SERVICE)?;
        let buttons = functions(button, &self.symbols, references);
        let candidates = match image.format() {
            BinaryFormat::Pe => {
                let mut handlers = BTreeMap::new();
                for function in buttons.values() {
                    for instruction in image.instructions(function)? {
                        if !matches!(instruction.code(), Code::Jmp_rel32_64 | Code::Jmp_rel8_64)
                            || function.contains(&instruction.near_branch_target())
                        {
                            continue;
                        }
                        let target = instruction.near_branch_target();
                        if let Entry::Vacant(entry) = handlers.entry(target)
                            && let Some(function) = image.function(target)?
                            && function.start == target
                        {
                            entry.insert(function);
                        }
                    }
                }
                handlers
            }
            BinaryFormat::MachO => buttons.into_owned(),
            _ => return Err("无法分析该映像的登录流程".into()),
        };
        let mut found = Vec::new();
        for function in candidates.into_values() {
            if image
                .calls(&function)?
                .iter()
                .any(|(_, target)| *target == request.start)
            {
                found.push(function);
            }
        }
        let [handler] = &found[..] else {
            return Err("无法唯一定位登录按钮处理函数".into());
        };
        let callbacks = match image.format() {
            BinaryFormat::Pe => BTreeMap::from([(init.start, init)]),
            BinaryFormat::MachO => {
                let get = named(GET, SERVICE)?;
                let calls = image.calls(&init)?;
                let found: Vec<_> = calls
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, target))| *target == get.start)
                    .map(|(index, (address, _))| (index, *address))
                    .collect();
                let [(index, start)] = found[..] else {
                    return Err("无法唯一定位账号信息读取调用".into());
                };
                let end = calls
                    .get(index + 1)
                    .map_or(init.end, |(address, _)| *address);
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
                callbacks
            }
            _ => return Err("无法分析该映像的登录流程".into()),
        };
        let login = methods(image, handler)?;
        let mut found = Vec::new();
        for callback in callbacks.values() {
            progress.check()?;
            for (target, sites) in methods(image, callback)? {
                if login.contains_key(&target)
                    && (image.format() == BinaryFormat::Pe
                        || image
                            .function(target)?
                            .is_some_and(|function| function.start == target))
                {
                    found.extend(sites.into_iter().map(|site| (site, target)));
                }
            }
        }
        let [(site, _)] = found[..] else {
            return Err("无法唯一定位初始化完成后的界面通知".into());
        };
        let step = progress.activity("准备补丁");
        // The login handler already publishes the new view state.
        let bytes = match image.architecture() {
            Architecture::X86_64 => {
                let instruction = Instruction::with_branch(Code::Call_rel32_64, handler.start)?;
                let mut encoder = Encoder::new(64);
                encoder.encode(&instruction, site)?;
                encoder.take_buffer()
            }
            Architecture::Aarch64 => {
                let mut code = VecAssembler::<Aarch64Relocation>::new(usize::try_from(site)?);
                dynasm!(code; .arch aarch64; bl extern handler.start as usize);
                code.finalize()?
            }
            _ => return Err("无法改写该架构的登录调用".into()),
        };
        step.finish(format!(
            "RVA 0x{:08X}；{} → {}",
            site - image.base(),
            image.assembly(image.data(site, bytes.len())?, site),
            image.assembly(&bytes, site),
        ));
        let offset = image.offset(site)?;
        Ok(vec![Mode::enabled(vec![Edit {
            range: offset..offset + bytes.len(),
            bytes,
        }])])
    }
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
            for (site, target) in image.calls(function)? {
                if site == function.start {
                    continue;
                }
                if let Ok(exarmo_aarch64::Instruction::MovOrr64LogShift { Xd, Xm }) =
                    exarmo_aarch64::decode_bytes(image.data(site - 4, 4)?)
                    && Xd.num() == 0
                    && (19..=29).contains(&Xm.num())
                {
                    found.entry(target).or_default().push(site);
                }
            }
        }
        _ => return Err("无法分析该架构的登录调用".into()),
    }
    Ok(found)
}
