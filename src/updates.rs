use std::{collections::BTreeMap, ops::Range};

use iced_x86::{Encoder, Mnemonic, OpKind, Register};
use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, argument, functions, locate},
    progress::Progress,
    xlog,
};

const KEY: &str = "update.data\0";
const START: &str = "-[XAppUpdateManager startUpdater]";
const AUTOMATIC: &str = "setAutomaticallyChecksForUpdates:";

pub const FEATURE: Feature = Feature {
    id: "no-updates",
    name: "不要更新",
    description: "不要下载安装更新",
    targets: &[
        Target {
            file: None,
            find,
            scan,
        },
        #[cfg(windows)]
        Target {
            file: Some("../Weixin.exe"),
            find: find_launcher,
            scan,
        },
    ],
};

fn targets(image: &Image<'_>) -> Result<&'static [(&'static str, Option<u32>)]> {
    match image.format() {
        BinaryFormat::Pe => Ok(&[
            // CheckUpdate returns 2 when no update is available.
            ("kernel::manager::UpdateManager::CheckUpdate", Some(2)),
            (
                "kernel::manager::UpdateManager::OnXPluginUpdateNotify",
                None,
            ),
            ("kernel::manager::UpdateManager::TryDownloadUpdate", None),
            ("kernel::manager::UpdateManager::LaunchUpdateExe", Some(0)),
            (
                "kernel::manager::UpdateManager::NeedShowRestartAlert",
                Some(0),
            ),
            ("kernel::manager::UpdateManager::NeedShowUpdateTip", Some(0)),
        ]),
        BinaryFormat::MachO => Ok(&[
            ("-[XAppUpdateManager checkForUpdates:]", None),
            (
                "-[XAppUpdateManager startBackgroundUpdatesCheck:]_block_invoke",
                None,
            ),
            (
                "-[XAppUpdateManager setAutomaticallyChecksForUpdatesIfNeeded:]",
                None,
            ),
            (
                "-[XAppUpdateManager updater:willInstallUpdateOnQuit:immediateInstallationBlock:]",
                Some(0),
            ),
            (
                "-[XAppUpdateManager quitAndInstallIfNeeded:extraInfo:]",
                Some(0),
            ),
            (
                "-[XAppUpdateManager setShouldShowTipsBannerIfChanged:]",
                None,
            ),
        ]),
        _ => Err("无法分析该映像的更新流程".into()),
    }
}

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let mut names: Vec<_> = targets(image)?.iter().map(|(name, _)| *name).collect();
    match image.format() {
        BinaryFormat::Pe => xlog::find(image, &names, progress),
        BinaryFormat::MachO => {
            names.extend([START, AUTOMATIC]);
            let mut symbols = xlog::literals(image, &names, progress)?;
            let addresses: Vec<_> = image
                .pointers()?
                .iter()
                .filter(|(_, target)| symbols[AUTOMATIC].contains(target))
                .map(|(address, _)| *address)
                .collect();
            symbols
                .get_mut(AUTOMATIC)
                .expect("selector")
                .extend(addresses);
            Ok(symbols)
        }
        _ => Err("无法分析该映像的更新流程".into()),
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: BTreeMap::new(),
    })
}

#[cfg(windows)]
fn find_launcher(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    Ok(Symbols::from([(
        KEY.to_owned(),
        image.find(KEY, KEY.as_bytes(), progress)?,
    )]))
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
        let launcher = self.symbols.contains_key(KEY);
        let targets = if launcher {
            &[(KEY, Some(0))][..]
        } else {
            targets(image)?
        };
        for &(name, value) in targets {
            if functions(name, &self.symbols, references).contains_key(&function.start)
                && locate(&mut self.found, name, function, image, progress)?
            {
                let step = progress.activity("准备更新补丁");
                let patch = image.return_value(function, value)?;
                step.finish(format!(
                    "{}；RVA 0x{:08X}；入口 → {}",
                    name.trim_end_matches('\0'),
                    function.start - image.base(),
                    image.assembly(&patch[0].bytes, function.start),
                ));
                edits.extend(patch);
            }
        }
        if !launcher
            && image.format() == BinaryFormat::MachO
            && functions(START, &self.symbols, references).contains_key(&function.start)
            && locate(&mut self.found, START, function, image, progress)?
        {
            let found = automatic(image, function, &self.symbols[AUTOMATIC])?;
            let [(address, bytes)] = &found[..] else {
                return Err("无法唯一定位自动更新开关".into());
            };
            let step = progress.activity("准备更新补丁");
            step.finish(format!(
                "自动检查更新；RVA 0x{:08X}；{} → {}",
                address - image.base(),
                image.assembly(image.data(*address, bytes.len())?, *address),
                image.assembly(bytes, *address),
            ));
            let offset = image.offset(*address)?;
            edits.push(Edit {
                range: offset..offset + bytes.len(),
                bytes: bytes.clone(),
            });
        }
        Ok(edits)
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        _references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let targets = if self.symbols.contains_key(KEY) {
            &[(KEY, Some(0))][..]
        } else {
            targets(image)?
        };
        for name in targets
            .iter()
            .map(|(name, _)| *name)
            .chain((image.format() == BinaryFormat::MachO).then_some(START))
        {
            if !self.found.contains_key(name) {
                return Err(format!("无法唯一定位 {}", name.trim_end_matches('\0')).into());
            }
        }
        progress
            .activity("准备更新补丁")
            .finish(format!("{} 个更新入口", targets.len()));
        Ok(vec![Mode::enabled(Vec::new())])
    }
}

fn automatic(
    image: &Image<'_>,
    function: &Range<u64>,
    selectors: &[u64],
) -> Result<Vec<(u64, Vec<u8>)>> {
    let mut found = Vec::new();
    match image.architecture() {
        Architecture::X86_64 => {
            let body = image.instructions(function)?;
            for (index, instruction) in body.iter().enumerate() {
                if instruction.mnemonic() != Mnemonic::Call {
                    continue;
                }
                let Ok(selector) = argument(&body, index, Register::RSI) else {
                    continue;
                };
                if selector.mnemonic() != Mnemonic::Mov
                    || !selector.is_ip_rel_memory_operand()
                    || !selectors.contains(&selector.ip_rel_memory_address())
                {
                    continue;
                }
                let mut value = argument(&body, index, Register::RDX)?;
                if value.mnemonic() != Mnemonic::Mov
                    || value.op1_kind() != OpKind::Immediate32
                    || value.immediate32() != 1
                {
                    continue;
                }
                value.set_immediate32(0);
                let mut encoder = Encoder::new(64);
                encoder.encode(&value, value.ip())?;
                let bytes = encoder.take_buffer();
                if bytes.len() != value.len() {
                    return Err("无法原位修改自动更新参数".into());
                }
                found.push((value.ip(), bytes));
            }
        }
        Architecture::Aarch64 => {
            use dynasmrt::{VecAssembler, aarch64::Aarch64Relocation, dynasm};
            use exarmo_aarch64::{
                BranchKind, Instruction, Mnemonic, Offset, Operand, Reg, Writeback,
            };
            let body: Vec<_> = image
                .data(function.start, (function.end - function.start) as usize)?
                .as_chunks::<4>()
                .0
                .iter()
                .map(|bytes| exarmo_aarch64::decode_word(u32::from_le_bytes(*bytes)).ok())
                .collect();
            for (index, window) in body.windows(4).enumerate() {
                let [
                    Some(page @ Instruction::AdrpOnlyPcreladdr { Xd, .. }),
                    Some(load),
                    Some(Instruction::MovMovz32Movewide { Wd, imm: 1 }),
                    Some(call),
                ] = window
                else {
                    continue;
                };
                if load.mnemonic() != Mnemonic::Ldr
                    || Wd.num() != 2
                    || call.branch().kind != BranchKind::DirectCall
                {
                    continue;
                }
                let operands = load.operands();
                if !matches!(operands.first(), Some(Operand::Reg(operand)) if matches!(operand.reg, Reg::X(reg) if reg.num() == 1))
                {
                    continue;
                }
                let Some(offset) = operands.iter().find_map(|operand| match operand {
                    Operand::Mem(memory)
                        if memory.base.num() == Xd.num() && memory.writeback == Writeback::None =>
                    {
                        match memory.offset {
                            Offset::Imm {
                                value,
                                mul_vl: false,
                            } => Some(value),
                            _ => None,
                        }
                    }
                    _ => None,
                }) else {
                    continue;
                };
                let address = function.start + index as u64 * 4;
                let target = page
                    .operands()
                    .iter()
                    .find_map(|operand| match operand {
                        Operand::Label { offset, pc } => Some(pc.target(address, *offset, 64)),
                        _ => None,
                    })
                    .ok_or("找不到自动更新参数地址")?
                    .wrapping_add_signed(offset);
                if !selectors.contains(&target) {
                    continue;
                }
                let address = address + 8;
                let mut code = VecAssembler::<Aarch64Relocation>::new(usize::try_from(address)?);
                dynasm!(code; .arch aarch64; mov w2, 0);
                found.push((address, code.finalize()?));
            }
        }
        _ => return Err("无法分析该架构的更新参数".into()),
    }
    Ok(found)
}
