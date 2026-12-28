use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions, objc},
    progress::Progress,
    xlog,
};

mod arm64;
mod x64;

const FILTER: &str = "virtual mmui::WeChatNativeEventFilter::nativeEventFilter";
const CHECK: &str = "kernel::service::CheckCallbackWin";
const EVENT: &str = "_CGEventGetIntegerValueField";
const TASK: &str = "_task_info";
const SESSION: &str = "GetSystemMetrics";
const WINDOW: &str = "SetWindowDisplayAffinity";
const SHARING: &str = "setSharingType:";
const SEND: &str = "_objc_msgSend";
const PROTECTION: &str = "anti_scrn_rcd_win";
const RECOVER: &str = "recover_scrn_rcd";

pub const FEATURE: Feature = Feature {
    id: "remote",
    name: "兼容外部工具",
    description: "缓解模拟输入、无障碍、Agent、远控兼容性",
    modes: &[Mode::enabled(())],
    targets: &[
        Target {
            file: None,
            find,
            scan,
        },
        #[cfg(windows)]
        Target {
            file: Some("wcprobe.dll"),
            find: crate::probe::find,
            scan: crate::probe::scan,
        },
    ],
};

struct Scan {
    symbols: Symbols,
}

fn checks(image: &Image<'_>) -> [&'static str; 2] {
    match image.format() {
        BinaryFormat::MachO => [EVENT, TASK],
        _ => [FILTER, CHECK],
    }
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let names = checks(image);
    let mut symbols = match image.format() {
        BinaryFormat::MachO => {
            let mut imports = image.imports()?;
            imports.retain(|name, _| names.contains(&name.as_str()) || name == SEND);
            let selectors = objc::selectors(image, image.chained_pointers()?, SHARING)?;
            let addresses = if image.architecture() == Architecture::Aarch64 {
                let (base, code) = image.section("__objc_stubs")?;
                let stubs =
                    crate::image::arm64::instructions(image, &(base..base + code.len() as u64))?;
                selectors
                    .iter()
                    .copied()
                    .chain(
                        stubs
                            .windows(2)
                            .filter(|pair| {
                                objc::arm_pointer(pair, 1)
                                    .is_some_and(|slot| selectors.contains(&slot))
                            })
                            .map(|pair| pair[0].ip()),
                    )
                    .collect()
            } else {
                selectors
            };
            imports.insert(SHARING.to_owned(), addresses);
            imports
        }
        _ => {
            let mut symbols =
                xlog::find(image, &[FILTER, "wechat_application.cc", CHECK], progress)?;
            let mut imports = image.imports()?;
            for name in [SESSION, WINDOW] {
                symbols.insert(
                    name.to_owned(),
                    imports
                        .remove(name)
                        .ok_or_else(|| format!("找不到系统接口：{name}"))?,
                );
            }
            symbols
        }
    };
    symbols.extend(image.find_many(
        [PROTECTION, RECOVER].map(|name| (name, format!("{name}\0").into_bytes())),
        progress,
    )?);
    Ok(symbols)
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
        let mut edits = Vec::new();
        for name in checks(image) {
            let candidates = functions(name, &self.symbols, references);
            match name {
                FILTER => edits.extend(x64::input(image, &candidates, progress)?),
                CHECK => edits.extend(x64::capture(image, &candidates, references, progress)?),
                _ => {
                    let targets = self
                        .symbols
                        .get(name)
                        .ok_or_else(|| format!("找不到探针接口：{name}"))?;
                    let mut found = BTreeMap::new();
                    for function in candidates.values() {
                        progress.check()?;
                        let changes = match image.architecture() {
                            Architecture::Aarch64 => arm64::detect(image, function, targets, name)?,
                            _ => x64::detect(image, function, targets, name)?,
                        };
                        if !changes.is_empty() {
                            found.insert(function.start, changes);
                        }
                    }
                    let label = if name == EVENT {
                        "输入来源检测"
                    } else {
                        "任务访问检测"
                    };
                    let [(address, changes)] = &found.into_iter().collect::<Vec<_>>()[..] else {
                        return Err(format!("无法唯一定位{label}").into());
                    };
                    let step = progress.activity("准备补丁");
                    edits.extend(changes.iter().cloned());
                    step.finish(format!("{label}；RVA 0x{:08X}", address - image.base()));
                }
            }
        }
        if image.format() == BinaryFormat::Pe {
            edits.extend(x64::session(image, &self.symbols, references, progress)?);
            edits.extend(x64::window(image, &self.symbols, references, progress)?);
        } else if image.architecture() == Architecture::Aarch64 {
            edits.extend(arm64::window(image, &self.symbols, references, progress)?);
        } else {
            edits.extend(x64::sharing(image, &self.symbols, references, progress)?);
        }
        edits.extend(policy(image, &self.symbols, references)?);
        if image.format() == BinaryFormat::MachO {
            let mut candidates = BTreeMap::new();
            for report in functions(RECOVER, &self.symbols, references).values() {
                for caller in references.get(report.start).into_iter().flatten() {
                    candidates.insert(caller.start, caller.clone());
                }
            }
            edits.extend(if image.architecture() == Architecture::Aarch64 {
                arm64::capture(image, &candidates)?
            } else {
                x64::aggregate(image, &candidates)?
            });
        }
        Ok(vec![Mode::enabled(edits)])
    }
}

fn flags(image: &Image<'_>, function: &Range<u64>) -> Result<BTreeSet<u64>> {
    use crate::image::{arm64, x64};
    let mut found = BTreeSet::new();
    if image.architecture() == Architecture::Aarch64 {
        use arm64::Op;
        use niceasm::aarch64::{Mnemonic, Offset, Operand, Record, Writeback};
        fn pointer(body: &[Record], index: usize, register: u8) -> Option<u64> {
            let index = arm64::argument(body, index, register).ok()?;
            let op = body[index];
            if op.mnemonic() == Mnemonic::ADRP {
                op.label()
            } else {
                let slot = op.adjustment()?;
                pointer(body, index, slot.base)?.checked_add_signed(slot.offset)
            }
        }
        let body = arm64::instructions(image, function)?;
        for (index, op) in body.iter().enumerate() {
            if op.mnemonic() == Mnemonic::LDRB
                && let Some(Operand::Memory(mem)) = op.instruction().operand(1)
                && let Some(address) = pointer(&body, index, mem.base.register.number())
                && let Offset::Immediate(offset) = mem.offset
            {
                found.insert(
                    address.wrapping_add_signed(if mem.writeback == Writeback::Post {
                        0
                    } else {
                        offset.signed()
                    }),
                );
            }
        }
    } else {
        use x64::Op;
        for op in x64::instructions(image, function)? {
            if op.memory().is_some_and(|m| m.size == 1)
                && let Some(address) = op.instruction().ip_relative_memory_address()
            {
                found.insert(address);
            }
        }
    }
    Ok(found)
}

fn policy(image: &Image<'_>, symbols: &Symbols, references: &References) -> Result<Vec<Edit>> {
    let mut candidates = BTreeMap::new();
    for caller in functions(PROTECTION, symbols, references).values() {
        for (_, address) in image.calls(caller)? {
            if let Some(function) = image.function(address)? {
                let fields = flags(image, &function)?;
                if let Some(&first) = fields.first()
                    && fields == BTreeSet::from([first, first + 3])
                {
                    candidates.insert(function.start, (function, first));
                }
            }
        }
    }
    let [(screen, state)] = candidates.values().collect::<Vec<_>>()[..] else {
        return Err("无法唯一定位屏幕保护状态".into());
    };
    let audio = references
        .get(state + 1)
        .into_iter()
        .flatten()
        .filter_map(|f| match flags(image, f) {
            Ok(fields) if fields == BTreeSet::from([state + 1, state + 4]) => Some(Ok(f)),
            Ok(_) => None,
            Err(error) => Some(Err(error)),
        })
        .collect::<Result<Vec<_>>>()?;
    let [audio] = audio[..] else {
        return Err("无法唯一定位音频保护状态".into());
    };
    let changes = references
        .get(state + 3)
        .into_iter()
        .flatten()
        .filter_map(|f| match flags(image, f) {
            Ok(fields) if fields == BTreeSet::from([state + 3]) => Some(Ok(f)),
            Ok(_) => None,
            Err(error) => Some(Err(error)),
        })
        .collect::<Result<Vec<_>>>()?;
    let [change] = changes[..] else {
        return Err("无法唯一定位保护状态通知".into());
    };
    let mut edits = [screen, audio]
        .into_iter()
        .map(|function| {
            let offset = image.offset(function.start)?;
            let bytes = if image.architecture() == Architecture::Aarch64 {
                [0x52800000u32, 0xd65f03c0]
                    .into_iter()
                    .flat_map(u32::to_le_bytes)
                    .collect()
            } else {
                vec![0x31, 0xc0, 0xc3]
            };
            Ok(Edit {
                range: offset..offset + bytes.len(),
                bytes,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let offset = image.offset(change.start)?;
    let bytes = if image.architecture() == Architecture::Aarch64 {
        0xd65f03c0u32.to_le_bytes().to_vec()
    } else {
        vec![0xc3]
    };
    edits.push(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    });
    Ok(edits)
}
