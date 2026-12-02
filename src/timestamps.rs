use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use iced_x86::{Encoder, Mnemonic, OpKind};
use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions},
    progress::Progress,
    xlog,
};

const SOURCE: &str = "chat_message_viewmodel.cc";

const FUNCTIONS: &[&str] = &[
    "mmui::ChatMessageViewModel::OnMessageLoaded",
    "mmui::ChatMessageViewModel::OnOlderPageMessageLoaded",
    "mmui::ChatMessageViewModel::OnNewerPageMessageLoaded",
    "mmui::ChatMessageViewModel::AddNormalMessage",
    "mmui::ChatMessageViewModel::TryAddFriendMessage",
];

pub const FEATURE: Feature = Feature {
    id: "timestamps",
    name: "逐条显示时间",
    description: "每条消息都显示时间",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Scan {
    symbols: Symbols,
    roots: BTreeMap<String, Range<u64>>,
    comparisons: BTreeSet<u64>,
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    if image.format() == BinaryFormat::MachO {
        let mut names: Vec<_> = FUNCTIONS
            .iter()
            .map(|name| name.rsplit("::").next().expect("function name"))
            .collect();
        names.push(SOURCE);
        xlog::methods(image, &names, progress)
    } else {
        xlog::find(image, FUNCTIONS, progress)
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        roots: BTreeMap::new(),
        comparisons: BTreeSet::new(),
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
        if self.symbols.contains_key(SOURCE)
            && !functions(SOURCE, &self.symbols, references).contains_key(&function.start)
        {
            return Ok(Vec::new());
        }
        let mut edits = Vec::new();
        for name in self.symbols.keys().filter(|name| name.as_str() != SOURCE) {
            if functions(name, &self.symbols, references).contains_key(&function.start) {
                if let Some(found) = self.roots.get(name) {
                    if found != function {
                        return Err(format!("无法唯一定位{name}").into());
                    }
                    continue;
                }
                self.roots.insert(name.clone(), function.clone());
                progress.activity("定位函数").finish(format!(
                    "{name}；RVA 0x{:08X}",
                    function.start - image.base(),
                ));
                let mut targets: BTreeSet<_> = image
                    .calls(function)?
                    .into_iter()
                    .map(|(_, target)| target)
                    .collect();
                targets.insert(function.start);
                let mut candidates = BTreeMap::new();
                for target in targets {
                    progress.check()?;
                    let Some(function) = image.function(target)? else {
                        continue;
                    };
                    candidates.extend(match image.architecture() {
                        Architecture::X86_64 => x64(image, &function)?,
                        Architecture::Aarch64 => arm64(image, &function)?,
                        _ => return Err("无法分析该架构的时间间隔判断".into()),
                    });
                }
                if candidates.len() != 1 {
                    return Err(format!("无法唯一定位{name}的时间间隔判断").into());
                }
                for (address, edit) in candidates {
                    if !self.comparisons.insert(address) {
                        continue;
                    }
                    progress.activity("准备时间显示").finish(format!(
                        "RVA 0x{:08X}；{} → {}",
                        address - image.base(),
                        image.assembly(image.data(address, edit.bytes.len())?, address),
                        image.assembly(&edit.bytes, address),
                    ));
                    edits.push(edit);
                }
            }
        }
        Ok(edits)
    }

    fn finish(
        self: Box<Self>,
        _image: &Image<'_>,
        _references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        for name in self.symbols.keys().filter(|name| name.as_str() != SOURCE) {
            if !self.roots.contains_key(name.as_str()) {
                return Err(format!("无法唯一定位{name}").into());
            }
        }
        progress.activity("准备时间显示").finish(format!(
            "{} 处时间间隔判断；301 秒 → 0 秒",
            self.comparisons.len(),
        ));
        Ok(vec![Mode::enabled(Vec::new())])
    }
}

fn x64(image: &Image<'_>, function: &Range<u64>) -> Result<BTreeMap<u64, Edit>> {
    let mut found = BTreeMap::new();
    let body = image.instructions(function)?;
    for window in body.windows(3) {
        let original = window[1];
        if window[0].mnemonic() != Mnemonic::Cmova
            || original.mnemonic() != Mnemonic::Cmp
            || original.op0_kind() != OpKind::Register
            || !matches!(
                original.op1_kind(),
                OpKind::Immediate32 | OpKind::Immediate32to64
            )
            || original.immediate32() != 301
            || window[0].op0_register().full_register() != original.op0_register().full_register()
            || !matches!(window[2].mnemonic(), Mnemonic::Setae | Mnemonic::Jb)
        {
            continue;
        }
        let mut comparison = original;
        comparison.set_immediate32(0);
        let mut encoder = Encoder::new(64);
        encoder.encode(&comparison, original.ip())?;
        let bytes = encoder.take_buffer();
        if bytes.len() != original.len() {
            return Err("无法原位替换时间间隔判断".into());
        }
        let offset = image.offset(original.ip())?;
        found.insert(
            original.ip(),
            Edit {
                range: offset..offset + bytes.len(),
                bytes,
            },
        );
    }
    Ok(found)
}

fn arm64(image: &Image<'_>, function: &Range<u64>) -> Result<BTreeMap<u64, Edit>> {
    use dynasmrt::{DynasmApi, DynasmLabelApi, VecAssembler, aarch64::Aarch64Relocation, dynasm};
    use exarmo_aarch64::{Cond, Instruction, Operand, Shift_Lsl0_Lsl12};

    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let body: Vec<_> = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|bytes| exarmo_aarch64::decode_word(u32::from_le_bytes(*bytes)).ok())
        .collect();
    let mut found = BTreeMap::new();
    for (index, window) in body.windows(3).enumerate() {
        let [
            Some(Instruction::Csel64Condsel { Xd, .. }),
            Some(Instruction::CmpSubs64sAddsubImm {
                Xn,
                imm,
                shift: Shift_Lsl0_Lsl12::Lsl0,
            }),
            Some(result),
        ] = window
        else {
            continue;
        };
        if Xd.num() != Xn.num() {
            continue;
        }
        let operands = result.operands();
        let Some(condition) = operands.iter().find_map(|operand| match operand {
            Operand::Cond(condition) => Some(*condition),
            _ => None,
        }) else {
            continue;
        };
        let shows = matches!((*imm, condition), (301, Cond::Cs) | (300, Cond::Hi));
        let hides = matches!((*imm, condition), (301, Cond::Cc) | (300, Cond::Ls));
        let address = function.start + (index as u64 + 2) * 4;
        let mut code = VecAssembler::<Aarch64Relocation>::new(usize::try_from(address)?);
        match result {
            #[allow(clippy::useless_conversion)]
            Instruction::CsetCsinc32Condsel { Wd, .. } if shows => {
                dynasm!(code; .arch aarch64; mov W(Wd.num()), 1);
            }
            #[allow(clippy::useless_conversion)]
            Instruction::CsetCsinc64Condsel { Xd, .. } if shows => {
                dynasm!(code; .arch aarch64; mov X(Xd.num()), 1);
            }
            Instruction::BOnlyCondbranch { .. } if hides => {
                dynasm!(code; .arch aarch64; nop);
            }
            Instruction::BOnlyCondbranch { .. } if shows => {
                let target = operands
                    .iter()
                    .find_map(|operand| match operand {
                        Operand::Label { offset, pc } => Some(pc.target(address, *offset, 64)),
                        _ => None,
                    })
                    .ok_or("找不到条件跳转目标")?;
                dynasm!(code; .arch aarch64; b extern target as usize);
            }
            _ => continue,
        }
        let bytes = code.finalize()?;
        let offset = image.offset(address)?;
        found.insert(
            address,
            Edit {
                range: offset..offset + bytes.len(),
                bytes,
            },
        );
    }
    Ok(found)
}
