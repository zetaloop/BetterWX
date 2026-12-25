use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::{aarch64, x86};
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
                    let bytes =
                        image.data(function.start, (function.end - function.start) as usize)?;
                    match image.architecture() {
                        Architecture::X86_64 => x64(bytes, function.start, &mut candidates)?,
                        Architecture::Aarch64 => arm64(bytes, function.start, &mut candidates)?,
                        _ => return Err("无法分析该架构的时间间隔判断".into()),
                    }
                }
                if candidates.len() != 1 {
                    return Err(format!("无法唯一定位{name}的时间间隔判断").into());
                }
                for (address, bytes) in candidates {
                    if !self.comparisons.insert(address) {
                        continue;
                    }
                    progress.activity("准备时间显示").finish(format!(
                        "RVA 0x{:08X}；{} → {}",
                        address - image.base(),
                        image.assembly(image.data(address, bytes.len())?, address),
                        image.assembly(&bytes, address),
                    ));
                    let offset = image.offset(address)?;
                    edits.push(Edit {
                        range: offset..offset + bytes.len(),
                        bytes,
                    });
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

fn x64(bytes: &[u8], start: u64, found: &mut BTreeMap<u64, Vec<u8>>) -> Result<()> {
    use x86::{Bitness::Bits64, Decoder, Mnemonic, Operand, RegisterClass};

    let body: Vec<_> = Decoder::new(Bits64, bytes, start).records().collect();
    for window in body.array_windows() {
        let [Ok(select), Ok(comparison), Ok(result)] = window else {
            continue;
        };
        let cmp = comparison.instruction();
        if cmp.mnemonic() != Mnemonic::CMP
            || cmp.operand(1) != Some(Operand::Immediate(301))
            || select.instruction().mnemonic() != Mnemonic::CMOVNBE
            || !matches!(
                result.instruction().mnemonic(),
                Mnemonic::SETNB | Mnemonic::JB
            )
        {
            continue;
        }
        let Some(reg) = cmp.register(0) else {
            continue;
        };
        if !matches!(reg.class(), RegisterClass::GPR32 | RegisterClass::GPR64)
            || select
                .instruction()
                .register(0)
                .map(|r| r.enclosing(Bits64))
                != Some(reg.enclosing(Bits64))
        {
            continue;
        }
        let mut comparison = comparison.clone();
        comparison.edit(|inst| inst.set_operand(1, 0u32.into()))?;
        found.insert(comparison.ip(), comparison.bytes().to_vec());
    }
    Ok(())
}

fn arm64(bytes: &[u8], start: u64, found: &mut BTreeMap<u64, Vec<u8>>) -> Result<()> {
    use aarch64::{Code, Condition, Decoder, Mnemonic, Operand, assemble};

    let body: Vec<_> = Decoder::new(bytes, start).records().collect();
    for window in body.array_windows() {
        let [Ok(select), Ok(comparison), Ok(result)] = window else {
            continue;
        };
        if select.instruction().code() != Code::CSEL_64_CONDSEL {
            continue;
        }
        let cmp = comparison.instruction().preferred();
        if cmp.mnemonic() != Mnemonic::CMP || cmp.operand(0) != select.instruction().operand(0) {
            continue;
        }
        let (show, hide) = match cmp.operand(1) {
            Some(Operand::Immediate(301)) => (Condition::Cs, Condition::Cc),
            Some(Operand::Immediate(300)) => (Condition::Hi, Condition::Ls),
            _ => continue,
        };
        let address = result.ip();
        let op = result.instruction().preferred();
        let word = match (op.mnemonic(), op.operand(0), op.operand(1)) {
            (Mnemonic::CSET, Some(reg), Some(Operand::Condition(c))) if c == show => {
                assemble(Mnemonic::MOV, &[reg, 1u32.into()], address)?
            }
            (Mnemonic::B, Some(Operand::Condition(c)), _) if c == hide => {
                assemble(Mnemonic::NOP, &[], address)?
            }
            (Mnemonic::B, Some(Operand::Condition(c)), Some(target)) if c == show => {
                assemble(Mnemonic::B, &[target], address)?
            }
            _ => continue,
        };
        found.insert(address, word.to_le_bytes().to_vec());
    }
    Ok(())
}
