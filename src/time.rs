use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use crate::image::arm64::Op;
use niceasm::aarch64::{self, Mnemonic as Arm, Operand, Register as Reg};
use niceasm::x86::{self, Bitness::Bits64, Code, Mnemonic, Record, Register};
use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, arm64, functions, locate, x64},
    progress::{Progress, Step},
    xlog,
};

const VIEW: &str = "mmui::ChatTimeItemView::RefershTimeLabel";
const MODEL: &str = "virtual mmui::ChatTimeItemView::OnViewModelChanged";
const SOURCE: &str = "chat_time_item_view.cc";
const SHORT: &str = "hh:mm";
const SPACE: &str = " hh:mm";
const SECONDS: &str = " hh:mm:ss";

const MODES: &[Mode<()>] = &[
    Mode {
        id: "seconds",
        name: "精确到秒",
        edits: (),
    },
    Mode {
        id: "full",
        name: "完整时间",
        edits: (),
    },
];

pub const FEATURE: Feature = Feature {
    id: "time-format",
    name: "时间格式",
    description: "可以精确到秒，也可以始终显示完整的日期时间",
    modes: MODES,
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let [view, model] = xlog::names(image, [VIEW, MODEL]);
    let mut symbols = match image.format() {
        BinaryFormat::Pe => xlog::find(image, &[view, model], progress)?,
        BinaryFormat::MachO => {
            image.query(&[SHORT, SPACE]);
            xlog::methods(image, &[view, SOURCE], progress)?
        }
        _ => return Err("无法分析该映像的时间格式".into()),
    };
    symbols.extend(image.find_many(
        [SHORT, SPACE, SECONDS].map(|text| (text, format!("{text}\0").into_bytes())),
        progress,
    )?);
    Ok(symbols)
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: BTreeMap::new(),
    })
}

fn edit(image: &Image<'_>, address: u64, bytes: Vec<u8>, step: &Step) -> Result<Edit> {
    let original = image.data(address, bytes.len())?;
    if original != bytes {
        step.record(format!(
            "RVA 0x{:08X}；{} → {}",
            address - image.base(),
            image.assembly(original, address),
            image.assembly(&bytes, address),
        ));
    }
    let offset = image.offset(address)?;
    Ok(Edit {
        range: offset..offset + bytes.len(),
        bytes,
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
        let [view] = xlog::names(image, [VIEW]);
        if functions(view, &self.symbols, references).contains_key(&function.start)
            && (image.format() != BinaryFormat::MachO
                || functions(SOURCE, &self.symbols, references).contains_key(&function.start))
        {
            locate(&mut self.found, VIEW, function, image, progress)?;
        }
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let view = self.found.get(VIEW).ok_or("无法唯一定位聊天时间显示函数")?;
        let short = functions(SHORT, &self.symbols, references);
        let calls = image.calls(view)?;
        let found: Vec<_> = calls
            .iter()
            .copied()
            .filter(|(_, target)| short.contains_key(target))
            .collect();
        let [(site, short)] = found[..] else {
            return Err("无法唯一定位原样式时间格式调用".into());
        };
        let found: Vec<_> = match image.format() {
            BinaryFormat::Pe => {
                let body = x64::instructions(image, view)?;
                let (index, _) = x64::calls(&body)
                    .find(|(_, target)| *target == short)
                    .ok_or("找不到时间格式调用")?;
                let output = x64::argument(&body, index, Register::RCX)?.instruction();
                if output.mnemonic() != Mnemonic::LEA
                    || !matches!(
                        output.operand(1),
                        Some(x86::Operand::Memory(x86::Memory {
                            base: Register::RBP | Register::RSP,
                            ..
                        }))
                    )
                {
                    return Err("无法识别时间格式输出位置".into());
                }
                let timestamp = x64::argument(&body, index, Register::RDX)?.instruction();
                x64::calls(&body)
                    .filter(|(_, target)| *target != short)
                    .filter(|(index, _)| {
                        x64::argument(&body, *index, Register::RCX)
                            .is_ok_and(|argument| argument.instruction() == output)
                            && x64::argument(&body, *index, Register::RDX)
                                .is_ok_and(|argument| argument.instruction() == timestamp)
                    })
                    .map(|(_, target)| target)
                    .collect()
            }
            BinaryFormat::MachO => {
                let space = functions(SPACE, &self.symbols, references);
                let mut found = Vec::new();
                for (_, target) in calls.into_iter().filter(|(_, target)| *target != short) {
                    let Some(function) = image.function(target)? else {
                        continue;
                    };
                    if image
                        .calls(&function)?
                        .iter()
                        .any(|(_, target)| space.contains_key(target))
                    {
                        found.push(target);
                    }
                }
                found
            }
            _ => return Err("无法分析该映像的时间格式".into()),
        };
        let [full] = found[..] else {
            return Err("无法唯一定位完整时间格式调用".into());
        };
        let mut targets = BTreeSet::from([short, full]);
        for target in [short, full] {
            let function = image.function(target)?.ok_or("找不到时间格式函数")?;
            targets.extend(
                image
                    .calls(&function)?
                    .into_iter()
                    .map(|(_, target)| target),
            );
        }
        let seconds = *self.symbols[SECONDS].first().ok_or("找不到秒格式字符串")?;
        let step = progress.activity("准备时间格式");
        let mut replacements = BTreeMap::new();
        let mut formatters = BTreeMap::new();
        for (name, replacement) in [(SHORT, seconds + 1), (SPACE, seconds)] {
            replacements.extend(
                references
                    .addresses(name)
                    .map(|address| (address, (replacement, name.len() as u32))),
            );
            formatters.extend(
                functions(name, &self.symbols, references)
                    .iter()
                    .map(|(start, function)| (*start, function.clone())),
            );
        }
        let mut edits = Vec::new();
        for target in targets {
            progress.check()?;
            let Some(function) = formatters.get(&target) else {
                continue;
            };
            let found = pointers(image, function, &replacements, &step)?;
            if found.is_empty() && image.format() == BinaryFormat::MachO {
                return Err("找不到时间格式字符串参数".into());
            }
            edits.extend(found);
        }
        if edits.is_empty() {
            return Err("找不到时间格式字符串参数".into());
        }
        let mut modes = Vec::new();
        for (mode, target) in MODES.iter().zip([short, full]) {
            let mut edits = edits.clone();
            let bytes = match image.architecture() {
                Architecture::X86_64 => x86::assemble(
                    Bits64,
                    Mnemonic::CALL,
                    &[x86::Operand::Branch(target)],
                    site,
                )?
                .bytes()
                .to_vec(),
                Architecture::Aarch64 => {
                    aarch64::assemble(Arm::BL, &[Operand::Address(target)], site)?
                        .to_le_bytes()
                        .to_vec()
                }
                _ => return Err("无法分析该架构的时间格式".into()),
            };
            edits.push(edit(image, site, bytes, &step)?);
            modes.push(mode.with(edits));
        }
        step.finish(
            MODES
                .iter()
                .map(|mode| mode.name)
                .collect::<Vec<_>>()
                .join("、"),
        );
        Ok(modes)
    }
}

fn pointers(
    image: &Image<'_>,
    function: &Range<u64>,
    replacements: &BTreeMap<u64, (u64, u32)>,
    step: &Step,
) -> Result<Vec<Edit>> {
    let mut edits = Vec::new();
    match image.architecture() {
        Architecture::X86_64 => {
            let body = x64::instructions(image, function)?;
            let mut changed = BTreeMap::new();
            let arguments = match image.format() {
                BinaryFormat::Pe => [
                    (Register::RCX, Register::RDX),
                    (Register::RDX, Register::R8),
                ],
                BinaryFormat::MachO => [
                    (Register::RDI, Register::RSI),
                    (Register::RSI, Register::RDX),
                ],
                _ => return Err("无法分析该映像的时间格式".into()),
            };
            let redirect = |op: &Record| -> Result<Option<(Record, u32)>> {
                let inst = op.instruction();
                if inst.mnemonic() != Mnemonic::LEA {
                    return Ok(None);
                }
                let Some(&(target, size)) = inst
                    .ip_relative_memory_address()
                    .and_then(|addr| replacements.get(&addr))
                else {
                    return Ok(None);
                };
                let x86::Operand::Memory(mut mem) = inst.operand(1).ok_or("找不到时间格式地址")?
                else {
                    return Ok(None);
                };
                let mut op = op.clone();
                mem.displacement = target as i64;
                op.edit(|inst| inst.set_operand(1, mem.into()))?;
                Ok(Some((op, size)))
            };
            for (index, call) in body.iter().enumerate() {
                if !call.instruction().flow().is_call() {
                    continue;
                }
                if image.format() == BinaryFormat::MachO
                    && let [.., address, copy] = &body[..index]
                    && copy.instruction().mnemonic() == Mnemonic::MOV
                    && copy.instruction().register(0) == Some(Register::RDI)
                    && copy.instruction().register(1) == address.instruction().register(0)
                    && let Some((op, _)) = redirect(address)?
                {
                    changed.insert(op.ip(), op);
                    continue;
                }
                if call.instruction().near_branch_target().is_none() {
                    continue;
                }
                for (address, length) in arguments {
                    let Ok(pointer) = x64::argument(&body, index, address) else {
                        continue;
                    };
                    let Some((op, size)) = redirect(pointer)? else {
                        continue;
                    };
                    let mut length = x64::argument(&body, index, length)?.clone();
                    if !matches!(
                        length.instruction().code(),
                        Code::MOV_GPR32_IMM32 | Code::MOV_RM32_IMM32
                    ) || length.instruction().immediate(1) != Some(size.into())
                    {
                        return Err("无法识别时间格式字符串长度".into());
                    }
                    length.edit(|inst| inst.set_operand(1, (size + 3).into()))?;
                    changed.insert(op.ip(), op);
                    changed.insert(length.ip(), length);
                }
            }
            for (ip, op) in changed {
                edits.push(edit(image, ip, op.bytes().to_vec(), step)?);
            }
        }
        Architecture::Aarch64 => {
            let body = arm64::instructions(image, function)?;
            for (index, call) in body.iter().enumerate() {
                if call.call_target().is_none() {
                    continue;
                }
                let Ok(arg) = arm64::argument(&body, index, 0) else {
                    continue;
                };
                let (add, pointer, sized) = match body[arg].mnemonic() {
                    Arm::MOV
                        if arg + 1 == index
                            && arg >= 2
                            && body[arg].register(0) == Some(Reg::X0) =>
                    {
                        (arg - 1, body[arg].register(1), false)
                    }
                    Arm::ADD if arg != 0 => (arg, Some(Reg::X0), true),
                    _ => continue,
                };
                let mut page = body[add - 1];
                let mut offset = body[add];
                if page.mnemonic() != Arm::ADRP
                    || offset.mnemonic() != Arm::ADD
                    || page.register(0) != pointer
                    || offset.register(0) != pointer
                    || offset.register(1) != pointer
                {
                    continue;
                }
                let Some(Operand::Immediate(imm)) = offset.instruction().operand(2) else {
                    continue;
                };
                let target = page.label().ok_or("找不到时间格式地址")? + imm;
                let Some(&(replacement, size)) = replacements.get(&target) else {
                    continue;
                };
                page.edit(|inst| inst.set_operand(1, Operand::Address(replacement & !0xfff)))?;
                offset.edit(|inst| inst.set_operand(2, Operand::Immediate(replacement & 0xfff)))?;
                let bytes = [page.word(), offset.word()]
                    .into_iter()
                    .flat_map(u32::to_le_bytes)
                    .collect();
                edits.push(edit(image, page.ip(), bytes, step)?);
                if sized {
                    let length = body[arm64::argument(&body, index, 1)?];
                    if length.mnemonic() != Arm::MOV
                        || length.register(0) != Some(Reg::W1)
                        || length.instruction().preferred().operand(1)
                            != Some(Operand::Immediate(size.into()))
                    {
                        return Err("无法识别时间格式字符串长度".into());
                    }
                    let word = aarch64::assemble(
                        Arm::MOV,
                        &[Reg::W1.into(), (size + 3).into()],
                        length.ip(),
                    )?;
                    edits.push(edit(image, length.ip(), word.to_le_bytes().to_vec(), step)?);
                }
            }
        }
        _ => return Err("无法分析该架构的时间格式".into()),
    }
    Ok(edits)
}
