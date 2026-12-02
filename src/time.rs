use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use dynasmrt::{DynasmApi, DynasmLabelApi, VecAssembler, aarch64::Aarch64Relocation, dynasm};
use exarmo_aarch64::{BranchKind, Instruction as Arm, Operand, Shift_Lsl0_Lsl12};
use iced_x86::{Code, Encoder, Instruction, Mnemonic, OpKind, Register};
use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, argument, arm64, calls, functions, locate},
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

fn encode(image: &Image<'_>, instruction: Instruction, step: &Step) -> Result<Edit> {
    let mut encoder = Encoder::new(64);
    encoder.encode(&instruction, instruction.ip())?;
    let bytes = encoder.take_buffer();
    if bytes.len() != instruction.len() {
        return Err("无法原位修改时间格式".into());
    }
    edit(image, instruction.ip(), bytes, step)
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
        let targets: Vec<_> = image
            .calls(view)?
            .into_iter()
            .map(|(_, target)| target)
            .collect();
        let found: Vec<_> = targets
            .iter()
            .copied()
            .filter(|target| short.contains_key(target))
            .collect();
        let [short] = found[..] else {
            return Err("无法唯一定位原样式时间格式调用".into());
        };
        let found: Vec<_> = match image.format() {
            BinaryFormat::Pe => {
                let body = image.instructions(view)?;
                let (index, _) = calls(&body)
                    .find(|(_, target)| *target == short)
                    .ok_or("找不到时间格式调用")?;
                let output = argument(&body, index, Register::RCX)?;
                if output.mnemonic() != Mnemonic::Lea
                    || !matches!(output.memory_base(), Register::RBP | Register::RSP)
                {
                    return Err("无法识别时间格式输出位置".into());
                }
                let timestamp = argument(&body, index, Register::RDX)?;
                calls(&body)
                    .filter(|(_, target)| *target != short)
                    .filter(|(index, _)| {
                        argument(&body, *index, Register::RCX)
                            .is_ok_and(|argument| argument == output)
                            && argument(&body, *index, Register::RDX)
                                .is_ok_and(|argument| argument == timestamp)
                    })
                    .map(|(_, target)| target)
                    .collect()
            }
            BinaryFormat::MachO => {
                let space = functions(SPACE, &self.symbols, references);
                let mut found = Vec::new();
                for target in targets.into_iter().filter(|target| *target != short) {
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
            edits.push(call(image, view, short, target, &step)?);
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

fn label(instruction: &Arm, address: u64) -> Option<u64> {
    instruction
        .operands()
        .iter()
        .find_map(|operand| match operand {
            Operand::Label { offset, pc } => Some(pc.target(address, *offset, 64)),
            _ => None,
        })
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
            let body = image.instructions(function)?;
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
            for (index, call) in body.iter().enumerate() {
                if call.mnemonic() != Mnemonic::Call {
                    continue;
                }
                if image.format() == BinaryFormat::MachO
                    && let [.., pointer, copy] = &body[..index]
                    && pointer.mnemonic() == Mnemonic::Lea
                    && pointer.is_ip_rel_memory_operand()
                    && copy.mnemonic() == Mnemonic::Mov
                    && copy.op0_register() == Register::RDI
                    && copy.op1_register() == pointer.op0_register()
                    && let Some(&(replacement, _)) =
                        replacements.get(&pointer.ip_rel_memory_address())
                {
                    let mut pointer = *pointer;
                    pointer.set_memory_displacement64(replacement);
                    changed.insert(pointer.ip(), pointer);
                    continue;
                }
                if call.code() != Code::Call_rel32_64 {
                    continue;
                }
                for (pointer, length) in arguments {
                    let Ok(mut pointer) = argument(&body, index, pointer) else {
                        continue;
                    };
                    if pointer.mnemonic() != Mnemonic::Lea || !pointer.is_ip_rel_memory_operand() {
                        continue;
                    }
                    let Some(&(replacement, size)) =
                        replacements.get(&pointer.ip_rel_memory_address())
                    else {
                        continue;
                    };
                    let mut length = argument(&body, index, length)?;
                    if length.mnemonic() != Mnemonic::Mov
                        || length.op1_kind() != OpKind::Immediate32
                        || length.immediate32() != size
                    {
                        return Err("无法识别时间格式字符串长度".into());
                    }
                    pointer.set_memory_displacement64(replacement);
                    length.set_immediate32(size + 3);
                    changed.insert(pointer.ip(), pointer);
                    changed.insert(length.ip(), length);
                }
            }
            for instruction in changed.into_values() {
                edits.push(encode(image, instruction, step)?);
            }
        }
        Architecture::Aarch64 => {
            let body = arm64::instructions(image, function)?;
            for (index, call) in body.iter().enumerate() {
                if call.branch().kind != BranchKind::DirectCall {
                    continue;
                }
                let Ok(arg) = arm64::argument(&body, index, 0) else {
                    continue;
                };
                let (add, pointer, sized) = match body[arg].instruction {
                    Arm::MovOrr64LogShift { Xd, Xm }
                        if Xd.num() == 0 && arg + 1 == index && arg >= 2 =>
                    {
                        (arg - 1, Xm.num(), false)
                    }
                    Arm::Add64AddsubImm { Xd, .. } if Xd.num() == 0 && arg != 0 => (arg, 0, true),
                    _ => continue,
                };
                let page = body[add - 1];
                let (
                    Arm::AdrpOnlyPcreladdr { Xd: register, .. },
                    Arm::Add64AddsubImm {
                        Xd,
                        Xn,
                        imm,
                        shift: Shift_Lsl0_Lsl12::Lsl0,
                    },
                ) = (page.instruction, body[add].instruction)
                else {
                    continue;
                };
                if register.is_zr()
                    || register.num() != Xn.num()
                    || register.num() != Xd.num()
                    || Xd.num() != pointer
                {
                    continue;
                }
                let address = page.address;
                let target =
                    label(&page.instruction, address).ok_or("找不到时间格式地址")? + u64::from(imm);
                let Some(&(replacement, size)) = replacements.get(&target) else {
                    continue;
                };
                let mut code = VecAssembler::<Aarch64Relocation>::new(usize::try_from(address)?);
                #[allow(clippy::useless_conversion)]
                {
                    dynasm!(code; .arch aarch64
                        ; adrp X(register.num()), extern (replacement & !0xfff) as usize
                        ; add XSP(Xd.num()), XSP(Xn.num()), (replacement & 0xfff) as u32
                    );
                }
                edits.push(edit(image, address, code.finalize()?, step)?);
                if sized {
                    let length = body[arm64::argument(&body, index, 1)?];
                    if length.mnemonic() != exarmo_aarch64::Mnemonic::Mov
                        || !matches!(length.register(0), Some(exarmo_aarch64::Reg::W(_)))
                        || !matches!(
                            length.instruction.operands().get(1),
                            Some(Operand::Imm { .. })
                        )
                        || arm64::value(&body, index, 1) != Some(u64::from(size))
                    {
                        return Err("无法识别时间格式字符串长度".into());
                    }
                    let mut code =
                        VecAssembler::<Aarch64Relocation>::new(usize::try_from(length.address)?);
                    dynasm!(code; .arch aarch64; mov w1, size + 3);
                    edits.push(edit(image, length.address, code.finalize()?, step)?);
                }
            }
        }
        _ => return Err("无法分析该架构的时间格式".into()),
    }
    Ok(edits)
}

fn call(
    image: &Image<'_>,
    function: &Range<u64>,
    short: u64,
    target: u64,
    step: &Step,
) -> Result<Edit> {
    match image.architecture() {
        Architecture::X86_64 => {
            let body = image.instructions(function)?;
            let (index, _) = calls(&body)
                .find(|(_, target)| *target == short)
                .ok_or("找不到时间格式调用")?;
            let mut call = body[index];
            call.set_near_branch64(target);
            encode(image, call, step)
        }
        Architecture::Aarch64 => {
            let bytes = image.data(function.start, (function.end - function.start) as usize)?;
            for (index, bytes) in bytes.as_chunks::<4>().0.iter().enumerate() {
                let Ok(instruction) = exarmo_aarch64::decode_word(u32::from_le_bytes(*bytes))
                else {
                    continue;
                };
                let address = function.start + index as u64 * 4;
                if instruction.branch().kind == BranchKind::DirectCall
                    && label(&instruction, address) == Some(short)
                {
                    let mut code =
                        VecAssembler::<Aarch64Relocation>::new(usize::try_from(address)?);
                    dynasm!(code; .arch aarch64; bl extern target as usize);
                    return edit(image, address, code.finalize()?, step);
                }
            }
            Err("找不到时间格式调用".into())
        }
        _ => Err("无法分析该架构的时间格式".into()),
    }
}
