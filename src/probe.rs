use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::x86::{Code, FlowKind, Mnemonic, Record, Register};

use crate::{
    Result,
    feature::{Analysis, Edit, Mode},
    image::{
        Image, References, Symbols, functions,
        x64::{Op, argument, calls, decoder},
    },
    progress::Progress,
};

const HEX: &str = "0123456789ABCDEF";
const QUERY: &str = "NtQuerySystemInformation";
const INPUT: &str = "Keyboard::InjectInput";

struct Scan {
    symbols: Symbols,
}

pub fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let values = [HEX, QUERY, INPUT].map(|name| {
        let text = format!("{name}\0");
        let bytes = if name == INPUT {
            text.encode_utf16().flat_map(u16::to_le_bytes).collect()
        } else {
            text.into_bytes()
        };
        (name, bytes)
    });
    let symbols = image.find_many(values, progress)?;
    for name in [HEX, QUERY, INPUT] {
        if symbols[name].is_empty() {
            return Err(format!("找不到探针符号：{name}").into());
        }
    }
    Ok(symbols)
}

pub fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan { symbols })
}

fn branch(image: &Image<'_>, instruction: &Record) -> Result<Edit> {
    let bytes = match instruction.instruction().code() {
        Code::JZ_RELBRB | Code::JLE_RELBRB => vec![0xeb],
        Code::JZ_RELBRD | Code::JLE_RELBRD => vec![0x90, 0xe9],
        _ => return Err("无法识别检测结果分支".into()),
    };
    let offset = image.offset(instruction.ip())?;
    Ok(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    })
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
        let mut candidates = BTreeMap::new();
        for function in functions(HEX, &self.symbols, references).values() {
            for target in decoder(image, function)?
                .records()
                .map_while(std::result::Result::ok)
                .filter_map(|op| op.call_target())
            {
                if let Some(function) = image.function(target)? {
                    candidates.insert(function.start, function);
                }
            }
        }
        let mut windows = BTreeMap::new();
        for function in candidates.values() {
            progress.check()?;
            let body = decoder(image, function)?
                .records()
                .map_while(std::result::Result::ok)
                .collect::<Vec<_>>();
            let mut found = Vec::new();
            for [branch, flag, matched, jump, empty] in body.array_windows() {
                let (Some(a), Some(b)) = (matched.memory(), empty.memory()) else {
                    continue;
                };
                if branch.instruction().mnemonic() == Mnemonic::JZ
                    && flag.instruction().code() == Code::MOV_GPR8_IMMB_B0
                    && flag.instruction().immediate(1) == Some(1)
                    && matched.instruction().code() == Code::MOV_RM32_IMM32
                    && matched.instruction().immediate(1) == Some(1)
                    && jump.instruction().mnemonic() == Mnemonic::JMP
                    && empty.instruction().code() == Code::MOV_RM32_IMM32
                    && empty.instruction().immediate(1) == Some(2)
                    && (a.base, a.index, a.scale, a.displacement)
                        == (b.base, b.index, b.scale, b.displacement)
                    && branch.instruction().near_branch_target() == Some(empty.ip())
                    && jump.instruction().near_branch_target() == Some(empty.end())
                {
                    found.push(branch.clone());
                }
            }
            if !found.is_empty() {
                windows.insert(function.start, found);
            }
        }
        let [windows] = windows.values().collect::<Vec<_>>()[..] else {
            return Err("无法唯一定位远控窗口检测结果".into());
        };
        let mut edits = Vec::new();
        let step = progress.activity("准备窗口特征补丁");
        for instruction in windows {
            edits.push(branch(image, instruction)?);
            step.record(format!(
                "窗口匹配；RVA 0x{:08X}；未命中",
                instruction.ip() - image.base(),
            ));
        }
        step.finish("窗口检测结果");

        let queries = functions(QUERY, &self.symbols, references);
        let mut pipes = BTreeMap::new();
        for query in queries.values() {
            for function in references.get(query.start).into_iter().flatten() {
                progress.check()?;
                let body = decoder(image, function)?
                    .records()
                    .map_while(std::result::Result::ok)
                    .collect::<Vec<_>>();
                for (index, target) in calls(&body) {
                    if target != query.start {
                        continue;
                    }
                    let result = &body[index + 1..];
                    let Some(end) = result
                        .iter()
                        .position(|op| op.instruction().flow().kind != FlowKind::Next)
                    else {
                        continue;
                    };
                    let [.., compare, branch] = &result[..=end] else {
                        continue;
                    };
                    let (Some(first), Some(last)) = (
                        compare.instruction().register(0),
                        compare.instruction().register(1),
                    ) else {
                        continue;
                    };
                    let (Ok(first), Ok(last)) = (
                        argument(result, end - 1, first),
                        argument(result, end - 1, last),
                    ) else {
                        continue;
                    };
                    let (Some(a), Some(b)) = (first.memory(), last.memory()) else {
                        continue;
                    };
                    if first.instruction().code() == Code::MOV_GPR64_RM64
                        && last.instruction().code() == Code::MOV_GPR64_RM64
                        && (a.base, a.index, a.scale) == (b.base, b.index, b.scale)
                        && b.displacement == a.displacement + 8
                        && compare.instruction().mnemonic() == Mnemonic::CMP
                        && compare.instruction().register(0) == first.instruction().register(0)
                        && compare.instruction().register(1) == last.instruction().register(0)
                        && branch.instruction().mnemonic() == Mnemonic::JZ
                        && body.iter().any(|op| {
                            Some(op.ip()) == branch.instruction().near_branch_target()
                                && op.instruction().code() == Code::TEST_RM64_GPR64
                                && op.instruction().register(0) == first.instruction().register(0)
                                && op.instruction().register(1) == first.instruction().register(0)
                        })
                    {
                        pipes.insert(branch.ip(), branch.clone());
                    }
                }
            }
        }
        let [pipe] = pipes.values().collect::<Vec<_>>()[..] else {
            return Err("无法唯一定位UIA管道筛选".into());
        };
        let step = progress.activity("准备UIA探测补丁");
        edits.push(branch(image, pipe)?);
        step.finish(format!(
            "管道筛选；RVA 0x{:08X}；空结果",
            pipe.ip() - image.base(),
        ));

        let mut input = BTreeMap::new();
        let mut callbacks = BTreeSet::new();
        for function in functions(INPUT, &self.symbols, references).values() {
            progress.check()?;
            let body = decoder(image, function)?
                .records()
                .map_while(std::result::Result::ok)
                .collect::<Vec<_>>();
            for (index, target) in calls(&body) {
                if let Ok(value) = argument(&body, index, Register::R8)
                    && value.instruction().immediate(1) == Some(3)
                {
                    callbacks.insert(target);
                }
            }
            for [compare, branch, interval] in body.array_windows() {
                if compare.instruction().mnemonic() == Mnemonic::CMP
                    && compare.instruction().memory_operand_index() == Some(0)
                    && branch.instruction().mnemonic() == Mnemonic::JLE
                    && interval.instruction().code() == Code::IMUL_GPR64_RM64_IMM32
                    && interval.instruction().memory_operand_index() == Some(1)
                    && interval.instruction().immediate(2) == Some(1_000_000_000)
                    && body.iter().any(|op| {
                        op.ip() > branch.ip()
                            && branch
                                .instruction()
                                .near_branch_target()
                                .is_some_and(|t| op.ip() < t)
                            && op.instruction().mnemonic() == Mnemonic::JNL
                            && op.instruction().near_branch_target()
                                == branch.instruction().near_branch_target()
                    })
                {
                    input.insert(branch.ip(), branch.clone());
                }
            }
        }
        let [input] = input.values().collect::<Vec<_>>()[..] else {
            return Err("无法唯一定位输入活动通知条件".into());
        };
        let step = progress.activity("准备输入活动补丁");
        edits.push(branch(image, input)?);
        step.finish(format!(
            "输入活动；RVA 0x{:08X}；未命中",
            input.ip() - image.base(),
        ));
        let mut audio = BTreeMap::new();
        for lookup in callbacks {
            for caller in references.get(lookup).into_iter().flatten() {
                let body = decoder(image, caller)?
                    .records()
                    .map_while(std::result::Result::ok)
                    .collect::<Vec<_>>();
                for (index, target) in calls(&body) {
                    if target != lookup {
                        continue;
                    }
                    let Ok(value) = argument(&body, index, Register::R8) else {
                        continue;
                    };
                    let inst = value.instruction();
                    let kind = if inst.mnemonic() == Mnemonic::XOR
                        && inst.operands().eq([Register::R8D.into(); 2])
                    {
                        0
                    } else if inst.mnemonic() == Mnemonic::MOV && inst.immediate(1) == Some(2) {
                        2
                    } else {
                        continue;
                    };
                    let tail = &body[index + 1..];
                    let Some(end) = tail
                        .iter()
                        .position(|op| op.instruction().flow().kind != FlowKind::Next)
                    else {
                        continue;
                    };
                    let [.., test, jump] = &tail[..=end] else {
                        continue;
                    };
                    if test.instruction().mnemonic() == Mnemonic::TEST
                        && test.instruction().operands().eq([Register::RCX.into(); 2])
                        && jump.instruction().mnemonic() == Mnemonic::JZ
                        && let Some(exit) = jump.instruction().near_branch_target()
                        && body.iter().any(|op| op.ip() == exit)
                    {
                        audio.insert((kind, jump.ip()), branch(image, jump)?);
                    }
                }
            }
        }
        if audio.keys().map(|(kind, _)| *kind).collect::<Vec<_>>() != [0, 2] {
            return Err("无法唯一定位音频活动通知".into());
        }
        edits.extend(audio.into_values());
        Ok(vec![Mode::enabled(edits)])
    }
}
