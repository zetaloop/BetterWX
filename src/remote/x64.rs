use crate::{
    Result,
    feature::Edit,
    image::{
        Image,
        x64::{self, Op, argument, calls, instructions},
    },
    progress::Progress,
};
use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Code, FlowKind, Mnemonic, Record, Register as R, assemble},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

pub fn input(
    image: &Image<'_>,
    filters: &BTreeMap<u64, Range<u64>>,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let mut handlers = BTreeMap::new();
    for filter in filters.values() {
        for (_, target) in calls(&instructions(image, filter)?) {
            let Some(bridge) = image.function(target)? else {
                continue;
            };
            for op in instructions(image, &bridge)? {
                let inst = op.instruction();
                if !matches!(inst.mnemonic(), Mnemonic::CALL | Mnemonic::JMP) {
                    continue;
                }
                if let Some(target) = inst.near_branch_target()
                    && let Some(function) = image.function(target)?
                {
                    handlers.insert(function.start, function);
                }
            }
        }
    }
    let mut found = Vec::new();
    for function in handlers.values() {
        progress.check()?;
        let body = instructions(image, function)?;
        for (index, [call, test, branch, origin]) in body.array_windows().enumerate() {
            if call.instruction().code() != Code::CALL_NEAR_RM64
                || call.instruction().register(0).is_none()
                || test.instruction().code() != Code::TEST_RM32_GPR32
                || !test.instruction().operands().eq([R::EAX.into(); 2])
                || branch.instruction().mnemonic() != Mnemonic::JZ
                || origin.instruction().code() != Code::MOV_GPR32_RM32
            {
                continue;
            }
            let Ok(buffer) = argument(&body, index, R::RCX) else {
                continue;
            };
            let (Some(a), Some(b)) = (origin.memory(), buffer.memory()) else {
                continue;
            };
            if buffer.instruction().code() == Code::LEA_GPR64_AGEN
                && b.base == R::RSP
                && (a.base, a.index, a.scale) == (b.base, b.index, b.scale)
                && a.displacement == b.displacement + 4
            {
                found.push((function.clone(), origin.ip()));
            }
        }
    }
    let [(function, address)] = &found[..] else {
        return Err("无法唯一定位输入来源检查".into());
    };
    let step = progress.activity("准备远控兼容补丁");
    let body = instructions(image, function)?;
    let origin = body
        .iter()
        .find(|instruction| instruction.ip() == *address)
        .ok_or("找不到输入来源读取指令")?;
    let register = origin
        .instruction()
        .register(0)
        .ok_or("找不到输入来源寄存器")?;
    let memory = origin.memory().ok_or("找不到输入来源地址")?;
    let mut buffer = memory.with_size(8);
    buffer.displacement -= 4;
    let packets = body
        .windows(8)
        .enumerate()
        .filter_map(|(index, block)| {
            let a = block[3].instruction().register(0)?;
            let b = block[4].instruction().register(0)?;
            let c = block[5].instruction().register(0)?;
            (block[2].instruction().mnemonic() == Mnemonic::CMP
                && block[3].instruction().mnemonic() == Mnemonic::SETNZ
                && block[4].instruction().mnemonic() == Mnemonic::CMP
                && matches!(b.bit_size(Bits64), Some(32 | 64))
                && block[4].instruction().immediate(1).is_some()
                && b.enclosing(Bits64) != a.enclosing(Bits64)
                && block[5].instruction().mnemonic() == Mnemonic::SETNZ
                && c != a
                && block[6].instruction().code() == Code::OR_RM8_GPR8
                && block[6].instruction().operands().eq([c.into(), a.into()])
                && block[7].instruction().mnemonic() == Mnemonic::JZ)
                .then_some(index)
        })
        .collect::<Vec<_>>();
    let [packet] = packets[..] else {
        return Err("无法唯一定位文本输入判断".into());
    };
    let checks = body
        .iter()
        .enumerate()
        .filter_map(|(index, op)| {
            (op.instruction().code() == Code::CMP_RM32_IMMB
                && op.instruction().register(0) == Some(register)
                && op.instruction().immediate(1) == Some(2))
            .then_some(index)
        })
        .collect::<Vec<_>>();
    let common = checks
        .iter()
        .copied()
        .filter(|index| {
            body.get(index + 1)
                .is_some_and(|op| op.instruction().mnemonic() == Mnemonic::JBE)
        })
        .collect::<Vec<_>>();
    let [common] = common[..] else {
        return Err("无法唯一定位输入来源分支".into());
    };
    let branch = &body[common + 1];
    let mut redirects = BTreeMap::new();
    for index in checks {
        if !body.get(index + 1).is_some_and(|op| {
            op.instruction().mnemonic() == Mnemonic::JNBE
                && op.instruction().near_branch_target() == Some(branch.end())
        }) {
            continue;
        }
        let jump = body.get(index + 2).is_some_and(|op| {
            op.instruction().mnemonic() == Mnemonic::JMP
                && op.instruction().near_branch_target()
                    == branch.instruction().near_branch_target()
        });
        redirects.insert(index, index + 2 + usize::from(jump));
    }

    let clears = body
        .windows(2)
        .enumerate()
        .filter_map(|(index, window)| {
            (window[0].instruction().code() == Code::MOV_RM64_IMM32
                && window[0].memory().is_some_and(|m| {
                    (m.base, m.index, m.displacement)
                        == (buffer.base, buffer.index, buffer.displacement)
                })
                && window[0].instruction().immediate(1) == Some(0)
                && window[1].instruction().register(0) == Some(R::RAX)
                && window[1].instruction().code() == Code::MOV_GPR64_RM64)
                .then_some(index)
        })
        .collect::<Vec<_>>();
    let [clear] = clears[..] else {
        return Err("无法唯一定位输入来源初始化".into());
    };
    let mut code = Block::new(Bits64);
    let labels = code.map_entries(&body);
    let mut next = 0;
    for (i, op) in body.iter().enumerate() {
        code.place(labels.label(i));
        if i < next || i == packet + 5 || i == packet + 6 {
            continue;
        }
        if i == packet + 3 {
            code.branch(Mnemonic::JNZ, x64::target(&labels, body[packet + 7].end()));
        } else if let Some(&end) = redirects.get(&i) {
            code.jmp(labels.label(common));
            next = end;
        } else if i == clear {
            x86!(code; xor eax, eax; mov {buffer}, rax;);
        } else {
            x64::emit(&mut code, &labels, op);
            if op.ip() == *address {
                x86!(code;
                    cmp {register}, 2;
                    jnz @{labels.label(i + 1)};
                    dec {register};
                    mov {memory}, {register};
                );
            }
        }
    }
    let edits = x64::reencode(image, function, &labels, code.encode(function.start)?)?;
    step.finish(format!(
        "输入来源；RVA 0x{:08X}；2 → 1",
        address - image.base(),
    ));

    Ok(edits)
}

pub fn capture(
    image: &Image<'_>,
    checks: &BTreeMap<u64, Range<u64>>,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let mut edits = Vec::new();
    let [check] = checks.values().collect::<Vec<_>>()[..] else {
        return Err("无法唯一定位捕获状态回调".into());
    };
    let body = instructions(image, check)?;
    let flags = body
        .iter()
        .enumerate()
        .filter(|(index, op)| {
            let inst = op.instruction();
            inst.code() == Code::TEST_RM8_IMMB_F6R0
                && inst.register(0).is_some()
                && inst.immediate(1) == Some(1)
                && body[index + 1..].iter().any(|test| {
                    test.instruction().code() == Code::TEST_RM8_IMMB_F6R0
                        && test.instruction().register(0) == inst.register(0)
                        && test.instruction().immediate(1) == Some(2)
                })
        })
        .map(|(_, instruction)| instruction)
        .collect::<Vec<_>>();
    let [flags] = flags[..] else {
        return Err("无法唯一定位捕获活动状态".into());
    };
    let step = progress.activity("准备捕获状态补丁");
    let operands = flags.instruction().operands().collect::<Vec<_>>();
    let bytes = assemble(Bits64, Mnemonic::AND, &operands, flags.ip())?
        .bytes()
        .to_vec();
    if bytes.len() != flags.bytes().len() {
        return Err("捕获状态指令长度与原指令不同".into());
    }
    let offset = image.offset(flags.ip())?;
    edits.push(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    });
    step.finish(format!(
        "捕获活动；RVA 0x{:08X}；TEST → AND",
        flags.ip() - image.base(),
    ));
    Ok(edits)
}

fn slot(op: &Record) -> Option<(R, R, u8, i64)> {
    let mem = op.memory()?;
    Some((mem.base, mem.index, mem.scale, mem.displacement))
}

pub fn detect(
    image: &Image<'_>,
    function: &Range<u64>,
    targets: &[u64],
    name: &str,
) -> Result<Vec<Edit>> {
    let body = x64::decoder(image, function)?
        .records()
        .map_while(std::result::Result::ok)
        .collect::<Vec<_>>();
    let mut fields = BTreeSet::new();
    let mut outputs = BTreeSet::new();
    for (index, target) in calls(&body) {
        if !targets.contains(&target) {
            continue;
        }
        let Ok(arg) = argument(&body, index, R::RSI) else {
            continue;
        };
        if arg.instruction().code() != Code::MOV_GPR32_IMM32 {
            continue;
        }
        let value = arg.instruction().immediate(1);
        fields.extend(value);
        if value == Some(19)
            && let Ok(output) = argument(&body, index, R::RDX)
            && output.instruction().code() == Code::MOV_GPR64_RM64
        {
            outputs.extend(slot(output));
        }
    }
    if name == super::EVENT {
        if fields != BTreeSet::from([41, 87]) {
            return Ok(Vec::new());
        }
        let offset = image.offset(function.start)?;
        return Ok(vec![Edit {
            range: offset..offset + 1,
            bytes: vec![0xc3],
        }]);
    }
    let mut found = BTreeMap::new();
    for (index, [pointer, count]) in body.array_windows().enumerate() {
        let Some(mem) = count.memory() else {
            continue;
        };
        if pointer.instruction().code() != Code::MOV_GPR64_RM64
            || !slot(pointer).is_some_and(|s| outputs.contains(&s))
            || count.instruction().code() != Code::MOV_GPR64_RM64
            || Some(mem.base) != pointer.instruction().register(0)
            || mem.index != R::INVALID
            || mem.displacement != 16
        {
            continue;
        }
        let mut registers = BTreeSet::new();
        registers.extend(count.instruction().register(0));
        let mut memory = BTreeSet::new();
        let mut compared = false;
        for op in &body[index + 2..] {
            let inst = op.instruction();
            if inst.flow().kind != FlowKind::Next {
                break;
            }
            match inst.mnemonic() {
                Mnemonic::CMP => {
                    compared = inst.register(0).is_some_and(|r| registers.contains(&r))
                }
                Mnemonic::CMOVNLE if compared => {
                    let offset = image.offset(op.ip())?;
                    found.insert(
                        op.ip(),
                        Edit {
                            range: offset..offset + op.bytes().len(),
                            bytes: vec![0x90; op.bytes().len()],
                        },
                    );
                    break;
                }
                Mnemonic::MOV => {
                    let known = inst.register(1).is_some_and(|r| registers.contains(&r))
                        || (inst.memory_operand_index() == Some(1)
                            && slot(op).is_some_and(|s| memory.contains(&s)));
                    if let Some(reg) = inst.register(0) {
                        registers.remove(&reg);
                        if known {
                            registers.insert(reg);
                        }
                    } else if let Some(slot) = slot(op) {
                        memory.remove(&slot);
                        if known {
                            memory.insert(slot);
                        }
                    }
                }
                _ => break,
            }
        }
    }
    Ok(found.into_values().collect())
}
