use std::{collections::BTreeSet, ops::Range};

use niceasm::x86::{
    Access, Bitness::Bits64, Code, Decoder, FlowKind, Mnemonic, Record, Register as R,
};

use super::{
    Image,
    x64::{self, Op},
};
use crate::Result;

pub struct Cleanup {
    pub range: Range<usize>,
    pub object: i32,
}

fn memory(op: &Record, base: R, offset: i64) -> bool {
    op.memory().is_some_and(|m| {
        m.base == base
            && m.index == R::INVALID
            && m.displacement == offset
            && m.segment == R::INVALID
    })
}

fn load(op: &Record, dest: R, base: R, offset: i64) -> bool {
    let inst = op.instruction();
    inst.code() == Code::MOV_GPR64_RM64
        && inst.register(0) == Some(dest)
        && memory(op, base, offset)
}

fn immediate(op: &Record, code: Code, reg: R, value: u64) -> bool {
    let inst = op.instruction();
    inst.code() == code && inst.register(0) == Some(reg) && inst.immediate(1) == Some(value)
}

fn jump(op: &Record, mnemonic: Mnemonic, target: u64) -> bool {
    op.instruction().mnemonic() == mnemonic && op.instruction().near_branch_target() == Some(target)
}

fn libcxx_test(op: &Record, base: R, offset: i64) -> bool {
    let inst = op.instruction();
    inst.code() == Code::TEST_RM8_IMMB_F6R0
        && inst.immediate(1) == Some(1)
        && memory(op, base, offset)
}

fn libcxx_free(ops: &[Record], base: R, offset: i64) -> bool {
    let [size, pointer, mask] = ops else {
        return false;
    };
    load(size, R::RSI, base, offset)
        && load(pointer, R::RDI, base, offset + 16)
        && immediate(mask, Code::AND_RM64_IMMB, R::RSI, (-2i64) as u64)
}

pub fn libcxx_destructor(image: &Image<'_>, body: &[Record]) -> Result<(u64, u64)> {
    let mut targets = BTreeSet::new();
    for target in body
        .iter()
        .filter_map(Op::call_target)
        .collect::<BTreeSet<_>>()
    {
        let Some(range) = image.function(target)?.filter(|r| r.start == target) else {
            continue;
        };
        let mut decoder = x64::decoder(image, &range)?;
        let [
            Ok(push),
            Ok(frame),
            Ok(test),
            Ok(short),
            Ok(size),
            Ok(pointer),
            Ok(mask),
            Ok(pop),
            Ok(free),
            Ok(pop_short),
            Ok(ret),
        ] = std::array::from_fn(|_| decoder.decode_record())
        else {
            continue;
        };
        if push.instruction().code() == Code::PUSH_GPR64_50
            && push.instruction().register(0) == Some(R::RBP)
            && frame.instruction().mnemonic() == Mnemonic::MOV
            && frame
                .instruction()
                .operands()
                .eq([R::RBP.into(), R::RSP.into()])
            && libcxx_test(&test, R::RDI, 0)
            && jump(&short, Mnemonic::JZ, pop_short.ip())
            && libcxx_free(&[size, pointer, mask], R::RDI, 0)
            && pop.instruction().code() == Code::POP_GPR64_58
            && pop.instruction().register(0) == Some(R::RBP)
            && pop.instruction() == pop_short.instruction()
            && free.instruction().mnemonic() == Mnemonic::JMP
            && let Some(delete) = free.instruction().near_branch_target()
            && ret.instruction().code() == Code::RET_NEAR_64
        {
            targets.insert((target, delete));
        }
    }
    let [(drop, free)] = targets.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法唯一定位等效的字符串析构函数".into());
    };
    Ok((drop, free))
}

pub fn libcxx(
    image: &Image<'_>,
    function: &Range<u64>,
    body: &[Record],
    free: u64,
) -> Result<Vec<Cleanup>> {
    let mut cleanup = Vec::new();
    for (i, part) in body.windows(6).enumerate() {
        let Some(slot) = part[0].memory().map(|m| m.displacement) else {
            continue;
        };
        if libcxx_test(&part[0], R::RBP, slot)
            && jump(&part[1], Mnemonic::JZ, part[5].end())
            && libcxx_free(&part[2..5], R::RBP, slot)
            && part[5].call_target() == Some(free)
        {
            cleanup.push(Cleanup {
                range: i..i + 6,
                object: i32::try_from(slot)?,
            });
        }
    }
    reusable(image, function, body, cleanup)
}

// Passing the object to the destructor changes RDI even when the string is short.
fn unused_receiver(body: &[Record], start: usize, fail: &[u64]) -> bool {
    let mut todo = vec![start];
    let mut seen = BTreeSet::new();
    while let Some(i) = todo.pop() {
        if !seen.insert(i) {
            continue;
        }
        let Some(op) = body.get(i) else { return false };
        let inst = op.instruction();
        let mut written = false;
        for used in inst
            .effects(Bits64)
            .registers()
            .filter(|r| r.register.enclosing(Bits64) == R::RDI)
        {
            if used.access != Access::Write || !matches!(used.register, R::RDI | R::EDI) {
                return false;
            }
            written = true;
        }
        if written
            || inst.code() == Code::RET_NEAR_64
            || op.call_target().is_some_and(|t| fail.contains(&t))
        {
            continue;
        }
        let flow = inst.flow();
        match flow.kind {
            FlowKind::Next => todo.push(i + 1),
            FlowKind::DirectJump => {
                let Some(j) = inst
                    .near_branch_target()
                    .and_then(|t| body.binary_search_by_key(&t, Record::ip).ok())
                else {
                    return false;
                };
                todo.push(j);
                if flow.conditional {
                    todo.push(i + 1);
                }
            }
            _ => return false,
        }
    }
    true
}

pub fn releases(
    image: &Image<'_>,
    function: &Range<u64>,
    body: &[Record],
) -> Result<(Vec<Cleanup>, u64)> {
    if image.format() == object::BinaryFormat::Pe {
        let (cleanup, target) = msvc(image, function, body, function.end)?;
        Ok((reusable(image, function, body, cleanup)?, target))
    } else {
        let (drop, free) = libcxx_destructor(image, body)?;
        Ok((libcxx(image, function, body, free)?, drop))
    }
}

fn reusable(
    image: &Image<'_>,
    function: &Range<u64>,
    body: &[Record],
    mut cleanup: Vec<Cleanup>,
) -> Result<Vec<Cleanup>> {
    let pe = image.format() == object::BinaryFormat::Pe;
    let landing: BTreeSet<_> = if pe {
        BTreeSet::new()
    } else {
        image
            .exception_sites(function.start)?
            .into_iter()
            .map(|s| s.landing)
            .collect()
    };
    let noarg = if pe {
        Vec::new()
    } else {
        image
            .imports()?
            .remove("___stack_chk_fail")
            .unwrap_or_default()
    };
    cleanup.retain_mut(|c| {
        let first = body[c.range.start].ip();
        let end = body[c.range.end - 1].end();
        let inside = |ip| first < ip && ip < end;
        if landing.iter().copied().any(inside)
            || body.iter().any(|op| {
                op.instruction().flow().kind == FlowKind::IndirectJump
                    || !(first..end).contains(&op.ip())
                        && op.instruction().near_branch_target().is_some_and(inside)
            })
        {
            return false;
        }
        if pe {
            // Keep the original capacity comparison and its flags on the short-string path.
            c.range.start += 3;
        } else if !unused_receiver(body, c.range.end, &noarg) {
            c.range.start += 2;
        }
        true
    });
    Ok(cleanup)
}

pub fn msvc(
    image: &Image<'_>,
    function: &Range<u64>,
    body: &[Record],
    before: u64,
) -> Result<(Vec<Cleanup>, u64)> {
    let cleanup = cleanups(body, before);
    let target = destructor(image, function, body, &cleanup)?;
    Ok((cleanup, target))
}

fn cleanups(body: &[Record], before: u64) -> Vec<Cleanup> {
    body.windows(16)
        .enumerate()
        .filter_map(|(i, part)| {
            let object = part[3].memory()?.displacement;
            (part[0].ip() < before
                && load(&part[0], R::RAX, R::RBP, object + 24)
                && immediate(&part[1], Code::CMP_RM64_IMMB, R::RAX, 16)
                && jump(&part[2], Mnemonic::JB, part[15].end())
                && load(&part[3], R::RCX, R::RBP, object)
                && jump(&part[6], Mnemonic::JB, part[15].ip())
                && part[11].instruction().mnemonic() == Mnemonic::JNB
                && part[15].call_target().is_some())
            .then_some(Cleanup {
                range: i..i + 16,
                object: i32::try_from(object).ok()?,
            })
        })
        .collect()
}

fn destructor(
    image: &Image<'_>,
    function: &Range<u64>,
    instructions: &[Record],
    cleanup: &[Cleanup],
) -> Result<u64> {
    let first = cleanup.first().ok_or("找不到可复用的字符串清理代码")?;
    let head = &instructions[first.range.clone()];
    let free = head[15].call_target();
    let invalid = head[11]
        .instruction()
        .near_branch_target()
        .ok_or("找不到字符串内存检查")?;
    let failure = Decoder::new(Bits64, image.data(invalid, 5)?, invalid)
        .decode_record()?
        .call_target()
        .ok_or("无法识别字符串内存检查")?;
    let mut targets = BTreeSet::new();
    for (_, action) in image.exception_actions(function.start)? {
        if action == 0 {
            continue;
        }
        let address = image.base() + u64::from(action);
        let handler = image
            .function(address)?
            .filter(|r| r.start == address)
            .ok_or("找不到字符串清理函数")?;
        targets.extend(image.calls(&handler)?.into_iter().map(|(_, target)| target));
    }
    let mut found = Vec::new();
    for target in targets {
        let Some(function) = image.function(target)?.filter(|r| r.start == target) else {
            continue;
        };
        let body = x64::instructions(image, &function)?;
        let [
            enter,
            load_slot,
            compare,
            small,
            pointer,
            middle @ ..,
            leave,
            tail,
            leave_small,
            ret,
            fail,
            trap,
        ] = body.as_slice()
        else {
            continue;
        };
        if middle.len() != 11
            || !immediate(enter, Code::SUB_RM64_IMMB, R::RSP, 40)
            || !load(load_slot, R::RAX, R::RCX, 24)
            || !immediate(compare, Code::CMP_RM64_IMMB, R::RAX, 16)
            || !jump(small, Mnemonic::JB, leave_small.ip())
            || !load(pointer, R::RCX, R::RCX, 0)
            || !immediate(leave, Code::ADD_RM64_IMMB, R::RSP, 40)
            || leave.instruction() != leave_small.instruction()
            || tail.instruction().mnemonic() != Mnemonic::JMP
            || tail.instruction().near_branch_target() != free
            || ret.instruction().mnemonic() != Mnemonic::RET
            || fail.call_target() != Some(failure)
            || trap.instruction().mnemonic() != Mnemonic::INT3
        {
            continue;
        }
        let equivalent = cleanup.iter().all(|cleanup| {
            let part = &instructions[cleanup.range.clone()];
            part[15].call_target() == free
                && part[11].instruction().near_branch_target() == Some(invalid)
                && [
                    (4, 5),
                    (5, 6),
                    (7, 8),
                    (8, 9),
                    (9, 10),
                    (10, 11),
                    (12, 13),
                    (13, 14),
                    (14, 15),
                ]
                .iter()
                .all(|&(inline, shared)| part[inline].instruction() == body[shared].instruction())
                && jump(&body[7], Mnemonic::JB, leave.ip())
                && jump(&body[12], Mnemonic::JNB, fail.ip())
        });
        if equivalent {
            found.push(function.start);
        }
    }
    let [address] = found[..] else {
        return Err("无法唯一定位等效的字符串析构函数".into());
    };
    Ok(address)
}
