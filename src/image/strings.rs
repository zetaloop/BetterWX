use std::{collections::BTreeSet, ops::Range};

use iced_x86::{Code, Decoder, DecoderOptions, Instruction, Mnemonic, Register};

use super::Image;
use crate::Result;

pub struct Cleanup {
    pub range: Range<usize>,
    pub object: i32,
}

fn memory(op: &Instruction, base: Register, offset: i64) -> bool {
    op.memory_base() == base
        && op.memory_index() == Register::None
        && op.memory_displacement64() as i64 == offset
        && !op.has_segment_prefix()
}

fn libcxx_test(op: &Instruction, base: Register, offset: i64) -> bool {
    op.code() == Code::Test_rm8_imm8 && op.immediate8() == 1 && memory(op, base, offset)
}

fn libcxx_free(ops: &[Instruction], base: Register, offset: i64) -> bool {
    let [size, pointer, mask] = ops else {
        return false;
    };
    [
        (*size, Register::RSI, offset),
        (*pointer, Register::RDI, offset + 16),
    ]
    .iter()
    .all(|(op, reg, disp)| {
        op.code() == Code::Mov_r64_rm64 && op.op0_register() == *reg && memory(op, base, *disp)
    }) && mask.code() == Code::And_rm64_imm8
        && mask.op0_register() == Register::RSI
        && mask.immediate8to64() == -2
}

fn libcxx(
    image: &Image<'_>,
    function: &Range<u64>,
    body: &[Instruction],
) -> Result<(Vec<Cleanup>, u64)> {
    let mut targets = BTreeSet::new();
    for target in super::calls(body)
        .filter(|(i, _)| function.contains(&body[*i].ip()))
        .map(|(_, t)| t)
        .collect::<BTreeSet<_>>()
    {
        let Some(range) = image.function(target)?.filter(|r| r.start == target) else {
            continue;
        };
        let mut decoder = Decoder::with_ip(
            64,
            image.data(target, usize::try_from(range.end - target)?)?,
            target,
            DecoderOptions::NONE,
        );
        let [
            push,
            frame,
            test,
            short,
            size,
            pointer,
            mask,
            pop,
            free,
            pop_short,
            ret,
        ] = std::array::from_fn(|_| decoder.decode());
        if push.code() == Code::Push_r64
            && push.op0_register() == Register::RBP
            && frame.mnemonic() == Mnemonic::Mov
            && frame.op0_register() == Register::RBP
            && frame.op1_register() == Register::RSP
            && libcxx_test(&test, Register::RDI, 0)
            && short.mnemonic() == Mnemonic::Je
            && short.near_branch_target() == pop_short.ip()
            && libcxx_free(&[size, pointer, mask], Register::RDI, 0)
            && pop.code() == Code::Pop_r64
            && pop.op0_register() == Register::RBP
            && same(pop, pop_short)
            && free.is_jmp_short_or_near()
            && ret.code() == Code::Retnq
        {
            targets.insert((target, free.near_branch_target()));
        }
    }
    let [(drop, free)] = targets.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法唯一定位等效的字符串析构函数".into());
    };
    let mut cleanup = Vec::new();
    for (i, part) in body.windows(6).enumerate() {
        let slot = part[0].memory_displacement64() as i64;
        if libcxx_test(&part[0], Register::RBP, slot)
            && part[1].mnemonic() == Mnemonic::Je
            && part[1].near_branch_target() == part[5].next_ip()
            && libcxx_free(&part[2..5], Register::RBP, slot)
            && part[5].code() == Code::Call_rel32_64
            && part[5].near_branch_target() == free
        {
            cleanup.push(Cleanup {
                range: i..i + 6,
                object: i32::try_from(slot)?,
            });
        }
    }
    Ok((cleanup, drop))
}

// Passing the object to the destructor changes RDI even when the string is short.
fn unused_receiver(body: &[Instruction], start: usize, fail: &[u64]) -> bool {
    let mut todo = vec![start];
    let mut seen = BTreeSet::new();
    let mut info = iced_x86::InstructionInfoFactory::new();
    while let Some(i) = todo.pop() {
        if !seen.insert(i) {
            continue;
        }
        let Some(op) = body.get(i) else { return false };
        let used = info.info(op).used_registers();
        let mut written = false;
        for reg in used
            .iter()
            .filter(|r| r.register().full_register() == Register::RDI)
        {
            if reg.access() != iced_x86::OpAccess::Write
                || !matches!(reg.register(), Register::RDI | Register::EDI)
            {
                return false;
            }
            written = true;
        }
        if written
            || op.code() == Code::Retnq
            || op.code() == Code::Call_rel32_64 && fail.contains(&op.near_branch_target())
        {
            continue;
        }
        match op.flow_control() {
            iced_x86::FlowControl::Next => todo.push(i + 1),
            iced_x86::FlowControl::ConditionalBranch
            | iced_x86::FlowControl::UnconditionalBranch => {
                let Some(j) = body
                    .iter()
                    .position(|it| it.ip() == op.near_branch_target())
                else {
                    return false;
                };
                todo.push(j);
                if op.flow_control() == iced_x86::FlowControl::ConditionalBranch {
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
    body: &[Instruction],
) -> Result<(Vec<Cleanup>, u64, Register)> {
    let pe = image.format() == object::BinaryFormat::Pe;
    let (mut cleanup, target) = if pe {
        msvc(image, function, body, function.end)?
    } else {
        libcxx(image, function, body)?
    };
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
        let end = body[c.range.end - 1].next_ip();
        let inside = |ip| first < ip && ip < end;
        if landing.iter().copied().any(inside)
            || body.iter().any(|op| {
                op.flow_control() == iced_x86::FlowControl::IndirectBranch
                    || !(first..end).contains(&op.ip())
                        && matches!(
                            op.flow_control(),
                            iced_x86::FlowControl::ConditionalBranch
                                | iced_x86::FlowControl::UnconditionalBranch
                                | iced_x86::FlowControl::Call
                        )
                        && inside(op.near_branch_target())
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
    Ok((
        cleanup,
        target,
        if pe { Register::RCX } else { Register::RDI },
    ))
}

pub fn msvc(
    image: &Image<'_>,
    function: &Range<u64>,
    body: &[Instruction],
    before: u64,
) -> Result<(Vec<Cleanup>, u64)> {
    let cleanup = cleanups(body, before);
    let target = destructor(image, function, body, &cleanup)?;
    Ok((cleanup, target))
}

fn same(left: Instruction, right: Instruction) -> bool {
    let mut left = left;
    let mut right = right;
    left.set_ip(0);
    right.set_ip(0);
    left == right
}

fn cleanups(instructions: &[Instruction], before: u64) -> Vec<Cleanup> {
    instructions
        .windows(16)
        .enumerate()
        .filter(|(_, part)| {
            part[0].ip() < before
                && part[0].code() == Code::Mov_r64_rm64
                && part[0].op0_register() == Register::RAX
                && part[0].memory_base() == Register::RBP
                && part[0].memory_index() == Register::None
                && part[1].code() == Code::Cmp_rm64_imm8
                && part[1].op0_register() == Register::RAX
                && part[1].immediate8() == 16
                && matches!(part[2].code(), Code::Jb_rel8_64 | Code::Jb_rel32_64)
                && part[3].code() == Code::Mov_r64_rm64
                && part[3].op0_register() == Register::RCX
                && part[3].memory_base() == Register::RBP
                && part[3].memory_index() == Register::None
                && part[3].memory_displacement64().wrapping_add(24)
                    == part[0].memory_displacement64()
                && part[15].code() == Code::Call_rel32_64
                && part[2].near_branch_target() == part[15].next_ip()
                && matches!(part[6].code(), Code::Jb_rel8_64 | Code::Jb_rel32_64)
                && part[6].near_branch_target() == part[15].ip()
                && matches!(part[11].code(), Code::Jae_rel8_64 | Code::Jae_rel32_64)
        })
        .map(|(index, part)| Cleanup {
            range: index..index + 16,
            object: part[3].memory_displacement64() as i32,
        })
        .collect()
}

fn destructor(
    image: &Image<'_>,
    function: &Range<u64>,
    instructions: &[Instruction],
    cleanup: &[Cleanup],
) -> Result<u64> {
    let first = cleanup.first().ok_or("找不到可复用的字符串清理代码")?;
    let head = &instructions[first.range.clone()];
    let free = head[15].near_branch_target();
    let invalid = head[11].near_branch_target();
    let failure =
        Decoder::with_ip(64, image.data(invalid, 5)?, invalid, DecoderOptions::NONE).decode();
    if failure.code() != Code::Call_rel32_64 {
        return Err("无法识别字符串内存检查".into());
    }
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
        let body = image.instructions(&function)?;
        let [
            enter,
            load,
            compare,
            small,
            pointer,
            middle @ ..,
            leave,
            jump,
            leave_small,
            ret,
            fail,
            trap,
        ] = body.as_slice()
        else {
            continue;
        };
        if middle.len() != 11
            || enter.code() != Code::Sub_rm64_imm8
            || enter.op0_register() != Register::RSP
            || enter.immediate8() != 40
            || load.code() != Code::Mov_r64_rm64
            || load.op0_register() != Register::RAX
            || load.memory_base() != Register::RCX
            || load.memory_index() != Register::None
            || load.memory_displacement64() != 24
            || compare.code() != Code::Cmp_rm64_imm8
            || compare.op0_register() != Register::RAX
            || compare.immediate8() != 16
            || !matches!(small.code(), Code::Jb_rel8_64 | Code::Jb_rel32_64)
            || small.near_branch_target() != leave_small.ip()
            || pointer.code() != Code::Mov_r64_rm64
            || pointer.op0_register() != Register::RCX
            || pointer.memory_base() != Register::RCX
            || pointer.memory_index() != Register::None
            || pointer.memory_displacement64() != 0
            || leave.code() != Code::Add_rm64_imm8
            || leave.op0_register() != Register::RSP
            || leave.immediate8() != 40
            || !same(*leave, *leave_small)
            || jump.code() != Code::Jmp_rel32_64
            || jump.near_branch_target() != free
            || ret.mnemonic() != Mnemonic::Ret
            || fail.code() != Code::Call_rel32_64
            || fail.near_branch_target() != failure.near_branch_target()
            || trap.mnemonic() != Mnemonic::Int3
        {
            continue;
        }
        let equivalent = cleanup.iter().all(|cleanup| {
            let part = &instructions[cleanup.range.clone()];
            part[15].near_branch_target() == free
                && part[11].near_branch_target() == invalid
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
                .all(|&(inline, shared)| same(part[inline], body[shared]))
                && matches!(body[7].code(), Code::Jb_rel8_64 | Code::Jb_rel32_64)
                && body[7].near_branch_target() == leave.ip()
                && matches!(body[12].code(), Code::Jae_rel8_64 | Code::Jae_rel32_64)
                && body[12].near_branch_target() == fail.ip()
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
