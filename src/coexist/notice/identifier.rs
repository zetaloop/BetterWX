use super::*;
use crate::image::arm64::Op;
use crate::image::{ExceptionSite, arm64};

pub(super) fn prepare(
    image: &Image<'_>,
    post: &Range<u64>,
    origin: &Origin,
    imports: &Symbols,
    target: u64,
) -> Result<Vec<Edit>> {
    let (base, stubs) = image.section("__stubs")?;
    let arm = image.architecture() == object::Architecture::Aarch64;
    let retain = objc::import(
        imports,
        &(base..base + stubs.len() as u64),
        "_objc_retain",
        arm,
    )?;
    let selectors = objc::selectors(image, image.chained_pointers()?, "length")?;
    let (area, call, invoke, bytes) = if arm {
        aarch64(image, post, origin.send, retain, &selectors, target)?
    } else {
        x64(image, post, retain, &selectors, target)?
    };
    if bytes.len() as u64 > area.end - area.start {
        return Err("通知编号的原生参数空间不足".into());
    }
    let rows = image.exception_sites(post.start)?;
    let state = rows
        .iter()
        .find(|row| row.range.contains(&call))
        .filter(|row| row.landing != 0)
        .ok_or("找不到通知编号的异常清理")?;
    let mut parts: Vec<(Range<u64>, u64, u64)> = Vec::new();
    let mut add = |range: Range<u64>, landing, action| {
        if range.is_empty() {
            return;
        }
        if let Some((previous, l, a)) = parts.last_mut()
            && previous.end == range.start
            && *l == landing
            && *a == action
        {
            previous.end = range.end;
        } else {
            parts.push((range, landing, action));
        }
    };
    for row in &rows {
        add(
            row.range.start..row.range.end.min(area.start),
            row.landing,
            row.action,
        );
    }
    add(area.start..invoke.start, 0, 0);
    add(invoke.clone(), state.landing, state.action);
    add(invoke.end..area.end, 0, 0);
    for row in &rows {
        add(
            row.range.start.max(area.end)..row.range.end,
            row.landing,
            row.action,
        );
    }
    let offset = image.offset(area.start)?;
    Ok(vec![
        Edit {
            range: offset..offset + bytes.len(),
            bytes,
        },
        ExceptionSite::table(
            post.start,
            rows.first().unwrap().record.start..rows.last().unwrap().record.end,
            parts,
        )?,
    ])
}

type Code = (Range<u64>, u64, Range<u64>, Vec<u8>);

fn aarch64(
    image: &Image<'_>,
    post: &Range<u64>,
    send: u64,
    retain: u64,
    selectors: &[u64],
    target: u64,
) -> Result<Code> {
    use niceasm::{
        aarch64,
        aarch64::{Block, Mnemonic},
    };
    let body = arm64::instructions(image, post)?;
    let pair = unique(
        body.windows(2).enumerate().filter_map(|(i, ops)| {
            ops.iter()
                .all(|op| op.instruction().branch_target() == Some(retain))
                .then_some(i)
        }),
        "通知编号持有",
    )?;
    let call = (pair + 2..body.len())
        .find(|&i| {
            objc::arm_selector(image, &body, i, send).is_some_and(|slot| selectors.contains(&slot))
        })
        .ok_or("找不到通知编号长度判断")?;
    let bad = "通知编号的原生参数不匹配";
    if body[pair - 1].word() != 0xaa1603e0
        || body[call + 1].word() != 0xaa1603f7
        || body[call + 2].mnemonic() != Mnemonic::CBNZ
    {
        return Err(bad.into());
    }
    let end = body[call + 2].instruction().branch_target().ok_or(bad)?;
    let start = body[pair - 1].ip();
    let area = start..end;
    if body.iter().any(|op| {
        !area.contains(&op.ip())
            && op
                .instruction()
                .branch_target()
                .is_some_and(|pc| (start + 1..end).contains(&pc))
    }) {
        return Err("通知编号存在额外入口".into());
    }
    let mut code = Block::new();
    aarch64!(code; mov x0, x22; mov x22, xzr;);
    let invoke = code.here();
    aarch64!(code;
        bl @{target};
        mov x22, x0;
        bl @{retain};
        mov x23, x0;
        b @{end};
    );
    let (bytes, layout) = code.encode(start)?;
    let invoke = layout.label_ip(invoke).ok_or(bad)?;
    Ok((area, body[call].ip(), invoke..invoke + 4, bytes))
}

fn x64(
    image: &Image<'_>,
    post: &Range<u64>,
    retain: u64,
    selectors: &[u64],
    target: u64,
) -> Result<Code> {
    use iced_x86::{Code, Instruction, Mnemonic, OpKind, Register::*, code_asm::*};
    let b = image.instructions(post)?;
    let bad = "通知编号的原生参数不匹配";
    let selector = b
        .iter()
        .position(|op| {
            op.is_ip_rel_memory_operand() && selectors.contains(&op.ip_rel_memory_address())
        })
        .ok_or(bad)?;
    let call = selector
        + b[selector..]
            .iter()
            .position(|op| op.mnemonic() == Mnemonic::Call)
            .ok_or(bad)?;
    let mut usage = iced_x86::InstructionInfoFactory::new();
    let retained = b[..selector]
        .iter()
        .enumerate()
        .filter_map(|(i, op)| {
            (op.mnemonic() == Mnemonic::Call
                && (op.is_ip_rel_memory_operand() && op.ip_rel_memory_address() == retain
                    || matches!(op.op0_register(), RBX | R12 | R13 | R14 | R15)
                        && b[..i]
                            .iter()
                            .rev()
                            .find(|prior| {
                                usage.info(prior).used_registers().iter().any(|used| {
                                    used.register().full_register() == op.op0_register()
                                        && matches!(
                                            used.access(),
                                            iced_x86::OpAccess::Write
                                                | iced_x86::OpAccess::CondWrite
                                                | iced_x86::OpAccess::ReadWrite
                                                | iced_x86::OpAccess::ReadCondWrite
                                        )
                                })
                            })
                            .is_some_and(|def| {
                                def.is_ip_rel_memory_operand()
                                    && def.ip_rel_memory_address() == retain
                            })))
            .then_some(i)
        })
        .collect::<Vec<_>>();
    let calls = retained.last_chunk::<2>().ok_or(bad)?;
    let input = b[calls[0] - 1];
    if input.mnemonic() != Mnemonic::Mov
        || input.op0_register() != RDI
        || input.op1_kind() != OpKind::Register
        || b[selector - 1].op0_register() != R12
        || b[selector - 1].op1_register() != RAX
        || b[call + 1].op0_register() != RCX
        || b[call + 1].op1_register() != R12
        || b[call + 2].mnemonic() != Mnemonic::Test
        || b[call + 3].mnemonic() != Mnemonic::Jne
    {
        return Err(bad.into());
    }
    let end = b[call + 3].near_branch_target();
    let join = b
        .binary_search_by_key(&end, Instruction::ip)
        .map_err(|_| bad)?;
    let save = b[join];
    if save.mnemonic() != Mnemonic::Mov || save.memory_base() != RBP || save.op1_register() != RCX {
        return Err(bad.into());
    }
    let area = input.ip()..save.next_ip();
    if b.iter().any(|op| {
        !area.contains(&op.ip())
            && (op.is_jcc_short_or_near() || op.is_jmp_short_or_near())
            && (area.start + 1..area.end).contains(&op.near_branch_target())
    }) {
        return Err("通知编号存在额外入口".into());
    }
    let mut c = CodeAssembler::new(64)?;
    c.add_instruction(input)?;
    c.xor(r12d, r12d)?;
    let mut slots = Vec::new();
    for op in &b[selector + 1..call] {
        if op.mnemonic() != Mnemonic::Mov {
            return Err(bad.into());
        }
        if op.op0_kind() == OpKind::Memory && op.memory_base() == RBP {
            if op.op1_register() == RAX {
                let slot = op.memory_displacement64() as i64;
                slots.push(slot);
                c.mov(qword_ptr(rbp + slot), 0)?;
            } else {
                c.add_instruction(*op)?;
            }
        } else if !(op.op0_register() == RDI && op.op1_register() == RAX) {
            return Err(bad.into());
        }
    }
    let mut invoke = c.create_label();
    let mut after = c.create_label();
    c.set_label(&mut invoke)?;
    c.call(target)?;
    c.set_label(&mut after)?;
    c.mov(r12, rax)?;
    for slot in slots {
        c.mov(qword_ptr(rbp + slot), rax)?;
    }
    c.mov(rdi, rax)?;
    c.add_instruction(Instruction::with1(
        Code::Call_rm64,
        super::super::relative(retain),
    )?)?;
    c.mov(qword_ptr(rbp + save.memory_displacement64() as i64), rax)?;
    c.jmp(area.end)?;
    let code = c.assemble_options(
        area.start,
        iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS,
    )?;
    Ok((
        area,
        b[call].ip(),
        code.label_ip(&invoke)?..code.label_ip(&after)?,
        code.inner.code_buffer,
    ))
}
