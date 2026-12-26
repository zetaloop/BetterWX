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
    use crate::image::x64::{Op, instructions};
    use niceasm::{
        x86,
        x86::{Bitness::Bits64, Block, Mnemonic, Record, Register as R},
    };
    let b = instructions(image, post)?;
    let bad = "通知编号的原生参数不匹配";
    let selector = b
        .iter()
        .position(|op| {
            op.instruction()
                .ip_relative_memory_address()
                .is_some_and(|p| selectors.contains(&p))
        })
        .ok_or(bad)?;
    let call = selector
        + b[selector..]
            .iter()
            .position(|op| op.instruction().flow().is_call())
            .ok_or(bad)?;
    let retained = b[..selector]
        .iter()
        .enumerate()
        .filter_map(|(i, op)| {
            let inst = op.instruction();
            if !inst.flow().is_call() {
                return None;
            }
            let address = if let Some(reg @ (R::RBX | R::R12 | R::R13 | R::R14 | R::R15)) =
                inst.register(0)
            {
                b[..i]
                    .iter()
                    .rfind(|prior| prior.writes(reg))?
                    .instruction()
                    .ip_relative_memory_address()
            } else {
                inst.ip_relative_memory_address()
            };
            (address == Some(retain)).then_some(i)
        })
        .collect::<Vec<_>>();
    let calls = retained.last_chunk::<2>().ok_or(bad)?;
    let input = &b[calls[0] - 1];
    if input.instruction().mnemonic() != Mnemonic::MOV
        || input.instruction().register(0) != Some(R::RDI)
        || input.instruction().register(1).is_none()
        || !b[selector - 1]
            .instruction()
            .operands()
            .eq([R::R12.into(), R::RAX.into()])
        || !b[call + 1]
            .instruction()
            .operands()
            .eq([R::RCX.into(), R::R12.into()])
        || b[call + 2].instruction().mnemonic() != Mnemonic::TEST
        || b[call + 3].instruction().mnemonic() != Mnemonic::JNZ
    {
        return Err(bad.into());
    }
    let end = b[call + 3].instruction().near_branch_target().ok_or(bad)?;
    let join = b.binary_search_by_key(&end, Record::ip).map_err(|_| bad)?;
    let save = &b[join];
    let owner = save
        .memory()
        .filter(|m| m.base == R::RBP)
        .ok_or(bad)?
        .displacement;
    if save.instruction().mnemonic() != Mnemonic::MOV
        || save.instruction().register(1) != Some(R::RCX)
    {
        return Err(bad.into());
    }
    let area = input.ip()..save.end();
    if b.iter().any(|op| {
        !area.contains(&op.ip())
            && op.instruction().flow().is_jump()
            && op
                .instruction()
                .near_branch_target()
                .is_some_and(|t| (area.start + 1..area.end).contains(&t))
    }) {
        return Err("通知编号存在额外入口".into());
    }
    let mut c = Block::new(Bits64);
    c.push(input);
    x86!(c; xor r12d,r12d;);
    let mut slots = Vec::new();
    for op in &b[selector + 1..call] {
        let inst = op.instruction();
        if inst.mnemonic() != Mnemonic::MOV {
            return Err(bad.into());
        }
        if inst.memory_operand_index() == Some(0)
            && let Some(mem) = op.memory().filter(|m| m.base == R::RBP)
        {
            if inst.register(1) == Some(R::RAX) {
                let slot = mem.displacement;
                slots.push(slot);
                x86!(c; mov qword [rbp + {slot}],0;);
            } else {
                c.push(op);
            }
        } else if !inst.operands().eq([R::RDI.into(), R::RAX.into()]) {
            return Err(bad.into());
        }
    }
    let invoke = c.here();
    c.call(target);
    let after = c.here();
    x86!(c; mov r12, rax;);
    for slot in slots {
        x86!(c; mov [rbp + {slot}], rax;);
    }
    x86!(c;
        mov rdi, rax;
        call qword [rip + @{retain}];
        mov [rbp + {owner}], rax;
        jmp @{area.end};
    );
    let (bytes, layout) = c.encode(area.start)?;
    Ok((
        area,
        b[call].ip(),
        layout.label_ip(invoke).ok_or(bad)?..layout.label_ip(after).ok_or(bad)?,
        bytes,
    ))
}
