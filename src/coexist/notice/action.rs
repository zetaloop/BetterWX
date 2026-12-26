use super::*;
use crate::image::arm64::{self, Op};

pub(super) fn prepare(
    image: &Image<'_>,
    function: &Range<u64>,
    origin: &Origin,
    imports: &Symbols,
    target: u64,
) -> Result<Edit> {
    let (base, bytes) = image.section("__stubs")?;
    let owned = objc::import(
        imports,
        &(base..base + bytes.len() as u64),
        "_objc_retainAutoreleasedReturnValue",
        true,
    )?;
    let selector = objc::selectors(image, image.chained_pointers()?, "notification")?;
    let (area, old_call, call_end, mut code) =
        if image.architecture() == object::Architecture::Aarch64 {
            aarch64(image, function, origin.send, owned, &selector, target)?
        } else {
            x64(image, function, owned, &selector, target)?
        };
    let rows = image.exception_sites(function.start)?;
    let state = |pc| {
        rows.iter()
            .find(|row| row.range.contains(&pc))
            .map(|row| (row.landing, row.action))
    };
    if state(old_call).is_none_or(|(landing, _)| landing == 0)
        || state(old_call) != state(call_end - 1)
    {
        return Err("通知来源判断的异常清理不匹配".into());
    }
    let length = (area.end - area.start) as usize;
    if code.len() > length {
        return Err("通知来源判断超出原调用位置".into());
    }
    if image.architecture() == object::Architecture::Aarch64 {
        while code.len() < length {
            code.extend(0xd503201fu32.to_le_bytes());
        }
    } else {
        code.resize(length, 0x90);
    }
    let start = image.offset(area.start)?;
    Ok(Edit {
        range: start..start + length,
        bytes: code,
    })
}

type Code = (Range<u64>, u64, u64, Vec<u8>);

fn aarch64(
    image: &Image<'_>,
    function: &Range<u64>,
    send: u64,
    owned: u64,
    selectors: &[u64],
    target: u64,
) -> Result<Code> {
    use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
    use niceasm::aarch64::Mnemonic;
    let body = arm64::instructions(image, function)?;
    let bad = "通知对象的原生取值不匹配";
    let i = (0..body.len())
        .find(|&i| {
            objc::arm_selector(image, &body, i, send).is_some_and(|slot| selectors.contains(&slot))
        })
        .ok_or(bad)?;
    let owned_call = body.get(i + 2).ok_or(bad)?;
    if body[i + 1].word() != 0xaa1d03fd || owned_call.instruction().branch_target() != Some(owned) {
        return Err(bad.into());
    }
    let exit = body[..i]
        .iter()
        .rev()
        .find(|op| op.word() & 0xff00001f == 0x54000001)
        .and_then(|op| op.instruction().branch_target())
        .ok_or(bad)?;
    let j = body
        .binary_search_by_key(&exit, |op| op.ip())
        .map_err(|_| bad)?;
    let release = body[j];
    if release.mnemonic() != Mnemonic::MOV || release.reg(0) != Some(0) {
        return Err(bad.into());
    }
    let saved = release.register(1).ok_or(bad)?;
    let source = unique(
        body[..i].iter().filter_map(|op| {
            (op.mnemonic() == Mnemonic::MOV && op.register(0) == Some(saved))
                .then(|| op.register(1))
                .flatten()
                .map(|r| r.number())
                .filter(|r| matches!(r, 3 | 4))
        }),
        "通知参数",
    )?;
    let start = body[i].ip();
    let mut code = arm64::Assembler::new(start as usize);
    // Some implementations only retain the response, not the completion block.
    if source == 4 {
        code.push_u32(release.word() | 1);
    } else {
        dynasm!(code;.arch aarch64;mov x1,xzr);
    }
    dynasm!(code;.arch aarch64;bl extern target as usize;cbz x0,extern exit as usize);
    Ok((
        start..owned_call.ip() + 4,
        start,
        start + 8,
        code.finalize()?,
    ))
}

fn x64(
    image: &Image<'_>,
    function: &Range<u64>,
    owned: u64,
    selectors: &[u64],
    target: u64,
) -> Result<Code> {
    use iced_x86::{BlockEncoderOptions, Instruction, Mnemonic, OpKind, Register::*, code_asm::*};
    let b = image.instructions(function)?;
    let bad = "通知对象的原生取值不匹配";
    let sel = b
        .iter()
        .position(|op| {
            op.is_ip_rel_memory_operand() && selectors.contains(&op.ip_rel_memory_address())
        })
        .ok_or(bad)?;
    let [select, input, call, pass, retain] = b.get(sel..sel + 5).ok_or(bad)? else {
        return Err(bad.into());
    };
    if select.mnemonic() != Mnemonic::Mov
        || select.op0_register() != RSI
        || input.mnemonic() != Mnemonic::Mov
        || input.op0_register() != RDI
        || input.memory_base() != RBP
        || call.mnemonic() != Mnemonic::Call
        || pass.op0_register() != RDI
        || pass.op1_register() != RAX
        || !retain.is_call_near()
        || retain.near_branch_target() != owned
    {
        return Err(bad.into());
    }
    let exit = b[..sel]
        .iter()
        .rev()
        .find(|op| op.mnemonic() == Mnemonic::Jne)
        .ok_or(bad)?
        .near_branch_target();
    let j = b
        .binary_search_by_key(&exit, Instruction::ip)
        .map_err(|_| bad)?;
    let mut complete = *b.get(j + 1).ok_or(bad)?;
    if complete.mnemonic() != Mnemonic::Mov
        || complete.op0_register() != RDI
        || !(complete.op1_register() == R14
            || complete.op1_kind() == OpKind::Memory && complete.memory_base() == RBP)
    {
        return Err(bad.into());
    }
    let mut code = CodeAssembler::new(64)?;
    let mut after = code.create_label();
    if complete == *input {
        code.xor(esi, esi)?;
    } else {
        complete.set_op0_register(RSI);
        code.add_instruction(complete)?;
    }
    code.add_instruction(*input)?;
    code.call(target)?;
    code.set_label(&mut after)?;
    code.test(rax, rax)?;
    code.je(exit)?;
    let code = code.assemble_options(
        select.ip(),
        BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS,
    )?;
    Ok((
        select.ip()..retain.next_ip(),
        call.ip(),
        code.label_ip(&after)?,
        code.inner.code_buffer,
    ))
}
