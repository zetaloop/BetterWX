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
    use niceasm::{
        aarch64,
        aarch64::{Block, Condition, Mnemonic, Register},
    };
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
        .find(|op| op.mnemonic() == Mnemonic::B && op.condition() == Some(Condition::Ne))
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
    let mut code = Block::new();
    // Some implementations only retain the response, not the completion block.
    let completion = if source == 4 { saved } else { Register::XZR };
    aarch64!(code; mov x1, {completion}; bl @{target}; cbz x0, @{exit};);
    Ok((
        start..owned_call.ip() + 4,
        start,
        start + 8,
        code.encode(start)?.0,
    ))
}

fn x64(
    image: &Image<'_>,
    function: &Range<u64>,
    owned: u64,
    selectors: &[u64],
    target: u64,
) -> Result<Code> {
    use crate::image::x64::{Op, instructions};
    use niceasm::{
        x86,
        x86::{Bitness::Bits64, Block, Mnemonic, Record, Register as R},
    };
    let b = instructions(image, function)?;
    let bad = "通知对象的原生取值不匹配";
    let sel = b
        .iter()
        .position(|op| {
            op.instruction()
                .ip_relative_memory_address()
                .is_some_and(|p| selectors.contains(&p))
        })
        .ok_or(bad)?;
    let [select, input, call, pass, retain] =
        b.get(sel..).and_then(|s| s.first_chunk::<5>()).ok_or(bad)?;
    if select.instruction().mnemonic() != Mnemonic::MOV
        || select.instruction().register(0) != Some(R::RSI)
        || input.instruction().mnemonic() != Mnemonic::MOV
        || input.instruction().register(0) != Some(R::RDI)
        || input.memory().is_none_or(|m| m.base != R::RBP)
        || !call.instruction().flow().is_call()
        || !pass
            .instruction()
            .operands()
            .eq([R::RDI.into(), R::RAX.into()])
        || retain.call_target() != Some(owned)
    {
        return Err(bad.into());
    }
    let exit = b[..sel]
        .iter()
        .rev()
        .find(|op| op.instruction().mnemonic() == Mnemonic::JNZ)
        .and_then(|op| op.instruction().near_branch_target())
        .ok_or(bad)?;
    let j = b.binary_search_by_key(&exit, Record::ip).map_err(|_| bad)?;
    let complete = b.get(j + 1).ok_or(bad)?;
    let mut source = *complete.instruction();
    if source.mnemonic() != Mnemonic::MOV
        || source.register(0) != Some(R::RDI)
        || !(source.register(1) == Some(R::R14)
            || complete.memory().is_some_and(|m| m.base == R::RBP))
    {
        return Err(bad.into());
    }
    let mut code = Block::new(Bits64);
    if source == *input.instruction() {
        x86!(code; xor esi, esi;);
    } else {
        source.set_operand(0, R::RSI.into())?;
        code.push(source);
    }
    code.push(input).call(target);
    let after = code.here();
    x86!(code; test rax, rax; jz @{exit};);
    let (bytes, layout) = code.encode(select.ip())?;
    Ok((
        select.ip()..retain.end(),
        call.ip(),
        layout.label_ip(after).ok_or(bad)?,
        bytes,
    ))
}
