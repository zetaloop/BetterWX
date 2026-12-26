use crate::{
    Result,
    feature::Edit,
    image::{
        Image,
        arm64::{Op, argument, instructions, padded, value},
    },
};
use niceasm::{
    aarch64,
    aarch64::{Block, Condition, Mnemonic, Operand, Record, RegisterClass},
};
use std::ops::Range;

pub(super) fn acquire(
    image: &Image<'_>,
    function: &Range<u64>,
    site: u64,
    file: u64,
    marker: u64,
    worker: &Range<u64>,
    syscall: u64,
) -> Result<(i64, Vec<Edit>)> {
    let b = instructions(image, function)?;
    let idx = ((site - function.start) / 4) as usize;
    let pre = b
        .get(..idx)
        .and_then(|s| s.last_chunk::<7>())
        .ok_or("找不到锁文件有效性检查")?;
    let address = |pair: &[Record]| {
        pair[0].mnemonic() == Mnemonic::ADRP
            && pair[0].reg(0) == Some(0)
            && pair[1].mnemonic() == Mnemonic::ADD
            && pair[1].reg(0) == Some(0)
            && pair[1].reg(1) == Some(0)
    };
    if !address(&pre[..2])
        || pre[2].call_target().is_none()
        || pre[3].mnemonic() != Mnemonic::CBZ
        || pre[3].reg(0) != Some(0)
        || !address(&pre[4..6])
        || value(&b, idx, 1) != Some(1)
        || argument(&b, idx, 1)? != idx - 1
    {
        return Err("无法识别实例锁的文件和独占模式".into());
    }
    let valid = pre[2]
        .instruction()
        .branch_target()
        .ok_or("找不到文件有效性读取")?;
    let leaf = instructions(image, &(valid..valid + 16))?;
    if leaf[0].mnemonic() != Mnemonic::LDR
        || leaf[0]
            .register(0)
            .is_none_or(|r| r.class() != RegisterClass::W)
        || leaf[0].reg(0) == Some(1)
        || leaf[1].mnemonic() != Mnemonic::CMN
        || leaf[1].reg(0) != leaf[0].reg(0)
        || leaf[1].instruction().preferred().operand(1) != Some(Operand::Immediate(1))
        || leaf[2].mnemonic() != Mnemonic::CSET
        || leaf[2].reg(0) != Some(0)
        || leaf[2].condition() != Some(Condition::Ne)
        || leaf[3].mnemonic() != Mnemonic::RET
    {
        return Err("无法识别文件描述符有效性判断".into());
    }
    let fd = leaf[0]
        .memory()
        .filter(|s| s.base == 0)
        .ok_or("找不到锁文件描述符")?;
    let assigns: Vec<_> = image
        .calls(function)?
        .into_iter()
        .filter(|(pc, _)| *pc < pre[2].ip() && image.literal(function, *pc, 0).ok() == Some(file))
        .collect();
    let [(pc, _)] = assigns[..] else {
        return Err("无法唯一定位锁文件对象赋值".into());
    };
    let k = argument(&b, ((pc - function.start) / 4) as usize, 0)?;
    if k == 0 || !address(&b[k - 1..=k]) || image.literal(function, pre[2].ip(), 0)? != file {
        return Err("找不到锁文件对象页".into());
    }
    // Cache the repeated file page in a saved register unused by the native function.
    let spare = crate::image::arm64::unused_saved(&b, b[k - 1].ip()..site)?;
    let pc = b[k - 1].ip();
    let mut code = Block::new();
    aarch64!(code; adrp {spare}, @{file}; add x0, {spare}, :lo12:@{file};);
    let mut edits = vec![padded(image, pc..pc + 8, code.encode(pc)?.0)?];
    let mut code = Block::new();
    // IsValid reads the descriptor and only writes W0, its scratch register and flags.
    aarch64!(code; adrp x1, @{marker}; add x0, {spare}, :lo12:@{file};);
    edits.push(padded(
        image,
        pre[0].ip()..pre[2].ip(),
        code.encode(pre[0].ip())?.0,
    )?);
    let mut code = Block::new();
    aarch64!(code;
        add x0, {spare}, :lo12:@{file};
        ldr x1, [x1, :lo12:@{marker}];
        ldrb w1, [x1];
    );
    edits.push(padded(
        image,
        pre[4].ip()..site,
        code.encode(pre[4].ip())?.0,
    )?);

    let b = instructions(image, worker)?;
    let call = ((syscall - worker.start) / 4) as usize;
    if value(&b, call, 1) != Some(8) {
        return Err("找不到 F_SETLK 请求".into());
    }
    let vararg = b[..call]
        .iter()
        .rposition(|op| {
            op.mnemonic() == Mnemonic::STR
                && op.memory().is_some_and(|s| s.base == 31 && s.offset == 0)
        })
        .ok_or("找不到 fcntl 可变参数")?;
    let p = b[vararg].reg(0).ok_or("找不到 flock 寄存器")?;
    let local = argument(&b, vararg, p)?;
    let slot = crate::image::arm64::pointer(&b, vararg, p)?;
    let start = b[..local]
        .iter()
        .position(|op| {
            op.mnemonic() == Mnemonic::MOV
                && op.reg(1) == Some(0)
                && op.register(0).is_some_and(|r| {
                    r.class() == RegisterClass::X && (19..29).contains(&r.number())
                })
        })
        .ok_or("找不到文件锁描述符的保存位置")?
        + 1;
    if slot.base != 31
        || !(0..=232).contains(&slot.offset)
        || !b[start..local]
            .iter()
            .any(|op| op.mnemonic() == Mnemonic::STRH && op.memory() == Some(slot.add(20)))
        || !b[start..local]
            .iter()
            .any(|op| op.mnemonic() == Mnemonic::STRH && op.memory() == Some(slot.add(22)))
    {
        return Err("无法定位 flock 的类型和起点".into());
    }
    let a = b[start].ip();
    let mut code = Block::new();
    aarch64!(code;
        lsr x10, x1, #32;
        cmp w10, #1;
        csel x11, x10, xzr, hi;
        cset w12, hi;
        stp x11, x12, [sp, #{slot.offset}];
        cmp x1, #1;
        cset w8, ne;
        orr w8, w1, w8, lsl #1;
        orr w9, wzr, #0xaaaaaaaa;
        stp w9, w8, [sp, #{slot.offset + 16}];
    );
    edits.push(padded(image, a..b[local].ip(), code.encode(a)?.0)?);
    Ok((fd.offset, edits))
}
