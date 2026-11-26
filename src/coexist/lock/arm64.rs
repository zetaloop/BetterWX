use crate::{
    Result,
    feature::Edit,
    image::{
        Image,
        arm64::{Assembler, Op, argument, instructions, patch, value},
    },
};
use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use exarmo_aarch64::{BranchKind, Cond, Mnemonic, Operand, Reg};
use std::ops::Range;

fn reg(op: Op, n: usize) -> Option<u8> {
    op.register(n).map(|r| r.num())
}

#[allow(clippy::useless_conversion)]
fn page(image: &Image<'_>, pc: u64, file: u64, save: u8) -> Result<Edit> {
    let mut code = Assembler::new(pc as usize);
    dynasm!(code;.arch aarch64; adrp X(save),extern (file & !4095) as usize; add x0,XSP(save),(file & 4095) as u32);
    patch(image, pc..pc + 8, code)
}

#[allow(clippy::useless_conversion)]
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
    let address = |pair: &[Op]| {
        pair[0].mnemonic() == Mnemonic::Adrp
            && reg(pair[0], 0) == Some(0)
            && pair[1].mnemonic() == Mnemonic::Add
            && reg(pair[1], 0) == Some(0)
            && reg(pair[1], 1) == Some(0)
    };
    if !address(&pre[..2])
        || pre[2].branch().kind != BranchKind::DirectCall
        || pre[3].mnemonic() != Mnemonic::Cbz
        || reg(pre[3], 0) != Some(0)
        || !address(&pre[4..6])
        || value(&b, idx, 1) != Some(1)
        || argument(&b, idx, 1)? != idx - 1
    {
        return Err("无法识别实例锁的文件和独占模式".into());
    }
    let valid = pre[2].branch().target.ok_or("找不到文件有效性读取")?;
    let leaf = instructions(image, &(valid..valid + 16))?;
    if leaf[0].mnemonic() != Mnemonic::Ldr
        || leaf[0].register(0).is_none_or(|r| !matches!(r, Reg::W(_)))
        || reg(leaf[0], 0) == Some(1)
        || leaf[1].mnemonic() != Mnemonic::Cmn
        || reg(leaf[1], 0) != reg(leaf[0], 0)
        || !leaf[1]
            .instruction
            .operands()
            .iter()
            .any(|o| matches!(o, Operand::Imm { value: 1, .. }))
        || leaf[2].mnemonic() != Mnemonic::Cset
        || reg(leaf[2], 0) != Some(0)
        || leaf[2].condition() != Some(Cond::Ne)
        || leaf[3].mnemonic() != Mnemonic::Ret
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
        .filter(|(pc, _)| {
            *pc < pre[2].address && image.literal(function, *pc, 0).ok() == Some(file)
        })
        .collect();
    let [(pc, _)] = assigns[..] else {
        return Err("无法唯一定位锁文件对象赋值".into());
    };
    let k = argument(&b, ((pc - function.start) / 4) as usize, 0)?;
    if k == 0 || !address(&b[k - 1..=k]) || image.literal(function, pre[2].address, 0)? != file {
        return Err("找不到锁文件对象页".into());
    }
    // Cache the repeated file page in a saved register unused by the native function.
    let spare = crate::image::arm64::unused_saved(&b, b[k - 1].address..site)?;
    let mut edits = vec![page(image, b[k - 1].address, file, spare)?];
    let mut code = Assembler::new(pre[0].address as usize);
    // IsValid reads the descriptor and only writes W0, its scratch register and flags.
    dynasm!(code;.arch aarch64; adrp x1,extern (marker & !4095) as usize; add x0,XSP(spare),(file&4095) as u32);
    edits.push(patch(image, pre[0].address..pre[2].address, code)?);
    let mut code = Assembler::new(pre[4].address as usize);
    dynasm!(code;.arch aarch64; add x0,XSP(spare),(file&4095) as u32; ldr x1,[x1,(marker&4095) as u32]; ldrb w1,[x1]);
    edits.push(patch(image, pre[4].address..site, code)?);

    let b = instructions(image, worker)?;
    let call = ((syscall - worker.start) / 4) as usize;
    if value(&b, call, 1) != Some(8) {
        return Err("找不到 F_SETLK 请求".into());
    }
    let vararg = b[..call]
        .iter()
        .rposition(|op| {
            op.mnemonic() == Mnemonic::Str
                && op.memory().is_some_and(|s| s.base == 31 && s.offset == 0)
        })
        .ok_or("找不到 fcntl 可变参数")?;
    let p = reg(b[vararg], 0).ok_or("找不到 flock 寄存器")?;
    let local = argument(&b, vararg, p)?;
    let slot = crate::image::arm64::pointer(&b, vararg, p)?;
    let start = b[..local]
        .iter()
        .position(|op| {
            op.mnemonic() == Mnemonic::Mov
                && reg(*op, 1) == Some(0)
                && op
                    .register(0)
                    .is_some_and(|r| matches!(r, Reg::X(_)) && (19..29).contains(&r.num()))
        })
        .ok_or("找不到文件锁描述符的保存位置")?
        + 1;
    if slot.base != 31
        || !(0..=232).contains(&slot.offset)
        || !b[start..local]
            .iter()
            .any(|op| op.mnemonic() == Mnemonic::Strh && op.memory() == Some(slot.add(20)))
        || !b[start..local]
            .iter()
            .any(|op| op.mnemonic() == Mnemonic::Strh && op.memory() == Some(slot.add(22)))
    {
        return Err("无法定位 flock 的类型和起点".into());
    }
    let a = b[start].address;
    let mut code = Assembler::new(a as usize);
    dynasm!(code;.arch aarch64
        ; lsr x10,x1,32; cmp w10,1; csel x11,x10,xzr,hi; cset w12,hi
        ; stp x11,x12,[sp,slot.offset as i32]
        ; cmp x1,1; cset w8,ne; orr w8,w1,w8,LSL 1
        ; orr w9,wzr,0xaaaaaaaau32; stp w9,w8,[sp,(slot.offset+16) as i32]
    );
    edits.push(patch(image, a..b[local].address, code)?);
    Ok((fd.offset, edits))
}
