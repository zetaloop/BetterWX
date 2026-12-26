use super::body::{address, rewrite};
use super::*;
use crate::image::arm64::{Op, argument, instructions, pointer};
use niceasm::{
    aarch64,
    aarch64::{Mnemonic, Record, Register, RegisterClass},
};

fn find_call(b: &[Record], target: u64) -> Result<usize> {
    unique(
        b.iter()
            .enumerate()
            .filter_map(|(i, o)| (o.call_target() == Some(target)).then_some(i))
            .collect(),
        "贴图转换调用",
    )
}
pub(super) fn encoder(image: &Image<'_>, f: &Range<u64>) -> Result<Vec<Edit>> {
    let b = &instructions(image, f)?;
    let guard = unique(
        b.windows(2)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[0].word() == 0x71000c3f && w[1].word() & 0xff00001f == 0x54000001).then_some(i)
            })
            .collect(),
        "WXGF 编码类型",
    )?;
    let fail = b[guard + 1]
        .instruction()
        .branch_target()
        .ok_or("WXGF 拒绝分支")?;
    let init = unique(
        b.windows(4)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[0].mnemonic() == Mnemonic::ADRP
                    && w[1].mnemonic() == Mnemonic::LDR
                    && w[2].mnemonic() == Mnemonic::STR
                    && w[3].mnemonic() == Mnemonic::STR
                    && w[2].memory().is_some_and(|s| s.base == 31 && s.offset == 0)
                    && w[1].word() >> 22 == 0xf7)
                    .then_some(i)
            })
            .collect(),
        "WXGF 选项初始化",
    )?;
    let retry = b
        .iter()
        .skip(init + 4)
        .find(|o| {
            o.mnemonic() == Mnemonic::LDR
                && o.word() >> 22 == 0xf7
                && o.memory().is_some_and(|s| s.base == 31 && s.offset == 0)
        })
        .ok_or("找不到重试选项")?;
    let idx = unique(
        b.iter()
            .enumerate()
            .filter_map(|(i, o)| {
                (o.mnemonic() == Mnemonic::LDADDAL && o.word() >> 30 == 2).then_some(i)
            })
            .collect(),
        "编码缓冲释放",
    )?;
    let start = idx - 3;
    let skip = b[start + 1]
        .instruction()
        .branch_target()
        .ok_or("缺少编码返回")?;
    if b[start].mnemonic() != Mnemonic::LDUR
        || b[start + 1].mnemonic() != Mnemonic::CBZ
        || b[idx + 4].mnemonic() != Mnemonic::BL
        || b[idx + 5].instruction().branch_target() != Some(skip)
    {
        return Err("WXGF 编码缓冲清理不同".into());
    }
    let slot = b[start].memory().ok_or("缺少编码缓冲")?;
    let clean = image
        .exception_sites(f.start)?
        .iter()
        .map(|s| s.landing)
        .filter(|a| *a != 0)
        .min()
        .ok_or("缺少编码清理")?;
    let drop = unique(
        image
            .calls(f)?
            .into_iter()
            .filter(|(a, _)| {
                *a >= clean && pointer(b, ((a - f.start) / 4) as usize, 0).is_ok_and(|p| p == slot)
            })
            .map(|(_, t)| t)
            .filter(|t| {
                image
                    .function(*t)
                    .ok()
                    .flatten()
                    .and_then(|r| image.calls(&r).ok())
                    .is_some_and(|cc| {
                        cc.iter().map(|(_, a)| Some(*a)).eq([
                            b[idx + 3].instruction().branch_target(),
                            b[idx + 4].instruction().branch_target(),
                        ])
                    })
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect(),
        "编码缓冲析构",
    )?;
    rewrite(image, f, b, |i, code, labels| {
        if i == guard {
            code.push(b[init]).push(b[init + 1]);
            let fail = labels.targets(fail).next().ok_or("WXGF 拒绝分支")?;
            aarch64!(code;
                cmp w1, #3;
                b.eq @ready;
                cmp w1, #1;
                b.ne @{fail};
                mov w8, #3;
                fmov s0, w8;
                @ready:;
            );
            code.push(b[init + 2]);
            return Ok(Some(guard + 2));
        }
        if i == init {
            code.push(retry);
            return Ok(Some(init + 3));
        }
        if i == start {
            address(code, slot, Register::X0)?;
            let skip = labels.targets(skip).next().ok_or("缺少编码返回")?;
            aarch64!(code; bl @{drop}; b @{skip};);
            return Ok(Some(idx + 6));
        }
        Ok(None)
    })
}

pub(super) fn convert(image: &Image<'_>, f: &Range<u64>, encoder: u64) -> Result<Vec<Edit>> {
    let b = &instructions(image, f)?;
    let call = find_call(b, encoder)?;
    let dst = unique(
        b[..b
            .iter()
            .position(|i| i.call_target().is_some())
            .ok_or("缺少目标路径")?]
            .iter()
            .filter(|i| i.mnemonic() == Mnemonic::MOV && i.reg(1) == Some(1))
            .filter_map(|i| i.reg(0))
            .collect(),
        "编码目标路径",
    )?;
    let mode = argument(b, call, 1)?;
    if b[mode].word() != 0x52800061 {
        return Err("编码原格式不是 JPEG".into());
    }
    let addref = b[..call]
        .iter()
        .rposition(|o| o.mnemonic() == Mnemonic::LDADD)
        .ok_or("输入数据未增加引用")?;
    let get = b[..addref]
        .iter()
        .rposition(|o| o.mnemonic() == Mnemonic::CBZ || o.mnemonic() == Mnemonic::CBNZ)
        .ok_or("找不到输入数据分支")?;
    let src = b[get - 1].memory().ok_or("编码原始数据位置")?;
    let temp = pointer(b, call, 0)?;
    let end = b[call + 2]
        .instruction()
        .branch_target()
        .ok_or("缺少临时输入释放分支")?;
    let ei = ((end - f.start) / 4) as usize;
    if get >= addref
        || b[call + 1].memory() != Some(temp)
        || b[call + 2].mnemonic() != Mnemonic::CBZ
        || !b[call + 2..ei]
            .iter()
            .any(|op| op.mnemonic() == Mnemonic::LDADDAL)
    {
        return Err("无法识别临时编码输入释放".into());
    }
    let arg = argument(b, call, 0)?;
    let copy = b[addref + 1].memory().ok_or("缺少输入数据转移")?;
    if copy != temp || arg <= addref || b[get - 1].register(0) != b[addref + 1].register(0) {
        return Err("编码输入和临时对象不同".into());
    }
    let sites = image.exception_sites(f.start)?;
    let site = sites
        .iter()
        .find(|s| s.range.contains(&b[call].ip()))
        .ok_or("缺少编码异常清理")?;
    let landing = ((site.landing - f.start) / 4) as usize;
    let dest = b[landing + 2]
        .instruction()
        .branch_target()
        .ok_or("找不到临时数据异常清理")?;
    let first = ((dest - f.start) / 4) as usize;
    if b[landing].mnemonic() != Mnemonic::MOV
        || b[landing + 2].mnemonic() != Mnemonic::B
        || pointer(b, landing + 2, 0)? != temp
        || b[first].call_target().is_none()
        || pointer(b, first + 2, 0)? != src
        || b[first].instruction().branch_target() != b[first + 2].instruction().branch_target()
    {
        return Err("编码源与临时数据的清理不同".into());
    }
    let dst = Register::new(RegisterClass::X, dst).ok_or("缺少目标路径")?;
    rewrite(image, f, b, |i, code, labels| {
        if i == get + 1 {
            return Ok(Some(addref + 2));
        }
        if i == arg {
            address(code, src, Register::X0)?;
            return Ok(Some(i + 1));
        }
        if i == mode {
            aarch64!(code;
                mov w1, #3;
                ldrsb x9, [{dst}, #23];
                mov x10, {dst};
                tbz x9, #63, @size;
                ldp x10,x9,[{dst}];
                @size: cmp x9, #4;
                b.lo @ready;
                add x10,x10,x9;
                ldur w9,[x10,-4];
                mov w10, #0x672e;
                movk w10, #0x6669, lsl #16;
                cmp w9, w10;
                b.ne @ready;
                mov w1,#1;
                @ready: nop;
            );
            return Ok(Some(i + 1));
        }
        if i == call + 1 {
            return Ok(Some(ei));
        }
        if i == landing + 1 {
            code.branch(Mnemonic::B, labels.label(first + 1));
            return Ok(Some(landing + 3));
        }
        Ok(None)
    })
}
