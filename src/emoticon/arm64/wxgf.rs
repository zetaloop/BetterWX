use super::body::Body;
use super::*;
use crate::image::arm64::{Op, argument, pointer};
use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use exarmo_aarch64::{BranchKind, Mnemonic};

fn find_call(b: &[Op], target: u64) -> Result<usize> {
    unique(
        b.iter()
            .enumerate()
            .filter_map(|(i, o)| {
                (o.branch().target == Some(target) && o.branch().kind == BranchKind::DirectCall)
                    .then_some(i)
            })
            .collect(),
        "贴图转换调用",
    )
}
pub(super) fn encoder(image: &Image<'_>, f: &Range<u64>) -> Result<Vec<Edit>> {
    let mut out = Body::new(image, f)?;
    let b = &out.ops;
    let guard = unique(
        b.windows(2)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[0].word == 0x71000c3f && w[1].word & 0xff00001f == 0x54000001).then_some(i)
            })
            .collect(),
        "WXGF 编码类型",
    )?;
    let fail = b[guard + 1].branch().target.ok_or("WXGF 拒绝分支")?;
    let init = unique(
        b.windows(4)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[0].mnemonic() == Mnemonic::Adrp
                    && w[1].mnemonic() == Mnemonic::Ldr
                    && w[2].mnemonic() == Mnemonic::Str
                    && w[3].mnemonic() == Mnemonic::Str
                    && w[2].memory().is_some_and(|s| s.base == 31 && s.offset == 0)
                    && w[1].word >> 22 == 0xf7)
                    .then_some(i)
            })
            .collect(),
        "WXGF 选项初始化",
    )?;
    let retry = b
        .iter()
        .skip(init + 4)
        .find(|o| {
            o.mnemonic() == Mnemonic::Ldr
                && o.word >> 22 == 0xf7
                && o.memory().is_some_and(|s| s.base == 31 && s.offset == 0)
        })
        .ok_or("找不到重试选项")?
        .word;
    let w = b[init].word;
    let imm = (((w >> 29) & 3) | (((w >> 5) & 0x7ffff) << 2)) as i32;
    let page = (b[init].address >> 12) as i64 + i64::from((imm << 11) >> 11);
    let diff = (page - (out.origin() >> 12) as i64) as u32;
    let pageword = (w & !0x60ffffe0) | ((diff & 3) << 29) | (((diff >> 2) & 0x7ffff) << 5);
    let idx = unique(
        b.iter()
            .enumerate()
            .filter_map(|(i, o)| {
                (o.mnemonic() == Mnemonic::Ldaddal && o.word >> 30 == 2).then_some(i)
            })
            .collect(),
        "编码缓冲释放",
    )?;
    let start = idx - 3;
    let skip = b[start + 1].branch().target.ok_or("缺少编码返回")?;
    if b[start].mnemonic() != Mnemonic::Ldur
        || b[start + 1].mnemonic() != Mnemonic::Cbz
        || b[idx + 4].mnemonic() != Mnemonic::Bl
        || b[idx + 5].branch().target != Some(skip)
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
                        cc.iter()
                            .map(|(_, a)| Some(*a))
                            .eq([b[idx + 3].branch().target, b[idx + 4].branch().target])
                    })
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect(),
        "编码缓冲析构",
    )?;
    let mut c = out.code();
    c.push_u32(pageword);
    c.push_u32(b[init + 1].word);
    dynasm!(c; .arch aarch64
        ; cmp w1, 3
        ; b.eq >ready
        ; cmp w1, 1
        ; b.ne extern fail as usize
        ; mov w8, 3
        ; fmov s0, w8
        ; ready:
    );
    c.push_u32(b[init + 2].word);
    let mut d = out.code();
    d.push_u32(retry);
    let mut release = out.code();
    slot.address(&mut release, 0);
    dynasm!(release; .arch aarch64
        ; bl extern drop as usize
        ; b extern skip as usize
    );
    out.replace(guard..guard + 2, c)?;
    out.replace(init..init + 3, d)?;
    out.replace(start..idx + 6, release)?;
    out.finish()
}
#[allow(clippy::useless_conversion)]
pub(super) fn convert(image: &Image<'_>, f: &Range<u64>, encoder: u64) -> Result<Vec<Edit>> {
    let mut out = Body::new(image, f)?;
    let b = &out.ops;
    let call = find_call(b, encoder)?;
    let dst = unique(
        b[..b
            .iter()
            .position(|i| i.branch().kind == BranchKind::DirectCall)
            .ok_or("缺少目标路径")?]
            .iter()
            .filter(|i| {
                i.mnemonic() == Mnemonic::Mov && i.register(1).is_some_and(|r| r.num() == 1)
            })
            .filter_map(|i| i.register(0).map(|r| r.num()))
            .collect(),
        "编码目标路径",
    )?;
    let mode = argument(b, call, 1)?;
    if b[mode].word != 0x52800061 {
        return Err("编码原格式不是 JPEG".into());
    }
    let addref = b[..call]
        .iter()
        .rposition(|o| o.mnemonic() == Mnemonic::Ldadd)
        .ok_or("输入数据未增加引用")?;
    let get = b[..addref]
        .iter()
        .rposition(|o| o.mnemonic() == Mnemonic::Cbz || o.mnemonic() == Mnemonic::Cbnz)
        .ok_or("找不到输入数据分支")?;
    let src = b[get - 1].memory().ok_or("编码原始数据位置")?;
    let temp = pointer(b, call, 0)?;
    let end = b[call + 2].branch().target.ok_or("缺少临时输入释放分支")?;
    let ei = ((end - f.start) / 4) as usize;
    if get >= addref
        || b[call + 1].memory() != Some(temp)
        || b[call + 2].mnemonic() != Mnemonic::Cbz
        || !b[call + 2..ei]
            .iter()
            .any(|op| op.mnemonic() == Mnemonic::Ldaddal)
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
        .find(|s| s.range.contains(&b[call].address))
        .ok_or("缺少编码异常清理")?;
    let landing = ((site.landing - f.start) / 4) as usize;
    let dest = b[landing + 2]
        .branch()
        .target
        .ok_or("找不到临时数据异常清理")?;
    let first = ((dest - f.start) / 4) as usize;
    if b[landing].mnemonic() != Mnemonic::Mov
        || b[landing + 2].mnemonic() != Mnemonic::B
        || pointer(b, landing + 2, 0)? != temp
        || b[first].branch().kind != BranchKind::DirectCall
        || pointer(b, first + 2, 0)? != src
        || b[first].branch().target != b[first + 2].branch().target
    {
        return Err("编码源与临时数据的清理不同".into());
    }
    let setup = out.code();
    let mut thrown = out.code();
    let target = b[first + 1].address;
    dynasm!(thrown; .arch aarch64; b extern target as usize);
    let mut source = out.code();
    src.address(&mut source, 0);
    let mut choose = out.code();
    dynasm!(choose; .arch aarch64
        ; mov w1, 3
        ; ldrsb x9, [X(dst), 23]
        ; mov x10, X(dst
    );tbz x9,63,>size;ldp x10,x9,[X(dst)];size:;cmp x9,4;b.lo >ready;add x10,x10,x9;ldur w9,[x10,-4];mov w10,0x672e;movk w10,0x6669,LSL 16;cmp w9,w10;b.ne >ready;mov w1,1;ready:;nop);
    let empty = out.code();
    out.replace(get + 1..addref + 2, setup)?;
    out.replace(arg..arg + 1, source)?;
    out.replace(mode..mode + 1, choose)?;
    out.replace(call + 1..ei, empty)?;
    out.replace(landing + 1..landing + 3, thrown)?;
    out.finish()
}
