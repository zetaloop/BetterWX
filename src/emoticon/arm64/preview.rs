use super::*;
use crate::image::arm64::{Assembler, Op, instructions, patch, value};
use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use exarmo_aarch64::{BranchKind, Mnemonic};
use std::collections::BTreeSet;

fn direct(op: &Op) -> Option<u64> {
    (op.branch().kind == BranchKind::DirectCall)
        .then(|| op.branch().target)
        .flatten()
}
fn reg(op: &Op, n: usize) -> Option<u8> {
    op.register(n).map(|r| r.num())
}
fn position(body: &[Op], address: u64) -> Result<usize> {
    body.binary_search_by_key(&address, |i| i.address)
        .map_err(|_| "找不到预览指令".into())
}
#[allow(clippy::useless_conversion)]
pub(super) fn preview(
    image: &Image<'_>,
    refs: &References,
    found: &Functions,
    f: &Range<u64>,
    loader: u64,
) -> Result<Vec<Edit>> {
    let b = instructions(image, f)?;
    let at = unique(
        b.iter()
            .enumerate()
            .filter_map(|(i, op)| (direct(op) == Some(loader)).then_some(i))
            .collect(),
        "图片预览对象构造",
    )?;
    let (bind, binding) = b
        .iter()
        .enumerate()
        .skip(at + 1)
        .find_map(|(i, op)| Some((i, direct(op)?)))
        .ok_or("找不到预览绑定")?;
    let ty = unique(
        b[..at]
            .iter()
            .enumerate()
            .filter_map(|(i, op)| {
                let t = direct(op)?;
                let r = image.function(t).ok()??;
                let ib = instructions(image, &r).ok()?;
                let mut fields = ib
                    .iter()
                    .take_while(|op| direct(op).is_none())
                    .filter_map(|op| {
                        let slot = op.memory()?;
                        (op.mnemonic() == Mnemonic::Str
                            && op.word >> 22 == 0x2e4
                            && reg(op, 0) == Some(1)
                            && slot.base == 0)
                            .then_some(slot.offset)
                    });
                Some((i, t, fields.next()?))
            })
            .collect(),
        "预览类型设置",
    )?;
    let (type_idx, type_fn, kind) = ty;
    let mut setters = BTreeSet::new();
    for caller in refs.get(type_fn).into_iter().flatten() {
        let ib = instructions(image, caller)?;
        if !ib
            .iter()
            .enumerate()
            .any(|(i, op)| direct(op) == Some(type_fn) && value(&ib, i, 1) == Some(3))
        {
            continue;
        }
        for target in ib.iter().filter_map(direct) {
            let Some(range) = image.function(target)? else {
                continue;
            };
            if range.start != target {
                continue;
            }
            let method = instructions(image, &range)?;
            if method.first().is_some_and(|op| {
                op.memory().is_some_and(|s| {
                    s.base == 1
                        && ((op.mnemonic() == Mnemonic::Ldr && s.offset == 8)
                            || (op.mnemonic() == Mnemonic::Ldp && s.offset == 0))
                })
            }) && method.windows(2).any(|w| {
                w[0].mnemonic() == Mnemonic::Ldr
                    && ((w[1].mnemonic() == Mnemonic::Str && w[1].word >> 22 == 0xf6)
                        || w[1].mnemonic() == Mnemonic::Stp)
                    && w[0].memory().zip(w[1].memory()).is_some_and(|(a, b)| {
                        a.base == 0 && b.base == 0 && a.offset == b.offset + 8
                    })
            }) {
                setters.insert(target);
            }
        }
    }
    let setter = unique(setters.into_iter().collect(), "表情预览绑定")?;
    let menu = unique(found[MENU].keys().copied().collect(), "贴图菜单")?;
    let (vt, _) = table(image, menu, refs)?;
    let ctor = unique(
        refs.get(vt)
            .into_iter()
            .flatten()
            .filter(|r| found[CONSTRUCT].contains_key(&r.start))
            .map(|r| (r.start, r.clone()))
            .collect::<BTreeMap<_, _>>()
            .into_values()
            .collect(),
        "贴图构造",
    )?;
    let metadata = unique(found[INFO].keys().copied().collect(), "贴图信息")?;
    let mut makers = BTreeSet::new();
    for (_, target) in image.calls(&ctor)? {
        if let Some(r) = image.function(target)?
            && r.start == target
            && image.calls(&r)?.iter().any(|(_, t)| *t == metadata)
        {
            makers.insert(target);
        }
    }
    let info = unique(makers.into_iter().collect(), "消息贴图信息构造")?;
    let (begin, msg) = b[..type_idx]
        .iter()
        .enumerate()
        .rev()
        .find_map(|(i, op)| {
            let s = op.memory()?;
            (op.mnemonic() == Mnemonic::Ldr
                && reg(op, 0) == Some(8)
                && s.offset == 8
                && b[i + 1].word == 0x71000d1f)
                .then_some((i, s.base))
        })
        .ok_or("找不到预览分类的消息字段")?;
    let finish = b[begin..type_idx]
        .iter()
        .find_map(|op| {
            (op.mnemonic() == Mnemonic::B
                && op.branch().kind == BranchKind::Direct
                && op.condition().is_none())
            .then(|| op.branch().target)
            .flatten()
        })
        .ok_or("找不到预览类型参数")?;
    let finish = position(&b, finish)?;
    if !b[begin..finish]
        .iter()
        .any(|op| op.mnemonic() == Mnemonic::Ccmp)
        || b[finish - 1].mnemonic() != Mnemonic::Cset
    {
        return Err("预览类型计算不符".into());
    }
    let mut c = Assembler::new(b[begin].address as usize);
    dynasm!(c; .arch aarch64
        ; ldp w8, w9, [X(msg), 8]
        ; sub w10, w8, 43
        ; cmp w10, 2
        ; cset w1, lo
        ; cmp w8, 49
        ; ccmp w9, 4, 0, eq
        ; cinc w1, w1, eq
        ; cmp w8, 49
        ; ccmp w9, 8, 0, eq
        ; mov w10, 47
        ; ccmp w8, w10, 4, ne
        ; mov w10, 3
        ; csel w1, w10, w1, eq
    );
    let mut out = vec![patch(image, b[begin].address..b[finish].address, c)?];
    let (from, to) = (
        b[at + 1].memory().ok_or("缺少结果读取")?,
        b[at + 2].memory().ok_or("缺少结果保存")?,
    );
    if b[at + 1].mnemonic() != Mnemonic::Ldr
        || b[at + 2].mnemonic() != Mnemonic::Str
        || reg(&b[at + 1], 0) != reg(&b[at + 2], 0)
        || from.base != 31
        || to.base != 31
        || b[at + 3].mnemonic() != Mnemonic::Stp
        || b[at + 3]
            .memory()
            .is_none_or(|s| s.base != 31 || s.offset != from.offset)
        || reg(&b[at + 3], 0) != Some(31)
        || reg(&b[at + 3], 1) != Some(31)
    {
        return Err("预览结果移动不符".into());
    }
    let outarg = crate::image::arm64::argument(&b, at, 8)?;
    let mut c = Assembler::new(b[outarg].address as usize);
    to.address(&mut c, 8);
    out.push(patch(image, b[outarg].address..b[outarg].address + 4, c)?);
    out.push(patch(
        image,
        b[at + 1].address..b[at + 3].address,
        Assembler::new(b[at + 1].address as usize),
    )?);
    let item = reg(&b[bind - 1], 1).ok_or("缺少预览条目寄存器")?;
    let cleanup = unique(
        b.windows(2)
            .enumerate()
            .skip(bind)
            .filter_map(|(i, w)| {
                (w[0].mnemonic() == Mnemonic::Ldr
                    && w[0]
                        .memory()
                        .is_some_and(|s| s.base == from.base && s.offset == from.offset + 8)
                    && w[1].mnemonic() == Mnemonic::Cbz
                    && reg(&w[0], 0) == reg(&w[1], 0))
                .then_some(i)
            })
            .collect(),
        "已移动结果的清理",
    )?;
    let start = b[cleanup].address;
    let end = b[cleanup + 1].branch().target.ok_or("找不到预览清理结束")?;
    let build = start + 4;
    let bind_entry = start + 24;
    let mut c = Assembler::new(start as usize);
    dynasm!(c; .arch aarch64
        ; b extern end as usize
        ; ldr w9, [X(item), kind as u32]
        ; cmp w9, 3
        ; b.ne extern loader as usize
        ; mov x0, X(msg
    );b extern info as usize;ldr w9,[x0,kind as u32];cmp w9,3;b.ne extern binding as usize;b extern setter as usize);
    out.push(patch(image, start..end, c)?);
    for (pc, to) in [(b[at].address, build), (b[bind].address, bind_entry)] {
        out.push(crate::image::arm64::call_patch(image, pc, to)?);
    }
    Ok(out)
}

#[allow(clippy::useless_conversion)]
pub(super) fn click(
    image: &Image<'_>,
    refs: &References,
    found: &Functions,
    preview: &Range<u64>,
    delegate: &Range<u64>,
) -> Result<(Vec<Edit>, i64)> {
    let named = |k: &str| unique(found[k].keys().copied().collect(), k);
    let (vt, _) = table(image, named(MENU)?, refs)?;
    let handler = named(CLICK)?;
    let (_, slot) = table(image, handler, refs)?;
    let addr = vt + slot;
    let old = pointed(image, addr)?;
    if image.data(old, 4)? != 0xd65f03c0u32.to_le_bytes() {
        return Err("贴图点击已有处理".into());
    }
    let ptr = u64::from_le_bytes(image.data(addr, 8)?.try_into()?);
    let off = image.offset(addr)?;
    let mut out = vec![Edit {
        range: off..off + 8,
        bytes: ptr
            .wrapping_add(handler)
            .wrapping_sub(old)
            .to_le_bytes()
            .to_vec(),
    }];
    let db = instructions(image, delegate)?;
    let ref_button = unique(
        db.windows(2)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[0].word == 0x7100281f && w[1].word & 0xff00001f == 0x54000000).then_some(i)
            })
            .collect(),
        "图片分派条件",
    )?;
    let first = db
        .get(ref_button.wrapping_sub(4)..ref_button)
        .ok_or("预览分派缺少类型读取")?;
    let slot = first[1]
        .memory()
        .filter(|_| first[0].mnemonic() == Mnemonic::Ldr && first[3].mnemonic() == Mnemonic::Blr)
        .ok_or("预览类型虚调用")?
        .offset;
    let getter = pointed(image, vt + slot as u64)?;
    let code = instructions(image, &image.function(getter)?.ok_or("预览类型读取")?)?;
    let kind = unique(
        code.iter()
            .filter(|op| {
                op.mnemonic() == Mnemonic::Ldr && op.register(0).is_some_and(|r| r.num() == 0)
            })
            .filter_map(|op| op.memory().filter(|s| s.base == 0).map(|s| s.offset))
            .collect(),
        "聊天项显示类型",
    )?;
    let accepted = db[ref_button + 1].branch().target.ok_or("图片分派目标")?;
    let start = first[0].address;
    if !db
        .windows(2)
        .any(|w| w[0].word == 0x7100681f && w[1].branch().target == Some(start))
    {
        return Err("预览类型没有沿用上一判断结果".into());
    }
    let mut c = Assembler::new(start as usize);
    dynasm!(c; .arch aarch64
        ; cmp w0, 22
        ; b.eq extern accepted as usize
    );
    out.push(patch(image, start..db[ref_button].address, c)?);
    let range = image.function(handler)?.ok_or("找不到图片点击函数")?;
    let b = instructions(image, &range)?;
    let dispatch = unique(
        slots(image, delegate.start, refs)?
            .into_iter()
            .map(|(_, s, _)| s)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "预览分派虚表位置",
    )?;
    let i = unique(
        b.windows(4)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[0].memory().is_some_and(|s| s.offset == dispatch as i64)
                    && w[0].mnemonic() == Mnemonic::Ldr
                    && w[3].mnemonic() == Mnemonic::Blr
                    && w[0].register(0) == w[3].register(0)
                    && w[1].mnemonic() == Mnemonic::Mov
                    && w[1].register(0).is_some_and(|r| r.num() == 1))
                .then_some(i + 3)
            })
            .collect(),
        "点击预览分派",
    )?;
    let this = b[i - 2].register(1).ok_or("聊天项接收者")?.num();
    let report = b[i + 1..]
        .iter()
        .position(|op| op.branch().kind == BranchKind::DirectCall)
        .ok_or("找不到图片查看记录")?
        + i
        + 1;
    let ctor = &b[i + 1..report];
    if ctor.iter().any(|op| {
        !matches!(
            op.mnemonic(),
            Mnemonic::Mov
                | Mnemonic::Movk
                | Mnemonic::Strb
                | Mnemonic::Str
                | Mnemonic::Ldr
                | Mnemonic::Stur
                | Mnemonic::Add
                | Mnemonic::Sub
        )
    }) {
        return Err("图片点击参数包含相对寻址".into());
    }
    let string = crate::image::arm64::pointer(&b, report, 0)?;
    let after = b[report + 2].branch().target.ok_or("缺少图片记录清理")?;
    let k = (after - range.start) as usize / 4;
    let release = b[k - 1].branch().target.ok_or("缺少图片记录释放")?;
    if b[report + 1].mnemonic() != Mnemonic::Ldrsb
        || b[report + 1]
            .memory()
            .is_none_or(|s| s.base != string.base || s.offset != string.offset + 23)
        || b[report + 2].mnemonic() != Mnemonic::Tbz
    {
        return Err("图片查看记录并非字符串清理".into());
    }
    let mut drops = BTreeSet::new();
    for (_, t) in image.calls(preview)? {
        let Some(r) = image.function(t)? else {
            continue;
        };
        if r.start != t {
            continue;
        }
        let ib = instructions(image, &r)?;
        if ib.first().is_some_and(|op| {
            op.mnemonic() == Mnemonic::Ldrsb
                && op.memory().is_some_and(|s| s.base == 0 && s.offset == 23)
        }) && image.calls(&r)?.iter().map(|(_, a)| *a).eq([release])
        {
            drops.insert(t);
        }
    }
    let drop = unique(drops.into_iter().collect(), "原生字符串析构")?;
    let ep = b[..i]
        .iter()
        .filter(|op| op.mnemonic() == Mnemonic::Tbnz)
        .filter_map(|op| op.branch().target)
        .find(|t| {
            *t > after
                && b.get((t - range.start) as usize / 4)
                    .is_some_and(|op| op.mnemonic() == Mnemonic::Ldur)
        })
        .ok_or("找不到点击返回检查")?;
    let start = b[i + 1].address;
    let mut c = Assembler::new(start as usize);
    dynasm!(c; .arch aarch64
        ; ldr w8, [X(this), kind as u32]
        ; cmp w8, 22
        ; b.eq extern ep as usize
    );
    for op in ctor {
        c.push_u32(op.word);
    }
    let target = b[report].branch().target.ok_or("找不到图片查看记录")?;
    dynasm!(c; .arch aarch64; bl extern target as usize);
    string.address(&mut c, 0);
    dynasm!(c; .arch aarch64; bl extern drop as usize);
    out.push(patch(image, start..after, c)?);
    let sites = image.exception_sites(range.start)?;
    let s = sites
        .iter()
        .position(|s| s.range.contains(&b[report].address) && s.landing != 0)
        .ok_or("找不到图片记录异常范围")?;
    let (log, rest) = (&sites[s], sites.get(s + 1).ok_or("找不到点击清理异常范围")?);
    if rest.range.start != log.range.end
        || rest.landing != 0
        || rest.range.end <= log.range.end + 12
    {
        return Err("图片记录清理状态不同".into());
    }
    out.push(log.edit(
        range.start,
        log.range.start..log.range.end + 12,
        log.landing,
    )?);
    out.push(rest.edit(range.start, rest.range.start + 12..rest.range.end, 0)?);
    Ok((out, kind))
}
