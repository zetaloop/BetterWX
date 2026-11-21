use super::body::Body;
use super::*;
use crate::image::arm64::{argument, instructions, pointer, value};
use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use exarmo_aarch64::{BranchKind, Mnemonic};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn menu_api(
    image: &Image<'_>,
    found: &Functions,
    file: &Range<u64>,
    table: u64,
) -> Result<(u64, u64, u64)> {
    let named = |k: &str| unique(found[k].values().cloned().collect(), k);
    let b = instructions(image, file)?;
    let append = unique(
        b.iter()
            .enumerate()
            .filter_map(|(i, op)| {
                (op.branch().kind == BranchKind::DirectCall && value(&b, i, 1) == Some(0x3f0))
                    .then_some(i)
            })
            .collect(),
        "文件复制菜单",
    )?;
    let role = b[..append]
        .iter()
        .rposition(|op| {
            op.mnemonic() == Mnemonic::Str
                && op.register(0).is_some_and(|r| r.num() == 8)
                && op.memory().is_some_and(|s| s.base == 31)
        })
        .unwrap_or(append);
    let mut labels = Vec::new();
    for (i, w) in b[..role].windows(2).enumerate() {
        if w[0].branch().kind == BranchKind::DirectCall
            && w[1].mnemonic() == Mnemonic::Cbz
            && w[1].word >> 31 == 1
            && w[1].register(0).is_some_and(|r| r.num() == 0)
        {
            labels.push((i, w[0].branch().target.unwrap()));
        }
    }
    let (text_i, text) = unique(labels, "复制菜单标题")?;
    let blocked = b[..text_i]
        .iter()
        .rev()
        .find(|op| op.branch().kind == BranchKind::DirectCall)
        .and_then(|op| op.branch().target)
        .ok_or("缺少复制条件")?;
    if !image.addresses(file)?.contains(&table) {
        return Err("缺少文件菜单复制回调".into());
    }
    let raw = named(BUFFER)?;
    let reader = unique(
        image
            .calls(&raw)?
            .into_iter()
            .filter(|(_, t)| found[READ].contains_key(t))
            .map(|(_, t)| t)
            .collect(),
        "缓存读取实现",
    )?;
    let rb = instructions(image, &image.function(reader)?.ok_or("缺少缓存读取")?)?;
    let mut flags: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    for (i, op) in rb.iter().enumerate() {
        if op.branch().kind == BranchKind::DirectCall
            && let Some(v @ 0..=1) = value(&rb, i, 1)
        {
            flags
                .entry(op.branch().target.unwrap())
                .or_default()
                .insert(v);
        }
    }
    let cache = unique(
        flags
            .into_iter()
            .filter_map(|(t, v)| (v.len() == 2).then_some(t))
            .collect(),
        "缓存路径查询",
    )?;
    let metadata = named(INFO)?;
    let mut paths = BTreeSet::new();
    for mut cursor in tables(image, image.addresses(&metadata)?)? {
        loop {
            let t = pointed(image, cursor)?;
            cursor += 8;
            let Some(r) = image.function(t)? else {
                break;
            };
            if r.start != t {
                break;
            }
            let b = instructions(image, &r)?;
            if b.iter()
                .filter(|op| op.branch().target == Some(cache))
                .count()
                == 1
                && b.iter().any(|op| op.mnemonic() == Mnemonic::Blr)
            {
                paths.insert(t);
            }
        }
    }
    Ok((
        blocked,
        text,
        unique(paths.into_iter().collect(), "贴图本地缓存路径")?,
    ))
}

pub(super) fn menu(
    image: &Image<'_>,
    menu: &Range<u64>,
    tab: u64,
    api: (u64, u64, u64),
    drop: u64,
) -> Result<Vec<Edit>> {
    let (blocked, copy_text, path) = api;
    let mut out = Body::new(image, menu)?;
    let b = &out.ops;
    let calls = image.calls(menu)?;
    let idx = |a: u64| ((a - menu.start) / 4) as usize;
    let parent = unique(
        calls
            .iter()
            .filter(|(_, t)| {
                image
                    .data(*t, 4)
                    .is_ok_and(|data| data == 0xd65f03c0u32.to_le_bytes())
            })
            .map(|(p, _)| idx(*p))
            .collect(),
        "表情继承菜单",
    )?;
    let context = calls
        .iter()
        .find(|(p, _)| {
            *p > b[parent].address
                && argument(b, idx(*p), 0).is_ok_and(|j| {
                    b[j].mnemonic() == Mnemonic::Ldr
                        && b[j].memory().is_some_and(|s| s.base == 20 && s.offset == 0)
                })
        })
        .ok_or("缺少表情菜单上下文")?;
    let ci = idx(context.0);
    let end = argument(b, ci, 0)?;
    let first = b[..parent]
        .iter()
        .rposition(|op| op.branch().target.is_some_and(|t| t > b[ci].address))
        .ok_or("缺少菜单入口判断")?
        + 1;
    let ep = idx(b[first - 1].branch().target.unwrap());
    if b[first..parent]
        .iter()
        .all(|op| op.mnemonic() != Mnemonic::Ldadd)
        || b[parent + 1..end]
            .iter()
            .all(|op| op.mnemonic() != Mnemonic::Ldaddal)
    {
        return Err("继承菜单引用关系不符".into());
    }
    let entry = b[..first]
        .iter()
        .position(|op| op.word == 0xaa0203f5)
        .ok_or("缺少继承菜单第三参数")?;
    let info = b[ci + 1]
        .memory()
        .filter(|s| s.base == 19)
        .ok_or("贴图信息位置")?;
    let fav = calls
        .iter()
        .find(|(p, _)| *p > b[ci].address)
        .ok_or("缺少收藏条件")?;
    let arg = argument(b, idx(fav.0), 0)?;
    let add = b[arg];
    if add.mnemonic() != Mnemonic::Add || add.register(1).is_none_or(|r| r.num() != 19) {
        return Err("缺少收藏条件消息参数".into());
    }
    let append = unique(
        calls
            .iter()
            .filter(|(p, _)| value(b, idx(*p), 1) == Some(0x3f9))
            .map(|(p, _)| idx(*p))
            .collect(),
        "添加到表情菜单",
    )?;
    let action = argument(b, append, 1)?;
    let role_slot = pointer(b, append, 3)?;
    let callback = pointer(b, append, 4)?;
    let role = unique(
        b[..action]
            .windows(2)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[0].mnemonic() == Mnemonic::Mov
                    && w[1].memory() == Some(role_slot)
                    && value(b, i + 1, 8) == Some(11))
                .then_some(i)
            })
            .collect(),
        "菜单角色",
    )?;
    let table_store = unique(
        b[role..action]
            .iter()
            .enumerate()
            .filter_map(|(i, op)| {
                (op.mnemonic() == Mnemonic::Stp
                    && op.memory() == Some(callback)
                    && op.register(0).is_some_and(|r| r.num() == 8))
                .then_some(i + role)
            })
            .collect(),
        "菜单点击回调对象",
    )?;
    let text = b[..role]
        .windows(2)
        .enumerate()
        .rev()
        .find(|(_, w)| {
            w[0].branch().kind == BranchKind::DirectCall
                && w[1].mnemonic() == Mnemonic::Cbz
                && w[1].register(0).is_some_and(|r| r.num() == 0)
                && w[1].word >> 31 == 1
        })
        .map(|(i, _)| i)
        .ok_or("缺少收藏菜单标题")?;
    let fav_text = b[text].branch().target.unwrap();
    let orig_fav = b[idx(fav.0)].address;
    let orig_text = b[text].address;
    let mut mark = out.code();
    dynasm!(mark; .arch aarch64; mov w22, 11);
    let mut avail = out.code();
    avail.push_u32(add.word);
    dynasm!(avail; .arch aarch64
        ; bl extern blocked as usize
        ; tbnz w0, 0, >favorite
    );
    callback.address(&mut avail, 8);
    info.load(&mut avail, 0);
    dynasm!(avail; .arch aarch64; bl extern path as usize);
    callback.address(&mut avail, 0);
    dynasm!(avail; .arch aarch64
        ; ldrsb x8, [x0, 23]
        ; tbz x8, 63, >size
        ; ldr x8, [x0, 8]
        ; size:
        ; cmp x8, 0
        ; cset w22, ne
        ; bl extern drop as usize
        ; cbnz w22, extern orig_text as usize
        ; favorite:
        ; mov w22, 11
    );
    avail.push_u32(add.word);
    let mut label = out.code();
    dynasm!(label; .arch aarch64
        ; cmp w22, 1
        ; b.ne >favorite
        ; bl extern copy_text as usize
        ; b >done
        ; favorite:
        ; bl extern fav_text as usize
        ; done:
        ; nop
    );
    let mut role_set = out.code();
    dynasm!(role_set; .arch aarch64; mov w8, w22);
    let mut closure = out.code();
    dynasm!(closure; .arch aarch64
        ; cmp w22, 1
        ; b.ne >done
    );
    let d = (tab >> 12) as i64 - ((out.origin() + closure.offset().0 as u64) >> 12) as i64;
    closure.push_u32(0x90000008 | (((d as u32) & 3) << 29) | ((((d as u32) >> 2) & 0x7ffff) << 5));
    dynasm!(closure; .arch aarch64
        ; add x8, x8, (tab&0xfff)as u32
        ; done:
    );
    closure.push_u32(b[table_store].word);
    let mut act = out.code();
    dynasm!(act; .arch aarch64
        ; cmp w22, 1
        ; mov w1, 0x3f9
        ; mov w8, 0x3f0
        ; csel w1, w8, w1, eq
    );
    let mut repeat = out.code();
    dynasm!(repeat; .arch aarch64
        ; cmp w22, 1
        ; b.ne >done
        ; mov w22, 11
    );
    repeat.push_u32(add.word);
    dynasm!(repeat; .arch aarch64
        ; b extern orig_fav as usize
        ; done:
    );
    repeat.push_u32(b[ep].word);
    let mut removals = vec![];
    for (i, w) in b[..ep].windows(6).enumerate() {
        if w[0].mnemonic() != Mnemonic::Ldrsb
            || w[1].mnemonic() != Mnemonic::Tbz
            || (w[1].branch().target != Some(w[5].address + 4)
                && !b.get(i + 6).is_some_and(|j| {
                    j.mnemonic() == Mnemonic::B && j.branch().target == w[1].branch().target
                }))
            || w[2].mnemonic() != Mnemonic::Ldr
            || w[3].mnemonic() != Mnemonic::Ldr
            || w[4].mnemonic() != Mnemonic::And
            || w[5].branch().kind != BranchKind::DirectCall
        {
            continue;
        }
        let Some(slot) = w[2].memory() else {
            continue;
        };
        if w[0].memory() != Some(slot.add(23)) || w[3].memory() != Some(slot.add(16)) {
            continue;
        }
        let mut c = out.code();
        slot.address(&mut c, 0);
        dynasm!(c; .arch aarch64; bl extern drop as usize);
        removals.push((i, 6, c));
    }
    for (i, w) in b[..text].windows(9).enumerate() {
        if w[0].mnemonic() != Mnemonic::Ldrsb
            || w[1].mnemonic() != Mnemonic::Tbz
            || w[1].branch().target != Some(w[8].address + 4)
            || w[2].mnemonic() != Mnemonic::Ldr
            || w[3].mnemonic() != Mnemonic::Ldr
            || w[4].mnemonic() != Mnemonic::And
            || w[5].word != 0xaa0003f4
            || w[7].branch().kind != BranchKind::DirectCall
            || w[8].word != 0xaa1403e0
        {
            continue;
        }
        let Some(slot) = w[2].memory() else { continue };
        if w[0].memory() != Some(slot.add(23)) || w[3].memory() != Some(slot.add(16)) {
            continue;
        }
        let mut c = out.code();
        c.push_u32(w[5].word);
        slot.address(&mut c, 0);
        dynasm!(c; .arch aarch64; bl extern drop as usize);
        c.push_u32(w[8].word);
        removals.push((i, 9, c));
    }
    for (i, n, c) in removals {
        out.replace(i..i + 1, c)?;
        for j in i + 1..i + n {
            out.replace(j..j + 1, out.code())?;
        }
    }
    for i in first..end {
        out.replace(i..i + 1, out.code())?;
    }
    for (i, c) in [
        (entry, mark),
        (arg, avail),
        (text, label),
        (role, role_set),
        (table_store, closure),
        (action, act),
        (ep, repeat),
    ] {
        out.replace(i..i + 1, c)?;
    }
    out.finish()
}
