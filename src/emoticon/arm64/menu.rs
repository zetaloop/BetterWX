use super::body::{address, base, rewrite};
use super::*;
use crate::image::arm64::{Op, argument, instructions, pointer, value};
use niceasm::{
    aarch64,
    aarch64::{Mnemonic, Register},
};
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
                (op.call_target().is_some() && value(&b, i, 1) == Some(0x3f0)).then_some(i)
            })
            .collect(),
        "文件复制菜单",
    )?;
    let role = b[..append]
        .iter()
        .rposition(|op| {
            op.mnemonic() == Mnemonic::STR
                && op.reg(0) == Some(8)
                && op.memory().is_some_and(|s| s.base == 31)
        })
        .unwrap_or(append);
    let mut labels = Vec::new();
    for (i, w) in b[..role].windows(2).enumerate() {
        if let Some(target) = w[0].call_target()
            && w[1].mnemonic() == Mnemonic::CBZ
            && w[1].word() >> 31 == 1
            && w[1].reg(0) == Some(0)
        {
            labels.push((i, target));
        }
    }
    let (text_i, text) = unique(labels, "复制菜单标题")?;
    let blocked = b[..text_i]
        .iter()
        .rev()
        .find_map(Op::call_target)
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
        if let Some(target) = op.call_target()
            && let Some(v @ 0..=1) = value(&rb, i, 1)
        {
            flags.entry(target).or_default().insert(v);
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
                .filter(|op| op.instruction().branch_target() == Some(cache))
                .count()
                == 1
                && b.iter().any(|op| op.mnemonic() == Mnemonic::BLR)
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
    let b = &instructions(image, menu)?;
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
            *p > b[parent].ip()
                && argument(b, idx(*p), 0).is_ok_and(|j| {
                    b[j].mnemonic() == Mnemonic::LDR
                        && b[j].memory().is_some_and(|s| s.base == 20 && s.offset == 0)
                })
        })
        .ok_or("缺少表情菜单上下文")?;
    let ci = idx(context.0);
    let end = argument(b, ci, 0)?;
    let first = b[..parent]
        .iter()
        .rposition(|op| {
            op.instruction()
                .branch_target()
                .is_some_and(|t| t > b[ci].ip())
        })
        .ok_or("缺少菜单入口判断")?
        + 1;
    let ep = idx(b[first - 1].instruction().branch_target().unwrap());
    if b[first..parent]
        .iter()
        .all(|op| op.mnemonic() != Mnemonic::LDADD)
        || b[parent + 1..end]
            .iter()
            .all(|op| op.mnemonic() != Mnemonic::LDADDAL)
    {
        return Err("继承菜单引用关系不符".into());
    }
    let entry = b[..first]
        .iter()
        .position(|op| op.word() == 0xaa0203f5)
        .ok_or("缺少继承菜单第三参数")?;
    let info = b[ci + 1]
        .memory()
        .filter(|s| s.base == 19)
        .ok_or("贴图信息位置")?;
    let fav = calls
        .iter()
        .find(|(p, _)| *p > b[ci].ip())
        .ok_or("缺少收藏条件")?;
    let arg = argument(b, idx(fav.0), 0)?;
    let add = b[arg];
    if add.mnemonic() != Mnemonic::ADD || add.reg(1) != Some(19) {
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
                (w[0].mnemonic() == Mnemonic::MOV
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
                (op.mnemonic() == Mnemonic::STP
                    && op.memory() == Some(callback)
                    && op.reg(0) == Some(8))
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
            w[0].call_target().is_some()
                && w[1].mnemonic() == Mnemonic::CBZ
                && w[1].reg(0) == Some(0)
                && w[1].word() >> 31 == 1
        })
        .map(|(i, _)| i)
        .ok_or("缺少收藏菜单标题")?;
    let fav_text = b[text].call_target().ok_or("缺少收藏菜单标题")?;
    let mut removals = BTreeMap::new();
    for (i, w) in b[..ep].windows(6).enumerate() {
        if w[0].mnemonic() != Mnemonic::LDRSB
            || w[1].mnemonic() != Mnemonic::TBZ
            || (w[1].instruction().branch_target() != Some(w[5].ip() + 4)
                && !b.get(i + 6).is_some_and(|j| {
                    j.mnemonic() == Mnemonic::B
                        && j.instruction().branch_target() == w[1].instruction().branch_target()
                }))
            || w[2].mnemonic() != Mnemonic::LDR
            || w[3].mnemonic() != Mnemonic::LDR
            || w[4].mnemonic() != Mnemonic::AND
            || w[5].call_target().is_none()
        {
            continue;
        }
        let Some(slot) = w[2].memory() else {
            continue;
        };
        if w[0].memory() != Some(slot.add(23)) || w[3].memory() != Some(slot.add(16)) {
            continue;
        }
        removals.insert(i, (6, slot));
    }
    for (i, w) in b[..text].windows(9).enumerate() {
        if w[0].mnemonic() != Mnemonic::LDRSB
            || w[1].mnemonic() != Mnemonic::TBZ
            || w[1].instruction().branch_target() != Some(w[8].ip() + 4)
            || w[2].mnemonic() != Mnemonic::LDR
            || w[3].mnemonic() != Mnemonic::LDR
            || w[4].mnemonic() != Mnemonic::AND
            || w[5].word() != 0xaa0003f4
            || w[7].call_target().is_none()
            || w[8].word() != 0xaa1403e0
        {
            continue;
        }
        let Some(slot) = w[2].memory() else { continue };
        if w[0].memory() != Some(slot.add(23)) || w[3].memory() != Some(slot.add(16)) {
            continue;
        }
        removals.insert(i, (9, slot));
    }
    rewrite(image, menu, b, |i, code, labels| {
        if i == entry {
            aarch64!(code; mov w22, #11;);
        } else if i == arg {
            let favorite = code.label();
            code.push(add);
            aarch64!(code; bl @{blocked}; tbnz w0,#0,@{favorite};);
            address(code, callback, Register::X8)?;
            let src = base(info)?;
            if info.offset < 0 {
                aarch64!(code; ldur x0,[{src}, #{info.offset}];);
            } else {
                aarch64!(code; ldr x0,[{src}, #{info.offset}];);
            }
            aarch64!(code; bl @{path};);
            address(code, callback, Register::X0)?;
            aarch64!(code;
                ldrsb x8, [x0, #23];
                tbz x8, #63, @size;
                ldr x8, [x0, #8];
                @size: cmp x8, #0;
                cset w22, ne;
                bl @{drop};
                cbnz w22, @{labels.label(text)};
                @{favorite}: mov w22, #11;
            );
            code.push(add);
        } else if i == text {
            aarch64!(code;
                cmp w22,#1;
                b.ne @favorite;
                bl @{copy_text};
                b @done;
                @favorite: bl @{fav_text};
                @done: nop;
            );
        } else if i == role {
            aarch64!(code; mov w8,w22;);
        } else if i == table_store {
            aarch64!(code;
                cmp w22,#1;
                b.ne @done;
                adrp x8,@{tab};
                add x8,x8,:lo12:@{tab};
                @done:;
            );
            code.push(b[i]);
        } else if i == action {
            aarch64!(code;
                cmp w22,#1;
                mov w1,#0x3f9;
                mov w8,#0x3f0;
                csel w1,w8,w1,eq;
            );
        } else if i == ep {
            let done = code.label();
            aarch64!(code;cmp w22,#1; b.ne @{done};mov w22,#11;);
            code.push(add)
                .branch(Mnemonic::B, labels.label(idx(fav.0)))
                .place(done)
                .push(b[i]);
        } else if (first..end).contains(&i) {
            return Ok(Some(i + 1));
        } else if let Some(&(length, slot)) = removals.get(&i) {
            if length == 9 {
                code.push(b[i + 5]);
            }
            address(code, slot, Register::X0)?;
            aarch64!(code;bl @{drop};);
            if length == 9 {
                code.push(b[i + 8]);
            }
            for j in i + 1..i + length {
                code.place(labels.label(j));
            }
            return Ok(Some(i + length));
        } else {
            return Ok(None);
        }
        Ok(Some(i + 1))
    })
}
