use super::*;
use crate::image::{
    ExceptionSite,
    arm64::{Op, instructions, value},
};
use exarmo_aarch64::{BranchKind, Mnemonic};
use std::collections::{BTreeMap, BTreeSet};

fn site(s: &[ExceptionSite], pc: u64) -> Option<(u64, u64)> {
    s.iter()
        .find(|i| i.range.contains(&pc))
        .map(|i| (i.landing, i.action))
}
fn at(b: &[Op], pc: u64) -> Option<usize> {
    b.binary_search_by_key(&pc, |i| i.address).ok()
}
fn follow(b: &[Op], mut i: usize) -> Option<usize> {
    let mut seen = BTreeSet::new();
    while b.get(i)?.mnemonic() == Mnemonic::B && b[i].condition().is_none() {
        if !seen.insert(i) {
            return None;
        }
        i = at(b, b[i].branch().target?)?;
    }
    Some(i)
}
fn equal(
    a: &[Op],
    b: &[Op],
    sa: &[ExceptionSite],
    sb: &[ExceptionSite],
    entry: (usize, usize),
    stop: &BTreeSet<u64>,
) -> Option<BTreeMap<u64, u64>> {
    let mut todo = vec![entry];
    let mut result = BTreeMap::new();
    while let Some((i, j)) = todo.pop() {
        let (i, j) = (follow(a, i)?, follow(b, j)?);
        let (x, y) = (*a.get(i)?, *b.get(j)?);
        if let Some(prev) = result.insert(x.address, y.address) {
            if prev != y.address {
                return None;
            }
            continue;
        }
        let (p, q) = (x.branch(), y.branch());
        if x.mnemonic() != y.mnemonic() || p.kind != q.kind {
            return None;
        }
        if p.kind == BranchKind::Direct {
            let mask = if x.word & 0xff000010 == 0x54000000 || x.word & 0x7e000000 == 0x34000000 {
                0xff00001f
            } else if x.word & 0x7e000000 == 0x36000000 {
                0xfff8001f
            } else {
                return None;
            };
            if x.word & mask != y.word & mask {
                return None;
            }
            todo.push((at(a, p.target?)?, at(b, q.target?)?));
        } else if p.kind == BranchKind::DirectCall {
            if p.target != q.target {
                return None;
            }
        } else if x.mnemonic() == Mnemonic::Adrp {
            let page = |o: Op| {
                let w = o.word;
                let d = (((w >> 29) & 3) | (((w >> 5) & 0x7ffff) << 2)) as i32;
                (o.address >> 12) as i64 + i64::from((d << 11) >> 11)
            };
            if x.register(0) != y.register(0) || page(x) != page(y) {
                return None;
            }
        } else if x.word != y.word {
            return None;
        }
        if matches!(p.kind, BranchKind::DirectCall | BranchKind::IndirectCall) {
            match (site(sa, x.address), site(sb, y.address)) {
                (None, None) => (),
                (Some((l, v)), Some((r, w))) if v == w && (l == 0) == (r == 0) => {
                    if l != 0 {
                        todo.push((at(a, l)?, at(b, r)?));
                    }
                }
                _ => return None,
            }
            if p.target.is_some_and(|t| stop.contains(&t)) {
                continue;
            }
        }
        if x.mnemonic() != Mnemonic::Ret {
            todo.push((i + 1, j + 1));
        }
    }
    Some(result)
}
pub(super) fn tail(
    image: &Image<'_>,
    refs: &References,
    f: &Range<u64>,
    name: u64,
) -> Result<BTreeMap<u64, u64>> {
    let a = instructions(image, f)?;
    let i = a
        .iter()
        .position(|o| o.branch().target == Some(name))
        .ok_or("缺少复制文件命名")?
        + 1;
    let (call, target) = unique(
        a.iter()
            .enumerate()
            .skip(i)
            .filter_map(|(k, op)| {
                (op.branch().kind == BranchKind::DirectCall
                    && value(&a, k, 6) == Some(92)
                    && value(&a, k, 2) == Some(7))
                .then_some((k, op.branch().target?))
            })
            .collect(),
        "普通复制操作",
    )?;
    let imports = image.imports()?;
    let stop = ["___stack_chk_fail", "__Unwind_Resume"]
        .into_iter()
        .filter_map(|k| imports.get(k))
        .flatten()
        .copied()
        .collect();
    let sa = image.exception_sites(f.start)?;
    let prologue = a
        .iter()
        .position(|o| o.mnemonic() == Mnemonic::Add && o.register(0).is_some_and(|r| r.num() == 29))
        .ok_or("缺少复制栈帧")?
        + 1;
    let mut matches = Vec::new();
    for other in refs.get(target).into_iter().flatten() {
        if other.start == f.start {
            continue;
        }
        let b = instructions(image, other)?;
        if !a[..prologue]
            .iter()
            .map(|i| i.word)
            .eq(b.iter().take(prologue).map(|i| i.word))
        {
            continue;
        }
        let sb = image.exception_sites(other.start)?;
        for (j, o) in b.iter().enumerate() {
            if o.branch().target != Some(target) {
                continue;
            }
            let Some(begin) = j.checked_sub(call - i) else {
                continue;
            };
            if let Some(map) = equal(&a, &b, &sa, &sb, (i, begin), &stop) {
                matches.push(map);
            }
        }
    }
    matches.sort_unstable();
    matches.dedup();
    unique(matches, "文件任务共用的原生复制流程")
}
