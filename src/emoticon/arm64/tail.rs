use super::*;
use crate::image::{
    ExceptionSite,
    arm64::{Op, instructions, value},
};
use niceasm::aarch64::{FlowKind, Mnemonic, Operand, Record};
use std::collections::{BTreeMap, BTreeSet};

fn site(s: &[ExceptionSite], pc: u64) -> Option<(u64, u64)> {
    s.iter()
        .find(|i| i.range.contains(&pc))
        .map(|i| (i.landing, i.action))
}
fn at(b: &[Record], pc: u64) -> Option<usize> {
    b.binary_search_by_key(&pc, |i| i.ip()).ok()
}
fn follow(b: &[Record], mut i: usize) -> Option<usize> {
    let mut seen = BTreeSet::new();
    while b.get(i)?.mnemonic() == Mnemonic::B && b[i].condition().is_none() {
        if !seen.insert(i) {
            return None;
        }
        i = at(b, b[i].instruction().branch_target()?)?;
    }
    Some(i)
}
fn equal(
    a: &[Record],
    b: &[Record],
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
        if let Some(prev) = result.insert(x.ip(), y.ip()) {
            if prev != y.ip() {
                return None;
            }
            continue;
        }
        let (p, q) = (x.instruction(), y.instruction());
        if p.code() != q.code() {
            return None;
        }
        if p.flow().kind == FlowKind::DirectJump {
            if !p
                .operands()
                .filter(|v| !matches!(v, Operand::Address(_)))
                .eq(q.operands().filter(|v| !matches!(v, Operand::Address(_))))
            {
                return None;
            }
            todo.push((at(a, p.branch_target()?)?, at(b, q.branch_target()?)?));
        } else if p != q {
            return None;
        }
        if p.flow().is_call() {
            match (site(sa, x.ip()), site(sb, y.ip())) {
                (None, None) => (),
                (Some((l, v)), Some((r, w))) if v == w && (l == 0) == (r == 0) => {
                    if l != 0 {
                        todo.push((at(a, l)?, at(b, r)?));
                    }
                }
                _ => return None,
            }
            if p.branch_target().is_some_and(|t| stop.contains(&t)) {
                continue;
            }
        }
        if p.flow().kind != FlowKind::Return {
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
        .position(|o| o.instruction().branch_target() == Some(name))
        .ok_or("缺少复制文件命名")?
        + 1;
    let (call, target) = unique(
        a.iter()
            .enumerate()
            .skip(i)
            .filter_map(|(k, op)| {
                let target = op.call_target()?;
                (value(&a, k, 6) == Some(92) && value(&a, k, 2) == Some(7)).then_some((k, target))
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
        .position(|o| o.mnemonic() == Mnemonic::ADD && o.reg(0) == Some(29))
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
            .map(|i| i.word())
            .eq(b.iter().take(prologue).map(|i| i.word()))
        {
            continue;
        }
        let sb = image.exception_sites(other.start)?;
        for (j, o) in b.iter().enumerate() {
            if o.instruction().branch_target() != Some(target) {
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
