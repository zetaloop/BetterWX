use super::*;
use crate::image::ExceptionSite;

fn start(body: &[Instruction]) -> Option<usize> {
    let mut found = body
        .iter()
        .enumerate()
        .filter(|(_, i)| i.code() == Code::Mov_r64_imm64 && i.immediate64() == (8u64 << 32 | 7));
    let (index, _) = found.next()?;
    found.next().is_none().then_some(index)
}

fn state(sites: &[ExceptionSite], ip: u64) -> Option<(u64, u64)> {
    sites
        .iter()
        .find(|s| s.range.contains(&ip))
        .map(|s| (s.action, s.landing))
}

fn corresponding(
    a: &[Instruction],
    b: &[Instruction],
    sites: [&[ExceptionSite]; 2],
    first: (usize, usize),
    noreturn: &BTreeSet<u64>,
) -> Option<BTreeMap<u64, u64>> {
    let mut work = vec![first];
    let mut seen = BTreeMap::new();
    while let Some((mut x, mut y)) = work.pop() {
        while a.get(x)?.mnemonic() == Mnemonic::Nop {
            x += 1;
        }
        while b.get(y)?.mnemonic() == Mnemonic::Nop {
            y += 1;
        }
        let (mut p, mut q) = (*a.get(x)?, *b.get(y)?);
        let (ip, jp) = (p.ip(), q.ip());
        if let Some(prev) = seen.insert(ip, jp) {
            if prev != jp {
                return None;
            }
            continue;
        }
        if p.code() != q.code() {
            return None;
        }
        let flow = p.flow_control();
        match flow {
            FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch => {
                let (t, u) = (p.near_branch_target(), q.near_branch_target());
                if t != u {
                    work.push((position(a, t).ok()?, position(b, u).ok()?));
                }
                p.set_near_branch64(0);
                q.set_near_branch64(0);
            }
            FlowControl::Call | FlowControl::IndirectCall => {
                match (state(sites[0], ip), state(sites[1], jp)) {
                    (None, None) => (),
                    (Some((sa, la)), Some((sb, lb))) if sa == sb && (la == 0) == (lb == 0) => {
                        if la != 0 {
                            work.push((position(a, la).ok()?, position(b, lb).ok()?));
                        }
                    }
                    _ => {
                        return None;
                    }
                }
            }
            FlowControl::Next | FlowControl::Return => (),
            _ => return None,
        }
        // RIP-relative operands already contain the absolute target in iced.
        if p != q {
            return None;
        }
        if !matches!(flow, FlowControl::Return | FlowControl::UnconditionalBranch) {
            // Mach-O puts the landing pads immediately after non-returning calls.
            let stop = flow == FlowControl::Call && noreturn.contains(&p.near_branch_target());
            if !stop {
                let (an, bn) = (a.get(x + 1), b.get(y + 1));
                if an.is_some() && bn.is_some() {
                    work.push((x + 1, y + 1));
                } else if an.is_some() != bn.is_some() {
                    return None;
                }
            }
        }
    }
    Some(seen)
}

pub(super) fn shared(
    image: &Image<'_>,
    native: &Native,
    refs: &References,
) -> Result<Option<BTreeMap<u64, u64>>> {
    let body = image.instructions(&native.worker)?;
    let index = start(&body).ok_or("找不到普通资源复制的格式集合")?;
    let copy = unique(
        calls(&body[index..])
            .filter_map(|(i, t)| {
                let pos = index + i;
                let begin = calls(&body[..pos])
                    .next_back()
                    .map_or(index, |(j, _)| j + 1);
                body[begin..pos]
                    .iter()
                    .any(|op| {
                        op.code() == Code::Mov_rm32_imm32
                            && op.memory_base() == Register::RSP
                            && op.memory_displacement64() == 0
                            && op.immediate32() == 92
                    })
                    .then_some(t)
            })
            .collect(),
        "带转换参数的文件复制",
    )?;
    let prologue = image.prologue(&native.worker)?;
    let bytes = image.data(native.worker.start, prologue)?;
    let sites = image.exception_sites(native.worker.start)?;
    let imports = image.imports()?;
    let noreturn = ["__Unwind_Resume", "___stack_chk_fail"]
        .into_iter()
        .filter_map(|name| imports.get(name))
        .flatten()
        .copied()
        .collect();
    for range in callers(refs, copy) {
        if range == native.worker || image.data(range.start, prologue)? != bytes {
            continue;
        }
        let other = image.instructions(&range)?;
        let Some(entry) = start(&other) else { continue };
        let other_sites = image.exception_sites(range.start)?;
        if let Some(map) = corresponding(
            &body,
            &other,
            [&sites, &other_sites],
            (index, entry),
            &noreturn,
        ) {
            return Ok(Some(map));
        }
    }
    Ok(None)
}
