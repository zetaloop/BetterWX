use super::*;
use crate::image::ExceptionSite;

pub(super) fn start(body: &[Record]) -> Option<usize> {
    let mut found = body.iter().enumerate().filter(|(_, op)| {
        op.instruction().code() == Code::MOV_GPR64_IMM64
            && op.instruction().immediate(1) == Some(8u64 << 32 | 7)
    });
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
    a: &[Record],
    b: &[Record],
    sites: [&[ExceptionSite]; 2],
    first: (usize, usize),
    noreturn: &BTreeSet<u64>,
) -> Option<BTreeMap<u64, u64>> {
    let mut work = vec![first];
    let mut seen = BTreeMap::new();
    while let Some((mut x, mut y)) = work.pop() {
        while a.get(x)?.instruction().mnemonic() == Mnemonic::NOP {
            x += 1;
        }
        while b.get(y)?.instruction().mnemonic() == Mnemonic::NOP {
            y += 1;
        }
        let (ip, jp) = (a[x].ip(), b[y].ip());
        let (p, q) = (a[x].instruction(), b[y].instruction());
        if let Some(prev) = seen.insert(ip, jp) {
            if prev != jp {
                return None;
            }
            continue;
        }
        let flow = p.flow();
        if flow.kind == FlowKind::DirectJump {
            let (t, u) = (p.near_branch_target()?, q.near_branch_target()?);
            if p.mnemonic() != q.mnemonic() || p.modifiers() != q.modifiers() {
                return None;
            }
            if t != u {
                work.push((position(a, t).ok()?, position(b, u).ok()?));
            }
        } else if p != q {
            return None;
        }
        match flow.kind {
            FlowKind::DirectCall | FlowKind::IndirectCall => {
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
            FlowKind::Next | FlowKind::Return | FlowKind::DirectJump => (),
            _ => return None,
        }
        // Mach-O puts the landing pads immediately after non-returning calls.
        if flow.kind == FlowKind::Return
            || (flow.is_jump() && !flow.conditional)
            || a[x].call_target().is_some_and(|t| noreturn.contains(&t))
        {
            continue;
        }
        match (a.get(x + 1), b.get(y + 1)) {
            (Some(_), Some(_)) => work.push((x + 1, y + 1)),
            (None, None) => (),
            _ => return None,
        }
    }
    Some(seen)
}

pub(super) fn shared(
    image: &Image<'_>,
    native: &Native,
    refs: &References,
    body: &[Record],
    index: usize,
    copy: u64,
) -> Result<Option<BTreeMap<u64, u64>>> {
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
        let other = instructions(image, &range)?;
        let Some(entry) = start(&other) else { continue };
        let other_sites = image.exception_sites(range.start)?;
        if let Some(map) = corresponding(
            body,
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
