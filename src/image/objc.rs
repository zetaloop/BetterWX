use std::{collections::BTreeMap, ops::Range};

use exarmo_aarch64::{BranchKind, Mnemonic, Operand};

use super::{Image, Symbols, arm64};
use crate::Result;

pub type Chains<'a> = Option<&'a BTreeMap<u64, u64>>;

pub fn resolved(chains: Chains<'_>, slot: u64, bytes: &[u8; 8]) -> Option<u64> {
    match chains {
        Some(table) => table.get(&slot).copied(),
        None => Some(u64::from_le_bytes(*bytes)),
    }
}

pub fn slots<'a>(
    chains: Chains<'a>,
    start: u64,
    bytes: &'a [u8],
) -> impl Iterator<Item = (u64, u64)> + 'a {
    bytes
        .as_chunks::<8>()
        .0
        .iter()
        .enumerate()
        .filter_map(move |(index, bytes)| {
            let slot = start + index as u64 * 8;
            Some((slot, resolved(chains, slot, bytes)?))
        })
}

pub fn selectors(image: &Image<'_>, chains: Chains<'_>, name: &str) -> Result<Vec<u64>> {
    let (start, entries) = image.section("__objc_selrefs")?;
    let (base, strings) = image.section("__objc_methname")?;
    let matches: Vec<_> = slots(chains, start, entries)
        .filter_map(|(slot, value)| {
            let off = usize::try_from(value.checked_sub(base)?).ok()?;
            (strings.get(off..)?.strip_prefix(name.as_bytes())?.first() == Some(&0)).then_some(slot)
        })
        .collect();
    if matches.is_empty() {
        return Err(format!("无法定位方法选择器 {name}").into());
    }
    Ok(matches)
}

pub fn import(imports: &Symbols, stubs: &Range<u64>, name: &str, stub: bool) -> Result<u64> {
    let mut sites = imports
        .get(name)
        .into_iter()
        .flatten()
        .copied()
        .filter(|a| stubs.contains(a) == stub);
    match (sites.next(), sites.next()) {
        (Some(address), None) => Ok(address),
        _ => Err(format!("无法唯一定位 {name}").into()),
    }
}

pub fn arm_selector(image: &Image<'_>, body: &[arm64::Op], index: usize, send: u64) -> Option<u64> {
    let call = body.get(index)?.branch();
    if call.kind != BranchKind::DirectCall {
        return None;
    }
    let target = call.target?;
    if target == send {
        return loaded_selector(&body[..index]);
    }
    let (base, stubs) = image.section("__objc_stubs").ok()?;
    let offset = usize::try_from(target.checked_sub(base)?).ok()?;
    stubs.get(offset..offset.checked_add(8)?)?;
    loaded_selector(&arm64::instructions(image, &(target..target.checked_add(8)?)).ok()?)
}

fn loaded_selector(body: &[arm64::Op]) -> Option<u64> {
    let index = arm64::argument(body, body.len(), 1).ok()?;
    let load = body[index];
    if load.mnemonic() != Mnemonic::Ldr {
        return None;
    }
    let slot = load.memory()?;
    let page = body[arm64::argument(body, index, slot.base).ok()?];
    if page.mnemonic() != Mnemonic::Adrp {
        return None;
    }
    page.instruction.operands().iter().find_map(|operand| {
        if let Operand::Label { offset, pc } = operand {
            pc.target(page.address, *offset, 64)
                .checked_add_signed(slot.offset)
        } else {
            None
        }
    })
}
