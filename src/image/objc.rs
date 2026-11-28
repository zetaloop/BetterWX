use std::{collections::BTreeMap, ops::Range};

use exarmo_aarch64::{BranchKind, Mnemonic, Operand, Reg};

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

pub fn string(image: &Image<'_>, chains: Chains<'_>, text: &std::ffi::CStr) -> Result<u64> {
    let (base, data) = image.section("__cfstring")?;
    let mut values = data
        .as_chunks::<32>()
        .0
        .iter()
        .enumerate()
        .filter_map(|(i, b)| {
            let a = base + i as u64 * 32;
            let count = u64::from_le_bytes(b[24..].try_into().ok()?);
            if count != text.to_bytes().len() as u64 {
                return None;
            }
            let p = resolved(chains, a + 16, b[16..24].try_into().ok()?)?;
            (image.data(p, text.to_bytes_with_nul().len()).ok()? == text.to_bytes_with_nul())
                .then_some(a)
        });
    values
        .next()
        .filter(|_| values.next().is_none())
        .ok_or_else(|| format!("无法唯一定位通知常量 {text:?}").into())
}

pub fn class(image: &Image<'_>, chains: Chains<'_>, name: &std::ffi::CStr) -> Result<u64> {
    let (start, classes) = image.section("__objc_classlist")?;
    let pointer = |address| -> Result<u64> {
        resolved(chains, address, image.data(address, 8)?.try_into()?)
            .ok_or_else(|| format!("找不到 Objective-C 指针 {address:#x}").into())
    };
    let wanted = name.to_bytes_with_nul();
    let mut found = None;
    for (_, address) in slots(chains, start, classes) {
        let info = pointer(address + 32)? & !7;
        if image.data(pointer(info + 24)?, wanted.len()).ok() == Some(wanted)
            && found.replace(address).is_some()
        {
            return Err(format!("无法唯一定位类 {}", name.to_string_lossy()).into());
        }
    }
    found.ok_or_else(|| format!("找不到类 {}", name.to_string_lossy()).into())
}

pub fn method(
    image: &Image<'_>,
    chains: Chains<'_>,
    class: &std::ffi::CStr,
    selector: &std::ffi::CStr,
) -> Result<Range<u64>> {
    Ok(method_record(image, chains, class, selector)?.0)
}

pub fn relative_method(
    image: &Image<'_>,
    chains: Chains<'_>,
    class: &std::ffi::CStr,
    selector: &std::ffi::CStr,
) -> Result<(Range<u64>, u64)> {
    let (function, relative) = method_record(image, chains, class, selector)?;
    Ok((
        function,
        relative.ok_or("Objective-C 方法需要相对实现指针")?,
    ))
}

fn method_record(
    image: &Image<'_>,
    chains: Chains<'_>,
    class: &std::ffi::CStr,
    selector: &std::ffi::CStr,
) -> Result<(Range<u64>, Option<u64>)> {
    let pointer = |address| -> Result<u64> {
        resolved(chains, address, image.data(address, 8)?.try_into()?)
            .ok_or_else(|| format!("找不到 Objective-C 指针 {address:#x}").into())
    };
    let wanted = selector.to_bytes_with_nul();
    let address = self::class(image, chains, class)?;
    let info = pointer(address + 32)? & !7;
    let methods = pointer(info + 32)?;
    let header = image.data(methods, 8)?;
    let flags = u32::from_le_bytes(header[..4].try_into()?);
    let count = u32::from_le_bytes(header[4..].try_into()?);
    let stride = u64::from(flags & 0xfffc);
    for i in 0..u64::from(count) {
        let entry = methods + 8 + i * stride;
        let (name, imp, field) = if flags >> 31 != 0 {
            let bytes = image.data(entry, 12)?;
            let relative = |at: usize| -> Result<u64> {
                Ok((entry + at as u64)
                    .checked_add_signed(i64::from(i32::from_le_bytes(
                        bytes[at..at + 4].try_into()?,
                    )))
                    .ok_or("方法地址溢出")?)
            };
            let address = relative(0)?;
            (
                if flags & 0x4000_0000 == 0 {
                    pointer(address)?
                } else {
                    address
                },
                relative(8)?,
                Some(entry + 8),
            )
        } else {
            (pointer(entry)?, pointer(entry + 16)?, None)
        };
        if image.data(name, wanted.len()).ok() == Some(wanted) {
            return image
                .function(imp)?
                .filter(|f| f.start == imp)
                .map(|f| (f, field))
                .ok_or_else(|| {
                    format!("找不到方法 {} 的函数入口", selector.to_string_lossy()).into()
                });
        }
    }
    Err(format!("找不到方法 {}", selector.to_string_lossy()).into())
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
        return arm_pointer(&body[..index], 1);
    }
    // Class-method stubs load the class into x0 before loading the selector into x1.
    ["__objc_stubs", "__objc_clsstubs"]
        .into_iter()
        .find_map(|name| {
            let (base, stubs) = image.section(name).ok()?;
            let i = usize::try_from(target.checked_sub(base)?).ok()?;
            stubs.get(i..i.checked_add(16)?)
        })?;
    arm_pointer(
        &arm64::instructions(image, &(target..target.checked_add(16)?)).ok()?,
        1,
    )
}

pub fn arm_pointer(body: &[arm64::Op], register: u8) -> Option<u64> {
    let index = arm64::argument(body, body.len(), register).ok()?;
    let load = body[index];
    if load.mnemonic() == Mnemonic::Mov
        && matches!(load.register(0), Some(Reg::X(_)))
        && matches!(load.register(1), Some(Reg::X(_)))
    {
        return arm_pointer(&body[..index], load.register(1)?.num());
    }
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
