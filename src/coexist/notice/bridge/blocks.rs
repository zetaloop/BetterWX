use crate::image::arm64::Op;
use crate::{
    Result,
    image::{Image, arm64, x64},
};
use niceasm::aarch64::{Mnemonic, Record, RegisterClass};
use niceasm::x86;
use std::{collections::BTreeMap, ops::Range};

pub(super) struct Descriptor {
    pub address: u64,
    pub copy: u64,
    pub dispose: u64,
    pub initialize: bool,
}
fn integer(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().unwrap())
}

pub(super) fn arm_address(image: &Image<'_>, body: &[Record], register: u8) -> Option<u64> {
    let i = arm64::argument(body, body.len(), register).ok()?;
    let op = body[i];
    match op.mnemonic() {
        Mnemonic::ADR | Mnemonic::ADRP => op.label(),
        Mnemonic::MOV => arm_address(image, &body[..i], op.reg(1)?),
        Mnemonic::ADD | Mnemonic::SUB => {
            let slot = op.adjustment()?;
            arm_address(image, &body[..i], slot.base)?.checked_add_signed(slot.offset)
        }
        Mnemonic::LDR => {
            let mem = op.memory()?;
            let slot = arm_address(image, &body[..i], mem.base)?.checked_add_signed(mem.offset)?;
            image.pointers().ok()?.get(&slot).copied()
        }
        _ => None,
    }
}

pub(super) fn x64_pointer(
    image: &Image<'_>,
    body: &[x86::Record],
    reg: x86::Register,
) -> Option<u64> {
    use x64::Op;
    use x86::{Mnemonic, Register as R};
    for (i, op) in body.iter().enumerate().rev() {
        let inst = op.instruction();
        if inst.flow().is_call()
            && matches!(
                reg,
                R::RAX | R::RDI | R::RSI | R::RDX | R::RCX | R::R8 | R::R9 | R::R10 | R::R11
            )
        {
            return None;
        }
        if !op.writes(reg) {
            continue;
        }
        if inst.register(0) != Some(reg) {
            return None;
        }
        return match inst.mnemonic() {
            Mnemonic::LEA if let Some(addr) = inst.ip_relative_memory_address() => Some(addr),
            Mnemonic::MOV if let Some(src) = inst.register(1) => {
                x64_pointer(image, &body[..i], src)
            }
            Mnemonic::MOV => image
                .pointers()
                .ok()?
                .get(&inst.ip_relative_memory_address()?)
                .copied(),
            Mnemonic::LEA => {
                let mem = op.memory()?;
                x64_pointer(image, &body[..i], mem.base)?.checked_add_signed(mem.displacement)
            }
            _ => None,
        };
    }
    None
}

pub(super) fn find(image: &Image<'_>, function: &Range<u64>, size: u64) -> Result<Descriptor> {
    let pointers = image.pointers()?;
    let mut found = BTreeMap::new();
    for a in image.addresses(function)? {
        if image
            .data(a, 16)
            .is_ok_and(|v| integer(&v[..8]) == 0 && integer(&v[8..]) == size)
            && let (Some(&copy), Some(&dispose)) =
                (pointers.get(&(a + 16)), pointers.get(&(a + 24)))
            && [copy, dispose].iter().all(|v| {
                image
                    .function(*v)
                    .is_ok_and(|r| r.is_some_and(|r| r.start == *v))
            })
        {
            found.insert(
                a,
                Descriptor {
                    address: a,
                    copy,
                    dispose,
                    initialize: false,
                },
            );
        }
    }
    if image.architecture() == object::Architecture::Aarch64 {
        let body = arm64::instructions(image, function)?;
        let mut candidates = Vec::new();
        for (i, q) in body.iter().enumerate() {
            if q.mnemonic() != Mnemonic::STR
                || !q.register(0).is_some_and(|r| r.class() == RegisterClass::Q)
            {
                continue;
            }
            let Some(mem) = q.memory() else { continue };
            let Some(address) = arm_address(image, &body[..i], mem.base)
                .and_then(|v| v.checked_add_signed(mem.offset))
            else {
                continue;
            };
            let Some(j) = (0..i).rev().find(|&j| {
                body[j].register(0) == q.register(0)
                    && !matches!(body[j].mnemonic(), Mnemonic::STR | Mnemonic::STP)
            }) else {
                continue;
            };
            if body[j].mnemonic() != Mnemonic::LDR {
                continue;
            }
            let Some(source) = body[j].memory().and_then(|m| {
                arm_address(image, &body[..j], m.base).and_then(|v| v.checked_add_signed(m.offset))
            }) else {
                continue;
            };
            if image
                .data(source, 16)
                .is_ok_and(|v| integer(&v[..8]) == 0 && integer(&v[8..]) == size)
            {
                candidates.push(address);
            }
        }
        for address in candidates {
            let mut fields = BTreeMap::new();
            for (i, q) in body.iter().enumerate() {
                if !matches!(q.mnemonic(), Mnemonic::STR | Mnemonic::STP) {
                    continue;
                }
                let Some(mem) = q.memory() else { continue };
                let Some(at) = arm_address(image, &body[..i], mem.base)
                    .and_then(|v| v.checked_add_signed(mem.offset))
                else {
                    continue;
                };
                for n in 0..if q.mnemonic() == Mnemonic::STP { 2 } else { 1 } {
                    let slot = at + n as u64 * 8;
                    if ![address + 16, address + 24].contains(&slot) {
                        continue;
                    }
                    if let Some(value) = q
                        .register(n)
                        .filter(|r| r.class() == RegisterClass::X)
                        .and_then(|r| arm_address(image, &body[..i], r.number()))
                    {
                        fields.insert(slot, value);
                    }
                }
            }
            if let (Some(&copy), Some(&dispose)) =
                (fields.get(&(address + 16)), fields.get(&(address + 24)))
            {
                found.insert(
                    address,
                    Descriptor {
                        address,
                        copy,
                        dispose,
                        initialize: true,
                    },
                );
            }
        }
    } else {
        use x86::{Mnemonic, Operand};
        let body = x64::instructions(image, function)?;
        let mut stores = BTreeMap::new();
        for (i, op) in body.iter().enumerate() {
            let inst = op.instruction();
            if inst.mnemonic() != Mnemonic::MOV {
                continue;
            }
            let Some(Operand::Memory(mem)) = inst.operand(0) else {
                continue;
            };
            let address = inst.ip_relative_memory_address().or_else(|| {
                x64_pointer(image, &body[..i], mem.base)?.checked_add_signed(mem.displacement)
            });
            let Some(address) = address else { continue };
            let value = match inst.operand(1) {
                Some(Operand::Immediate(n)) if mem.size == 8 => Some(n),
                Some(Operand::Register(src)) => x64_pointer(image, &body[..i], src),
                _ => None,
            };
            if let Some(value) = value {
                stores.insert(address, value);
            }
        }
        for (&slot, &value) in &stores {
            if value != size || slot < 8 || stores.get(&(slot - 8)) != Some(&0) {
                continue;
            }
            let address = slot - 8;
            if let (Some(&copy), Some(&dispose)) =
                (stores.get(&(address + 16)), stores.get(&(address + 24)))
            {
                found.insert(
                    address,
                    Descriptor {
                        address,
                        copy,
                        dispose,
                        initialize: true,
                    },
                );
            }
        }
    }
    if found.len() != 1 {
        return Err(format!(
            "无法唯一定位大小为 {size} 的通知回调描述：{:x?}",
            found.keys().collect::<Vec<_>>()
        )
        .into());
    }
    let result = found.into_values().next().unwrap();
    for address in [result.copy, result.dispose] {
        if !image.function(address)?.is_some_and(|f| f.start == address) {
            return Err("找不到通知回调的对象管理函数".into());
        }
    }
    Ok(result)
}
