use crate::{
    Result,
    image::{Image, arm64},
};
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

pub(super) fn arm_address(image: &Image<'_>, body: &[arm64::Op], register: u8) -> Option<u64> {
    use exarmo_aarch64::{Mnemonic, Operand};
    let i = arm64::argument(body, body.len(), register).ok()?;
    let op = body[i];
    match op.mnemonic() {
        Mnemonic::Adr | Mnemonic::Adrp => op.instruction.operands().iter().find_map(|v| {
            if let Operand::Label { offset, pc } = v {
                Some(pc.target(op.address, *offset, 64))
            } else {
                None
            }
        }),
        Mnemonic::Mov => arm_address(image, &body[..i], op.register(1)?.num()),
        Mnemonic::Add | Mnemonic::Sub => {
            let delta = op.instruction.operands().iter().find_map(|v| {
                if let Operand::Imm { value, modifier } = v {
                    Some(*value << modifier.and_then(|m| m.amount).unwrap_or(0))
                } else {
                    None
                }
            })?;
            arm_address(image, &body[..i], op.register(1)?.num())?.checked_add_signed(
                if op.mnemonic() == Mnemonic::Sub {
                    -delta
                } else {
                    delta
                },
            )
        }
        Mnemonic::Ldr => {
            let mem = op.memory()?;
            let slot = arm_address(image, &body[..i], mem.base)?.checked_add_signed(mem.offset)?;
            image.pointers().ok()?.get(&slot).copied()
        }
        _ => None,
    }
}

pub(super) fn x64_pointer(
    image: &Image<'_>,
    body: &[iced_x86::Instruction],
    reg: iced_x86::Register,
) -> Option<u64> {
    use iced_x86::{
        Mnemonic, OpAccess, OpKind,
        Register::{R8, R9, R10, R11, RAX, RCX, RDI, RDX, RSI},
    };
    let mut usage = iced_x86::InstructionInfoFactory::new();
    for (i, q) in body.iter().enumerate().rev() {
        if q.mnemonic() == Mnemonic::Call
            && matches!(reg, RAX | RDI | RSI | RDX | RCX | R8 | R9 | R10 | R11)
        {
            return None;
        }
        if !usage.info(q).used_registers().iter().any(|r| {
            r.register().full_register() == reg
                && matches!(
                    r.access(),
                    OpAccess::Write
                        | OpAccess::CondWrite
                        | OpAccess::ReadWrite
                        | OpAccess::ReadCondWrite
                )
        }) {
            continue;
        }
        if q.op0_register() != reg {
            return None;
        }
        return match q.mnemonic() {
            Mnemonic::Lea if q.is_ip_rel_memory_operand() => Some(q.ip_rel_memory_address()),
            Mnemonic::Mov if q.op1_kind() == OpKind::Register => {
                x64_pointer(image, &body[..i], q.op1_register())
            }
            Mnemonic::Mov if q.is_ip_rel_memory_operand() => image
                .pointers()
                .ok()?
                .get(&q.ip_rel_memory_address())
                .copied(),
            Mnemonic::Lea => x64_pointer(image, &body[..i], q.memory_base())?
                .checked_add_signed(q.memory_displacement64() as i64),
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
        use exarmo_aarch64::{Mnemonic, Reg};
        let body = arm64::instructions(image, function)?;
        let mut candidates = Vec::new();
        for (i, q) in body.iter().enumerate() {
            if q.mnemonic() != Mnemonic::Str || !matches!(q.register(0), Some(Reg::Q(_))) {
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
                    && !matches!(body[j].mnemonic(), Mnemonic::Str | Mnemonic::Stp)
            }) else {
                continue;
            };
            if body[j].mnemonic() != Mnemonic::Ldr {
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
                if !matches!(q.mnemonic(), Mnemonic::Str | Mnemonic::Stp) {
                    continue;
                }
                let Some(mem) = q.memory() else { continue };
                let Some(at) = arm_address(image, &body[..i], mem.base)
                    .and_then(|v| v.checked_add_signed(mem.offset))
                else {
                    continue;
                };
                for n in 0..if q.mnemonic() == Mnemonic::Stp { 2 } else { 1 } {
                    let slot = at + n as u64 * 8;
                    if ![address + 16, address + 24].contains(&slot) {
                        continue;
                    }
                    if let Some(value) = q
                        .register(n)
                        .filter(|r| matches!(r, Reg::X(_)))
                        .and_then(|r| arm_address(image, &body[..i], r.num()))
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
        use iced_x86::{Mnemonic, OpKind};
        let body = image.instructions(function)?;
        let mut stores = BTreeMap::new();
        for (i, q) in body.iter().enumerate() {
            if q.mnemonic() != Mnemonic::Mov || q.op0_kind() != OpKind::Memory {
                continue;
            }
            let address = if q.is_ip_rel_memory_operand() {
                Some(q.ip_rel_memory_address())
            } else {
                x64_pointer(image, &body[..i], q.memory_base())
                    .and_then(|v| v.checked_add_signed(q.memory_displacement64() as i64))
            };
            let Some(address) = address else { continue };
            let value = match q.op1_kind() {
                OpKind::Immediate32to64 => Some(q.immediate32to64() as u64),
                OpKind::Immediate64 => Some(q.immediate64()),
                OpKind::Register => x64_pointer(image, &body[..i], q.op1_register()),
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
