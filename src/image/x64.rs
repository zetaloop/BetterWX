use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfo, InstructionInfoFactory,
    Mnemonic, OpAccess, OpKind, Register,
};

use super::{
    Image,
    constants::{Constants, Literals},
};
use crate::Result;

fn value(register: Register, values: &[Option<u64>; 16]) -> Option<u64> {
    match register {
        Register::None | Register::CS | Register::DS | Register::ES | Register::SS => Some(0),
        register if register.is_gpr64() => values[register.number()],
        register if register.is_gpr32() => {
            values[register.full_register().number()].map(|value| u64::from(value as u32))
        }
        _ => None,
    }
}

fn operand(instruction: &Instruction, index: u32, values: &[Option<u64>; 16]) -> Option<u64> {
    match instruction.op_kind(index) {
        OpKind::Register if instruction.op_register(index).is_gpr() => {
            value(instruction.op_register(index), values)
        }
        OpKind::Immediate8
        | OpKind::Immediate16
        | OpKind::Immediate32
        | OpKind::Immediate64
        | OpKind::Immediate8to16
        | OpKind::Immediate8to32
        | OpKind::Immediate8to64
        | OpKind::Immediate32to64 => Some(instruction.immediate(index)),
        _ => None,
    }
}

pub fn references(
    bytes: &[u8],
    address: u64,
    factory: &mut InstructionInfoFactory,
    record: impl FnMut(u64, usize, u64, bool) -> Result<()>,
) -> Result<()> {
    trace(bytes, address, factory, record, |_, _, _, _| {})
}

fn trace(
    bytes: &[u8],
    address: u64,
    factory: &mut InstructionInfoFactory,
    mut record: impl FnMut(u64, usize, u64, bool) -> Result<()>,
    mut observe: impl FnMut(&Instruction, &InstructionInfo, Option<u64>, &mut [Option<u64>; 16]),
) -> Result<()> {
    let mut values = [None; 16];
    let mut decoder = Decoder::with_ip(64, bytes, address, DecoderOptions::NONE);
    let mut instruction = Instruction::default();
    while decoder.can_decode() {
        decoder.decode_out(&mut instruction);
        let memory = if instruction.is_ip_rel_memory_operand() {
            Some(instruction.ip_rel_memory_address())
        } else {
            (0..instruction.op_count())
                .find(|index| instruction.op_kind(*index) == OpKind::Memory)
                .and_then(|index| {
                    instruction.virtual_address(index, 0, |register, _, _| value(register, &values))
                })
        };
        if let Some(target) = memory {
            record(instruction.ip(), instruction.len(), target, true)?;
        }
        if instruction.op0_kind() == OpKind::NearBranch64 {
            record(
                instruction.ip(),
                instruction.len(),
                instruction.near_branch_target(),
                false,
            )?;
        }
        let destination = instruction.op0_register();
        let updated = if instruction.op0_kind() == OpKind::Register
            && (destination.is_gpr32() || destination.is_gpr64())
        {
            match instruction.mnemonic() {
                Mnemonic::Mov => operand(&instruction, 1, &values),
                Mnemonic::Lea => memory,
                Mnemonic::Xor
                    if instruction.op1_kind() == OpKind::Register
                        && destination == instruction.op1_register() =>
                {
                    Some(0)
                }
                Mnemonic::Add | Mnemonic::Sub | Mnemonic::And | Mnemonic::Or | Mnemonic::Xor => {
                    operand(&instruction, 0, &values)
                        .zip(operand(&instruction, 1, &values))
                        .map(|(left, right)| match instruction.mnemonic() {
                            Mnemonic::Add => left.wrapping_add(right),
                            Mnemonic::Sub => left.wrapping_sub(right),
                            Mnemonic::And => left & right,
                            Mnemonic::Or => left | right,
                            Mnemonic::Xor => left ^ right,
                            _ => unreachable!(),
                        })
                }
                _ => None,
            }
        } else {
            None
        };
        let info = factory.info(&instruction);
        for used in info.used_registers() {
            if matches!(
                used.access(),
                OpAccess::Write
                    | OpAccess::CondWrite
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite
            ) && used.register().is_gpr()
            {
                values[used.register().full_register().number()] = None;
            }
        }
        if let Some(value) = updated {
            values[destination.full_register().number()] = Some(if destination.is_gpr32() {
                u64::from(value as u32)
            } else {
                value
            });
        }
        observe(&instruction, info, memory, &mut values);
        match instruction.flow_control() {
            FlowControl::Call | FlowControl::IndirectCall => {
                for register in [
                    Register::RAX,
                    Register::RCX,
                    Register::RDX,
                    Register::RSI,
                    Register::RDI,
                    Register::R8,
                    Register::R9,
                    Register::R10,
                    Register::R11,
                ] {
                    values[register.number()] = None;
                }
            }
            FlowControl::Next => {}
            _ => values.fill(None),
        }
    }
    Ok(())
}

pub fn analyze(
    image: &Image<'_>,
    function: &std::ops::Range<u64>,
    queries: &std::collections::BTreeSet<String>,
    factory: &mut InstructionInfoFactory,
    record: impl FnMut(u64, usize, u64, bool) -> Result<()>,
) -> Result<Literals> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let mut vectors = [[None; 16]; 32];
    let mut constants = Constants::new(queries);
    trace(
        bytes,
        function.start,
        factory,
        record,
        |instruction, info, memory, values| {
            let mnemonic = instruction.mnemonic();
            let destination = instruction.op0_register();
            let source = instruction.op1_register();
            let mut updated = None;
            let mut stored = false;
            if matches!(
                mnemonic,
                Mnemonic::Mov
                    | Mnemonic::Movaps
                    | Mnemonic::Movapd
                    | Mnemonic::Movups
                    | Mnemonic::Movupd
                    | Mnemonic::Movdqa
                    | Mnemonic::Movdqu
                    | Mnemonic::Movsd
                    | Mnemonic::Movss
                    | Mnemonic::Movq
                    | Mnemonic::Movd
            ) {
                let size = if instruction.op0_kind() == OpKind::Memory
                    || instruction.op1_kind() == OpKind::Memory
                {
                    instruction.memory_size().size()
                } else if destination.is_gpr() {
                    destination.size()
                } else {
                    match mnemonic {
                        Mnemonic::Movsd | Mnemonic::Movq => 8,
                        Mnemonic::Movss | Mnemonic::Movd => 4,
                        _ => 16,
                    }
                };
                let mut data = [None; 16];
                if instruction.op1_kind() == OpKind::Memory {
                    let bytes = memory.and_then(|address| image.constant(address, size));
                    for (index, byte) in data[..size].iter_mut().enumerate() {
                        *byte = bytes.map(|bytes| bytes[index]);
                    }
                } else if instruction.op1_kind() == OpKind::Register && source.is_xmm() {
                    data[..size].copy_from_slice(&vectors[source.number()][..size]);
                } else {
                    let bytes = operand(instruction, 1, values).map(u64::to_le_bytes);
                    for (index, byte) in data[..size].iter_mut().enumerate() {
                        *byte = bytes.and_then(|bytes| bytes.get(index).copied());
                    }
                }
                if instruction.op0_kind() == OpKind::Memory {
                    if let Some(address) = memory {
                        constants.store(address, &data[..size]);
                        stored = true;
                    }
                } else if destination.is_xmm() {
                    let mut value = if instruction.op1_kind() == OpKind::Register
                        && matches!(mnemonic, Mnemonic::Movsd | Mnemonic::Movss)
                    {
                        vectors[destination.number()]
                    } else {
                        [Some(0); 16]
                    };
                    value[..size].copy_from_slice(&data[..size]);
                    updated = Some((destination.number(), value));
                } else if destination.is_gpr32() || destination.is_gpr64() {
                    values[destination.full_register().number()] =
                        data[..size].iter().all(Option::is_some).then(|| {
                            u64::from_le_bytes(std::array::from_fn(|index| {
                                data[index].unwrap_or(0)
                            }))
                        });
                }
            } else if matches!(mnemonic, Mnemonic::Pxor | Mnemonic::Xorps | Mnemonic::Xorpd)
                && instruction.op0_kind() == OpKind::Register
                && destination.is_xmm()
                && instruction.op1_kind() == OpKind::Register
                && destination == source
            {
                updated = Some((destination.number(), [Some(0); 16]));
            }
            if !stored
                && let Some(address) = memory
                && info.used_memory().iter().any(|memory| {
                    matches!(
                        memory.access(),
                        OpAccess::Write
                            | OpAccess::CondWrite
                            | OpAccess::ReadWrite
                            | OpAccess::ReadCondWrite
                    )
                })
            {
                let size = instruction.memory_size().size();
                if size == 0 {
                    constants.clear();
                } else {
                    constants.store(address, &vec![None; size]);
                }
            }
            for used in info.used_registers() {
                if matches!(
                    used.access(),
                    OpAccess::Write
                        | OpAccess::CondWrite
                        | OpAccess::ReadWrite
                        | OpAccess::ReadCondWrite
                ) && (used.register().is_xmm()
                    || used.register().is_ymm()
                    || used.register().is_zmm())
                {
                    vectors[used.register().number()] = [None; 16];
                }
            }
            if let Some((index, value)) = updated {
                vectors[index] = value;
            }
            if instruction.flow_control() != FlowControl::Next {
                vectors.fill([None; 16]);
                constants.flush();
            }
        },
    )?;
    Ok(constants.finish())
}
