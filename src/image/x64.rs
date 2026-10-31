use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess,
    OpKind, Register,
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
        OpKind::Register => value(instruction.op_register(index), values),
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
    mut record: impl FnMut(u64, usize, u64) -> Result<()>,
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
            record(instruction.ip(), instruction.len(), target)?;
        }
        if instruction.op0_kind() == OpKind::NearBranch64 {
            record(
                instruction.ip(),
                instruction.len(),
                instruction.near_branch_target(),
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
        for used in factory.info(&instruction).used_registers() {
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
