use std::collections::{BTreeSet, VecDeque};

use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory,
    InstructionInfoOptions, Mnemonic, OpAccess, OpKind, Register,
};

use super::{
    Image,
    constants::{Constants, Literals},
};
use crate::Result;

struct Values {
    scalars: [u64; 16],
    vectors: [[Option<u8>; 16]; 32],
    integers: u16,
    simd: u32,
}

impl Values {
    fn get(&self, register: Register) -> Option<u64> {
        match register {
            Register::None | Register::CS | Register::DS | Register::ES | Register::SS => Some(0),
            register if register.is_gpr() => {
                let index = register.full_register().number();
                if self.integers & (1 << index) == 0 {
                    return None;
                }
                if register.is_gpr64() {
                    Some(self.scalars[index])
                } else if register.is_gpr32() {
                    Some(u64::from(self.scalars[index] as u32))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn set(&mut self, register: Register, value: Option<u64>) {
        let index = register.full_register().number();
        if let Some(value) = value.filter(|_| register.is_gpr32() || register.is_gpr64()) {
            self.scalars[index] = if register.is_gpr32() {
                u64::from(value as u32)
            } else {
                value
            };
            self.integers |= 1 << index;
        } else {
            self.integers &= !(1 << index);
        }
    }

    fn vector(&self, index: usize) -> &[Option<u8>; 16] {
        if self.simd & (1 << index) != 0 {
            &self.vectors[index]
        } else {
            &[None; 16]
        }
    }

    fn set_vector(&mut self, index: usize, value: [Option<u8>; 16]) {
        if value.iter().any(Option::is_some) {
            self.vectors[index] = value;
            self.simd |= 1 << index;
        } else {
            self.simd &= !(1 << index);
        }
    }

    fn forget(&mut self, register: Register) {
        if register.is_gpr() {
            self.integers &= !(1 << register.full_register().number());
        } else if register.is_xmm() || register.is_ymm() || register.is_zmm() {
            self.simd &= !(1 << register.number());
        }
    }
}

fn operand(instruction: &Instruction, index: u32, values: &Values) -> Option<u64> {
    match instruction.op_kind(index) {
        OpKind::Register if instruction.op_register(index).is_gpr() => {
            values.get(instruction.op_register(index))
        }
        OpKind::Immediate8
        | OpKind::Immediate16
        | OpKind::Immediate32
        | OpKind::Immediate64
        | OpKind::Immediate8to16
        | OpKind::Immediate8to32
        | OpKind::Immediate32to64 => Some(instruction.immediate(index)),
        _ => None,
    }
}

pub fn analyze(
    image: &Image<'_>,
    function: &std::ops::Range<u64>,
    queries: &std::collections::BTreeSet<String>,
    factory: &mut InstructionInfoFactory,
    mut record: impl FnMut(u64, usize, u64, bool) -> Result<()>,
) -> Result<Literals> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let mut values = Values {
        scalars: [0; 16],
        vectors: [[None; 16]; 32],
        integers: 0,
        simd: 0,
    };
    let mut constants = Constants::new(queries);
    let body: Vec<_> = Decoder::with_ip(64, bytes, function.start, DecoderOptions::NONE)
        .into_iter()
        .collect();
    if body.is_empty() {
        return Ok(constants.finish());
    }
    let mut starts = BTreeSet::from([0, body.len()]);
    for (index, instruction) in body.iter().enumerate() {
        if matches!(
            instruction.flow_control(),
            FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
        ) && let Ok(target) =
            body.binary_search_by_key(&instruction.near_branch_target(), Instruction::ip)
        {
            starts.insert(target);
        }
        if !matches!(
            instruction.flow_control(),
            FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall
        ) {
            starts.insert(index + 1);
        }
    }
    let starts: Vec<_> = starts.into_iter().collect();
    let mut inputs = vec![None; starts.len() - 1];
    inputs[0] = Some(([0; 16], 0_u16));
    let mut pending = VecDeque::from([0]);
    let mut remaining = 0..inputs.len();
    while let Some(block) = pending.pop_front().or_else(|| {
        let block = remaining.find(|&block| inputs[block].is_none())?;
        inputs[block] = Some(([0; 16], 0));
        Some(block)
    }) {
        (values.scalars, values.integers) = inputs[block].expect("block input");
        values.simd = 0;
        for &instruction in &body[starts[block]..starts[block + 1]] {
            let memory = if instruction.is_ip_rel_memory_operand() {
                Some(instruction.ip_rel_memory_address())
            } else {
                (0..instruction.op_count())
                    .find(|index| instruction.op_kind(*index) == OpKind::Memory)
                    .and_then(|index| {
                        instruction.virtual_address(index, 0, |register, _, _| values.get(register))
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
            match instruction.flow_control() {
                FlowControl::Call | FlowControl::IndirectCall => {
                    for register in [
                        Register::RAX,
                        Register::RCX,
                        Register::RDX,
                        Register::R8,
                        Register::R9,
                        Register::R10,
                        Register::R11,
                        Register::RSP,
                    ] {
                        values.forget(register);
                    }
                    if image.format() == object::BinaryFormat::MachO {
                        values.forget(Register::RSI);
                        values.forget(Register::RDI);
                    }
                    values.simd = 0;
                    constants.flush();
                    continue;
                }
                FlowControl::Next
                | FlowControl::ConditionalBranch
                | FlowControl::UnconditionalBranch => {}
                _ => {
                    values.integers = 0;
                    values.simd = 0;
                    constants.flush();
                    continue;
                }
            }
            let mnemonic = instruction.mnemonic();
            let destination = instruction.op0_register();
            let source = instruction.op1_register();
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
            ) && matches!(instruction.op0_kind(), OpKind::Register | OpKind::Memory)
            {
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
                if destination.is_gpr() {
                    let value = if instruction.op1_kind() == OpKind::Memory {
                        memory
                            .and_then(|address| image.constant(address, size))
                            .map(|data| {
                                let mut bytes = [0; 8];
                                bytes[..size].copy_from_slice(data);
                                u64::from_le_bytes(bytes)
                            })
                    } else if source.is_xmm() {
                        let data = values.vector(source.number());
                        data[..size].iter().all(Option::is_some).then(|| {
                            u64::from_le_bytes(std::array::from_fn(|index| {
                                if index < size {
                                    data[index].expect("known byte")
                                } else {
                                    0
                                }
                            }))
                        })
                    } else {
                        operand(&instruction, 1, &values)
                    };
                    values.set(destination, value);
                    continue;
                }
                let scalar = operand(&instruction, 1, &values).map(u64::to_le_bytes);
                let bytes = (instruction.op1_kind() == OpKind::Memory)
                    .then(|| memory.and_then(|address| image.constant(address, size)))
                    .flatten();
                let data = (0..size).map(|index| {
                    if instruction.op1_kind() == OpKind::Memory {
                        bytes.map(|bytes| bytes[index])
                    } else if source.is_xmm() {
                        values.vector(source.number())[index]
                    } else {
                        scalar.and_then(|bytes| bytes.get(index).copied())
                    }
                });
                if instruction.op0_kind() == OpKind::Memory {
                    if let Some(address) = memory {
                        constants.store(address, data);
                    }
                } else if destination.is_xmm() {
                    let mut value = if instruction.op1_kind() == OpKind::Register
                        && matches!(mnemonic, Mnemonic::Movsd | Mnemonic::Movss)
                    {
                        *values.vector(destination.number())
                    } else {
                        [Some(0); 16]
                    };
                    for (index, byte) in data.enumerate() {
                        value[index] = byte;
                    }
                    values.set_vector(destination.number(), value);
                }
                continue;
            }
            if mnemonic == Mnemonic::Lea && destination.is_gpr() {
                values.set(destination, memory);
                continue;
            }
            if matches!(
                mnemonic,
                Mnemonic::Add | Mnemonic::Sub | Mnemonic::And | Mnemonic::Or | Mnemonic::Xor
            ) {
                if instruction.op0_kind() == OpKind::Register && destination.is_gpr() {
                    let value = if mnemonic == Mnemonic::Xor
                        && instruction.op1_kind() == OpKind::Register
                        && destination == source
                    {
                        Some(0)
                    } else {
                        operand(&instruction, 0, &values)
                            .zip(operand(&instruction, 1, &values))
                            .map(|(left, right)| match mnemonic {
                                Mnemonic::Add => left.wrapping_add(right),
                                Mnemonic::Sub => left.wrapping_sub(right),
                                Mnemonic::And => left & right,
                                Mnemonic::Or => left | right,
                                Mnemonic::Xor => left ^ right,
                                _ => unreachable!(),
                            })
                    };
                    values.set(destination, value);
                    continue;
                }
                if instruction.op0_kind() == OpKind::Memory {
                    if let Some(address) = memory {
                        constants.invalidate(address, instruction.memory_size().size());
                    }
                    continue;
                }
            }
            if matches!(mnemonic, Mnemonic::Pxor | Mnemonic::Xorps | Mnemonic::Xorpd)
                && instruction.op0_kind() == OpKind::Register
                && destination.is_xmm()
            {
                if instruction.op1_kind() == OpKind::Register && destination == source {
                    values.set_vector(destination.number(), [Some(0); 16]);
                } else {
                    values.forget(destination);
                }
                continue;
            }
            if matches!(mnemonic, Mnemonic::Cmp | Mnemonic::Test | Mnemonic::Nop) {
                continue;
            }
            let registers = values.integers != 0 || values.simd != 0;
            let stored = memory.is_some() && !constants.is_empty();
            if registers || stored {
                let options = if registers {
                    0
                } else {
                    InstructionInfoOptions::NO_REGISTER_USAGE
                } | if stored {
                    0
                } else {
                    InstructionInfoOptions::NO_MEMORY_USAGE
                };
                let info = factory.info_options(&instruction, options);
                for used in info.used_registers() {
                    if matches!(
                        used.access(),
                        OpAccess::Write
                            | OpAccess::CondWrite
                            | OpAccess::ReadWrite
                            | OpAccess::ReadCondWrite
                    ) {
                        values.forget(used.register());
                    }
                }
                if let Some(address) = memory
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
                    constants.invalidate(address, instruction.memory_size().size());
                }
            }
        }
        constants.flush();
        let last = &body[starts[block + 1] - 1];
        let target = matches!(
            last.flow_control(),
            FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
        )
        .then(|| {
            body.binary_search_by_key(&last.near_branch_target(), Instruction::ip)
                .ok()
        })
        .flatten()
        .and_then(|index| starts.binary_search(&index).ok());
        let following = matches!(
            last.flow_control(),
            FlowControl::Next
                | FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::ConditionalBranch
        )
        .then_some(block + 1)
        .filter(|index| *index < inputs.len());
        for target in [target, following].into_iter().flatten() {
            let Some((scalars, integers)) = &mut inputs[target] else {
                inputs[target] = Some((values.scalars, values.integers));
                pending.push_back(target);
                continue;
            };
            let mut common = *integers & values.integers;
            for (index, (left, right)) in scalars.iter().zip(values.scalars).enumerate() {
                if *left != right {
                    common &= !(1 << index);
                }
            }
            if common != *integers {
                *integers = common;
                pending.push_back(target);
            }
        }
    }
    Ok(constants.finish())
}
