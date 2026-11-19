use std::cell::Cell;

use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory,
    InstructionInfoOptions, Mnemonic, OpAccess, OpKind, Register,
};

use super::{
    Memory,
    constants::{Constants, Literals},
    flow::Flow,
};
use crate::Result;

pub struct Analysis {
    body: Vec<Instruction>,
    flow: Flow<u64>,
    factory: InstructionInfoFactory,
    values: Values,
}

impl Default for Analysis {
    fn default() -> Self {
        Self {
            body: Vec::new(),
            flow: Flow::default(),
            factory: InstructionInfoFactory::new(),
            values: Values::default(),
        }
    }
}

#[derive(Default)]
struct Values {
    scalars: [u64; 16],
    vectors: [[Option<u8>; 16]; 32],
    integers: u16,
    simd: u32,
    reads: Cell<u16>,
    writes: u16,
}

impl Values {
    fn get(&self, register: Register) -> Option<u64> {
        match register {
            Register::None | Register::CS | Register::DS | Register::ES | Register::SS => Some(0),
            _ if self.integers == 0 => None,
            _ => {
                let narrow = register.is_gpr32();
                if !narrow && !register.is_gpr64() {
                    return None;
                }
                let index = register.number();
                if self.integers & (1 << index) == 0 {
                    return None;
                }
                self.reads
                    .set(self.reads.get() | ((1 << index) & !self.writes));
                let value = self.scalars[index];
                Some(if narrow {
                    u64::from(value as u32)
                } else {
                    value
                })
            }
        }
    }

    fn set(&mut self, register: Register, value: Option<u64>) {
        let narrow = register.is_gpr32();
        if let Some(value) = value.filter(|_| narrow || register.is_gpr64()) {
            let index = register.number();
            self.writes |= 1 << index;
            self.scalars[index] = if narrow {
                u64::from(value as u32)
            } else {
                value
            };
            self.integers |= 1 << index;
        } else if self.integers != 0 {
            let mask = 1 << register.full_register().number();
            self.writes |= mask;
            self.integers &= !mask;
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
        if self.integers != 0 && register.is_gpr() {
            let mask = 1 << register.full_register().number();
            self.writes |= mask;
            self.integers &= !mask;
        } else if self.simd != 0 && (register.is_xmm() || register.is_ymm() || register.is_zmm()) {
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

pub(super) fn analyze(
    image: Memory<'_, '_>,
    function: &std::ops::Range<u64>,
    queries: &std::collections::BTreeSet<String>,
    analysis: &mut Analysis,
    mut record: impl FnMut(u64, usize, u64, bool) -> Result<()>,
) -> Result<Literals> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let Analysis {
        body,
        flow,
        factory,
        values,
    } = analysis;
    flow.clear();
    let mut decoder = Decoder::with_ip(64, bytes, function.start, DecoderOptions::NONE);
    let mut count = 0;
    while decoder.can_decode() {
        if count == body.len() {
            body.push(Instruction::default());
        }
        let instruction = &mut body[count];
        decoder.decode_out(instruction);
        count += 1;
        let control = instruction.flow_control();
        if matches!(
            control,
            FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall
        ) {
            continue;
        }
        let target = matches!(
            control,
            FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
        )
        .then(|| instruction.near_branch_target().checked_sub(function.start))
        .flatten()
        .filter(|&target| target < bytes.len() as u64)
        .map(|target| target as usize);
        flow.branch(count, target, control == FlowControl::ConditionalBranch);
    }
    let body = &body[..count];
    flow.finish(body.len(), |target| {
        body.binary_search_by_key(&(function.start + target as u64), Instruction::ip)
            .ok()
    });
    let mut volatile = [
        Register::RAX,
        Register::RCX,
        Register::RDX,
        Register::R8,
        Register::R9,
        Register::R10,
        Register::R11,
        Register::RSP,
    ]
    .into_iter()
    .fold(0_u16, |mask, register| mask | (1 << register.number()));
    if image.file.format() == object::BinaryFormat::MachO {
        volatile |= (1 << Register::RSI.number()) | (1 << Register::RDI.number());
    }
    let mut constants = Constants::new(queries);
    while let Some(block) = flow.next() {
        values.integers = flow.load(block, &mut values.scalars) as u16;
        values.simd = 0;
        values.reads.set(0);
        values.writes = 0;
        let range = &flow.blocks[block].instructions;
        for instruction in &body[range.start as usize..range.end as usize] {
            let memory = if instruction.is_ip_rel_memory_operand() {
                Some(instruction.ip_rel_memory_address())
            } else {
                (0..instruction.op_count())
                    .find(|index| instruction.op_kind(*index) == OpKind::Memory)
                    .filter(|_| values.get(instruction.memory_base()).is_some())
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
                    values.writes |= volatile;
                    values.integers &= !volatile;
                    values.simd = 0;
                    constants.flush();
                    continue;
                }
                FlowControl::UnconditionalBranch => continue,
                FlowControl::ConditionalBranch if instruction.is_jcc_short_or_near() => continue,
                FlowControl::Next | FlowControl::ConditionalBranch => {}
                _ => {
                    values.writes = u16::MAX;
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
                        operand(instruction, 1, values)
                    };
                    values.set(destination, value);
                    continue;
                }
                let scalar = operand(instruction, 1, values).map(u64::to_le_bytes);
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
                        operand(instruction, 0, values)
                            .zip(operand(instruction, 1, values))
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
                let info = factory.info_options(instruction, options);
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
        flow.blocks[block].reads = u32::from(values.reads.get());
        flow.blocks[block].writes = u32::from(values.writes);
        flow.submit(block, &values.scalars, u32::from(values.integers));
    }
    Ok(constants.finish())
}
