use std::{cell::Cell, ops::Range};

use niceasm::x86::{
    Access, Bitness::Bits64, Block, BlockLayout, Code, Decoder, EntryMap, FlowKind, Instruction,
    Mnemonic, Operand, Record, Register, RegisterClass, RegisterInput, Target,
};

use super::{
    Image, Memory,
    constants::{Constants, Literals},
    flow::Flow,
};
use crate::{Result, feature::Edit};

pub fn decoder<'a>(image: &Image<'a>, function: &Range<u64>) -> Result<Decoder<'a>> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    Ok(Decoder::new(Bits64, bytes, function.start))
}

pub(super) fn assembly(bytes: &[u8], base: u64, range: Range<u64>) -> (u64, String) {
    let mut decoder = Decoder::new(Bits64, bytes, base);
    let mut first = range.start;
    let mut lines = Vec::new();
    while decoder.position() < bytes.len() && decoder.ip() < range.end {
        let offset = decoder.position();
        let instruction = decoder.decode();
        if decoder.ip() <= range.start {
            continue;
        }
        first = first.min(base + offset as u64);
        lines.push(match instruction {
            Ok(inst) => inst.to_string(),
            Err(_) => format!("{:02X?}", &bytes[offset..decoder.position()]),
        });
    }
    let text = lines
        .chunk_by(|left, right| left == right)
        .map(|run| match run {
            [line] => line.clone(),
            _ => format!("{} × {}", run[0], run.len()),
        })
        .collect::<Vec<_>>()
        .join("; ");
    (first, text)
}

pub fn instructions(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Record>> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let mut decoder = Decoder::new(Bits64, bytes, function.start);
    // Mach-O function ranges extend through alignment bytes up to the next entry.
    let end = if image.format() == object::BinaryFormat::MachO {
        bytes.iter().rposition(|&b| b != 0).map_or(0, |i| i + 1)
    } else {
        bytes.len()
    };
    let mut body = Vec::new();
    while decoder.position() < end {
        body.push(decoder.decode_record()?);
    }
    Ok(body)
}

pub trait Op {
    fn end(&self) -> u64;
    fn call_target(&self) -> Option<u64>;
    fn memory(&self) -> Option<niceasm::x86::Memory>;
    fn writes(&self, register: Register) -> bool;
}

impl Op for Record {
    fn end(&self) -> u64 {
        self.ip() + self.bytes().len() as u64
    }

    fn call_target(&self) -> Option<u64> {
        let inst = self.instruction();
        (inst.flow().kind == FlowKind::DirectCall).then_some(inst.near_branch_target()?)
    }

    fn memory(&self) -> Option<niceasm::x86::Memory> {
        let inst = self.instruction();
        match inst.operand(inst.memory_operand_index()?)? {
            Operand::Memory(mem) => Some(mem),
            _ => None,
        }
    }

    fn writes(&self, register: Register) -> bool {
        self.instruction().effects(Bits64).registers().any(|used| {
            used.access.may_write() && used.register.enclosing(Bits64) == register.enclosing(Bits64)
        })
    }
}

pub fn dword(register: Register) -> Result<Register> {
    Register::all()
        .find(|r| {
            r.class() == RegisterClass::GPR32 && r.enclosing(Bits64) == register.enclosing(Bits64)
        })
        .ok_or_else(|| format!("找不到 {register} 对应的 32 位通用寄存器").into())
}

pub fn calls(body: &[Record]) -> impl DoubleEndedIterator<Item = (usize, u64)> + '_ {
    body.iter()
        .enumerate()
        .filter_map(|(index, op)| Some((index, op.call_target()?)))
}

pub struct SharedRelease {
    pub range: Range<usize>,
    pub slot: i64,
    pub owner: Register,
    pub target: u64,
}

pub fn shared_releases(body: &[Record]) -> impl Iterator<Item = SharedRelease> + '_ {
    use Register as R;
    body.array_windows().enumerate().filter_map(|(i, ops)| {
        let [
            load,
            test,
            empty,
            delta,
            sub,
            count,
            alive,
            table,
            first,
            drop,
            second,
            release,
        ] = ops;
        let slot = load.memory()?;
        let owner = load.instruction().register(0)?;
        let at = |op: &Record, base, offset| {
            op.memory().is_some_and(|m| {
                m.base == base && m.index == R::INVALID && m.displacement == offset
            })
        };
        if load.instruction().code() != Code::MOV_GPR64_RM64
            || slot.base != R::RBP
            || slot.index != R::INVALID
            || test.instruction().mnemonic() != Mnemonic::TEST
            || !test.instruction().operands().eq([owner.into(); 2])
            || empty.instruction().mnemonic() != Mnemonic::JZ
            || empty.instruction().near_branch_target() != Some(release.end())
            || delta.instruction().mnemonic() != Mnemonic::MOV
            || delta.instruction().register(0) != Some(R::RAX)
            || delta.instruction().immediate(1) != Some(u64::MAX)
            || sub.instruction().mnemonic() != Mnemonic::XADD
            || !sub.instruction().modifiers().lock
            || !at(sub, owner, 8)
            || sub.instruction().register(1) != Some(R::RAX)
            || count.instruction().mnemonic() != Mnemonic::TEST
            || !count.instruction().operands().eq([R::RAX.into(); 2])
            || alive.instruction().mnemonic() != Mnemonic::JNZ
            || alive.instruction().near_branch_target() != Some(release.end())
            || table.instruction().code() != Code::MOV_GPR64_RM64
            || table.instruction().register(0) != Some(R::RAX)
            || !at(table, owner, 0)
            || [first, second].iter().any(|op| {
                op.instruction().mnemonic() != Mnemonic::MOV
                    || !op
                        .instruction()
                        .operands()
                        .eq([R::RDI.into(), owner.into()])
            })
            || drop.instruction().code() != Code::CALL_NEAR_RM64
            || !at(drop, R::RAX, 16)
        {
            return None;
        }
        Some(SharedRelease {
            range: i..i + ops.len(),
            slot: slot.displacement - 8,
            owner,
            target: release.call_target()?,
        })
    })
}

pub fn argument(body: &[Record], index: usize, register: Register) -> Result<&Record> {
    body[..index]
        .iter()
        .rev()
        .take_while(|op| !op.instruction().flow().is_call())
        .find(|op| {
            let inst = op.instruction();
            inst.register(0)
                .is_some_and(|r| r.enclosing(Bits64) == register.enclosing(Bits64))
                && inst.operand_access(0).is_some_and(Access::may_write)
        })
        .ok_or_else(|| format!("找不到参数寄存器 {register:?}").into())
}

pub fn literal(body: &[Record], index: usize, register: Register) -> Result<u64> {
    let inst = argument(body, index, register)?.instruction();
    if inst.mnemonic() == Mnemonic::LEA
        && let Some(target) = inst.ip_relative_memory_address()
    {
        return Ok(target);
    }
    Err("参数不是静态地址".into())
}

pub fn target(labels: &EntryMap, address: u64) -> Target {
    labels
        .targets(address)
        .next()
        .unwrap_or(Target::Address(address))
}

pub fn emit(code: &mut Block, labels: &EntryMap, op: &Record) {
    let inst = op.instruction();
    if let Some(address) = inst.near_branch_target() {
        code.branch(inst.assembly(Bits64), target(labels, address));
    } else {
        code.push(op);
    }
}

pub fn reencode(
    image: &Image<'_>,
    function: &Range<u64>,
    labels: &EntryMap,
    (bytes, layout): (Vec<u8>, BlockLayout),
) -> Result<Vec<Edit>> {
    image.relocated(function, bytes, |ip| match target(labels, ip) {
        Target::Label(label, 0) => layout.label_ip(label),
        _ => None,
    })
}

pub fn patch(image: &Image<'_>, range: Range<u64>, code: Block) -> Result<Edit> {
    let (bytes, _) = code.encode(range.start)?;
    image.padded(range, bytes)
}

pub fn call_patch(image: &Image<'_>, op: &Record, target: u64) -> Result<Edit> {
    let mut code = Block::new(Bits64);
    code.call(target);
    patch(image, op.ip()..op.end(), code)
}

#[derive(Default)]
pub struct Analysis {
    body: Vec<(u64, usize, Instruction)>,
    flow: Flow<u64>,
    values: Values,
}

fn gpr(register: Register) -> bool {
    register.enclosing(Bits64).class() == RegisterClass::GPR64
}

#[derive(Default)]
struct Values {
    scalars: [u64; 32],
    vectors: [[Option<u8>; 16]; 32],
    integers: u32,
    simd: u32,
    reads: Cell<u32>,
    writes: u32,
}

impl Values {
    fn get(&self, register: Register) -> Option<u64> {
        let class = register.class();
        if self.integers == 0 || !matches!(class, RegisterClass::GPR32 | RegisterClass::GPR64) {
            return None;
        }
        let index = register.index();
        if self.integers & (1 << index) == 0 {
            return None;
        }
        self.reads
            .set(self.reads.get() | ((1 << index) & !self.writes));
        let value = self.scalars[index];
        Some(if class == RegisterClass::GPR32 {
            u64::from(value as u32)
        } else {
            value
        })
    }

    fn set(&mut self, register: Register, value: Option<u64>) {
        let narrow = register.class() == RegisterClass::GPR32;
        if let Some(value) = value.filter(|_| narrow || register.class() == RegisterClass::GPR64) {
            let index = register.index();
            self.writes |= 1 << index;
            self.scalars[index] = if narrow {
                u64::from(value as u32)
            } else {
                value
            };
            self.integers |= 1 << index;
        } else {
            self.forget(register);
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
        if self.integers != 0 && gpr(register) {
            let mask = 1 << register.index();
            self.writes |= mask;
            self.integers &= !mask;
        } else if self.simd != 0
            && matches!(
                register.class(),
                RegisterClass::XMM | RegisterClass::YMM | RegisterClass::ZMM
            )
        {
            self.simd &= !(1 << register.index());
        }
    }
}

pub(super) fn analyze(
    image: Memory<'_, '_>,
    function: &Range<u64>,
    queries: &std::collections::BTreeSet<String>,
    analysis: &mut Analysis,
    mut record: impl FnMut(u64, usize, u64, bool) -> Result<()>,
) -> Result<Literals> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let Analysis { body, flow, values } = analysis;
    flow.clear();
    let mut decoder = Decoder::new(Bits64, bytes, function.start);
    let mut count = 0;
    while decoder.position() < bytes.len() {
        if count == body.len() {
            body.push(Default::default());
        }
        let (ip, len, instruction) = &mut body[count];
        *ip = decoder.ip();
        if decoder.decode_out(instruction).is_err() {
            *instruction = Instruction::default();
        }
        *len = (decoder.ip() - *ip) as usize;
        count += 1;
        let control = instruction.flow();
        if control.kind == FlowKind::Next
            || control.is_call()
            || control.kind == FlowKind::SystemCall
        {
            continue;
        }
        let target = instruction
            .near_branch_target()
            .filter(|address| function.contains(address))
            .map(|address| (address - function.start) as usize);
        flow.branch(
            count,
            target,
            control.conditional || control.kind == FlowKind::TransactionBegin,
        );
    }
    let body = &body[..count];
    flow.finish(body.len(), |target| {
        body.binary_search_by_key(&(function.start + target as u64), |op| op.0)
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
    .fold(u32::MAX << Register::R16.index(), |mask, register| {
        mask | (1 << register.index())
    });
    if image.file.format() == object::BinaryFormat::MachO {
        volatile |= (1 << Register::RSI.index()) | (1 << Register::RDI.index());
    }
    let mut constants = Constants::new(queries);
    while let Some(block) = flow.next() {
        values.integers = flow.load(block, &mut values.scalars);
        values.simd = 0;
        values.reads.set(0);
        values.writes = 0;
        let range = &flow.blocks[block].instructions;
        for &(ip, len, ref instruction) in &body[range.start as usize..range.end as usize] {
            let index = instruction.memory_operand_index();
            let mut size = 0;
            let memory = index.and_then(|index| {
                let Operand::Memory(mem) = instruction.operand(index)? else {
                    return None;
                };
                size = usize::from(mem.size);
                if let Some(address) = instruction.ip_relative_memory_address() {
                    return Some(address);
                }
                if mem.base != Register::INVALID && values.integers & (1 << mem.base.index()) == 0 {
                    return None;
                }
                instruction
                    .address(index, Bits64)?
                    .linear(|input| match input {
                        RegisterInput::Register(reg) => values.get(reg),
                        _ => None,
                    })
            });
            if let Some(target) = memory {
                record(ip, len, target, true)?;
            }
            if let Some(target) = instruction.near_branch_target() {
                record(ip, len, target, false)?;
            }
            let control = instruction.flow();
            match control.kind {
                FlowKind::DirectCall | FlowKind::IndirectCall | FlowKind::SystemCall => {
                    values.writes |= volatile;
                    values.integers &= !volatile;
                    values.simd = 0;
                    constants.flush();
                    continue;
                }
                FlowKind::DirectJump
                    if !control.conditional || instruction.condition().is_some() =>
                {
                    continue;
                }
                FlowKind::Next | FlowKind::DirectJump => {}
                _ => {
                    values.writes = u32::MAX;
                    values.integers = 0;
                    values.simd = 0;
                    constants.flush();
                    continue;
                }
            }
            let mnemonic = instruction.mnemonic();
            let destination = instruction.register(0).unwrap_or(Register::INVALID);
            let source = instruction.register(1).unwrap_or(Register::INVALID);
            let scalar = || instruction.immediate(1).or_else(|| values.get(source));
            if matches!(
                mnemonic,
                Mnemonic::MOV
                    | Mnemonic::MOVAPS
                    | Mnemonic::MOVAPD
                    | Mnemonic::MOVUPS
                    | Mnemonic::MOVUPD
                    | Mnemonic::MOVDQA
                    | Mnemonic::MOVDQU
                    | Mnemonic::MOVSD
                    | Mnemonic::MOVSS
                    | Mnemonic::MOVQ
                    | Mnemonic::MOVD
            ) && (destination != Register::INVALID || index == Some(0))
            {
                if gpr(destination) {
                    let value = if index == Some(1) {
                        memory
                            .and_then(|address| image.constant(address, size))
                            .map(|data| {
                                let mut bytes = [0; 8];
                                bytes[..size].copy_from_slice(data);
                                u64::from_le_bytes(bytes)
                            })
                    } else if source.class() == RegisterClass::XMM {
                        let size =
                            usize::from(destination.bit_size(Bits64).expect("GPR width")) / 8;
                        let data = values.vector(source.index());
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
                        scalar()
                    };
                    values.set(destination, value);
                    continue;
                }
                if index == Some(0) && (memory.is_none() || queries.is_empty()) {
                    continue;
                }
                if index.is_none() {
                    size = match mnemonic {
                        Mnemonic::MOVSD | Mnemonic::MOVQ => 8,
                        Mnemonic::MOVSS | Mnemonic::MOVD => 4,
                        _ => 16,
                    };
                }
                let scalar = scalar().map(u64::to_le_bytes);
                let bytes = (index == Some(1))
                    .then(|| memory.and_then(|address| image.constant(address, size)))
                    .flatten();
                let data = (0..size).map(|byte| {
                    if index == Some(1) {
                        bytes.map(|bytes| bytes[byte])
                    } else if source.class() == RegisterClass::XMM {
                        values.vector(source.index())[byte]
                    } else {
                        scalar.and_then(|bytes| bytes.get(byte).copied())
                    }
                });
                if index == Some(0) {
                    if let Some(address) = memory {
                        constants.store(address, data);
                    }
                } else if destination.class() == RegisterClass::XMM {
                    let mut value = if source != Register::INVALID
                        && matches!(mnemonic, Mnemonic::MOVSD | Mnemonic::MOVSS)
                    {
                        *values.vector(destination.index())
                    } else {
                        [Some(0); 16]
                    };
                    for (index, byte) in data.enumerate() {
                        value[index] = byte;
                    }
                    values.set_vector(destination.index(), value);
                }
                continue;
            }
            if mnemonic == Mnemonic::LEA && gpr(destination) {
                values.set(destination, memory);
                continue;
            }
            if matches!(
                mnemonic,
                Mnemonic::ADD | Mnemonic::SUB | Mnemonic::AND | Mnemonic::OR | Mnemonic::XOR
            ) {
                if gpr(destination) {
                    let value = if mnemonic == Mnemonic::XOR && destination == source {
                        Some(0)
                    } else {
                        values
                            .get(destination)
                            .zip(scalar())
                            .map(|(left, right)| match mnemonic {
                                Mnemonic::ADD => left.wrapping_add(right),
                                Mnemonic::SUB => left.wrapping_sub(right),
                                Mnemonic::AND => left & right,
                                Mnemonic::OR => left | right,
                                Mnemonic::XOR => left ^ right,
                                _ => unreachable!(),
                            })
                    };
                    values.set(destination, value);
                    continue;
                }
                if index == Some(0) {
                    if let Some(address) = memory {
                        constants.invalidate(address, size);
                    }
                    continue;
                }
            }
            if matches!(mnemonic, Mnemonic::PXOR | Mnemonic::XORPS | Mnemonic::XORPD)
                && destination.class() == RegisterClass::XMM
            {
                if destination == source {
                    values.set_vector(destination.index(), [Some(0); 16]);
                } else {
                    values.forget(destination);
                }
                continue;
            }
            if matches!(mnemonic, Mnemonic::CMP | Mnemonic::TEST | Mnemonic::NOP) {
                continue;
            }
            let effects = instruction.effects(Bits64);
            if values.integers != 0 || values.simd != 0 {
                for used in effects.registers() {
                    if used.access.may_write() {
                        values.forget(used.register);
                    }
                }
            }
            if let (Some(address), Some(index)) = (memory, index)
                && !constants.is_empty()
                && instruction
                    .operand_access(index)
                    .is_some_and(|access| access.may_write())
            {
                constants.invalidate(address, size);
            }
        }
        constants.flush();
        flow.blocks[block].reads = values.reads.get();
        flow.blocks[block].writes = values.writes;
        flow.submit(block, &values.scalars, values.integers);
    }
    Ok(constants.finish())
}
