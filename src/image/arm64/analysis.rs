use std::{cell::Cell, collections::BTreeSet, ops::Range};

use niceasm::aarch64::{
    Arrangement, Code, Decoder, Instruction, Mnemonic, ModifierKind, Offset, Operand, Preferred,
    RegOperand, Register, RegisterClass, Storage, Writeback,
};

use crate::{
    Result,
    image::{
        Image, Memory,
        constants::{Constants, Literals},
        flow::Flow,
    },
};

#[derive(Default)]
pub struct Analysis {
    body: Vec<Option<Instruction>>,
    flow: Flow<Value>,
    values: Values,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Value {
    number: u64,
    pointer: bool,
}

#[derive(Default)]
struct Values {
    scalars: [Value; 32],
    vectors: [[Option<u8>; 16]; 32],
    integers: u32,
    simd: u32,
    reads: Cell<u32>,
    writes: u32,
}

impl Values {
    fn get(&self, index: usize) -> Option<Value> {
        (self.integers & (1 << index) != 0).then(|| {
            self.reads
                .set(self.reads.get() | ((1 << index) & !self.writes));
            self.scalars[index]
        })
    }

    fn set(&mut self, index: usize, value: Value) {
        self.writes |= 1 << index;
        self.scalars[index] = value;
        self.integers |= 1 << index;
    }

    fn forget(&mut self, index: usize) {
        self.forget_mask(1 << index);
    }

    fn forget_mask(&mut self, mask: u32) {
        self.writes |= mask;
        self.integers &= !mask;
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
}

fn call(inst: &Instruction) -> bool {
    use Mnemonic as M;
    matches!(
        inst.mnemonic(),
        M::BL | M::BLR | M::BLRAA | M::BLRAB | M::BLRAAZ | M::BLRABZ
    )
}

fn terminates(inst: &Instruction) -> bool {
    use Mnemonic as M;
    matches!(
        inst.mnemonic(),
        M::BRK
            | M::UDF
            | M::BR
            | M::BRAA
            | M::BRAB
            | M::BRAAZ
            | M::BRABZ
            | M::RET
            | M::RETAA
            | M::RETAB
            | M::RETAASPPC
            | M::RETABSPPC
            | M::RETAASPPCR
            | M::RETABSPPCR
            | M::ERET
            | M::ERETAA
            | M::ERETAB
            | M::DRPS
    )
}

fn register(reg: Register) -> Option<usize> {
    let root = reg.root()?;
    (root.class() == RegisterClass::X).then_some(usize::from(root.number()))
}

impl Values {
    fn scalar(&self, reg: Register) -> Option<Value> {
        match reg.root() {
            None => Some(Value::default()),
            Some(root) if root.class() == RegisterClass::X => self.get(usize::from(root.number())),
            _ => None,
        }
    }

    fn result(&self, op: Preferred<'_>, dest: Register) -> Option<Value> {
        use Mnemonic as M;
        match (op.mnemonic(), op.operand(1)?) {
            (M::ADR | M::ADRP, Operand::Address(number)) => Some(Value {
                number,
                pointer: true,
            }),
            (M::MOV, Operand::Immediate(number)) => Some(Value {
                number,
                pointer: false,
            }),
            (M::MOV, Operand::Register(src)) if dest.class() == RegisterClass::X => {
                self.scalar(src.register)
            }
            (M::ADD | M::AND, Operand::Register(src)) if dest.class() == RegisterClass::X => {
                let mut base = self.scalar(src.register)?;
                match (op.mnemonic(), op.operand(2)?) {
                    (M::AND, Operand::Immediate(mask)) => base.number &= mask,
                    (M::ADD, Operand::Immediate(n)) => base.number = base.number.wrapping_add(n),
                    (M::ADD, Operand::ShiftedImmediate(n)) => {
                        base.number = base.number.wrapping_add(n.value() << n.shift.get());
                    }
                    (M::ADD, Operand::Register(reg)) if reg.modifier().is_none() => {
                        let rhs = self.scalar(reg.register)?;
                        base.number = base.number.wrapping_add(rhs.number);
                        base.pointer |= rhs.pointer;
                    }
                    _ => return None,
                }
                Some(base)
            }
            _ => None,
        }
    }

    fn address(&self, memory: niceasm::aarch64::Memory) -> Option<u64> {
        let base = self.scalar(memory.base.register)?.number;
        let offset = match (memory.writeback, memory.offset) {
            (Writeback::Post, _) => 0,
            (_, Offset::Immediate(n)) => n.value(),
            (_, Offset::Register(r)) if r.register.class() == RegisterClass::X => {
                let shift = match r.modifier() {
                    None => 0,
                    Some(m) if m.kind == ModifierKind::Lsl => m.amount,
                    _ => return None,
                };
                self.scalar(r.register)?.number.wrapping_shl(shift.into())
            }
            _ => return None,
        };
        Some(base.wrapping_add(offset))
    }

    fn contents(&self, operand: RegOperand) -> ([Option<u8>; 16], usize) {
        let mut data = [None; 16];
        if let Some(range) = vector(operand) {
            let size = range.len();
            data[..size]
                .copy_from_slice(&self.vector(usize::from(operand.register.number()))[range]);
            return (data, size);
        }
        let size = match operand.register.class() {
            RegisterClass::X => 8,
            RegisterClass::W => 4,
            _ => return (data, 0),
        };
        if let Some(value) = self.scalar(operand.register) {
            for (byte, value) in data[..size].iter_mut().zip(value.number.to_le_bytes()) {
                *byte = Some(value);
            }
        }
        (data, size)
    }
}

fn vector(operand: RegOperand) -> Option<Range<usize>> {
    use RegisterClass as R;
    let size = match operand.register.class() {
        R::B => 1,
        R::H => 2,
        R::S => 4,
        R::D => 8,
        R::Q => 16,
        R::V => {
            let arrangement = operand.arrangement()?;
            if let Some(index) = operand.index() {
                let size = usize::from(arrangement.element_bytes());
                let start = usize::from(index) * size;
                return Some(start..start + size);
            }
            match arrangement {
                Arrangement::B8 | Arrangement::H4 | Arrangement::S2 | Arrangement::D1 => 8,
                Arrangement::B16
                | Arrangement::H8
                | Arrangement::S4
                | Arrangement::D2
                | Arrangement::Q1 => 16,
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(0..size)
}

fn trace(
    image: Memory<'_, '_>,
    function: &Range<u64>,
    queries: &BTreeSet<String>,
    analysis: &mut Analysis,
    mut record: impl FnMut(u64, u64, bool) -> Result<()>,
    mut observe: impl FnMut(u64, &Values),
) -> Result<Literals> {
    use Mnemonic as M;
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let Analysis { body, flow, values } = analysis;
    body.clear();
    flow.clear();
    for decoded in Decoder::new(bytes, function.start) {
        let Ok(instruction) = decoded else {
            body.push(None);
            flow.branch(body.len(), None, false);
            continue;
        };
        body.push(Some(instruction));
        if let Some(target) = instruction.branch_target() {
            if !call(&instruction) {
                let target = function
                    .contains(&target)
                    .then(|| (target - function.start) as usize / 4);
                flow.branch(
                    body.len(),
                    target,
                    instruction.code() != Code::B_ONLY_BRANCH_IMM,
                );
            }
        } else if terminates(&instruction) {
            flow.branch(body.len(), None, false);
        }
    }
    flow.finish(body.len(), Some);
    let mut constants = Constants::new(queries);
    while let Some(block) = flow.next() {
        values.integers = flow.load(block, &mut values.scalars);
        values.simd = 0;
        values.reads.set(0);
        values.writes = 0;
        for index in flow.blocks[block].instructions.clone() {
            let address = function.start + u64::from(index) * 4;
            let Some(inst) = &body[index as usize] else {
                values.forget_mask(u32::MAX);
                values.simd = 0;
                constants.flush();
                continue;
            };
            if inst.branch_target().is_some() || call(inst) || terminates(inst) {
                if let Some(target) = inst.branch_target() {
                    record(address, target, false)?;
                }
                observe(address, values);
                if call(inst) {
                    values.forget_mask((1 << 19) - 1);
                    values.forget(30);
                } else if inst.branch_target().is_none() {
                    values.forget_mask(u32::MAX);
                }
                values.simd = 0;
                constants.flush();
                continue;
            }
            if values.integers == 0
                && values.simd == 0
                && !inst.mnemonic().takes_target()
                && !matches!(
                    inst.mnemonic(),
                    M::MOVZ | M::MOVN | M::ORR | M::FMOV | M::INS | M::DUP
                )
            {
                observe(address, values);
                continue;
            }
            let op = inst.preferred();
            let mnemonic = op.mnemonic();
            let mut memory = None;
            let mut label = None;
            for operand in op.operands() {
                match operand {
                    Operand::Address(target) => {
                        label = Some(target);
                        record(address, target, true)?;
                    }
                    Operand::Memory(mem) => {
                        memory = values.address(mem);
                        if let Some(target) = memory {
                            record(address, target, true)?;
                        }
                    }
                    _ => {}
                }
            }
            let load = matches!(mnemonic, M::LDR | M::LDRB | M::LDRH | M::LDUR);
            let store = matches!(
                mnemonic,
                M::STR | M::STRB | M::STRH | M::STUR | M::STURB | M::STURH | M::STP | M::STNP
            );
            let mut scalar = None;
            let mut simd = None;
            if store {
                if let Some(mut target) = memory
                    && !queries.is_empty()
                {
                    for operand in op.operands() {
                        let Operand::Register(reg) = operand else {
                            break;
                        };
                        let (data, size) = values.contents(reg);
                        let size = match mnemonic {
                            M::STRB | M::STURB => 1,
                            M::STRH | M::STURH => 2,
                            _ => size,
                        };
                        constants.store(target, data[..size].iter().copied());
                        target = target.wrapping_add(size as u64);
                    }
                }
            } else if let Some(Operand::Register(dest)) = op.operand(0) {
                if let Some(index) = register(dest.register) {
                    if load {
                        let size = match (mnemonic, dest.register.class()) {
                            (M::LDRB, _) => 1,
                            (M::LDRH, _) => 2,
                            (_, RegisterClass::X) => 8,
                            _ => 4,
                        };
                        if let Some(data) = memory.and_then(|address| image.constant(address, size))
                        {
                            let mut bytes = [0; 8];
                            bytes[..size].copy_from_slice(data);
                            scalar = Some((
                                index,
                                Value {
                                    number: u64::from_le_bytes(bytes),
                                    pointer: false,
                                },
                            ));
                        }
                    } else if let Some(value) = values.result(op, dest.register) {
                        scalar = Some((index, value));
                    }
                } else if let Some(range) = vector(dest) {
                    let index = usize::from(dest.register.number());
                    let mut data = [Some(0); 16];
                    if matches!(mnemonic, M::LDR | M::LDUR) {
                        let bytes = memory.and_then(|address| image.constant(address, range.len()));
                        for (n, byte) in data[range].iter_mut().enumerate() {
                            *byte = bytes.map(|b| b[n]);
                        }
                        simd = Some((index, data));
                    } else if matches!(mnemonic, M::MOV | M::FMOV)
                        && let Some(Operand::Register(source)) = op.operand(1)
                    {
                        let (bytes, size) = values.contents(source);
                        if size == range.len() {
                            if dest.index().is_some() {
                                data = *values.vector(index);
                            }
                            data[range].copy_from_slice(&bytes[..size]);
                            simd = Some((index, data));
                        }
                    }
                }
            }
            if memory.is_some() && !load && !store {
                constants.clear();
            }
            if (values.integers != 0 || values.simd != 0)
                && (load || scalar.is_none() && simd.is_none())
            {
                inst.effects().registers(|used| {
                    if used.access.may_write()
                        && let Storage::Register(reg) = used.storage
                    {
                        match reg.class() {
                            RegisterClass::X => values.forget(usize::from(reg.number())),
                            RegisterClass::Z => values.simd &= !(1 << reg.number()),
                            _ => {}
                        }
                    }
                });
            }
            if let Some((index, value)) = scalar {
                values.set(index, value);
                if value.pointer && label != Some(value.number) {
                    record(address, value.number, true)?;
                }
            }
            if let Some((index, data)) = simd {
                values.set_vector(index, data);
            }
            observe(address, values);
        }
        constants.flush();
        flow.blocks[block].reads = values.reads.get();
        flow.blocks[block].writes = values.writes;
        flow.submit(block, &values.scalars, values.integers);
    }
    Ok(constants.finish())
}

pub(crate) fn literal(
    image: &Image<'_>,
    function: &Range<u64>,
    site: u64,
    register: usize,
) -> Result<u64> {
    let mut value = None;
    trace(
        image.memory(),
        &(function.start..site + 4),
        &BTreeSet::new(),
        &mut Analysis::default(),
        |_, _, _| Ok(()),
        |address, values| {
            if address == site {
                value = values.get(register).filter(|v| v.pointer).map(|v| v.number);
            }
        },
    )?;
    value.ok_or_else(|| "参数不是静态地址".into())
}

pub(in crate::image) fn analyze(
    image: Memory<'_, '_>,
    function: &Range<u64>,
    queries: &BTreeSet<String>,
    analysis: &mut Analysis,
    record: impl FnMut(u64, u64, bool) -> Result<()>,
) -> Result<Literals> {
    trace(image, function, queries, analysis, record, |_, _| {})
}
