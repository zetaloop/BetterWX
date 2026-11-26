use std::{cell::Cell, ops::Range};

use dynasmrt::{DynasmApi, DynasmLabelApi, VecAssembler, aarch64::Aarch64Relocation, dynasm};

use exarmo_aarch64::{
    Branch, BranchKind, Cond, DynRegZr, Instruction, Mnemonic, ModifierKind, Operand, Reg,
    Shift_Lsl0_Lsl12, Writeback, XRegZr, operands::Offset,
};

use super::{
    Image, Memory,
    constants::{Constants, Literals},
    flow::Flow,
};
use crate::{Result, feature::Edit};

pub type Assembler = VecAssembler<Aarch64Relocation>;

#[derive(Default)]
pub struct Analysis {
    body: Vec<Option<Instruction>>,
    flow: Flow<Value>,
    values: Values,
}

#[derive(Clone, Copy)]
pub struct Op {
    pub address: u64,
    pub word: u32,
    pub instruction: Instruction,
}

impl Op {
    pub fn mnemonic(self) -> Mnemonic {
        self.instruction.mnemonic()
    }

    pub fn register(self, index: usize) -> Option<Reg> {
        match self.instruction.operands().get(index) {
            Some(Operand::Reg(operand)) => Some(operand.reg),
            _ => None,
        }
    }

    pub fn branch(self) -> Branch {
        self.instruction.at(self.address).branch()
    }

    pub fn condition(self) -> Option<Cond> {
        self.instruction.operands().iter().find_map(|operand| {
            if let Operand::Cond(condition) = operand {
                Some(*condition)
            } else {
                None
            }
        })
    }

    pub fn memory(self) -> Option<Slot> {
        self.instruction.operands().iter().find_map(|operand| {
            let Operand::Mem(memory) = operand else {
                return None;
            };
            if memory.writeback != Writeback::None {
                return None;
            }
            let offset = match memory.offset {
                Offset::None => 0,
                Offset::Imm {
                    value,
                    mul_vl: false,
                } => value,
                _ => return None,
            };
            Some(Slot {
                base: memory.base.num(),
                offset,
            })
        })
    }

    pub fn writes(self, register: u8) -> bool {
        let branch = self.branch();
        if matches!(
            branch.kind,
            BranchKind::DirectCall | BranchKind::IndirectCall
        ) {
            return register < 19 || register == 30;
        }
        if branch.kind != BranchKind::None
            || matches!(
                self.mnemonic(),
                Mnemonic::Cmp
                    | Mnemonic::Cmn
                    | Mnemonic::Tst
                    | Mnemonic::Ccmp
                    | Mnemonic::Ccmn
                    | Mnemonic::Str
                    | Mnemonic::Strb
                    | Mnemonic::Strh
                    | Mnemonic::Stur
                    | Mnemonic::Sturb
                    | Mnemonic::Sturh
                    | Mnemonic::Stp
                    | Mnemonic::Stnp
                    | Mnemonic::Stlr
                    | Mnemonic::Stlrb
                    | Mnemonic::Stlrh
            )
        {
            return false;
        }
        let matches = |operand| {
            matches!(
                operand,
                Some(Reg::W(_) | Reg::X(_) | Reg::WX(_) | Reg::WSp(_) | Reg::XSp(_) | Reg::WXSp(_))
            ) && operand.is_some_and(|operand| operand.num() == register)
        };
        matches(self.register(0)) || self.mnemonic() == Mnemonic::Ldp && matches(self.register(1))
    }
}

pub fn unused_saved(body: &[Op], live: Range<u64>) -> Result<u8> {
    let stack_pair = |op: Op| {
        matches!(op.register(0), Some(Reg::X(_)))
            && matches!(op.register(1), Some(Reg::X(_)))
            && matches!(op.instruction.operands().get(2), Some(Operand::Mem(m)) if m.base.num()==31)
    };
    body.iter()
        .take_while(|op| op.address < live.start)
        .filter(|op| op.mnemonic() == Mnemonic::Stp && stack_pair(**op))
        .flat_map(|op| [op.register(0), op.register(1)])
        .flatten()
        .map(|reg| reg.num())
        .find(|&n| {
            let mut saved = 0;
            let mut restored = false;
            (19..29).contains(&n)
                && body.iter().all(|&op| {
                    let used = op.instruction.operands().iter().any(|v| match v {
                        Operand::Reg(r) => r.reg.num() == n,
                        Operand::Mem(m) => {
                            m.base.num() == n
                                || matches!(m.offset, Offset::Reg { reg, .. } if reg.num()==n)
                        }
                        _ => false,
                    });
                    if !used {
                        return true;
                    }
                    if !stack_pair(op) {
                        return false;
                    }
                    match op.mnemonic() {
                        Mnemonic::Stp if op.address < live.start => {
                            saved += 1;
                            true
                        }
                        Mnemonic::Ldp if op.address >= live.end => {
                            restored = true;
                            true
                        }
                        _ => false,
                    }
                })
                && saved == 1
                && restored
        })
        .ok_or_else(|| "找不到原函数已保存的空闲寄存器".into())
}

pub fn instructions(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Op>> {
    image
        .data(function.start, (function.end - function.start) as usize)?
        .as_chunks::<4>()
        .0
        .iter()
        .enumerate()
        .map(|(index, bytes)| {
            let word = u32::from_le_bytes(*bytes);
            Ok(Op {
                address: function.start + index as u64 * 4,
                word,
                instruction: exarmo_aarch64::decode_word(word)?,
            })
        })
        .collect()
}

pub fn argument(body: &[Op], index: usize, register: u8) -> Result<usize> {
    let index = (0..index)
        .rev()
        .find(|&index| body[index].writes(register))
        .ok_or_else(|| format!("找不到参数寄存器 X{register}"))?;
    if body[index].branch().kind != BranchKind::None {
        return Err(format!("参数寄存器 X{register} 来自另一调用").into());
    }
    Ok(index)
}

pub fn value(body: &[Op], index: usize, register: u8) -> Option<u64> {
    let index = argument(body, index, register).ok()?;
    let instruction = body[index];
    let operands = instruction.instruction.operands();
    match (instruction.mnemonic(), operands.get(1)) {
        (Mnemonic::Mov, Some(Operand::Imm { value, modifier })) => {
            Some((*value as u64) << modifier.and_then(|modifier| modifier.amount).unwrap_or(0))
        }
        (Mnemonic::Mov, Some(Operand::Reg(operand))) => match operand.reg {
            Reg::W(reg) if reg.is_zr() => Some(0),
            Reg::X(reg) if reg.is_zr() => Some(0),
            _ => value(body, index, operand.reg.num()),
        },
        (
            Mnemonic::Movk,
            Some(Operand::Imm {
                value: immediate,
                modifier,
            }),
        ) => {
            let shift = modifier.and_then(|modifier| modifier.amount).unwrap_or(0);
            Some(
                (value(body, index, register)? & !(0xffff << shift))
                    | ((*immediate as u64) << shift),
            )
        }
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Slot {
    pub base: u8,
    pub offset: i64,
}

impl Slot {
    pub fn add(self, offset: i64) -> Self {
        Self {
            offset: self.offset + offset,
            ..self
        }
    }

    #[allow(clippy::useless_conversion)]
    pub fn address(self, code: &mut Assembler, destination: u8) {
        if self.offset < 0 {
            dynasm!(code; .arch aarch64; sub XSP(destination), XSP(self.base), -self.offset as u32);
        } else {
            dynasm!(code; .arch aarch64; add XSP(destination), XSP(self.base), self.offset as u32);
        }
    }

    #[allow(clippy::useless_conversion)]
    pub fn load(self, code: &mut Assembler, destination: u8) {
        if self.offset < 0 {
            dynasm!(code; .arch aarch64; ldur X(destination), [XSP(self.base), self.offset as i32]);
        } else {
            dynasm!(code; .arch aarch64; ldr X(destination), [XSP(self.base), self.offset as u32]);
        }
    }

    #[allow(clippy::useless_conversion)]
    pub fn store(self, code: &mut Assembler, source: u8) {
        if self.offset < 0 {
            dynasm!(code; .arch aarch64; stur X(source), [XSP(self.base), self.offset as i32]);
        } else {
            dynasm!(code; .arch aarch64; str X(source), [XSP(self.base), self.offset as u32]);
        }
    }
}

pub fn pointer(body: &[Op], index: usize, register: u8) -> Result<Slot> {
    if matches!(register, 29 | 31) {
        return Ok(Slot {
            base: register,
            offset: 0,
        });
    }
    let index = argument(body, index, register)?;
    match body[index].instruction {
        Instruction::Add64AddsubImm { Xn, imm, shift, .. }
        | Instruction::Sub64AddsubImm { Xn, imm, shift, .. } => {
            let offset = i64::from(imm)
                << match shift {
                    Shift_Lsl0_Lsl12::Lsl0 => 0,
                    Shift_Lsl0_Lsl12::Lsl12 => 12,
                };
            Ok(
                pointer(body, index, Xn.num())?.add(if body[index].mnemonic() == Mnemonic::Sub {
                    -offset
                } else {
                    offset
                }),
            )
        }
        Instruction::MovAdd64AddsubImm { Xn, .. } => pointer(body, index, Xn.num()),
        Instruction::MovOrr64LogShift { Xm, .. } => pointer(body, index, Xm.num()),
        _ => Err("参数不是栈内对象".into()),
    }
}

pub fn patch(image: &Image<'_>, range: Range<u64>, mut code: Assembler) -> Result<Edit> {
    let size = usize::try_from(range.end - range.start)?;
    if code.offset().0 > size {
        return Err(format!(
            "RVA {:#x} 的指令空间不足：需要 {} 字节，可用 {size} 字节",
            range.start - image.base(),
            code.offset().0
        )
        .into());
    }
    while code.offset().0 < size {
        dynasm!(code; .arch aarch64; nop);
    }
    let offset = image.offset(range.start)?;
    Ok(Edit {
        range: offset..offset + size,
        bytes: code.finalize()?,
    })
}

pub fn call_patch(image: &Image<'_>, address: u64, target: u64) -> Result<Edit> {
    let mut code = Assembler::new(address as usize);
    dynasm!(code; .arch aarch64; bl extern target as usize);
    patch(image, address..address + 4, code)
}

pub fn assembly(bytes: &[u8], address: u64) -> String {
    bytes
        .chunks(4)
        .enumerate()
        .map(|(index, bytes)| {
            let address = address + index as u64 * 4;
            exarmo_aarch64::decode_bytes(bytes).map_or_else(
                |_| format!("{bytes:02X?}"),
                |instruction| instruction.at(address).to_string(),
            )
        })
        .collect::<Vec<_>>()
        .join("; ")
}

fn register(register: Reg) -> Option<usize> {
    match register {
        Reg::W(register) => (!register.is_zr()).then_some(register.num() as usize),
        Reg::X(register) => (!register.is_zr()).then_some(register.num() as usize),
        Reg::WX(register) => (!register.is_zr()).then_some(register.num() as usize),
        Reg::WSp(register) => Some(register.num() as usize),
        Reg::XSp(register) => Some(register.num() as usize),
        Reg::WXSp(register) => Some(register.num() as usize),
        _ => None,
    }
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

fn constant(register: XRegZr, values: &Values) -> Option<Value> {
    if register.is_zr() {
        Some(Value {
            number: 0,
            pointer: false,
        })
    } else {
        values.get(register.num() as usize)
    }
}

fn trace(
    bytes: &[u8],
    address: u64,
    analysis: &mut Analysis,
    mut record: impl FnMut(u64, u64, bool) -> Result<()>,
    mut observe: impl FnMut(
        u64,
        Option<(&Instruction, &[Operand], BranchKind)>,
        Option<u64>,
        &mut Values,
    ),
) -> Result<()> {
    let Analysis { body, flow, values } = analysis;
    let words = bytes.as_chunks::<4>().0;
    flow.clear();
    for (index, word) in words.iter().enumerate() {
        let offset = index as u32 * 4;
        let instruction = exarmo_aarch64::decode_word(u32::from_le_bytes(*word)).ok();
        if let Some(instruction) = instruction {
            let branch = instruction.at(address + u64::from(offset)).branch();
            if !matches!(
                branch.kind,
                BranchKind::None | BranchKind::DirectCall | BranchKind::IndirectCall
            ) {
                let target = (branch.kind == BranchKind::Direct)
                    .then_some(branch.target)
                    .flatten()
                    .and_then(|target| target.checked_sub(address))
                    .filter(|target| target % 4 == 0 && target / 4 < words.len() as u64);
                flow.branch(
                    index + 1,
                    target.map(|target| target as usize / 4),
                    branch.conditional,
                );
            }
        } else {
            flow.branch(index + 1, None, false);
        }
        if let Some(slot) = body.get_mut(index) {
            *slot = instruction;
        } else {
            body.push(instruction);
        }
    }
    let body = &body[..words.len()];
    flow.finish(body.len(), Some);
    while let Some(block) = flow.next() {
        values.integers = flow.load(block, &mut values.scalars);
        values.simd = 0;
        values.reads.set(0);
        values.writes = 0;
        for (index, &instruction) in body
            .iter()
            .enumerate()
            .take(flow.blocks[block].instructions.end as usize)
            .skip(flow.blocks[block].instructions.start as usize)
        {
            let address = address + index as u64 * 4;
            let Some(instruction) = instruction else {
                values.forget_mask(u32::MAX);
                observe(address, None, None, values);
                continue;
            };
            let branch = instruction.branch();
            // Operands only matter with known registers, or for instructions that create known
            // values without them: PC-relative operands, and the vector and zero register moves
            // and zero-extending loads handled by `analyze`.
            let operands = if values.integers != 0
                || values.simd != 0
                || branch.kind != BranchKind::None
                || matches!(
                    instruction.mnemonic(),
                    Mnemonic::Adr
                        | Mnemonic::Adrp
                        | Mnemonic::Ldr
                        | Mnemonic::Ldrsw
                        | Mnemonic::Ldur
                        | Mnemonic::Prfm
                        | Mnemonic::Autiasppc
                        | Mnemonic::Autibsppc
                        | Mnemonic::Mov
                        | Mnemonic::Fmov
                ) {
                instruction.operands()
            } else {
                Default::default()
            };
            let operands = operands.as_slice();
            let label = operands.iter().find_map(|operand| match operand {
                Operand::Label { offset, pc } => Some(pc.target(address, *offset, 64)),
                _ => None,
            });
            if let Some(target) = label {
                record(address, target, branch.kind == BranchKind::None)?;
            }
            let value = match instruction {
                Instruction::AdrOnlyPcreladdr { Xd, .. }
                | Instruction::AdrpOnlyPcreladdr { Xd, .. } => {
                    label.filter(|_| !Xd.is_zr()).map(|target| {
                        (
                            Xd.num() as usize,
                            Value {
                                number: target,
                                pointer: true,
                            },
                        )
                    })
                }
                Instruction::Add64AddsubImm { Xd, Xn, imm, shift } => {
                    values.get(Xn.num() as usize).map(|base| {
                        let shift = match shift {
                            Shift_Lsl0_Lsl12::Lsl0 => 0,
                            Shift_Lsl0_Lsl12::Lsl12 => 12,
                        };
                        (
                            Xd.num() as usize,
                            Value {
                                number: base.number.wrapping_add(u64::from(imm) << shift),
                                ..base
                            },
                        )
                    })
                }
                Instruction::Add64AddsubShift {
                    Xd,
                    Xn,
                    Xm,
                    amount: 0,
                    ..
                } if !Xd.is_zr() => {
                    constant(Xn, values)
                        .zip(constant(Xm, values))
                        .map(|(left, right)| {
                            (
                                Xd.num() as usize,
                                Value {
                                    number: left.number.wrapping_add(right.number),
                                    pointer: left.pointer || right.pointer,
                                },
                            )
                        })
                }
                Instruction::And64LogImm { Xd, Xn, imm } => constant(Xn, values).map(|value| {
                    (
                        Xd.num() as usize,
                        Value {
                            number: value.number & imm,
                            ..value
                        },
                    )
                }),
                Instruction::MovMovz64Movewide { Xd, imm }
                | Instruction::MovMovn64Movewide { Xd, imm }
                    if !Xd.is_zr() =>
                {
                    Some((
                        Xd.num() as usize,
                        Value {
                            number: imm,
                            pointer: false,
                        },
                    ))
                }
                Instruction::MovOrr64LogImm { Xd, imm } => Some((
                    Xd.num() as usize,
                    Value {
                        number: imm,
                        pointer: false,
                    },
                )),
                Instruction::MovMovz32Movewide { Wd, imm }
                | Instruction::MovMovn32Movewide { Wd, imm }
                    if !Wd.is_zr() =>
                {
                    Some((
                        Wd.num() as usize,
                        Value {
                            number: u64::from(imm),
                            pointer: false,
                        },
                    ))
                }
                Instruction::MovAdd64AddsubImm { Xd, Xn } => values
                    .get(Xn.num() as usize)
                    .map(|value| (Xd.num() as usize, value)),
                Instruction::MovOrr64LogShift { Xd, Xm } if !Xd.is_zr() && !Xm.is_zr() => values
                    .get(Xm.num() as usize)
                    .map(|value| (Xd.num() as usize, value)),
                _ => None,
            };
            let mut memory_address = None;
            for operand in operands {
                if let Operand::Mem(memory) = operand
                    && let Some(index) = register(memory.base)
                    && let Some(base) = values.get(index)
                {
                    let offset = match (memory.writeback, memory.offset) {
                        (Writeback::Post, _) | (_, Offset::None) => Some(0),
                        (
                            _,
                            Offset::Imm {
                                value,
                                mul_vl: false,
                            },
                        ) => Some(value),
                        (
                            _,
                            Offset::Reg {
                                reg: Reg::X(register) | Reg::WX(DynRegZr::X(register)),
                                modifier,
                            },
                        ) if modifier.is_none_or(|modifier| modifier.kind == ModifierKind::Lsl) => {
                            constant(register, values).map(|value| {
                                value.number.wrapping_shl(
                                    modifier.and_then(|modifier| modifier.amount).unwrap_or(0),
                                ) as i64
                            })
                        }
                        _ => None,
                    };
                    if let Some(offset) = offset {
                        let target = base.number.wrapping_add_signed(offset);
                        memory_address = Some(target);
                        record(address, target, true)?;
                    }
                    if memory.writeback != Writeback::None {
                        values.forget(index);
                    }
                }
            }
            if branch.kind == BranchKind::None
                && !matches!(
                    instruction.mnemonic(),
                    Mnemonic::Cmp
                        | Mnemonic::Cmn
                        | Mnemonic::Tst
                        | Mnemonic::Ccmp
                        | Mnemonic::Ccmn
                        | Mnemonic::Str
                        | Mnemonic::Strb
                        | Mnemonic::Strh
                        | Mnemonic::Stur
                        | Mnemonic::Sturb
                        | Mnemonic::Sturh
                        | Mnemonic::Stp
                        | Mnemonic::Stnp
                        | Mnemonic::Stlr
                        | Mnemonic::Stlrb
                        | Mnemonic::Stlrh
                )
            {
                if let Some(Operand::Reg(operand)) = operands.first()
                    && let Some(index) = register(operand.reg)
                {
                    values.forget(index);
                }
                if let Some(Operand::Reg(operand)) = operands.get(1)
                    && operands
                        .iter()
                        .any(|operand| matches!(operand, Operand::Mem(_)))
                    && let Some(index) = register(operand.reg)
                {
                    values.forget(index);
                }
            }
            if let Some((index, value)) = value {
                values.set(index, value);
                if value.pointer && label != Some(value.number) {
                    record(address, value.number, true)?;
                }
            }
            observe(
                address,
                Some((&instruction, operands, branch.kind)),
                memory_address,
                values,
            );
            if matches!(
                branch.kind,
                BranchKind::DirectCall | BranchKind::IndirectCall
            ) {
                values.forget_mask(!(u32::MAX << 19));
                values.forget(30);
            } else if !matches!(branch.kind, BranchKind::None | BranchKind::Direct)
                || operands.is_empty() && instruction.mnemonic() != Mnemonic::Nop
            {
                values.forget_mask(u32::MAX);
            }
        }
        observe(
            address + flow.blocks[block].instructions.end as u64 * 4,
            None,
            None,
            values,
        );
        flow.blocks[block].reads = values.reads.get();
        flow.blocks[block].writes = values.writes;
        flow.submit(block, &values.scalars, values.integers);
    }
    Ok(())
}

fn vector(
    operand: &exarmo_aarch64::operands::RegOperand,
) -> Option<(usize, std::ops::Range<usize>)> {
    let size = match operand.reg {
        Reg::B(_) => 1,
        Reg::H(_) => 2,
        Reg::S(_) => 4,
        Reg::D(_) => 8,
        Reg::Q(_) => 16,
        Reg::V(_) => {
            let arrangement = operand.arrangement?;
            let size = usize::from(arrangement.element_width().bits() / 8);
            if let Some(index) = operand.index {
                let start = index as usize * size;
                return Some((operand.reg.num() as usize, start..start + size));
            }
            usize::from(arrangement.bits()? / 8)
        }
        _ => return None,
    };
    Some((operand.reg.num() as usize, 0..size))
}

fn contents(
    operand: &exarmo_aarch64::operands::RegOperand,
    values: &Values,
) -> ([Option<u8>; 16], usize) {
    let mut data = [None; 16];
    if let Some((index, range)) = vector(operand) {
        let size = range.len();
        data[..size].copy_from_slice(&values.vector(index)[range]);
        return (data, size);
    }
    let (number, size) = match operand.reg {
        Reg::X(reg) => (constant(reg, values).map(|value| value.number), 8),
        Reg::W(reg) => (
            if reg.is_zr() {
                Some(0)
            } else {
                values.get(reg.num() as usize).map(|value| value.number)
            },
            4,
        ),
        Reg::XSp(reg) => (values.get(reg.num() as usize).map(|value| value.number), 8),
        Reg::WSp(reg) => (values.get(reg.num() as usize).map(|value| value.number), 4),
        _ => return (data, 0),
    };
    let bytes = number.map(u64::to_le_bytes);
    for (index, byte) in data[..size].iter_mut().enumerate() {
        *byte = bytes.map(|bytes| bytes[index]);
    }
    (data, size)
}

pub fn literal(
    image: &Image<'_>,
    function: &std::ops::Range<u64>,
    site: u64,
    register: usize,
) -> Result<u64> {
    let bytes = image.data(function.start, (site + 4 - function.start) as usize)?;
    let mut value = None;
    trace(
        bytes,
        function.start,
        &mut Analysis::default(),
        |_, _, _| Ok(()),
        |address, decoded, _, values| {
            if address == site && decoded.is_some() {
                value = values
                    .get(register)
                    .filter(|value| value.pointer)
                    .map(|value| value.number);
            }
        },
    )?;
    value.ok_or_else(|| "参数不是静态地址".into())
}

pub(super) fn analyze(
    image: Memory<'_, '_>,
    function: &std::ops::Range<u64>,
    queries: &std::collections::BTreeSet<String>,
    analysis: &mut Analysis,
    record: impl FnMut(u64, u64, bool) -> Result<()>,
) -> Result<Literals> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let mut constants = Constants::new(queries);
    trace(
        bytes,
        function.start,
        analysis,
        record,
        |_address, decoded, memory, values| {
            let Some((instruction, operands, branch)) = decoded else {
                values.simd = 0;
                constants.flush();
                return;
            };
            let mnemonic = instruction.mnemonic();
            let store = matches!(
                mnemonic,
                Mnemonic::Str
                    | Mnemonic::Strb
                    | Mnemonic::Strh
                    | Mnemonic::Stur
                    | Mnemonic::Sturb
                    | Mnemonic::Sturh
                    | Mnemonic::Stp
                    | Mnemonic::Stnp
            );
            let load = matches!(
                mnemonic,
                Mnemonic::Ldr | Mnemonic::Ldrb | Mnemonic::Ldrh | Mnemonic::Ldur
            );
            let mut updated = None;
            if let Some(Operand::Reg(destination)) = operands.first() {
                if let Some((index, range)) = vector(destination) {
                    match mnemonic {
                        Mnemonic::Ldr | Mnemonic::Ldur => {
                            let mut value = [Some(0); 16];
                            let data =
                                memory.and_then(|address| image.constant(address, range.len()));
                            for (index, byte) in value[range].iter_mut().enumerate() {
                                *byte = data.map(|data| data[index]);
                            }
                            updated = Some((destination.reg.num() as usize, value));
                        }
                        Mnemonic::Mov | Mnemonic::Fmov => {
                            if let Some(Operand::Reg(source)) = operands.get(1) {
                                let (data, size) = contents(source, values);
                                if size == range.len() {
                                    let mut value = if destination.index.is_some() {
                                        *values.vector(index)
                                    } else {
                                        [Some(0); 16]
                                    };
                                    value[range].copy_from_slice(&data[..size]);
                                    updated = Some((index, value));
                                }
                            }
                        }
                        _ => {}
                    }
                } else if load {
                    let size = match (mnemonic, destination.reg) {
                        (Mnemonic::Ldrb, _) => 1,
                        (Mnemonic::Ldrh, _) => 2,
                        (_, Reg::X(_) | Reg::XSp(_)) => 8,
                        (_, Reg::W(_) | Reg::WSp(_)) => 4,
                        _ => 0,
                    };
                    if size != 0
                        && let Some(index) = register(destination.reg)
                        && let Some(data) = memory.and_then(|address| image.constant(address, size))
                    {
                        let mut bytes = [0; 8];
                        bytes[..size].copy_from_slice(data);
                        values.set(
                            index,
                            Value {
                                number: u64::from_le_bytes(bytes),
                                pointer: false,
                            },
                        );
                    }
                }
                if !store
                    && matches!(
                        destination.reg,
                        Reg::B(_)
                            | Reg::H(_)
                            | Reg::S(_)
                            | Reg::D(_)
                            | Reg::Q(_)
                            | Reg::V(_)
                            | Reg::Scalar(_)
                    )
                {
                    values.simd &= !(1 << destination.reg.num());
                }
            }
            if let Some((index, value)) = updated {
                values.set_vector(index, value);
            }
            if store && let Some(mut address) = memory {
                for operand in operands {
                    let Operand::Reg(source) = operand else {
                        break;
                    };
                    let (data, size) = contents(source, values);
                    let size = match mnemonic {
                        Mnemonic::Strb | Mnemonic::Sturb => 1,
                        Mnemonic::Strh | Mnemonic::Sturh => 2,
                        _ => size,
                    };
                    constants.store(address, data[..size].iter().copied());
                    address += size as u64;
                }
            }
            if memory.is_some() && !load && !store {
                constants.clear();
            }
            if branch != BranchKind::None {
                values.simd = 0;
                constants.flush();
            }
        },
    )?;
    Ok(constants.finish())
}
