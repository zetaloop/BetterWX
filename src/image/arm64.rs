use exarmo_aarch64::{
    BranchKind, DynRegZr, Instruction, Mnemonic, ModifierKind, Operand, Reg, Shift_Lsl0_Lsl12,
    Writeback, XRegZr, operands::Offset,
};

use super::{
    Image,
    constants::{Constants, Literals},
};
use crate::Result;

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

#[derive(Clone, Copy, Default)]
struct Value {
    number: u64,
    pointer: bool,
}

struct Values {
    scalars: [Value; 32],
    writes: [u64; 32],
    vectors: [[Option<u8>; 16]; 32],
    integers: u32,
    simd: u32,
}

impl Values {
    fn get(&self, index: usize) -> Option<Value> {
        (self.integers & (1 << index) != 0).then(|| self.scalars[index])
    }

    fn set(&mut self, index: usize, value: Value, address: u64) {
        self.scalars[index] = value;
        self.writes[index] = address;
        self.integers |= 1 << index;
    }

    fn forget(&mut self, index: usize, address: u64) {
        self.writes[index] = address;
        self.integers &= !(1 << index);
    }

    fn invalidate(&mut self, since: u64) {
        for (index, address) in self.writes.iter().enumerate() {
            if *address >= since {
                self.integers &= !(1 << index);
            }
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
    mut record: impl FnMut(u64, u64, bool) -> Result<()>,
    mut observe: impl FnMut(
        u64,
        Option<(&Instruction, &[Operand], BranchKind)>,
        Option<u64>,
        &mut Values,
    ),
) -> Result<()> {
    let mut values = Values {
        scalars: [Value::default(); 32],
        writes: [0; 32],
        vectors: [[None; 16]; 32],
        integers: 0,
        simd: 0,
    };
    let mut branches = std::collections::BTreeMap::new();
    for (index, bytes) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let address = address + index as u64 * 4;
        if let Some(origin) = branches.remove(&address) {
            values.invalidate(origin);
        }
        let Ok(instruction) = exarmo_aarch64::decode_word(u32::from_le_bytes(*bytes)) else {
            values.integers = 0;
            observe(address, None, None, &mut values);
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
                constant(Xn, &values)
                    .zip(constant(Xm, &values))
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
            Instruction::And64LogImm { Xd, Xn, imm } => constant(Xn, &values).map(|value| {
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
                        constant(register, &values).map(|value| {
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
                    values.forget(index, address);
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
                values.forget(index, address);
            }
            if let Some(Operand::Reg(operand)) = operands.get(1)
                && operands
                    .iter()
                    .any(|operand| matches!(operand, Operand::Mem(_)))
                && let Some(index) = register(operand.reg)
            {
                values.forget(index, address);
            }
        }
        if let Some((index, value)) = value {
            values.set(index, value, address);
            if value.pointer && label != Some(value.number) {
                record(address, value.number, true)?;
            }
        }
        observe(
            address,
            Some((&instruction, operands, branch.kind)),
            memory_address,
            &mut values,
        );
        if matches!(
            branch.kind,
            BranchKind::DirectCall | BranchKind::IndirectCall
        ) {
            values.integers &= u32::MAX << 19;
            values.forget(30, address);
        } else if branch.conditional
            && let Some(target) = label
        {
            if target <= address {
                values.invalidate(target);
            } else {
                branches
                    .entry(target)
                    .and_modify(|origin| *origin = (*origin).min(address))
                    .or_insert(address);
            }
        } else if branch.kind != BranchKind::None
            || operands.is_empty() && instruction.mnemonic() != Mnemonic::Nop
        {
            values.integers = 0;
        }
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
        |_, _, _| Ok(()),
        |address, _, _, values| {
            if address == site {
                value = values
                    .get(register)
                    .filter(|value| value.pointer)
                    .map(|value| value.number);
            }
        },
    )?;
    value.ok_or_else(|| "参数不是静态地址".into())
}

pub fn analyze(
    image: &Image<'_>,
    function: &std::ops::Range<u64>,
    queries: &std::collections::BTreeSet<String>,
    record: impl FnMut(u64, u64, bool) -> Result<()>,
) -> Result<Literals> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let mut constants = Constants::new(queries);
    trace(
        bytes,
        function.start,
        record,
        |address, decoded, memory, values| {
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
                            address,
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
