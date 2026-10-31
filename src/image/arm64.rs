use exarmo_aarch64::{
    BranchKind, Instruction, Mnemonic, ModifierKind, Operand, Reg, Shift_Lsl0_Lsl12, Writeback,
    XRegZr, operands::Offset,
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

#[derive(Clone, Copy)]
struct Value {
    number: u64,
    pointer: bool,
}

fn constant(register: XRegZr, values: &[Option<Value>; 32]) -> Option<Value> {
    if register.is_zr() {
        Some(Value {
            number: 0,
            pointer: false,
        })
    } else {
        values[register.num() as usize]
    }
}

pub fn references(
    bytes: &[u8],
    address: u64,
    record: impl FnMut(u64, u64) -> Result<()>,
) -> Result<()> {
    trace(bytes, address, record, |_, _, _| {})
}

fn trace(
    bytes: &[u8],
    address: u64,
    mut record: impl FnMut(u64, u64) -> Result<()>,
    mut observe: impl FnMut(Option<&Instruction>, Option<u64>, &mut [Option<Value>; 32]),
) -> Result<()> {
    let mut values = [None; 32];
    for (index, bytes) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let address = address + index as u64 * 4;
        let Ok(instruction) = exarmo_aarch64::decode_word(u32::from_le_bytes(*bytes)) else {
            values.fill(None);
            observe(None, None, &mut values);
            continue;
        };
        let operands = instruction.operands();
        let label = operands.iter().find_map(|operand| match operand {
            Operand::Label { offset, pc } => Some(pc.target(address, *offset, 64)),
            _ => None,
        });
        if let Some(target) = label {
            record(address, target)?;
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
                values[Xn.num() as usize].map(|base: Value| {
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
            Instruction::MovAdd64AddsubImm { Xd, Xn } => {
                values[Xn.num() as usize].map(|value| (Xd.num() as usize, value))
            }
            Instruction::MovOrr64LogShift { Xd, Xm } if !Xd.is_zr() && !Xm.is_zr() => {
                values[Xm.num() as usize].map(|value| (Xd.num() as usize, value))
            }
            _ => None,
        };
        let mut memory_address = None;
        for operand in &operands {
            if let Operand::Mem(memory) = operand
                && let Some(index) = register(memory.base)
                && let Some(base) = values[index]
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
                            reg: Reg::X(register),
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
                    record(address, target)?;
                }
                if memory.writeback != Writeback::None {
                    values[index] = None;
                }
            }
        }
        let branch = instruction.branch();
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
                values[index] = None;
            }
            if let Some(Operand::Reg(operand)) = operands.get(1)
                && operands
                    .iter()
                    .any(|operand| matches!(operand, Operand::Mem(_)))
                && let Some(index) = register(operand.reg)
            {
                values[index] = None;
            }
        }
        if let Some((index, value)) = value {
            values[index] = Some(value);
            if value.pointer && label != Some(value.number) {
                record(address, value.number)?;
            }
        }
        observe(Some(&instruction), memory_address, &mut values);
        if matches!(
            branch.kind,
            BranchKind::DirectCall | BranchKind::IndirectCall
        ) {
            values[..19].fill(None);
            values[30] = None;
        } else if branch.kind != BranchKind::None
            || operands.is_empty() && instruction.mnemonic() != Mnemonic::Nop
        {
            values.fill(None);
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
    values: &[Option<Value>; 32],
    vectors: &[[Option<u8>; 16]; 32],
) -> Vec<Option<u8>> {
    if let Some((index, range)) = vector(operand) {
        return vectors[index][range].to_vec();
    }
    let (number, size) = match operand.reg {
        Reg::X(reg) => (constant(reg, values).map(|value| value.number), 8),
        Reg::W(reg) => (
            if reg.is_zr() {
                Some(0)
            } else {
                values[reg.num() as usize].map(|value| value.number)
            },
            4,
        ),
        Reg::XSp(reg) => (values[reg.num() as usize].map(|value| value.number), 8),
        Reg::WSp(reg) => (values[reg.num() as usize].map(|value| value.number), 4),
        _ => return Vec::new(),
    };
    let bytes = number.map(u64::to_le_bytes);
    (0..size)
        .map(|index| bytes.map(|bytes| bytes[index]))
        .collect()
}

pub fn literals(image: &Image<'_>, function: &std::ops::Range<u64>) -> Result<Literals> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    let mut vectors = [[None; 16]; 32];
    let mut constants = Constants::default();
    trace(
        bytes,
        function.start,
        |_, _| Ok(()),
        |instruction, memory, values| {
            let Some(instruction) = instruction else {
                vectors.fill([None; 16]);
                constants.flush();
                return;
            };
            let operands = instruction.operands();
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
                                let data = contents(source, values, &vectors);
                                if data.len() == range.len() {
                                    let mut value = if destination.index.is_some() {
                                        vectors[index]
                                    } else {
                                        [Some(0); 16]
                                    };
                                    value[range].copy_from_slice(&data);
                                    updated = Some((index, value));
                                }
                            }
                        }
                        _ => {}
                    }
                } else if load {
                    let size = match mnemonic {
                        Mnemonic::Ldrb => 1,
                        Mnemonic::Ldrh => 2,
                        _ => contents(destination, values, &vectors).len(),
                    };
                    if size != 0
                        && let Some(index) = register(destination.reg)
                        && let Some(data) = memory.and_then(|address| image.constant(address, size))
                    {
                        let mut bytes = [0; 8];
                        bytes[..size].copy_from_slice(data);
                        values[index] = Some(Value {
                            number: u64::from_le_bytes(bytes),
                            pointer: false,
                        });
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
                    vectors[destination.reg.num() as usize] = [None; 16];
                }
            }
            if let Some((index, value)) = updated {
                vectors[index] = value;
            }
            if store && let Some(mut address) = memory {
                for operand in &operands {
                    let Operand::Reg(source) = operand else {
                        break;
                    };
                    let mut data = contents(source, values, &vectors);
                    match mnemonic {
                        Mnemonic::Strb | Mnemonic::Sturb => data.resize(1, None),
                        Mnemonic::Strh | Mnemonic::Sturh => data.resize(2, None),
                        _ => {}
                    }
                    constants.store(address, &data);
                    address += data.len() as u64;
                }
            }
            if memory.is_some() && !load && !store {
                constants.clear();
            }
            if instruction.branch().kind != BranchKind::None {
                vectors.fill([None; 16]);
                constants.flush();
            }
        },
    )?;
    Ok(constants.finish())
}
