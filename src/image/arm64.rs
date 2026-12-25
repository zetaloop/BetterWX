use std::ops::Range;

use dynasmrt::{DynasmApi, DynasmLabelApi, VecAssembler, aarch64::Aarch64Relocation, dynasm};

use exarmo_aarch64::{
    Branch, BranchKind, Cond, Instruction, Mnemonic, Operand, Reg, Shift_Lsl0_Lsl12, Writeback,
    operands::Offset,
};

use super::Image;
use crate::{Result, feature::Edit};

mod analysis;
pub(super) use analysis::{Analysis, analyze, literal};

pub type Assembler = VecAssembler<Aarch64Relocation>;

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
