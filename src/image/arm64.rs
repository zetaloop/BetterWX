use std::ops::Range;

use niceasm::aarch64;
use niceasm::aarch64::{
    Block, Code, Condition, Decoder, EntryMap, FlowKind, Mnemonic, Offset, Operand, Record,
    Register, RegisterClass, Storage, Writeback,
};

use super::{ExceptionSite, Image};
use crate::{Result, feature::Edit};

mod analysis;
pub(crate) use analysis::literals;
pub(super) use analysis::{Analysis, analyze};

pub trait Op {
    fn mnemonic(&self) -> Mnemonic;
    fn register(&self, index: usize) -> Option<Register>;
    fn reg(&self, index: usize) -> Option<u8> {
        self.register(index).map(Register::number)
    }
    fn call_target(&self) -> Option<u64>;
    fn movz(&self) -> Option<(Register, u32)>;
    fn label(&self) -> Option<u64>;
    fn condition(&self) -> Option<Condition>;
    fn memory(&self) -> Option<Slot>;
    fn adjustment(&self) -> Option<Slot>;
    fn writes(&self, register: u8) -> bool;
}

impl Op for Record {
    fn mnemonic(&self) -> Mnemonic {
        self.instruction().preferred().mnemonic()
    }

    fn register(&self, index: usize) -> Option<Register> {
        match self.instruction().preferred().operand(index)? {
            Operand::Register(r) => Some(r.register),
            _ => None,
        }
    }

    fn call_target(&self) -> Option<u64> {
        let inst = self.instruction();
        if inst.flow().kind == FlowKind::DirectCall {
            inst.branch_target()
        } else {
            None
        }
    }

    fn movz(&self) -> Option<(Register, u32)> {
        let inst = self.instruction();
        if inst.code() != Code::MOVZ_32_MOVEWIDE {
            return None;
        }
        let Operand::Immediate(value) = inst.preferred().operand(1)? else {
            return None;
        };
        Some((self.register(0)?, value as u32))
    }

    fn label(&self) -> Option<u64> {
        self.instruction().operands().find_map(|op| match op {
            Operand::Address(address) => Some(address),
            _ => None,
        })
    }

    fn condition(&self) -> Option<Condition> {
        self.instruction()
            .preferred()
            .operands()
            .find_map(|op| match op {
                Operand::Condition(c) => Some(c),
                _ => None,
            })
    }

    fn memory(&self) -> Option<Slot> {
        self.instruction().operands().find_map(|op| {
            let Operand::Memory(m) = op else { return None };
            let Offset::Immediate(offset) = m.offset else {
                return None;
            };
            (m.writeback == Writeback::None).then_some(Slot {
                base: m.base.register.number(),
                offset: offset.signed(),
            })
        })
    }

    fn adjustment(&self) -> Option<Slot> {
        let inst = self.instruction();
        let subtract = match inst.code() {
            Code::ADD_64_ADDSUB_IMM => false,
            Code::SUB_64_ADDSUB_IMM => true,
            _ => return None,
        };
        let offset = match inst.operand(2)? {
            Operand::Immediate(n) => n as i64,
            Operand::ShiftedImmediate(n) => (n.value() << n.shift.get()) as i64,
            _ => return None,
        };
        Some(Slot {
            base: self.reg(1)?,
            offset: if subtract { -offset } else { offset },
        })
    }

    fn writes(&self, register: u8) -> bool {
        let inst = self.instruction();
        if inst.flow().is_call() {
            return register < 19 || register == 30;
        }
        let mut written = false;
        inst.effects().registers(|access| {
            if access.access.may_write()
                && let Storage::Register(r) = access.storage
            {
                written |= r.class() == RegisterClass::X && r.number() == register;
            }
        });
        written
    }
}

pub fn unused_saved(body: &[Record], live: Range<u64>) -> Result<Register> {
    let stack_pair = |op: &Record| {
        op.register(0)
            .is_some_and(|r| r.class() == RegisterClass::X)
            && op
                .register(1)
                .is_some_and(|r| r.class() == RegisterClass::X)
            && matches!(op.instruction().operand(2),Some(Operand::Memory(m)) if m.base.register == Register::SP)
    };
    body.iter()
        .take_while(|op| op.ip() < live.start)
        .filter(|op| op.mnemonic() == Mnemonic::STP && stack_pair(op))
        .flat_map(|op| [op.register(0), op.register(1)])
        .flatten()
        .find(|&reg| {
            let mut saved = 0;
            let mut restored = false;
            (19..29).contains(&reg.number())
                && body.iter().all(|op| {
                    let mut used = false;
                    op.instruction()
                        .effects()
                        .registers(|a| used |= a.storage == Storage::Register(reg));
                    if !used {
                        return true;
                    }
                    if !stack_pair(op) {
                        return false;
                    }
                    match op.mnemonic() {
                        Mnemonic::STP if op.ip() < live.start => {
                            saved += 1;
                            true
                        }
                        Mnemonic::LDP if op.ip() >= live.end => {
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

pub fn decoder<'a>(image: &Image<'a>, function: &Range<u64>) -> Result<Decoder<'a>> {
    let bytes = image.data(function.start, (function.end - function.start) as usize)?;
    Ok(Decoder::new(bytes, function.start))
}

pub fn instructions(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Record>> {
    Ok(decoder(image, function)?
        .records()
        .collect::<std::result::Result<_, _>>()?)
}

pub fn string_destructor(image: &Image<'_>, function: &Range<u64>, delete: u64) -> Result<u64> {
    let mut targets = std::collections::BTreeSet::new();
    for (_, t) in image.calls(function)? {
        let Some(r) = image.function(t)?.filter(|r| r.start == t) else {
            continue;
        };
        let Ok(first) = decoder(image, &r)?.decode_record() else {
            continue;
        };
        if first.mnemonic() == Mnemonic::LDRSB
            && first.memory()
                == Some(Slot {
                    base: 0,
                    offset: 23,
                })
            && image.calls(&r)?.iter().map(|(_, t)| *t).eq([delete])
        {
            targets.insert(t);
        }
    }
    let [address] = targets.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法唯一定位字符串析构函数".into());
    };
    Ok(address)
}

pub fn argument(body: &[Record], index: usize, register: u8) -> Result<usize> {
    let index = body[..index]
        .iter()
        .rposition(|op| op.writes(register))
        .ok_or_else(|| format!("找不到参数寄存器 X{register}"))?;
    if body[index].instruction().flow().is_call() {
        return Err(format!("参数寄存器 X{register} 来自另一调用").into());
    }
    Ok(index)
}

pub fn value(body: &[Record], index: usize, register: u8) -> Option<u64> {
    let index = argument(body, index, register).ok()?;
    let op = body[index].instruction().preferred();
    let n = match (op.mnemonic(), op.operand(1)?) {
        (Mnemonic::MOV, Operand::Immediate(n)) => n,
        (Mnemonic::MOV, Operand::Register(src)) => match src.register.root() {
            None => 0,
            Some(r) if r.class() == RegisterClass::X => value(body, index, r.number())?,
            _ => return None,
        },
        (Mnemonic::MOVK, operand) => {
            let (imm, shift) = match operand {
                Operand::Immediate(n) => (n, 0),
                Operand::ShiftedImmediate(n) => (n.value(), n.shift.get()),
                _ => return None,
            };
            (value(body, index, register)? & !(0xffff << shift)) | (imm << shift)
        }
        _ => return None,
    };
    match body[index].register(0)?.class() {
        RegisterClass::W => Some(n & 0xffff_ffff),
        RegisterClass::X => Some(n),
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

    pub fn base(self) -> Result<Register> {
        if self.base == 31 {
            Ok(Register::SP)
        } else {
            Register::new(RegisterClass::X, self.base).ok_or_else(|| "无效的基址寄存器".into())
        }
    }

    pub fn address(self, code: &mut Block<'_>, dest: Register) -> Result<()> {
        let base = self.base()?;
        if self.offset < 0 {
            aarch64!(code; sub {dest}, {base}, #{-self.offset};);
        } else {
            aarch64!(code; add {dest}, {base}, #{self.offset};);
        }
        Ok(())
    }

    pub fn load(self, code: &mut Block<'_>, dest: Register) -> Result<()> {
        let base = self.base()?;
        if self.offset < 0 {
            aarch64!(code; ldur {dest}, [{base}, #{self.offset}];);
        } else {
            aarch64!(code; ldr {dest}, [{base}, #{self.offset}];);
        }
        Ok(())
    }

    pub fn store(self, code: &mut Block<'_>, source: Register) -> Result<()> {
        let base = self.base()?;
        if self.offset < 0 {
            aarch64!(code; stur {source}, [{base}, #{self.offset}];);
        } else {
            aarch64!(code; str {source}, [{base}, #{self.offset}];);
        }
        Ok(())
    }
}

pub fn pointer(body: &[Record], index: usize, register: u8) -> Result<Slot> {
    if matches!(register, 29 | 31) {
        return Ok(Slot {
            base: register,
            offset: 0,
        });
    }
    let index = argument(body, index, register)?;
    let op = body[index];
    if let Some(slot) = op.adjustment() {
        return Ok(pointer(body, index, slot.base)?.add(slot.offset));
    }
    if op.mnemonic() == Mnemonic::MOV
        && let Some(src) = op.register(1)
        && src.class() == RegisterClass::X
        && src != Register::XZR
    {
        return pointer(body, index, src.number());
    }
    Err("参数不是栈内对象".into())
}

pub fn reencode(
    image: &Image<'_>,
    function: &Range<u64>,
    code: Block<'_>,
    labels: &EntryMap,
) -> Result<(Vec<u8>, Vec<ExceptionSite>)> {
    let (bytes, layout) = code.encode(function.start)?;
    let mapped = |address: u64| -> Result<u64> {
        if address == function.end {
            return Ok(function.start + bytes.len() as u64);
        }
        labels
            .targets(address)
            .find_map(|target| match target {
                aarch64::Target::Label(label, 0) => layout.label_ip(label),
                _ => None,
            })
            .ok_or_else(|| format!("找不到异常位置对应的指令 {address:x}").into())
    };
    let mut sites = image.exception_sites(function.start)?;
    for site in &mut sites {
        site.range = mapped(site.range.start)?..mapped(site.range.end)?;
        if site.landing != 0 {
            site.landing = mapped(site.landing)?;
        }
    }
    Ok((bytes, sites))
}

pub fn patch(image: &Image<'_>, range: Range<u64>, code: Block<'_>) -> Result<Edit> {
    let (bytes, _) = code.encode(range.start)?;
    padded(image, range, bytes)
}

pub fn padded(image: &Image<'_>, range: Range<u64>, mut bytes: Vec<u8>) -> Result<Edit> {
    let size = usize::try_from(range.end - range.start)?;
    if bytes.len() > size {
        return Err(format!(
            "RVA {:#x} 的指令空间不足：需要 {} 字节，可用 {size} 字节",
            range.start - image.base(),
            bytes.len()
        )
        .into());
    }
    if bytes.len() < size {
        let nop = aarch64::assemble(Mnemonic::NOP, &[], 0)?.to_le_bytes();
        while bytes.len() < size {
            bytes.extend_from_slice(&nop);
        }
    }
    let offset = image.offset(range.start)?;
    Ok(Edit {
        range: offset..offset + size,
        bytes,
    })
}

pub fn call_patch(image: &Image<'_>, address: u64, target: u64) -> Result<Edit> {
    let mut code = Block::new();
    code.branch(Mnemonic::BL, target);
    patch(image, address..address + 4, code)
}

pub fn assembly(bytes: &[u8], address: u64) -> String {
    Decoder::new(bytes, address)
        .enumerate()
        .map(|(i, op)| match op {
            Ok(op) => op.to_string(),
            Err(_) => format!("{:02X?}", &bytes[i * 4..bytes.len().min(i * 4 + 4)]),
        })
        .collect::<Vec<_>>()
        .join("; ")
}
