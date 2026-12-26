use std::{collections::BTreeSet, ops::Range};

use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Code, Memory, Mnemonic, Record, Register as R},
};

use super::unique;
use crate::{
    Result,
    feature::Edit,
    image::{
        Image,
        x64::{self, Op},
    },
};

pub(super) mod macho;
pub(super) mod pe;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Slot {
    base: R,
    offset: i64,
}

impl Slot {
    fn from(op: &Record) -> Result<Self> {
        let mem = op.memory().ok_or("找不到消息字段")?;
        if mem.index != R::INVALID {
            return Err("消息字段使用了索引寻址".into());
        }
        Ok(Self {
            base: mem.base,
            offset: mem.displacement,
        })
    }

    fn add(self, offset: i64) -> Self {
        Self {
            offset: self.offset + offset,
            ..self
        }
    }

    fn entered(self, stack: i64) -> Self {
        self.add(if self.base == R::RSP { stack + 8 } else { 0 })
    }

    fn memory(self) -> Memory {
        Memory::new(self.base, self.offset)
    }
}

fn calls(body: &[Record]) -> impl DoubleEndedIterator<Item = &Record> {
    body.iter().filter(|op| op.call_target().is_some())
}

fn target(op: &Record) -> Result<u64> {
    op.instruction()
        .near_branch_target()
        .ok_or_else(|| "找不到分支目标".into())
}

fn wrapper(image: &Image<'_>, body: &[Record], target: u64) -> Result<u64> {
    let mut found = BTreeSet::new();
    for address in body
        .iter()
        .filter_map(Op::call_target)
        .collect::<BTreeSet<_>>()
    {
        if let Some(function) = image.function(address)?
            && x64::decoder(image, &function)?.flatten().any(|op| {
                matches!(op.mnemonic(), Mnemonic::JMP | Mnemonic::CALL)
                    && op.near_branch_target() == Some(target)
            })
        {
            found.insert(address);
        }
    }
    unique(found.into_iter().collect(), "原生调用包装函数")
}

fn patch(image: &Image<'_>, range: Range<u64>, mut bytes: Vec<u8>) -> Result<Edit> {
    let size = usize::try_from(range.end - range.start)?;
    if bytes.len() > size {
        return Err(format!("RVA {:#x} 的指令空间不足", range.start - image.base()).into());
    }
    bytes.resize(size, 0x90);
    let offset = image.offset(range.start)?;
    Ok(Edit {
        range: offset..offset + size,
        bytes,
    })
}

fn call_patch(image: &Image<'_>, op: &Record, target: u64) -> Result<Edit> {
    let mut code = Block::new(Bits64);
    code.call(target);
    patch(image, op.ip()..op.end(), code.encode(op.ip())?.0)
}

fn branch(image: &Image<'_>, range: Range<u64>, to: u64) -> Result<Edit> {
    let mut code = Block::new(Bits64);
    code.jmp(to);
    let bytes = code.encode(range.start)?.0;
    patch(image, range, bytes)
}

fn parser(image: &Image<'_>, body: &[Record], tip: Slot, reg: R) -> Result<u64> {
    let mut found = BTreeSet::new();
    for (index, address) in x64::calls(body) {
        let Ok(receiver) = x64::argument(body, index, reg) else {
            continue;
        };
        if receiver.instruction().mnemonic() != Mnemonic::LEA
            || !Slot::from(receiver).is_ok_and(|slot| slot == tip)
        {
            continue;
        }
        let Some(function) = image.function(address)? else {
            continue;
        };
        let code = x64::instructions(image, &function)?;
        if calls(&code).count() == 1
            && code.iter().any(|op| {
                op.instruction().code() == Code::JMP_RM64
                    && op.instruction().ip_relative_memory_address().is_none()
            })
        {
            found.insert(address);
        }
    }
    unique(found.into_iter().collect(), "原生消息内容解析函数")
}

fn summary_check(body: &[Record], local: i64) -> Result<&[Record; 3]> {
    unique(
        body.array_windows()
            .filter(|[load, cmp, jump]| {
                load.instruction().code() == Code::MOV_GPR32_RM32
                    && load.instruction().register(0) == Some(R::EAX)
                    && cmp.instruction().code() == Code::CMP_GPR32_RM32
                    && cmp.instruction().register(0) == Some(R::EAX)
                    && cmp.memory().is_some_and(|m| m.displacement == local)
                    && jump.instruction().mnemonic() == Mnemonic::JNBE
            })
            .collect(),
        "撤回摘要的消息编号比较",
    )
}

struct Comparison {
    argument: usize,
    load: usize,
    compare: usize,
    equal: usize,
    order: usize,
}

impl Comparison {
    fn code(&self, body: &[Record], local: i64) -> Result<Block> {
        let incoming = body[self.compare]
            .memory()
            .ok_or("找不到待比较的消息")?
            .base;
        let mut code = Block::new(Bits64);
        for (i, op) in body
            .iter()
            .enumerate()
            .take(self.compare + 1)
            .skip(self.argument)
        {
            if i == self.compare || i == self.load {
                let mut inst = *op.instruction();
                inst.set_operand(0, R::RDX.into())?;
                code.push(inst);
            } else {
                code.push(op);
            }
        }
        x86!(code;
            jnz @ordered;
            mov edx, [rax + {local}];
            cmp edx, [{incoming} + {local}];
            jz @{target(&body[self.equal])?};
            @ordered:;
        );
        let order = body[self.order].instruction();
        code.branch(order.assembly(Bits64), target(&body[self.order])?);
        Ok(code)
    }
}
