use std::{collections::BTreeSet, ops::Range};

use iced_x86::{
    Code, Instruction, Register,
    code_asm::{
        AsmMemoryOperand, AsmRegister64, CodeAssembler, ptr, r8, r9, r10, r11, r12, r13, r14, r15,
        rax, rbp, rbx, rcx, rdi, rdx, rsi, rsp,
    },
};

use super::unique;
use crate::{Result, feature::Edit, image::Image};

pub(super) mod macho;
pub(super) mod pe;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Slot {
    base: Register,
    offset: i64,
}

impl Slot {
    fn from(instruction: &Instruction) -> Result<Self> {
        if instruction.memory_index() != Register::None {
            return Err("消息字段使用了索引寻址".into());
        }
        Ok(Self {
            base: instruction.memory_base(),
            offset: instruction.memory_displacement64() as i64,
        })
    }

    fn add(self, offset: i64) -> Self {
        Self {
            offset: self.offset + offset,
            ..self
        }
    }

    fn entered(self, stack: i64) -> Self {
        self.add(if self.base == Register::RSP {
            stack + 8
        } else {
            0
        })
    }

    fn memory(self) -> Result<AsmMemoryOperand> {
        Ok(ptr(register(self.base)? + self.offset))
    }
}

fn register(value: Register) -> Result<AsmRegister64> {
    Ok(match value {
        Register::RAX => rax,
        Register::RCX => rcx,
        Register::RDX => rdx,
        Register::RBX => rbx,
        Register::RSP => rsp,
        Register::RBP => rbp,
        Register::RSI => rsi,
        Register::RDI => rdi,
        Register::R8 => r8,
        Register::R9 => r9,
        Register::R10 => r10,
        Register::R11 => r11,
        Register::R12 => r12,
        Register::R13 => r13,
        Register::R14 => r14,
        Register::R15 => r15,
        _ => return Err(format!("需要 64 位通用寄存器：{value:?}").into()),
    })
}

fn calls(instructions: &[Instruction]) -> impl DoubleEndedIterator<Item = &Instruction> {
    instructions
        .iter()
        .filter(|instruction| instruction.code() == Code::Call_rel32_64)
}

fn wrapper(image: &Image<'_>, instructions: &[Instruction], target: u64) -> Result<u64> {
    let mut found = BTreeSet::new();
    for address in calls(instructions)
        .map(Instruction::near_branch_target)
        .collect::<BTreeSet<_>>()
    {
        if let Some(function) = image.function(address)?
            && image.instructions(&function)?.iter().any(|op| {
                (op.is_jmp_short_or_near() || op.code() == Code::Call_rel32_64)
                    && op.near_branch_target() == target
            })
        {
            found.insert(address);
        }
    }
    unique(found.into_iter().collect(), "原生调用包装函数")
}

fn patch(image: &Image<'_>, range: Range<u64>, assembler: &mut CodeAssembler) -> Result<Edit> {
    let mut bytes = assembler.assemble(range.start)?;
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

fn call_patch(image: &Image<'_>, instruction: &Instruction, target: u64) -> Result<Edit> {
    let mut assembler = CodeAssembler::new(64)?;
    assembler.call(target)?;
    patch(
        image,
        instruction.ip()..instruction.next_ip(),
        &mut assembler,
    )
}
