use super::*;
use crate::image::x64;
use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Mnemonic, Register},
};

pub(super) fn original(image: &Image<'_>, f: &Range<u64>, atexit: u64) -> Result<Program> {
    let b = x64::instructions(image, f)?;
    let pro = image.prologue(f)?;
    let start = f.start + pro as u64;
    let tail = b
        .iter()
        .position(|i| {
            i.instruction().mnemonic() == Mnemonic::JMP
                && i.instruction().near_branch_target().is_some()
        })
        .ok_or("找不到文件初始化尾调用")?;
    if b[tail].instruction().near_branch_target() != Some(atexit) {
        return Err("文件初始化没有以析构登记结束".into());
    }
    let body = &b[..tail];
    let end = body
        .iter()
        .rposition(|i| {
            !(i.instruction().mnemonic() == Mnemonic::POP
                || i.instruction().mnemonic() == Mnemonic::ADD
                    && i.instruction().register(0) == Some(Register::RSP))
        })
        .ok_or("找不到文件初始化收尾")?
        + 1;
    if ![Register::RBX, Register::R14, Register::R15]
        .iter()
        .all(|&r| {
            body.iter().any(|i| {
                i.ip() < start
                    && i.instruction().mnemonic() == Mnemonic::PUSH
                    && i.instruction().register(0) == Some(r)
            }) && body[end..].iter().any(|i| {
                i.instruction().mnemonic() == Mnemonic::POP
                    && i.instruction().register(0) == Some(r)
            })
        })
    {
        return Err("文件初始化没有保存所需寄存器".into());
    }
    let mut regs = BTreeMap::new();
    let mut calls = vec![];
    for i in b.iter().take(tail + 1).filter(|i| i.ip() >= start) {
        let inst = i.instruction();
        match inst.mnemonic() {
            Mnemonic::LEA
                if let (Some(dest), Some(addr)) =
                    (inst.register(0), inst.ip_relative_memory_address()) =>
            {
                regs.insert(dest, addr);
            }
            Mnemonic::MOV if let (Some(dest), Some(src)) = (inst.register(0), inst.register(1)) => {
                if let Some(&v) = regs.get(&src) {
                    regs.insert(dest, v);
                } else {
                    regs.remove(&dest);
                }
            }
            Mnemonic::CALL | Mnemonic::JMP if let Some(target) = inst.near_branch_target() => {
                calls.push((
                    target,
                    [Register::RDI, Register::RSI, Register::RDX].map(|r| regs.get(&r).copied()),
                ));
                regs.retain(|r, _| {
                    matches!(
                        *r,
                        Register::RBX
                            | Register::R12
                            | Register::R13
                            | Register::R14
                            | Register::R15
                            | Register::RBP
                    )
                });
            }
            Mnemonic::ADD | Mnemonic::POP if i.ip() >= b[end].ip() => {}
            Mnemonic::NOP => {}
            _ => return Err("文件对象初始化包含额外操作".into()),
        }
    }
    let mut epilogue = image
        .data(b[end].ip(), (b[tail].ip() - b[end].ip()) as usize)?
        .to_vec();
    epilogue.push(0xc3);
    Ok(Program {
        prologue: image.data(f.start, pro)?.to_vec(),
        epilogue,
        objects: objects(&calls, atexit, image.base())?,
    })
}

pub(super) fn scope(
    k: &Keys,
    api: &Api,
    start: u64,
    [needle, tail, table, base]: [u64; 4],
) -> Result<Vec<u8>> {
    let delta = k.locked as i64 - (k.first + 8 * k.count as u64) as i64;
    let mut c = Block::new(Bits64);
    x86!(c;
        mov rbx, qword [rsi];
        test rbx, rbx;
        jz @native;
        mov r15, rbx;
        @search: mov rdi, r15;
        lea rsi, [rip + @{needle}];
        call @{api.find};
        test rax, rax;
        jz @native;
        lea r15, [rax + {ENTRY.len() - 1}];
        lea rdi, [rax - 1];
        mov rdx, rdi;
        @back: cmp rdi, rbx;
        jbe @found;
        cmp byte [rdi - 1], 47;
        jz @found;
        dec rdi;
        jmp @back;
        @found: sub rdx, rdi;
        jz @search;
        movzx r14d, byte [rax - 1];
        lea ecx, [r14 - 65];
        cmp cl, 25;
        jnbe @search;
        mov rsi, r15;
        lea rax, [rsi + rdx*1];
        mov qword [rsp], rax;
        call @{api.prefix};
        test eax, eax;
        jnz @search;
        mov rdi, qword [rsp];
        lea rsi, [rip + @{tail}];
        call @{api.equal};
        test eax, eax;
        jnz @search;
        lea rbx, [rip + @{k.first}];
        lea r15, [rbx + {k.count * 8}];
        @key: mov rdi, qword [rbx];
        call @{api.dup};
        test rax, rax;
        jnz @allocated;
        call @{api.abort};
        @allocated: mov byte [rax], r14b;
        mov qword [rbx], rax;
        add rbx, 8;
        cmp rbx, r15;
        jnz @key;
        mov rax, [rip + @{k.object + 16}];
        mov byte [rax], r14b;
        mov [rbx + {delta}], rax;
        @native: lea rbx, [rip + @{table}];
        lea rax, [rip + @{base}];
        mov qword [rsp], rax;
        jmp @group;
        @obj: mov r14d, dword [rbx];
        add rbx, 4;
        test r14d, r14d;
        jz @group;
        add r14, qword [rsp];
        mov eax, dword [r15];
        add rax, qword [rsp];
        mov rdi, r14;
        call rax;
        mov edi, dword [r15 + 4];
        mov rdx, qword [rsp];
        add rdi, rdx;
        mov rsi, r14;
        call @{api.atexit};
        jmp @obj;
        @group: mov r15, rbx;
        add rbx, 8;
        cmp dword [r15], 0;
        jnz @obj;
    );
    Ok(c.encode(start)?.0)
}
