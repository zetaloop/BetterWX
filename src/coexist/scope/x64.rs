use super::*;
use iced_x86::{Code, Instruction, MemoryOperand, Mnemonic, OpKind, Register, code_asm::*};

pub(super) fn original(image: &Image<'_>, f: &Range<u64>, atexit: u64) -> Result<Program> {
    let b = image.instructions(f)?;
    let pro = image.prologue(f)?;
    let start = f.start + pro as u64;
    let tail = b
        .iter()
        .position(|i| i.is_jmp_short_or_near())
        .ok_or("找不到文件初始化尾调用")?;
    if b[tail].near_branch_target() != atexit {
        return Err("文件初始化没有以析构登记结束".into());
    }
    let body = &b[..tail];
    let end = body
        .iter()
        .rposition(|i| {
            !(i.mnemonic() == Mnemonic::Pop
                || i.mnemonic() == Mnemonic::Add && i.op0_register() == Register::RSP)
        })
        .ok_or("找不到文件初始化收尾")?
        + 1;
    if ![Register::RBX, Register::R14, Register::R15]
        .iter()
        .all(|&r| {
            body.iter()
                .any(|i| i.ip() < start && i.mnemonic() == Mnemonic::Push && i.op0_register() == r)
                && body[end..]
                    .iter()
                    .any(|i| i.mnemonic() == Mnemonic::Pop && i.op0_register() == r)
        })
    {
        return Err("文件初始化没有保存所需寄存器".into());
    }
    let mut regs = BTreeMap::new();
    let mut calls = vec![];
    for i in b.iter().take(tail + 1).filter(|i| i.ip() >= start) {
        let dest = i.op0_register();
        match i.mnemonic() {
            Mnemonic::Lea if i.is_ip_rel_memory_operand() => {
                regs.insert(dest, i.ip_rel_memory_address());
            }
            Mnemonic::Mov
                if i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Register =>
            {
                let v = regs.get(&i.op1_register()).copied();
                regs.remove(&dest);
                if let Some(v) = v {
                    regs.insert(dest, v);
                }
            }
            Mnemonic::Call | Mnemonic::Jmp
                if i.code() == Code::Call_rel32_64 || i.ip() == b[tail].ip() =>
            {
                calls.push((
                    i.near_branch_target(),
                    [Register::RDI, Register::RSI, Register::RDX].map(|r| regs.get(&r).copied()),
                ));
                regs.retain(|r, _| {
                    matches!(
                        r,
                        Register::RBX
                            | Register::R12
                            | Register::R13
                            | Register::R14
                            | Register::R15
                            | Register::RBP
                    )
                });
            }
            Mnemonic::Add | Mnemonic::Pop if i.ip() >= b[end].ip() => {}
            Mnemonic::Nop => {}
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
    let mut c = CodeAssembler::new(64)?;
    let (mut search, mut back, mut found, mut native, mut key, mut allocated, mut group, mut obj) = (
        c.create_label(),
        c.create_label(),
        c.create_label(),
        c.create_label(),
        c.create_label(),
        c.create_label(),
        c.create_label(),
        c.create_label(),
    );
    let rip = |a| MemoryOperand::with_base_displ_size(Register::RIP, a as i64, 4);
    let addr = |r, a| Instruction::with2(Code::Lea_r64_m, r, rip(a));
    c.mov(rbx, qword_ptr(rsi))?;
    c.test(rbx, rbx)?;
    c.jz(native)?;
    c.mov(r15, rbx)?;
    c.set_label(&mut search)?;
    c.mov(rdi, r15)?;
    c.add_instruction(addr(Register::RSI, needle)?)?;
    c.call(api.find)?;
    c.test(rax, rax)?;
    c.jz(native)?;
    c.lea(r15, ptr(rax + (ENTRY.len() - 1) as i32))?;
    c.lea(rdi, ptr(rax - 1))?;
    c.mov(rdx, rdi)?;
    c.set_label(&mut back)?;
    c.cmp(rdi, rbx)?;
    c.jbe(found)?;
    c.cmp(byte_ptr(rdi - 1), 47)?;
    c.je(found)?;
    c.dec(rdi)?;
    c.jmp(back)?;
    c.set_label(&mut found)?;
    c.sub(rdx, rdi)?;
    c.jz(search)?;
    c.movzx(r14d, byte_ptr(rax - 1))?;
    c.lea(ecx, ptr(r14 - 65))?;
    c.cmp(cl, 25)?;
    c.ja(search)?;
    c.mov(rsi, r15)?;
    c.lea(rax, ptr(rsi + rdx))?;
    c.mov(qword_ptr(rsp), rax)?;
    c.call(api.prefix)?;
    c.test(eax, eax)?;
    c.jnz(search)?;
    c.mov(rdi, qword_ptr(rsp))?;
    c.add_instruction(addr(Register::RSI, tail)?)?;
    c.call(api.equal)?;
    c.test(eax, eax)?;
    c.jnz(search)?;
    c.add_instruction(addr(Register::RBX, k.first)?)?;
    c.lea(r15, ptr(rbx + (k.count * 8) as i32))?;
    c.set_label(&mut key)?;
    c.mov(rdi, qword_ptr(rbx))?;
    c.call(api.dup)?;
    c.test(rax, rax)?;
    c.jnz(allocated)?;
    c.call(api.abort)?;
    c.set_label(&mut allocated)?;
    c.mov(byte_ptr(rax), r14b)?;
    c.mov(qword_ptr(rbx), rax)?;
    c.add(rbx, 8)?;
    c.cmp(rbx, r15)?;
    c.jne(key)?;
    c.add_instruction(Instruction::with2(
        Code::Mov_r64_rm64,
        Register::RAX,
        rip(k.object + 16),
    )?)?;
    c.mov(byte_ptr(rax), r14b)?;
    c.mov(
        qword_ptr(rbx + (k.locked as i64 - (k.first + 8 * k.count as u64) as i64)),
        rax,
    )?;
    c.set_label(&mut native)?;
    c.add_instruction(addr(Register::RBX, table)?)?;
    c.add_instruction(addr(Register::RAX, base)?)?;
    c.mov(qword_ptr(rsp), rax)?;
    c.jmp(group)?;
    c.set_label(&mut obj)?;
    c.mov(r14d, dword_ptr(rbx))?;
    c.add(rbx, 4)?;
    c.test(r14d, r14d)?;
    c.jz(group)?;
    c.add(r14, qword_ptr(rsp))?;
    c.mov(eax, dword_ptr(r15))?;
    c.add(rax, qword_ptr(rsp))?;
    c.mov(rdi, r14)?;
    c.call(rax)?;
    c.mov(edi, dword_ptr(r15 + 4))?;
    c.mov(rdx, qword_ptr(rsp))?;
    c.add(rdi, rdx)?;
    c.mov(rsi, r14)?;
    c.call(api.atexit)?;
    c.jmp(obj)?;
    c.set_label(&mut group)?;
    c.mov(r15, rbx)?;
    c.add(rbx, 8)?;
    c.cmp(dword_ptr(r15), 0)?;
    c.jne(obj)?;
    Ok(c.assemble(start)?)
}
