use super::*;
use iced_x86::{Code, Instruction, MemoryOperand, Mnemonic, Register, code_asm::*};

fn rip(addr: u64) -> MemoryOperand {
    MemoryOperand::with_base_displ_size(Register::RIP, addr as i64, 4)
}
fn load(c: &mut CodeAssembler, reg: Register, addr: u64) -> Result<()> {
    c.add_instruction(Instruction::with2(Code::Mov_r64_rm64, reg, rip(addr))?)?;
    Ok(())
}
fn address(c: &mut CodeAssembler, reg: Register, addr: u64) -> Result<()> {
    c.add_instruction(Instruction::with2(Code::Lea_r64_m, reg, rip(addr))?)?;
    Ok(())
}
fn send(c: &mut CodeAssembler, api: &Interface) -> Result<()> {
    c.add_instruction(Instruction::with1(Code::Call_rm64, rip(api.send))?)?;
    Ok(())
}
fn message(i: &Instruction, api: &Interface) -> bool {
    i.code() == Code::Call_rm64
        && i.is_ip_rel_memory_operand()
        && i.ip_rel_memory_address() == api.send
}
fn selector(b: &[Instruction], i: usize, api: &Interface, names: &[u64]) -> bool {
    message(&b[i], api)
        && crate::image::argument(b, i, Register::RSI).is_ok_and(|v| {
            v.is_ip_rel_memory_operand() && names.contains(&v.ip_rel_memory_address())
        })
}

pub(super) fn prepare(
    image: &Image<'_>,
    api: &Interface,
    channel: &Range<u64>,
    post: &Range<u64>,
    init: &Range<u64>,
    handle: &Range<u64>,
) -> Result<Vec<Edit>> {
    let a = channel.start;
    let pro = image.prologue(channel)?;
    let body = image.instructions(channel)?;
    let ret = body
        .iter()
        .position(|i| i.mnemonic() == Mnemonic::Ret)
        .ok_or("找不到启动命令的收尾")?;
    let ep = body[..ret]
        .iter()
        .rposition(|i| {
            !(i.mnemonic() == Mnemonic::Pop
                || i.mnemonic() == Mnemonic::Add && i.op0_register() == Register::RSP)
        })
        .ok_or("找不到栈恢复指令")?
        + 1;
    if !body[..ret].iter().any(|i| {
        i.ip() < a + pro as u64
            && i.mnemonic() == Mnemonic::Push
            && i.op0_register() == Register::RBX
    }) {
        return Err("名称转换没有保存寄存器".into());
    }
    let mut b = image.data(a, pro)?.to_vec();
    let mut c = CodeAssembler::new(64)?;
    let (mut outgoing, mut own, mut build, mut end) = (
        c.create_label(),
        c.create_label(),
        c.create_label(),
        c.create_label(),
    );
    c.mov(rbx, rdi)?;
    c.test(rbx, rbx)?;
    c.jz(outgoing)?;
    load(&mut c, Register::RSI, api.name)?;
    send(&mut c, api)?;
    c.mov(rbx, rax)?;
    c.test(rax, rax)?;
    c.jz(end)?;
    c.jmp(own)?;
    c.set_label(&mut outgoing)?;
    c.mov(ecx, esi)?;
    c.test(ecx, ecx)?;
    c.jnz(build)?;
    c.set_label(&mut own)?;
    c.call(api.pid)?;
    c.mov(ecx, eax)?;
    c.set_label(&mut build)?;
    address(&mut c, Register::RDI, api.canonical)?;
    load(&mut c, Register::RSI, api.format)?;
    address(&mut c, Register::RDX, api.fmt)?;
    c.xor(eax, eax)?;
    send(&mut c, api)?;
    c.test(rbx, rbx)?;
    c.jz(end)?;
    c.mov(rdi, rbx)?;
    c.mov(rsi, rax)?;
    c.call(api.equal)?;
    c.test(al, al)?;
    address(&mut c, Register::RAX, api.canonical)?;
    c.cmovz(rax, rbx)?;
    c.set_label(&mut end)?;
    c.zero_bytes()?;
    b.extend(c.assemble(a + pro as u64)?);
    b.extend(image.data(
        body[ep].ip(),
        (body[ret].next_ip() - body[ep].ip()) as usize,
    )?);
    if b.len() as u64 > channel.end - a {
        return Err("启动通道名称超过原函数范围".into());
    }
    let mut edits = vec![item(image, a, b)?];
    let b = image.instructions(handle)?;
    let hits = b
        .iter()
        .enumerate()
        .filter(|(_, i)| i.code() == Code::Call_rel32_64 && i.near_branch_target() == api.strlen)
        .filter_map(|(i, _)| {
            let u = b[..i]
                .iter()
                .rposition(|o| o.mnemonic() == Mnemonic::Call)?;
            if !selector(&b, u, api, &api.text) {
                return None;
            }
            let n = (0..u).rfind(|&j| selector(&b, j, api, &api.names))?;
            Some(b[n])
        })
        .collect::<Vec<_>>();
    let [name] = hits[..] else {
        return Err("无法唯一定位启动通知的名称读取".into());
    };
    let mut c = CodeAssembler::new(64)?;
    c.call(a)?;
    edits.push(region(
        image,
        name.ip()..name.next_ip(),
        c.assemble(name.ip())?,
    )?);

    let b = image.instructions(post)?;
    let p = b
        .iter()
        .position(|i| i.code() == Code::Call_rel32_64 && i.near_branch_target() == api.pid)
        .ok_or("找不到原生发送编号")?;
    let assigns = b[..p]
        .iter()
        .filter(|i| {
            i.mnemonic() == Mnemonic::Mov
                && i.op1_register() == Register::RDI
                && matches!(
                    i.op0_register(),
                    Register::R12 | Register::R13 | Register::R14 | Register::R15
                )
        })
        .collect::<Vec<_>>();
    let [save] = assigns[..] else {
        return Err("找不到发送目标编号的保存位置".into());
    };
    let format = b[p + 1..]
        .iter()
        .position(|i| message(i, api))
        .ok_or("找不到进程编号格式化")?
        + p
        + 1;
    let mut c = CodeAssembler::new(64)?;
    c.xor(edi, edi)?;
    c.add_instruction(Instruction::with2(
        Code::Mov_r32_rm32,
        Register::ESI,
        save.op0_register().full_register32(),
    )?)?;
    edits.push(region(
        image,
        b[p].ip()..b[format].ip(),
        c.assemble(b[p].ip())?,
    )?);
    let mut c = CodeAssembler::new(64)?;
    c.call(a)?;
    edits.push(region(
        image,
        b[format].ip()..b[format].next_ip(),
        c.assemble(b[format].ip())?,
    )?);
    let conv = b
        .iter()
        .enumerate()
        .find(|(i, _)| selector(&b, *i, api, &api.utf8))
        .map(|(i, _)| i)
        .ok_or("找不到通道名的 NSString 转换")?;
    let begin = b[..conv]
        .iter()
        .rposition(|i| i.mnemonic() == Mnemonic::Test && i.memory_base() == save.op0_register())
        .ok_or("找不到原通道名的长短字符串分派")?;
    let pidreg = b[p + 1..conv]
        .windows(2)
        .find(|w| {
            w[0].code() == Code::Call_rel32_64
                && w[0].near_branch_target() == api.retain
                && w[1].mnemonic() == Mnemonic::Mov
                && w[1].op1_register() == Register::RAX
        })
        .ok_or("找不到接收进程的 NSString")?[1]
        .op0_register();
    if b[conv + 2].near_branch_target() != api.retain
        || b[conv + 3].op0_register() != save.op0_register()
    {
        return Err("找不到通知名称的所有权交接".into());
    }
    let mut c = CodeAssembler::new(64)?;
    c.add_instruction(Instruction::with2(
        Code::Mov_r64_rm64,
        Register::RAX,
        pidreg,
    )?)?;
    c.add_instruction(Instruction::with2(
        Code::Xor_rm32_r32,
        pidreg.full_register32(),
        pidreg.full_register32(),
    )?)?;
    edits.push(region(
        image,
        b[begin - 1].ip()..b[conv + 3].ip(),
        c.assemble(b[begin - 1].ip())?,
    )?);
    let b = image.instructions(init)?;
    let n = b
        .iter()
        .position(|i| {
            i.code() == Code::Lea_r64_m
                && i.op0_register() == Register::R8
                && i.is_ip_rel_memory_operand()
                && i.ip_rel_memory_address() == api.canonical
        })
        .ok_or("找不到启动命令的原生订阅")?;
    let pos = b[n..]
        .iter()
        .position(|i| message(i, api))
        .ok_or("找不到启动命令订阅调用")?
        + n;
    let action = crate::image::argument(&b, pos, Register::RCX)?;
    if !action.is_ip_rel_memory_operand()
        || b[n - 1].memory_base() != Register::RSP
        || b[n - 1].immediate32() != 4
    {
        return Err("无法识别启动命令的观察者参数".into());
    }
    let previous = b[..n]
        .iter()
        .rposition(|i| i.mnemonic() == Mnemonic::Lea && i.op0_register() == Register::R8)
        .ok_or("找不到相邻的通知登记")?;
    let previous = b[previous..n].iter().position(|i| message(i, api)).unwrap() + previous;
    let before = &b[previous + 1..n - 1];
    let [drop, rel, class, save, sel, dc, pass, retain, center] = before else {
        return Err("无法复用相邻的分布式通知中心".into());
    };
    if !message(dc, api)
        || rel.mnemonic() != Mnemonic::Call
        || class.op0_register() != Register::RDI
        || save.op0_register() != Register::RBX
        || save.op1_register() != Register::R12
        || sel.op0_register() != Register::RSI
        || pass.op0_register() != Register::RDI
        || retain.near_branch_target() != api.retain
        || center.op0_register() != Register::R13
        || drop.op1_register() != Register::R13
    {
        return Err("相邻通知中心的所有权不同".into());
    }
    let range = drop.ip()..b[pos].next_ip();
    let mut c = CodeAssembler::new(64)?;
    let mut private = c.create_label();
    c.mov(rbx, r12)?;
    load(&mut c, Register::RAX, api.marker)?;
    c.cmp(byte_ptr(rax), b'm' as i32)?;
    c.jne(private)?;
    c.mov(rdi, r12)?;
    address(&mut c, Register::RSI, api.sso)?;
    c.call(api.register)?;
    c.set_label(&mut private)?;
    c.xor(edi, edi)?;
    c.xor(esi, esi)?;
    c.call(a)?;
    c.mov(r8, rax)?;
    c.mov(qword_ptr(rsp), 4)?;
    c.mov(rdi, r13)?;
    c.mov(rsi, r14)?;
    c.mov(rdx, r12)?;
    load(&mut c, Register::RCX, action.ip_rel_memory_address())?;
    c.xor(r9d, r9d)?;
    send(&mut c, api)?;
    edits.push(region(image, range.clone(), c.assemble(range.start)?)?);
    edits.push(cleanup(image, init, range, b[pos].ip())?);
    Ok(edits)
}
