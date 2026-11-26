use std::ops::Range;

use iced_x86::{
    Code, Instruction, MemoryOperand, Mnemonic, OpKind, Register,
    code_asm::{
        CodeAssembler, al, byte_ptr, dword_ptr, eax, ecx, edx, esi, ptr, qword_ptr, rax, rbp, rdx,
        rsi,
    },
};

use crate::{
    Result,
    feature::Edit,
    image::{Image, argument},
};

fn patch(image: &Image<'_>, range: Range<u64>, code: &mut CodeAssembler) -> Result<Edit> {
    let mut bytes = code.assemble(range.start)?;
    let n = usize::try_from(range.end - range.start)?;
    if bytes.len() > n {
        return Err("实例锁改写超出原指令范围".into());
    }
    bytes.resize(n, 0x90);
    let start = image.offset(range.start)?;
    Ok(Edit {
        range: start..start + n,
        bytes,
    })
}

pub(super) fn acquire(
    image: &Image<'_>,
    function: &Range<u64>,
    site: u64,
    file: u64,
    marker: u64,
    worker: &Range<u64>,
    syscall: u64,
) -> Result<(i64, Vec<Edit>)> {
    let b = image.instructions(function)?;
    let idx = b
        .iter()
        .position(|i| i.ip() == site)
        .ok_or("找不到实例加锁位置")?;
    let [object, valid, test, skip, reload, mode] = b
        .get(..idx)
        .and_then(|s| s.last_chunk::<6>())
        .ok_or("找不到锁文件有效性检查")?;
    let addr = |i: &Instruction| {
        i.code() == Code::Lea_r64_m
            && i.op0_register() == Register::RDI
            && i.is_ip_rel_memory_operand()
            && i.ip_rel_memory_address() == file
    };
    if !addr(object)
        || !addr(reload)
        || valid.code() != Code::Call_rel32_64
        || test.code() != Code::Test_rm8_r8
        || test.op0_register() != Register::AL
        || test.op1_register() != Register::AL
        || skip.mnemonic() != Mnemonic::Je
        || mode.code() != Code::Mov_r32_imm32
        || mode.op0_register() != Register::ESI
        || mode.immediate32() != 1
    {
        return Err("无法识别实例锁的文件和独占模式".into());
    }
    let target = valid.near_branch_target();
    let f = image
        .function(target)?
        .filter(|r| r.start == target)
        .ok_or("找不到文件有效性读取")?;
    let body = image.instructions(&f)?;
    let mut pred = body
        .iter()
        .take_while(|i| i.mnemonic() != Mnemonic::Ret)
        .filter(|i| {
            !(i.code() == Code::Push_r64 && i.op0_register() == Register::RBP
                || i.code() == Code::Pop_r64 && i.op0_register() == Register::RBP
                || i.mnemonic() == Mnemonic::Mov
                    && i.op0_register() == Register::RBP
                    && i.op1_register() == Register::RSP
                || i.mnemonic() == Mnemonic::Nop)
        });
    let field = pred
        .next()
        .filter(|i| {
            i.code() == Code::Cmp_rm32_imm8
                && i.memory_base() == Register::RDI
                && i.memory_index() == Register::None
                && i.immediate8() == 255
        })
        .ok_or("无法定位锁文件描述符")?;
    if !pred
        .next()
        .is_some_and(|i| i.mnemonic() == Mnemonic::Setne && i.op0_register() == Register::AL)
        || pred.next().is_some()
    {
        return Err("文件有效性读取不保留文件对象".into());
    }
    let mut code = CodeAssembler::new(64)?;
    code.add_instruction(Instruction::with2(
        Code::Mov_r64_rm64,
        Register::RSI,
        MemoryOperand::with_base_displ_size(Register::RIP, marker as i64, 4),
    )?)?;
    code.movzx(esi, byte_ptr(rsi))?;
    let select = patch(image, reload.ip()..site, &mut code)?;

    let b = image.instructions(worker)?;
    let call = b
        .iter()
        .position(|i| i.ip() == syscall)
        .ok_or("找不到文件锁系统调用")?;
    let cmd = argument(&b, call, Register::RSI)?;
    let record = argument(&b, call, Register::RDX)?.op1_register();
    let fd = argument(&b, call, Register::RDI)?.op1_register();
    let local = b[..call]
        .iter()
        .rfind(|i| {
            i.code() == Code::Lea_r64_m
                && i.op0_register() == record
                && i.memory_base() == Register::RBP
                && i.memory_index() == Register::None
        })
        .ok_or("找不到 flock 栈位置")?;
    let begins: Vec<_> = b
        .windows(3)
        .filter(|w| {
            w[0].mnemonic() == Mnemonic::Xor
                && w[0].op0_register() == Register::EAX
                && w[0].op1_register() == Register::EAX
                && w[1].mnemonic() == Mnemonic::Mov
                && w[1].op1_register() == Register::RSI
                && w[2].mnemonic() == Mnemonic::Shr
                && w[2].op0_register() == w[1].op0_register()
                && w[2].immediate8() == 32
        })
        .collect();
    let [begin] = begins.as_slice() else {
        return Err("无法定位文件锁参数构造".into());
    };
    if cmd.code() != Code::Mov_r32_imm32
        || cmd.immediate32() != 8
        || local.ip() <= begin[0].ip()
        || !b.iter().any(|i| {
            i.ip() >= begin[0].ip()
                && i.ip() < local.ip()
                && i.mnemonic() == Mnemonic::Mov
                && i.op0_register() == fd
                && i.op1_kind() == OpKind::Register
                && i.op1_register() == Register::EDI
        })
    {
        return Err("无法识别 F_SETLK 参数".into());
    }
    let offset = local.memory_displacement64() as i64;
    let mut code = CodeAssembler::new(64)?;
    code.mov(rdx, rsi)?;
    code.shr(rdx, 32)?;
    code.xor(eax, eax)?;
    code.cmp(edx, 1)?;
    code.seta(al)?;
    code.cmovbe(edx, eax)?;
    code.mov(qword_ptr(rbp + offset + 8), rax)?;
    code.mov(qword_ptr(rbp + offset), rdx)?;
    code.xor(eax, eax)?;
    code.cmp(rsi, 1)?;
    code.setne(al)?;
    code.lea(ecx, ptr(rsi + rax * 2))?;
    code.add_instruction(Instruction::with2(Code::Mov_rm32_r32, fd, Register::EDI)?)?;
    code.mov(dword_ptr(rbp + offset + 16), 0xaaaaaaaau32)?;
    code.mov(dword_ptr(rbp + offset + 20), ecx)?;
    Ok((
        field.memory_displacement64() as i64,
        vec![select, patch(image, begin[0].ip()..local.ip(), &mut code)?],
    ))
}
