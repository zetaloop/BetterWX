use std::ops::Range;

use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Code, Mnemonic, Record, Register as R},
};

use crate::{
    Result,
    feature::Edit,
    image::{
        Image,
        x64::{Op, argument, instructions},
    },
};

fn patch(image: &Image<'_>, range: Range<u64>, code: Block) -> Result<Edit> {
    let mut bytes = code.encode(range.start)?.0;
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
    let b = instructions(image, function)?;
    let idx = b
        .iter()
        .position(|i| i.ip() == site)
        .ok_or("找不到实例加锁位置")?;
    let [object, valid, test, skip, reload, mode] = b
        .get(..idx)
        .and_then(|s| s.last_chunk::<6>())
        .ok_or("找不到锁文件有效性检查")?;
    let addr = |op: &Record| {
        let inst = op.instruction();
        inst.mnemonic() == Mnemonic::LEA
            && inst.register(0) == Some(R::RDI)
            && inst.ip_relative_memory_address() == Some(file)
    };
    if !addr(object)
        || !addr(reload)
        || test.instruction().mnemonic() != Mnemonic::TEST
        || !test.instruction().operands().eq([R::AL.into(); 2])
        || skip.instruction().mnemonic() != Mnemonic::JZ
        || mode.instruction().code() != Code::MOV_GPR32_IMM32
        || mode.instruction().register(0) != Some(R::ESI)
        || mode.instruction().immediate(1) != Some(1)
    {
        return Err("无法识别实例锁的文件和独占模式".into());
    }
    let target = valid.call_target().ok_or("找不到文件有效性读取")?;
    let f = image
        .function(target)?
        .filter(|r| r.start == target)
        .ok_or("找不到文件有效性读取")?;
    let body = instructions(image, &f)?;
    let mut pred = body
        .iter()
        .take_while(|op| op.instruction().mnemonic() != Mnemonic::RET)
        .filter(|op| {
            let i = op.instruction();
            !(matches!(i.mnemonic(), Mnemonic::PUSH | Mnemonic::POP)
                && i.register(0) == Some(R::RBP)
                || i.mnemonic() == Mnemonic::MOV
                    && i.register(0) == Some(R::RBP)
                    && i.register(1) == Some(R::RSP)
                || i.mnemonic() == Mnemonic::NOP)
        });
    let field = pred
        .next()
        .filter(|op| {
            op.instruction().code() == Code::CMP_RM32_IMMB
                && op.instruction().immediate(1) == Some(u64::MAX)
        })
        .and_then(Op::memory)
        .filter(|m| m.base == R::RDI && m.index == R::INVALID)
        .ok_or("无法定位锁文件描述符")?;
    if !pred.next().is_some_and(|op| {
        op.instruction().mnemonic() == Mnemonic::SETNZ
            && op.instruction().register(0) == Some(R::AL)
    }) || pred.next().is_some()
    {
        return Err("文件有效性读取不保留文件对象".into());
    }
    let mut code = Block::new(Bits64);
    x86!(code; mov rsi, [rip + @{marker}]; movzx esi, byte [rsi];);
    let select = patch(image, reload.ip()..site, code)?;

    let b = instructions(image, worker)?;
    let call = b
        .iter()
        .position(|i| i.ip() == syscall)
        .ok_or("找不到文件锁系统调用")?;
    let cmd = argument(&b, call, R::RSI)?.instruction();
    let record = argument(&b, call, R::RDX)?
        .instruction()
        .register(1)
        .ok_or("找不到 flock 参数")?;
    let fd = argument(&b, call, R::RDI)?
        .instruction()
        .register(1)
        .ok_or("找不到文件描述符参数")?;
    let (local, offset) = b[..call]
        .iter()
        .rev()
        .find_map(|op| {
            let inst = op.instruction();
            let mem = op.memory()?;
            (inst.mnemonic() == Mnemonic::LEA
                && inst.register(0) == Some(record)
                && mem.base == R::RBP
                && mem.index == R::INVALID)
                .then_some((op.ip(), mem.displacement))
        })
        .ok_or("找不到 flock 栈位置")?;
    let begins: Vec<_> = b
        .array_windows()
        .filter_map(|[zero, save, shift]| {
            let (x, m, s) = (zero.instruction(), save.instruction(), shift.instruction());
            (x.mnemonic() == Mnemonic::XOR
                && x.operands().eq([R::EAX.into(); 2])
                && m.mnemonic() == Mnemonic::MOV
                && m.register(1) == Some(R::RSI)
                && s.mnemonic() == Mnemonic::SHR
                && s.register(0) == m.register(0)
                && s.immediate(1) == Some(32))
            .then_some(zero.ip())
        })
        .collect();
    let [begin] = begins[..] else {
        return Err("无法定位文件锁参数构造".into());
    };
    if cmd.code() != Code::MOV_GPR32_IMM32
        || cmd.immediate(1) != Some(8)
        || local <= begin
        || !b.iter().any(|op| {
            (begin..local).contains(&op.ip())
                && op.instruction().mnemonic() == Mnemonic::MOV
                && op.instruction().operands().eq([fd.into(), R::EDI.into()])
        })
    {
        return Err("无法识别 F_SETLK 参数".into());
    }
    let mut code = Block::new(Bits64);
    x86!(code;
        mov rdx, rsi;
        shr rdx, 32;
        xor eax, eax;
        cmp edx, 1;
        setnbe al;
        cmovbe edx, eax;
        mov qword [rbp + {offset + 8}], rax;
        mov qword [rbp + {offset}], rdx;
        xor eax, eax;
        cmp rsi, 1;
        setnz al;
        lea ecx, [rsi + rax*2];
        mov {fd}, edi;
        mov dword [rbp + {offset + 16}], 0xaaaaaaaa;
        mov dword [rbp + {offset + 20}], ecx;
    );
    Ok((
        field.displacement,
        vec![select, patch(image, begin..local, code)?],
    ))
}
