use super::*;
use crate::image::x64::{Op, argument, dword, instructions};
use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Code, Instruction, Mnemonic, Record, Register as R},
};

fn message(op: &Record, api: &Interface) -> bool {
    op.instruction().code() == Code::CALL_NEAR_RM64
        && op.instruction().ip_relative_memory_address() == Some(api.send)
}

fn selector(b: &[Record], i: usize, api: &Interface, names: &[u64]) -> bool {
    message(&b[i], api)
        && argument(b, i, R::RSI).is_ok_and(|op| {
            op.instruction()
                .ip_relative_memory_address()
                .is_some_and(|p| names.contains(&p))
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
    let body = instructions(image, channel)?;
    let ret = body
        .iter()
        .position(|i| i.instruction().mnemonic() == Mnemonic::RET)
        .ok_or("找不到启动命令的收尾")?;
    let ep = body[..ret]
        .iter()
        .rposition(|i| {
            !(i.instruction().mnemonic() == Mnemonic::POP
                || i.instruction().mnemonic() == Mnemonic::ADD
                    && i.instruction().register(0) == Some(R::RSP))
        })
        .ok_or("找不到栈恢复指令")?
        + 1;
    if !body[..ret].iter().any(|i| {
        i.ip() < a + pro as u64
            && i.instruction().mnemonic() == Mnemonic::PUSH
            && i.instruction().register(0) == Some(R::RBX)
    }) {
        return Err("名称转换没有保存寄存器".into());
    }
    let mut b = image.data(a, pro)?.to_vec();
    let mut c = Block::new(Bits64);
    x86!(c;
        mov rbx, rdi;
        test rbx, rbx;
        jz @outgoing;
        mov rsi, [rip + @{api.name}];
        call qword [rip + @{api.send}];
        mov rbx, rax;
        test rax, rax;
        jz @end;
        jmp @own;
        @outgoing: mov ecx, esi;
        test ecx, ecx;
        jnz @build;
        @own: call @{api.pid};
        mov ecx, eax;
        @build: lea rdi, [rip + @{api.canonical}];
        mov rsi, [rip + @{api.format}];
        lea rdx, [rip + @{api.fmt}];
        xor eax, eax;
        call qword [rip + @{api.send}];
        test rbx, rbx;
        jz @end;
        mov rdi, rbx;
        mov rsi, rax;
        call @{api.equal};
        test al, al;
        lea rax, [rip + @{api.canonical}];
        cmovz rax, rbx;
        @end: ;
    );
    c.encode_into(a + pro as u64, &mut b)?;
    b.extend(image.data(body[ep].ip(), (body[ret].end() - body[ep].ip()) as usize)?);
    if b.len() as u64 > channel.end - a {
        return Err("启动通道名称超过原函数范围".into());
    }
    let mut edits = vec![item(image, a, b)?];
    let b = instructions(image, handle)?;
    let hits = b
        .iter()
        .enumerate()
        .filter(|(_, i)| i.call_target() == Some(api.strlen))
        .filter_map(|(i, _)| {
            let u = b[..i]
                .iter()
                .rposition(|o| o.instruction().mnemonic() == Mnemonic::CALL)?;
            if !selector(&b, u, api, &api.text) {
                return None;
            }
            let n = (0..u).rfind(|&j| selector(&b, j, api, &api.names))?;
            Some(&b[n])
        })
        .collect::<Vec<_>>();
    let [name] = hits[..] else {
        return Err("无法唯一定位启动通知的名称读取".into());
    };
    let redirect = |op: &Record| {
        let mut c = Block::new(Bits64);
        c.call(a);
        region(image, op.ip()..op.end(), c.encode(op.ip())?.0)
    };
    edits.push(redirect(name)?);
    let b = instructions(image, post)?;
    let p = b
        .iter()
        .position(|i| i.call_target() == Some(api.pid))
        .ok_or("找不到原生发送编号")?;
    let assigns = b[..p]
        .iter()
        .filter_map(|op| {
            let inst = op.instruction();
            let save = inst.register(0)?;
            (inst.mnemonic() == Mnemonic::MOV
                && inst.register(1) == Some(R::RDI)
                && matches!(save, R::R12 | R::R13 | R::R14 | R::R15))
            .then_some(save)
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
    let mut c = Block::new(Bits64);
    x86!(c; xor edi, edi;);
    c.push(Instruction::new(
        Code::MOV_GPR32_RM32,
        &[R::ESI.into(), dword(save)?.into()],
    )?);
    edits.push(region(
        image,
        b[p].ip()..b[format].ip(),
        c.encode(b[p].ip())?.0,
    )?);
    edits.push(redirect(&b[format])?);
    let conv = b
        .iter()
        .enumerate()
        .find(|(i, _)| selector(&b, *i, api, &api.utf8))
        .map(|(i, _)| i)
        .ok_or("找不到通道名的 NSString 转换")?;
    let begin = b[..conv]
        .iter()
        .rposition(|i| {
            i.instruction().mnemonic() == Mnemonic::TEST
                && i.memory().is_some_and(|m| m.base == save)
        })
        .ok_or("找不到原通道名的长短字符串分派")?;
    let pidreg = b[p + 1..conv]
        .array_windows()
        .find_map(|[call, op]| {
            let inst = op.instruction();
            (call.call_target() == Some(api.retain)
                && inst.mnemonic() == Mnemonic::MOV
                && inst.register(1) == Some(R::RAX))
            .then_some(inst.register(0)?)
        })
        .ok_or("找不到接收进程的 NSString")?;
    if b[conv + 2].call_target() != Some(api.retain)
        || b[conv + 3].instruction().register(0) != Some(save)
    {
        return Err("找不到通知名称的所有权交接".into());
    }
    let mut c = Block::new(Bits64);
    c.push(Instruction::new(
        Code::MOV_GPR64_RM64,
        &[R::RAX.into(), pidreg.into()],
    )?);
    let low = dword(pidreg)?;
    x86!(c; xor {low}, {low};);
    let start = b[begin - 1].ip();
    edits.push(region(image, start..b[conv + 3].ip(), c.encode(start)?.0)?);
    let b = instructions(image, init)?;
    let n = b
        .iter()
        .position(|i| {
            let inst = i.instruction();
            inst.mnemonic() == Mnemonic::LEA
                && inst.register(0) == Some(R::R8)
                && inst.ip_relative_memory_address() == Some(api.canonical)
        })
        .ok_or("找不到启动命令的原生订阅")?;
    let pos = n + b[n..]
        .iter()
        .position(|i| message(i, api))
        .ok_or("找不到启动命令订阅调用")?;
    let action = argument(&b, pos, R::RCX)?
        .instruction()
        .ip_relative_memory_address()
        .ok_or("找不到通知选择器")?;
    if b[n - 1].memory().is_none_or(|m| m.base != R::RSP)
        || b[n - 1].instruction().immediate(1) != Some(4)
    {
        return Err("无法识别启动命令的观察者参数".into());
    }
    let previous = b[..n]
        .iter()
        .rposition(|i| {
            i.instruction().mnemonic() == Mnemonic::LEA
                && i.instruction().register(0) == Some(R::R8)
        })
        .ok_or("找不到相邻的通知登记")?;
    let previous = b[previous..n].iter().position(|i| message(i, api)).unwrap() + previous;
    let before = &b[previous + 1..n - 1];
    let [drop, rel, class, save, sel, dc, pass, retain, center] = before else {
        return Err("无法复用相邻的分布式通知中心".into());
    };
    if !message(dc, api)
        || rel.instruction().mnemonic() != Mnemonic::CALL
        || class.instruction().register(0) != Some(R::RDI)
        || save.instruction().register(0) != Some(R::RBX)
        || save.instruction().register(1) != Some(R::R12)
        || sel.instruction().register(0) != Some(R::RSI)
        || pass.instruction().register(0) != Some(R::RDI)
        || retain.call_target() != Some(api.retain)
        || center.instruction().register(0) != Some(R::R13)
        || drop.instruction().register(1) != Some(R::R13)
    {
        return Err("相邻通知中心的所有权不同".into());
    }
    let range = drop.ip()..b[pos].end();
    let mut c = Block::new(Bits64);
    x86!(c;
        mov rbx, r12;
        mov rax, [rip + @{api.marker}];
        cmp byte [rax], {b'm'};
        jnz @private;
        mov rdi, r12;
        lea rsi, [rip + @{api.sso}];
        call @{api.register};
        @private: xor edi, edi;
        xor esi, esi;
        call @{a};
        mov r8, rax;
        mov qword [rsp], 4;
        mov rdi, r13;
        mov rsi, r14;
        mov rdx, r12;
        mov rcx, [rip + @{action}];
        xor r9d, r9d;
        call qword [rip + @{api.send}];
    );
    edits.push(region(image, range.clone(), c.encode(range.start)?.0)?);
    edits.push(cleanup(image, init, range, b[pos].ip())?);
    Ok(edits)
}
