use super::*;
use crate::image::x64::{Op, instructions};
use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Instruction, Mnemonic, Operand, Record, Register as R},
};

fn same_drop(native: &[Record], inline: &[Record], arg: &Record) -> bool {
    let normal = &native[..native
        .iter()
        .position(|op| op.instruction().mnemonic() == Mnemonic::RET)
        .unwrap_or(native.len())];
    let load = |op: &Record, base, disp| {
        op.instruction().mnemonic() == Mnemonic::MOV
            && op.instruction().memory_operand_index() == Some(1)
            && op
                .memory()
                .is_some_and(|mem| mem.base == base && mem.displacement == disp)
    };
    let Some(start) = normal.iter().position(|op| load(op, R::RDI, 0)) else {
        return false;
    };
    let Some(end) = normal.iter().rposition(|op| op.call_target().is_some()) else {
        return false;
    };
    let (Some(ptr), Some(body), Some(slot)) = (
        native[start].instruction().register(0),
        native.get(start + 1..=end),
        arg.memory(),
    ) else {
        return false;
    };
    let inline = if inline
        .first()
        .is_some_and(|op| load(op, R::RBP, slot.displacement))
    {
        &inline[1..]
    } else {
        inline
    };
    let Some(other) = inline.first().and_then(Op::memory) else {
        return false;
    };
    if inline.len() != body.len() {
        return false;
    }
    let target = |op: &Record, seq: &[Record]| {
        let ip = op.instruction().near_branch_target()?;
        if ip == seq.last()?.end() {
            Some(seq.len())
        } else {
            seq.binary_search_by_key(&ip, Record::ip).ok()
        }
    };
    let normalize = |op: &Record, reg, base, disp| -> Option<Instruction> {
        let mut inst = *op.instruction();
        for (i, operand) in op.instruction().operands().enumerate() {
            let value = match operand {
                Operand::Register(r) if r == reg => R::R11.into(),
                Operand::Memory(mut mem)
                    if op.instruction().register(0) == Some(reg)
                        && mem.base == base
                        && mem.displacement == disp =>
                {
                    mem.base = R::R10;
                    mem.displacement = 0;
                    mem.displacement_size = 0;
                    mem.into()
                }
                Operand::Memory(mut mem) if mem.base == reg => {
                    mem.base = R::R11;
                    mem.into()
                }
                _ => continue,
            };
            inst.set_operand(i, value).ok()?;
        }
        Some(inst)
    };
    body.iter().zip(inline).all(|(a, b)| {
        if let Some(cond) = a
            .instruction()
            .condition()
            .filter(|_| a.instruction().flow().is_jump())
        {
            return b.instruction().condition() == Some(cond)
                && target(a, body).is_some_and(|to| target(b, inline) == Some(to));
        }
        normalize(a, ptr, R::RDI, 0)
            .is_some_and(|op| normalize(b, other.base, R::RBP, slot.displacement) == Some(op))
    })
}

pub(super) fn encode(
    image: &Image<'_>,
    api: &Api,
    function: &Range<u64>,
    shape: &Shape,
    exits: Option<&[u64]>,
) -> Result<Code> {
    let b = instructions(image, function)?;
    let area = &shape.area;
    if b.iter().any(|op| {
        !area.contains(&op.ip())
            && op
                .instruction()
                .near_branch_target()
                .is_some_and(|t| area.start < t && t < area.end)
    }) {
        return Err("对象清理区间有其他分支入口".into());
    }
    let prev = |a| b.iter().find(|q| q.end() == a).ok_or("找不到本机调用参数");
    let arg = |a| -> Result<&Record> {
        let q = prev(a)?;
        if q.instruction().mnemonic() != Mnemonic::LEA
            || q.instruction().register(0) != Some(R::RDI)
            || q.memory().is_none_or(|m| m.base != R::RBP)
        {
            return Err("析构参数不是栈内对象".into());
        }
        Ok(q)
    };
    let logout = exits.is_some();
    let entry = b
        .array_windows::<2>()
        .find(|[first, second]| {
            let i = first.instruction();
            if i.mnemonic() != Mnemonic::MOV {
                return false;
            }
            if logout {
                i.register(0) == Some(R::EAX)
                    && first
                        .memory()
                        .is_some_and(|m| m.base == R::RSI && m.displacement == 0)
                    && second.instruction().mnemonic() == Mnemonic::MOV
                    && second.memory().is_some_and(|m| m.base == R::RBP)
                    && second.instruction().register(1) == Some(R::EAX)
            } else {
                i.register(0) == Some(R::EDI)
                    && i.immediate(1) == Some(2)
                    && second.call_target().is_some()
            }
        })
        .ok_or("找不到登录状态初始化入口")?;
    let start = entry[0].ip();
    let resume = entry[usize::from(logout)].end();
    let last = if let Some(exits) = exits {
        let load = b
            .iter()
            .find(|q| {
                q.ip() == area.start
                    && q.instruction().mnemonic() == Mnemonic::MOV
                    && q.memory().is_some_and(|m| m.base == R::RBP)
            })
            .ok_or("找不到登出回调的栈对象")?;
        exits
            .iter()
            .filter_map(|&a| arg(a).ok())
            .find(|q| q.memory().map(|m| m.displacement) == load.memory().map(|m| m.displacement))
            .ok_or("登出对象缺少对应的异常析构")?
    } else {
        arg(shape.last.0)?
    };
    let origin = area.start;
    let native = instructions(
        image,
        &image.function(shape.destructor)?.ok_or("找不到析构函数")?,
    )?;
    let segment =
        |start, end| &b[b.partition_point(|q| q.ip() < start)..b.partition_point(|q| q.ip() < end)];
    let mut second = origin;
    let mut code = Block::new(Bits64);
    let mut states = Vec::new();
    if let Some((a, state, signal)) = shape.first {
        let own = prev(signal.0)?;
        if own.instruction().mnemonic() != Mnemonic::MOV
            || !own
                .instruction()
                .operands()
                .eq([R::RDI.into(), R::RBX.into()])
        {
            return Err("找不到登录信号的接收对象".into());
        }
        if !same_drop(&native, segment(origin, own.ip()), arg(a)?) {
            return Err("登录临时对象的释放与原生析构不同".into());
        }
        second = signal.0 + 5;
        states.push((code.here(), Some(state)));
        code.push(arg(a)?).call(shape.destructor);
        states.push((code.here(), Some(signal.0)));
        code.push(own).call(signal.1);
    }
    if !same_drop(&native, segment(second, area.end), last) {
        return Err("登录状态对象的释放与原生析构不同".into());
    }
    states.push((code.here(), Some(shape.last.1)));
    code.push(last).call(shape.destructor).jmp(area.end);
    let stamp = code.here();
    states.push((stamp, None));
    if logout {
        x86!(code; xor edx, edx;);
    } else {
        x86!(code;
            push 8;
            mov rcx, rsp;
            sub rsp, 56;
            mov rax, [rip + @{api.task}];
            mov edi, [rax];
            push 15;
            pop rsi;
            push rsp;
            pop rdx;
            call @{api.info};
            xor edx, edx;
            test eax, eax;
            jnz @done;
            lea rdi, [rsp + 32];
            push 16;
            pop rsi;
            call @{api.random};
            xor edi, edi;
            mov rsi, rsp;
            push 48;
            pop rdx;
            call @{api.data};
            mov rdi, rax;
            call @{api.autorelease};
            mov rdx, rax;
            @done: add rsp, 64;
        );
    }
    x86!(code;
        lea rsi, [rip + @{api.keys}];
        mov rdi, [rsi + 8];
        mov ecx, 0x301;
        call @{api.store};
    );
    if logout {
        if !b.iter().take_while(|op| op.ip() < start).any(|op| {
            let i = op.instruction();
            i.mnemonic() == Mnemonic::MOV && i.operands().eq([R::R15.into(), R::RSI.into()])
        }) {
            return Err("找不到登出参数保存".into());
        }
        code.push(Instruction::new(
            x86::Code::MOV_GPR64_RM64,
            &[R::RSI.into(), R::R15.into()],
        )?);
        for op in entry {
            code.push(op);
        }
    } else {
        x86!(code; push 2; pop rdi;);
    }
    code.jmp(resume);
    let (body, layout) = code.encode(origin)?;
    let at = |label| layout.label_ip(label).ok_or("缺少登录状态标签");
    let mut jump = Block::new(Bits64);
    jump.jmp(at(stamp)?);
    let mut head = jump.encode(start)?.0;
    let width = usize::try_from(resume - start)?;
    if head.len() > width {
        return Err("登录入口无法容纳分支".into());
    }
    head.resize(width, 0x90);
    Ok(Code {
        entry: edit(image, start, head)?,
        body: edit(image, origin, body)?,
        states: states
            .into_iter()
            .map(|(label, site)| Ok((at(label)?, site)))
            .collect::<Result<_>>()?,
    })
}
