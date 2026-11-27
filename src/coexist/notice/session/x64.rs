use super::*;
use iced_x86::{Instruction, MemoryOperand, Mnemonic, OpKind, Register, code_asm::*};

fn assemble(at: u64, f: impl FnOnce(&mut CodeAssembler) -> Result<()>) -> Result<Vec<u8>> {
    let mut c = CodeAssembler::new(64)?;
    f(&mut c)?;
    Ok(c.assemble(at)?)
}
fn rip(addr: u64) -> MemoryOperand {
    MemoryOperand::with_base_displ_size(Register::RIP, addr as i64, 4)
}

fn same_drop(native: &[Instruction], inline: &[Instruction], arg: &Instruction) -> bool {
    let normal = native
        .iter()
        .take_while(|q| q.mnemonic() != Mnemonic::Ret)
        .collect::<Vec<_>>();
    let Some(start) = normal.iter().position(|q| {
        q.mnemonic() == Mnemonic::Mov
            && q.op1_kind() == OpKind::Memory
            && q.memory_base() == Register::RDI
            && q.memory_displacement64() == 0
    }) else {
        return false;
    };
    let Some(end) = normal.iter().rposition(|q| q.is_call_near()) else {
        return false;
    };
    let native_ptr = native[start].op0_register();
    let Some(n) = native.get(start + 1..=end) else {
        return false;
    };
    let load = |q: &Instruction| {
        q.mnemonic() == Mnemonic::Mov
            && q.op1_kind() == OpKind::Memory
            && q.memory_base() == Register::RBP
            && q.memory_displacement64() == arg.memory_displacement64()
    };
    let i = if inline.first().is_some_and(load) {
        &inline[1..]
    } else {
        inline
    };
    if i.len() != n.len() || i.is_empty() {
        return false;
    }
    let inline_ptr = i[0].memory_base();
    let norm = |mut q: Instruction, seq: &[Instruction], reg, slot, disp| -> Option<Instruction> {
        if q.is_jcc_short_or_near() {
            let target = q.near_branch_target();
            let idx = if target == seq.last()?.next_ip() {
                seq.len()
            } else {
                seq.binary_search_by_key(&target, Instruction::ip).ok()?
            };
            q.as_short_branch();
            q.set_near_branch64(idx as u64);
        }
        if q.op0_register() == reg
            && q.op1_kind() == OpKind::Memory
            && q.memory_base() == slot
            && q.memory_displacement64() == disp
        {
            q.set_memory_base(Register::R10);
            q.set_memory_displacement64(0);
            q.set_memory_displ_size(0);
        } else if q.memory_base() == reg {
            q.set_memory_base(Register::R11);
        }
        for j in 0..q.op_count() {
            if q.op_kind(j) == OpKind::Register && q.op_register(j) == reg {
                q.set_op_register(j, Register::R11);
            }
        }
        Some(q)
    };
    n.iter().zip(i).all(|(&p, &q)| {
        norm(p, n, native_ptr, Register::RDI, 0).is_some_and(|p| {
            Some(p) == norm(q, i, inline_ptr, Register::RBP, arg.memory_displacement64())
        })
    })
}

pub(super) fn encode(
    image: &Image<'_>,
    api: &Api,
    function: &Range<u64>,
    shape: &Shape,
    exits: Option<&[u64]>,
) -> Result<Code> {
    let b = image.instructions(function)?;
    let area = &shape.area;
    if b.iter().any(|q| {
        !area.contains(&q.ip())
            && (q.is_jcc_short_or_near() || q.is_jmp_short_or_near() || q.is_call_near())
            && area.start < q.near_branch_target()
            && q.near_branch_target() < area.end
    }) {
        return Err("对象清理区间有其他分支入口".into());
    }
    let prev = |a| {
        b.iter()
            .find(|q| q.next_ip() == a)
            .ok_or("找不到本机调用参数")
    };
    let arg = |a| -> Result<&Instruction> {
        let q = prev(a)?;
        if q.mnemonic() != Mnemonic::Lea
            || q.op0_register() != Register::RDI
            || q.memory_base() != Register::RBP
        {
            return Err("析构参数不是栈内对象".into());
        }
        Ok(q)
    };
    let logout = exits.is_some();
    let entry = if logout {
        b.windows(2).find(|w| {
            w[0].mnemonic() == Mnemonic::Mov
                && w[0].op0_register() == Register::EAX
                && w[0].op1_kind() == OpKind::Memory
                && w[0].memory_base() == Register::RSI
                && w[0].memory_displacement64() == 0
                && w[1].mnemonic() == Mnemonic::Mov
                && w[1].memory_base() == Register::RBP
                && w[1].op1_register() == Register::EAX
        })
    } else {
        b.windows(2).find(|w| {
            w[0].mnemonic() == Mnemonic::Mov
                && w[0].op0_register() == Register::EDI
                && w[0].op1_kind() == OpKind::Immediate32
                && w[0].immediate32() == 2
                && w[1].is_call_near()
        })
    }
    .ok_or("找不到登录状态初始化入口")?;
    let start = entry[0].ip();
    let resume = entry[usize::from(logout)].next_ip();
    let last = if let Some(exits) = exits {
        let load = b
            .iter()
            .find(|q| {
                q.ip() == area.start
                    && q.mnemonic() == Mnemonic::Mov
                    && q.memory_base() == Register::RBP
            })
            .ok_or("找不到登出回调的栈对象")?;
        exits
            .iter()
            .filter_map(|&a| arg(a).ok())
            .find(|q| q.memory_displacement64() == load.memory_displacement64())
            .ok_or("登出对象缺少对应的异常析构")?
    } else {
        arg(shape.last.0)?
    };
    let origin = area.start;
    let native = image.instructions(&image.function(shape.destructor)?.ok_or("找不到析构函数")?)?;
    let segment =
        |start, end| &b[b.partition_point(|q| q.ip() < start)..b.partition_point(|q| q.ip() < end)];
    let mut second = origin;
    let mut body = Vec::new();
    let mut states = Vec::new();
    if let Some((a, state, signal)) = shape.first {
        let own = prev(signal.0)?;
        if own.mnemonic() != Mnemonic::Mov
            || own.op0_register() != Register::RDI
            || own.op1_register() != Register::RBX
        {
            return Err("找不到登录信号的接收对象".into());
        }
        if !same_drop(&native, segment(origin, own.ip()), arg(a)?) {
            return Err("登录临时对象的释放与原生析构不同".into());
        }
        second = signal.0 + 5;
        states.push((origin, Some(state)));
        body.extend(assemble(origin, |c| {
            c.add_instruction(*arg(a)?)?;
            c.call(shape.destructor)?;
            Ok(())
        })?);
        states.push((origin + body.len() as u64, Some(signal.0)));
        body.extend(assemble(origin + body.len() as u64, |c| {
            c.add_instruction(*own)?;
            c.call(signal.1)?;
            Ok(())
        })?);
    }
    if !same_drop(&native, segment(second, area.end), last) {
        return Err("登录状态对象的释放与原生析构不同".into());
    }
    states.push((origin + body.len() as u64, Some(shape.last.1)));
    body.extend(assemble(origin + body.len() as u64, |c| {
        c.add_instruction(*last)?;
        c.call(shape.destructor)?;
        c.jmp(area.end)?;
        Ok(())
    })?);
    let stamp = origin + body.len() as u64;
    states.push((stamp, None));
    body.extend(assemble(stamp, |c| {
        if logout {
            c.xor(edx, edx)?;
        } else {
            let mut done = c.create_label();
            c.push(8)?;
            c.mov(rcx, rsp)?;
            c.sub(rsp, 56)?;
            c.add_instruction(Instruction::with2(
                iced_x86::Code::Mov_r64_rm64,
                Register::RAX,
                rip(api.task),
            )?)?;
            c.mov(edi, dword_ptr(rax))?;
            c.push(15)?;
            c.pop(rsi)?;
            c.push(rsp)?;
            c.pop(rdx)?;
            c.call(api.info)?;
            c.xor(edx, edx)?;
            c.test(eax, eax)?;
            c.jnz(done)?;
            c.lea(rdi, ptr(rsp + 32))?;
            c.push(16)?;
            c.pop(rsi)?;
            c.call(api.random)?;
            c.xor(edi, edi)?;
            c.mov(rsi, rsp)?;
            c.push(48)?;
            c.pop(rdx)?;
            c.call(api.data)?;
            c.mov(rdi, rax)?;
            c.call(api.autorelease)?;
            c.mov(rdx, rax)?;
            c.set_label(&mut done)?;
            c.add(rsp, 64)?;
        }
        c.add_instruction(Instruction::with2(
            iced_x86::Code::Lea_r64_m,
            Register::RSI,
            rip(api.keys),
        )?)?;
        c.mov(rdi, qword_ptr(rsi + 8))?;
        c.mov(ecx, 0x301)?;
        c.call(api.store)?;
        if logout {
            let save = b
                .iter()
                .take_while(|q| q.ip() < start)
                .find(|q| {
                    q.mnemonic() == Mnemonic::Mov
                        && q.op1_register() == Register::RSI
                        && q.op0_register() == Register::R15
                })
                .ok_or("找不到登出参数保存")?;
            c.add_instruction(Instruction::with2(
                iced_x86::Code::Mov_r64_rm64,
                Register::RSI,
                save.op0_register(),
            )?)?;
        }
        if logout {
            for q in entry {
                c.add_instruction(*q)?;
            }
        } else {
            c.push(entry[0].immediate32() as i32)?;
            c.pop(rdi)?;
        }
        c.jmp(resume)?;
        Ok(())
    })?);
    let mut head = assemble(start, |c| {
        c.jmp(stamp)?;
        Ok(())
    })?;
    let width = usize::try_from(resume - start)?;
    if head.len() > width {
        return Err("登录入口无法容纳分支".into());
    }
    head.resize(width, 0x90);
    Ok(Code {
        entry: edit(image, start, head)?,
        body: edit(image, origin, body)?,
        states,
    })
}
