use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use iced_x86::{
    Code, Mnemonic, OpKind, Register,
    code_asm::{
        CodeAssembler, byte_ptr, dword_ptr, edx, ptr, qword_ptr, r8d, rax, rbp, rbx, rcx, rdi, rdx,
        rsi, rsp,
    },
};

use super::{AUTO, BACK, CANCEL, CLEAR, DELAY, Functions, GET, INIT, MENU, SERVER_BUSY};
use crate::{Result, feature::Edit, image::Image, login, progress::Progress};

pub fn pe(
    image: &Image<'_>,
    found: &BTreeMap<&str, Range<u64>>,
    worker: &Range<u64>,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let step = progress.activity("定位登录信息");
    let instructions = image.instructions(worker)?;
    let calls: Vec<_> = instructions
        .windows(3)
        .filter(|part| {
            part[0].code() == Code::Call_rel32_64
                && matches!(part[1].code(), Code::Mov_r64_rm64 | Code::Mov_rm64_r64)
                && part[1].op0_register() == Register::RCX
                && part[1].op1_kind() == OpKind::Register
                && part[1].op1_register() == Register::RAX
                && part[2].code() == Code::Call_rel32_64
                && part[2].near_branch_target() == found[CLEAR].start
        })
        .collect();
    let [calls] = calls[..] else {
        return Err("无法定位登录信息清理调用".into());
    };
    let root = calls[0].near_branch_target();
    let mut callbacks = BTreeMap::new();
    for instruction in image.instructions(&found[AUTO])? {
        if instruction.code() != Code::Lea_r64_m || !instruction.is_ip_rel_memory_operand() {
            continue;
        }
        let Ok(bytes) = image.data(instruction.ip_rel_memory_address() + 16, 8) else {
            continue;
        };
        let address = u64::from_le_bytes(bytes.try_into()?);
        let Some(function) = image.function(address)? else {
            continue;
        };
        if function.start != address {
            continue;
        }
        let body = image.instructions(&function)?;
        if [CANCEL, DELAY].iter().all(|name| {
            body.iter().any(|instruction| {
                instruction.code() == Code::Call_rel32_64
                    && instruction.near_branch_target() == found[name].start
            })
        }) {
            callbacks.insert(address, (function, body));
        }
    }
    let callbacks: Vec<_> = callbacks.into_values().collect();
    let [(callback, body)] = &callbacks[..] else {
        return Err("无法定位登录请求的响应回调".into());
    };
    let captures: BTreeSet<_> = body
        .iter()
        .filter(|instruction| {
            instruction.code() == Code::Mov_r64_rm64
                && instruction.op0_register() == Register::RCX
                && instruction.op1_kind() == OpKind::Memory
                && !matches!(
                    instruction.memory_base(),
                    Register::RSP | Register::RBP | Register::RIP
                )
                && instruction.memory_index() == Register::None
        })
        .map(|instruction| instruction.memory_displacement64())
        .collect();
    let [capture] = captures.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法定位登录回调的界面对象".into());
    };
    let initialized = image.instructions(&found[INIT])?;
    let drops: Vec<_> = initialized
        .windows(3)
        .filter(|part| {
            part[0].code() == Code::Lea_r64_m
                && part[0].op0_register() == Register::RCX
                && part[0].memory_index() == Register::None
                && part[1].code() == Code::Call_rel32_64
                && part[2].code() == Code::Mov_rm8_imm8
                && part[2].immediate8() == 0
                && part[2].memory_base() == part[0].memory_base()
                && part[2].memory_displacement64() > part[0].memory_displacement64()
        })
        .collect();
    let [drop] = drops[..] else {
        return Err("无法定位账号信息对象".into());
    };
    let register = drop[0].memory_base();
    let cached = i32::try_from(drop[2].memory_displacement64())?;
    let present = i32::try_from(drop[2].memory_displacement64() - drop[0].memory_displacement64())?;
    let states: Vec<_> = initialized
        .windows(2)
        .filter(|part| {
            part[0].code() == Code::Mov_rm64_imm32
                && part[1].code() == Code::Mov_rm32_imm32
                && part.iter().all(|instruction| {
                    instruction.memory_base() == register
                        && instruction.memory_index() == Register::None
                })
                && part[1].memory_displacement64() == part[0].memory_displacement64() + 8
        })
        .collect();
    let [state] = states[..] else {
        return Err("无法定位账号登录状态".into());
    };
    let receivers: Vec<_> = initialized
        .windows(2)
        .filter(|part| part[0].op1_register() == register)
        .map(|part| part[1].ip())
        .collect();
    let initialized = login::methods(image, &found[INIT])?;
    let menu = login::methods(image, &found[MENU])?;
    let targets: Vec<_> = initialized
        .iter()
        .filter(|(target, sites)| {
            menu.contains_key(target) && sites.iter().any(|site| receivers.contains(site))
        })
        .map(|(target, _)| *target)
        .collect();
    let [notify] = targets[..] else {
        return Err("无法定位登录界面刷新".into());
    };
    step.finish(format!(
        "登录响应回调；RVA 0x{:08X}",
        callback.start - image.base(),
    ));

    let step = progress.activity("准备登录信息补丁");
    let mut code = CodeAssembler::new(64)?;
    let mut back = code.create_label();
    let mut success = code.create_label();
    let frame = 32 + (present as u32 + 1).next_multiple_of(16);
    code.push(rbx)?;
    code.sub(rsp, i32::try_from(frame)?)?;
    let prologue = u8::try_from(code.assemble(callback.start)?.len())?;
    code.mov(rbx, qword_ptr(rcx + i32::try_from(capture)?))?;
    code.test(byte_ptr(rdx), 1)?;
    code.jnz(success)?;
    code.cmp(byte_ptr(rbx + cached), 1)?;
    code.jne(back)?;
    code.call(root)?;
    code.mov(rcx, rax)?;
    code.lea(rdx, ptr(rsp + 32))?;
    code.xor(r8d, r8d)?;
    code.call(found[GET].start)?;
    code.cmp(byte_ptr(rsp + 32 + present), 1)?;
    code.jne(back)?;
    code.lea(rcx, ptr(rsp + 32))?;
    code.call(drop[1].near_branch_target())?;
    code.mov(
        qword_ptr(rbx + i32::try_from(state[0].memory_displacement64())?),
        state[0].immediate32() as i32,
    )?;
    code.mov(
        dword_ptr(rbx + i32::try_from(state[1].memory_displacement64())?),
        state[1].immediate32() as i32,
    )?;
    code.mov(rcx, rbx)?;
    code.add(rsp, i32::try_from(frame)?)?;
    code.pop(rbx)?;
    code.jmp(notify)?;
    code.set_label(&mut back)?;
    code.mov(rcx, rbx)?;
    code.add(rsp, i32::try_from(frame)?)?;
    code.pop(rbx)?;
    code.jmp(found[BACK].start)?;
    code.set_label(&mut success)?;
    code.mov(rcx, rbx)?;
    code.add(rsp, i32::try_from(frame)?)?;
    code.pop(rbx)?;
    code.jmp(found[DELAY].start)?;
    let allocation = u16::try_from(frame / 8)?.to_le_bytes();
    let unwind = [
        1,
        prologue,
        3,
        0,
        prologue,
        1,
        allocation[0],
        allocation[1],
        1,
        0x30,
        0,
        0,
    ];
    let edits = image.replace_function(callback, code.assemble(callback.start)?, &unwind)?;
    step.finish(format!(
        "登录响应回调；RVA 0x{:08X}；读取账号信息 → 恢复登录状态",
        callback.start - image.base(),
    ));
    Ok(edits)
}

pub fn request(image: &Image<'_>, function: &Range<u64>, progress: &Progress) -> Result<Vec<Edit>> {
    let request = image.instructions(function)?;
    let comparisons: Vec<_> = request
        .iter()
        .enumerate()
        .filter(|(_, instruction)| {
            matches!(
                instruction.code(),
                Code::Cmp_EAX_imm32 | Code::Cmp_rm32_imm32
            ) && instruction.immediate32() as i32 == -2017
        })
        .collect();
    let [(index, comparison)] = comparisons[..] else {
        return Err("无法定位登录信息失效判定".into());
    };
    let branch = request
        .get(index + 1)
        .filter(|instruction| instruction.mnemonic() == Mnemonic::Jne)
        .ok_or("无法定位登录信息清理分支")?;
    let result = if comparison.op0_kind() == OpKind::Memory {
        comparison
    } else {
        request[..index]
            .iter()
            .rfind(|instruction| {
                instruction.code() == Code::Mov_r32_rm32
                    && instruction.op0_register() == comparison.op0_register()
                    && instruction.op1_kind() == OpKind::Memory
                    && !instruction.is_ip_rel_memory_operand()
            })
            .ok_or("无法定位登录请求错误码")?
    };
    let continuation = request
        .iter()
        .find(|instruction| {
            instruction.ip() > result.ip()
                && instruction.mnemonic() == Mnemonic::Je
                && instruction.near_branch_target() > instruction.ip()
        })
        .ok_or("无法定位登录结果判定范围")?
        .near_branch_target();
    let step = progress.activity("准备登录信息补丁");
    let mut code = CodeAssembler::new(64)?;
    let mut value = *result;
    value.set_ip(0);
    value.set_code(Code::Cmp_rm32_imm32);
    value.set_op0_kind(OpKind::Memory);
    value.set_op1_kind(OpKind::Immediate32);
    value.set_immediate32(SERVER_BUSY as u32);
    code.add_instruction(value)?;
    code.je(branch.near_branch_target())?;
    value.set_code(Code::Cmp_rm32_imm8);
    value.set_op1_kind(OpKind::Immediate8to32);
    value.set_immediate8(0);
    value.set_memory_displacement64(value.memory_displacement64().wrapping_sub(4));
    code.add_instruction(value)?;
    code.jne(branch.near_branch_target())?;
    code.jmp(if result.ip() == comparison.ip() {
        continuation
    } else {
        branch.next_ip()
    })?;
    let bytes = code.assemble(result.ip())?;
    if result.ip() + bytes.len() as u64 > continuation {
        return Err("登录结果判定的指令空间不足".into());
    }
    let offset = image.offset(result.ip())?;
    let edits = vec![Edit {
        range: offset..offset + bytes.len(),
        bytes,
    }];
    step.finish(format!(
        "RVA 0x{:08X}；读取错误码和错误类型 → 原清理分支",
        result.ip() - image.base(),
    ));

    Ok(edits)
}

pub fn macho(image: &Image<'_>, found: &Functions) -> Result<Vec<Edit>> {
    let back = image.instructions(&found.back)?;
    let drops: Vec<_> = back
        .windows(3)
        .filter(|part| {
            part[0].code() == Code::Lea_r64_m
                && part[0].op0_register() == Register::RDI
                && !matches!(
                    part[0].memory_base(),
                    Register::RBP | Register::RSP | Register::RIP | Register::None
                )
                && part[1].code() == Code::Call_rel32_64
                && part[2].code() == Code::Mov_rm8_imm8
                && part[2].immediate8() == 0
                && part[2].memory_base() == part[0].memory_base()
                && part[2].memory_displacement64() > part[0].memory_displacement64()
        })
        .collect();
    let [drop] = drops[..] else {
        return Err("无法定位账号信息对象".into());
    };
    let cached = i32::try_from(drop[2].memory_displacement64())?;
    let present = i32::try_from(drop[2].memory_displacement64() - drop[0].memory_displacement64())?;
    let initialized = image.instructions(&found.init)?;
    let states: Vec<_> = initialized
        .windows(2)
        .filter(|part| {
            part[0].code() == Code::Mov_rm64_imm32
                && part[1].code() == Code::Mov_rm32_imm32
                && !matches!(
                    part[0].memory_base(),
                    Register::RBP | Register::RSP | Register::RIP | Register::None
                )
                && part[0].memory_base() == part[1].memory_base()
                && part[1].memory_displacement64() == part[0].memory_displacement64() + 8
        })
        .collect();
    let [state] = states[..] else {
        return Err("无法定位账号登录状态".into());
    };
    let body = image.instructions(&found.callback)?;
    let captures: BTreeSet<_> = body
        .iter()
        .filter(|instruction| {
            instruction.code() == Code::Mov_r64_rm64
                && instruction.op0_register() == Register::RDI
                && instruction.op1_kind() == OpKind::Memory
                && instruction.memory_index() == Register::None
                && !matches!(
                    instruction.memory_base(),
                    Register::RSP | Register::RBP | Register::RIP | Register::None
                )
        })
        .map(|instruction| instruction.memory_displacement64())
        .collect();
    let [capture] = captures.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法定位登录回调的界面对象".into());
    };
    let request = image.instructions(&found.request)?;
    let clears: Vec<_> = request
        .windows(3)
        .filter(|part| {
            part[0].code() == Code::Call_rel32_64
                && matches!(part[1].code(), Code::Mov_r64_rm64 | Code::Mov_rm64_r64)
                && part[1].op0_register() == Register::RDI
                && part[1].op1_register() == Register::RAX
                && part[2].code() == Code::Call_rel32_64
                && part[2].near_branch_target() == found.clear
        })
        .collect();
    let [clear] = clears[..] else {
        return Err("无法定位登录信息清理调用".into());
    };
    let root = clear[0].near_branch_target();
    let comparisons: Vec<_> = request
        .iter()
        .enumerate()
        .filter(|(_, instruction)| {
            matches!(
                instruction.code(),
                Code::Cmp_EAX_imm32 | Code::Cmp_rm32_imm32
            ) && instruction.immediate32() as i32 == -2017
        })
        .collect();
    let [(index, comparison)] = comparisons[..] else {
        return Err("无法定位登录信息失效判定".into());
    };
    let result = if comparison.op0_kind() == OpKind::Memory {
        comparison
    } else {
        request[..index]
            .iter()
            .rfind(|instruction| {
                instruction.code() == Code::Mov_r32_rm32
                    && instruction.op0_register() == comparison.op0_register()
                    && instruction.op1_kind() == OpKind::Memory
            })
            .ok_or("无法定位登录请求错误码")?
    };
    let saved = i32::try_from(u32::try_from(present + 1)?.next_multiple_of(16))?;
    let frame = saved + 16;
    let mut code = CodeAssembler::new(64)?;
    let mut back = code.create_label();
    let mut success = code.create_label();
    code.push(rbp)?;
    code.mov(rbp, rsp)?;
    code.sub(rsp, frame)?;
    code.mov(rax, qword_ptr(rdi + i32::try_from(capture)?))?;
    code.mov(qword_ptr(rsp + saved), rax)?;
    code.test(byte_ptr(rsi), 1)?;
    code.jnz(success)?;
    code.cmp(byte_ptr(rax + cached), 1)?;
    code.jne(back)?;
    code.call(root)?;
    code.mov(rsi, rax)?;
    code.lea(rdi, ptr(rsp))?;
    code.xor(edx, edx)?;
    code.call(found.get)?;
    code.cmp(byte_ptr(rsp + present), 1)?;
    code.jne(back)?;
    code.lea(rdi, ptr(rsp))?;
    code.call(drop[1].near_branch_target())?;
    code.mov(rdi, qword_ptr(rsp + saved))?;
    code.mov(
        qword_ptr(rdi + i32::try_from(state[0].memory_displacement64())?),
        state[0].immediate32() as i32,
    )?;
    code.mov(
        dword_ptr(rdi + i32::try_from(state[1].memory_displacement64())?),
        state[1].immediate32() as i32,
    )?;
    code.leave()?;
    code.jmp(found.notify)?;
    code.set_label(&mut back)?;
    code.mov(rdi, qword_ptr(rsp + saved))?;
    code.leave()?;
    code.jmp(found.back.start)?;
    code.set_label(&mut success)?;
    code.mov(rdi, qword_ptr(rsp + saved))?;
    code.leave()?;
    code.jmp(found.delay)?;
    let helper = found.callback.start + code.assemble(found.callback.start)?.len() as u64;
    let mut finish = code.create_label();
    code.push(rbp)?;
    code.mov(rbp, rsp)?;
    code.cmp(dword_ptr(rdi), 0)?;
    code.jne(finish)?;
    code.cmp(dword_ptr(rdi + 4), SERVER_BUSY)?;
    code.je(finish)?;
    code.call(root)?;
    code.mov(rdi, rax)?;
    code.call(found.clear)?;
    code.set_label(&mut finish)?;
    code.pop(rbp)?;
    code.ret()?;
    let mut edits = image.replace_function(
        &found.callback,
        code.assemble(found.callback.start)?,
        &0x0100_0000_u32.to_le_bytes(),
    )?;

    let mut code = CodeAssembler::new(64)?;
    let mut source = *result;
    source.set_ip(0);
    source.set_code(Code::Lea_r64_m);
    source.set_op0_kind(OpKind::Register);
    source.set_op0_register(Register::RDI);
    source.set_op1_kind(OpKind::Memory);
    source.set_memory_displacement64(source.memory_displacement64().wrapping_sub(4));
    code.add_instruction(source)?;
    let mut bytes = code.assemble(comparison.ip())?;
    let size = usize::try_from(clear[2].ip() - comparison.ip())?;
    if bytes.len() > size {
        return Err("登录结果判定的指令空间不足".into());
    }
    bytes.resize(size, 0x90);
    let mut code = CodeAssembler::new(64)?;
    code.call(helper)?;
    bytes.extend(code.assemble(clear[2].ip())?);
    let offset = image.offset(comparison.ip())?;
    edits.push(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    });
    Ok(edits)
}
