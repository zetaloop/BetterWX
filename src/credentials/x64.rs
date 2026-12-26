use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Code, Memory, Mnemonic, Record, Register as R},
};

use super::{AUTO, BACK, CANCEL, CLEAR, DELAY, Functions, GET, INIT, MENU, SERVER_BUSY};
use crate::{
    Result,
    feature::Edit,
    image::{
        Image,
        x64::{self, Op, instructions},
    },
    login,
    progress::Progress,
};

fn object(mem: Memory) -> bool {
    !matches!(mem.base, R::RBP | R::RSP | R::RIP | R::INVALID) && mem.index == R::INVALID
}

fn capture(body: &[Record], receiver: R) -> Result<i64> {
    let offsets = body
        .iter()
        .filter_map(|op| {
            let inst = op.instruction();
            let mem = op.memory()?;
            (inst.code() == Code::MOV_GPR64_RM64
                && inst.register(0) == Some(receiver)
                && object(mem))
            .then_some(mem.displacement)
        })
        .collect::<BTreeSet<_>>();
    let [offset] = offsets.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法定位登录回调的界面对象".into());
    };
    Ok(offset)
}

fn account(body: &[Record], receiver: R) -> Result<(R, i64, i64, u64)> {
    let drops = body
        .array_windows()
        .filter_map(|[address, call, reset]| {
            let base = address.memory()?;
            let flag = reset.memory()?;
            (address.instruction().mnemonic() == Mnemonic::LEA
                && address.instruction().register(0) == Some(receiver)
                && object(base)
                && reset.instruction().code() == Code::MOV_RM8_IMMB
                && reset.instruction().immediate(1) == Some(0)
                && flag.base == base.base
                && flag.displacement > base.displacement)
                .then_some((
                    base.base,
                    flag.displacement,
                    flag.displacement - base.displacement,
                    call.call_target()?,
                ))
        })
        .collect::<Vec<_>>();
    let [account] = drops[..] else {
        return Err("无法定位账号信息对象".into());
    };
    Ok(account)
}

fn state(body: &[Record], base: Option<R>) -> Result<(i64, u64, u64)> {
    let states = body
        .array_windows()
        .filter_map(|[a, b]| {
            let left = a.memory()?;
            let right = b.memory()?;
            (a.instruction().code() == Code::MOV_RM64_IMM32
                && b.instruction().code() == Code::MOV_RM32_IMM32
                && object(left)
                && base.is_none_or(|r| r == left.base)
                && left.base == right.base
                && right.index == R::INVALID
                && right.displacement == left.displacement + 8)
                .then_some((
                    left.displacement,
                    a.instruction().immediate(1)?,
                    b.instruction().immediate(1)?,
                ))
        })
        .collect::<Vec<_>>();
    let [state] = states[..] else {
        return Err("无法定位账号登录状态".into());
    };
    Ok(state)
}

fn cleanup(body: &[Record], receiver: R, clear: u64) -> Result<(u64, u64)> {
    let calls = body
        .array_windows()
        .filter_map(|[root, pass, call]| {
            (pass.instruction().mnemonic() == Mnemonic::MOV
                && pass
                    .instruction()
                    .operands()
                    .eq([receiver.into(), R::RAX.into()])
                && call.call_target() == Some(clear))
            .then_some((root.call_target()?, call.ip()))
        })
        .collect::<Vec<_>>();
    let [call] = calls[..] else {
        return Err("无法定位登录信息清理调用".into());
    };
    Ok(call)
}

fn failure(request: &[Record]) -> Result<(usize, &Record, Memory)> {
    let mut checks = request.iter().enumerate().filter(|(_, op)| {
        let inst = op.instruction();
        matches!(inst.code(), Code::CMP_EAX_IMM32 | Code::CMP_RM32_IMM32)
            && inst.immediate(1).is_some_and(|n| n as i32 == -2017)
    });
    let (Some((index, test)), None) = (checks.next(), checks.next()) else {
        return Err("无法定位登录信息失效判定".into());
    };
    let source = if test.memory().is_some() {
        test
    } else {
        request[..index]
            .iter()
            .rfind(|op| {
                let inst = op.instruction();
                inst.code() == Code::MOV_GPR32_RM32
                    && inst.register(0) == test.instruction().register(0)
                    && inst.ip_relative_memory_address().is_none()
                    && op.memory().is_some()
            })
            .ok_or("无法定位登录请求错误码")?
    };
    Ok((
        index,
        source,
        source.memory().ok_or("无法定位登录请求错误码")?,
    ))
}

pub fn pe(
    image: &Image<'_>,
    found: &BTreeMap<&str, Range<u64>>,
    worker: &Range<u64>,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let step = progress.activity("定位登录信息");
    let (root, _) = cleanup(&instructions(image, worker)?, R::RCX, found[CLEAR].start)?;
    let mut callbacks = BTreeMap::new();
    for inst in x64::decoder(image, &found[AUTO])?.flatten() {
        if inst.mnemonic() != Mnemonic::LEA {
            continue;
        }
        let Some(slot) = inst.ip_relative_memory_address() else {
            continue;
        };
        let Ok(bytes) = image.data(slot + 16, 8) else {
            continue;
        };
        let address = u64::from_le_bytes(bytes.try_into()?);
        let Some(function) = image.function(address)? else {
            continue;
        };
        if function.start != address {
            continue;
        }
        let sites = image.calls(&function)?;
        if [CANCEL, DELAY]
            .iter()
            .all(|k| sites.iter().any(|&(_, target)| target == found[k].start))
        {
            callbacks.insert(address, function);
        }
    }
    let callbacks = callbacks.into_values().collect::<Vec<_>>();
    let [callback] = &callbacks[..] else {
        return Err("无法定位登录请求的响应回调".into());
    };
    let capture = capture(&instructions(image, callback)?, R::RCX)?;
    let initialized = instructions(image, &found[INIT])?;
    let (register, cached, present, drop) = account(&initialized, R::RCX)?;
    let (slot, initial, last) = state(&initialized, Some(register))?;
    let receivers: Vec<_> = initialized
        .array_windows()
        .filter_map(|[load, call]| {
            (load.instruction().register(1) == Some(register)).then_some(call.ip())
        })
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
    let mut code = Block::new(Bits64);
    let frame = 32 + u32::try_from(present + 1)?.next_multiple_of(16);
    x86!(code; push rbx; sub rsp, {frame};);
    let prologue = code.here();
    x86!(code;
        mov rbx, [rcx + {capture}];
        test byte [rdx], 1;
        jnz @success;
        cmp byte [rbx + {cached}], 1;
        jnz @back;
        call @{root};
        mov rcx, rax;
        lea rdx, [rsp + 32];
        xor r8d, r8d;
        call @{found[GET].start};
        cmp byte [rsp + {32 + present}], 1;
        jnz @back;
        lea rcx, [rsp + 32];
        call @{drop};
        mov qword [rbx + {slot}], {initial};
        mov dword [rbx + {slot + 8}], {last};
        mov rcx, rbx;
        add rsp, {frame};
        pop rbx;
        jmp @{notify};
        @back: mov rcx, rbx;
        add rsp, {frame};
        pop rbx;
        jmp @{found[BACK].start};
        @success: mov rcx, rbx;
        add rsp, {frame};
        pop rbx;
        jmp @{found[DELAY].start};
    );
    let (bytes, layout) = code.encode(callback.start)?;
    let prologue = u8::try_from(
        layout
            .label_offset(prologue)
            .ok_or("找不到登录响应回调序言")?,
    )?;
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
    let edits = image.replace_function(callback, bytes, &unwind)?;
    step.finish(format!(
        "登录响应回调；RVA 0x{:08X}；读取账号信息 → 恢复登录状态",
        callback.start - image.base(),
    ));
    Ok(edits)
}

pub fn request(image: &Image<'_>, function: &Range<u64>, progress: &Progress) -> Result<Vec<Edit>> {
    let request = instructions(image, function)?;
    let (index, result, mut error) = failure(&request)?;
    let branch = request
        .get(index + 1)
        .filter(|op| op.instruction().mnemonic() == Mnemonic::JNZ)
        .ok_or("无法定位登录信息清理分支")?;
    let clear = branch
        .instruction()
        .near_branch_target()
        .ok_or("无法定位登录信息清理分支")?;
    let continuation = request
        .iter()
        .find_map(|op| {
            let inst = op.instruction();
            let target = inst.near_branch_target()?;
            (op.ip() > result.ip() && inst.mnemonic() == Mnemonic::JZ && target > op.ip())
                .then_some(target)
        })
        .ok_or("无法定位登录结果判定范围")?;
    let step = progress.activity("准备登录信息补丁");
    let next = if result.ip() == request[index].ip() {
        continuation
    } else {
        branch.end()
    };
    let mut code = Block::new(Bits64);
    x86!(code; cmp {error}, {SERVER_BUSY}; jz @{clear};);
    error.displacement -= 4;
    x86!(code; cmp {error}, 0; jnz @{clear}; jmp @{next};);
    let bytes = code.encode(result.ip())?.0;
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
    let (_, cached, present, drop) = account(&instructions(image, &found.back)?, R::RDI)?;
    let (slot, initial, last) = state(&instructions(image, &found.init)?, None)?;
    let capture = capture(&instructions(image, &found.callback)?, R::RDI)?;
    let request = instructions(image, &found.request)?;
    let (root, clear) = cleanup(&request, R::RDI, found.clear)?;
    let (index, _, mut source) = failure(&request)?;
    let comparison = request[index].ip();
    let saved = u32::try_from(present + 1)?.next_multiple_of(16);
    let frame = saved + 16;
    let mut code = Block::new(Bits64);
    x86!(code;
        push rbp;
        mov rbp, rsp;
        sub rsp, {frame};
        mov rax, [rdi + {capture}];
        mov [rsp + {saved}], rax;
        test byte [rsi], 1;
        jnz @success;
        cmp byte [rax + {cached}], 1;
        jnz @back;
        call @{root};
        mov rsi, rax;
        lea rdi, [rsp];
        xor edx, edx;
        call @{found.get};
        cmp byte [rsp + {present}], 1;
        jnz @back;
        lea rdi, [rsp];
        call @{drop};
        mov rdi, [rsp + {saved}];
        mov qword [rdi + {slot}], {initial};
        mov dword [rdi + {slot + 8}], {last};
        leave;
        jmp @{found.notify};
        @back: mov rdi, [rsp + {saved}];
        leave;
        jmp @{found.back.start};
        @success: mov rdi, [rsp + {saved}];
        leave;
        jmp @{found.delay};
    );
    let helper = code.here();
    x86!(code;
        push rbp;
        mov rbp, rsp;
        cmp dword [rdi], 0;
        jnz @finish;
        cmp dword [rdi + 4], {SERVER_BUSY};
        jz @finish;
        call @{root};
        mov rdi, rax;
        call @{found.clear};
        @finish: pop rbp;
        ret;
    );
    let (bytes, layout) = code.encode(found.callback.start)?;
    let helper = layout.label_ip(helper).ok_or("找不到登录结果判定入口")?;
    let mut edits =
        image.replace_function(&found.callback, bytes, &0x0100_0000_u32.to_le_bytes())?;
    source.displacement -= 4;
    source.size = 0;
    let mut code = Block::new(Bits64);
    x86!(code; lea rdi, {source};);
    let mut bytes = code.encode(comparison)?.0;
    let size = usize::try_from(clear - comparison)?;
    if bytes.len() > size {
        return Err("登录结果判定的指令空间不足".into());
    }
    bytes.resize(size, 0x90);
    let mut call = Block::new(Bits64);
    call.call(helper).encode_into(clear, &mut bytes)?;
    let offset = image.offset(comparison)?;
    edits.push(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    });
    Ok(edits)
}
