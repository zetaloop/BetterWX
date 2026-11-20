use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use iced_x86::{
    BlockEncoder, BlockEncoderOptions, Code, Instruction, InstructionBlock, InstructionInfoFactory,
    Mnemonic, OpAccess, OpKind, Register,
    code_asm::{
        AsmMemoryOperand, CodeAssembler, al, byte_ptr, dword_ptr, eax, ebx, ecx, edx, esi, ptr,
        qword_ptr, r8b, r8d, r9, r9d, r15, rax, rbp, rcx, rdi, rdx, rsi, rsp,
    },
};

use super::super::{
    ADD, Message, PREFIX, REFRESH, REVOKE, SESSION, SORT, SUMMARY, TIME, UNREAD, VIEW, unique,
};
use super::{Slot, call_patch, calls, patch, register, wrapper};
use crate::{
    Result,
    feature::Edit,
    image::{Image, References, Symbols, argument, functions, literal},
    progress::{Progress, Step},
};

struct Frame {
    saved: Vec<Register>,
    stack: i64,
}

impl Frame {
    fn read(body: &[Instruction]) -> Result<Self> {
        if body[0].code() != Code::Push_r64
            || body[0].op0_register() != Register::RBP
            || body[1].mnemonic() != Mnemonic::Mov
            || body[1].op0_register() != Register::RBP
            || body[1].op1_register() != Register::RSP
        {
            return Err("无法识别消息处理的栈帧".into());
        }
        let saved: Vec<_> = body[2..]
            .iter()
            .take_while(|instruction| instruction.code() == Code::Push_r64)
            .map(Instruction::op0_register)
            .collect();
        let allocation = &body[2 + saved.len()];
        if allocation.mnemonic() != Mnemonic::Sub
            || allocation.op0_register() != Register::RSP
            || !saved.contains(&Register::RBX)
            || !saved.contains(&Register::R15)
        {
            return Err("无法识别消息处理的寄存器保存位置".into());
        }
        let stack = saved.len() as i64 * 8 + allocation.immediate(1) as i64;
        Ok(Self { saved, stack })
    }

    fn enter(&self, code: &mut CodeAssembler) -> Result<()> {
        code.push(rbp)?;
        code.mov(rbp, rsp)?;
        for &saved in &self.saved {
            code.push(register(saved)?)?;
        }
        if !self.saved.len().is_multiple_of(2) {
            code.sub(rsp, 8)?;
        }
        code.mov(r15, qword_ptr(rbp))?;
        Ok(())
    }

    fn leave(&self, code: &mut CodeAssembler) -> Result<()> {
        if !self.saved.len().is_multiple_of(2) {
            code.add(rsp, 8)?;
        }
        for &saved in self.saved.iter().rev() {
            code.pop(register(saved)?)?;
        }
        code.pop(rbp)?;
        code.ret()?;
        Ok(())
    }

    fn parent(&self, slot: Slot) -> Result<AsmMemoryOperand> {
        let offset = match slot.base {
            Register::RBP => slot.offset,
            Register::RSP => slot.offset - self.stack,
            _ => return Err("消息对象不在原栈帧中".into()),
        };
        Ok(ptr(r15 + offset))
    }

    fn lift(&self, body: &[Instruction], address: u64) -> Result<Vec<u8>> {
        let mut body = body.to_vec();
        for instruction in &mut body {
            if instruction.op_kinds().any(|kind| kind == OpKind::Memory)
                && matches!(instruction.memory_base(), Register::RBP | Register::RSP)
            {
                let slot = Slot::from(instruction)?;
                instruction.set_memory_base(Register::R15);
                instruction.set_memory_displacement64(
                    (slot.offset
                        - if slot.base == Register::RSP {
                            self.stack
                        } else {
                            0
                        }) as u64,
                );
            }
        }
        Ok(BlockEncoder::encode(
            64,
            InstructionBlock::new(&body, address),
            BlockEncoderOptions::NONE,
        )?
        .code_buffer)
    }
}

pub fn prepare(
    image: &Image<'_>,
    found: &BTreeMap<&str, Range<u64>>,
    symbols: &Symbols,
    references: &References,
    deletion: u64,
    insert: u64,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let step = progress.activity("定位消息处理");
    let root = image.instructions(&found[REVOKE])?;
    let frame = Frame::read(&root)?;
    let delete_sites: Vec<_> = root
        .iter()
        .enumerate()
        .filter(|(_, instruction)| {
            instruction.code() == Code::Call_rel32_64
                && instruction.near_branch_target() == deletion
        })
        .map(|(index, _)| index)
        .collect();
    let mut originals = Vec::new();
    let mut managers = Vec::new();
    let mut ordinary = Vec::new();
    for &index in &delete_sites {
        let manager = argument(&root, index, Register::RDI)?;
        let original = argument(&root, index, Register::RSI)?;
        if manager.op1_kind() != OpKind::Memory || original.mnemonic() != Mnemonic::Lea {
            return Err("无法识别撤回删除参数".into());
        }
        managers.push(Slot::from(&manager)?);
        originals.push(Slot::from(&original)?);
        let flag = argument(&root, index, Register::EDX)?;
        if flag.mnemonic() == Mnemonic::Xor && flag.op1_register() == Register::EDX {
            ordinary.push(index);
        }
    }
    managers.dedup();
    originals.dedup();
    let manager = unique(managers, "撤回消息管理器位置")?;
    let original = unique(originals, "撤回原消息位置")?;
    let ordinary = unique(ordinary, "普通消息删除分支")?;
    let (added, tip, result, storage) = root
        .iter()
        .enumerate()
        .skip(ordinary + 1)
        .find_map(|(index, instruction)| {
            if instruction.code() != Code::Call_rel32_64 {
                return None;
            }
            let tip = argument(&root, index, Register::RDX).ok()?;
            let result = argument(&root, index, Register::RDI).ok()?;
            let storage = argument(&root, index, Register::RSI).ok()?;
            if tip.mnemonic() != Mnemonic::Lea
                || result.mnemonic() != Mnemonic::Lea
                || storage.op1_kind() != OpKind::Memory
            {
                return None;
            }
            Some((
                index,
                Slot::from(&tip).ok()?,
                Slot::from(&result).ok()?,
                Slot::from(&storage).ok()?,
            ))
        })
        .ok_or("找不到撤回提示入库调用")?;
    let success = root
        .iter()
        .enumerate()
        .skip(added + 1)
        .find(|(_, instruction)| {
            matches!(
                instruction.code(),
                Code::Cmp_rm32_imm8 | Code::Cmp_rm32_imm32
            ) && instruction.memory_base() == tip.base
                && instruction.immediate(1) == 0
        })
        .map(|(index, _)| index)
        .ok_or("找不到提示入库结果判断")?;
    let local = Slot::from(&root[success])?.offset - tip.offset;
    let unread = image.instructions(&found[UNREAD])?;
    let session = unique(
        unread
            .iter()
            .enumerate()
            .filter(|(_, instruction)| {
                instruction.code() == Code::Call_rel32_64
                    && instruction.near_branch_target() == found[SESSION].start
            })
            .map(|(index, _)| index)
            .collect(),
        "撤回会话更新调用",
    )?;
    let server = argument(&unread, session, Register::RCX)?.memory_displacement64() as i64;
    let message = Message { local, server };
    let own = sender(image, &image.instructions(&found[SORT])?)?;
    step.finish(format!(
        "{REVOKE}；RVA 0x{:08X}\n发送者判定；RVA 0x{:08X}",
        found[REVOKE].start - image.base(),
        own - image.base()
    ));

    let step = progress.activity("准备消息保留");
    let added_target = root[added].near_branch_target();
    let added_function = image.function(added_target)?.ok_or("找不到提示入库函数")?;
    let bridge = wrapper(
        image,
        &image.instructions(&added_function)?,
        found[ADD].start,
    )?;
    if !references
        .get(bridge)
        .ok_or("找不到入库包装函数的引用")?
        .eq([&added_function])
    {
        return Err("入库包装函数还有其他引用".into());
    }
    let bridge = image.function(bridge)?.ok_or("找不到入库包装函数范围")?;
    let mut code = CodeAssembler::new(64)?;
    code.push(rbp)?;
    code.mov(rbp, rsp)?;
    code.push(rdi)?;
    code.push(rax)?;
    code.mov(rax, rdx)?;
    code.mov(rdx, rcx)?;
    code.mov(rcx, rax)?;
    code.xor(r8d, r8d)?;
    code.cmp(dword_ptr(rdx + local), 0)?;
    code.sete(r8b)?;
    code.mov(r9d, 1)?;
    code.call(found[ADD].start)?;
    code.add(rsp, 8)?;
    code.pop(rax)?;
    code.pop(rbp)?;
    code.ret()?;
    let mut edits = image.replace_function(
        &bridge,
        code.assemble(bridge.start)?,
        &0x0100_0000_u32.to_le_bytes(),
    )?;

    let first_call = calls(&root).next().ok_or("撤回函数缺少调用")?.ip();
    let output = unique(
        root.iter()
            .filter(|instruction| {
                instruction.ip() < first_call
                    && instruction.code() == Code::Mov_rm64_r64
                    && instruction.op1_register() == Register::RDI
                    && (instruction.op0_kind() == OpKind::Memory
                        || frame.saved.contains(&instruction.op0_register()))
            })
            .collect(),
        "撤回输出位置",
    )?;
    let (flag_base, flag, cleanup) = unique(
        root[added..]
            .windows(2)
            .filter(|window| {
                matches!(window[0].code(), Code::Mov_rm8_imm8 | Code::Mov_rm8_r8)
                    && window[1].mnemonic() == Mnemonic::Lea
                    && window[1].op0_register() == Register::RDI
                    && Slot::from(&window[1]).is_ok_and(|slot| slot == tip)
            })
            .map(|window| {
                (
                    window[0].memory_base(),
                    window[0].memory_displacement64() as i64,
                    window[1].ip(),
                )
            })
            .collect(),
        "撤回提示结果清理",
    )?;
    let branch = root[success + 1];
    if branch.mnemonic() != Mnemonic::Je {
        return Err("无法识别提示入库失败分支".into());
    }
    let start = branch.near_branch_target();
    let end = root
        .iter()
        .find(|instruction| {
            instruction.ip() > start
                && instruction.mnemonic() == Mnemonic::Jmp
                && instruction.op0_kind() == OpKind::NearBranch64
                && instruction.near_branch_target() < start
        })
        .ok_or("找不到提示入库失败处理结束位置")?
        .next_ip();
    let host = start..end;
    let prefix = end - PREFIX.len() as u64;
    let mut code = CodeAssembler::new(64)?;
    let output = if output.op0_kind() == OpKind::Memory {
        code.mov(rax, qword_ptr(Slot::from(output)?.memory()?))?;
        rax
    } else if output.op0_register() == flag_base {
        register(flag_base)?
    } else {
        return Err("撤回结果的写入对象与输出参数不符".into());
    };
    code.mov(byte_ptr(output), 0)?;
    code.mov(byte_ptr(output + flag), 0)?;
    code.jmp(cleanup)?;
    let mut bytes = code.assemble(start)?;
    let keep = start + bytes.len() as u64;
    let mut code = CodeAssembler::new(64)?;
    let mut preserve = code.create_label();
    let mut done = code.create_label();
    frame.enter(&mut code)?;
    code.mov(ebx, edx)?;
    code.lea(rdi, frame.parent(original)?)?;
    code.call(own)?;
    code.test(al, al)?;
    code.je(preserve)?;
    code.mov(rdi, qword_ptr(frame.parent(manager)?))?;
    code.lea(rsi, frame.parent(original)?)?;
    code.mov(edx, ebx)?;
    code.call(deletion)?;
    code.jmp(done)?;
    code.set_label(&mut preserve)?;
    code.test(ebx, ebx)?;
    code.jne(done)?;
    code.mov(dword_ptr(frame.parent(tip.add(local))?), 0)?;
    code.inc(qword_ptr(frame.parent(tip.add(server))?))?;
    code.set_label(&mut done)?;
    frame.leave(&mut code)?;
    bytes.extend(code.assemble(keep)?);
    for &index in &delete_sites {
        edits.push(call_patch(image, &root[index], keep)?);
    }

    let serializers = functions(TIME.trim_end_matches('\0'), symbols, references);
    let serializer = unique(
        calls(&root)
            .map(Instruction::near_branch_target)
            .filter(|target| serializers.contains_key(target))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "撤回提示序列化函数",
    )?;
    let serialized = root
        .iter()
        .rposition(|instruction| {
            instruction.code() == Code::Call_rel32_64
                && instruction.near_branch_target() == serializer
        })
        .ok_or("找不到提示序列化调用")?;
    let nil = unique(
        root.iter()
            .enumerate()
            .take(ordinary)
            .filter(|(_, instruction)| {
                instruction.mnemonic() == Mnemonic::Jmp
                    && instruction.op0_kind() == OpKind::NearBranch64
                    && instruction.ip() < root[serialized].ip()
                    && instruction.near_branch_target() > root[serialized].ip()
                    && instruction.near_branch_target() < root[ordinary].ip()
            })
            .map(|(index, _)| index)
            .collect(),
        "图片组信息汇合位置",
    )?;
    let continuation = root[nil].near_branch_target();
    let guard = unique(
        root.iter()
            .enumerate()
            .filter(|(_, instruction)| {
                instruction.mnemonic() == Mnemonic::Je
                    && instruction.near_branch_target() == root[nil - 2].ip()
            })
            .map(|(index, _)| index)
            .collect(),
        "图片组信息继承条件",
    )?;
    let group = root[guard - 2];
    if group.code() != Code::Mov_r64_rm64
        || group.op1_kind() != OpKind::Memory
        || root[guard - 1].mnemonic() != Mnemonic::Test
        || root[guard - 1].op0_register() != group.op0_register()
        || root[guard - 3].code() != Code::Call_rel32_64
    {
        return Err("无法识别图片组信息读取".into());
    }
    let group_slot = Slot::from(&group)?;
    let group_helper = start + bytes.len() as u64;
    let mut code = CodeAssembler::new(64)?;
    let mut absent = code.create_label();
    let mut done = code.create_label();
    frame.enter(&mut code)?;
    code.call(root[guard - 3].near_branch_target())?;
    code.mov(rax, qword_ptr(frame.parent(group_slot)?))?;
    code.test(rax, rax)?;
    code.je(done)?;
    code.lea(rdi, frame.parent(original)?)?;
    code.call(own)?;
    code.test(al, al)?;
    code.je(absent)?;
    code.mov(rax, qword_ptr(frame.parent(group_slot)?))?;
    code.jmp(done)?;
    code.set_label(&mut absent)?;
    code.xor(eax, eax)?;
    code.set_label(&mut done)?;
    frame.leave(&mut code)?;
    bytes.extend(code.assemble(group_helper)?);
    edits.push(call_patch(image, &root[guard - 3], group_helper)?);
    let mut code = CodeAssembler::new(64)?;
    code.mov(register(group.op0_register())?, rax)?;
    edits.push(patch(image, group.ip()..group.next_ip(), &mut code)?);

    let flag = argument(&unread, session, Register::R9D)?;
    let mut code = CodeAssembler::new(64)?;
    code.push(1)?;
    code.pop(r9)?;
    edits.push(patch(image, flag.ip()..flag.next_ip(), &mut code)?);
    edits.extend(summary(
        image,
        &found[SUMMARY],
        &message,
        found[UNREAD].start,
        found[REFRESH].start,
    )?);
    step.finish(format!("发送者判定：AL ≠ 0 → call 0x{:08X}；AL = 0 → 保留原消息\n提示字段：localId [+{local:#x}] → 0；svrId [+{server:#x}] += 1\n{ADD}：新增记录参数 = (localId == 0)\n{UNREAD}：保留未读计数参数 → 1\n{SUMMARY}：call {REFRESH}", deletion - image.base()));

    let step = progress.activity("准备撤回提示文案");
    let source = argument(&root, serialized, Register::RSI)?;
    let serialized_output = argument(&root, serialized, Register::RDI)?;
    if source.op1_kind() != OpKind::Memory || serialized_output.mnemonic() != Mnemonic::Lea {
        return Err("无法识别撤回提示序列化参数".into());
    }
    let source = Slot::from(&source)?;
    let serialized_output = Slot::from(&serialized_output)?;
    if serialized_output != result {
        return Err("无法识别提示序列化的临时结果位置".into());
    }
    let setter: Vec<_> = root[serialized + 1..]
        .iter()
        .take_while(|instruction| instruction.ip() < continuation)
        .copied()
        .collect();
    let parser = parser(image, &root[..serialized], tip)?;
    let body = image.instructions(&serializers[&serializer])?;
    let field = unique(
        body.iter()
            .filter(|instruction| {
                instruction.code() == Code::Lea_r64_m
                    && instruction.op0_register() == Register::RSI
                    && !instruction.is_ip_rel_memory_operand()
                    && !matches!(instruction.memory_base(), Register::RBP | Register::RSP)
                    && body.iter().any(|load| {
                        load.code() == Code::Mov_r64_rm64
                            && load.op0_register() == Register::RSI
                            && load.memory_base() == instruction.memory_base()
                            && load.memory_displacement64()
                                == instruction.memory_displacement64() + 15
                    })
            })
            .map(|instruction| instruction.memory_displacement64() as i64 - 1)
            .collect(),
        "撤回提示文字字段",
    )?;
    let notice = start + bytes.len() as u64;
    let mut code = CodeAssembler::new(64)?;
    let mut changed = code.create_label();
    frame.enter(&mut code)?;
    code.cmp(dword_ptr(frame.parent(tip.add(local))?), 0)?;
    code.je(changed)?;
    add(&mut code, &frame, result, storage, tip, added_target)?;
    frame.leave(&mut code)?;
    code.set_label(&mut changed)?;
    code.mov(rdi, qword_ptr(frame.parent(source)?))?;
    code.add(rdi, field as i32)?;
    code.xor(esi, esi)?;
    code.lea(rdx, ptr(Register::RIP) + prefix)?;
    code.mov(ecx, PREFIX.len() as i32)?;
    code.call(insert)?;
    code.mov(rsi, qword_ptr(frame.parent(source)?))?;
    code.lea(rdi, frame.parent(serialized_output)?)?;
    code.call(serializer)?;
    // The returned string is moved into the message before another throwing call.
    let lifted = frame.lift(&setter, notice + code.assemble(notice)?.len() as u64)?;
    code.db(&lifted)?;
    code.lea(rdi, frame.parent(tip)?)?;
    code.call(parser)?;
    add(&mut code, &frame, result, storage, tip, added_target)?;
    frame.leave(&mut code)?;
    bytes.extend(code.assemble(notice)?);
    if start + bytes.len() as u64 > prefix {
        return Err("撤回辅助函数的指令空间不足".into());
    }
    let used = bytes.len();
    bytes.resize((prefix - start) as usize, 0x90);
    bytes.extend(PREFIX.as_bytes());
    edits.push(Edit {
        range: image.offset(start)?..image.offset(start)? + bytes.len(),
        bytes,
    });
    edits.push(call_patch(image, &root[added], notice)?);
    let sites = image.exception_sites(found[REVOKE].start)?;
    for (index, site) in sites.iter().enumerate() {
        if site.range.start < host.start || site.range.end > host.end || site.landing == 0 {
            continue;
        }
        let end = sites
            .get(index + 1)
            .map_or(host.end, |next| next.range.start.min(host.end));
        edits.push(site.clear(found[REVOKE].start, end)?);
    }
    step.finish(format!(
        "RVA 0x{:08X}；{used}/{} 字节；{PREFIX}",
        host.start - image.base(),
        host.end - host.start
    ));
    let step = progress.activity("准备消息显示");
    edits.extend(view(image, &found[VIEW], references, &step)?);
    step.finish(format!(
        "{VIEW}；RVA 0x{:08X}；sortSeq 相等 → 比较 localId",
        found[VIEW].start - image.base()
    ));
    Ok(edits)
}

fn add(
    code: &mut CodeAssembler,
    frame: &Frame,
    result: Slot,
    storage: Slot,
    tip: Slot,
    target: u64,
) -> Result<()> {
    code.lea(rdi, frame.parent(result)?)?;
    code.mov(rsi, qword_ptr(frame.parent(storage)?))?;
    code.lea(rdx, frame.parent(tip)?)?;
    code.call(target)?;
    Ok(())
}

fn sender(image: &Image<'_>, body: &[Instruction]) -> Result<u64> {
    let mut found = BTreeSet::new();
    for entry in calls(body).map(Instruction::near_branch_target) {
        let mut pending = vec![entry];
        let mut seen = BTreeSet::new();
        while let Some(address) = pending.pop() {
            if !seen.insert(address) {
                continue;
            }
            let Some(function) = image.function(address)? else {
                continue;
            };
            let body = image.instructions(&function)?;
            if body.windows(2).any(|window| {
                window[0].code() == Code::Cmp_rm32_imm32
                    && window[0].memory_base() == Register::RDI
                    && window[0].immediate32() == 10000
                    && window[1].mnemonic() == Mnemonic::Je
            }) {
                found.insert(entry);
            }
            if calls(&body).next().is_none() {
                pending.extend(
                    body.iter()
                        .filter(|instruction| {
                            instruction.mnemonic() == Mnemonic::Jmp
                                && instruction.op0_kind() == OpKind::NearBranch64
                                && !function.contains(&instruction.near_branch_target())
                        })
                        .map(Instruction::near_branch_target),
                );
            }
        }
    }
    unique(found.into_iter().collect(), "原生发送者判定")
}

fn parser(image: &Image<'_>, body: &[Instruction], tip: Slot) -> Result<u64> {
    let mut found = BTreeSet::new();
    for (index, call) in body.iter().enumerate() {
        if call.code() != Code::Call_rel32_64 {
            continue;
        }
        let Ok(receiver) = argument(body, index, Register::RDI) else {
            continue;
        };
        if receiver.mnemonic() != Mnemonic::Lea
            || !Slot::from(&receiver).is_ok_and(|slot| slot == tip)
        {
            continue;
        }
        let target = call.near_branch_target();
        let Some(function) = image.function(target)? else {
            continue;
        };
        let code = image.instructions(&function)?;
        if calls(&code).count() == 1
            && code.iter().any(|instruction| {
                instruction.code() == Code::Jmp_rm64 && instruction.memory_base() != Register::RIP
            })
        {
            found.insert(target);
        }
    }
    unique(found.into_iter().collect(), "原生消息内容解析函数")
}

fn summary(
    image: &Image<'_>,
    function: &Range<u64>,
    message: &Message,
    update: u64,
    refresh: u64,
) -> Result<Vec<Edit>> {
    let body = image.instructions(function)?;
    let compare = unique(
        body.windows(3)
            .filter(|window| {
                window[0].code() == Code::Mov_r32_rm32
                    && window[0].op0_register() == Register::EAX
                    && window[1].code() == Code::Cmp_r32_rm32
                    && window[1].op0_register() == Register::EAX
                    && window[1].op1_kind() == OpKind::Memory
                    && window[1].memory_displacement64() as i64 == message.local
                    && window[2].mnemonic() == Mnemonic::Ja
            })
            .collect(),
        "撤回摘要的消息编号比较",
    )?;
    let notify = unique(
        body.iter()
            .enumerate()
            .filter(|(_, call)| {
                call.code() == Code::Call_rel32_64 && call.near_branch_target() == update
            })
            .map(|(index, _)| index)
            .collect(),
        "撤回摘要的会话更新调用",
    )?;
    let session = argument(&body, notify, Register::RSI)?;
    if session.mnemonic() != Mnemonic::Lea {
        return Err("找不到摘要所属会话".into());
    }
    let session = Slot::from(&session)?;
    let first_call = calls(&body).next().ok_or("摘要函数缺少调用")?.ip();
    let receiver = unique(
        body.iter()
            .filter(|instruction| {
                instruction.ip() < first_call
                    && instruction.mnemonic() == Mnemonic::Mov
                    && instruction.op0_kind() == OpKind::Register
                    && instruction.op1_kind() == OpKind::Register
                    && instruction.op1_register() == Register::RDI
            })
            .map(Instruction::op0_register)
            .collect(),
        "会话服务对象寄存器",
    )?;
    let continuation = unique(
        body.iter()
            .filter(|instruction| {
                instruction.ip() > body[notify].ip()
                    && instruction.code() == Code::Mov_r64_rm64
                    && instruction.op0_register() == receiver
                    && instruction.memory_base() == compare[1].memory_base()
                    && instruction.memory_displacement64() as i64 == message.server
            })
            .collect(),
        "撤回群信息更新入口",
    )?;
    let end = compare[2].near_branch_target();
    let call = calls(&body)
        .rfind(|call| call.ip() < end)
        .ok_or("找不到摘要内容处理调用")?;
    let sites = image.exception_sites(function.start)?;
    let site = sites
        .iter()
        .find(|site| site.range.contains(&call.ip()))
        .ok_or("找不到摘要对象的异常清理状态")?;
    if site.landing == 0 {
        return Err("摘要对象缺少异常清理状态".into());
    }
    let mut code = CodeAssembler::new(64)?;
    code.mov(rdi, register(receiver)?)?;
    code.add_instruction(*continuation)?;
    code.mov(qword_ptr(session.add(24).memory()?), register(receiver)?)?;
    code.lea(rsi, session.memory()?)?;
    code.call(refresh)?;
    code.jmp(continuation.next_ip())?;
    let size = code.assemble(end)?.len() as u64;
    let start = end.checked_sub(size).ok_or("摘要刷新范围溢出")?;
    let bytes = code.assemble(start)?;
    let emitted = iced_x86::Decoder::with_ip(64, &bytes, start, iced_x86::DecoderOptions::NONE)
        .into_iter()
        .collect::<Vec<_>>();
    let call = calls(&emitted).next().ok_or("摘要刷新缺少调用")?;
    if !site.range.contains(&call.ip()) || !site.range.contains(&(call.next_ip() - 1)) {
        return Err("摘要刷新调用超出异常清理范围".into());
    }
    let mut branch = CodeAssembler::new(64)?;
    branch.jmp(end)?;
    let mut edits = vec![
        patch(image, compare[0].ip()..compare[2].next_ip(), &mut branch)?,
        patch(image, start..end, &mut code)?,
    ];
    let mut branch = CodeAssembler::new(64)?;
    branch.jmp(start)?;
    edits.push(patch(
        image,
        continuation.ip()..continuation.next_ip(),
        &mut branch,
    )?);
    Ok(edits)
}

struct Comparison {
    argument: usize,
    load: usize,
    compare: usize,
    equal: usize,
    order: usize,
}

fn comparisons(body: &[Instruction]) -> Vec<Comparison> {
    let mut found = Vec::new();
    for equal in 1..body.len() {
        let compare = body[equal - 1];
        if body[equal].mnemonic() != Mnemonic::Je
            || compare.code() != Code::Cmp_r64_rm64
            || compare.op0_register() != Register::RAX
            || compare.op1_kind() != OpKind::Memory
        {
            continue;
        }
        let Some(order) = (equal + 1..body.len())
            .find(|&index| matches!(body[index].mnemonic(), Mnemonic::Jbe | Mnemonic::Ja))
        else {
            continue;
        };
        let second = body[order - 1];
        if second.code() != compare.code()
            || second.op0_register() != compare.op0_register()
            || second.memory_base() != compare.memory_base()
            || second.memory_displacement64() != compare.memory_displacement64()
        {
            continue;
        }
        let Some(call) = (equal + 1..order - 1)
            .rev()
            .find(|&index| body[index].code() == Code::Call_rel32_64)
        else {
            continue;
        };
        let getter = body[call].near_branch_target();
        let Some(first) = (0..equal - 1).rev().find(|&index| {
            body[index].code() == Code::Call_rel32_64 && body[index].near_branch_target() == getter
        }) else {
            continue;
        };
        let Ok(argument) = argument(body, first, Register::RDI) else {
            continue;
        };
        let Some(argument) = body
            .iter()
            .position(|instruction| instruction.ip() == argument.ip())
        else {
            continue;
        };
        let Some(load) = (first + 1..equal - 1).find(|&index| {
            body[index].code() == Code::Mov_r64_rm64
                && body[index].op0_register() == Register::RAX
                && body[index].memory_base() == Register::RAX
                && body[index].memory_displacement64() == compare.memory_displacement64()
        }) else {
            continue;
        };
        found.push(Comparison {
            argument,
            load,
            compare: equal - 1,
            equal,
            order,
        });
    }
    found
}

fn view(
    image: &Image<'_>,
    function: &Range<u64>,
    references: &References,
    step: &Step,
) -> Result<Vec<Edit>> {
    let body = image.instructions(function)?;
    let comparisons = comparisons(&body);
    let first = comparisons.first().ok_or("找不到撤回提示的排序比较")?;
    let incoming = body[first.compare].memory_base();
    let mut locals = BTreeSet::new();
    for (index, instruction) in body.iter().enumerate() {
        if instruction.code() != Code::Cmp_r32_rm32 || instruction.memory_base() != incoming {
            continue;
        }
        if let Some(load) = body[..index]
            .iter()
            .rev()
            .take_while(|instruction| instruction.mnemonic() != Mnemonic::Call)
            .find(|load| {
                load.op0_kind() == OpKind::Register
                    && load.op0_register() == instruction.op0_register()
            })
            && load.code() == Code::Mov_r32_rm32
            && load.memory_base() == Register::RAX
            && load.memory_displacement64() == instruction.memory_displacement64()
        {
            locals.insert(load.memory_displacement64() as i64);
        }
    }
    let local = unique(locals.into_iter().collect(), "界面消息本地编号")?;
    let cast = body[..first.argument]
        .iter()
        .rposition(|instruction| instruction.code() == Code::Call_rel32_64)
        .ok_or("找不到视图项类型转换")?;
    let view_type = literal(&body, cast, Register::RDX)?;
    let mut accessors = BTreeSet::new();
    for candidate in references.get(view_type).ok_or("找不到消息视图类型引用")? {
        let code = image.instructions(candidate)?;
        let filters: Vec<_> = code
            .iter()
            .enumerate()
            .filter(|(_, instruction)| instruction.code() == Code::Bt_rm64_r64)
            .map(|(index, _)| index)
            .collect();
        let [first, last] = filters[..] else {
            continue;
        };
        let mut factory = InstructionInfoFactory::new();
        let mut mask = |index: usize| {
            let register = code[index].op0_register();
            let value = code[..index].iter().rev().find(|instruction| {
                factory
                    .info(instruction)
                    .used_registers()
                    .iter()
                    .any(|used| {
                        used.register().full_register() == register
                            && matches!(
                                used.access(),
                                OpAccess::Write
                                    | OpAccess::CondWrite
                                    | OpAccess::ReadWrite
                                    | OpAccess::ReadCondWrite
                            )
                    })
            })?;
            matches!(value.code(), Code::Mov_r64_imm64 | Code::Mov_r32_imm32)
                .then(|| value.immediate(1))
        };
        let first = mask(first);
        let last = mask(last);
        if calls(&code).any(|call| call.near_branch_target() == body[cast].near_branch_target())
            && first.is_some()
            && first == last
        {
            accessors.insert(candidate.start);
        }
    }
    let accessor = unique(accessors.into_iter().collect(), "图片组消息访问函数")?;
    let first_call = calls(&body).next().ok_or("消息视图函数缺少调用")?.ip();
    let receiver = unique(
        body.iter()
            .enumerate()
            .filter(|(_, instruction)| {
                instruction.ip() < first_call
                    && instruction.mnemonic() == Mnemonic::Mov
                    && instruction.op0_kind() == OpKind::Register
                    && instruction.op1_kind() == OpKind::Register
                    && instruction.op1_register() == Register::RDI
            })
            .map(|(index, instruction)| (index, instruction.op0_register()))
            .collect(),
        "消息视图对象寄存器",
    )?;
    let receiver = unique(
        body[receiver.0 + 1..]
            .iter()
            .take_while(|instruction| {
                instruction.op0_kind() != OpKind::Register
                    || instruction.op0_register() != receiver.1
            })
            .filter(|instruction| {
                instruction.code() == Code::Mov_rm64_r64
                    && instruction.op0_kind() == OpKind::Memory
                    && instruction.op1_register() == receiver.1
            })
            .map(Slot::from)
            .collect::<Result<Vec<_>>>()?,
        "消息视图对象位置",
    )?;
    let sites = image.exception_sites(function.start)?;
    let mut edits = Vec::new();
    for comparison in comparisons {
        let end = body[comparison.order].next_ip();
        let start = body[comparison.argument].ip();
        let mut code = CodeAssembler::new(64)?;
        let mut ordered = code.create_label();
        for instruction in &body[comparison.argument..comparison.load] {
            code.add_instruction(*instruction)?;
        }
        let mut load = body[comparison.load];
        load.set_op0_register(Register::RDX);
        code.add_instruction(load)?;
        for instruction in &body[comparison.load + 1..comparison.compare] {
            code.add_instruction(*instruction)?;
        }
        let mut compare = body[comparison.compare];
        compare.set_op0_register(Register::RDX);
        code.add_instruction(compare)?;
        code.jne(ordered)?;
        code.mov(edx, dword_ptr(rax + local))?;
        code.cmp(edx, dword_ptr(register(incoming)? + local))?;
        code.je(body[comparison.equal].near_branch_target())?;
        code.set_label(&mut ordered)?;
        code.add_instruction(body[comparison.order])?;
        code.jmp(end)?;
        let tail = start + code.assemble(start)?.len() as u64;
        let island = sites
            .iter()
            .filter(|site| site.landing == 0)
            .find_map(|site| {
                let address = tail.max(site.range.start);
                (address + 10 <= end && address + 5 <= site.range.end).then_some(address)
            })
            .ok_or("找不到视图访问的异常展开位置")?;
        let (item, resume) = view_item(image, &body, &comparison, receiver, island)?;
        edits.push(item);
        for _ in tail..island {
            code.nop()?;
        }
        code.call(accessor)?;
        code.jmp(resume)?;
        edits.push(patch(image, start..end, &mut code)?);
    }
    step.record(format!(
        "视图访问：call 0x{:08X} → call 0x{:08X}",
        body[cast].near_branch_target() - image.base(),
        accessor - image.base()
    ));
    Ok(edits)
}

fn view_item(
    image: &Image<'_>,
    body: &[Instruction],
    comparison: &Comparison,
    receiver: Slot,
    island: u64,
) -> Result<(Edit, u64)> {
    let cast = body[..comparison.argument]
        .iter()
        .rposition(|instruction| instruction.code() == Code::Call_rel32_64)
        .ok_or("找不到视图项类型转换")?;
    let start = body[..cast]
        .iter()
        .rposition(|instruction| {
            instruction.code() == Code::Mov_r64_rm64
                && instruction.op0_register() == Register::RDI
                && instruction.op1_kind() == OpKind::Memory
        })
        .ok_or("找不到待比较的视图项")?;
    let object = body[cast + 1..comparison.argument]
        .iter()
        .find(|instruction| {
            instruction.code() == Code::Mov_rm64_r64
                && instruction.op0_kind() == OpKind::Memory
                && instruction.op1_register() == Register::RAX
        })
        .ok_or("找不到消息视图共享对象")?;
    let object = Slot::from(object)?;
    let increment = body[cast + 1..comparison.argument]
        .iter()
        .find(|instruction| {
            instruction.has_lock_prefix() && instruction.mnemonic() == Mnemonic::Inc
        })
        .ok_or("找不到消息视图引用计数")?;
    let absent = body[cast + 1..comparison.argument]
        .windows(2)
        .find(|window| {
            window[0].mnemonic() == Mnemonic::Test
                && window[0].op0_register() == Register::RAX
                && window[1].mnemonic() == Mnemonic::Je
        })
        .ok_or("找不到空视图项分支")?[1]
        .near_branch_target();
    let owner = body[cast + 1..comparison.argument]
        .windows(2)
        .find(|window| {
            window[0].mnemonic() == Mnemonic::Test
                && window[0].op0_register() == increment.memory_base()
                && window[1].mnemonic() == Mnemonic::Je
        })
        .ok_or("找不到空视图引用分支")?[1]
        .near_branch_target();
    let mut pair = body[start];
    pair.set_code(Code::Lea_r64_m);
    pair.set_op0_register(Register::RDX);
    let mut code = CodeAssembler::new(64)?;
    code.lea(rdi, object.memory()?)?;
    code.mov(rsi, qword_ptr(receiver.memory()?))?;
    code.add_instruction(pair)?;
    code.xor(ecx, ecx)?;
    code.jmp(island)?;
    let resume = body[start].ip() + code.assemble(body[start].ip())?.len() as u64;
    code.mov(rax, qword_ptr(object.memory()?))?;
    code.mov(
        register(increment.memory_base())?,
        qword_ptr(object.add(8).memory()?),
    )?;
    code.test(rax, rax)?;
    code.je(absent)?;
    code.test(
        register(increment.memory_base())?,
        register(increment.memory_base())?,
    )?;
    code.je(owner)?;
    Ok((
        patch(image, body[start].ip()..increment.next_ip(), &mut code)?,
        resume,
    ))
}
