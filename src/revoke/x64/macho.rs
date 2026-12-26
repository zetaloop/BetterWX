use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Code, Mnemonic, Record, Register as R},
};

use super::super::{
    ADD, Message, PREFIX, REFRESH, REVOKE, SESSION, SORT, SUMMARY, TIME, UNREAD, VIEW, unique,
};
use super::{Comparison, Slot, branch, calls, parser, patch, summary_check, target, wrapper};
use crate::{
    Result,
    feature::Edit,
    image::{
        Image, References, Symbols, functions,
        x64::{self, Op, argument, literal},
    },
    progress::{Progress, Step},
};

fn preserved(register: R) -> bool {
    matches!(register, R::RBX | R::R12 | R::R13 | R::R14 | R::R15)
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
    let root = x64::instructions(image, &found[REVOKE])?;
    let delete_sites: Vec<_> = root
        .iter()
        .enumerate()
        .filter(|(_, op)| op.call_target() == Some(deletion))
        .map(|(index, _)| index)
        .collect();
    let mut originals = Vec::new();
    let mut managers = Vec::new();
    let mut ordinary = Vec::new();
    for &index in &delete_sites {
        let manager = argument(&root, index, R::RDI)?;
        let original = argument(&root, index, R::RSI)?;
        if manager.instruction().memory_operand_index() != Some(1)
            || original.instruction().mnemonic() != Mnemonic::LEA
        {
            return Err("无法识别撤回删除参数".into());
        }
        managers.push(Slot::from(manager)?);
        originals.push(Slot::from(original)?);
        let flag = argument(&root, index, R::EDX)?;
        if flag.instruction().mnemonic() == Mnemonic::XOR
            && flag.instruction().register(1) == Some(R::EDX)
        {
            ordinary.push(index);
        }
    }
    managers.dedup();
    originals.dedup();
    unique(managers, "撤回消息管理器位置")?;
    let original = unique(originals, "撤回原消息位置")?;
    let ordinary = unique(ordinary, "普通消息删除分支")?;
    let (added, tip, result) = root
        .iter()
        .enumerate()
        .skip(ordinary + 1)
        .find_map(|(index, op)| {
            op.call_target()?;
            let tip = argument(&root, index, R::RDX).ok()?;
            let result = argument(&root, index, R::RDI).ok()?;
            let storage = argument(&root, index, R::RSI).ok()?;
            if tip.instruction().mnemonic() != Mnemonic::LEA
                || result.instruction().mnemonic() != Mnemonic::LEA
                || storage.instruction().memory_operand_index() != Some(1)
            {
                return None;
            }
            Some((index, Slot::from(tip).ok()?, Slot::from(result).ok()?))
        })
        .ok_or("找不到撤回提示入库调用")?;
    let success = root
        .iter()
        .enumerate()
        .skip(added + 1)
        .find(|(_, op)| {
            matches!(
                op.instruction().code(),
                Code::CMP_RM32_IMMB | Code::CMP_RM32_IMM32
            ) && op.memory().map(|m| m.base) == Some(tip.base)
                && op.instruction().immediate(1) == Some(0)
        })
        .map(|(index, _)| index)
        .ok_or("找不到提示入库结果判断")?;
    let local = Slot::from(&root[success])?.offset - tip.offset;
    let unread = x64::instructions(image, &found[UNREAD])?;
    let session = unique(
        unread
            .iter()
            .enumerate()
            .filter(|(_, op)| op.call_target() == Some(found[SESSION].start))
            .map(|(index, _)| index)
            .collect(),
        "撤回会话更新调用",
    )?;
    let server = Slot::from(argument(&unread, session, R::RCX)?)?.offset;
    let message = Message { local, server };
    let own = sender(image, &x64::instructions(image, &found[SORT])?)?;
    step.finish(format!(
        "{REVOKE}；RVA 0x{:08X}\n发送者判定；RVA 0x{:08X}",
        found[REVOKE].start - image.base(),
        own - image.base()
    ));

    let step = progress.activity("准备消息保留");
    let added_target = target(&root[added])?;
    let added_function = image.function(added_target)?.ok_or("找不到提示入库函数")?;

    let bridge = wrapper(
        image,
        &x64::instructions(image, &added_function)?,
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
    let mut code = Block::new(Bits64);
    x86!(code;
        push rbp;
        mov rbp, rsp;
        xchg rcx, rdx;
        mov r9d, 1;
        cmp [rdx + {local}], r9d;
        sbb r8d, r8d;
        neg r8d;
        pop rbp;
        jmp @{found[ADD].start};
    );
    let mut edits = image.replace_function(
        &bridge,
        code.encode(bridge.start)?.0,
        &0x0100_0000_u32.to_le_bytes(),
    )?;
    let first_call = calls(&root).next().ok_or("撤回函数缺少调用")?.ip();
    let output = unique(
        root.iter()
            .filter(|op| {
                op.ip() < first_call
                    && op.instruction().code() == Code::MOV_RM64_GPR64
                    && op.instruction().register(1) == Some(R::RDI)
                    && (op.instruction().memory_operand_index() == Some(0)
                        || op.instruction().register(0).is_some_and(preserved))
            })
            .collect(),
        "撤回输出位置",
    )?;
    let (flag, cleanup) = unique(
        root[added..]
            .array_windows()
            .filter_map(|[set, object]| {
                (matches!(
                    set.instruction().code(),
                    Code::MOV_RM8_IMMB | Code::MOV_RM8_GPR8
                ) && object.instruction().mnemonic() == Mnemonic::LEA
                    && object.instruction().register(0) == Some(R::RDI)
                    && Slot::from(object).is_ok_and(|s| s == tip))
                .then_some((Slot::from(set).ok()?, object.ip()))
            })
            .collect(),
        "撤回提示结果清理",
    )?;
    let failure = &root[success + 1];
    if failure.instruction().mnemonic() != Mnemonic::JZ {
        return Err("无法识别提示入库失败分支".into());
    }
    let start = target(failure)?;
    let end = root
        .iter()
        .find(|op| {
            op.ip() > start
                && op.instruction().mnemonic() == Mnemonic::JMP
                && op
                    .instruction()
                    .near_branch_target()
                    .is_some_and(|t| t < start)
        })
        .ok_or("找不到提示入库失败处理结束位置")?
        .end();
    let host = start..end;
    let prefix = end - PREFIX.len() as u64;
    let mut code = Block::new(Bits64);
    let output = if output.instruction().memory_operand_index() == Some(0) {
        x86!(code; mov rax, {Slot::from(output)?.memory()};);
        R::RAX
    } else if output.instruction().register(0) == Some(flag.base) {
        flag.base
    } else {
        return Err("撤回结果的写入对象与输出参数不符".into());
    };
    x86!(code;
        mov byte [{output}], 0;
        mov byte [{output} + {flag.offset}], 0;
        jmp @{cleanup};
    );
    let mut branches = Vec::new();
    let mut actions = Vec::new();
    for &i in &delete_sites {
        let setup = argument(&root, i, R::RDI)?;
        let original_arg = argument(&root, i, R::RSI)?;
        let flag = argument(&root, i, R::EDX)?;
        if setup.ip() >= original_arg.ip()
            || setup.ip() >= flag.ip()
            || setup.instruction().code() != Code::MOV_GPR64_RM64
        {
            return Err("无法识别撤回删除参数顺序".into());
        }
        branches.push((setup.ip()..setup.end(), code.here()));
        x86!(code; lea rdi, {original.memory()};);
        let own_call = code.here();
        code.call(own);
        actions.push((own_call..code.here(), root[i].ip()));
        x86!(code; test al, al; jz @{root[i].end()};);
        code.push(setup).jmp(setup.end());
    }
    let serializers = functions(TIME.trim_end_matches('\0'), symbols, references);
    let serializer = unique(
        root.iter()
            .filter_map(Op::call_target)
            .filter(|target| serializers.contains_key(target))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "撤回提示序列化函数",
    )?;
    let serialized = root
        .iter()
        .rposition(|op| op.call_target() == Some(serializer))
        .ok_or("找不到提示序列化调用")?;
    let nil = unique(
        root.iter()
            .enumerate()
            .take(ordinary)
            .filter(|(_, op)| {
                op.instruction().mnemonic() == Mnemonic::JMP
                    && op.ip() < root[serialized].ip()
                    && op
                        .instruction()
                        .near_branch_target()
                        .is_some_and(|t| t > root[serialized].ip() && t < root[ordinary].ip())
            })
            .map(|(index, _)| index)
            .collect(),
        "图片组信息汇合位置",
    )?;
    let continuation = target(&root[nil])?;
    let guard = unique(
        root.iter()
            .enumerate()
            .filter(|(_, op)| {
                op.instruction().mnemonic() == Mnemonic::JZ
                    && op.instruction().near_branch_target() == Some(root[nil - 2].ip())
            })
            .map(|(index, _)| index)
            .collect(),
        "图片组信息继承条件",
    )?;

    let group = &root[guard - 2];
    if group.instruction().code() != Code::MOV_GPR64_RM64
        || group.instruction().memory_operand_index() != Some(1)
        || root[guard - 1].instruction().mnemonic() != Mnemonic::TEST
        || root[guard - 1].instruction().register(0) != group.instruction().register(0)
    {
        return Err("无法识别图片组信息读取".into());
    }
    let flag = argument(&unread, session, R::R9D)?;
    let mut unread_flag = Block::new(Bits64);
    x86!(unread_flag; push 1; pop r9;);
    edits.push(patch(
        image,
        flag.ip()..flag.end(),
        unread_flag.encode(flag.ip())?.0,
    )?);
    edits.extend(summary(
        image,
        &found[SUMMARY],
        &message,
        found[UNREAD].start,
        found[REFRESH].start,
    )?);
    step.finish(format!("发送者判定：AL ≠ 0 → call 0x{:08X}；AL = 0 → 保留原消息\n提示字段：localId [+{local:#x}] → 0；svrId [+{server:#x}] += 1\n{ADD}：新增记录参数 = (localId == 0)\n{UNREAD}：保留未读计数参数 → 1\n{SUMMARY}：call {REFRESH}", deletion - image.base()));

    let step = progress.activity("准备撤回提示文案");
    let source = argument(&root, serialized, R::RSI)?;
    let serialized_output = argument(&root, serialized, R::RDI)?;
    if source.instruction().memory_operand_index() != Some(1)
        || serialized_output.instruction().mnemonic() != Mnemonic::LEA
    {
        return Err("无法识别撤回提示序列化参数".into());
    }
    let serialize_setup = source.ip().min(serialized_output.ip());
    let source = Slot::from(source)?;
    let serialized_output = Slot::from(serialized_output)?;
    if serialized_output != result {
        return Err("无法识别提示序列化的临时结果位置".into());
    }
    let parser = parser(image, &root[..serialized], tip, R::RDI)?;
    let body = x64::instructions(image, &serializers[&serializer])?;
    let field = unique(
        body.iter()
            .filter_map(|op| {
                let i = op.instruction();
                let mem = op.memory()?;
                (i.mnemonic() == Mnemonic::LEA
                    && i.register(0) == Some(R::RSI)
                    && !matches!(mem.base, R::RBP | R::RSP | R::RIP)
                    && body.iter().any(|load| {
                        load.instruction().code() == Code::MOV_GPR64_RM64
                            && load.instruction().register(0) == Some(R::RSI)
                            && load.memory().is_some_and(|m| {
                                m.base == mem.base && m.displacement == mem.displacement + 15
                            })
                    }))
                .then_some(mem.displacement - 1)
            })
            .collect(),
        "撤回提示文字字段",
    )?;
    branches.push((group.ip()..group.end(), code.here()));
    code.push(&root[nil - 2]).push(&root[nil - 1]);
    x86!(code; lea rdi, {original.memory()};);
    let own_call = code.here();
    let peer = code.label();
    x86!(code; call @{own}; test al, al; jz @{peer};);
    code.push(group).jmp(group.end());
    x86!(code;
        @{peer}: mov {tip.add(local).memory().with_size(4)}, 0;
        inc {tip.add(server).memory().with_size(8)};
        mov rdi, {source.memory()};
        add rdi, {field};
        xor esi, esi;
        lea rdx, [rip + @{prefix}];
        mov ecx, {PREFIX.len() as i32};
        call @{insert};
        jmp @{serialize_setup};
    );
    let after = root
        .iter()
        .find(|op| op.ip() == continuation)
        .ok_or("找不到图片组处理的延续位置")?;
    branches.push((after.ip()..after.end(), code.here()));
    x86!(code;
        cmp {tip.add(local).memory().with_size(4)}, 0;
        jnz @done;
        lea rdi, {tip.memory()};
        call @{parser};
        @done:;
    );
    actions.push((own_call..code.here(), root[serialized].ip()));
    code.push(after).jmp(after.end());
    let (mut bytes, layout) = code.encode(start)?;
    if start + bytes.len() as u64 > prefix {
        return Err(format!(
            "撤回处理需要 {} 字节，可用 {} 字节",
            bytes.len(),
            prefix - start
        )
        .into());
    }
    let used = bytes.len();
    let address = |label| layout.label_ip(label).ok_or("找不到撤回处理位置");
    for (range, label) in branches {
        edits.push(branch(image, range, address(label)?)?);
    }
    let actions = actions
        .into_iter()
        .map(|(range, state)| Ok((address(range.start)?..address(range.end)?, state)))
        .collect::<Result<_>>()?;
    edits.extend(super::super::cleanups(
        image,
        found[REVOKE].start,
        host.clone(),
        actions,
    )?);
    bytes.resize((prefix - start) as usize, 0x90);
    bytes.extend(PREFIX.as_bytes());
    edits.push(Edit {
        range: image.offset(start)?..image.offset(start)? + bytes.len(),
        bytes,
    });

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

fn sender(image: &Image<'_>, body: &[Record]) -> Result<u64> {
    let mut found = BTreeSet::new();
    for entry in body.iter().filter_map(Op::call_target) {
        let mut pending = vec![entry];
        let mut seen = BTreeSet::new();
        while let Some(address) = pending.pop() {
            if !seen.insert(address) {
                continue;
            }
            let Some(function) = image.function(address)? else {
                continue;
            };
            let body = x64::instructions(image, &function)?;
            if body.windows(2).any(|window| {
                window[0].instruction().code() == Code::CMP_RM32_IMM32
                    && window[0].memory().map(|m| m.base) == Some(R::RDI)
                    && window[0].instruction().immediate(1) == Some(10000)
                    && window[1].instruction().mnemonic() == Mnemonic::JZ
            }) {
                found.insert(entry);
            }
            if calls(&body).next().is_none() {
                pending.extend(body.iter().filter_map(|op| {
                    let inst = op.instruction();
                    let dest = inst.near_branch_target()?;
                    (inst.mnemonic() == Mnemonic::JMP && !function.contains(&dest)).then_some(dest)
                }));
            }
        }
    }
    unique(found.into_iter().collect(), "原生发送者判定")
}

fn summary(
    image: &Image<'_>,
    function: &Range<u64>,
    message: &Message,
    update: u64,
    refresh: u64,
) -> Result<Vec<Edit>> {
    let body = x64::instructions(image, function)?;
    let compare = summary_check(&body, message.local)?;
    let notify = unique(
        body.iter()
            .enumerate()
            .filter(|(_, call)| call.call_target() == Some(update))
            .map(|(index, _)| index)
            .collect(),
        "撤回摘要的会话更新调用",
    )?;
    let session = argument(&body, notify, R::RSI)?;
    if session.instruction().mnemonic() != Mnemonic::LEA {
        return Err("找不到摘要所属会话".into());
    }
    let session = Slot::from(session)?;
    let first_call = calls(&body).next().ok_or("摘要函数缺少调用")?.ip();
    let receiver = unique(
        body.iter()
            .filter(|op| {
                op.ip() < first_call
                    && op.instruction().mnemonic() == Mnemonic::MOV
                    && op.instruction().register(1) == Some(R::RDI)
            })
            .filter_map(|op| op.instruction().register(0))
            .collect(),
        "会话服务对象寄存器",
    )?;
    let continuation = unique(
        body.iter()
            .filter(|op| {
                op.ip() > body[notify].ip()
                    && op.instruction().code() == Code::MOV_GPR64_RM64
                    && op.instruction().register(0).is_some_and(preserved)
                    && op.memory().map(|m| m.base) == compare[1].memory().map(|m| m.base)
                    && op.memory().map(|m| m.displacement) == Some(message.server)
            })
            .collect(),
        "撤回群信息更新入口",
    )?;
    let end = target(&compare[2])?;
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
    let mut code = Block::new(Bits64);
    x86!(code; mov rdi, {receiver};);
    code.push(continuation);
    let server = continuation
        .instruction()
        .register(0)
        .ok_or("找不到会话编号寄存器")?;
    x86!(code; mov {session.add(24).memory()}, {server}; lea rsi, {session.memory()};);
    let invoke = code.here();
    code.call(refresh);
    let resume = code.here();
    code.jmp(continuation.end());
    let size = code.encode(end)?.0.len() as u64;
    let start = end.checked_sub(size).ok_or("摘要刷新范围溢出")?;
    let (bytes, layout) = code.encode(start)?;
    let address = |label| layout.label_ip(label).ok_or("摘要刷新缺少调用");
    if !site.range.contains(&address(invoke)?) || !site.range.contains(&(address(resume)? - 1)) {
        return Err("摘要刷新调用超出异常清理范围".into());
    }
    let edits = vec![
        branch(image, compare[0].ip()..compare[2].end(), end)?,
        patch(image, start..end, bytes)?,
        branch(image, continuation.ip()..continuation.end(), start)?,
    ];
    Ok(edits)
}

fn comparisons(body: &[Record]) -> Vec<Comparison> {
    let mut found = Vec::new();
    for equal in 1..body.len() {
        let compare = &body[equal - 1];
        if body[equal].instruction().mnemonic() != Mnemonic::JZ
            || compare.instruction().code() != Code::CMP_GPR64_RM64
            || compare.instruction().register(0) != Some(R::RAX)
            || compare.instruction().memory_operand_index() != Some(1)
        {
            continue;
        }
        let Some(order) = (equal + 1..body.len()).find(|&index| {
            matches!(
                body[index].instruction().mnemonic(),
                Mnemonic::JBE | Mnemonic::JNBE
            )
        }) else {
            continue;
        };
        let second = &body[order - 1];
        if second.instruction().code() != compare.instruction().code()
            || second.instruction().register(0) != compare.instruction().register(0)
            || second.memory().map(|m| m.base) != compare.memory().map(|m| m.base)
            || second.memory().map(|m| m.displacement) != compare.memory().map(|m| m.displacement)
        {
            continue;
        }
        let Some(call) = (equal + 1..order - 1)
            .rev()
            .find(|&index| body[index].call_target().is_some())
        else {
            continue;
        };
        let getter = body[call].call_target();
        let Some(first) = (0..equal - 1)
            .rev()
            .find(|&index| body[index].call_target() == getter)
        else {
            continue;
        };
        let Ok(argument) = argument(body, first, R::RDI) else {
            continue;
        };
        let Some(argument) = body.iter().position(|op| op.ip() == argument.ip()) else {
            continue;
        };
        let Some(load) = (first + 1..equal - 1).find(|&index| {
            body[index].instruction().code() == Code::MOV_GPR64_RM64
                && body[index].instruction().register(0) == Some(R::RAX)
                && body[index].memory().map(|m| m.base) == Some(R::RAX)
                && body[index].memory().map(|m| m.displacement)
                    == compare.memory().map(|m| m.displacement)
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
    let body = x64::instructions(image, function)?;
    let comparisons = comparisons(&body);
    let first = comparisons.first().ok_or("找不到撤回提示的排序比较")?;
    let incoming = body[first.compare].memory().map(|m| m.base);
    let mut locals = BTreeSet::new();
    for (index, op) in body.iter().enumerate() {
        if op.instruction().code() != Code::CMP_GPR32_RM32
            || op.memory().map(|m| m.base) != incoming
        {
            continue;
        }
        if let Some(load) = body[..index]
            .iter()
            .rev()
            .take_while(|op| op.instruction().mnemonic() != Mnemonic::CALL)
            .find(|load| {
                load.instruction().register(0).is_some()
                    && load.instruction().register(0) == op.instruction().register(0)
            })
            && load.instruction().code() == Code::MOV_GPR32_RM32
            && load.memory().map(|m| m.base) == Some(R::RAX)
            && load.memory().map(|m| m.displacement) == op.memory().map(|m| m.displacement)
        {
            locals.insert(Slot::from(load)?.offset);
        }
    }
    let local = unique(locals.into_iter().collect(), "界面消息本地编号")?;
    let cast = body[..first.argument]
        .iter()
        .rposition(|op| op.call_target().is_some())
        .ok_or("找不到视图项类型转换")?;
    let view_type = literal(&body, cast, R::RDX)?;
    let wide = image.imports()?.remove("_wmemchr").unwrap_or_default();
    let mut accessors = BTreeSet::new();
    for candidate in references.get(view_type).ok_or("找不到消息视图类型引用")? {
        // Other users of this view type have jump tables after their code.
        let code = x64::decoder(image, candidate)?
            .records()
            .map_while(std::result::Result::ok)
            .collect::<Vec<_>>();
        let tests = x64::calls(&code)
            .filter(|(_, target)| wide.contains(target))
            .collect::<Vec<_>>();
        if tests.len() == 2
            && tests.iter().all(|(i, _)| {
                argument(&code, *i, R::EDX).is_ok_and(|v| {
                    v.instruction().code() == Code::MOV_GPR32_IMM32
                        && v.instruction().immediate(1) == Some(4)
                })
            })
        {
            accessors.insert(candidate.start);
        }
        let filters: Vec<_> = code
            .iter()
            .enumerate()
            .filter(|(_, op)| op.instruction().code() == Code::BT_RM64_GPR64)
            .map(|(index, _)| index)
            .collect();
        let [first, last] = filters[..] else {
            continue;
        };
        let mask = |index: usize| {
            let register = code[index].instruction().register(0)?;
            let value = code[..index]
                .iter()
                .rev()
                .find(|op| op.writes(register))?
                .instruction();
            matches!(value.code(), Code::MOV_GPR64_IMM64 | Code::MOV_GPR32_IMM32)
                .then_some(value.immediate(1)?)
        };
        let first = mask(first);
        let last = mask(last);
        if calls(&code).any(|call| call.call_target() == body[cast].call_target())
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
            .filter(|(_, op)| {
                op.ip() < first_call
                    && op.instruction().mnemonic() == Mnemonic::MOV
                    && op.instruction().register(1) == Some(R::RDI)
            })
            .filter_map(|(index, op)| Some((index, op.instruction().register(0)?)))
            .collect(),
        "消息视图对象寄存器",
    )?;
    let receiver = unique(
        body[receiver.0 + 1..]
            .iter()
            .take_while(|op| op.instruction().register(0) != Some(receiver.1))
            .filter(|op| {
                op.instruction().code() == Code::MOV_RM64_GPR64
                    && op.instruction().memory_operand_index() == Some(0)
                    && op.instruction().register(1) == Some(receiver.1)
            })
            .map(Slot::from)
            .collect::<Result<Vec<_>>>()?,
        "消息视图对象位置",
    )?;
    let sites = image.exception_sites(function.start)?;
    let mut edits = Vec::new();
    for comparison in comparisons {
        let end = body[comparison.order].end();
        let start = body[comparison.argument].ip();
        let mut code = comparison.code(&body, local)?;
        code.jmp(end);
        let (mut bytes, _) = code.encode(start)?;
        let tail = start + bytes.len() as u64;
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
        bytes.resize((island - start) as usize, 0x90);
        let mut access = Block::new(Bits64);
        access
            .call(accessor)
            .jmp(resume)
            .encode_into(island, &mut bytes)?;
        edits.push(patch(image, start..end, bytes)?);
    }
    step.record(format!(
        "视图访问：call 0x{:08X} → call 0x{:08X}",
        target(&body[cast])? - image.base(),
        accessor - image.base()
    ));
    Ok(edits)
}

fn view_item(
    image: &Image<'_>,
    body: &[Record],
    comparison: &Comparison,
    receiver: Slot,
    island: u64,
) -> Result<(Edit, u64)> {
    let cast = body[..comparison.argument]
        .iter()
        .rposition(|op| op.call_target().is_some())
        .ok_or("找不到视图项类型转换")?;
    let start = body[..cast]
        .iter()
        .rposition(|op| {
            op.instruction().code() == Code::MOV_GPR64_RM64
                && op.instruction().register(0) == Some(R::RDI)
                && op.instruction().memory_operand_index() == Some(1)
        })
        .ok_or("找不到待比较的视图项")?;
    let object = body[cast + 1..comparison.argument]
        .iter()
        .find(|op| {
            op.instruction().code() == Code::MOV_RM64_GPR64
                && op.instruction().memory_operand_index() == Some(0)
                && op.instruction().register(1) == Some(R::RAX)
        })
        .ok_or("找不到消息视图共享对象")?;
    let object = Slot::from(object)?;
    let increment = body[cast + 1..comparison.argument]
        .iter()
        .find(|op| {
            op.instruction().modifiers().lock && op.instruction().mnemonic() == Mnemonic::INC
        })
        .ok_or("找不到消息视图引用计数")?;
    let counter = Slot::from(increment)?.base;
    let absent = |reg| {
        body[cast + 1..comparison.argument]
            .array_windows()
            .find_map(|[test, branch]| {
                (test.instruction().mnemonic() == Mnemonic::TEST
                    && test.instruction().register(0) == Some(reg)
                    && branch.instruction().mnemonic() == Mnemonic::JZ)
                    .then_some(branch.instruction().near_branch_target()?)
            })
    };
    let owner = absent(counter).ok_or("找不到空视图引用分支")?;
    let absent = absent(R::RAX).ok_or("找不到空视图项分支")?;
    let pair = body[start].memory().ok_or("找不到视图项地址")?;
    let mut code = Block::new(Bits64);
    x86!(code;
        lea rdi, {object.memory()};
        mov rsi, {receiver.memory()};
        lea rdx, {pair.with_size(0)};
        xor ecx, ecx;
        jmp @{island};
    );
    let resume = code.here();
    x86!(code;
        mov rax, {object.memory()};
        mov {counter}, {object.add(8).memory()};
        test rax, rax;
        jz @{absent};
        test {counter}, {counter};
        jz @{owner};
    );
    let start = body[start].ip();
    let (bytes, layout) = code.encode(start)?;
    Ok((
        patch(image, start..increment.end(), bytes)?,
        layout.label_ip(resume).ok_or("找不到消息视图入口")?,
    ))
}
