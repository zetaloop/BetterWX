use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Code, Mnemonic, Record, Register as R},
};

use super::super::{
    ADD, GROUP, Message, POSITION, PREFIX, REFRESH, REVOKE, SESSION, SORT, SUMMARY, TIME, UNREAD,
    VIEW, unique,
};
use super::{
    Comparison, Slot, branch, call_patch, calls, parser, patch, summary_check, target, wrapper,
};
use crate::{
    Result,
    feature::Edit,
    image::{
        Image, Query, References, Symbols, functions,
        x64::{self, Op, argument},
    },
    progress::{Progress, Step},
};

pub struct Plan {
    bridge: u64,
    caller: Range<u64>,
    summary: Summary,
    group: Block,
    condition: Range<u64>,
    missing: u64,
    refresh: u64,
    bridge_edits: Vec<Edit>,
    deletions: Vec<Edit>,
    storage: Vec<Edit>,
    view: u64,
    instructions: Vec<Record>,
    view_type: u64,
    notice: Notice,
}

struct Notice {
    range: Range<u64>,
    tip: Slot,
    local: i64,
}

impl Plan {
    pub fn queries(&self) -> Vec<Query<'static>> {
        let cleanup = &self.summary.cleanup;
        cleanup
            .candidates()
            .map(|(_, rva)| Query {
                name: "摘要清理引用",
                bytes: rva.to_le_bytes().to_vec(),
                section: Some(cleanup.section),
            })
            .collect()
    }
}

pub fn finish(
    image: &Image<'_>,
    mut plan: Plan,
    symbols: &Symbols,
    references: &References,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let callers = references
        .get(plan.bridge)
        .ok_or("找不到入库包装函数的引用")?;
    if !callers.eq([&plan.caller]) {
        return Err("入库包装函数还有其他引用".into());
    }
    let (mut edits, cleanup) = plan.summary.finish(image, references, progress)?;
    if references.get(cleanup.start).is_some() {
        return Err("摘要清理函数还有其他调用".into());
    }
    let step = progress.activity("准备消息保留");
    let prefix = plan.group.here();
    plan.group.bytes(PREFIX.as_bytes());
    let (bytes, layout) = plan.group.encode(cleanup.start)?;
    let prefix = layout.label_ip(prefix).ok_or("找不到撤回提示前缀")?;
    edits.extend(plan.bridge_edits);
    edits.extend(image.replace_function(&cleanup, bytes, &[1, 4, 1, 0, 4, 0x42, 0, 0])?);
    edits.extend(plan.deletions);
    let mut code = Block::new(Bits64);
    x86!(code; call @{cleanup.start}; test al, al; jz @{plan.missing};);
    let bytes = code.encode(plan.condition.start)?.0;
    edits.push(patch(image, plan.condition, bytes)?);
    edits.extend(plan.storage);
    step.finish(format!(
        "图片组继承条件：call 0x{:08X}；test al,al；je 跳过继承\n\
         {SUMMARY}：call {REFRESH}；RVA 0x{:08X}",
        cleanup.start - image.base(),
        plan.refresh - image.base(),
    ));
    edits.extend(notice(
        image,
        &plan.notice,
        prefix,
        symbols,
        references,
        progress,
    )?);
    let step = progress.activity("准备消息显示");
    edits.extend(view(
        image,
        &plan.instructions,
        references
            .get(plan.view_type)
            .ok_or("找不到消息视图类型的引用")?,
        &step,
    )?);
    step.finish(format!(
        "{VIEW}；RVA 0x{:08X}；sortSeq 相等 → 比较 localId",
        plan.view - image.base(),
    ));
    Ok(edits)
}

pub fn message(
    image: &Image<'_>,
    symbols: &Symbols,
    found: &BTreeMap<&str, Range<u64>>,
    deletion: u64,
    progress: &Progress,
) -> Result<Plan> {
    let step = progress.activity("定位消息处理");
    let root = x64::instructions(image, &found[REVOKE])?;
    let delete_sites: Vec<_> = root
        .iter()
        .enumerate()
        .filter(|(_, op)| op.call_target() == Some(deletion))
        .map(|(index, _)| index)
        .collect();
    let mut original = None;
    let mut manager = None;
    let mut ordinary = None;
    for &index in &delete_sites {
        let receiver = &root[index - 3];
        if receiver.instruction().code() != Code::MOV_GPR64_RM64
            || receiver.instruction().register(0) != Some(R::RCX)
            || receiver.instruction().memory_operand_index() != Some(1)
        {
            return Err("无法识别撤回删除调用的管理器参数".into());
        }
        let slot = Slot::from(receiver)?;
        if manager
            .replace(slot)
            .is_some_and(|previous| previous != slot)
        {
            return Err("撤回分支的管理器位置不一致".into());
        }
        let argument = &root[index - 2];
        if argument.instruction().mnemonic() != Mnemonic::LEA
            || argument.instruction().register(0) != Some(R::RDX)
        {
            return Err("无法识别撤回删除调用的消息参数".into());
        }
        let slot = Slot::from(argument)?;
        if original
            .replace(slot)
            .is_some_and(|previous| previous != slot)
        {
            return Err("撤回分支的原消息位置不一致".into());
        }
        if root[index - 1].instruction().mnemonic() == Mnemonic::XOR
            && root[index - 1].instruction().register(0) == Some(R::R8D)
            && root[index - 1].instruction().register(1) == Some(R::R8D)
        {
            ordinary = Some(index);
        }
    }
    let original = original.ok_or("找不到撤回删除调用")?;
    let manager = manager.ok_or("找不到撤回消息管理器")?;
    let ordinary = ordinary.ok_or("找不到普通消息删除分支")?;
    let add_index = root
        .windows(3)
        .enumerate()
        .skip(ordinary + 1)
        .find(|(_, window)| {
            window[0].instruction().mnemonic() == Mnemonic::LEA
                && window[0].instruction().register(0) == Some(R::RDX)
                && window[1].instruction().mnemonic() == Mnemonic::LEA
                && window[1].instruction().register(0) == Some(R::R8)
                && window[2].call_target().is_some()
        })
        .map(|(index, _)| index + 2)
        .ok_or("找不到撤回提示入库调用")?;
    let tip = Slot::from(&root[add_index - 1])?;
    let added_function = image
        .function(target(&root[add_index])?)?
        .ok_or("找不到提示入库函数")?;
    let added = x64::instructions(image, &added_function)?;
    let add_bridge = wrapper(image, &added, found[ADD].start)?;
    let shown = x64::instructions(image, &found[VIEW])?;
    let compared = comparisons(&shown);
    let first = compared.first().ok_or("找不到撤回提示的排序比较")?;
    let cast = calls(&shown[..first.argument])
        .next_back()
        .ok_or("找不到视图项类型转换")?;
    let view_type = shown
        .iter()
        .rev()
        .find(|op| {
            op.ip() < cast.ip()
                && op.instruction().mnemonic() == Mnemonic::LEA
                && op.instruction().register(0) == Some(R::R9)
                && op.instruction().ip_relative_memory_address().is_some()
        })
        .and_then(|op| op.instruction().ip_relative_memory_address())
        .ok_or("找不到消息视图类型")?;
    let bridge = image
        .function(add_bridge)?
        .ok_or("找不到入库包装函数范围")?;
    let success = root
        .iter()
        .enumerate()
        .skip(add_index + 1)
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

    let own = message_check(image, &x64::instructions(image, &found[SORT])?)?;
    let unread = x64::instructions(image, &found[UNREAD])?;
    let session_call = unique(
        unread
            .iter()
            .enumerate()
            .filter(|(_, op)| op.call_target() == Some(found[SESSION].start))
            .map(|(index, _)| index)
            .collect(),
        "撤回会话更新调用",
    )?;
    let server = unread[..session_call]
        .iter()
        .rev()
        .find(|op| {
            op.instruction().code() == Code::MOV_GPR64_RM64
                && op.instruction().register(0) == Some(R::R9)
                && op.instruction().memory_operand_index() == Some(1)
        })
        .and_then(Op::memory)
        .ok_or("找不到撤回目标编号参数")?
        .displacement;
    let empty = empty_result(image, &root, add_index, success, tip)?;
    let message = Message { local, server };
    let summary = summary(
        image,
        &found[SUMMARY],
        &message,
        found[UNREAD].start,
        found[REFRESH].start,
    )?;
    step.finish(format!(
        "{REVOKE}；RVA 0x{:08X}\n发送者判定；RVA 0x{:08X}",
        found[REVOKE].start - image.base(),
        own - image.base(),
    ));

    let step = progress.activity("准备消息保留");
    let mut assembler = Block::new(Bits64);
    x86!(assembler;
        push rsi;
        sub rsp, 0x30;
        mov esi, r8d;
        mov rcx, rdx;
        call @{own};
        test al, al;
        jz @keep;
        mov rcx, {manager.entered(0x38).memory()};
        lea rdx, {original.entered(0x38).memory()};
        mov r8d, esi;
        add rsp, 0x30;
        pop rsi;
        jmp @{deletion};
        @keep: test sil, sil;
        jnz @done;
        xor eax, eax;
        mov {tip.add(local).entered(0x38).memory()}, eax;
        inc {tip.add(server).entered(0x38).memory().with_size(8)};
        @done: add rsp, 0x30;
        pop rsi;
        ret;
    );
    let group_condition = group_condition(&root, ordinary, &symbols[GROUP])?;
    let slot = Slot::from(&root[group_condition])?.entered(0x28);
    let mut group = Block::new(Bits64);
    x86!(group;
        sub rsp, 0x28;
        xor eax, eax;
        cmp {slot.memory().with_size(8)}, 0;
        jz @finish;
        lea rcx, {original.entered(0x28).memory()};
        call @{own};
        @finish: add rsp, 0x28;
        ret;
    );
    let bridge_edits = image.replace_function(
        &bridge,
        assembler.encode(bridge.start)?.0,
        &[1, 5, 2, 0, 5, 0x52, 1, 0x60],
    )?;
    let mut deletions = Vec::new();
    for index in delete_sites {
        deletions.push(call_patch(image, &root[index], bridge.start)?);
        step.record(format!(
            "RVA 0x{:08X}；call 0x{:08X} → call 0x{:08X}",
            root[index].ip() - image.base(),
            deletion - image.base(),
            bridge.start - image.base(),
        ));
    }
    let storage = vec![
        add_arguments(image, &added, add_bridge, found[ADD].start, local)?,
        empty,
        unread_count(image, &unread, session_call)?,
    ];
    step.finish(format!(
        "发送者判定：AL ≠ 0 → jmp 0x{:08X}；AL = 0 → ret\n\
         提示字段：localId [+{local:#x}] → 0；svrId [+{server:#x}] += 1\n\
         {ADD}：新增记录参数 = (localId == 0)\n\
         {UNREAD}：保留未读计数参数 → 1",
        deletion - image.base(),
    ));

    Ok(Plan {
        bridge: add_bridge,
        caller: added_function,
        summary,
        group,
        condition: root[group_condition].ip()..root[group_condition + 1].end(),
        missing: target(&root[group_condition + 1])?,
        refresh: found[REFRESH].start,
        bridge_edits,
        deletions,
        storage,
        view: found[VIEW].start,
        instructions: shown,
        view_type,
        notice: Notice {
            range: root[ordinary].end()..root[add_index].ip(),
            tip,
            local,
        },
    })
}

fn notice(
    image: &Image<'_>,
    notice: &Notice,
    prefix: u64,
    symbols: &Symbols,
    references: &References,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let function = image
        .function(notice.range.start)?
        .ok_or("找不到撤回提示处理函数")?;
    let body = x64::instructions(image, &function)?;
    let serialized = functions(TIME, symbols, references);
    let serializer = unique(
        body.iter()
            .filter_map(Op::call_target)
            .filter(|target| serialized.contains_key(target))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "撤回提示序列化函数",
    )?;
    let serialization = body
        .iter()
        .rposition(|op| op.call_target() == Some(serializer))
        .ok_or("找不到撤回提示序列化调用")?;
    let source = argument(&body, serialization, R::RCX)?;
    if source.instruction().register(1).is_none() {
        return Err("无法识别撤回提示内容对象".into());
    }
    let source = body[..serialization]
        .iter()
        .rev()
        .find(|op| {
            op.instruction().mnemonic() == Mnemonic::MOV
                && op.instruction().register(0) == source.instruction().register(1)
        })
        .ok_or("找不到撤回提示内容对象位置")?;
    if source.instruction().memory_operand_index() != Some(1)
        || !matches!(source.memory().map(|m| m.base), Some(R::RBP | R::RSP))
    {
        return Err("撤回提示内容对象不在原栈帧中".into());
    }
    let source = Slot::from(source)?;
    let output = argument(&body, serialization, R::RDX)?;
    if output.instruction().mnemonic() != Mnemonic::LEA
        || !matches!(output.memory().map(|m| m.base), Some(R::RBP | R::RSP))
    {
        return Err("无法识别撤回提示序列化结果位置".into());
    }
    let output = Slot::from(output)?;
    let setter = body[serialization + 1..]
        .iter()
        .position(|op| op.call_target().is_some())
        .map(|index| serialization + 1 + index)
        .ok_or("找不到撤回提示内容更新调用")?;
    let receiver = argument(&body, setter, R::RCX)?;
    if receiver.instruction().mnemonic() != Mnemonic::LEA || Slot::from(receiver)? != notice.tip {
        return Err("撤回提示内容更新对象与预期不同".into());
    }
    let setter = target(&body[setter])?;
    let parser = parser(image, &body[..serialization], notice.tip, R::RCX)?;
    let serialized = x64::instructions(image, &serialized[&serializer])?;
    let field = unique(
        serialized
            .windows(3)
            .filter(|window| {
                window[0].instruction().code() == Code::LEA_GPR64_AGEN
                    && window[0].instruction().register(0) == Some(R::RDX)
                    && window[1].instruction().code() == Code::CMP_RM64_IMMB
                    && window[1].memory().map(|m| m.base) == window[0].memory().map(|m| m.base)
                    && window[1].memory().map(|m| m.displacement)
                        == window[0].memory().map(|m| m.displacement + 24)
                    && window[1].instruction().immediate(1) == Some(16)
                    && window[2].instruction().mnemonic() == Mnemonic::JB
            })
            .filter_map(|window| window[0].memory().map(|m| m.displacement))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "撤回提示文字字段",
    )?;

    let mut destructors = BTreeSet::new();
    for target in body
        .iter()
        .filter_map(Op::call_target)
        .collect::<BTreeSet<_>>()
    {
        let Some(function) = image.function(target)? else {
            continue;
        };
        let code = x64::instructions(image, &function)?;
        let Some(owner) = code
            .iter()
            .take_while(|op| op.instruction().mnemonic() != Mnemonic::CALL)
            .find(|op| {
                op.instruction().code() == Code::MOV_GPR64_RM64
                    && op.instruction().memory_operand_index() == Some(1)
                    && op
                        .memory()
                        .is_some_and(|m| m.base == R::RCX && m.displacement == 8)
            })
        else {
            continue;
        };
        let counters: Vec<_> = code
            .iter()
            .filter(|op| {
                op.instruction().code() == Code::DEC_RM32
                    && op.instruction().modifiers().lock
                    && op.memory().map(|m| m.base) == owner.instruction().register(0)
            })
            .filter_map(|op| op.memory().map(|m| m.displacement))
            .collect();
        if counters == [8, 12] {
            destructors.insert(target);
        }
    }
    let destroy = unique(destructors.into_iter().collect(), "共享对象析构函数")?;
    let mut index = body
        .iter()
        .position(|op| {
            op.ip() >= notice.range.start && op.instruction().mnemonic() != Mnemonic::NOP
        })
        .ok_or("找不到撤回提示前的清理入口")?;
    let start = body[index].ip();
    let mut owners = Vec::new();
    while body[index].ip() < notice.range.end {
        let Some([load, test, branch]) = body.get(index..index + 3) else {
            break;
        };
        if load.instruction().code() != Code::MOV_GPR64_RM64
            || load.instruction().memory_operand_index() != Some(1)
            || !matches!(load.memory().map(|m| m.base), Some(R::RBP | R::RSP))
            || test.instruction().mnemonic() != Mnemonic::TEST
            || test.instruction().register(0) != load.instruction().register(0)
            || test.instruction().register(1) != load.instruction().register(0)
            || branch.instruction().mnemonic() != Mnemonic::JZ
        {
            break;
        }
        let end = body
            .iter()
            .position(|op| Some(op.ip()) == branch.instruction().near_branch_target())
            .filter(|end| *end > index)
            .ok_or("找不到共享对象清理结束位置")?;
        let counters: Vec<_> = body[index..end]
            .iter()
            .filter(|op| {
                op.instruction().code() == Code::DEC_RM32
                    && op.instruction().modifiers().lock
                    && op.memory().map(|m| m.base) == load.instruction().register(0)
            })
            .filter_map(|op| op.memory().map(|m| m.displacement))
            .collect();
        if counters != [8, 12] {
            break;
        }
        owners.push((
            Slot::from(load)?.add(-8),
            load.instruction()
                .register(0)
                .ok_or("找不到共享对象寄存器")?,
        ));
        index = end;
        while body[index].instruction().mnemonic() == Mnemonic::NOP {
            index += 1;
        }
    }
    let scratch = owners.last().ok_or("找不到撤回提示前的共享对象清理")?.1;
    let range = notice.range.start..body[index].ip();
    let states = image.exception_states(function.start)?;
    let entered = states
        .iter()
        .rfind(|state| state.instruction <= start)
        .ok_or("找不到提示清理时的异常状态")?;
    if entered.state != -1 {
        return Err("无法识别提示清理时的异常状态".into());
    }
    let state = unique(
        states
            .iter()
            .filter(|state| state.instruction > start && state.instruction <= range.end)
            .collect(),
        "提示清理后的异常状态",
    )?;
    if state.state < 0 {
        return Err("提示文字处理缺少原生异常清理状态".into());
    }
    let replacement = replace(image, symbols, references)?;
    let step = progress.activity("准备撤回提示文案");
    let mut code = Block::new(Bits64);
    for (owner, _) in owners {
        x86!(code; lea rcx, {owner.memory()}; call @{destroy};);
    }
    let resumed = code.here();
    x86!(code;
        mov edx, {notice.tip.add(notice.local).memory()};
        test edx, edx;
        jnz @{range.end};
        mov {scratch}, {source.memory()};
        lea rcx, [{scratch} + {field}];
        xor r8d, r8d;
        lea r9, [rip + @{prefix}];
        mov qword [rsp + 0x20], {PREFIX.len() as i32};
        call @{replacement};
        mov rcx, {scratch};
        lea {scratch}, {notice.tip.memory()};
        lea rdx, {output.memory()};
        call @{serializer};
        mov rcx, {scratch};
        mov rdx, rax;
        call @{setter};
        mov rcx, {scratch};
        call @{parser};
    );
    let (bytes, layout) = code.encode(range.start)?;
    let size = bytes.len();
    let edit = patch(image, range.clone(), bytes)?;
    let address = u32::try_from(
        layout
            .label_ip(resumed)
            .ok_or("找不到提示清理后的异常状态")?
            - image.base(),
    )?;
    step.finish(format!(
        "RVA 0x{:08X}；{size}/{} 字节；{PREFIX}",
        range.start - image.base(),
        range.end - range.start,
    ));
    let mut edits = vec![
        edit,
        Edit {
            range: state.offset..state.offset + 4,
            bytes: address.to_le_bytes().to_vec(),
        },
    ];
    if entered.instruction > range.start {
        let address = u32::try_from(range.start - image.base())?;
        edits.push(Edit {
            range: entered.offset..entered.offset + 4,
            bytes: address.to_le_bytes().to_vec(),
        });
    }
    Ok(edits)
}

fn replace(image: &Image<'_>, symbols: &Symbols, references: &References) -> Result<u64> {
    let mut found = BTreeSet::new();
    for error in functions(POSITION, symbols, references).values() {
        for function in references.get(error.start).into_iter().flatten() {
            let body = x64::instructions(image, function)?;
            if body.windows(7).any(|window| {
                let register = window[0].instruction().register(0);
                window[0].instruction().mnemonic() == Mnemonic::MOV
                    && window[0].instruction().register(0).is_some()
                    && window[0].instruction().register(1).is_some()
                    && window[0].instruction().register(1) == Some(R::R8)
                    && window[1].instruction().code() == Code::MOV_GPR64_RM64
                    && window[1].instruction().register(0) == Some(R::R8)
                    && window[1].instruction().memory_operand_index() == Some(1)
                    && matches!(window[1].memory().map(|m| m.base), Some(R::RSP | R::RBP))
                    && window[2].instruction().mnemonic() == Mnemonic::CMP
                    && window[2].instruction().register(1) == register
                    && window[3].instruction().mnemonic() == Mnemonic::CMOVB
                    && window[3].instruction().register(0) == register
                    && window[4].instruction().mnemonic() == Mnemonic::CMP
                    && window[4].instruction().register(0) == Some(R::R8)
                    && window[4].instruction().register(1) == register
                    && window[5].instruction().mnemonic() == Mnemonic::JNZ
                    && window[6].instruction().code() == Code::CMP_RM64_IMMB
                    && window[6].memory().map(|m| m.displacement) == Some(24)
                    && window[6].instruction().immediate(1) == Some(16)
            }) {
                found.insert(function.start);
            }
        }
    }
    unique(found.into_iter().collect(), "原生字符串替换函数")
}

fn message_check(image: &Image<'_>, instructions: &[Record]) -> Result<u64> {
    let mut found = BTreeSet::new();
    for address in instructions.iter().filter_map(Op::call_target) {
        let Some(function) = image.function(address)? else {
            continue;
        };
        let instructions = x64::instructions(image, &function)?;
        if instructions.windows(2).any(|window| {
            window[0].instruction().code() == Code::CMP_RM32_IMM32
                && window[0].memory().map(|m| m.base) == Some(R::RCX)
                && window[0].instruction().immediate(1) == Some(10000)
                && window[1].instruction().mnemonic() == Mnemonic::JZ
        }) {
            found.insert(address);
        }
    }
    unique(found.into_iter().collect(), "原生发送者判定")
}

fn group_condition(instructions: &[Record], deletion: usize, messages: &[u64]) -> Result<usize> {
    let mut candidates = Vec::new();
    for (index, window) in instructions.windows(2).enumerate().take(deletion) {
        if window[0].instruction().code() != Code::CMP_RM64_IMMB
            || window[0].instruction().memory_operand_index() != Some(0)
            || window[0].instruction().immediate(1) != Some(0)
            || window[1].instruction().mnemonic() != Mnemonic::JZ
        {
            continue;
        }
        let target = target(&window[1])?;
        if target <= window[1].ip() || target >= instructions[deletion].ip() {
            continue;
        }
        if instructions.iter().any(|op| {
            op.ip() > window[1].ip()
                && op.ip() < target
                && op
                    .instruction()
                    .ip_relative_memory_address()
                    .is_some_and(|a| messages.contains(&a))
        }) {
            candidates.push(index);
        }
    }
    unique(candidates, "图片组信息继承条件")
}

fn add_arguments(
    image: &Image<'_>,
    instructions: &[Record],
    bridge: u64,
    target: u64,
    local: i64,
) -> Result<Edit> {
    let call = unique(
        calls(instructions)
            .filter(|op| op.instruction().near_branch_target() == Some(bridge))
            .collect(),
        "提示入库参数包装调用",
    )?;
    let getter = calls(instructions)
        .rfind(|op| op.ip() < call.ip())
        .ok_or("找不到提示的会话名访问函数")?;
    let message = instructions
        .iter()
        .find(|op| {
            op.ip() < getter.ip()
                && op.instruction().mnemonic() == Mnemonic::MOV
                && op.instruction().register(1) == Some(R::R8)
                && op.instruction().register(0) != Some(R::RCX)
        })
        .and_then(|op| op.instruction().register(0))
        .ok_or("找不到入库消息寄存器")?;
    let arguments: Vec<_> = instructions
        .iter()
        .filter(|op| op.ip() >= getter.end() && op.ip() < call.ip())
        .collect();
    let receiver = arguments
        .iter()
        .rev()
        .find(|op| {
            op.instruction().mnemonic() == Mnemonic::MOV
                && op.instruction().register(0) == Some(R::RCX)
                && op.instruction().register(1).is_some()
        })
        .ok_or("找不到入库存储对象")?;
    let result = arguments
        .iter()
        .rev()
        .find(|op| {
            op.instruction().mnemonic() == Mnemonic::MOV
                && op.instruction().register(0) == Some(R::R8)
                && op.instruction().register(1).is_some()
        })
        .and_then(|op| op.instruction().register(1))
        .ok_or("找不到入库结果寄存器")?;
    let result_address = arguments
        .iter()
        .rev()
        .find(|op| {
            op.instruction().mnemonic() == Mnemonic::LEA
                && op.instruction().register(0) == Some(result)
        })
        .ok_or("找不到入库结果空间")?;
    let mut assembler = Block::new(Bits64);
    x86!(assembler;
        cmp dword [{message} + {local}], 0;
        setz byte [rsp + 0x20];
        mov byte [rsp + 0x28], 1;
    );
    for &op in &arguments {
        if op.instruction().mnemonic() == Mnemonic::MOVSD {
            assembler.push(op);
        }
    }
    x86!(assembler; mov r9, rax; mov r8, {message};);
    assembler.push(*result_address);
    x86!(assembler; mov rdx, {result};);
    assembler.push(*receiver);
    let (mut bytes, _) = assembler.encode(getter.end())?;
    let available = usize::try_from(call.ip() - getter.end())?;
    if bytes.len() > available {
        return Err("提示入库参数的指令空间不足".into());
    }
    bytes.resize(available, 0x90);
    let mut invoke = Block::new(Bits64);
    invoke.call(target).encode_into(call.ip(), &mut bytes)?;
    patch(image, getter.end()..call.end(), bytes)
}

fn empty_result(
    image: &Image<'_>,
    instructions: &[Record],
    added: usize,
    success: usize,
    tip: Slot,
) -> Result<Edit> {
    let first_call = calls(instructions).next().ok_or("撤回函数缺少调用")?.ip();
    let output = unique(
        instructions
            .iter()
            .filter(|op| {
                op.ip() < first_call
                    && op.instruction().mnemonic() == Mnemonic::MOV
                    && op.instruction().register(1) == Some(R::RDX)
            })
            .filter_map(|op| op.instruction().register(0))
            .collect(),
        "撤回输出寄存器",
    )?;
    let (flag, cleanup) = unique(
        instructions[added..]
            .windows(2)
            .filter(|window| {
                matches!(
                    window[0].instruction().code(),
                    Code::MOV_RM8_GPR8 | Code::MOV_RM8_IMMB
                ) && window[0].memory().map(|m| m.base) == Some(output)
                    && window[1].instruction().mnemonic() == Mnemonic::LEA
                    && window[1].instruction().register(0) == Some(R::RCX)
                    && window[1].memory().map(|m| m.base) == Some(tip.base)
                    && window[1].memory().map(|m| m.displacement) == Some(tip.offset)
            })
            .map(|window| (&window[0], window[1].ip()))
            .collect(),
        "撤回提示的结果清理",
    )?;
    let branch = &instructions[success + 1];
    if branch.instruction().mnemonic() != Mnemonic::JZ {
        return Err("提示入库结果分支与预期不同".into());
    }
    let start = target(branch)?;
    let mut assembler = Block::new(Bits64);
    x86!(assembler; mov {Slot::from(flag)?.memory().with_size(1)}, 0; jmp @{cleanup};);
    let (bytes, _) = assembler.encode(start)?;
    let size = bytes.len() as u64;
    let end = instructions
        .iter()
        .find(|op| op.ip() >= start && op.end() >= start + size)
        .ok_or("找不到结果处理指令范围")?
        .end();
    let cleanup_index = instructions
        .iter()
        .position(|op| op.ip() == cleanup)
        .ok_or("找不到提示析构位置")?;
    let destroy = &instructions[cleanup_index + 1];
    if destroy.call_target().is_none() {
        return Err("无法识别消息析构调用".into());
    }
    patch(image, start..end, bytes)
}

fn unread_count(image: &Image<'_>, instructions: &[Record], call: usize) -> Result<Edit> {
    let start = instructions[..call]
        .iter()
        .rposition(|op| {
            op.instruction().code() == Code::MOV_RM8_GPR8
                && op.memory().map(|m| m.base) == Some(R::RSP)
        })
        .ok_or("找不到撤回未读处理参数")?;
    let mut assembler = Block::new(Bits64);
    x86!(assembler; mov {Slot::from(&instructions[start])?.memory().with_size(1)}, 1;);
    for op in &instructions[start + 1..=call] {
        assembler.push(op);
    }
    let end = match instructions.get(call + 1) {
        Some(op) if op.instruction().mnemonic() == Mnemonic::NOP => op.end(),
        _ => instructions[call].end(),
    };
    patch(
        image,
        instructions[start].ip()..end,
        assembler.encode(instructions[start].ip())?.0,
    )
}

struct Summary {
    cleanup: Cleanup,
    instructions: Vec<Record>,
    removed: Range<u64>,
    skip: Edit,
    code: Block,
    continuation: Range<u64>,
}

fn summary(
    image: &Image<'_>,
    function: &Range<u64>,
    message: &Message,
    update: u64,
    refresh: u64,
) -> Result<Summary> {
    let instructions = x64::instructions(image, function)?;
    let compare = summary_check(&instructions, message.local)?;
    let notify = unique(
        calls(&instructions)
            .filter(|call| call.instruction().near_branch_target() == Some(update))
            .collect(),
        "撤回摘要的会话更新调用",
    )?;
    let session = instructions
        .iter()
        .rev()
        .find(|op| {
            op.ip() < notify.ip()
                && op.instruction().mnemonic() == Mnemonic::LEA
                && op.instruction().register(0) == Some(R::RDX)
        })
        .ok_or("找不到摘要所属会话")?;
    let session = Slot::from(session)?;
    let source = Slot::from(&compare[1])?.base;
    let receiver = instructions
        .iter()
        .take_while(|op| op.call_target().is_none())
        .find(|op| {
            op.instruction().code() == Code::MOV_RM64_GPR64
                && op.instruction().register(0).is_some()
                && op.instruction().register(1) == Some(R::RCX)
        })
        .and_then(|op| op.instruction().register(0))
        .ok_or("找不到会话服务对象")?;
    let continuation = unique(
        instructions
            .iter()
            .filter(|op| {
                op.ip() > notify.ip()
                    && op.instruction().code() == Code::MOV_GPR64_RM64
                    && op.instruction().register(0) == Some(receiver)
                    && op.instruction().memory_operand_index() == Some(1)
                    && op.memory().map(|m| m.base) == Some(source)
                    && op.memory().map(|m| m.displacement) == Some(message.server)
            })
            .collect(),
        "撤回群信息更新入口",
    )?;
    let removed = compare[2].end()..target(&compare[2])?;
    let cleanup = cleanup(image, function, &removed)?;
    let skip = branch(image, compare[0].ip()..removed.start, removed.end)?;
    let mut code = Block::new(Bits64);
    // The summary flag occupies the tail of this slot and is finished here.
    x86!(code;
        mov rax, [{source} + {message.server}];
        mov {session.add(0x20).memory()}, rax;
        mov rcx, {receiver};
        lea rdx, {session.memory()};
        call @{refresh};
    );
    code.push(continuation).jmp(continuation.end());
    let continuation = continuation.ip()..continuation.end();
    Ok(Summary {
        cleanup,
        instructions,
        removed,
        skip,
        code,
        continuation,
    })
}

impl Summary {
    fn finish(
        self,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<(Vec<Edit>, Range<u64>)> {
        let Self {
            cleanup,
            instructions,
            removed,
            skip,
            code,
            continuation,
        } = self;
        let (mut edits, cleanup, address) =
            cleanup.finish(image, &removed, references, progress)?;
        edits.push(skip);
        let (bytes, _) = code.encode(address)?;
        let size = bytes.len() as u64;
        let end = instructions
            .iter()
            .find(|op| op.ip() >= address && op.end() >= address + size)
            .ok_or("找不到摘要刷新指令范围")?
            .end();
        if end > removed.end {
            return Err("摘要刷新的指令空间不足".into());
        }
        edits.push(patch(image, address..end, bytes)?);
        edits.push(branch(image, continuation, address)?);
        Ok((edits, cleanup))
    }
}

struct Cleanup {
    section: u64,
    map: u64,
    used: BTreeSet<i32>,
    actions: Vec<(i32, u32)>,
    states: Vec<(u64, i32)>,
}

fn cleanup(image: &Image<'_>, function: &Range<u64>, removed: &Range<u64>) -> Result<Cleanup> {
    let unwind = image.unwind_info(function.start)?;
    let header = image.data(unwind, 4)?;
    if !matches!(header[0] >> 3, 1..=3) {
        return Err("无法识别摘要的异常处理信息".into());
    }
    let handler = unwind + (4 + u64::from(header[2]) * 2).next_multiple_of(4);
    let info = image.base() + u32::from_le_bytes(image.data(handler + 4, 4)?.try_into()?) as u64;
    let fields: Vec<_> = image
        .data(info, 40)?
        .as_chunks::<4>()
        .0
        .iter()
        .map(|field| u32::from_le_bytes(*field))
        .collect();
    if fields[0] & 0x1fff_ffff != 0x1993_0522 {
        return Err("无法识别摘要的 C++ 清理表".into());
    }
    let actions: Vec<_> = image
        .data(image.base() + fields[2] as u64, fields[1] as usize * 8)?
        .as_chunks::<8>()
        .0
        .iter()
        .map(|entry| {
            (
                i32::from_le_bytes(entry[..4].try_into().expect("unwind state")),
                u32::from_le_bytes(entry[4..].try_into().expect("cleanup RVA")),
            )
        })
        .collect();
    let map = image.base() + fields[6] as u64;
    let states: Vec<_> = image
        .data(map, fields[5] as usize * 8)?
        .as_chunks::<8>()
        .0
        .iter()
        .map(|entry| {
            (
                image.base() + u32::from_le_bytes(entry[..4].try_into().expect("op RVA")) as u64,
                i32::from_le_bytes(entry[4..].try_into().expect("op state")),
            )
        })
        .collect();
    let mut used = BTreeSet::new();
    for (index, &(address, mut state)) in states.iter().enumerate() {
        let end = states.get(index + 1).map_or(function.end, |entry| entry.0);
        if address >= removed.start && end <= removed.end {
            continue;
        }
        while state >= 0 && used.insert(state) {
            state = actions.get(state as usize).ok_or("清理状态超出范围")?.0;
        }
    }
    let sections = image.sections()?;
    let (section, _) = sections
        .into_iter()
        .find(|(address, data)| *address <= info && info < *address + data.len() as u64)
        .ok_or("找不到异常处理数据节")?;
    Ok(Cleanup {
        section,
        map,
        used,
        actions,
        states,
    })
}

impl Cleanup {
    fn candidates(&self) -> impl Iterator<Item = (i32, u32)> + '_ {
        self.actions
            .iter()
            .enumerate()
            .filter_map(|(i, &(_, rva))| {
                let state = i as i32;
                (!self.used.contains(&state) && rva != 0).then_some((state, rva))
            })
    }

    fn finish(
        self,
        image: &Image<'_>,
        removed: &Range<u64>,
        references: &References,
        progress: &Progress,
    ) -> Result<(Vec<Edit>, Range<u64>, u64)> {
        let mut selected = None;
        for (state, rva) in self.candidates() {
            if references
                .matches(Some(self.section), &rva.to_le_bytes())?
                .len()
                == 1
            {
                selected = Some((state, rva));
                break;
            }
        }
        let (state, rva) = selected.ok_or("找不到独立的摘要清理函数")?;
        let Self {
            actions,
            states,
            used,
            map,
            ..
        } = self;
        let cleanup = image
            .function(image.base() + u64::from(rva))?
            .ok_or("找不到摘要清理函数范围")?;
        progress.check()?;
        let mut parent = state;
        while parent >= 0 && !used.contains(&parent) {
            parent = actions.get(parent as usize).ok_or("清理状态超出范围")?.0;
        }
        let address = states
            .iter()
            .find(|entry| removed.contains(&entry.0) && entry.1 == parent)
            .ok_or("找不到摘要对象的有效清理状态")?
            .0;
        let mut edits = Vec::new();
        for (index, &(address, state)) in states.iter().enumerate() {
            if !removed.contains(&address) || state < 0 || used.contains(&state) {
                continue;
            }
            let mut parent = state;
            while parent >= 0 && !used.contains(&parent) {
                parent = actions.get(parent as usize).ok_or("清理状态超出范围")?.0;
            }
            let offset = image.offset(map + (index * 8 + 4) as u64)?;
            edits.push(Edit {
                range: offset..offset + 4,
                bytes: parent.to_le_bytes().to_vec(),
            });
        }
        Ok((edits, cleanup, address))
    }
}

fn comparisons(instructions: &[Record]) -> Vec<Comparison> {
    let mut found = Vec::new();
    for (index, op) in instructions.iter().enumerate().skip(1) {
        if op.instruction().mnemonic() != Mnemonic::JZ {
            continue;
        }
        let compare = &instructions[index - 1];
        if compare.instruction().code() != Code::CMP_GPR64_RM64
            || compare.instruction().register(0) != Some(R::RAX)
            || compare.instruction().memory_operand_index() != Some(1)
        {
            continue;
        }
        let tail: Vec<_> = instructions
            .iter()
            .enumerate()
            .skip(index + 1)
            .filter(|(_, op)| op.instruction().mnemonic() != Mnemonic::NOP)
            .take(5)
            .collect();
        let [
            (argument, receiver),
            (_, call),
            (_, load),
            (_, second),
            (order, branch),
        ] = tail.as_slice()
        else {
            continue;
        };
        if receiver.instruction().mnemonic() != Mnemonic::MOV
            || receiver.instruction().register(0) != Some(R::RCX)
            || receiver.instruction().register(1).is_none()
            || call.call_target().is_none()
            || load.instruction().code() != Code::MOV_GPR64_RM64
            || load.instruction().register(0) != Some(R::RAX)
            || load.memory().map(|m| m.base) != Some(R::RAX)
            || load.memory().map(|m| m.displacement) != compare.memory().map(|m| m.displacement)
            || second.instruction().code() != compare.instruction().code()
            || second.instruction().register(0) != compare.instruction().register(0)
            || second.memory().map(|m| m.base) != compare.memory().map(|m| m.base)
            || second.memory().map(|m| m.displacement) != compare.memory().map(|m| m.displacement)
            || !matches!(
                branch.instruction().code(),
                Code::JBE_RELBRB | Code::JBE_RELBRD | Code::JNBE_RELBRB | Code::JNBE_RELBRD
            )
        {
            continue;
        }
        let getter = call.call_target();
        let Some(first) = instructions[..index - 1]
            .iter()
            .rposition(|op| op.call_target() == getter)
        else {
            continue;
        };
        let Some(load) = (first + 1..index - 1)
            .find(|&i| instructions[i].instruction().mnemonic() != Mnemonic::NOP)
        else {
            continue;
        };
        if first == 0
            || instructions[first - 1].instruction().register(0) != Some(R::RCX)
            || instructions[first - 1].instruction().register(1)
                != receiver.instruction().register(1)
            || instructions[load].instruction().code() != Code::MOV_GPR64_RM64
            || instructions[load].memory().map(|m| m.base) != Some(R::RAX)
            || instructions[load].memory().map(|m| m.displacement)
                != compare.memory().map(|m| m.displacement)
            || *argument <= index
        {
            continue;
        }
        found.push(Comparison {
            argument: first - 1,
            load,
            compare: index - 1,
            equal: index,
            order: *order,
        });
    }
    found
}

fn view<'a>(
    image: &Image<'_>,
    instructions: &[Record],
    types: impl Iterator<Item = &'a Range<u64>>,
    step: &Step,
) -> Result<Vec<Edit>> {
    let comparisons = comparisons(instructions);
    if comparisons.is_empty() {
        return Err("找不到撤回提示的排序比较".into());
    }
    let incoming = Slot::from(&instructions[comparisons[0].compare])?.base;
    let local = unique(
        instructions
            .windows(2)
            .filter(|window| {
                window[0].instruction().code() == Code::MOV_GPR32_RM32
                    && window[0].memory().map(|m| m.base) == Some(R::RAX)
                    && window[1].instruction().code() == Code::CMP_GPR32_RM32
                    && window[1].memory().map(|m| m.base) == Some(incoming)
                    && window[0].instruction().register(0) == window[1].instruction().register(0)
                    && window[0].memory().map(|m| m.displacement)
                        == window[1].memory().map(|m| m.displacement)
            })
            .filter_map(|window| window[0].memory().map(|m| m.displacement))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "界面消息本地编号",
    )?;
    let first_call = calls(instructions)
        .next()
        .ok_or("消息视图函数缺少调用")?
        .ip();
    let receiver = unique(
        instructions
            .iter()
            .filter(|op| {
                op.ip() < first_call
                    && op.instruction().mnemonic() == Mnemonic::MOV
                    && op.instruction().register(1) == Some(R::RCX)
            })
            .filter_map(|op| op.instruction().register(0))
            .collect(),
        "消息视图对象寄存器",
    )?;
    let cast = calls(&instructions[..comparisons[0].argument])
        .next_back()
        .and_then(Op::call_target)
        .ok_or("找不到视图项类型转换")?;
    let mut accessors = BTreeSet::new();
    for function in types {
        let code = x64::instructions(image, function)?;
        let filters: Vec<_> = code
            .iter()
            .filter(|op| op.instruction().code() == Code::BT_RM64_GPR64)
            .collect();
        let [first, last] = filters.as_slice() else {
            continue;
        };
        if calls(&code).any(|call| call.instruction().near_branch_target() == Some(cast))
            && first.instruction().register(0) == last.instruction().register(0)
            && first.instruction().register(1) == last.instruction().register(1)
        {
            accessors.insert(function.start);
        }
    }
    let accessor = unique(accessors.into_iter().collect(), "图片组消息访问函数")?;
    step.record(format!(
        "视图访问：call 0x{:08X} → call 0x{:08X}",
        cast - image.base(),
        accessor - image.base(),
    ));
    let mut edits = Vec::new();
    for comparison in comparisons {
        edits.push(view_item(
            image,
            instructions,
            &comparison,
            receiver,
            accessor,
        )?);
        let start = instructions[comparison.argument].ip();
        let code = comparison.code(instructions, local)?;
        edits.push(patch(
            image,
            start..instructions[comparison.order].end(),
            code.encode(start)?.0,
        )?);
    }
    Ok(edits)
}

fn view_item(
    image: &Image<'_>,
    instructions: &[Record],
    comparison: &Comparison,
    receiver: R,
    accessor: u64,
) -> Result<Edit> {
    let cast = instructions[..comparison.argument]
        .iter()
        .rposition(|op| op.call_target().is_some())
        .ok_or("找不到视图项类型转换")?;
    let start = instructions[..cast]
        .iter()
        .rposition(|op| {
            op.instruction().code() == Code::MOV_GPR64_RM64
                && op.instruction().register(0) == Some(R::RCX)
                && op.instruction().memory_operand_index() == Some(1)
        })
        .ok_or("找不到待比较的视图项")?;
    let object = instructions[..start]
        .iter()
        .rev()
        .find(|op| {
            op.instruction().mnemonic() == Mnemonic::MOVAPS
                && op.instruction().memory_operand_index() == Some(0)
        })
        .ok_or("找不到消息视图的共享对象")?;
    let object = Slot::from(object)?;
    let end = instructions[cast + 1..comparison.argument]
        .iter()
        .find(|op| {
            op.instruction().mnemonic() == Mnemonic::MOVAPS
                && op.instruction().memory_operand_index() == Some(0)
                && Slot::from(op).is_ok_and(|slot| slot != object)
        })
        .ok_or("找不到消息视图的引用复制")?
        .ip();
    let absent = instructions[cast + 1..comparison.argument]
        .iter()
        .find(|op| op.instruction().mnemonic() == Mnemonic::JZ)
        .and_then(|op| op.instruction().near_branch_target())
        .ok_or("找不到空视图项分支")?;
    let result = instructions[comparison.argument]
        .instruction()
        .register(1)
        .ok_or("找不到视图项寄存器")?;
    let pair = instructions[start].memory().ok_or("找不到视图项地址")?;
    let mut code = Block::new(Bits64);
    x86!(code;
        lea rdx, {object.memory()};
        lea r8, {pair.with_size(0)};
        mov rcx, {receiver};
        xor r9d, r9d;
        call @{accessor};
        mov {result}, {object.memory()};
        mov rax, {object.add(8).memory()};
        test {result}, {result};
        jz @{absent};
    );
    patch(
        image,
        instructions[start].ip()..end,
        code.encode(instructions[start].ip())?.0,
    )
}
