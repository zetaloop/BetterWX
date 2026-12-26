use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use niceasm::aarch64::{
    Code, Condition, FlowKind, Mnemonic, Operand, Record, Register, RegisterClass,
};

use super::{ALL, DOWNLOAD, IMAGE, LOAD, NOTIFY, RESUME, SAVE, TRANSFERS, VIDEO, unique};
use crate::{
    Result,
    feature::Edit,
    image::{
        ExceptionSite, Image,
        arm64::{Assembler, Op, Slot, argument, call_patch, instructions, patch, pointer, value},
    },
};

fn calls(body: &[Record], target: u64) -> Vec<usize> {
    body.iter()
        .enumerate()
        .filter_map(|(index, op)| (op.call_target() == Some(target)).then_some(index))
        .collect()
}

fn getters(image: &Image<'_>, body: &[Record]) -> Result<Vec<usize>> {
    let mut found = Vec::new();
    for (index, op) in body.iter().enumerate() {
        let Some(target) = op.call_target() else {
            continue;
        };
        let code = instructions(image, &(target..target + 8))?;
        if code[0].mnemonic() == Mnemonic::LDR
            && code[0].register(0) == Some(Register::W0)
            && code[0].memory().is_some_and(|slot| slot.base == 0)
            && code[1].mnemonic() == Mnemonic::RET
        {
            found.push(index);
        }
    }
    Ok(found)
}

fn branch(image: &Image<'_>, address: u64, target: u64) -> Result<Edit> {
    let mut code = Assembler::new(address as usize);
    dynasm!(code; .arch aarch64; b extern target as usize);
    patch(image, address..address + 4, code)
}

fn immediate(image: &Image<'_>, op: Record, number: u32) -> Result<Edit> {
    let register = op.reg(0).ok_or("找不到赋值寄存器")?;
    let mut code = Assembler::new(op.ip() as usize);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; mov W(register), number);
    }
    patch(image, op.ip()..op.ip() + 4, code)
}

fn receive(image: &Image<'_>, body: &[Record], download: u64, all: u64) -> Result<Vec<Edit>> {
    let downloads = calls(body, download);
    let first = *downloads.first().ok_or("找不到收件资源下载调用")?;
    let fields = getters(image, &body[..first])?;
    let expected = if downloads.len() == 2 { 4 } else { 2 };
    if fields.len() != expected {
        return Err("无法识别收件预下载条件".into());
    }
    let source = body[argument(body, fields[0], 0)?]
        .register(1)
        .ok_or("找不到收件消息来源")?;
    let start = (0..fields[0])
        .rev()
        .find(|&index| {
            body[index].mnemonic() == Mnemonic::CBZ && body[index].register(0) == Some(source)
        })
        .ok_or("找不到收件预下载的消息来源检查")?;
    let last = *fields.last().expect("fields");
    let manager = (last + 1..first)
        .find(|&index| body[index].call_target().is_some())
        .ok_or("找不到收件下载的管理器入口")?;
    let setup = argument(body, manager, 8)?;
    if setup <= last || pointer(body, manager, 8).is_err() {
        return Err("找不到下载管理器的返回对象".into());
    }
    let mut edits = vec![branch(image, body[start].ip(), body[setup].ip())?];
    if let [_, second] = downloads[..] {
        let target = body[manager]
            .instruction()
            .branch_target()
            .ok_or("找不到下载管理器")?;
        let repeat = unique(
            calls(&body[first + 1..second], target),
            "原图下载的管理器入口",
        )? + first
            + 1;
        let entry = argument(body, repeat, 8)?;
        let guard = body[entry.checked_sub(1).ok_or("找不到原图下载判断")?];
        let exit = guard
            .instruction()
            .branch_target()
            .filter(|&target| guard.instruction().flow().conditional && target > body[second].ip())
            .ok_or("找不到原图下载的结束位置")?;
        edits.push(branch(image, body[entry].ip(), exit)?);
    }
    let priority = argument(body, first, 3)?;
    edits.push(immediate(image, body[priority], 300)?);
    let resource = argument(body, first, 2)?;
    if body[resource].mnemonic() != Mnemonic::MOV || value(body, first, 2).is_none() {
        return Err("无法识别收件下载的资源类型参数".into());
    }
    edits.push(immediate(image, body[resource], 0)?);
    edits.push(call_patch(image, body[first].ip(), all)?);
    Ok(edits)
}

struct Constructor {
    range: Range<u64>,
    output: u8,
    member: u8,
    payload: u8,
    owner: u8,
    allocation: u64,
    extras: Vec<u32>,
}

impl Constructor {
    fn find(image: &Image<'_>, body: &[Record], before: usize, result: u64) -> Result<Self> {
        let native = image.function(result)?.ok_or("找不到下载结果构造函数")?;
        let template = instructions(image, &native)?;
        let allocation = template
            .iter()
            .position(|op| op.call_target().is_some())
            .ok_or("找不到结果内存分配调用")?;
        let size = value(&template, allocation, 0).ok_or("找不到下载结果数据大小")?;
        let allocation = template[allocation]
            .instruction()
            .branch_target()
            .ok_or("找不到结果内存分配目标")?;
        let call = unique(
            body[..before]
                .iter()
                .enumerate()
                .filter_map(|(index, op)| {
                    (op.call_target() == Some(allocation) && value(body, index, 0) == Some(size))
                        .then_some(index)
                })
                .collect(),
            "内联下载结果构造",
        )?;
        let start = (0..call)
            .rev()
            .find(|&index| body[index].mnemonic() == Mnemonic::MOVI)
            .ok_or("找不到下载结果初始化")?;
        let stores = body[start..call]
            .iter()
            .filter(|op| op.mnemonic() == Mnemonic::STP)
            .collect::<Vec<_>>();
        let [store] = stores[..] else {
            return Err("无法识别下载结果初始化范围".into());
        };
        let slot = store.memory().ok_or("找不到下载结果对象")?;
        if slot.offset != 0
            || !store
                .register(0)
                .is_some_and(|r| r.class() == RegisterClass::Q)
        {
            return Err("无法识别下载结果对象".into());
        }
        let member = unique(
            body[start..call]
                .iter()
                .filter(|op| {
                    op.mnemonic() == Mnemonic::MOV
                        && op
                            .register(1)
                            .is_some_and(|register| register.number() == slot.base)
                })
                .filter_map(|op| op.reg(0))
                .collect(),
            "下载结果成员地址",
        )?;
        let end = (call + 1..before)
            .find(|&index| {
                body[index].mnemonic() == Mnemonic::STP
                    && body[index].memory()
                        == Some(Slot {
                            base: slot.base,
                            offset: 32,
                        })
                    && body[index]
                        .register(0)
                        .is_some_and(|r| r.class() == RegisterClass::X)
            })
            .ok_or("找不到下载结果构造终点")?;
        let extras = body[start..call]
            .iter()
            .filter(|op| {
                op.mnemonic() == Mnemonic::STR
                    && op
                        .register(0)
                        .is_some_and(|r| r.class() == RegisterClass::X)
                    && op.memory().is_some_and(|slot| matches!(slot.base, 29 | 31))
            })
            .map(|op| op.word())
            .collect();
        Ok(Self {
            range: body[start].ip()..body[end].ip() + 4,
            output: slot.base,
            member,
            payload: body[end].reg(0).ok_or("找不到下载结果数据")?,
            owner: body[end].reg(1).ok_or("找不到下载结果引用")?,
            allocation: body[call].ip(),
            extras,
        })
    }

    fn emit(&self, code: &mut Assembler, origin: u64, result: u64) -> Range<u64> {
        let Self {
            output,
            member,
            payload,
            owner,
            ..
        } = *self;
        for &word in &self.extras {
            code.push_u32(word);
        }
        #[allow(clippy::useless_conversion)]
        {
            dynasm!(code; .arch aarch64
                ; add XSP(member), XSP(output), 32
                ; mov x0, X(output)
                ; mov w1, 0
                ; mov w2, 0
            );
        }
        let start = origin + code.offset().0 as u64;
        dynasm!(code; .arch aarch64; bl extern result as usize);
        let end = origin + code.offset().0 as u64;
        #[allow(clippy::useless_conversion)]
        {
            dynasm!(code; .arch aarch64; ldp X(payload), X(owner), [XSP(output), 32]);
        }
        start..end
    }
}

fn sites(
    image: &Image<'_>,
    function: &Range<u64>,
    range: &Range<u64>,
    calls: &[(Range<u64>, u64)],
) -> Result<Vec<Edit>> {
    let mut sites: Vec<_> = image
        .exception_sites(function.start)?
        .into_iter()
        .filter(|site| range.contains(&site.range.start))
        .collect();
    let mut calls: Vec<_> = calls
        .iter()
        .map(|(span, landing)| (span.clone(), *landing, 0))
        .collect();
    if let Some(site) = sites.last()
        && site.range.end > range.end
    {
        let start = calls.last().expect("replacement calls").0.end;
        calls.push((start..site.range.end, site.landing, site.action));
    }
    if sites.len() < calls.len() {
        return Err("找不到对应的异常调用记录".into());
    }
    let end = calls
        .last()
        .expect("replacement calls")
        .0
        .end
        .max(range.end);
    let mut edits = Vec::new();
    for (index, site) in sites.iter_mut().enumerate() {
        let (span, landing, action) = calls.get(index).cloned().unwrap_or((end..end, 0, 0));
        site.action = action;
        edits.push(site.edit(function.start, span, landing)?);
    }
    Ok(edits)
}

fn landing(sites: &[ExceptionSite], address: u64) -> Result<u64> {
    sites
        .iter()
        .find(|site| site.range.contains(&address) && site.action == 0 && site.landing != 0)
        .map(|site| site.landing)
        .ok_or_else(|| "找不到原生异常清理入口".into())
}

fn download_all(
    image: &Image<'_>,
    function: &Range<u64>,
    download: u64,
    coroutine: u64,
    result: u64,
) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let call = unique(calls(&body, download), "完整资源下载调用")?;
    let awaited = (call + 1..body.len())
        .find(|&index| body[index].call_target().is_some())
        .ok_or("找不到资源下载结果读取")?;
    let output = argument(&body, call, 8)?;
    let future = pointer(&body, call, 8)?;
    let destination = body[argument(&body, awaited, 8)?];
    let (check, decision) = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                if index == 0
                    || op.mnemonic() != Mnemonic::ORR
                    || !op
                        .register(0)
                        .is_some_and(|r| r.class() == RegisterClass::W)
                    || body[index - 1].mnemonic() != Mnemonic::LDP
                {
                    return None;
                }
                let decision = (index + 1..body.len())
                    .find(|&index| body[index].instruction().flow().kind != FlowKind::Next)?;
                (body[decision].mnemonic() == Mnemonic::CBNZ
                    && body[decision].register(0) == op.register(0))
                .then_some((index, decision))
            })
            .collect(),
        "完整资源下载的完成条件",
    )?;
    let constructor = Constructor::find(image, &body, call, result)?;
    let mut code = Assembler::new(constructor.range.start as usize);
    let created = constructor.emit(&mut code, constructor.range.start, result);
    dynasm!(code; .arch aarch64; b extern constructor.range.end as usize);
    let queued = constructor.range.start + code.offset().0 as u64;
    let first = body[check - 1].reg(0).ok_or("找不到下载结果类型")?;
    let second = body[check - 1].reg(1).ok_or("找不到下载结果代码")?;
    let combined = body[check].reg(0).ok_or("找不到下载结果判断")?;
    if body[check + 1..decision]
        .iter()
        .any(|op| op.writes(first) || op.writes(second))
    {
        return Err("下载结果寄存器在分支前发生变化".into());
    }
    let next = body[decision].ip() + 4;
    let failure = body[decision]
        .instruction()
        .branch_target()
        .ok_or("找不到下载失败分支")?;
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64
            ; orr w16, W(first), W(second)
            ; cbz w16, >include
            ; mov w17, 5500
            ; cmp W(first), w17
            ; b.ne >exclude
            ; cmp WSP(second), 9
            ; b.ne >exclude
            ; include:
            ; mov W(combined), w16
            ; b extern next as usize
            ; exclude:
            ; mov W(combined), w16
            ; b extern failure as usize
        );
    }
    let exceptions = image.exception_sites(function.start)?;
    let mut edits = sites(
        image,
        function,
        &constructor.range,
        &[(created, landing(&exceptions, constructor.allocation)?)],
    )?;
    edits.push(patch(image, constructor.range.clone(), code)?);
    edits.push(patch(
        image,
        body[check].ip()..body[check].ip() + 4,
        Assembler::new(body[check].ip() as usize),
    )?);
    edits.push(branch(image, body[decision].ip(), queued)?);
    let mut code = Assembler::new(body[output].ip() as usize);
    code.push_u32(destination.word());
    edits.push(patch(
        image,
        body[output].ip()..body[output].ip() + 4,
        code,
    )?);
    edits.push(call_patch(image, body[call].ip(), coroutine)?);
    let start = body[call + 1].ip();
    let mut code = Assembler::new(start as usize);
    future.address(&mut code, 8);
    dynasm!(code; .arch aarch64; stp xzr, xzr, [x8]);
    edits.push(patch(image, start..body[awaited].ip() + 4, code)?);
    Ok(edits)
}

fn local(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let check = unique(
        body.windows(2)
            .enumerate()
            .filter_map(|(index, ops)| {
                (ops[0].mnemonic() == Mnemonic::CMP
                    && ops[0].instruction().preferred().operand(1) == Some(Operand::Immediate(400))
                    && ops[1].condition() == Some(Condition::Ne))
                .then_some(index)
            })
            .collect(),
        "后台下载的本地文件检查",
    )?;
    let priority = body[check].reg(0).ok_or("找不到后台下载优先级")?;
    let target = body[check + 1]
        .instruction()
        .branch_target()
        .ok_or("找不到本地检查分支")?;
    let assigned = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                (op.ip() > body[check].ip()
                    && op.ip() < target
                    && op.mnemonic() == Mnemonic::MOV
                    && op.reg(0) == Some(priority)
                    && value(&body, index + 1, priority) == Some(400))
                .then_some(*op)
            })
            .collect(),
        "后台下载优先级赋值",
    )?;
    let start = body[check].ip();
    let mut code = Assembler::new(start as usize);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; cmp WSP(priority), 300; b.lo extern target as usize);
    }
    Ok(vec![
        patch(image, start..body[check + 1].ip() + 4, code)?,
        patch(
            image,
            assigned.ip()..assigned.ip() + 4,
            Assembler::new(assigned.ip() as usize),
        )?,
    ])
}

fn queue(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let call = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| (op.call_target().is_some()).then_some(index))
            .collect(),
        "待下载任务的集合插入",
    )?;
    let saved: Vec<_> = body[..call]
        .iter()
        .enumerate()
        .filter_map(|(index, op)| {
            let (dst, src) = (op.reg(0)?, op.reg(1)?);
            (op.mnemonic() == Mnemonic::MOV
                && op.instruction().code() == Code::ORR_64_LOG_SHIFT
                && matches!(src, 2 | 3)
                && dst >= 19)
                .then_some((index, dst, src))
        })
        .collect();
    if saved.len() != 2 {
        return Err("无法识别任务查询的参数保存".into());
    }
    let filter = saved
        .iter()
        .find(|entry| entry.2 == 2)
        .ok_or("找不到优先级参数保存")?
        .1;
    let output = saved
        .iter()
        .find(|entry| entry.2 == 3)
        .ok_or("找不到任务集合参数保存")?
        .1;
    let check = unique(
        body.windows(2)
            .enumerate()
            .filter_map(|(index, ops)| {
                (ops[0].mnemonic() == Mnemonic::CMP
                    && ops[0].reg(1) == Some(2)
                    && ops[1].condition() == Some(Condition::Ne))
                .then_some(index)
            })
            .collect(),
        "任务查询的优先级条件",
    )?;
    let field = body[check].reg(0).ok_or("找不到任务优先级")?;
    let entered = body[..check]
        .iter()
        .position(|op| op.reg(0) == Some(29) && op.mnemonic() == Mnemonic::ADD)
        .ok_or("找不到任务查询的栈帧")?;
    let mut changed = BTreeMap::new();
    let mut code = Assembler::new(0);
    code.push_u32(body[entered].word());
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; mov X(filter), x2; mov X(output), x3);
    }
    changed.insert(entered, code.finalize()?);
    let mut code = Assembler::new(0);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; cbz W(filter), extern 0usize);
    }
    let condition = u32::from_le_bytes(code.finalize()?.as_slice().try_into()?);
    let include = body[check + 1].ip() + 4;
    let mut code = Assembler::new(0);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; cmp W(field), W(filter));
    }
    changed.insert(check, code.finalize()?);
    let receiver = argument(&body, call, 0)?;
    let mut code = Assembler::new(0);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; mov x0, X(output));
    }
    changed.insert(receiver, code.finalize()?);
    let mut removed = Vec::new();
    for &(index, stored, original) in &saved {
        removed.push(index);
        let restored = (call + 1..body.len())
            .find(|&index| {
                body[index].mnemonic() == Mnemonic::MOV
                    && body[index].reg(0) == Some(original)
                    && body[index].reg(1) == Some(stored)
            })
            .ok_or("找不到任务查询的参数恢复")?;
        removed.push(restored);
    }
    let mut locations = BTreeMap::new();
    let mut encoded = Vec::new();
    for (index, op) in body.iter().enumerate() {
        if op.instruction().branch_target().is_none() && op.label().is_some() {
            return Err("无法重排任务查询的相对寻址指令".into());
        }
        locations.insert(op.ip(), function.start + encoded.len() as u64 * 4);
        if index == check {
            encoded.push((condition, Some(include)));
        }
        if removed.contains(&index) {
            continue;
        }
        if let Some(bytes) = changed.get(&index) {
            encoded.extend(
                bytes
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|word| (u32::from_le_bytes(*word), None)),
            );
        } else {
            encoded.push((op.word(), op.instruction().branch_target()));
        }
    }
    locations.insert(function.end, function.start + encoded.len() as u64 * 4);
    let mut code = Assembler::new(function.start as usize);
    for (mut word, target) in encoded {
        let address = function.start + code.offset().0 as u64;
        if let Some(target) = target {
            let target = *locations.get(&target).unwrap_or(&target);
            let mut inst = niceasm::aarch64::decode(word, address)?;
            let index = inst
                .operands()
                .position(|operand| matches!(operand, Operand::Address(_)))
                .ok_or("无法重排任务查询的相对寻址指令")?;
            inst.set_operand(index, Operand::Address(target))?;
            word = niceasm::aarch64::encode(&inst, address)?;
        }
        code.push_u32(word);
    }
    let mut edits = vec![patch(image, function.clone(), code)?];
    for site in image.exception_sites(function.start)? {
        let start = *locations
            .get(&site.range.start)
            .ok_or("找不到异常范围起点")?;
        let end = *locations.get(&site.range.end).ok_or("找不到异常范围终点")?;
        let landing = if site.landing == 0 {
            0
        } else {
            *locations.get(&site.landing).ok_or("找不到异常清理入口")?
        };
        edits.push(site.edit(function.start, start..end, landing)?);
    }
    Ok(edits)
}

fn save(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let query = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                (op.call_target().is_some() && value(&body, index, 2) == Some(400)).then_some(index)
            })
            .collect(),
        "待下载任务查询",
    )?;
    let mut edits = vec![immediate(image, body[argument(&body, query, 2)?], 0)?];
    let size = unique(
        body.windows(3)
            .filter_map(|ops| {
                (ops[0].mnemonic() == Mnemonic::LDR
                    && ops[0]
                        .register(0)
                        .is_some_and(|r| r.class() == RegisterClass::W)
                    && ops[0]
                        .memory()
                        .is_some_and(|slot| !matches!(slot.base, 29 | 31))
                    && ops[1].mnemonic() == Mnemonic::CMP
                    && ops[1].reg(0) == ops[0].reg(0)
                    && ops[2].condition() == Some(Condition::Lt)
                    && ops[2]
                        .instruction()
                        .branch_target()
                        .is_some_and(|target| target < ops[0].ip()))
                .then_some(ops[2])
            })
            .collect(),
        "待下载任务大小条件",
    )?;
    edits.push(patch(
        image,
        size.ip()..size.ip() + 4,
        Assembler::new(size.ip() as usize),
    )?);
    let getter = unique(getters(image, &body)?, "消息预下载优先级读取")?;
    let check = body[getter + 1..]
        .iter()
        .find(|op| op.instruction().flow().conditional)
        .ok_or("找不到消息预下载优先级条件")?;
    if check.condition() != Some(Condition::Lt) {
        return Err("无法识别消息预下载优先级条件".into());
    }
    edits.push(patch(
        image,
        check.ip()..check.ip() + 4,
        Assembler::new(check.ip() as usize),
    )?);
    let target = body[query]
        .instruction()
        .branch_target()
        .ok_or("找不到任务查询调用")?;
    let function = image.function(target)?.ok_or("找不到任务查询函数")?;
    edits.extend(queue(image, &function)?);
    Ok(edits)
}

fn virtual_call(body: &[Record], offset: i64) -> Result<usize> {
    unique(
        body.windows(4)
            .enumerate()
            .filter(|&(_index, ops)| {
                ops[0].mnemonic() == Mnemonic::LDR
                    && ops[0].memory().is_some_and(|slot| slot.offset == offset)
                    && (1..4).any(|next| {
                        ops[next].mnemonic() == Mnemonic::BLR
                            && ops[next].register(0) == ops[0].register(0)
                    })
            })
            .map(|(index, ops)| {
                index
                    + (1..4)
                        .find(|&next| ops[next].mnemonic() == Mnemonic::BLR)
                        .expect("call")
            })
            .collect(),
        "下载任务虚方法调用",
    )
}

fn restore(
    image: &Image<'_>,
    found: &BTreeMap<&str, Range<u64>>,
    result: u64,
) -> Result<Vec<Edit>> {
    let pointers = image.pointers()?;
    let transfers: BTreeSet<_> = TRANSFERS.iter().map(|name| found[name].start).collect();
    let mut defaults = BTreeSet::new();
    for (&address, &_target) in pointers
        .iter()
        .filter(|(_, target)| **target == found[RESUME].start)
    {
        let (Some(&checker), Some(transfer)) = (
            pointers.get(&(address + 0x18)),
            pointers.get(&(address + 0x20)),
        ) else {
            continue;
        };
        if transfers.contains(transfer) {
            continue;
        }
        let body = instructions(image, &(checker..checker + 8))?;
        if body[0].mnemonic() != Mnemonic::MOV
            || value(&body, 1, 0) != Some(0)
            || body[1].mnemonic() != Mnemonic::RET
        {
            return Err("无法识别下载任务的默认检查".into());
        }
        defaults.insert(checker);
    }
    let base = unique(defaults.into_iter().collect(), "下载任务默认检查")?;
    let resume = instructions(image, &found[RESUME])?;
    let check = virtual_call(&resume, 0x70)?;
    let method = resume[check].reg(0).ok_or("找不到下载检查方法寄存器")?;
    let lookup = argument(&resume, check, method)?;
    let table = argument(
        &resume,
        lookup,
        resume[lookup].memory().ok_or("找不到下载任务虚表")?.base,
    )?;
    let receiver = argument(&resume, check, 0)?;
    let output = argument(&resume, check, 1)?;
    let task = resume[receiver].reg(1).ok_or("找不到下载任务对象")?;
    let start = table.min(receiver).min(output);
    if resume[table].memory()
        != Some(Slot {
            base: task,
            offset: 0,
        })
        || resume[receiver].mnemonic() != Mnemonic::MOV
        || resume[output].mnemonic() != Mnemonic::ADD
        || (start..=check).any(|index| {
            ![table, lookup, receiver, output, check].contains(&index)
                && resume[index].mnemonic() != Mnemonic::NOP
        })
    {
        return Err("无法识别下载任务检查参数".into());
    }
    let mut code = Assembler::new(resume[start].ip() as usize);
    code.push_u32(resume[table].word());
    code.push_u32(resume[lookup].word());
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; adr x0, extern base as usize; cmp X(method), x0; cset w0, ne);
    }
    let mut edits = vec![patch(
        image,
        resume[start].ip()..resume[check].ip() + 4,
        code,
    )?];
    for name in TRANSFERS {
        let function = &found[name];
        let body = instructions(image, function)?;
        let link = virtual_call(&body, 0x80)?;
        let task = body[argument(&body, link, 0)?]
            .reg(1)
            .ok_or("找不到下载任务对象")?;
        let constructor = Constructor::find(image, &body, link, result)?;
        let started = unique(
            calls(&body, found[NOTIFY].start)
                .into_iter()
                .filter(|&index| value(&body, index, 2) == Some(1))
                .collect(),
            "下载开始通知",
        )?;
        let begin = (0..started)
            .rev()
            .find(|&index| body[index].mnemonic() == Mnemonic::MOVI)
            .ok_or("找不到下载开始通知的参数初始化")?;
        let condition = body[link + 1];
        if condition.mnemonic() != Mnemonic::CBZ {
            return Err("无法识别本地复用结果分支".into());
        }
        let network = condition
            .instruction()
            .branch_target()
            .ok_or("找不到网络下载入口")?;
        let success = condition.ip() + 4;
        let end = body
            .iter()
            .find(|op| op.ip() > success && op.ip() < network && op.mnemonic() == Mnemonic::TBZ)
            .and_then(|op| op.instruction().branch_target())
            .ok_or("找不到资源下载返回位置")?;
        let exceptions = image.exception_sites(function.start)?;
        let allocation_landing = landing(&exceptions, constructor.allocation)?;
        let link_landing = landing(&exceptions, body[link].ip())?;
        let origin = constructor.range.start;
        let mut code = Assembler::new(origin as usize);
        let network_result = constructor.emit(&mut code, origin, result);
        dynasm!(code; .arch aarch64; b extern network as usize);
        let early = origin + code.offset().0 as u64;
        let output = constructor.output;
        #[allow(clippy::useless_conversion)]
        {
            dynasm!(code; .arch aarch64
                ; movi v0.d2, 0
                ; stp q0, q0, [XSP(output)]
                ; str q0, [XSP(output), 32]
                ; ldr x8, [XSP(task)]
                ; ldr x8, [x8, 128]
                ; mov x0, X(task)
            );
        }
        let checking = origin + code.offset().0 as u64;
        #[allow(clippy::useless_conversion)]
        {
            dynasm!(code; .arch aarch64
                ; blr x8
                ; cbnz w0, >local
                ; ldr x8, [XSP(task)]
                ; ldr x8, [x8, 112]
                ; mov x0, X(task)
                ; mov x1, X(output)
                ; blr x8
            );
        }
        let checked = origin + code.offset().0 as u64;
        dynasm!(code; .arch aarch64
            ; tbz w0, 0, extern end as usize
            ; movi v0.d2, 0
            ; b extern (body[begin].ip() + 4) as usize
            ; local:
        );
        let local_result = constructor.emit(&mut code, origin, result);
        dynasm!(code; .arch aarch64; b extern success as usize);
        let range = origin..condition.ip() + 4;
        edits.extend(sites(
            image,
            function,
            &range,
            &[
                (network_result, allocation_landing),
                (checking..checked, link_landing),
                (local_result, allocation_landing),
            ],
        )?);
        edits.push(patch(image, range, code)?);
        edits.push(branch(image, body[begin].ip(), early)?);
    }
    Ok(edits)
}

pub fn prepare(image: &Image<'_>, found: &BTreeMap<&str, Range<u64>>) -> Result<Vec<Edit>> {
    let received = instructions(image, &found[IMAGE])?;
    let download = unique(
        received
            .iter()
            .enumerate()
            .filter_map(|(index, op)| {
                let target = op.call_target()?;
                (value(&received, index, 2) == Some(2) && value(&received, index, 3).is_none())
                    .then_some(target)
            })
            .collect(),
        "收件下载协程",
    )?;
    let mut edits = receive(image, &received, download, found[ALL].start)?;
    let video = instructions(image, &found[VIDEO])?;
    let mut helpers = BTreeMap::new();
    for target in video.iter().filter_map(Op::call_target) {
        if target == download {
            continue;
        }
        let Some(function) = image.function(target)? else {
            continue;
        };
        if function.start != target {
            continue;
        }
        let body = instructions(image, &function)?;
        if calls(&body, download).len() == 1 && getters(image, &body)?.len() == 2 {
            helpers.insert(target, body);
        }
    }
    let video = unique(helpers.into_values().collect(), "视频收件预下载函数")?;
    edits.extend(receive(image, &video, download, found[ALL].start)?);
    let body = instructions(image, &found[DOWNLOAD])?;
    let result = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                let target = op.call_target()?;
                (value(&body, index, 1) == Some(5500) && value(&body, index, 2) == Some(1))
                    .then_some(target)
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "下载结果构造函数",
    )?;
    edits.extend(download_all(
        image,
        &found[ALL],
        found[DOWNLOAD].start,
        download,
        result,
    )?);
    edits.extend(local(image, &found[DOWNLOAD])?);
    edits.extend(save(image, &found[SAVE])?);
    let load = instructions(image, &found[LOAD])?;
    let priority = unique(
        load.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                (op.mnemonic() == Mnemonic::MOV
                    && op.reg(0) == Some(3)
                    && value(&load, index + 1, 3) == Some(400))
                .then_some(*op)
            })
            .collect(),
        "下载恢复优先级",
    )?;
    edits.push(immediate(image, priority, 300)?);
    edits.extend(restore(image, found, result)?);
    Ok(edits)
}
