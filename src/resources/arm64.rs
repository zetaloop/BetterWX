use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use exarmo_aarch64::{BranchKind, Cond, Instruction, Mnemonic, Operand, Reg};

use super::{ALL, DOWNLOAD, IMAGE, LOAD, NOTIFY, RESUME, SAVE, TRANSFERS, VIDEO, unique};
use crate::{
    Result,
    feature::Edit,
    image::{
        ExceptionSite, Image,
        arm64::{Assembler, Op, Slot, argument, call_patch, instructions, patch, pointer, value},
    },
};

fn calls(body: &[Op], target: u64) -> Vec<usize> {
    body.iter()
        .enumerate()
        .filter_map(|(index, op)| {
            (op.branch().kind == BranchKind::DirectCall && op.branch().target == Some(target))
                .then_some(index)
        })
        .collect()
}

fn getters(image: &Image<'_>, body: &[Op]) -> Result<Vec<usize>> {
    let mut found = Vec::new();
    for (index, op) in body.iter().enumerate() {
        if op.branch().kind != BranchKind::DirectCall {
            continue;
        }
        let target = op.branch().target.ok_or("找不到字段读取目标")?;
        let code = instructions(image, &(target..target + 8))?;
        if code[0].mnemonic() == Mnemonic::Ldr
            && matches!(code[0].register(0), Some(Reg::W(register)) if register.num() == 0)
            && code[0].memory().is_some_and(|slot| slot.base == 0)
            && code[1].mnemonic() == Mnemonic::Ret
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

fn immediate(image: &Image<'_>, op: Op, number: u32) -> Result<Edit> {
    let register = op.register(0).ok_or("找不到赋值寄存器")?.num();
    let mut code = Assembler::new(op.address as usize);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; mov W(register), number);
    }
    patch(image, op.address..op.address + 4, code)
}

fn receive(image: &Image<'_>, body: &[Op], download: u64, all: u64) -> Result<Vec<Edit>> {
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
            body[index].mnemonic() == Mnemonic::Cbz && body[index].register(0) == Some(source)
        })
        .ok_or("找不到收件预下载的消息来源检查")?;
    let last = *fields.last().expect("fields");
    let manager = (last + 1..first)
        .find(|&index| body[index].branch().kind == BranchKind::DirectCall)
        .ok_or("找不到收件下载的管理器入口")?;
    let setup = argument(body, manager, 8)?;
    if setup <= last || pointer(body, manager, 8).is_err() {
        return Err("找不到下载管理器的返回对象".into());
    }
    let mut edits = vec![branch(image, body[start].address, body[setup].address)?];
    if let [_, second] = downloads[..] {
        let target = body[manager].branch().target.ok_or("找不到下载管理器")?;
        let repeat = unique(
            calls(&body[first + 1..second], target),
            "原图下载的管理器入口",
        )? + first
            + 1;
        let entry = argument(body, repeat, 8)?;
        let guard = body[entry.checked_sub(1).ok_or("找不到原图下载判断")?].branch();
        let exit = guard
            .target
            .filter(|&target| guard.conditional && target > body[second].address)
            .ok_or("找不到原图下载的结束位置")?;
        edits.push(branch(image, body[entry].address, exit)?);
    }
    let priority = argument(body, first, 3)?;
    edits.push(immediate(image, body[priority], 300)?);
    let resource = argument(body, first, 2)?;
    if body[resource].mnemonic() != Mnemonic::Mov || value(body, first, 2).is_none() {
        return Err("无法识别收件下载的资源类型参数".into());
    }
    edits.push(immediate(image, body[resource], 0)?);
    edits.push(call_patch(image, body[first].address, all)?);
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
    fn find(image: &Image<'_>, body: &[Op], before: usize, result: u64) -> Result<Self> {
        let native = image.function(result)?.ok_or("找不到下载结果构造函数")?;
        let template = instructions(image, &native)?;
        let allocation = template
            .iter()
            .position(|op| op.branch().kind == BranchKind::DirectCall)
            .ok_or("找不到结果内存分配调用")?;
        let size = value(&template, allocation, 0).ok_or("找不到下载结果数据大小")?;
        let allocation = template[allocation]
            .branch()
            .target
            .ok_or("找不到结果内存分配目标")?;
        let call = unique(
            body[..before]
                .iter()
                .enumerate()
                .filter_map(|(index, op)| {
                    (op.branch().kind == BranchKind::DirectCall
                        && op.branch().target == Some(allocation)
                        && value(body, index, 0) == Some(size))
                    .then_some(index)
                })
                .collect(),
            "内联下载结果构造",
        )?;
        let start = (0..call)
            .rev()
            .find(|&index| body[index].mnemonic() == Mnemonic::Movi)
            .ok_or("找不到下载结果初始化")?;
        let stores = body[start..call]
            .iter()
            .filter(|op| op.mnemonic() == Mnemonic::Stp)
            .collect::<Vec<_>>();
        let [store] = stores[..] else {
            return Err("无法识别下载结果初始化范围".into());
        };
        let slot = store.memory().ok_or("找不到下载结果对象")?;
        if slot.offset != 0 || !matches!(store.register(0), Some(Reg::Q(_))) {
            return Err("无法识别下载结果对象".into());
        }
        let member = unique(
            body[start..call]
                .iter()
                .filter(|op| {
                    op.mnemonic() == Mnemonic::Mov
                        && op
                            .register(1)
                            .is_some_and(|register| register.num() == slot.base)
                })
                .filter_map(|op| op.register(0).map(|register| register.num()))
                .collect(),
            "下载结果成员地址",
        )?;
        let end = (call + 1..before)
            .find(|&index| {
                body[index].mnemonic() == Mnemonic::Stp
                    && body[index].memory()
                        == Some(Slot {
                            base: slot.base,
                            offset: 32,
                        })
                    && matches!(body[index].register(0), Some(Reg::X(_)))
            })
            .ok_or("找不到下载结果构造终点")?;
        let extras = body[start..call]
            .iter()
            .filter(|op| {
                op.mnemonic() == Mnemonic::Str
                    && matches!(op.register(0), Some(Reg::X(_)))
                    && op.memory().is_some_and(|slot| matches!(slot.base, 29 | 31))
            })
            .map(|op| op.word)
            .collect();
        Ok(Self {
            range: body[start].address..body[end].address + 4,
            output: slot.base,
            member,
            payload: body[end].register(0).ok_or("找不到下载结果数据")?.num(),
            owner: body[end].register(1).ok_or("找不到下载结果引用")?.num(),
            allocation: body[call].address,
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
        .find(|&index| body[index].branch().kind == BranchKind::DirectCall)
        .ok_or("找不到资源下载结果读取")?;
    let output = argument(&body, call, 8)?;
    let future = pointer(&body, call, 8)?;
    let destination = body[argument(&body, awaited, 8)?];
    let (check, decision) = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                if index == 0
                    || op.mnemonic() != Mnemonic::Orr
                    || !matches!(op.register(0), Some(Reg::W(_)))
                    || body[index - 1].mnemonic() != Mnemonic::Ldp
                {
                    return None;
                }
                let decision = (index + 1..body.len())
                    .find(|&index| body[index].branch().kind != BranchKind::None)?;
                (body[decision].mnemonic() == Mnemonic::Cbnz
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
    let first = body[check - 1]
        .register(0)
        .ok_or("找不到下载结果类型")?
        .num();
    let second = body[check - 1]
        .register(1)
        .ok_or("找不到下载结果代码")?
        .num();
    let combined = body[check].register(0).ok_or("找不到下载结果判断")?.num();
    if body[check + 1..decision]
        .iter()
        .any(|op| op.writes(first) || op.writes(second))
    {
        return Err("下载结果寄存器在分支前发生变化".into());
    }
    let next = body[decision].address + 4;
    let failure = body[decision].branch().target.ok_or("找不到下载失败分支")?;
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
        body[check].address..body[check].address + 4,
        Assembler::new(body[check].address as usize),
    )?);
    edits.push(branch(image, body[decision].address, queued)?);
    let mut code = Assembler::new(body[output].address as usize);
    code.push_u32(destination.word);
    edits.push(patch(
        image,
        body[output].address..body[output].address + 4,
        code,
    )?);
    edits.push(call_patch(image, body[call].address, coroutine)?);
    let start = body[call + 1].address;
    let mut code = Assembler::new(start as usize);
    future.address(&mut code, 8);
    dynasm!(code; .arch aarch64; stp xzr, xzr, [x8]);
    edits.push(patch(image, start..body[awaited].address + 4, code)?);
    Ok(edits)
}

fn local(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let check = unique(
        body.windows(2)
            .enumerate()
            .filter_map(|(index, ops)| {
                (ops[0].mnemonic() == Mnemonic::Cmp
                    && matches!(ops[0].instruction.operands().get(1),
                        Some(Operand::Imm { value: 400, modifier })
                            if modifier.is_none_or(|modifier| modifier.amount.unwrap_or(0) == 0))
                    && ops[1].condition() == Some(Cond::Ne))
                .then_some(index)
            })
            .collect(),
        "后台下载的本地文件检查",
    )?;
    let priority = body[check].register(0).ok_or("找不到后台下载优先级")?.num();
    let target = body[check + 1]
        .branch()
        .target
        .ok_or("找不到本地检查分支")?;
    let assigned = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                (op.address > body[check].address
                    && op.address < target
                    && op.mnemonic() == Mnemonic::Mov
                    && op
                        .register(0)
                        .is_some_and(|register| register.num() == priority)
                    && value(&body, index + 1, priority) == Some(400))
                .then_some(*op)
            })
            .collect(),
        "后台下载优先级赋值",
    )?;
    let start = body[check].address;
    let mut code = Assembler::new(start as usize);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; cmp WSP(priority), 300; b.lo extern target as usize);
    }
    Ok(vec![
        patch(image, start..body[check + 1].address + 4, code)?,
        patch(
            image,
            assigned.address..assigned.address + 4,
            Assembler::new(assigned.address as usize),
        )?,
    ])
}

fn queue(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let call = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| (op.branch().kind == BranchKind::DirectCall).then_some(index))
            .collect(),
        "待下载任务的集合插入",
    )?;
    let saved: Vec<_> = body[..call]
        .iter()
        .enumerate()
        .filter_map(|(index, op)| match op.instruction {
            Instruction::MovOrr64LogShift { Xd, Xm }
                if matches!(Xm.num(), 2 | 3) && Xd.num() >= 19 =>
            {
                Some((index, Xd.num(), Xm.num()))
            }
            _ => None,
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
                (ops[0].mnemonic() == Mnemonic::Cmp
                    && ops[0]
                        .register(1)
                        .is_some_and(|register| register.num() == 2)
                    && ops[1].condition() == Some(Cond::Ne))
                .then_some(index)
            })
            .collect(),
        "任务查询的优先级条件",
    )?;
    let field = body[check].register(0).ok_or("找不到任务优先级")?.num();
    let entered = body[..check]
        .iter()
        .position(|op| {
            op.register(0).is_some_and(|register| register.num() == 29)
                && op.mnemonic() == Mnemonic::Add
        })
        .ok_or("找不到任务查询的栈帧")?;
    let mut changed = BTreeMap::new();
    let mut code = Assembler::new(0);
    code.push_u32(body[entered].word);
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
    let include = body[check + 1].address + 4;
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
                body[index].mnemonic() == Mnemonic::Mov
                    && body[index]
                        .register(0)
                        .is_some_and(|register| register.num() == original)
                    && body[index]
                        .register(1)
                        .is_some_and(|register| register.num() == stored)
            })
            .ok_or("找不到任务查询的参数恢复")?;
        removed.push(restored);
    }
    let mut locations = BTreeMap::new();
    let mut encoded = Vec::new();
    for (index, op) in body.iter().enumerate() {
        if op.branch().target.is_none()
            && op
                .instruction
                .operands()
                .iter()
                .any(|operand| matches!(operand, Operand::Label { .. }))
        {
            return Err("无法重排任务查询的相对寻址指令".into());
        }
        locations.insert(op.address, function.start + encoded.len() as u64 * 4);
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
            encoded.push((op.word, op.branch().target));
        }
    }
    locations.insert(function.end, function.start + encoded.len() as u64 * 4);
    let mut code = Assembler::new(function.start as usize);
    for (mut word, target) in encoded {
        let address = function.start + code.offset().0 as u64;
        if let Some(target) = target {
            let target = *locations.get(&target).unwrap_or(&target);
            let op = exarmo_aarch64::decode_word(word)?;
            let (shift, bits) = match op.mnemonic() {
                Mnemonic::Bl => (0, 26),
                Mnemonic::B
                    if op
                        .operands()
                        .iter()
                        .any(|operand| matches!(operand, Operand::Cond(_))) =>
                {
                    (5, 19)
                }
                Mnemonic::B => (0, 26),
                Mnemonic::Cbz | Mnemonic::Cbnz => (5, 19),
                _ => return Err("无法重排任务查询的相对寻址指令".into()),
            };
            let distance = target as i64 - address as i64;
            if distance % 4 != 0
                || !(-(1_i64 << (bits - 1))..1_i64 << (bits - 1)).contains(&(distance / 4))
            {
                return Err("任务查询的分支距离超出指令范围".into());
            }
            let mask = (1_u32 << bits) - 1;
            word = (word & !(mask << shift)) | (((distance / 4) as u32 & mask) << shift);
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
                (op.branch().kind == BranchKind::DirectCall && value(&body, index, 2) == Some(400))
                    .then_some(index)
            })
            .collect(),
        "待下载任务查询",
    )?;
    let mut edits = vec![immediate(image, body[argument(&body, query, 2)?], 0)?];
    let size = unique(
        body.windows(3)
            .filter_map(|ops| {
                (ops[0].mnemonic() == Mnemonic::Ldr
                    && matches!(ops[0].register(0), Some(Reg::W(_)))
                    && ops[0]
                        .memory()
                        .is_some_and(|slot| !matches!(slot.base, 29 | 31))
                    && ops[1].mnemonic() == Mnemonic::Cmp
                    && ops[1].register(0).map(|register| register.num())
                        == ops[0].register(0).map(|register| register.num())
                    && ops[2].condition() == Some(Cond::Lt)
                    && ops[2]
                        .branch()
                        .target
                        .is_some_and(|target| target < ops[0].address))
                .then_some(ops[2])
            })
            .collect(),
        "待下载任务大小条件",
    )?;
    edits.push(patch(
        image,
        size.address..size.address + 4,
        Assembler::new(size.address as usize),
    )?);
    let getter = unique(getters(image, &body)?, "消息预下载优先级读取")?;
    let check = body[getter + 1..]
        .iter()
        .find(|op| op.branch().conditional)
        .ok_or("找不到消息预下载优先级条件")?;
    if check.condition() != Some(Cond::Lt) {
        return Err("无法识别消息预下载优先级条件".into());
    }
    edits.push(patch(
        image,
        check.address..check.address + 4,
        Assembler::new(check.address as usize),
    )?);
    let target = body[query].branch().target.ok_or("找不到任务查询调用")?;
    let function = image.function(target)?.ok_or("找不到任务查询函数")?;
    edits.extend(queue(image, &function)?);
    Ok(edits)
}

fn virtual_call(body: &[Op], offset: i64) -> Result<usize> {
    unique(
        body.windows(4)
            .enumerate()
            .filter(|&(_index, ops)| {
                ops[0].mnemonic() == Mnemonic::Ldr
                    && ops[0].memory().is_some_and(|slot| slot.offset == offset)
                    && (1..4).any(|next| {
                        ops[next].mnemonic() == Mnemonic::Blr
                            && ops[next].register(0) == ops[0].register(0)
                    })
            })
            .map(|(index, ops)| {
                index
                    + (1..4)
                        .find(|&next| ops[next].mnemonic() == Mnemonic::Blr)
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
        if body[0].mnemonic() != Mnemonic::Mov
            || value(&body, 1, 0) != Some(0)
            || body[1].mnemonic() != Mnemonic::Ret
        {
            return Err("无法识别下载任务的默认检查".into());
        }
        defaults.insert(checker);
    }
    let base = unique(defaults.into_iter().collect(), "下载任务默认检查")?;
    let resume = instructions(image, &found[RESUME])?;
    let check = virtual_call(&resume, 0x70)?;
    let method = resume[check]
        .register(0)
        .ok_or("找不到下载检查方法寄存器")?
        .num();
    let lookup = argument(&resume, check, method)?;
    let table = argument(
        &resume,
        lookup,
        resume[lookup].memory().ok_or("找不到下载任务虚表")?.base,
    )?;
    let receiver = argument(&resume, check, 0)?;
    let output = argument(&resume, check, 1)?;
    let task = resume[receiver]
        .register(1)
        .ok_or("找不到下载任务对象")?
        .num();
    let start = table.min(receiver).min(output);
    if resume[table].memory()
        != Some(Slot {
            base: task,
            offset: 0,
        })
        || resume[receiver].mnemonic() != Mnemonic::Mov
        || resume[output].mnemonic() != Mnemonic::Add
        || (start..=check).any(|index| {
            ![table, lookup, receiver, output, check].contains(&index)
                && resume[index].mnemonic() != Mnemonic::Nop
        })
    {
        return Err("无法识别下载任务检查参数".into());
    }
    let mut code = Assembler::new(resume[start].address as usize);
    code.push_u32(resume[table].word);
    code.push_u32(resume[lookup].word);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; adr x0, extern base as usize; cmp X(method), x0; cset w0, ne);
    }
    let mut edits = vec![patch(
        image,
        resume[start].address..resume[check].address + 4,
        code,
    )?];
    for name in TRANSFERS {
        let function = &found[name];
        let body = instructions(image, function)?;
        let link = virtual_call(&body, 0x80)?;
        let task = body[argument(&body, link, 0)?]
            .register(1)
            .ok_or("找不到下载任务对象")?
            .num();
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
            .find(|&index| body[index].mnemonic() == Mnemonic::Movi)
            .ok_or("找不到下载开始通知的参数初始化")?;
        let condition = body[link + 1];
        if condition.mnemonic() != Mnemonic::Cbz {
            return Err("无法识别本地复用结果分支".into());
        }
        let network = condition.branch().target.ok_or("找不到网络下载入口")?;
        let success = condition.address + 4;
        let end = body
            .iter()
            .find(|op| {
                op.address > success && op.address < network && op.mnemonic() == Mnemonic::Tbz
            })
            .and_then(|op| op.branch().target)
            .ok_or("找不到资源下载返回位置")?;
        let exceptions = image.exception_sites(function.start)?;
        let allocation_landing = landing(&exceptions, constructor.allocation)?;
        let link_landing = landing(&exceptions, body[link].address)?;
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
            ; b extern (body[begin].address + 4) as usize
            ; local:
        );
        let local_result = constructor.emit(&mut code, origin, result);
        dynasm!(code; .arch aarch64; b extern success as usize);
        let range = origin..condition.address + 4;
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
        edits.push(branch(image, body[begin].address, early)?);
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
                (op.branch().kind == BranchKind::DirectCall
                    && value(&received, index, 2) == Some(2)
                    && value(&received, index, 3).is_none())
                .then_some(op.branch().target)
            })
            .flatten()
            .collect(),
        "收件下载协程",
    )?;
    let mut edits = receive(image, &received, download, found[ALL].start)?;
    let video = instructions(image, &found[VIDEO])?;
    let mut helpers = BTreeMap::new();
    for op in &video {
        if op.branch().kind != BranchKind::DirectCall || op.branch().target == Some(download) {
            continue;
        }
        let target = op.branch().target.ok_or("找不到视频预下载调用")?;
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
                (op.branch().kind == BranchKind::DirectCall
                    && value(&body, index, 1) == Some(5500)
                    && value(&body, index, 2) == Some(1))
                .then_some(op.branch().target)
            })
            .flatten()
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
                (op.mnemonic() == Mnemonic::Mov
                    && op.register(0).is_some_and(|register| register.num() == 3)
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
