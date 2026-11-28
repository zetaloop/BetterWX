use super::*;
use crate::image::arm64;
use object::read::macho::{FatArch, MachOFatFile32};
use std::collections::{BTreeMap, BTreeSet};

mod blocks;
mod template;
mod unwind;

fn edit(image: &Image<'_>, address: u64, bytes: Vec<u8>) -> Result<Edit> {
    let offset = image.offset(address)?;
    image.data(address, bytes.len())?;
    Ok(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    })
}

fn callbacks(
    image: &Image<'_>,
    function: &Range<u64>,
    descriptors: &[&blocks::Descriptor],
    globals: &[u64],
) -> Result<Vec<Range<u64>>> {
    let pointers = image.pointers()?;
    let mut targets = BTreeSet::new();
    for address in image.addresses(function)? {
        if globals.binary_search(&address).is_ok() {
            targets.insert(*pointers.get(&(address + 16)).ok_or("找不到通知回调")?);
        }
    }
    let mut stored = BTreeSet::new();
    if image.architecture() == object::Architecture::Aarch64 {
        use exarmo_aarch64::{Mnemonic, Reg};
        let body = arm64::instructions(image, function)?;
        for (i, op) in body.iter().enumerate() {
            if !matches!(op.mnemonic(), Mnemonic::Str | Mnemonic::Stp) {
                continue;
            }
            let Some(memory) = op.memory() else { continue };
            if !arm64::pointer(&body, i, memory.base).is_ok_and(|slot| matches!(slot.base, 29 | 31))
            {
                continue;
            }
            for n in 0..if op.mnemonic() == Mnemonic::Stp { 2 } else { 1 } {
                if let Some(address) = op
                    .register(n)
                    .filter(|r| matches!(r, Reg::X(_)))
                    .and_then(|r| blocks::arm_address(image, &body[..i], r.num()))
                {
                    stored.insert(address);
                }
            }
        }
    } else {
        use iced_x86::{Mnemonic, OpKind, Register};
        let body = image.instructions(function)?;
        for (i, op) in body.iter().enumerate() {
            if op.mnemonic() == Mnemonic::Mov
                && op.op0_kind() == OpKind::Memory
                && op.op1_kind() == OpKind::Register
                && matches!(op.memory_base(), Register::RSP | Register::RBP)
                && let Some(address) = blocks::x64_pointer(image, &body[..i], op.op1_register())
            {
                stored.insert(address);
            }
        }
    }
    for address in stored {
        if !descriptors
            .iter()
            .any(|d| address == d.copy || address == d.dispose)
            && image.function(address)?.is_some_and(|f| f.start == address)
        {
            targets.insert(address);
        }
    }
    targets
        .into_iter()
        .map(|address| {
            image
                .function(address)?
                .filter(|f| f.start == address)
                .ok_or_else(|| "找不到通知回调函数".into())
        })
        .collect()
}

fn cleanup(
    image: &Image<'_>,
    function: &Range<u64>,
    imports: &Symbols,
) -> Result<(Range<u64>, Edit)> {
    use dynasmrt::{DynasmLabelApi, dynasm};
    use exarmo_aarch64::{Mnemonic, Operand};
    let body = arm64::instructions(image, function)?;
    let end = body
        .iter()
        .position(|op| op.mnemonic() == Mnemonic::Ret)
        .ok_or("找不到通知返回指令")?;
    let release = imports
        .get("__ZNSt3__119__shared_weak_count14__release_weakEv")
        .ok_or("找不到通知对象清理函数")?;
    let releases = body[..end]
        .iter()
        .enumerate()
        .filter_map(|(i, op)| {
            (op.mnemonic() == Mnemonic::Bl
                && op.branch().target.is_some_and(|t| release.contains(&t)))
            .then_some(i)
        })
        .collect::<Vec<_>>();
    let first = releases
        .iter()
        .position(|&i| i >= 2 && body[i - 1].mnemonic() == Mnemonic::Cbz)
        .ok_or("找不到通知回复的对象清理")?;
    let initial = releases[first];
    let last = *releases.get(first + 5).ok_or("通知回复的对象清理不完整")?;
    let span = body[initial - 2].address..body[last + 1].address;
    let member = body[initial - 2]
        .memory()
        .filter(|m| m.base == 31)
        .ok_or("通知回复对象不是栈内对象")?;
    let object = member.offset - 0x28;
    let immediate = |op: &arm64::Op| {
        op.instruction.operands().iter().find_map(|v| match v {
            Operand::Imm { value, modifier } => {
                Some(*value << modifier.and_then(|m| m.amount).unwrap_or(0))
            }
            _ => None,
        })
    };
    let stack = body
        .iter()
        .take(15)
        .find(|op| {
            op.mnemonic() == Mnemonic::Sub
                && op.register(0).is_some_and(|r| r.num() == 31)
                && op.register(1).is_some_and(|r| r.num() == 31)
        })
        .and_then(immediate)
        .ok_or("找不到通知栈帧")?;
    let frame = body
        .iter()
        .take(15)
        .find(|op| {
            op.mnemonic() == Mnemonic::Add
                && op.register(0).is_some_and(|r| r.num() == 29)
                && op.register(1).is_some_and(|r| r.num() == 31)
        })
        .and_then(immediate)
        .ok_or("找不到通知帧指针")?
        + stack;
    let slot = |at| -> Result<i64> {
        let slot = arm64::pointer(&body, at, 0)?;
        Ok(slot.offset
            + match slot.base {
                31 => 0,
                29 => frame,
                _ => return Err("通知清理对象不是栈内对象".into()),
            })
    };
    let mut candidates = Vec::new();
    for i in end + 1..body.len().saturating_sub(12) {
        if !matches!(body[i].mnemonic(), Mnemonic::Add | Mnemonic::Sub)
            || !body[i].register(0).is_some_and(|r| r.num() == 0)
            || slot(i + 1).ok() != Some(object)
        {
            continue;
        }
        let mut sequence = Vec::new();
        for j in 0..6 {
            let at = i + j * 2;
            if !matches!(body[at].mnemonic(), Mnemonic::Add | Mnemonic::Sub)
                || !body[at].register(0).is_some_and(|r| r.num() == 0)
            {
                break;
            }
            let mut call = body[at + 1];
            if call.mnemonic() == Mnemonic::B {
                let Some(target) = call
                    .branch()
                    .target
                    .and_then(|t| body.iter().find(|q| q.address == t))
                else {
                    break;
                };
                call = *target;
            }
            if call.mnemonic() != Mnemonic::Bl {
                break;
            }
            sequence.push((
                body[at].word,
                call.branch().target.ok_or("通知清理调用缺少目标")?,
                slot(at + 1)?,
            ));
        }
        if sequence.len() == 6 && sequence.iter().map(|r| r.2).collect::<BTreeSet<_>>().len() == 6 {
            candidates.push(sequence);
        }
    }
    let sequence = unique(candidates.into_iter(), "通知回复析构序列")?;
    for op in &body {
        if !span.contains(&op.address)
            && op
                .branch()
                .target
                .is_some_and(|t| span.start < t && t < span.end)
        {
            return Err("通知回复清理有额外入口".into());
        }
    }
    if image
        .exception_sites(function.start)?
        .iter()
        .any(|site| span.start < site.landing && site.landing < span.end)
    {
        return Err("通知回复清理有异常入口".into());
    }
    let resume = body[last + 1];
    let next = resume
        .branch()
        .target
        .and_then(|target| image.function(target).ok().flatten())
        .ok_or("找不到通知回复的服务查询")?;
    let next = arm64::instructions(image, &next)?;
    if resume.mnemonic() != Mnemonic::Bl
        || next.len() != 3
        || next[0].mnemonic() != Mnemonic::Adrp
        || next[1].mnemonic() != Mnemonic::Ldr
        || next[2].mnemonic() != Mnemonic::Ret
        || !next[1].register(0).is_some_and(|r| r.num() == 0)
        || next[1].memory().map(|m| m.base) != next[0].register(0).map(|r| r.num())
    {
        return Err("通知回复的服务查询使用了额外参数".into());
    }
    let mut code = arm64::Assembler::new(span.start as usize);
    for (argument, target, _) in sequence {
        code.extend(argument.to_le_bytes());
        dynasm!(code;.arch aarch64;bl extern target as usize);
    }
    dynasm!(code;.arch aarch64;b extern span.end as usize);
    let bytes = code.finalize()?;
    let spare = span.start + bytes.len() as u64..span.end;
    if spare.is_empty() {
        return Err("通知回复清理没有可复用空间".into());
    }
    Ok((spare, edit(image, span.start, bytes)?))
}

pub(super) fn prepare(
    image: &Image<'_>,
    refs: &References,
    o: &Origin,
    imports: &Symbols,
    post: Range<u64>,
    slot: u64,
) -> Result<Vec<Edit>> {
    let chains = image.chained_pointers()?;
    let service = c"MMNotificationService";
    let (initialize, init_field) = objc::relative_method(image, chains, service, c"init")?;
    let action = objc::method(
        image,
        chains,
        service,
        c"userNotificationCenter:didReceiveNotificationResponse:withCompletionHandler:",
    )?;
    let methods = [
        (c"removeAllNotifications", "_schedule"),
        (
            c"removeDeliveredNotificationsInBackgroundThread:",
            "_schedule",
        ),
        (
            c"removePendingNotificationsInBackgroundThread:",
            "_schedule",
        ),
        (c"removeNotificationByChatName:", "_query"),
        (c"removeNotificationByID:", "_removeNotification"),
    ]
    .into_iter()
    .map(|(name, entry)| {
        let (function, field) = objc::relative_method(image, chains, service, name)?;
        Ok((function, field, entry))
    })
    .collect::<Result<Vec<_>>>()?;
    let query = blocks::find(image, &methods[3].0, 48)?;
    let task = blocks::find(image, &methods[1].0, 40)?;
    if query.initialize != task.initialize {
        return Err("通知回调描述的初始化方式不一致".into());
    }
    let entry = if query.initialize {
        "_prepareNotificationService"
    } else {
        "_initializeNotificationService"
    };
    let bindings = image.bindings()?;
    let globals = bindings
        .get("__NSConcreteGlobalBlock")
        .map_or(&[][..], Vec::as_slice);
    let mut functions = BTreeMap::new();
    for (method, _, _) in &methods {
        functions.insert(method.start, method.clone());
        for callback in callbacks(image, method, &[&query, &task], globals)? {
            functions.insert(callback.start, callback);
        }
    }
    for method in functions.values().chain([&initialize, &action, &post]) {
        if let Some(caller) = refs
            .get(method.start)
            .into_iter()
            .flatten()
            .find(|f| f.start != method.start && !functions.contains_key(&f.start))
        {
            return Err(format!(
                "通知函数 {:#x} 还有外部引用 {:#x}",
                method.start, caller.start
            )
            .into());
        }
    }
    let mut ranges = functions.values();
    let mut area = ranges.next().ok_or("找不到通知清理函数")?.clone();
    for range in ranges {
        if area.end != range.start {
            return Err(format!("通知清理函数不连续：{:#x}..{:#x}", area.end, range.start).into());
        }
        area.end = range.end;
    }
    let aliases = [
        ("_chatKey", o.keys[0]),
        ("_uniqueKey", o.keys[1]),
        ("_metadataKey", o.metadata),
        ("_chatName", image.pointers()?[&o.keys[0]]),
        ("_entry", slot),
        ("_identifierFormat", objc::string(image, chains, c"%@:%d")?),
        ("_emptyIdentifier", objc::string(image, chains, c"")?),
        ("_notificationAction", action.start),
        ("_initNotificationService", initialize.start),
        ("_notificationClass", objc::class(image, chains, service)?),
        ("_queryDescriptor", query.address),
        ("_copyQuery", query.copy),
        ("_disposeQuery", query.dispose),
        ("_taskDescriptor", task.address),
        ("_copyTask", task.copy),
        ("_disposeTask", task.dispose),
    ]
    .into_iter()
    .map(|(name, address)| (name.to_owned(), address))
    .collect();
    let source = include_bytes!("event.macho").as_slice();
    let fat = MachOFatFile32::parse(source)?;
    let arch = fat
        .arches()
        .iter()
        .find(|a| a.architecture() == image.architecture())
        .ok_or("找不到通知代码的架构")?;
    let mut template = template::Template::new(
        image,
        arch.data(source)?,
        imports,
        &bindings,
        aliases,
        entry,
    )?;
    let directory = unwind::Directory::new(image)?;
    let metadata = directory.tables(image, &functions.keys().copied().collect())?;
    let mut edits = Vec::new();
    let mut frames = Vec::new();
    let mut spaces = vec![metadata];
    let mut code = template
        .parts
        .iter()
        .enumerate()
        .filter(|(_, p)| p.encoding != 0)
        .map(|(i, _)| i)
        .collect::<Vec<_>>();
    if code
        .iter()
        .map(|&i| template.parts[i].bytes.len() as u64)
        .sum::<u64>()
        > area.end - area.start
    {
        if !template.arm {
            return Err("通知代码的原位空间不足".into());
        }
        let (spare, change) = cleanup(image, &action, imports)?;
        let index = unique(
            code.iter()
                .copied()
                .filter(|&i| template.parts[i].name == "_sibling"),
            "通知来源核验",
        )?;
        let part = &mut template.parts[index];
        if part.bytes.len() as u64 > spare.end - spare.start {
            return Err("通知来源核验的原位空间不足".into());
        }
        let original = directory.encoding(action.start)?;
        if original & 0x0f00_0000 != 0x0300_0000 {
            return Err("通知回复需要原生 DWARF 展开".into());
        }
        part.address = spare.start;
        // The original FDE supplies the resumed function's start and LSDA.
        frames.extend([
            (spare.start, part.encoding),
            (spare.end, original & !0x4000_0000),
        ]);
        spaces.push(spare.start + part.bytes.len() as u64..spare.end);
        code.retain(|&i| i != index);
        edits.push(change);
    }
    code.sort_by_key(|&i| {
        let p = &template.parts[i];
        (p.encoding, p.source.as_ref().map_or(u64::MAX, |r| r.start))
    });
    let mut cursor = area.start;
    for i in code {
        let part = &mut template.parts[i];
        cursor = cursor.next_multiple_of(part.alignment(template.arm));
        part.address = cursor;
        cursor += part.bytes.len() as u64;
    }
    if cursor > area.end {
        return Err("通知代码的原位空间不足".into());
    }
    spaces.push(cursor..area.end);
    let mut constants = template
        .parts
        .iter()
        .enumerate()
        .filter(|(_, p)| p.encoding == 0)
        .map(|(i, _)| i)
        .collect::<Vec<_>>();
    constants.sort_by_key(|&i| std::cmp::Reverse(template.parts[i].bytes.len()));
    for i in constants {
        let part = &mut template.parts[i];
        let align = part.alignment(template.arm);
        let (index, address) = spaces
            .iter()
            .enumerate()
            .filter_map(|(i, r)| {
                let address = r.start.next_multiple_of(align);
                let end = address.checked_add(part.bytes.len() as u64)?;
                r.end.checked_sub(end).map(|left| (left, i, address))
            })
            .min()
            .map(|(_, i, a)| (i, a))
            .ok_or("通知常量的原位空间不足")?;
        part.address = address;
        spaces[index].start = address + part.bytes.len() as u64;
    }
    template.relocate()?;
    edits.extend(directory.replace(image, &area, &template.parts, &frames)?);
    edits.extend(identifier::prepare(
        image,
        &post,
        o,
        imports,
        template.address("_copyNotificationIdentifier")?,
    )?);
    let call = publish::dictionary(image, &post, o.send)?;
    let target = template.address("_notificationUserInfo")?;
    let bytes = if template.arm {
        use dynasmrt::{DynasmLabelApi, dynasm};
        let mut code = arm64::Assembler::new(call.start as usize);
        dynasm!(code;.arch aarch64;bl extern target as usize);
        code.finalize()?
    } else {
        let mut code = iced_x86::code_asm::CodeAssembler::new(64)?;
        for _ in 5..call.end - call.start {
            code.nop()?;
        }
        code.call(target)?;
        code.assemble(call.start)?
    };
    if bytes.len() as u64 != call.end - call.start {
        return Err("通知字典调用长度不匹配".into());
    }
    edits.push(edit(image, call.start, bytes)?);
    for (field, name) in methods
        .iter()
        .map(|(_, field, name)| (*field, *name))
        .chain([(init_field, entry)])
    {
        let value = i32::try_from(template.address(name)? as i64 - field as i64)?;
        edits.push(edit(image, field, value.to_le_bytes().to_vec())?);
    }
    edits.push(action::prepare(
        image,
        &action,
        o,
        imports,
        template.address("_retainNotificationForResponse")?,
    )?);
    for part in template.parts {
        edits.push(edit(image, part.address, part.bytes)?);
    }
    Ok(edits)
}
