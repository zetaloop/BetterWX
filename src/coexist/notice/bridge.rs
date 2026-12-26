use super::*;
use crate::image::arm64::{self, Op};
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
        use niceasm::aarch64::{Mnemonic, RegisterClass};
        let body = arm64::instructions(image, function)?;
        for (i, op) in body.iter().enumerate() {
            if !matches!(op.mnemonic(), Mnemonic::STR | Mnemonic::STP) {
                continue;
            }
            let Some(memory) = op.memory() else { continue };
            if !arm64::pointer(&body, i, memory.base).is_ok_and(|slot| matches!(slot.base, 29 | 31))
            {
                continue;
            }
            for n in 0..if op.mnemonic() == Mnemonic::STP { 2 } else { 1 } {
                if let Some(address) = op
                    .register(n)
                    .filter(|r| r.class() == RegisterClass::X)
                    .and_then(|r| blocks::arm_address(image, &body[..i], r.number()))
                {
                    stored.insert(address);
                }
            }
        }
    } else {
        use crate::image::x64::{Op, instructions};
        use niceasm::x86::{Mnemonic, Register};
        let body = instructions(image, function)?;
        for (i, op) in body.iter().enumerate() {
            let inst = op.instruction();
            if inst.mnemonic() == Mnemonic::MOV
                && inst.memory_operand_index() == Some(0)
                && op
                    .memory()
                    .is_some_and(|m| matches!(m.base, Register::RSP | Register::RBP))
                && let Some(src) = inst.register(1)
                && let Some(address) = blocks::x64_pointer(image, &body[..i], src)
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
        (c"removeAllNotifications", "_clearAll"),
        (
            c"removeDeliveredNotificationsInBackgroundThread:",
            "_clearDelivered",
        ),
        (
            c"removePendingNotificationsInBackgroundThread:",
            "_clearPending",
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
    let mut code = template
        .parts
        .iter()
        .enumerate()
        .filter(|(_, p)| p.encoding != 0)
        .map(|(i, _)| i)
        .collect::<Vec<_>>();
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
    let mut spaces = [metadata, cursor..area.end];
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
    edits.extend(directory.replace(image, &area, &template.parts)?);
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
        use niceasm::aarch64;
        aarch64::assemble(
            aarch64::Mnemonic::BL,
            &[aarch64::Operand::Address(target)],
            call.start,
        )?
        .to_le_bytes()
        .to_vec()
    } else {
        use niceasm::x86;
        let mut code = x86::Block::new(x86::Bitness::Bits64);
        for _ in 5..call.end - call.start {
            x86!(code; nop;);
        }
        code.call(target);
        code.encode(call.start)?.0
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
