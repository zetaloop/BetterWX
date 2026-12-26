mod export;
mod tail;

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::{
    x86,
    x86::{
        Bitness::Bits64, Block, Code, Decoder, EntryMap, FlowKind, Instruction, Mnemonic, Record,
        Register as R, RegisterClass,
    },
};

use crate::{
    Result,
    feature::Edit,
    image::{
        Image, References,
        x64::{self, Op, argument, calls, instructions, literal},
    },
    progress::Progress,
};

use super::{
    BUFFER, CLICK, CONSTRUCT, CONVERT, COPY, DOWNLOAD, EXPORT, EXTENSION, EXTRA, FORMAT, Functions,
    IMAGE_COPY, INFO, MENU, Native, PREVIEW, READ, RECORD, SYNC_READ, TEMP, WRITE, callers,
    pointed, rtti, slots, table, tables, unique,
};

fn rewrite(
    image: &Image<'_>,
    function: &Range<u64>,
    body: &[Record],
    mut change: impl FnMut(usize, &mut Block, &EntryMap) -> Result<Option<usize>>,
) -> Result<Vec<Edit>> {
    let mut code = Block::new(Bits64);
    let labels = code.map_entries(body);
    let prologue = function.start + image.prologue(function)? as u64;
    let mut next = 0;
    for (i, op) in body.iter().enumerate() {
        code.place(labels.label(i));
        if i < next {
            continue;
        }
        if let Some(end) = change(i, &mut code, &labels)? {
            next = end;
        } else if op.ip() < prologue || op.instruction().mnemonic() != Mnemonic::NOP {
            x64::emit(&mut code, &labels, op);
        }
    }
    x64::reencode(image, function, &labels, code.encode(function.start)?)
}

fn branch_target(op: &Record) -> Result<u64> {
    op.instruction()
        .near_branch_target()
        .ok_or_else(|| "找不到分支目标".into())
}

fn stack(op: &Record) -> Option<i64> {
    op.memory()
        .filter(|m| m.base == R::RBP && m.index == R::INVALID)
        .map(|m| m.displacement)
}

fn function(image: &Image<'_>, address: u64) -> Result<Range<u64>> {
    image
        .function(address)?
        .filter(|function| function.start == address)
        .ok_or_else(|| format!("找不到函数：{address:#x}").into())
}

fn call(body: &[Record], target: u64) -> Result<usize> {
    unique(
        calls(body)
            .filter_map(|(index, address)| (address == target).then_some(index))
            .collect(),
        "原生函数调用",
    )
}

fn stack_argument(body: &[Record], index: usize, register: R) -> Result<i64> {
    let op = argument(body, index, register)?;
    stack(op)
        .filter(|_| op.instruction().mnemonic() == Mnemonic::LEA)
        .ok_or_else(|| "无法识别参数的栈位置".into())
}

fn saved(body: &[Record], register: R) -> Result<R> {
    unique(
        body.iter()
            .take_while(|op| op.instruction().mnemonic() != Mnemonic::CALL)
            .filter_map(|op| {
                (op.instruction().mnemonic() == Mnemonic::MOV
                    && op.instruction().register(1) == Some(register))
                .then_some(op.instruction().register(0)?)
            })
            .collect(),
        "对象参数保存",
    )
}

fn referenced(body: &[Record]) -> BTreeSet<u64> {
    body.iter()
        .filter_map(|op| op.instruction().ip_relative_memory_address())
        .collect()
}

fn cleanup(image: &Image<'_>, range: &Range<u64>, state: i32) -> Result<Vec<Record>> {
    let (_, target) = image
        .exception_actions(range.start)?
        .nth(usize::try_from(state)?)
        .ok_or("无法识别对象清理记录")?;
    x64::instructions(image, &function(image, image.base() + u64::from(target))?)
}

fn containing_callback(
    image: &Image<'_>,
    references: &References,
    target: u64,
) -> Result<Vec<Range<u64>>> {
    let mut found = BTreeMap::new();
    for (table, _, _) in slots(image, target, references)? {
        for function in callers(references, table) {
            found.insert(function.start, function);
        }
    }
    Ok(found.into_values().collect())
}

pub fn find(
    image: &Image<'_>,
    found: &Functions,
    references: &References,
    progress: &Progress,
) -> Result<Native> {
    let named = |name: &str| unique(found[name].values().cloned().collect(), name);
    let parameters = if image.format() == object::BinaryFormat::MachO {
        [R::RDI, R::RSI, R::RDX]
    } else {
        [R::RCX, R::RDX, R::R8]
    };
    let receiver = parameters[0];
    let returned = if image.format() == object::BinaryFormat::MachO {
        receiver
    } else {
        parameters[1]
    };
    let menu = named(MENU)?;
    let (vtable, _) = table(image, menu.start, references)?;
    let construct = unique(
        callers(references, vtable)
            .into_iter()
            .filter(|function| found[CONSTRUCT].contains_key(&function.start))
            .collect(),
        "表情视图构造",
    )?;
    let click = named(CLICK)?;
    let loader = named(PREVIEW)?.start;
    let extension = named(EXTENSION)?.start;
    let copy = named(COPY)?;
    let copy = if image.format() == object::BinaryFormat::MachO {
        copy
    } else {
        unique(
            containing_callback(image, references, copy.start)?,
            "回调所属函数",
        )?
    };
    let copy_body = x64::instructions(image, &copy)?;
    let copied: BTreeSet<_> = calls(&copy_body).map(|(_, target)| target).collect();
    let mut schedules = Vec::new();
    for function in found[EXPORT].values() {
        if containing_callback(image, references, function.start)?
            .iter()
            .any(|owner| copied.contains(&owner.start))
        {
            schedules.push(function.clone());
        }
    }
    let schedule = unique(schedules, "资源复制调度")?;
    let message_field = unique(
        copy_body
            .iter()
            .take_while(|op| !op.instruction().flow().is_call())
            .filter_map(|op| {
                let inst = op.instruction();
                match inst.mnemonic() {
                    Mnemonic::LEA if op.memory()?.base == receiver => {
                        Some(op.memory()?.displacement)
                    }
                    Mnemonic::ADD if inst.register(0) == Some(receiver) => {
                        Some(inst.immediate(1)? as i64)
                    }
                    _ => None,
                }
            })
            .collect(),
        "消息对象位置",
    )?;
    let menu_body = x64::instructions(image, &menu)?;
    let this = saved(&menu_body, receiver)?;
    let (size, check) = if image.format() == object::BinaryFormat::MachO {
        (16, Mnemonic::MOVZX)
    } else {
        (32, Mnemonic::CMP)
    };
    let info_field = unique(
        menu_body
            .windows(2)
            .filter_map(|window| {
                (window[0].instruction().code() == Code::MOV_GPR64_RM64
                    && window[0].memory().map(|m| m.base) == Some(this)
                    && window[1].instruction().mnemonic() == check
                    && window[1].memory().map(|m| m.base) == window[0].instruction().register(0)
                    && window[1].memory().map(|m| m.displacement) == Some(size))
                .then_some(window[0].memory()?.displacement)
            })
            .collect(),
        "表情信息位置",
    )?;
    let constructor = x64::instructions(image, &construct)?;
    let this = saved(&constructor, receiver)?;
    let info = unique(
        calls(&constructor)
            .filter_map(|(index, target)| {
                argument(&constructor, index, receiver)
                    .ok()
                    .filter(|argument| {
                        (argument.instruction().mnemonic() == Mnemonic::LEA
                            && argument.memory().map(|m| m.base) == Some(this)
                            && argument.memory().map(|m| m.displacement) == Some(info_field))
                            || (argument.instruction().mnemonic() == Mnemonic::ADD
                                && argument.instruction().immediate(1) == Some(info_field as u64))
                    })
                    .map(|_| target)
            })
            .filter(|target| {
                image.format() != object::BinaryFormat::MachO
                    || image
                        .function(*target)
                        .ok()
                        .flatten()
                        .and_then(|range| image.calls(&range).ok())
                        .is_some_and(|calls| {
                            calls.iter().any(|(_, call)| found[INFO].contains_key(call))
                        })
            })
            .collect(),
        "消息表情信息构造",
    )?;
    let mut workers = BTreeMap::new();
    for address in referenced(&x64::instructions(image, &schedule)?) {
        if let Ok(function) = function(image, address)
            && calls(&x64::instructions(image, &function)?).any(|(_, target)| target == extension)
        {
            workers.insert(function.start, function);
        }
    }
    let worker = unique(workers.into_values().collect(), "资源复制工作函数")?;
    let worker_body = x64::instructions(image, &worker)?;
    let temporary = &found[TEMP];
    let filename = unique(
        calls(&worker_body)
            .filter_map(|(_, target)| temporary.get(&target).cloned())
            .collect(),
        "复制文件命名函数",
    )?;
    let format_call = call(&worker_body, extension)?;
    let text = stack_argument(&worker_body, format_call, parameters[1])?;
    let utf8 = unique(
        calls(&worker_body[..format_call])
            .filter_map(|(index, target)| {
                stack_argument(&worker_body, index, returned)
                    .is_ok_and(|slot| slot == text)
                    .then_some(target)
            })
            .collect(),
        "资源路径文字转换",
    )?;
    let convert = named(CONVERT)?;
    let convert_body = x64::instructions(image, &convert)?;
    let encoder = unique(
        calls(&convert_body)
            .filter_map(|(index, target)| {
                argument(&convert_body, index, parameters[2])
                    .is_ok_and(|argument| {
                        argument.instruction().code() == Code::MOV_GPR32_IMM32
                            && argument.instruction().immediate(1) == Some(3)
                    })
                    .then_some(target)
            })
            .collect(),
        "WXGF 编码接口",
    )?;
    let encoder = function(image, encoder)?;
    let data_destroy = if image.format() == object::BinaryFormat::MachO {
        let mut destructors = BTreeSet::new();
        for (_, target) in calls(&x64::instructions(image, &encoder)?) {
            let Ok(function) = function(image, target) else {
                continue;
            };
            let body = x64::instructions(image, &function)?;
            let Some(owner) = body
                .iter()
                .take_while(|op| op.instruction().mnemonic() != Mnemonic::CALL)
                .find(|op| {
                    op.instruction().code() == Code::MOV_GPR64_RM64
                        && op.memory().map(|m| m.base) == Some(receiver)
                        && op.memory().map(|m| m.displacement) == Some(0)
                })
            else {
                continue;
            };
            if body.iter().any(|op| {
                op.instruction().modifiers().lock
                    && matches!(op.instruction().mnemonic(), Mnemonic::DEC | Mnemonic::SUB)
                    && op.memory().map(|m| m.base) == owner.instruction().register(0)
                    && op.memory().map(|m| m.displacement) == Some(0)
            }) && !body.iter().any(|op| {
                op.instruction().mnemonic() == Mnemonic::MOV
                    && op.instruction().memory_operand_index() == Some(0)
                    && !matches!(op.memory().map(|m| m.base), Some(R::RBP | R::RSP))
            }) {
                destructors.insert(target);
            }
        }
        unique(destructors.into_iter().collect(), "图像数据清理函数")?
    } else {
        unique(
            calls(&cleanup(image, &encoder, 0)?)
                .map(|(_, target)| target)
                .collect(),
            "图像数据清理函数",
        )?
    };
    let filename_call = call(&worker_body, filename.start)?;
    let check = unique(
        worker_body
            .windows(2)
            .enumerate()
            .filter_map(|(index, window)| {
                (window[0].instruction().mnemonic() == Mnemonic::TEST
                    && window[0].instruction().register(0) == Some(R::AL)
                    && window[0].instruction().register(1) == Some(R::AL)
                    && window[1].instruction().mnemonic() == Mnemonic::JZ
                    && window[1]
                        .instruction()
                        .near_branch_target()
                        .is_some_and(|t| {
                            worker_body[format_call].ip() < t && t < worker_body[filename_call].ip()
                        }))
                .then_some(index)
            })
            .collect(),
        "图片扩展名分支",
    )?;
    let image_check = calls(&worker_body[..check])
        .next_back()
        .ok_or("找不到图片类型检查")?;
    let (delegate, preview, loader) =
        super::preview_route(image, references, named(RECORD)?.start, loader, progress)?;
    let file_menu = unique(callers(references, named(DOWNLOAD)?.start), "文件消息菜单")?;
    let file_body = x64::instructions(image, &file_menu)?;
    let mut copy_tables = Vec::new();
    for table in tables(image, referenced(&file_body))? {
        let offset = if image.format() == object::BinaryFormat::MachO {
            48
        } else {
            16
        };
        let method = pointed(image, table + offset)?;
        if let Ok(function) = function(image, method)
            && calls(&x64::instructions(image, &function)?).any(|(_, target)| target == copy.start)
        {
            copy_tables.push(table);
        }
    }
    let copy_table = unique(copy_tables, "原生复制菜单回调")?;
    let table_index = unique(
        file_body
            .iter()
            .enumerate()
            .filter_map(|(index, op)| {
                (op.instruction().ip_relative_memory_address() == Some(copy_table)).then_some(index)
            })
            .collect(),
        "复制菜单回调构造",
    )?;
    let (copy_text, copy_blocked) = if image.format() == object::BinaryFormat::MachO {
        let text = unique(
            calls(&file_body[..table_index])
                .filter_map(|(index, _)| {
                    let next = file_body[index + 1..table_index].iter().find(|op| {
                        op.instruction().mnemonic() != Mnemonic::NOP
                            && !(op.instruction().mnemonic() == Mnemonic::MOV
                                && op.instruction().register(0).is_some()
                                && op.instruction().register(0) != Some(R::RAX)
                                && op.instruction().register(1) == Some(R::RAX))
                    })?;
                    (next.instruction().mnemonic() == Mnemonic::TEST
                        && next.instruction().register(0) == Some(R::RAX)
                        && next.instruction().register(1) == Some(R::RAX))
                    .then_some(index)
                })
                .collect(),
            "复制菜单文字",
        )?;
        let blocked = calls(&file_body[..text])
            .next_back()
            .ok_or("找不到复制菜单条件")?
            .1;
        (branch_target(&file_body[text])?, blocked)
    } else {
        (
            calls(&file_body[table_index..])
                .next()
                .ok_or("找不到复制菜单文字")?
                .1,
            calls(&file_body[..table_index])
                .next_back()
                .ok_or("找不到复制菜单条件")?
                .1,
        )
    };
    let wrapper = x64::instructions(image, &named(BUFFER)?)?;
    let readers = &found[READ];
    let (read_call, read) = unique(
        calls(&wrapper)
            .filter(|(_, target)| readers.contains_key(target))
            .collect(),
        "表情数据读取",
    )?;
    let key_slot = stack_argument(&wrapper, read_call, parameters[2])?;
    let key = unique(
        calls(&wrapper[..read_call])
            .filter_map(|(index, target)| {
                stack_argument(&wrapper, index, receiver)
                    .is_ok_and(|slot| slot == key_slot)
                    .then_some(target)
            })
            .collect(),
        "表情密钥获取",
    )?;
    let read_body = x64::instructions(image, &readers[&read])?;
    let mut caches: BTreeMap<u64, BTreeSet<bool>> = BTreeMap::new();
    for (index, target) in calls(&read_body) {
        let Ok(value) = argument(&read_body, index, parameters[2]) else {
            continue;
        };
        let inst = value.instruction();
        let value = match inst.mnemonic() {
            Mnemonic::XOR if inst.register(0) == inst.register(1) => Some(false),
            Mnemonic::MOV => inst.immediate(1).filter(|&n| n <= 1).map(|n| n != 0),
            _ => None,
        };
        if let Some(value) = value {
            caches.entry(target).or_default().insert(value);
        }
    }
    let cache = unique(
        caches
            .into_iter()
            .filter_map(|(target, values)| (values.len() == 2).then_some(target))
            .collect(),
        "表情缓存路径",
    )?;
    let metadata = named(INFO)?;
    let info_body = x64::instructions(image, &metadata)?;
    let text = image
        .sections()?
        .into_iter()
        .map(|(start, data)| start..start + data.len() as u64)
        .find(|range| range.contains(&metadata.start))
        .ok_or("找不到表情信息代码节")?;
    let mut paths = BTreeSet::new();
    for mut cursor in tables(image, referenced(&info_body))? {
        loop {
            let method = pointed(image, cursor)?;
            if !text.contains(&method) {
                break;
            }
            cursor += 8;
            let Ok(method) = function(image, method) else {
                continue;
            };
            let body = x64::decoder(image, &method)?
                .records()
                .map_while(std::result::Result::ok)
                .collect::<Vec<_>>();
            if calls(&body).filter(|(_, target)| *target == cache).count() == 1
                && body.iter().any(|op| {
                    op.instruction().code() == Code::CALL_NEAR_RM64
                        && op.instruction().memory_operand_index() == Some(0)
                        && op.instruction().ip_relative_memory_address().is_none()
                })
            {
                paths.insert(method.start);
            }
        }
    }
    let path = unique(paths.into_iter().collect(), "可用表情缓存路径")?;
    let path_body = x64::instructions(image, &function(image, path)?)?;
    let exists = unique(
        calls(&path_body)
            .filter_map(|(index, target)| {
                path_body[index + 1..]
                    .iter()
                    .find(|op| op.instruction().mnemonic() != Mnemonic::NOP)
                    .filter(|op| {
                        op.instruction().mnemonic() == Mnemonic::TEST
                            && op.instruction().register(0) == Some(R::AL)
                            && op.instruction().register(1) == Some(R::AL)
                    })
                    .map(|_| target)
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "资源路径检查",
    )?;
    let (string_destroy, shared_destroy, path_destroy, set_destroy) =
        if image.format() == object::BinaryFormat::MachO {
            let destination = stack_argument(&worker_body, filename_call, receiver)?;
            let copied = unique(
                calls(&worker_body)
                    .filter_map(|(index, _)| {
                        (argument(&worker_body, index, parameters[2]).is_ok_and(|op| {
                            op.instruction().code() == Code::MOV_GPR32_IMM32
                                && op.instruction().immediate(1) == Some(7)
                        }) && stack_argument(&worker_body, index, parameters[1])
                            .is_ok_and(|slot| slot == destination))
                        .then_some(index)
                    })
                    .collect(),
                "原生资源复制调用",
            )?;
            let formats = stack_argument(&worker_body, copied, R::R9)?;
            let landing = image
                .exception_sites(worker.start)?
                .into_iter()
                .find(|site| {
                    site.range.contains(&worker_body[copied].ip())
                        && site.action == 0
                        && site.landing != 0
                })
                .ok_or("找不到复制资源清理入口")?
                .landing;
            let imports = image.imports()?;
            let resume = imports
                .get("__Unwind_Resume")
                .ok_or("找不到异常继续展开入口")?;
            let mut pending = vec![position(&worker_body, landing)?];
            let mut seen = BTreeSet::new();
            let mut destructors = BTreeSet::new();
            while let Some(index) = pending.pop() {
                if !seen.insert(index) {
                    continue;
                }
                let op = &worker_body[index];
                if let Some(target) = op.call_target() {
                    if resume.contains(&target) {
                        continue;
                    }
                    if let Ok(slot) = stack_argument(&worker_body, index, receiver) {
                        destructors.insert((slot, target));
                    }
                }
                let inst = op.instruction();
                let flow = inst.flow();
                if flow.is_jump()
                    && let Some(target) = inst.near_branch_target().filter(|t| worker.contains(t))
                {
                    pending.push(position(&worker_body, target)?);
                }
                if (flow.kind == FlowKind::Next || flow.is_call() || flow.conditional)
                    && index + 1 < worker_body.len()
                {
                    pending.push(index + 1);
                }
            }
            let path = unique(
                destructors
                    .iter()
                    .filter_map(|&(slot, target)| (slot == destination).then_some(target))
                    .collect(),
                "路径清理函数",
            )?;
            let set = unique(
                destructors
                    .iter()
                    .filter_map(|&(slot, target)| (slot == formats).then_some(target))
                    .collect(),
                "图片格式集合清理函数",
            )?;
            let shared = unique(
                destructors
                    .into_iter()
                    .filter_map(|(slot, target)| {
                        (slot != destination && slot != formats).then_some(target)
                    })
                    .collect(),
                "资源结果清理函数",
            )?;
            (path, shared, path, set)
        } else {
            let states = image.exception_states(worker.start)?;
            let initial = states
                .iter()
                .rev()
                .find(|state| state.instruction <= worker_body[image_check.0].ip())
                .ok_or("找不到资源结果构造后的异常状态")?;
            let destination = states
                .iter()
                .find(|state| state.instruction > worker_body[filename_call].ip())
                .ok_or("找不到复制目标构造后的异常状态")?;
            let copied = unique(
                calls(&worker_body)
                    .filter_map(|(index, _)| {
                        worker_body[index + 1..]
                            .iter()
                            .find(|op| op.instruction().mnemonic() != Mnemonic::NOP)
                            .filter(|op| {
                                op.instruction().mnemonic() == Mnemonic::MOV
                                    && op.instruction().register(0) == Some(R::EBX)
                                    && op.instruction().register(1) == Some(R::EAX)
                            })
                            .map(|_| worker_body[index].ip())
                    })
                    .collect(),
                "原生资源复制调用",
            )?;
            let formats = states
                .iter()
                .rev()
                .find(|state| state.instruction <= copied)
                .ok_or("找不到图片格式集合的异常状态")?;
            let destructors = cleanup(image, &worker, initial.state)?;
            let destructors: Vec<_> = calls(&destructors).map(|(_, target)| target).collect();
            let [string_destroy, shared_destroy] = destructors[..] else {
                return Err("无法识别复制资源清理函数".into());
            };
            let path_destroy = unique(
                calls(&cleanup(image, &worker, destination.state)?)
                    .map(|(_, target)| target)
                    .collect(),
                "路径清理函数",
            )?;
            let set_destroy = unique(
                calls(&cleanup(image, &worker, formats.state)?)
                    .map(|(_, target)| target)
                    .collect(),
                "图片格式集合清理函数",
            )?;
            (string_destroy, shared_destroy, path_destroy, set_destroy)
        };
    let mut formats = BTreeSet::new();
    for (_, target) in calls(&x64::instructions(image, &named(FORMAT)?)?) {
        let Ok(function) = function(image, target) else {
            continue;
        };
        let header = x64::decoder(image, &function)?
            .records()
            .map_while(std::result::Result::ok)
            .collect::<Vec<_>>();
        if header.iter().any(|op| {
            op.instruction().mnemonic() == Mnemonic::CMP
                && op.instruction().immediate(1) == Some(0xff)
        }) && header.iter().any(|op| {
            op.instruction().mnemonic() == Mnemonic::CMP
                && op
                    .memory()
                    .is_some_and(|m| m.size == 1 && m.displacement == 1)
                && op
                    .instruction()
                    .immediate(1)
                    .is_some_and(|n| n as u8 == 0xd8)
        }) {
            formats.insert(target);
        }
    }
    let format = unique(formats.into_iter().collect(), "图片文件头识别")?;
    let mut writes = Vec::new();
    let length = if image.format() == object::BinaryFormat::MachO {
        8
    } else {
        16
    };
    for function in found[WRITE].values().cloned() {
        let body = x64::instructions(image, &function)?;
        let Ok(buffer) = saved(&body, parameters[1]) else {
            continue;
        };
        if body
            .iter()
            .take_while(|op| op.instruction().mnemonic() != Mnemonic::CALL)
            .any(|op| {
                op.instruction().code() == Code::MOV_RM32_GPR32
                    && op.memory().map(|m| m.base) == Some(R::RBP)
                    && op.instruction().register(1).map(|r| r.enclosing(Bits64))
                        == Some(parameters[2])
            })
            && body.iter().any(|op| {
                matches!(
                    op.instruction().code(),
                    Code::MOV_GPR32_RM32 | Code::MOV_GPR64_RM64
                ) && op.instruction().register(0).map(|r| r.enclosing(Bits64))
                    == Some(parameters[2])
                    && op.memory().map(|m| m.base) == Some(buffer)
                    && op.memory().map(|m| m.displacement) == Some(length)
            })
        {
            writes.push(function.start);
        }
    }
    let write = unique(writes, "图片缓冲写入")?;
    let mut extra_types = BTreeSet::new();
    for function in found[EXTRA].values() {
        for (table, _, offset) in slots(image, function.start, references)? {
            if offset == 0 {
                extra_types.insert(rtti(image, table)?.ok_or("找不到消息类型信息")?.0);
            }
        }
    }
    let (from, to, adjustment) = if image.format() == object::BinaryFormat::MachO {
        (R::RSI, R::RDX, R::ECX)
    } else {
        (R::R8, R::R9, R::EDX)
    };
    let casts = calls(&info_body)
        .filter_map(|(index, target)| {
            let source = literal(&info_body, index, from).ok()?;
            let destination = literal(&info_body, index, to).ok()?;
            let zero = argument(&info_body, index, adjustment).ok()?;
            (extra_types.contains(&destination)
                && zero.instruction().mnemonic() == Mnemonic::XOR
                && zero.instruction().register(1).map(|r| r.enclosing(Bits64))
                    == Some(adjustment.enclosing(Bits64)))
            .then_some((target, source))
        })
        .collect::<BTreeSet<_>>();
    let (cast, base_type) = unique(casts.into_iter().collect(), "表情消息类型转换")?;
    let types = calls(&info_body)
        .filter(|(_, target)| *target == cast)
        .filter_map(|(index, _)| {
            (literal(&info_body, index, from).ok() == Some(base_type))
                .then(|| literal(&info_body, index, to).ok())
                .flatten()
        })
        .collect::<BTreeSet<_>>();
    let candidates: BTreeMap<_, _> = types
        .iter()
        .flat_map(|&kind| callers(references, kind))
        .map(|function| (function.start, function))
        .collect();
    let mut getters = Vec::new();
    for candidate in candidates.into_values() {
        let body = x64::decoder(image, &candidate)?
            .records()
            .map_while(std::result::Result::ok)
            .collect::<Vec<_>>();
        if calls(&body).next().map(|(_, target)| target) != Some(cast) {
            continue;
        }
        let casts = calls(&body)
            .filter(|(_, target)| *target == cast)
            .collect::<Vec<_>>();
        let destinations = casts
            .iter()
            .filter_map(|(index, _)| {
                (literal(&body, *index, from).ok() == Some(base_type))
                    .then(|| literal(&body, *index, to).ok())
                    .flatten()
            })
            .collect::<BTreeSet<_>>();
        if casts.len() == types.len() && destinations == types {
            getters.push(candidate.start);
        }
    }
    let md5 = unique(getters, "消息表情 MD5 获取")?;
    Ok(Native {
        menu,
        view_table: vtable,
        copy,
        schedule,
        worker,
        convert,
        encoder,
        filename,
        click,
        delegate,
        preview,
        loader,
        info,
        info_field,
        message_field,
        copy_table,
        copy_text,
        copy_blocked,
        path,
        exists,
        path_destroy,
        string_destroy,
        shared_destroy,
        set_destroy,
        data_destroy,
        utf8,
        md5,
        key,
        read: named(SYNC_READ)?.start,
        image_check: image_check.1,
        format,
        extension,
        write,
        image_copy: named(IMAGE_COPY)?.start,
    })
}

fn position(body: &[Record], address: u64) -> Result<usize> {
    body.binary_search_by_key(&address, Record::ip)
        .map_err(|_| format!("找不到指令位置：{address:#x}").into())
}

fn epilogue(body: &[Record]) -> Result<usize> {
    let index = body
        .iter()
        .rposition(|op| {
            op.instruction().mnemonic() == Mnemonic::ADD
                && op.instruction().register(0) == Some(R::RSP)
        })
        .ok_or("找不到函数返回位置")?;
    if index >= 4 {
        let check = &body[index - 4..index];
        if check[0].instruction().mnemonic() == Mnemonic::MOV
            && check[0]
                .instruction()
                .ip_relative_memory_address()
                .is_some()
            && check[1].instruction().code() == Code::MOV_GPR64_RM64
            && check[1].memory().map(|m| m.base) == check[0].instruction().register(0)
            && check[2].instruction().mnemonic() == Mnemonic::CMP
            && check[2].memory().map(|m| m.base) == Some(R::RBP)
            && check[3].instruction().mnemonic() == Mnemonic::JNZ
        {
            return Ok(index - 4);
        }
    }
    Ok(index)
}

fn string_cleanups(image: &Image<'_>, body: &[Record], slot: i64) -> Result<Vec<Range<usize>>> {
    let mut result = Vec::new();
    for (index, window) in body.windows(3).enumerate() {
        let branch = if image.format() == object::BinaryFormat::Pe
            && window[0].instruction().code() == Code::MOV_GPR64_RM64
            && window[0].instruction().register(0) == Some(R::RAX)
            && window[0].memory().map(|m| m.base) == Some(R::RBP)
            && window[0].memory().map(|m| m.displacement) == Some(slot + 24)
            && window[1].instruction().mnemonic() == Mnemonic::CMP
            && window[1].instruction().register(0) == Some(R::RAX)
            && window[1].instruction().immediate(1) == Some(16)
            && window[2].instruction().mnemonic() == Mnemonic::JB
        {
            index + 2
        } else if image.format() == object::BinaryFormat::MachO
            && window[0].instruction().code() == Code::TEST_RM8_IMMB_F6R0
            && window[0].memory().map(|m| m.base) == Some(R::RBP)
            && window[0].memory().map(|m| m.displacement) == Some(slot)
            && window[0].instruction().immediate(1) == Some(1)
            && window[1].instruction().mnemonic() == Mnemonic::JZ
        {
            index + 1
        } else {
            continue;
        };
        let target = branch_target(&body[branch])?;
        let mut end = position(body, target)?;
        if end <= index {
            let Some(jump) = body[branch + 1..].iter().position(|op| {
                op.instruction().mnemonic() == Mnemonic::JMP
                    && op.instruction().near_branch_target() == Some(target)
            }) else {
                continue;
            };
            end = branch + 1 + jump;
        }
        result.push(index..end);
    }
    Ok(result)
}

fn compare(code: &mut Block, message: R, offset: i64) {
    x86!(code;
        cmp dword [{message} + {offset + 8}], 47;
        jz @ready;
        cmp dword [{message} + {offset + 8}], 49;
        jnz @ready;
        cmp dword [{message} + {offset + 12}], 8;
        @ready:;
    );
}

fn worker(image: &Image<'_>, native: &Native, references: &References) -> Result<Vec<Edit>> {
    let body = instructions(image, &native.worker)?;
    let image_check = call(&body, native.image_check)?;
    let format = call(&body, native.extension)?;
    let filename = call(&body, native.filename.start)?;
    let suffix = stack_argument(&body, filename, R::R8)?;
    let destination = stack_argument(&body, filename, R::RCX)?;
    let temporary = stack_argument(&body, format, R::RDX)?;
    let formats = stack_argument(&body, format, R::RCX)?;
    let utf8 = call(&body, native.utf8)?;
    let utf8_start = argument(&body, utf8, R::RCX)?
        .ip()
        .min(argument(&body, utf8, R::RDX)?.ip());
    let utf8_start = position(&body, utf8_start)?;
    let format_start = argument(&body, format, R::RCX)?
        .ip()
        .min(argument(&body, format, R::RDX)?.ip())
        .min(argument(&body, format, R::R8)?.ip());
    let format_start = position(&body, format_start)?;
    let check = body[image_check + 1..]
        .iter()
        .position(|op| {
            op.instruction().mnemonic() == Mnemonic::TEST
                && op.instruction().register(0) == Some(R::AL)
                && op.instruction().register(1) == Some(R::AL)
        })
        .map(|index| image_check + 1 + index)
        .ok_or("找不到图片类型检查结果")?;
    if body[check + 1].instruction().mnemonic() != Mnemonic::JZ || check + 2 >= utf8_start {
        return Err("无法识别图片格式处理分支".into());
    }
    for (slot, before) in [(suffix, image_check), (destination, format)] {
        if !body[..before].iter().any(|op| {
            op.instruction().code() == Code::MOV_RM64_IMM32
                && op.memory().map(|m| m.base) == Some(R::RBP)
                && op.memory().map(|m| m.displacement) == Some(slot + 24)
                && op.instruction().immediate(1) == Some(15)
        }) {
            return Err("无法识别图片后缀的内联存储".into());
        }
    }
    let owner = unique(
        body[..image_check]
            .iter()
            .filter_map(|op| {
                (op.instruction().mnemonic() == Mnemonic::MOV
                    && op.instruction().memory_operand_index() == Some(0)
                    && op.memory().map(|m| m.base) == Some(R::RBP)
                    && op.instruction().register(1) == Some(R::RDI))
                .then_some(op.memory()?.displacement)
            })
            .collect(),
        "资源结果对象存储",
    )?;
    let zero = unique(
        body[..image_check]
            .iter()
            .enumerate()
            .filter_map(|(index, op)| {
                (op.instruction().mnemonic() == Mnemonic::MOVUPS
                    && op.instruction().memory_operand_index() == Some(0)
                    && op.memory().map(|m| m.base) == Some(R::RCX)
                    && op.instruction().register(1) == Some(R::XMM0))
                .then_some(index)
            })
            .collect(),
        "资源结果所有权转移",
    )?;
    if body[image_check - 1].instruction().mnemonic() != Mnemonic::MOV
        || body[image_check - 1].instruction().register(0) != Some(R::RCX)
        || body[image_check - 1].instruction().register(1) != Some(R::R14)
    {
        return Err("无法识别复制消息参数".into());
    }
    let suffix_cleanup = string_cleanups(image, &body, suffix)?;
    let [initial, final_cleanup] = &suffix_cleanup[..] else {
        return Err("无法识别资源后缀清理".into());
    };

    let temporary_cleanup = unique(
        string_cleanups(image, &body, temporary)?,
        "资源路径文字清理",
    )?;
    let reset = unique(
        body.windows(3)
            .enumerate()
            .filter_map(|(index, window)| {
                (window[0].instruction().code() == Code::MOV_RM64_IMM32
                    && window[0].memory().map(|m| m.base) == Some(R::RBP)
                    && window[0].memory().map(|m| m.displacement) == Some(formats + 16)
                    && window[0].instruction().immediate(1) == Some(0)
                    && window[1].instruction().code() == Code::MOV_RM64_IMM32
                    && window[1].memory().map(|m| m.base) == Some(R::RBP)
                    && window[1].memory().map(|m| m.displacement) == Some(formats + 24)
                    && window[1].instruction().immediate(1) == Some(15)
                    && window[2].instruction().code() == Code::MOV_RM8_IMMB
                    && window[2].memory().map(|m| m.base) == Some(R::RBP)
                    && window[2].memory().map(|m| m.displacement) == Some(formats)
                    && window[2].instruction().immediate(1) == Some(0))
                .then_some(index)
            })
            .collect(),
        "已转移的图片格式临时值",
    )?;
    let states = image.exception_states(native.worker.start)?;
    let construction = states
        .iter()
        .find(|state| state.instruction > body[filename].ip())
        .ok_or("找不到复制目标构造后的异常状态")?
        .instruction;
    let construction = position(&body, construction)?;
    let copied = unique(
        body.windows(2)
            .enumerate()
            .filter_map(|(index, window)| {
                (window[0].instruction().mnemonic() == Mnemonic::TEST
                    && window[0].instruction().register(0) == Some(R::BL)
                    && window[0].instruction().register(1) == Some(R::BL)
                    && window[1].instruction().mnemonic() == Mnemonic::JZ)
                    .then_some(index)
            })
            .collect(),
        "资源复制完成检查",
    )?;
    let status = body[..copied]
        .iter()
        .rposition(|op| {
            op.instruction().mnemonic() == Mnemonic::MOV
                && op.instruction().register(0) == Some(R::EBX)
                && op.instruction().register(1) == Some(R::EAX)
        })
        .ok_or("找不到复制结果存储")?;
    let tail = body
        .iter()
        .rposition(|op| op.instruction().mnemonic() == Mnemonic::RET)
        .ok_or("找不到复制工作函数返回")?
        + 1;

    let suffix_drop = unique(
        string_cleanups(image, &body, destination)?,
        "默认图片后缀清理",
    )?;
    let ep = epilogue(&body)?;
    if body[tail..].iter().any(|op| {
        callers(references, op.ip())
            .iter()
            .any(|f| f.start != native.worker.start)
    }) {
        return Err("复制工作函数尾部仍有引用".into());
    }
    let targets = body[tail..].first().map(|op| op.ip()..native.worker.end);
    rewrite(image, &native.worker, &body, |i, code, labels| {
        if i == zero {
            let transfer = code.label();
            let ready = code.label();
            x86!(code; mov esi, -1;);
            compare(code, R::R14, 0);
            x86!(code;
                jnz @{transfer};
                xor esi, esi;
                movups [rbp + {owner}], xmm0;
                jmp @{ready};
                @{transfer}:;
            );
            code.push(&body[zero]).place(ready);
            return Ok(Some(i + 1));
        }
        if i == check {
            code.push(&body[check]);
            let skip = x64::target(labels, branch_target(&body[check + 1])?);
            x86!(code; jnz @prepare; test esi, esi; js @{skip}; @prepare:;);
            return Ok(Some(check + 2));
        }
        if i == check + 2 || i == utf8_start || i == format_start {
            let end = if i == check + 2 {
                utf8_start
            } else if i == utf8_start {
                format_start
            } else {
                initial.start
            };
            let sticker = code.label();
            x86!(code; test esi, esi; jns @{sticker};);
            for op in body[i..end]
                .iter()
                .filter(|op| op.instruction().mnemonic() != Mnemonic::NOP)
            {
                x64::emit(code, labels, op);
            }
            code.jmp(labels.label(if i == format_start { initial.end } else { end }))
                .place(sticker);
            if i == check + 2 {
                x86!(code; lea rcx, [rbp + {destination}]; call @{native.key};);
            } else if i == utf8_start {
                x86!(code; lea rcx, [rbp + {temporary}]; mov rdx, r14; call @{native.md5};);
            } else {
                let data_failed = code.label();
                let gif = code.label();
                let assigned = code.label();
                x86!(code;
                    cmp qword [rbp + {temporary + 16}], 0;
                    jz @{data_failed};
                    lea rcx, [rbp + {owner}];
                    lea rdx, [rbp + {temporary}];
                    lea r8, [rbp + {destination}];
                    xor r9d, r9d;
                    call @{native.read};
                    mov rbx, [rax];
                    test rbx, rbx;
                    jz @{data_failed};
                    mov rdx, [rbx + 16];
                    cmp rdx, 12;
                    jb @{data_failed};
                    mov rcx, rbx;
                    cmp qword [rbx + 24], 16;
                    cmovnb rcx, qword [rbx];
                    call @{native.format};
                    mov edx, 4;
                    xor r9d, r9d;
                    cmp eax, 7;
                    jnz @original;
                    inc esi;
                    jmp @{gif};
                    @original:;
                );
                let mut previous = "";
                for (kind, extension) in [
                    (1, ".jpg"),
                    (2, ".png"),
                    (4, ".bmp"),
                    (3, ".tiff"),
                    (5, ".heic"),
                    (6, ".heif"),
                    (8, ".webp"),
                ] {
                    let bytes = extension.as_bytes();
                    if extension.len() == 5 && previous.len() == 4 {
                        x86!(code; inc edx;);
                    }
                    if previous.as_bytes().get(..4) != Some(&bytes[..4]) {
                        x86!(code; mov ecx, {u32::from_le_bytes(bytes[..4].try_into()?)};);
                    }
                    if let Some(&last) = bytes.get(4)
                        && previous.as_bytes().get(4) != Some(&last)
                    {
                        x86!(code; mov r9b, {last};);
                    }
                    x86!(code; cmp eax, {kind}; jz @{assigned};);
                    previous = extension;
                }
                x86!(code;
                    mov rcx, rbx;
                    cmp qword [rbx + 24], 16;
                    cmovnb rcx, qword [rbx];
                    cmp dword [rcx], 0x3846_4947;
                    jnz @{data_failed};
                    cmp word [rcx + 4], 0x6137;
                    jz @{gif};
                    cmp word [rcx + 4], 0x6139;
                    jnz @{data_failed};
                    @{gif}: mov ecx, 0x6669_672e;
                    mov dl, 4;
                    xor r9d, r9d;
                    @{assigned}: mov [rbp + {formats}], ecx;
                    mov [rbp + {formats + 4}], r9b;
                    mov byte [rbp + {formats + 5}], 0;
                    mov [rbp + {formats + 16}], rdx;
                    mov qword [rbp + {formats + 24}], 15;
                    jmp @{labels.label(initial.end)};
                    @{data_failed}: xor ebx, ebx;
                    jmp @{labels.label(temporary_cleanup.start)};
                );
            }
            return Ok(Some(end));
        }
        if i == initial.start {
            return Ok(Some(initial.end));
        }
        if i == reset {
            return Ok(Some(i + 3));
        }
        if i == suffix_drop.start {
            x86!(code;
                lea rcx, [rbp + {destination}];
                call @{native.string_destroy};
                test rbx, rbx;
                jz @{labels.label(final_cleanup.start)};
            );
            return Ok(Some(suffix_drop.end));
        }
        for (start, end, slot, target) in [
            (
                temporary_cleanup.start,
                temporary_cleanup.end,
                temporary,
                native.string_destroy,
            ),
            (
                final_cleanup.start,
                final_cleanup.end,
                suffix,
                native.string_destroy,
            ),
            (final_cleanup.end, ep, owner, native.shared_destroy),
            (status + 1, copied, formats, native.set_destroy),
        ] {
            if i == start {
                x86!(code; lea rcx, [rbp + {slot}]; call @{target};);
                return Ok(Some(end));
            }
        }
        if i == construction {
            x86!(code;
                test esi, esi;
                js @original;
                lea rcx, [rbp + {destination}];
                mov rdx, rbx;
                mov r8d, 1;
                call @{native.write};
                cdqe;
                cmp rax, qword [rbx + 16];
                setz bl;
                jnz @{labels.label(copied)};
                test esi, esi;
                jz @{labels.label(copied)};
                lea rcx, [rbp + {destination}];
                mov rdx, rcx;
                mov r8d, 92;
                mov r9d, esi;
                call @{native.image_copy};
                mov bl, al;
                jmp @{labels.label(copied)};
                @original:;
            );

            x64::emit(code, labels, &body[i]);
            return Ok(Some(i + 1));
        }
        if i == tail {
            return Ok(Some(body.len()));
        }
        if let Some(range) = &targets
            && body[i]
                .instruction()
                .near_branch_target()
                .is_some_and(|a| range.contains(&a))
        {
            return Err("复制工作函数尾部仍有引用".into());
        }
        Ok(None)
    })
}

fn external(image: &Image<'_>, address: u64) -> Result<Vec<u64>> {
    let range = function(image, address)?;
    let targets = x64::decoder(image, &range)?
        .flatten()
        .filter_map(|i| {
            let target = i.near_branch_target()?;
            (matches!(i.mnemonic(), Mnemonic::CALL | Mnemonic::JMP) && !range.contains(&target))
                .then_some(target)
        })
        .collect::<Vec<_>>();
    if targets.is_empty() {
        return Err("找不到内存释放调用".into());
    }
    Ok(targets)
}

fn compact_data(
    image: &Image<'_>,
    range: &Range<u64>,
    body: &[Record],
    destroy: u64,
    mut change: impl FnMut(usize, &mut Block, &EntryMap) -> Result<Option<usize>>,
) -> Result<Vec<Edit>> {
    let targets = external(image, destroy)?;
    let receiver = if image.format() == object::BinaryFormat::MachO {
        R::RDI
    } else {
        R::RCX
    };
    rewrite(image, range, body, |index, code, labels| {
        if let Some(end) = change(index, code, labels)? {
            return Ok(Some(end));
        }
        let Some([load, test, branch, ..]) = body.get(index..) else {
            return Ok(None);
        };
        let Some(reg) = load.instruction().register(0) else {
            return Ok(None);
        };
        if load.instruction().code() != Code::MOV_GPR64_RM64
            || load.instruction().memory_operand_index() != Some(1)
            || test.instruction().mnemonic() != Mnemonic::TEST
            || !test.instruction().operands().eq([reg.into(); 2])
            || branch.instruction().mnemonic() != Mnemonic::JZ
        {
            return Ok(None);
        }
        let target = branch_target(branch)?;
        let mut end = position(body, target)?;
        if end <= index {
            let Some(jump) = body[index + 3..].iter().position(|op| {
                op.instruction().mnemonic() == Mnemonic::JMP
                    && op.instruction().near_branch_target() == Some(target)
            }) else {
                return Ok(None);
            };
            end = index + 4 + jump;
        }
        let cleanup = &body[index..end];
        if cleanup
            .iter()
            .filter_map(Op::call_target)
            .ne(targets.iter().copied())
        {
            return Ok(None);
        }
        let saved = cleanup.iter().find_map(|op| {
            let inst = op.instruction();
            (inst.mnemonic() == Mnemonic::MOV && inst.register(1) == Some(R::EAX))
                .then_some((op, inst.register(0)?))
        });
        if let Some((save, _)) = saved {
            code.push(save);
        }
        let field = load.memory().ok_or("找不到图像数据地址")?.with_size(0);
        x86!(code; lea {receiver}, {field}; call @{destroy};);
        if let Some((_, reg)) = saved {
            code.push(Instruction::new(
                Code::MOV_GPR32_RM32,
                &[R::EAX.into(), reg.into()],
            )?);
        }
        if body[end - 1].instruction().mnemonic() == Mnemonic::JMP {
            x64::emit(code, labels, &body[end - 1]);
        }
        Ok(Some(end))
    })
}

fn encoder(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let body = instructions(image, &native.encoder)?;
    let macos = image.format() == object::BinaryFormat::MachO;
    let (parameter, register) = if macos {
        (R::EDX, R::XMM0)
    } else {
        (R::R8D, R::XMM6)
    };
    let guard = unique(
        body.array_windows()
            .enumerate()
            .filter_map(|(i, [test, branch])| {
                let t = test.instruction();
                (t.code() == Code::CMP_RM32_IMMB
                    && t.register(0) == Some(parameter)
                    && t.immediate(1) == Some(3)
                    && branch.instruction().mnemonic() == Mnemonic::JNZ)
                    .then_some(i)
            })
            .collect(),
        "WXGF 输出格式条件",
    )?;
    let options = body
        .iter()
        .enumerate()
        .filter_map(|(i, op)| {
            let v = op.instruction();
            (v.mnemonic() == Mnemonic::MOVAPS
                && v.register(0) == Some(register)
                && v.ip_relative_memory_address().is_some())
            .then_some(i)
        })
        .collect::<Vec<_>>();
    let &first = options.first().ok_or("找不到 WXGF 编码选项")?;
    let saved = if macos {
        let store = &body[first + 1];
        let slot = stack(store)
            .filter(|_| {
                store.instruction().mnemonic() == Mnemonic::MOVAPS
                    && store.instruction().register(1) == Some(R::XMM0)
            })
            .ok_or("无法识别 WXGF 编码选项存储")?;
        if options.iter().any(|&i| {
            body[i].instruction().ip_relative_memory_address()
                != body[first].instruction().ip_relative_memory_address()
        }) {
            return Err("WXGF 编码选项不一致".into());
        }
        Some(slot)
    } else {
        if options.len() != 1 {
            return Err("无法唯一定位 WXGF 编码选项".into());
        }
        None
    };
    let fail = branch_target(&body[guard + 1])?;
    compact_data(
        image,
        &native.encoder,
        &body,
        native.data_destroy,
        |i, code, labels| {
            if i == guard {
                code.push(&body[first]).push(&body[guard]);
                x86!(code;
                    jz @ready;
                    cmp {parameter}, 1;
                    jnz @{x64::target(labels,fail)};
                    mov eax, 3;
                    movd {register}, eax;
                    @ready:;
                );
                if macos {
                    code.push(&body[first + 1]);
                }
                return Ok(Some(guard + 2));
            }
            if i == first {
                return Ok(Some(first + 1 + usize::from(macos)));
            }
            if let Some(slot) = saved
                && options.contains(&i)
            {
                x86!(code; movaps xmm0, [rbp + {slot}];);
                return Ok(Some(i + 1));
            }
            Ok(None)
        },
    )
}

fn convert(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let body = instructions(image, &native.convert)?;
    let macos = image.format() == object::BinaryFormat::MachO;
    let destination = if macos {
        saved(&body, R::RSI)?
    } else {
        if !body
            .iter()
            .take_while(|op| !op.instruction().flow().is_call())
            .any(|op| {
                op.instruction().mnemonic() == Mnemonic::MOV
                    && op
                        .instruction()
                        .operands()
                        .eq([R::RDI.into(), R::RDX.into()])
            })
        {
            return Err("无法识别图像转换目标路径".into());
        }
        R::RDI
    };
    let format = if macos { R::EDX } else { R::R8D };
    let parameter = argument(&body, call(&body, native.encoder.start)?, format)?;
    if parameter.instruction().code() != Code::MOV_GPR32_IMM32
        || parameter.instruction().immediate(1) != Some(3)
    {
        return Err("无法识别图像转换格式参数".into());
    }
    compact_data(
        image,
        &native.convert,
        &body,
        native.data_destroy,
        |i, code, _| {
            if body[i].ip() != parameter.ip() {
                return Ok(None);
            }
            code.push(parameter);
            let ready = code.label();
            if macos {
                x86!(code;
                    movzx r9d, byte [{destination}];
                    shr r9d, 1;
                    cmovb r9, [{destination} + 8];
                    lea rax, [{destination} + 1];
                    cmovb rax, [{destination} + 16];
                    cmp r9, 4;
                    jb @{ready};
                );
            } else {
                x86!(code;
                    mov r9, [rdi + 16];
                    cmp r9, 4;
                    jb @{ready};
                    mov rax, rdi;
                    cmp qword [rdi + 24], 16;
                    cmovnb rax, [rdi];
                );
            }
            x86!(code;
                mov eax, [rax + r9*1 - 4];
                or eax, 0x2020_2000;
                cmp eax, 0x6669_672e;
                jnz @{ready};
                mov {format}, 1;
                @{ready}:;
            );
            Ok(Some(i + 1))
        },
    )
}

fn compact_string(
    image: &Image<'_>,
    function: &Range<u64>,
    body: &[Record],
    target: u64,
    mut change: impl FnMut(usize, &mut Block, &EntryMap) -> Result<Option<usize>>,
) -> Result<Vec<Edit>> {
    let macos = image.format() == object::BinaryFormat::MachO;
    let frees = if macos {
        external(image, target)?
    } else {
        Vec::new()
    };
    let slots = body
        .iter()
        .filter_map(|op| {
            let slot = stack(op)?;
            let inst = op.instruction();
            match (macos, inst.code()) {
                (true, Code::TEST_RM8_IMMB_F6R0) if inst.immediate(1) == Some(1) => Some(slot),
                (false, Code::MOV_GPR64_RM64) if inst.register(0) == Some(R::RAX) => {
                    Some(slot - 24)
                }
                _ => None,
            }
        })
        .collect::<BTreeSet<_>>();
    let mut releases = BTreeMap::new();
    for slot in slots {
        for range in string_cleanups(image, body, slot)? {
            let seq = &body[range.clone()];
            let reusable = if macos {
                seq.iter()
                    .filter_map(Op::call_target)
                    .eq(frees.iter().copied())
            } else {
                seq.iter().any(|op| {
                    op.instruction().mnemonic() == Mnemonic::LEA
                        && op.instruction().register(0) == Some(R::RDX)
                        && op
                            .memory()
                            .is_some_and(|m| m.base == R::RAX && m.displacement == 1)
                })
            };
            if reusable {
                releases.insert(range.start, (range.end, slot));
            }
        }
    }
    let (&last, _) = releases
        .last_key_value()
        .ok_or("找不到可复用的字符串清理")?;
    let receiver = if macos { R::RDI } else { R::RCX };
    rewrite(image, function, body, |i, code, labels| {
        if (macos || i == last)
            && let Some(&(end, slot)) = releases.get(&i)
        {
            x86!(code; lea {receiver}, [rbp + {slot}]; call @{target};);
            return Ok(Some(end));
        }
        change(i, code, labels)
    })
}

fn schedule(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let body = instructions(image, &native.schedule)?;
    let exists = call(&body, native.exists)?;
    let test = body[exists + 1..]
        .iter()
        .position(|op| op.instruction().mnemonic() == Mnemonic::TEST)
        .map(|index| exists + 1 + index)
        .ok_or("找不到资源路径检查结果")?;
    if !body[test].instruction().operands().eq([R::AL.into(); 2])
        || body[test + 1].instruction().mnemonic() != Mnemonic::JZ
    {
        return Err("无法识别资源路径检查分支".into());
    }
    let mut skip = None;
    let reg = if image.format() == object::BinaryFormat::MachO {
        let (path_call, path_target) = calls(&body[..exists])
            .next_back()
            .ok_or("找不到消息资源路径调用")?;
        let setup = argument(&body, path_call, R::RDI)?;
        let dst = argument(
            &body,
            position(&body, setup.ip())?,
            setup
                .instruction()
                .register(1)
                .ok_or("找不到路径初始化参数")?,
        )?;
        let start = position(&body, dst.ip())?
            .checked_sub(4)
            .ok_or("找不到路径初始化")?;
        let init = &body[start..start + 4];
        let callee = instructions(image, &function(image, path_target)?)?;
        let duplicate = |seq: &[Record], base: R, offset: i64| -> Option<(u64, &[u8])> {
            let [constant, store, vector, write] = seq else {
                return None;
            };
            if constant.instruction().code() != Code::MOV_GPR64_IMM64
                || store.instruction().code() != Code::MOV_RM64_GPR64
                || store.instruction().register(1) != constant.instruction().register(0)
                || store.memory()?.base != base
                || store.memory()?.displacement != offset + 16
                || vector.instruction().mnemonic() != Mnemonic::MOVAPS
                || !matches!(
                    write.instruction().mnemonic(),
                    Mnemonic::MOVAPS | Mnemonic::MOVUPS
                )
                || write.instruction().memory_operand_index() != Some(0)
                || write.instruction().register(1) != vector.instruction().register(0)
                || write.memory()?.base != base
                || write.memory()?.displacement != offset
            {
                return None;
            }
            Some((
                constant.instruction().immediate(1)?,
                image
                    .data(vector.instruction().ip_relative_memory_address()?, 16)
                    .ok()?,
            ))
        };
        let before = calls(&callee).next().ok_or("找不到路径构造")?.0;
        if dst.instruction().mnemonic() != Mnemonic::LEA
            || setup.instruction().mnemonic() != Mnemonic::MOV
            || !stack(dst)
                .and_then(|slot| duplicate(init, R::RBP, slot))
                .is_some_and(|values| {
                    callee[..before]
                        .windows(4)
                        .any(|seq| duplicate(seq, R::RDI, 0) == Some(values))
                })
        {
            return Err("路径构造没有相同的初始值".into());
        }
        skip = Some(start);
        let message = argument(&body, path_call, R::RSI)?.instruction();
        message
            .register(1)
            .filter(|r| {
                message.mnemonic() == Mnemonic::MOV
                    && matches!(*r, R::RBX | R::R12 | R::R13 | R::R14 | R::R15)
            })
            .ok_or("找不到资源消息的保存寄存器")?
    } else {
        R::RDI
    };
    let failure = branch_target(&body[test + 1])?;
    rewrite(image, &native.schedule, &body, |i, code, labels| {
        if skip == Some(i) {
            return Ok(Some(i + 4));
        }
        if i != test {
            return Ok(None);
        }
        code.push(&body[test])
            .branch(Mnemonic::JNZ, labels.label(test + 2));
        compare(code, reg, 0);
        code.branch(Mnemonic::JNZ, x64::target(labels, failure));
        Ok(Some(test + 2))
    })
}

fn filename(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let body = instructions(image, &native.filename)?;
    let branch = unique(
        body.array_windows()
            .enumerate()
            .filter_map(|(i, [op, branch])| {
                let inst = op.instruction();
                (inst.code() == Code::CMP_RM64_IMMB
                    && inst.register(0) == Some(R::RAX)
                    && inst.immediate(1) == Some(3)
                    && branch.instruction().mnemonic() == Mnemonic::JZ)
                    .then_some(i)
            })
            .collect(),
        "图片文件命名分支",
    )?;
    if image.format() == object::BinaryFormat::MachO {
        let this = saved(&body, R::RSI)?;
        let load = unique(
            body[..branch]
                .iter()
                .enumerate()
                .filter_map(|(i, op)| {
                    let inst = op.instruction();
                    if inst.code() != Code::CMP_RM64_IMMB || inst.immediate(1) != Some(49) {
                        return None;
                    }
                    let load = argument(&body, i, inst.register(0)?).ok()?;
                    (load.instruction().code() == Code::MOV_GPR32_RM32
                        && load.memory()?.base == this
                        && load.memory()?.displacement == 8)
                        .then_some(load)
                })
                .collect(),
            "文件名的消息类型",
        )?;
        let reg = load
            .instruction()
            .register(0)
            .ok_or("找不到文件名类型寄存器")?;
        return compact_string(
            image,
            &native.filename,
            &body,
            native.string_destroy,
            |i, code, _| {
                if body[i].ip() != load.ip() {
                    return Ok(None);
                }
                code.push(load);
                compare(code, this, 0);
                x86!(code; jnz @regular; mov {reg}, 3; @regular:;);
                Ok(Some(i + 1))
            },
        );
    }
    let (message, start) = unique(
        body[..branch]
            .array_windows()
            .filter_map(|[load, cmp, jump]| {
                (load.instruction().code() == Code::MOV_GPR32_RM32
                    && load.instruction().register(0) == Some(R::EAX)
                    && load.memory()?.displacement == 8
                    && cmp.instruction().code() == Code::CMP_RM64_IMMB
                    && cmp.instruction().register(0) == Some(R::RAX)
                    && cmp.instruction().immediate(1) == Some(49)
                    && jump.instruction().mnemonic() == Mnemonic::JNZ)
                    .then_some((
                        load.memory()?.base,
                        jump.instruction().near_branch_target()?,
                    ))
            })
            .collect(),
        "消息类型合成",
    )?;
    let start = position(&body, start)?;
    let success = branch_target(&body[branch + 1])?;
    compact_string(
        image,
        &native.filename,
        &body,
        native.string_destroy,
        |i, code, labels| {
            if i != start {
                return Ok(None);
            }
            compare(code, message, 0);
            code.branch(Mnemonic::JZ, x64::target(labels, success));
            x64::emit(code, labels, &body[i]);
            Ok(Some(i + 1))
        },
    )
}

fn clipboard(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let body = instructions(image, &native.copy)?;
    let check = call(&body, native.image_check)?;
    let macos = image.format() == object::BinaryFormat::MachO;
    let receiver = if macos { R::RDI } else { R::RCX };
    let source = unique(
        body[..check]
            .iter()
            .enumerate()
            .filter_map(|(index, op)| {
                let i = op.instruction();
                let address = i.mnemonic() == Mnemonic::LEA
                    && op.memory().is_some_and(|m| {
                        m.base == receiver
                            && m.index == R::INVALID
                            && m.displacement == native.message_field
                    });
                let offset = i.mnemonic() == Mnemonic::ADD
                    && i.register(0) == Some(receiver)
                    && i.immediate(1) == Some(native.message_field as u64);
                (address || offset).then_some(index)
            })
            .collect(),
        "剪贴板的消息参数",
    )?;
    let result = body[check + 1].instruction();
    let reg = result
        .register(0)
        .filter(|_| {
            result.mnemonic() == Mnemonic::MOV && matches!(result.register(1), Some(R::AL | R::EAX))
        })
        .ok_or("无法识别剪贴板图片标志")?;
    let flag = body[check + 2..]
        .iter()
        .find_map(|op| {
            let i = op.instruction();
            let src = i.register(1)?;
            (i.code() == Code::MOV_RM8_GPR8
                && i.memory_operand_index() == Some(0)
                && src.enclosing(Bits64) == reg.enclosing(Bits64))
            .then_some(src)
        })
        .ok_or("找不到复制回调的图片标志")?;
    let kind = if macos {
        let dispatch = instructions(image, &native.delegate)?;
        let slots = dispatch
            .array_windows()
            .filter_map(|[call, cmp]| {
                (call.instruction().code() == Code::CALL_NEAR_RM64
                    && cmp.instruction().code() == Code::CMP_RM32_IMMB
                    && cmp.instruction().register(0) == Some(R::EAX)
                    && cmp.instruction().immediate(1) == Some(10))
                .then_some(call.memory()?.displacement)
            })
            .collect::<BTreeSet<_>>();
        let slot = unique(slots.into_iter().collect(), "图片预览的聊天项类型调用")?;
        let method = pointed(
            image,
            native
                .view_table
                .checked_add_signed(slot)
                .ok_or("找不到类型方法")?,
        )?;
        let getter = instructions(image, &function(image, method)?)?;
        Some(unique(
            getter
                .iter()
                .take_while(|op| op.instruction().mnemonic() != Mnemonic::RET)
                .filter_map(|op| {
                    let inst = op.instruction();
                    let mem = op.memory()?;
                    (inst.code() == Code::MOV_GPR32_RM32
                        && inst.register(0) == Some(R::EAX)
                        && mem.base == receiver
                        && mem.index == R::INVALID)
                        .then_some(mem.displacement)
                })
                .collect(),
            "聊天项类型字段",
        )?)
    } else {
        None
    };
    let mut cleanup = None;
    if macos {
        // Release the clipboard callback's temporary owner with its own unwind destructor.
        let returned = epilogue(&body)?;
        let original_drop = x64::instructions(image, &function(image, native.shared_destroy)?)?;
        let release = original_drop
            .iter()
            .find(|op| op.instruction().code() == Code::JMP_RELBRD)
            .and_then(|op| op.instruction().near_branch_target());
        if let Some(release) = release {
            let cleanups = calls(&body[returned..])
                .filter_map(|(index, t)| {
                    stack_argument(&body, returned + index, R::RDI)
                        .ok()
                        .map(|slot| (slot, t))
                })
                .collect::<Vec<_>>();
            for (index, w) in body[..returned].windows(13).enumerate() {
                let Some(slot) = stack(&w[0]).map(|v| v - 8) else {
                    continue;
                };
                let reg = w[0].instruction().register(0);
                if w[0].instruction().code() != Code::MOV_GPR64_RM64
                    || w[0].memory().map(|m| m.base) != Some(R::RBP)
                    || w[1].instruction().mnemonic() != Mnemonic::TEST
                    || w[1].instruction().register(0) != reg
                    || w[1].instruction().register(1) != reg
                    || w[2].instruction().mnemonic() != Mnemonic::JZ
                    || w[2].instruction().near_branch_target() != Some(w[12].ip())
                    || w[3].instruction().mnemonic() != Mnemonic::MOV
                    || w[3].instruction().register(0) != Some(R::RAX)
                    || w[3].instruction().immediate(1) != Some(u64::MAX)
                    || w[4].instruction().mnemonic() != Mnemonic::XADD
                    || !w[4].instruction().modifiers().lock
                    || w[4].memory().map(|m| m.base) != reg
                    || w[4].memory().map(|m| m.displacement) != Some(8)
                    || w[4].instruction().register(1) != Some(R::RAX)
                    || w[5].instruction().mnemonic() != Mnemonic::TEST
                    || w[5].instruction().register(0) != Some(R::RAX)
                    || w[5].instruction().register(1) != Some(R::RAX)
                    || w[6].instruction().mnemonic() != Mnemonic::JNZ
                    || w[6].instruction().near_branch_target() != Some(w[12].ip())
                {
                    continue;
                }
                if w[7].instruction().code() != Code::MOV_GPR64_RM64
                    || w[7].instruction().register(0) != Some(R::RAX)
                    || w[7].memory().map(|m| m.base) != reg
                    || w[7].memory().map(|m| m.displacement) != Some(0)
                    || [8, 10].iter().any(|&i| {
                        w[i].instruction().mnemonic() != Mnemonic::MOV
                            || w[i].instruction().register(0) != Some(R::RDI)
                            || w[i].instruction().register(1) != reg
                    })
                    || w[9].instruction().code() != Code::CALL_NEAR_RM64
                    || w[9].memory().map(|m| m.base) != Some(R::RAX)
                    || w[9].memory().map(|m| m.displacement) != Some(16)
                    || w[12].instruction().mnemonic() != Mnemonic::MOV
                    || w[12].instruction().register(0) != reg
                    || w[12].memory().map(|m| m.base) == reg
                {
                    continue;
                }
                let end = index + 12;
                if !calls(&body[index..end]).any(|(_, t)| t == release) {
                    continue;
                }
                let Some((_, target)) = cleanups.iter().find(|(s, _)| *s == slot) else {
                    continue;
                };
                let drop = x64::instructions(image, &function(image, *target)?)?;
                if drop.len() != original_drop.len()
                    || !drop.iter().zip(&original_drop).all(|(a, b)| {
                        let (a, b) = (a.instruction(), b.instruction());
                        if a.flow().conditional
                            && b.flow().conditional
                            && a.flow().is_jump()
                            && b.flow().is_jump()
                        {
                            a.mnemonic() == b.mnemonic()
                                && a.near_branch_target().map(|t| t.wrapping_sub(*target))
                                    == b.near_branch_target()
                                        .map(|t| t.wrapping_sub(native.shared_destroy))
                        } else {
                            a == b
                        }
                    })
                {
                    continue;
                }
                cleanup = Some((index, end, slot, *target));
                break;
            }
        }
    }
    rewrite(image, &native.copy, &body, |i, code, _| {
        if i == source {
            if let Some(kind) = kind {
                let base = body[source]
                    .instruction()
                    .register(0)
                    .ok_or("找不到剪贴板消息寄存器")?;
                code.push(&body[source]);
                x86!(code; cmp dword [{base} + {kind - native.message_field}], 22; setz {flag};);
            } else {
                x86!(code; lea rax, [rip + @{native.view_table}]; cmp [{receiver}], rax; setz {flag};);
                code.push(&body[source]);
            }
        } else if i == check + 1 {
            if result.register(1) == Some(R::AL) {
                x86!(code; or {flag}, al;);
            } else {
                x86!(code; or al, {flag};);
                code.push(&body[i]);
            }
        } else if let Some((start, end, slot, target)) = cleanup
            && i == start
        {
            x86!(code; lea rdi, [rbp + {slot}]; call @{target};);
            return Ok(Some(end));
        } else {
            return Ok(None);
        }
        Ok(Some(i + 1))
    })
}

fn empty(image: &Image<'_>, address: u64) -> Result<bool> {
    let mut decoder = Decoder::new(Bits64, image.data(address, 16)?, address);
    let Ok(mut first) = decoder.decode() else {
        return Ok(false);
    };
    if first.code() == Code::PUSH_GPR64_50 && first.register(0) == Some(R::RBP) {
        let (Ok(frame), Ok(leave), Ok(ret)) =
            (decoder.decode(), decoder.decode(), decoder.decode())
        else {
            return Ok(false);
        };
        if frame.mnemonic() != Mnemonic::MOV
            || !frame.operands().eq([R::RBP.into(), R::RSP.into()])
            || leave.code() != Code::POP_GPR64_58
            || leave.register(0) != Some(R::RBP)
        {
            return Ok(false);
        }
        first = ret;
    }
    Ok(first.mnemonic() == Mnemonic::RET)
}

fn menu(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let body = instructions(image, &native.menu)?;
    let macos = image.format() == object::BinaryFormat::MachO;
    let this = if macos { saved(&body, R::RDI)? } else { R::RSI };
    let table = unique(tables(image, referenced(&body))?, "表情菜单回调")?;
    let table_index = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                (op.instruction().ip_relative_memory_address() == Some(table)).then_some(index)
            })
            .collect(),
        "表情菜单回调构造",
    )?;
    let callback = &body[table_index + 1];
    if callback.instruction().mnemonic() != Mnemonic::MOV
        || callback.memory().map(|m| m.base) != Some(R::RBP)
        || callback.instruction().register(1) != Some(R::RAX)
    {
        return Err("无法识别表情菜单回调存储".into());
    }
    let storage = stack(callback).ok_or("找不到表情菜单回调存储")?;
    let action_register = if macos { R::ESI } else { R::EDX };
    let action = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                (op.instruction().code() == Code::MOV_GPR32_IMM32
                    && op.instruction().register(0) == Some(action_register)
                    && op.instruction().immediate(1) == Some(0x3f9))
                .then_some(index)
            })
            .collect(),
        "添加表情菜单项",
    )?;
    let append = calls(&body[action..])
        .next()
        .map(|(index, _)| action + index)
        .ok_or("找不到表情菜单添加调用")?;
    let role_register = if macos { R::RCX } else { R::R9 };
    let role_slot = stack_argument(&body, append, role_register)?;
    let role = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, op)| {
                (op.instruction().code() == Code::MOV_RM32_IMM32
                    && op.memory().map(|m| m.base) == Some(R::RBP)
                    && op.memory().map(|m| m.displacement) == Some(role_slot)
                    && op.instruction().immediate(1) == Some(11))
                .then_some(index)
            })
            .collect(),
        "表情菜单类型",
    )?;
    let (text, text_getter) = if macos {
        let copy = x64::instructions(image, &function(image, native.copy_text)?)?;
        let catalog = copy
            .iter()
            .find_map(|op| op.instruction().ip_relative_memory_address())
            .ok_or("找不到菜单文字目录")?;
        let mut labels = Vec::new();
        for (index, target) in calls(&body[..role]) {
            let Ok(range) = function(image, target) else {
                continue;
            };
            if x64::decoder(image, &range)?
                .flatten()
                .find_map(|op| op.ip_relative_memory_address())
                == Some(catalog)
            {
                labels.push((index, target));
            }
        }
        unique(labels, "表情菜单文字")?
    } else {
        calls(&body[role..])
            .next()
            .map(|(index, target)| (role + index, target))
            .ok_or("找不到表情菜单文字")?
    };
    let returned = if macos {
        body[epilogue(&body)?].ip()
    } else {
        body.iter()
            .rfind(|op| op.instruction().code() == Code::JMP_RELBRD)
            .and_then(|op| op.instruction().near_branch_target())
            .ok_or("找不到菜单构造返回")?
    };
    let finish = body
        .iter()
        .enumerate()
        .skip(append + 1)
        .rfind(|(_, op)| {
            op.instruction().code() == Code::JMP_RELBRD
                && op.instruction().near_branch_target() == Some(returned)
        })
        .map(|(index, _)| index)
        .ok_or("找不到菜单构造返回")?;
    let (initialize, context, context_start) = if macos {
        let input = saved(&body, R::RSI)?;
        let context = unique(
            calls(&body[..table_index])
                .filter_map(|(index, _)| {
                    argument(&body, index, R::RDI)
                        .ok()
                        .filter(|op| {
                            op.instruction().code() == Code::MOV_GPR64_RM64
                                && op.memory().map(|m| m.base) == Some(input)
                                && op.memory().map(|m| m.displacement) == Some(0)
                        })
                        .map(|_| index)
                })
                .collect(),
            "菜单上下文",
        )?;
        let context_start = position(&body, argument(&body, context, R::RDI)?.ip())?;
        let mut inherited = Vec::new();
        for (index, target) in calls(&body[..context]) {
            if empty(image, target)? {
                inherited.push(index);
            }
        }
        let inherited = unique(inherited, "继承菜单调用")?;
        let initialize = body[..inherited]
            .iter()
            .position(|op| {
                op.instruction().code() == Code::MOV_GPR64_RM64
                    && op.memory().map(|m| m.base) == Some(input)
                    && op.memory().map(|m| m.displacement) == Some(8)
            })
            .ok_or("找不到继承菜单参数初始化")?;
        (initialize..context_start, context, context_start)
    } else {
        let mut inherited = Vec::new();
        for (index, target) in calls(&body[..table_index]) {
            let bytes = image.data(target, 16)?;
            if Decoder::new(Bits64, bytes, target)
                .records()
                .flatten()
                .any(|op| {
                    op.instruction().code() == Code::MOV_GPR64_RM64
                        && op.instruction().register(0) == Some(R::RSI)
                        && op.memory().map(|m| m.base) == Some(R::RDX)
                        && op.memory().map(|m| m.displacement) == Some(8)
                })
            {
                inherited.push(index);
            }
        }
        let inherited = unique(inherited, "继承菜单调用")?;
        let initialize = body[..inherited]
            .iter()
            .rposition(|op| {
                op.instruction().mnemonic() == Mnemonic::XORPS
                    && op.instruction().register(0) == Some(R::XMM0)
            })
            .ok_or("找不到继承菜单参数初始化")?;
        let context = calls(&body[inherited + 1..])
            .next()
            .map(|(index, _)| inherited + 1 + index)
            .ok_or("找不到菜单上下文")?;
        (initialize..inherited + 1, context, context - 2)
    };
    let information = body[context + 1..]
        .iter()
        .position(|op| {
            op.instruction().code() == Code::MOV_GPR64_RM64
                && op.memory().map(|m| m.base) == Some(this)
                && op.memory().map(|m| m.displacement) == Some(native.info_field)
        })
        .map(|index| context + 1 + index)
        .ok_or("找不到表情可用性检查")?;
    let receiver = if macos { R::RDI } else { R::RCX };
    let available = if macos {
        body[information + 1..]
            .iter()
            .position(|op| {
                op.instruction().mnemonic() == Mnemonic::LEA
                    && op.instruction().register(0) == Some(receiver)
                    && op.memory().map(|m| m.base) == Some(this)
                    && op.memory().map(|m| m.displacement) == Some(native.message_field)
            })
            .map(|index| information + 1 + index)
            .ok_or("找不到表情收藏条件")?
    } else {
        information + 3
    };
    if body[available].instruction().mnemonic() != Mnemonic::LEA
        || body[available].instruction().register(0) != Some(receiver)
        || body[available].memory().map(|m| m.base) != Some(this)
        || body[available].memory().map(|m| m.displacement) != Some(native.message_field)
    {
        return Err("无法识别表情收藏条件".into());
    }

    let mut repeat = None;
    compact_string(
        image,
        &native.menu,
        &body,
        native.string_destroy,
        |i, code, labels| {
            if i == initialize.start {
                x86!(code; mov dword [rbp + {role_slot}], 1;);
                return Ok(Some(initialize.end));
            }
            if i == available {
                let favorite = code.label();
                let favorite_only = code.label();
                if macos {
                    x86!(code;
                        lea rdi, [{this} + {native.message_field}];
                        call @{native.copy_blocked};
                        test al, al;
                        jnz @{favorite_only};
                        lea rdi, [rbp + {storage}];
                        mov rsi, [{this} + {native.info_field}];
                        call @{native.path};
                        movzx eax, byte [rbp + {storage}];
                        shr eax, 1;
                        cmovb rax, [rbp + {storage + 8}];
                        test rax, rax;
                        setnz byte [rbp + {role_slot}];
                        lea rdi, [rbp + {storage}];
                        call @{native.path_destroy};
                        cmp dword [rbp + {role_slot}], 1;
                        jz @{labels.label(text)};
                    );
                } else {
                    x86!(code;
                        cmp dword [rbp + {role_slot}], 1;
                        jnz @{favorite};
                        lea rcx, [rsi + {native.message_field}];
                        call @{native.copy_blocked};
                        test al, al;
                        jnz @{favorite_only};
                        mov rcx, [rsi + {native.info_field}];
                        lea rdx, [rbp + {storage}];
                        call @{native.path};
                        mov rbx, [rbp + {storage + 16}];
                        lea rcx, [rbp + {storage}];
                        call @{native.path_destroy};
                        test rbx, rbx;
                        jnz @{labels.label(table_index)};
                    );
                }
                code.place(favorite_only);
                x86!(code; mov dword [rbp + {role_slot}], 11;);
                code.place(favorite).push(&body[i]);
                repeat = Some(if macos {
                    favorite_only
                } else {
                    labels.label(context_start)
                });
            } else if i == table_index {
                code.push(&body[i]);
                x86!(code;
                    cmp dword [rbp + {role_slot}], 1;
                    jnz @chosen;
                    lea rax, [rip + @{native.copy_table}];
                    @chosen:;
                );
            } else if i == text {
                x86!(code;
                    cmp dword [rbp + {role_slot}], 1;
                    jnz @original;
                    call @{native.copy_text};
                    jmp @ready;
                    @original: call @{text_getter};
                    @ready:;
                );
            } else if i == action {
                code.push(&body[i]);
                x86!(code;
                    cmp dword [rbp + {role_slot}], 1;
                    jnz @ready;
                    mov {action_register}, 0x3f0;
                    @ready:;
                );
            } else if i > append
                && i < finish
                && matches!(
                    body[i].instruction().mnemonic(),
                    Mnemonic::JZ | Mnemonic::JNZ
                )
                && body[i].instruction().near_branch_target() == Some(returned)
            {
                code.branch(body[i].instruction().assembly(Bits64), labels.label(finish));
            } else if i == finish {
                x86!(code; cmp dword [rbp + {role_slot}], 1; jnz @{x64::target(labels,returned)};);
                if !macos {
                    x86!(code; mov dword [rbp + {role_slot}], 11;);
                }
                code.jmp(repeat.ok_or("找不到表情收藏条件")?);
            } else if i != role {
                return Ok(None);
            }
            Ok(Some(i + 1))
        },
    )
}

fn click(image: &Image<'_>, native: &Native, references: &References) -> Result<Vec<Edit>> {
    let (_, slot) = table(image, native.click.start, references)?;
    let address = native.view_table + slot;
    let original = pointed(image, address)?;
    if !empty(image, original)? {
        return Err("表情点击入口包含无法复用的逻辑".into());
    }
    let offset = image.offset(address)?;
    let pointer = u64::from_le_bytes(image.data(address, 8)?.try_into()?);
    let mut edits = vec![Edit {
        range: offset..offset + 8,
        bytes: pointer
            .wrapping_sub(original)
            .wrapping_add(native.click.start)
            .to_le_bytes()
            .to_vec(),
    }];
    let delegate = unique(
        slots(image, native.delegate.start, references)?
            .into_iter()
            .map(|(_, slot, _)| slot)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "媒体预览分派虚函数位置",
    )?;
    let body = instructions(image, &native.click)?;
    let invoked = unique(
        body.iter()
            .enumerate()
            .filter_map(|(i, op)| {
                (op.instruction().code() == Code::CALL_NEAR_RM64
                    && op.memory()?.displacement as u64 == delegate)
                    .then_some(i)
            })
            .collect(),
        "图片预览分派调用",
    )?;
    let macos = image.format() == object::BinaryFormat::MachO;
    let this = saved(&body, if macos { R::RDI } else { R::RCX })?;
    let ep = epilogue(&body)?;
    edits.extend(compact_string(
        image,
        &native.click,
        &body,
        native.string_destroy,
        |i, code, labels| {
            if i != invoked + 1 {
                return Ok(None);
            }
            compare(code, this, native.message_field);
            code.branch(Mnemonic::JZ, labels.label(ep));
            x64::emit(code, labels, &body[i]);
            Ok(Some(i + 1))
        },
    )?);
    let body = instructions(image, &native.delegate)?;
    let kinds = body
        .iter()
        .filter_map(|op| {
            let i = op.instruction();
            (i.code() == Code::CMP_RM32_IMMB && i.register(0) == Some(R::EAX))
                .then_some(i.immediate(1)?)
        })
        .collect::<BTreeSet<_>>();
    if kinds != BTreeSet::from([10, 11, 12, 13, 26]) {
        return Err("无法识别媒体预览类型集合".into());
    }
    let dispatch = |kind, jump, name| {
        unique(
            body.array_windows()
                .filter_map(|[op, branch]| {
                    let i = op.instruction();
                    (i.code() == Code::CMP_RM32_IMMB
                        && i.register(0) == Some(R::EAX)
                        && i.immediate(1) == Some(kind)
                        && branch.instruction().mnemonic() == jump)
                        .then_some(branch.instruction().near_branch_target()?)
                })
                .collect(),
            name,
        )
    };
    let start = position(&body, dispatch(26, Mnemonic::JNZ, "普通消息预览分派")?)?;
    let accepted = dispatch(10, Mnemonic::JZ, "图片预览类型检查")?;
    let end = position(&body, accepted)?;
    let (returned, tail) = if macos {
        (body[epilogue(&body)?].ip(), body.len())
    } else {
        let target = body
            .last()
            .filter(|op| op.instruction().mnemonic() == Mnemonic::JMP)
            .and_then(|op| op.instruction().near_branch_target())
            .ok_or("找不到预览分派返回")?;
        let tail = body
            .iter()
            .rposition(|op| op.instruction().mnemonic() == Mnemonic::RET)
            .ok_or("找不到预览分派结束位置")?
            + 1;
        (target, tail)
    };
    edits.extend(rewrite(
        image,
        &native.delegate,
        &body,
        |i, code, labels| {
            if i == tail {
                return Ok(Some(body.len()));
            }
            if i != start {
                return Ok(None);
            }
            x86!(code;
                lea edx, [rax - 10];
                cmp edx, 3;
                jbe @{labels.label(end)};
                cmp eax, 22;
                jz @{labels.label(end)};
                jmp @{x64::target(labels,returned)};
            );
            Ok(Some(end))
        },
    )?);
    Ok(edits)
}

fn preview(image: &Image<'_>, native: &Native, references: &References) -> Result<Vec<Edit>> {
    let body = instructions(image, &native.preview)?;
    let macos = image.format() == object::BinaryFormat::MachO;
    let parameters = if macos {
        [R::RDI, R::RSI]
    } else {
        [R::RCX, R::RDX]
    };
    let mut types = Vec::new();
    for (index, target) in calls(&body) {
        let Ok(function) = function(image, target) else {
            continue;
        };
        types.extend(
            x64::instructions(image, &function)?
                .iter()
                .take_while(|op| op.instruction().mnemonic() != Mnemonic::CALL)
                .filter_map(|op| {
                    (op.instruction().code() == Code::MOV_RM32_GPR32
                        && op.instruction().memory_operand_index() == Some(0)
                        && op.memory().map(|m| m.base) == Some(parameters[0])
                        && op.memory().is_some_and(|m| m.index == R::INVALID)
                        && op.instruction().register(1).map(|r| r.enclosing(Bits64))
                            == Some(parameters[1]))
                    .then_some((index, target, op.memory()?.displacement))
                }),
        );
    }
    let (type_call, type_setter, kind) = unique(types, "预览项目类型设置")?;
    let mut setters = BTreeSet::new();
    for caller in callers(references, type_setter) {
        let instructions = x64::decoder(image, &caller)?
            .records()
            .map_while(std::result::Result::ok)
            .collect::<Vec<_>>();
        let emoticon = calls(&instructions).any(|(index, target)| {
            target == type_setter
                && argument(&instructions, index, parameters[1]).is_ok_and(|argument| {
                    argument.instruction().code() == Code::MOV_GPR32_IMM32
                        && argument.instruction().immediate(1) == Some(3)
                })
        });
        if !emoticon {
            continue;
        }
        for (_, target) in calls(&instructions) {
            let Ok(function) = function(image, target) else {
                continue;
            };
            let setter = x64::decoder(image, &function)?
                .records()
                .map_while(std::result::Result::ok)
                .collect::<Vec<_>>();
            if (!macos && calls(&setter).next().is_some())
                || !setter
                    .iter()
                    .take_while(|op| op.instruction().mnemonic() != Mnemonic::CALL)
                    .any(|op| {
                        op.instruction().code() == Code::MOV_GPR64_RM64
                            && op.memory().map(|m| m.base) == Some(parameters[1])
                            && op.memory().map(|m| m.displacement) == Some(8)
                    })
            {
                continue;
            }
            let receivers: BTreeSet<_> = setter
                .iter()
                .take_while(|op| op.instruction().mnemonic() != Mnemonic::CALL)
                .filter_map(|op| {
                    (op.instruction().mnemonic() == Mnemonic::MOV
                        && op.instruction().register(0).is_some()
                        && op.instruction().register(1) == Some(parameters[0]))
                    .then_some(op.instruction().register(0)?)
                })
                .chain([parameters[0]])
                .collect();
            let fields = setter
                .iter()
                .filter_map(|op| {
                    let inst = op.instruction();
                    let mem = op.memory()?;
                    if inst.memory_operand_index() != Some(0)
                        || !receivers.contains(&mem.base)
                        || mem.index != R::INVALID
                    {
                        return None;
                    }
                    let size = if inst.code() == Code::MOV_RM64_GPR64 {
                        8
                    } else if macos
                        && matches!(inst.mnemonic(), Mnemonic::MOVUPS | Mnemonic::MOVAPS)
                    {
                        16
                    } else {
                        return None;
                    };
                    Some((mem.displacement..mem.displacement + size).step_by(8))
                })
                .flatten()
                .collect::<Vec<_>>();
            if let [value, owner] = fields.as_slice()
                && *owner == value + 8
            {
                setters.insert(target);
            }
        }
    }
    let setter = unique(setters.into_iter().collect(), "预览表情信息设置")?;
    let constructor = call(&body, native.loader)?;
    let (binding, binding_target) = calls(&body[constructor + 1..])
        .next()
        .map(|(index, target)| (constructor + 1 + index, target))
        .ok_or("找不到预览下载器绑定")?;
    let message = if macos {
        saved(&body, parameters[0])?
    } else {
        R::R14
    };
    let type_arg = if macos { R::ESI } else { R::EDX };
    let replace = |i: usize, code: &mut Block| {
        if i != type_call {
            return false;
        }
        compare(code, message, 0);
        x86!(code; jnz @ready; mov {type_arg}, 3; @ready: call @{type_setter};);
        true
    };
    if macos {
        let item = stack_argument(&body, type_call, R::RDI)?;
        let from = stack_argument(&body, constructor, R::RDI)?;
        let to = stack_argument(&body, binding, R::RSI)?;
        let source = position(&body, argument(&body, constructor, R::RDI)?.ip())?;
        let [read, write, zero, empty, ..] = &body[constructor + 1..binding] else {
            return Err("找不到预览结果的所有权转移".into());
        };
        let vector = read.instruction().register(0);
        if from == to
            || !vector.is_some_and(|r| r.class() == RegisterClass::XMM)
            || !matches!(
                read.instruction().mnemonic(),
                Mnemonic::MOVAPD | Mnemonic::MOVAPS | Mnemonic::MOVUPS | Mnemonic::MOVUPD
            )
            || write.instruction().mnemonic() != read.instruction().mnemonic()
            || read.instruction().memory_operand_index() != Some(1)
            || stack(read) != Some(from)
            || write.instruction().memory_operand_index() != Some(0)
            || stack(write) != Some(to)
            || write.instruction().register(1) != vector
            || !matches!(
                zero.instruction().mnemonic(),
                Mnemonic::XORPS | Mnemonic::XORPD | Mnemonic::PXOR
            )
            || zero.instruction().register(0) != vector
            || zero.instruction().register(1) != vector
            || empty.instruction().mnemonic() != write.instruction().mnemonic()
            || empty.instruction().register(1) != vector
            || stack(empty) != Some(from)
        {
            return Err("无法识别预览结果的转移和清空".into());
        }
        compact_string(
            image,
            &native.preview,
            &body,
            native.string_destroy,
            |i, code, _| {
                if i == source {
                    x86!(code; lea rdi, [rbp + {to}];);
                } else if i == constructor + 1 {
                    return Ok(Some(constructor + 3));
                } else if i == constructor {
                    let original = code.label();
                    x86!(code; cmp dword [rbp + {item + kind}], 3; jnz @{original};);
                    code.push(Instruction::new(
                        Code::MOV_GPR64_RM64,
                        &[R::RSI.into(), message.into()],
                    )?);
                    x86!(code;
                        call @{native.info};
                        jmp @ready;
                        @{original}: call @{native.loader};
                        @ready:;
                    );
                } else if i == binding {
                    x86!(code;
                        cmp dword [rdi + {kind}], 3;
                        jnz @original;
                        call @{setter};
                        jmp @ready;
                        @original: call @{binding_target};
                        @ready:;
                    );
                } else if !replace(i, code) {
                    return Ok(None);
                }
                Ok(Some(i + 1))
            },
        )
    } else {
        let parameter = stack_argument(&body, binding, R::RDX)?;
        let allocation = calls(&body[..constructor])
            .next_back()
            .and_then(|(i, _)| i.checked_sub(1))
            .ok_or("找不到预览下载器分配")?;
        if body[allocation].instruction().code() != Code::MOV_GPR32_IMM32
            || body[allocation].instruction().register(0) != Some(R::ECX)
        {
            return Err("无法识别预览下载器分配参数".into());
        }
        compact_string(
            image,
            &native.preview,
            &body,
            native.string_destroy,
            |i, code, labels| {
                if i == allocation {
                    x86!(code;
                        cmp dword [r12 + {kind}], 3;
                        jnz @original;
                        lea rcx, [rbp + {parameter}];
                        mov rdx, r14;
                        call @{native.info};
                        mov rcx, r12;
                        mov rdx, rax;
                        call @{setter};
                        lea rcx, [rbp + {parameter}];
                        call @{native.shared_destroy};
                        mov rax, r12;
                        jmp @{x64::target(labels,body[binding].end())};
                        @original:;
                    );
                    code.push(&body[i]);
                } else if !replace(i, code) {
                    return Ok(None);
                }
                Ok(Some(i + 1))
            },
        )
    }
}

pub fn prepare(image: &Image<'_>, native: &Native, references: &References) -> Result<Vec<Edit>> {
    let mut edits = click(image, native, references)?;
    edits.extend(preview(image, native, references)?);
    edits.extend(menu(image, native)?);
    edits.extend(encoder(image, native)?);
    edits.extend(convert(image, native)?);
    edits.extend(if image.format() == object::BinaryFormat::MachO {
        export::worker(image, native, references)?
    } else {
        worker(image, native, references)?
    });
    edits.extend(filename(image, native)?);
    edits.extend(clipboard(image, native)?);
    edits.extend(schedule(image, native)?);
    Ok(edits)
}
