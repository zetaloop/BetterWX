use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::{
    x86,
    x86::{
        Bitness::Bits64, Block, Code, Decoder, Instruction, Mnemonic, Operand, Record,
        Register as R,
    },
};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{
        Image, References, Symbols, functions, locate, strings, unique,
        x64::{self, Op, argument, dword, instructions, patch},
    },
    progress::Progress,
    xlog,
};

mod arm64;

const IMAGE: &str = "kernel::manager::ImageMessageHandler::HandlePredownloadOnAddMessage";
const VIDEO: &str = "virtual kernel::manager::VideoMessageHandler::CoHandleReceiveAddMessage";
const DOWNLOAD: &str = "kernel::manager::MessageManager::DownloadMessageResource";
const ALL: &str = "kernel::manager::MessageManager::DownloadMessageAllResource";
const SAVE: &str =
    "virtual kernel::manager::MessagePreloadCallback::NotifyRestorePreloadTasksBeforeLogout";
const LOAD: &str =
    "kernel::manager::PreDownloadManager::LoadLocalPreloadTasks()::(lambda)::operator()";
const RESUME: &str = "virtual kernel::manager::MessageResourceDownloadTask::CoResume";
const NOTIFY: &str =
    "kernel::manager::MessageResourceDownloadTask::NotifyUpdateMessageTransferStatus";
const TRANSFERS: &[&str] = &[
    "virtual kernel::manager::MessageImageResourceDownloadTask::ResumeDownloadTask",
    "virtual kernel::manager::MessageVideoResourceDownloadTask::ResumeDownloadTask",
    "virtual kernel::manager::MessageFileResourceDownloadTask::ResumeDownloadTask",
];

const TASKS: &str = "predownload_tasks";
const CONTEXTS: &[(&str, &str)] = &[
    (VIDEO, "video_message_handler.cc"),
    (LOAD, TASKS),
    (RESUME, "message_resource_download_task.cc"),
    (TRANSFERS[0], "message_image_resource_download_task.cc"),
    (TRANSFERS[1], "message_video_resource_download_task.cc"),
    (TRANSFERS[2], "message_file_resource_download_task.cc"),
];

pub const FEATURE: Feature = Feature {
    id: "resources",
    name: "防止文件过期",
    description: "更积极地自动下载和保留各类资源",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
}

fn names() -> impl Iterator<Item = &'static str> {
    [IMAGE, VIDEO, DOWNLOAD, ALL, SAVE, LOAD, RESUME, NOTIFY]
        .into_iter()
        .chain(TRANSFERS.iter().copied())
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let mut names: Vec<_> = names().map(|name| xlog::names(image, [name])[0]).collect();
    match image.format() {
        object::BinaryFormat::Pe => xlog::find(image, &names, progress),
        object::BinaryFormat::MachO => {
            names.extend(
                CONTEXTS
                    .iter()
                    .filter_map(|&(name, context)| (name != LOAD).then_some(context)),
            );
            let mut symbols = xlog::methods(image, &names, progress)?;
            symbols.extend(xlog::literals(image, &[TASKS], progress)?);
            Ok(symbols)
        }
        _ => Err("无法分析该映像的资源下载流程".into()),
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: BTreeMap::new(),
    })
}

fn calls(body: &[Record], target: u64) -> Vec<usize> {
    x64::calls(body)
        .filter_map(|(i, t)| (t == target).then_some(i))
        .collect()
}

fn getters(image: &Image<'_>, body: &[Record]) -> Result<Vec<usize>> {
    let receiver = match image.format() {
        object::BinaryFormat::Pe => R::RCX,
        object::BinaryFormat::MachO => R::RDI,
        _ => return Err("无法识别字段读取的调用约定".into()),
    };
    let mut found = Vec::new();
    for (index, target) in x64::calls(body) {
        let mut decoder = Decoder::new(Bits64, image.data(target, 12)?, target);
        let Ok(mut value) = decoder.decode_record() else {
            continue;
        };
        let framed = value.instruction().code() == Code::PUSH_GPR64_50
            && value.instruction().register(0) == Some(R::RBP);
        if framed {
            let (Ok(frame), Ok(read)) = (decoder.decode(), decoder.decode_record()) else {
                continue;
            };
            if frame.mnemonic() != Mnemonic::MOV
                || !frame.operands().eq([R::RBP.into(), R::RSP.into()])
            {
                continue;
            }
            value = read;
        }
        if value.instruction().code() != Code::MOV_GPR32_RM32
            || value.instruction().register(0) != Some(R::EAX)
            || value
                .memory()
                .is_none_or(|m| m.base != receiver || m.index != R::INVALID)
        {
            continue;
        }
        if framed
            && !decoder
                .decode()
                .is_ok_and(|i| i.code() == Code::POP_GPR64_58 && i.register(0) == Some(R::RBP))
        {
            continue;
        }
        if decoder
            .decode()
            .is_ok_and(|i| i.code() == Code::RET_NEAR_64)
        {
            found.push(index);
        }
    }
    Ok(found)
}

fn replace(image: &Image<'_>, op: &Record, inst: Instruction) -> Result<Edit> {
    let encoded = x86::encode(Bits64, &inst, op.ip())?;
    image.padded(op.ip()..op.end(), encoded.bytes().to_vec())
}

fn set(image: &Image<'_>, op: &Record, value: u32) -> Result<Edit> {
    let mut updated = op.clone();
    updated.edit(|i| i.set_operand(1, value.into()))?;
    image.padded(op.ip()..op.end(), updated.bytes().to_vec())
}

fn receive(image: &Image<'_>, body: &[Record], download: u64, all: u64) -> Result<Vec<Edit>> {
    let downloads = calls(body, download);
    let first = *downloads.first().ok_or("找不到收件资源下载调用")?;
    let fields = getters(image, &body[..first])?;
    let expected = if downloads.len() == 2 { 4 } else { 2 };
    if fields.len() != expected {
        return Err("无法识别收件预下载条件".into());
    }
    let start = (1..fields[0])
        .rev()
        .find(|&index| {
            body[index].instruction().mnemonic() == Mnemonic::JZ
                && body[index - 1].instruction().mnemonic() == Mnemonic::TEST
        })
        .ok_or("找不到收件预下载的消息来源检查")?
        - 1;
    let last = *fields.last().expect("fields");
    let next = body[last + 1..]
        .iter()
        .position(|op| op.call_target().is_some())
        .map(|index| last + 1 + index)
        .ok_or("找不到收件下载的管理器入口")?;
    let end = (last + 1..next)
        .rev()
        .find(|&index| {
            matches!(
                body[index].instruction().mnemonic(),
                Mnemonic::JNZ | Mnemonic::JLE
            )
        })
        .ok_or("找不到收件预下载的条件分支")?;
    let mut edits = Vec::new();
    let mut code = Block::new(Bits64);
    let begin = body[start].ip();
    match image.format() {
        object::BinaryFormat::Pe => {
            let priority = body[end + 1..first]
                .iter()
                .rev()
                .find_map(|op| {
                    (op.instruction().code() == Code::MOV_RM32_GPR32
                        && op
                            .memory()
                            .is_some_and(|m| m.base == R::RSP && m.displacement == 32))
                    .then_some(op.instruction().register(1)?)
                })
                .ok_or("找不到收件下载的优先级参数")?;
            x86!(code; mov {priority}, 300;);
            if downloads.len() == 2 {
                let value = body[last + 1..end]
                    .iter()
                    .find(|op| op.instruction().mnemonic() != Mnemonic::NOP)
                    .ok_or("找不到原图预下载条件")?
                    .instruction();
                let Some(reg) = value.register(0).filter(|_| {
                    value.mnemonic() == Mnemonic::MOV && value.register(1) == Some(R::EAX)
                }) else {
                    return Err("无法识别原图预下载条件".into());
                };
                code.push(Instruction::new(Code::XOR_GPR32_RM32, &[reg.into(); 2])?);
            }
            let kind = argument(body, first, R::R9D)?;
            if kind.instruction().code() != Code::MOV_GPR32_IMM32 {
                return Err("无法识别收件下载的资源类型参数".into());
            }
            edits.push(patch(image, begin..body[end].end(), code)?);
            edits.push(set(image, kind, 0)?);
        }
        object::BinaryFormat::MachO => {
            let kind = argument(body, first, R::ECX)?;
            let priority = argument(body, first, R::R8D)?;
            if kind.instruction().code() != Code::MOV_GPR32_IMM32 {
                return Err("无法识别收件下载的资源类型参数".into());
            }
            let args = kind.ip().min(priority.ip());
            let mut setup = Block::new(Bits64);
            for op in body[..first]
                .iter()
                .filter(|op| op.ip() >= args && op.ip() != kind.ip() && op.ip() != priority.ip())
            {
                let i = op.instruction();
                if i.mnemonic() != Mnemonic::LEA
                    || !matches!(i.register(0), Some(R::RDI | R::RDX))
                    || !op
                        .memory()
                        .is_some_and(|m| matches!(m.base, R::RSP | R::RBP) && m.index == R::INVALID)
                {
                    return Err("无法识别收件下载的对象参数".into());
                }
                setup.push(op);
            }
            x86!(setup; xor ecx, ecx; mov r8d, 300;);
            edits.push(patch(image, args..body[first].ip(), setup)?);
            let output = argument(body, next, R::RDI)?;
            if output.instruction().mnemonic() != Mnemonic::LEA || output.ip() <= body[end].ip() {
                return Err("找不到下载管理器的返回对象".into());
            }
            code.jmp(output.ip());
            edits.push(patch(image, begin..body[start + 1].end(), code)?);
            if let [_, second] = downloads[..] {
                let manager = body[next]
                    .call_target()
                    .ok_or("找不到收件下载的管理器入口")?;
                let repeat = unique(
                    calls(&body[first + 1..second], manager),
                    "原图下载的管理器入口",
                )? + first
                    + 1;
                let [branch, load] = body[..repeat].last_chunk().ok_or("找不到原图下载判断")?;
                let target = branch
                    .instruction()
                    .near_branch_target()
                    .filter(|&a| a > body[second].ip())
                    .ok_or("找不到原图下载的结束位置")?;
                if load.instruction().mnemonic() != Mnemonic::LEA
                    || load.instruction().register(0) != Some(R::RDI)
                    || !branch.instruction().flow().conditional
                {
                    return Err("找不到原图下载的结束位置".into());
                }
                edits.push(replace(
                    image,
                    &body[repeat],
                    Instruction::new(Code::JMP_RELBRD, &[Operand::Branch(target)])?,
                )?);
            }
        }
        _ => return Err("无法识别收件下载的调用约定".into()),
    }
    edits.push(replace(
        image,
        &body[first],
        Instruction::new(Code::CALL_NEAR_RELBRD, &[Operand::Branch(all)])?,
    )?);
    Ok(edits)
}

fn download_all(
    image: &Image<'_>,
    function: &Range<u64>,
    download: u64,
    coroutine: u64,
) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let call = unique(calls(&body, download), "完整资源下载调用")?;
    let await_call = (call + 1..body.len())
        .find(|&i| body[i].call_target().is_some())
        .ok_or("找不到资源下载结果读取")?;
    let arguments = (call + 1..await_call)
        .filter(|&i| body[i].instruction().mnemonic() != Mnemonic::NOP)
        .collect::<Vec<_>>();
    let [prefix @ .., first, second, third] = arguments.as_slice() else {
        return Err("无法识别资源下载结果参数".into());
    };
    let (mut output, result, future) = match image.format() {
        object::BinaryFormat::Pe => (*body[*second].instruction(), R::RDX, R::R8),
        object::BinaryFormat::MachO => (*body[*first].instruction(), R::RDI, R::RDX),
        _ => return Err("无法识别资源下载结果的调用约定".into()),
    };
    let input = body[*third].instruction();
    if output.register(0) != Some(result)
        || !matches!(output.mnemonic(), Mnemonic::MOV | Mnemonic::LEA)
        || input.mnemonic() != Mnemonic::MOV
        || input.register(0) != Some(future)
    {
        return Err("无法识别资源下载结果存储".into());
    }
    let source = input.register(1).ok_or("无法识别资源下载结果存储")?;
    let saved = match prefix {
        [] => None,
        &[index]
            if body[index].instruction().mnemonic() == Mnemonic::LEA
                && body[index].memory().is_some_and(|m| {
                    matches!(m.base, R::RBP | R::RSP) && m.index == R::INVALID
                })
                && output.mnemonic() == Mnemonic::MOV
                && output.register(1) == body[index].instruction().register(0) =>
        {
            output = *body[index].instruction();
            let reg = output.register(0).ok_or("无法识别资源下载结果地址")?;
            output.set_operand(0, result.into())?;
            Some((index, reg))
        }
        _ => return Err("无法识别资源下载结果地址".into()),
    };
    let destination = (0..call)
        .rev()
        .find(|&i| body[i].instruction().register(0) == Some(result))
        .ok_or("找不到资源下载输出参数")?;
    if body[destination].instruction().mnemonic() != Mnemonic::MOV {
        return Err("无法识别资源下载输出参数".into());
    }
    let (check, pointer) = unique(
        body.array_windows()
            .enumerate()
            .filter_map(|(index, [load, combine])| {
                let (a, b) = (load.memory()?, combine.memory()?);
                (load.instruction().code() == Code::MOV_GPR32_RM32
                    && a.displacement == 4
                    && combine.instruction().code() == Code::OR_GPR32_RM32
                    && b.base == a.base
                    && b.displacement == 0)
                    .then_some((index, b.base))
            }),
        "完整资源下载的完成条件",
    )?;
    let branch = (check + 2..body.len())
        .find(|&i| {
            let inst = body[i].instruction();
            inst.mnemonic() != Mnemonic::NOP
                && (inst.mnemonic() != Mnemonic::LEA || inst.register(0) == Some(pointer))
        })
        .ok_or("找不到完整资源下载的结果分支")?;
    let failure = body[branch]
        .instruction()
        .near_branch_target()
        .filter(|_| body[branch].instruction().mnemonic() == Mnemonic::JNZ)
        .ok_or("无法识别完整资源下载的结果分支")?;
    // The native coroutine reports queued work as (5500, 9).
    let queued = |code: &mut Block, failure: niceasm::x86::Target| {
        x86!(code;
            cmp dword [{pointer}], 5500;
            jnz @{failure};
            cmp dword [{pointer} + 4], 9;
            jnz @{failure};
        );
    };
    if image.format() == object::BinaryFormat::MachO {
        let stack = body[..destination]
            .last()
            .filter(|op| {
                op.instruction().mnemonic() == Mnemonic::LEA
                    && op.instruction().register(0) == Some(source)
                    && body[destination].instruction().register(1) == Some(source)
            })
            .ok_or("找不到下载异步对象地址")?;
        let slot = stack
            .memory()
            .filter(|m| m.base == R::RBP && m.index == R::INVALID)
            .ok_or("找不到下载异步对象栈位置")?;
        let release = unique(
            x64::shared_releases(&body)
                .filter(|r| r.range.start > await_call && r.slot == slot.displacement),
            "下载异步对象释放",
        )?;
        let start = body[release.range.start].ip();
        let end = body[release.range.end - 1].end();
        let inside = |ip| start < ip && ip < end;
        if body
            .iter()
            .any(|op| op.instruction().near_branch_target().is_some_and(inside))
            || image
                .exception_sites(function.start)?
                .iter()
                .any(|s| inside(s.landing))
        {
            return Err("下载异步对象释放包含其他入口".into());
        }

        let mut args = Block::new(Bits64);
        args.push(output);
        let mut returned = Block::new(Bits64);
        if let Some((index, _)) = saved {
            returned.push(&body[index]);
        }
        // The coroutine returns the result directly. Unwinding still destroys the empty future.
        returned.push(stack);
        x86!(returned; xorps xmm0, xmm0; movups [{source}], xmm0;);

        let mut code = Block::new(Bits64);
        let owner = dword(release.owner)?;
        x86!(code; xor {owner}, {owner}; jmp @{end};);
        let check = code.here();
        queued(&mut code, niceasm::x86::Target::Address(failure));
        code.jmp(body[branch].end());
        let (bytes, layout) = code.encode(start)?;
        let check = layout.label_ip(check).ok_or("找不到下载排队判断")?;
        let mut route = Block::new(Bits64);
        x86!(route; jnz @{check};);
        return Ok(vec![
            patch(image, stack.ip()..body[destination].end(), args)?,
            x64::call_patch(image, &body[call], coroutine)?,
            patch(image, body[call].end()..body[await_call].end(), returned)?,
            patch(image, body[branch].ip()..body[branch].end(), route)?,
            image.padded(start..end, bytes)?,
        ]);
    }
    let mut code = Block::new(Bits64);
    let labels = code.map_entries(&body);
    let prologue = function.start + image.prologue(function)? as u64;
    for (i, op) in body.iter().enumerate() {
        code.place(labels.label(i));
        if i == destination {
            code.push(output);
        } else if i == call {
            code.call(coroutine);
        } else if let Some((index, reg)) = saved
            && i == index
        {
            // The coroutine returns the caller's result address in RAX.
            code.push(Instruction::new(
                Code::MOV_GPR64_RM64,
                &[reg.into(), R::RAX.into()],
            )?);
        } else if (*first..=await_call).contains(&i) {
            if i == *first {
                x86!(code; xorps xmm0, xmm0; movups [{source}], xmm0;);
            }
        } else if i == branch {
            let next = code.label();
            code.branch(Mnemonic::JZ, next);
            queued(&mut code, x64::target(&labels, failure));
            code.place(next);
        } else if op.ip() < prologue || op.instruction().mnemonic() != Mnemonic::NOP {
            x64::emit(&mut code, &labels, op);
        }
    }
    x64::reencode(image, function, &labels, code.encode(function.start)?)
}

fn save(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Edit>> {
    let (parameter, displacement) = match image.format() {
        object::BinaryFormat::Pe => (R::R8D, 0x1c0),
        object::BinaryFormat::MachO => (R::EDX, 0x1a8),
        _ => return Err("无法识别任务查询的调用约定".into()),
    };
    let body = instructions(image, function)?;
    let (query, target) = unique(
        body.array_windows().filter_map(|[op, call]| {
            let i = op.instruction();
            (i.code() == Code::MOV_GPR32_IMM32
                && i.register(0) == Some(parameter)
                && i.immediate(1) == Some(400))
            .then_some((op, call.call_target()?))
        }),
        "待下载任务查询",
    )?;
    let mut edits = vec![set(image, query, 0)?];
    let size = unique(
        body.array_windows().filter_map(|[op, branch]| {
            let i = op.instruction();
            (i.code() == Code::CMP_RM32_IMMB
                && op
                    .memory()
                    .is_some_and(|m| !matches!(m.base, R::RBP | R::RSP))
                && i.immediate(1) == Some(0)
                && branch.instruction().mnemonic() == Mnemonic::JLE
                && branch.instruction().near_branch_target()? < op.ip())
            .then_some(branch)
        }),
        "待下载任务大小条件",
    )?;
    edits.push(image.padded(size.ip()..size.end(), Vec::new())?);
    let field = unique(getters(image, &body)?, "消息预下载优先级读取")?;
    let check = body[field + 1..]
        .iter()
        .find(|op| op.instruction().flow().conditional && op.instruction().flow().is_jump())
        .ok_or("找不到消息预下载优先级条件")?;
    if check.instruction().mnemonic() != Mnemonic::JLE {
        return Err("无法识别消息预下载优先级条件".into());
    }
    edits.push(image.padded(check.ip()..check.end(), Vec::new())?);
    let function = image.function(target)?.ok_or("找不到任务查询函数")?;
    let body = instructions(image, &function)?;
    let (condition, priority) = unique(
        body.array_windows()
            .enumerate()
            .filter_map(|(i, [cmp, branch])| {
                (cmp.instruction().code() == Code::CMP_RM32_GPR32
                    && cmp.memory()?.displacement == displacement
                    && branch.instruction().mnemonic() == Mnemonic::JNZ)
                    .then_some((i, cmp.instruction().register(1)?))
            }),
        "任务查询的优先级条件",
    )?;
    let mut code = Block::new(Bits64);
    let labels = code.map_entries(&body);
    let include = x64::target(&labels, body[condition + 1].end());
    let prologue = function.start + image.prologue(&function)? as u64;
    for (i, op) in body.iter().enumerate() {
        code.place(labels.label(i));
        if i == condition {
            x86!(code; test {priority}, {priority}; jz @{include};);
        }
        if op.ip() < prologue || op.instruction().mnemonic() != Mnemonic::NOP {
            x64::emit(&mut code, &labels, op);
        }
    }
    edits.extend(x64::reencode(
        image,
        &function,
        &labels,
        code.encode(function.start)?,
    )?);
    Ok(edits)
}

fn local(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let (check, branch, reg, target) = unique(
        body.array_windows().filter_map(|[op, branch]| {
            let i = op.instruction();
            (i.code() == Code::CMP_RM32_IMM32
                && i.immediate(1) == Some(400)
                && branch.instruction().mnemonic() == Mnemonic::JNZ)
                .then_some((
                    op,
                    branch,
                    i.register(0)?,
                    branch.instruction().near_branch_target()?,
                ))
        }),
        "后台下载的本地文件检查",
    )?;
    let priority = unique(
        body.iter().filter(|op| {
            let i = op.instruction();
            i.code() == Code::MOV_GPR32_IMM32
                && i.register(0) == Some(reg)
                && i.immediate(1) == Some(400)
                && op.ip() > branch.ip()
                && op.ip() < target
        }),
        "后台下载优先级赋值",
    )?;
    Ok(vec![
        set(image, check, 300)?,
        replace(
            image,
            branch,
            Instruction::new(Code::JB_RELBRD, &[Operand::Branch(target)])?,
        )?,
        image.padded(priority.ip()..priority.end(), Vec::new())?,
    ])
}

fn restore(image: &Image<'_>, found: &BTreeMap<&str, Range<u64>>) -> Result<Vec<Edit>> {
    let function = &found[RESUME];
    let body = instructions(image, function)?;
    let (params, returned, base, tail) = match image.format() {
        object::BinaryFormat::Pe => ([R::RCX, R::RDX, R::R8, R::R9], R::RDX, 0x68_i64, 15),
        object::BinaryFormat::MachO => ([R::RDI, R::RSI, R::RDX, R::RCX], R::RDI, 0x70, 0),
        _ => return Err("无法识别下载任务的调用约定".into()),
    };
    let method = |body: &[Record], offset| {
        unique(
            body.iter().enumerate().filter_map(|(i, op)| {
                (op.instruction().code() == Code::CALL_NEAR_RM64
                    && op
                        .memory()
                        .is_some_and(|m| m.base == R::RAX && m.displacement == offset))
                .then_some(i)
            }),
            "下载任务虚方法调用",
        )
    };
    let check = method(&body, base)?;
    let transfer = method(&body, base + 8)?;
    let receiver = argument(&body, check, params[0])?;
    let table = argument(&body, check, R::RAX)?;
    let checked = argument(&body, check, params[1])?;
    let start = receiver.ip().min(table.ip()).min(checked.ip());
    let mut output = argument(&body, transfer, returned)?;
    if output.instruction().mnemonic() == Mnemonic::MOV
        && let Some(reg) = output.instruction().register(1)
    {
        output = argument(&body, transfer, reg)?;
    }
    let bad = "无法识别下载任务调用参数";
    let task = receiver.instruction().register(1).ok_or(bad)?;
    let slot = output.instruction().register(0).ok_or(bad)?;
    if receiver.instruction().mnemonic() != Mnemonic::MOV
        || table.instruction().code() != Code::MOV_GPR64_RM64
        || table
            .memory()
            .is_none_or(|m| m.base != task || m.displacement != 0)
        || output.instruction().mnemonic() != Mnemonic::LEA
        || output
            .memory()
            .is_none_or(|m| !matches!(m.base, R::RSP | R::RBP) || m.index != R::INVALID)
    {
        return Err(bad.into());
    }
    let info = body
        .iter()
        .take_while(|op| !op.instruction().flow().is_call())
        .find_map(|op| {
            let i = op.instruction();
            let m = op.memory()?;
            (i.code() == Code::MOV_GPR64_RM64
                && i.register(0) == Some(R::RCX)
                && (m.base == task || m.base == params[0]))
                .then_some(m.displacement)
        })
        .ok_or("找不到下载任务资源信息")?;
    let result = match image.format() {
        object::BinaryFormat::Pe => {
            image
                .calls(&found[ALL])?
                .first()
                .ok_or("找不到下载结果构造函数")?
                .1
        }
        object::BinaryFormat::MachO => {
            let body = instructions(image, &found[DOWNLOAD])?;
            let values = x64::calls(&body)
                .filter_map(|(index, target)| {
                    [(R::ESI, 5500), (R::EDX, 1)]
                        .into_iter()
                        .all(|(reg, n)| {
                            argument(&body, index, reg).is_ok_and(|op| {
                                op.instruction().code() == Code::MOV_GPR32_IMM32
                                    && op.instruction().immediate(1) == Some(n)
                            })
                        })
                        .then_some(target)
                })
                .collect::<BTreeSet<_>>();
            unique(values, "下载结果构造函数")?
        }
        _ => unreachable!(),
    };
    let prologue = function.start + image.prologue(function)? as u64;
    let assemble = |cleanups: &[strings::Cleanup], drop: u64| -> Result<_> {
        let mut code = Block::new(Bits64);
        let labels = code.map_entries(&body);
        for (i, op) in body.iter().enumerate() {
            if op.ip() == start {
                code.push(receiver).push(table);
                x86!(code; call qword [rax + {base + 16}]; test al, al; jz @{labels.label(i)};);
                code.push(output);
                code.push(Instruction::new(Code::XOR_GPR32_RM32, &[R::EAX.into(); 2])?);
                x86!(code;
                    mov [{slot}], rax;
                    mov [{slot} + 8], rax;
                    mov [{slot} + 16], rax;
                    mov qword [{slot} + 24], {tail};
                );
                let mut destination = *output.instruction();
                if image.format() == object::BinaryFormat::MachO {
                    destination.set_operand(0, R::R8.into())?;
                    code.push(destination);
                } else {
                    x86!(code; mov [rsp + 32], {slot};);
                }
                code.push(receiver);
                x86!(code;
                    mov {params[1]}, [{task} + {info}];
                    mov {dword(params[2])?}, 2;
                    mov {dword(params[3])?}, 1;
                    call @{found[NOTIFY].start};
                );
                destination.set_operand(0, params[0].into())?;
                code.push(destination);
                for reg in &params[1..3] {
                    code.push(Instruction::new(
                        Code::XOR_GPR32_RM32,
                        &[dword(*reg)?.into(); 2],
                    )?);
                }
                code.call(result)
                    .jmp(x64::target(&labels, body[transfer].end()));
            }
            code.place(labels.label(i));
            if let Some(c) = cleanups.iter().find(|c| c.range.contains(&i)) {
                if i == c.range.start {
                    x86!(code; lea {params[0]}, [rbp + {c.object}];);
                }
                if i + 1 == c.range.end {
                    code.call(drop);
                }
            } else if op.ip() < prologue || op.instruction().mnemonic() != Mnemonic::NOP {
                x64::emit(&mut code, &labels, op);
            }
        }
        Ok((labels, code.encode(function.start)?))
    };
    let (mut labels, mut code) = assemble(&[], 0)?;
    let fits = |bytes: &[u8]| bytes.len() as u64 <= function.end - function.start;
    if !fits(&code.0) {
        let (cleanups, drop) = strings::releases(image, function, &body)?;
        for n in 1..=cleanups.len() {
            (labels, code) = assemble(&cleanups[..n], drop)?;
            if fits(&code.0) {
                break;
            }
        }
    }
    let mut edits = x64::reencode(image, function, &labels, code)?;
    for name in TRANSFERS {
        let body = instructions(image, &found[name])?;
        let call = method(&body, base + 16)?;
        edits.push(replace(
            image,
            &body[call],
            Instruction::new(Code::XOR_GPR32_RM32, &[R::EAX.into(); 2])?,
        )?);
    }
    Ok(edits)
}

impl Analysis for Scan {
    fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Edit>> {
        for name in names() {
            let [query] = xlog::names(image, [name]);
            let context = CONTEXTS
                .iter()
                .find(|(target, _)| *target == name)
                .filter(|_| image.format() == object::BinaryFormat::MachO);
            if functions(query, &self.symbols, references).contains_key(&function.start)
                && context.is_none_or(|(_, source)| {
                    functions(source, &self.symbols, references).contains_key(&function.start)
                })
            {
                locate(&mut self.found, name, function, image, progress)?;
            }
        }
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        _references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        for name in names() {
            if !self.found.contains_key(name) {
                return Err(format!("无法唯一定位{name}").into());
            }
        }
        let found = self.found;
        let step = progress.activity("准备资源补丁");
        if image.architecture() == object::Architecture::Aarch64 {
            let edits = arm64::prepare(image, &found)?;
            step.finish(format!("{} 处修改", edits.len()));
            return Ok(vec![Mode::enabled(edits)]);
        }
        let received = instructions(image, &found[IMAGE])?;
        let resource = match image.format() {
            object::BinaryFormat::Pe => R::R9D,
            object::BinaryFormat::MachO => R::ECX,
            _ => return Err("无法识别资源下载的调用约定".into()),
        };
        let download = unique(
            x64::calls(&received).filter_map(|(index, target)| {
                let kind = argument(&received, index, resource).ok()?;
                (kind.instruction().code() == Code::MOV_GPR32_IMM32
                    && kind.instruction().immediate(1) == Some(2))
                .then_some(target)
            }),
            "收件下载协程",
        )?;
        let mut edits = receive(image, &received, download, found[ALL].start)?;
        let video = instructions(image, &found[VIDEO])?;
        let mut helpers = BTreeMap::new();
        for (_, target) in x64::calls(&video).filter(|&(_, target)| target != download) {
            if let Some(function) = image.function(target)?
                && function.start == target
            {
                let body = instructions(image, &function)?;
                if calls(&body, download).len() == 1 && getters(image, &body)?.len() == 2 {
                    helpers.insert(target, body);
                }
            }
        }
        let video = unique(helpers.into_values(), "视频收件预下载函数")?;
        edits.extend(receive(image, &video, download, found[ALL].start)?);
        edits.extend(download_all(
            image,
            &found[ALL],
            found[DOWNLOAD].start,
            download,
        )?);
        edits.extend(local(image, &found[DOWNLOAD])?);
        edits.extend(save(image, &found[SAVE])?);
        let load = instructions(image, &found[LOAD])?;
        let priority = unique(
            load.iter().filter(|op| {
                let i = op.instruction();
                i.immediate(1) == Some(400)
                    && match image.format() {
                        object::BinaryFormat::Pe => {
                            i.code() == Code::MOV_RM32_IMM32
                                && op
                                    .memory()
                                    .is_some_and(|m| m.base == R::RSP && m.displacement == 32)
                        }
                        object::BinaryFormat::MachO => {
                            i.code() == Code::MOV_GPR32_IMM32 && i.register(0) == Some(R::R8D)
                        }
                        _ => false,
                    }
            }),
            "下载恢复优先级",
        )?;
        edits.push(set(image, priority, 300)?);
        edits.extend(restore(image, &found)?);
        step.finish(format!("{} 处修改", edits.len()));
        Ok(vec![Mode::enabled(edits)])
    }
}
