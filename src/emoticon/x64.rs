mod export;
mod tail;

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use iced_x86::{
    Code, Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind, Register,
    code_asm::{
        AsmMemoryOperand, CodeAssembler, al, bl, byte_ptr, dword_ptr, eax, ebx, ecx, edx, esi, ptr,
        qword_ptr, r8, r8d, r9, r9b, r9d, r12, r14, rax, rbp, rbx, rcx, rdi, rdx, rsi, word_ptr,
        xmm0, xmm6,
    },
};

use crate::{
    Result,
    feature::Edit,
    image::{Image, References, argument, calls, literal},
    progress::Progress,
};

use super::{
    BUFFER, CLICK, CONSTRUCT, CONVERT, COPY, DOWNLOAD, EXPORT, EXTENSION, EXTRA, FORMAT, Functions,
    IMAGE_COPY, INFO, MENU, Native, PREVIEW, READ, RECORD, SYNC_READ, TEMP, WRITE, pointed, rtti,
    slots, table, tables, unique,
};

struct Body<'a, 'b> {
    image: &'a Image<'b>,
    function: Range<u64>,
    original: Vec<Instruction>,
    instructions: Vec<Instruction>,
    cursor: u64,
}

impl<'a, 'b> Body<'a, 'b> {
    fn new(image: &'a Image<'b>, function: &Range<u64>) -> Result<Self> {
        let original = image.instructions(function)?;
        Ok(Self {
            image,
            function: function.clone(),
            instructions: original.clone(),
            original,
            cursor: image.end(),
        })
    }

    fn replace(&mut self, range: Range<usize>, code: &mut CodeAssembler) -> Result<()> {
        let address = self.original[range.start].ip();
        let end = if range.end == self.original.len() {
            self.function.end
        } else {
            self.original[range.end].ip()
        };
        code.add_instruction(Instruction::with(Code::Zero_bytes))?;
        let bytes = code.assemble(self.cursor)?;
        let mut added = Decoder::with_ip(64, &bytes, self.cursor, DecoderOptions::NONE)
            .into_iter()
            .collect::<Vec<_>>();
        let mut end_label = Instruction::with(Code::Zero_bytes);
        end_label.set_ip(self.cursor + bytes.len() as u64);
        added.push(end_label);
        self.cursor += bytes.len() as u64 + 1;
        for instruction in &mut self.instructions {
            if address <= instruction.ip() && instruction.ip() < end {
                let ip = instruction.ip();
                *instruction = Instruction::with(Code::Zero_bytes);
                instruction.set_ip(ip);
            }
        }
        let index = self
            .instructions
            .iter()
            .position(|instruction| instruction.ip() == address)
            .ok_or("找不到待替换指令")?;
        self.instructions.splice(index + 1..index + 1, added);
        Ok(())
    }

    fn finish(mut self) -> Result<Vec<Edit>> {
        let prologue = self.function.start + self.image.prologue(&self.function)? as u64;
        for instruction in &mut self.instructions {
            if instruction.ip() >= prologue && instruction.mnemonic() == Mnemonic::Nop {
                let ip = instruction.ip();
                *instruction = Instruction::with(Code::Zero_bytes);
                instruction.set_ip(ip);
            }
        }
        self.image.reencode(&self.function, &self.instructions)
    }
}

fn function(image: &Image<'_>, address: u64) -> Result<Range<u64>> {
    image
        .function(address)?
        .filter(|function| function.start == address)
        .ok_or_else(|| format!("找不到函数：{address:#x}").into())
}

fn call(body: &[Instruction], target: u64) -> Result<usize> {
    unique(
        calls(body)
            .filter_map(|(index, address)| (address == target).then_some(index))
            .collect(),
        "原生函数调用",
    )
}

fn stack_argument(body: &[Instruction], index: usize, register: Register) -> Result<i64> {
    let argument = argument(body, index, register)?;
    if argument.mnemonic() != Mnemonic::Lea
        || argument.memory_base() != Register::RBP
        || argument.memory_index() != Register::None
    {
        return Err("无法识别参数的栈位置".into());
    }
    Ok(argument.memory_displacement64() as i64)
}

fn saved(body: &[Instruction], register: Register) -> Result<Register> {
    unique(
        body.iter()
            .take_while(|instruction| instruction.mnemonic() != Mnemonic::Call)
            .filter_map(|instruction| {
                (instruction.mnemonic() == Mnemonic::Mov
                    && instruction.op0_kind() == OpKind::Register
                    && instruction.op1_register() == register)
                    .then_some(instruction.op0_register())
            })
            .collect(),
        "对象参数保存",
    )
}

fn referenced(body: &[Instruction]) -> BTreeSet<u64> {
    body.iter()
        .filter(|instruction| instruction.is_ip_rel_memory_operand())
        .map(Instruction::ip_rel_memory_address)
        .collect()
}

use super::callers;

fn cleanup(image: &Image<'_>, range: &Range<u64>, state: i32) -> Result<Vec<Instruction>> {
    let (_, target) = image
        .exception_actions(range.start)?
        .nth(usize::try_from(state)?)
        .ok_or("无法识别对象清理记录")?;
    image.instructions(&function(image, image.base() + u64::from(target))?)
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
        [Register::RDI, Register::RSI, Register::RDX]
    } else {
        [Register::RCX, Register::RDX, Register::R8]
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
    let copy_body = image.instructions(&copy)?;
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
            .take_while(|instruction| instruction.mnemonic() != Mnemonic::Call)
            .filter_map(|instruction| {
                if instruction.code() == Code::Lea_r64_m && instruction.memory_base() == receiver {
                    Some(instruction.memory_displacement64() as i64)
                } else if instruction.mnemonic() == Mnemonic::Add
                    && instruction.op0_register() == receiver
                    && instruction.op1_kind() == OpKind::Immediate32to64
                {
                    Some(instruction.immediate32to64())
                } else {
                    None
                }
            })
            .collect(),
        "消息对象位置",
    )?;
    let menu_body = image.instructions(&menu)?;
    let this = saved(&menu_body, receiver)?;
    let (size, check) = if image.format() == object::BinaryFormat::MachO {
        (16, Mnemonic::Movzx)
    } else {
        (32, Mnemonic::Cmp)
    };
    let info_field = unique(
        menu_body
            .windows(2)
            .filter_map(|window| {
                (window[0].code() == Code::Mov_r64_rm64
                    && window[0].memory_base() == this
                    && window[1].mnemonic() == check
                    && window[1].memory_base() == window[0].op0_register()
                    && window[1].memory_displacement64() == size)
                    .then_some(window[0].memory_displacement64() as i64)
            })
            .collect(),
        "表情信息位置",
    )?;
    let constructor = image.instructions(&construct)?;
    let this = saved(&constructor, receiver)?;
    let info = unique(
        calls(&constructor)
            .filter_map(|(index, target)| {
                argument(&constructor, index, receiver)
                    .ok()
                    .filter(|argument| {
                        (argument.mnemonic() == Mnemonic::Lea
                            && argument.memory_base() == this
                            && argument.memory_displacement64() as i64 == info_field)
                            || (argument.mnemonic() == Mnemonic::Add
                                && argument.op1_kind() == OpKind::Immediate32to64
                                && argument.immediate32to64() == info_field)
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
    for address in referenced(&image.instructions(&schedule)?) {
        if let Ok(function) = function(image, address)
            && calls(&image.instructions(&function)?).any(|(_, target)| target == extension)
        {
            workers.insert(function.start, function);
        }
    }
    let worker = unique(workers.into_values().collect(), "资源复制工作函数")?;
    let worker_body = image.instructions(&worker)?;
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
    let convert_body = image.instructions(&convert)?;
    let encoder = unique(
        calls(&convert_body)
            .filter_map(|(index, target)| {
                argument(&convert_body, index, parameters[2])
                    .is_ok_and(|argument| {
                        argument.code() == Code::Mov_r32_imm32 && argument.immediate32() == 3
                    })
                    .then_some(target)
            })
            .collect(),
        "WXGF 编码接口",
    )?;
    let encoder = function(image, encoder)?;
    let data_destroy = if image.format() == object::BinaryFormat::MachO {
        let mut destructors = BTreeSet::new();
        for (_, target) in calls(&image.instructions(&encoder)?) {
            let Ok(function) = function(image, target) else {
                continue;
            };
            let body = image.instructions(&function)?;
            let Some(owner) = body
                .iter()
                .take_while(|op| op.mnemonic() != Mnemonic::Call)
                .find(|op| {
                    op.code() == Code::Mov_r64_rm64
                        && op.memory_base() == receiver
                        && op.memory_displacement64() == 0
                })
            else {
                continue;
            };
            if body.iter().any(|op| {
                op.has_lock_prefix()
                    && matches!(op.mnemonic(), Mnemonic::Dec | Mnemonic::Sub)
                    && op.memory_base() == owner.op0_register()
                    && op.memory_displacement64() == 0
            }) && !body.iter().any(|op| {
                op.mnemonic() == Mnemonic::Mov
                    && op.op0_kind() == OpKind::Memory
                    && !matches!(op.memory_base(), Register::RBP | Register::RSP)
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
                (window[0].mnemonic() == Mnemonic::Test
                    && window[0].op0_register() == Register::AL
                    && window[0].op1_register() == Register::AL
                    && window[1].mnemonic() == Mnemonic::Je
                    && window[1].near_branch_target() > worker_body[format_call].ip()
                    && window[1].near_branch_target() < worker_body[filename_call].ip())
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
    let file_body = image.instructions(&file_menu)?;
    let mut copy_tables = Vec::new();
    for table in tables(image, referenced(&file_body))? {
        let offset = if image.format() == object::BinaryFormat::MachO {
            48
        } else {
            16
        };
        let method = pointed(image, table + offset)?;
        if let Ok(function) = function(image, method)
            && calls(&image.instructions(&function)?).any(|(_, target)| target == copy.start)
        {
            copy_tables.push(table);
        }
    }
    let copy_table = unique(copy_tables, "原生复制菜单回调")?;
    let table_index = unique(
        file_body
            .iter()
            .enumerate()
            .filter_map(|(index, instruction)| {
                (instruction.is_ip_rel_memory_operand()
                    && instruction.ip_rel_memory_address() == copy_table)
                    .then_some(index)
            })
            .collect(),
        "复制菜单回调构造",
    )?;
    let (copy_text, copy_blocked) = if image.format() == object::BinaryFormat::MachO {
        let text = unique(
            calls(&file_body[..table_index])
                .filter_map(|(index, _)| {
                    let next = file_body[index + 1..table_index].iter().find(|op| {
                        op.mnemonic() != Mnemonic::Nop
                            && !(op.mnemonic() == Mnemonic::Mov
                                && op.op0_kind() == OpKind::Register
                                && op.op0_register() != Register::RAX
                                && op.op1_register() == Register::RAX)
                    })?;
                    (next.mnemonic() == Mnemonic::Test
                        && next.op0_register() == Register::RAX
                        && next.op1_register() == Register::RAX)
                        .then_some(index)
                })
                .collect(),
            "复制菜单文字",
        )?;
        let blocked = calls(&file_body[..text])
            .next_back()
            .ok_or("找不到复制菜单条件")?
            .1;
        (file_body[text].near_branch_target(), blocked)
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
    let wrapper = image.instructions(&named(BUFFER)?)?;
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
    let read_body = image.instructions(&readers[&read])?;
    let mut caches: BTreeMap<u64, BTreeSet<bool>> = BTreeMap::new();
    for (index, target) in calls(&read_body) {
        let Ok(value) = argument(&read_body, index, parameters[2]) else {
            continue;
        };
        let value = if value.mnemonic() == Mnemonic::Xor
            && value.op0_register() == value.op1_register()
        {
            Some(false)
        } else if value.mnemonic() == Mnemonic::Mov {
            match value.op1_kind() {
                OpKind::Immediate8 if value.immediate8() <= 1 => Some(value.immediate8() != 0),
                OpKind::Immediate32 if value.immediate32() <= 1 => Some(value.immediate32() != 0),
                _ => None,
            }
        } else {
            None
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
    let info_body = image.instructions(&metadata)?;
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
            let body = image.instructions(&method)?;
            if calls(&body).filter(|(_, target)| *target == cache).count() == 1
                && body.iter().any(|instruction| {
                    instruction.code() == Code::Call_rm64
                        && instruction.op0_kind() == OpKind::Memory
                        && !instruction.is_ip_rel_memory_operand()
                })
            {
                paths.insert(method.start);
            }
        }
    }
    let path = unique(paths.into_iter().collect(), "可用表情缓存路径")?;
    let path_body = image.instructions(&function(image, path)?)?;
    let exists = unique(
        calls(&path_body)
            .filter_map(|(index, target)| {
                path_body[index + 1..]
                    .iter()
                    .find(|instruction| instruction.mnemonic() != Mnemonic::Nop)
                    .filter(|instruction| {
                        instruction.mnemonic() == Mnemonic::Test
                            && instruction.op0_register() == Register::AL
                            && instruction.op1_register() == Register::AL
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
                            op.code() == Code::Mov_r32_imm32 && op.immediate32() == 7
                        }) && stack_argument(&worker_body, index, parameters[1])
                            .is_ok_and(|slot| slot == destination))
                        .then_some(index)
                    })
                    .collect(),
                "原生资源复制调用",
            )?;
            let formats = stack_argument(&worker_body, copied, Register::R9)?;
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
                let op = worker_body[index];
                if op.code() == Code::Call_rel32_64 {
                    if resume.contains(&op.near_branch_target()) {
                        continue;
                    }
                    if let Ok(slot) = stack_argument(&worker_body, index, receiver) {
                        destructors.insert((slot, op.near_branch_target()));
                    }
                }
                if matches!(
                    op.flow_control(),
                    FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch
                ) && worker.contains(&op.near_branch_target())
                {
                    pending.push(position(&worker_body, op.near_branch_target())?);
                }
                if matches!(
                    op.flow_control(),
                    FlowControl::Next
                        | FlowControl::Call
                        | FlowControl::IndirectCall
                        | FlowControl::ConditionalBranch
                ) && index + 1 < worker_body.len()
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
                            .find(|instruction| instruction.mnemonic() != Mnemonic::Nop)
                            .filter(|instruction| {
                                instruction.mnemonic() == Mnemonic::Mov
                                    && instruction.op0_register() == Register::EBX
                                    && instruction.op1_register() == Register::EAX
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
    for (_, target) in calls(&image.instructions(&named(FORMAT)?)?) {
        let Ok(function) = function(image, target) else {
            continue;
        };
        let header = image.instructions(&function)?;
        if header.iter().any(|instruction| {
            instruction.mnemonic() == Mnemonic::Cmp
                && instruction.op1_kind() == OpKind::Immediate32
                && instruction.immediate32() == 0xff
        }) && header.iter().any(|instruction| {
            instruction.mnemonic() == Mnemonic::Cmp
                && instruction.op0_kind() == OpKind::Memory
                && instruction.memory_displacement64() == 1
                && instruction.op1_kind() == OpKind::Immediate8
                && instruction.immediate8() == 0xd8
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
        let body = image.instructions(&function)?;
        let Ok(buffer) = saved(&body, parameters[1]) else {
            continue;
        };
        if body
            .iter()
            .take_while(|instruction| instruction.mnemonic() != Mnemonic::Call)
            .any(|instruction| {
                instruction.code() == Code::Mov_rm32_r32
                    && instruction.memory_base() == Register::RBP
                    && instruction.op1_register().full_register() == parameters[2]
            })
            && body.iter().any(|instruction| {
                matches!(instruction.code(), Code::Mov_r32_rm32 | Code::Mov_r64_rm64)
                    && instruction.op0_register().full_register() == parameters[2]
                    && instruction.memory_base() == buffer
                    && instruction.memory_displacement64() == length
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
        (Register::RSI, Register::RDX, Register::ECX)
    } else {
        (Register::R8, Register::R9, Register::EDX)
    };
    let casts = calls(&info_body)
        .filter_map(|(index, target)| {
            let source = literal(&info_body, index, from).ok()?;
            let destination = literal(&info_body, index, to).ok()?;
            let zero = argument(&info_body, index, adjustment).ok()?;
            (extra_types.contains(&destination)
                && zero.mnemonic() == Mnemonic::Xor
                && zero.op1_register().full_register() == adjustment.full_register())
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
        let body = image.instructions(&candidate)?;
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

fn position(body: &[Instruction], address: u64) -> Result<usize> {
    body.iter()
        .position(|instruction| instruction.ip() == address)
        .ok_or_else(|| format!("找不到指令位置：{address:#x}").into())
}

fn epilogue(body: &[Instruction]) -> Result<usize> {
    let index = body
        .iter()
        .rposition(|instruction| {
            instruction.mnemonic() == Mnemonic::Add && instruction.op0_register() == Register::RSP
        })
        .ok_or("找不到函数返回位置")?;
    if index >= 4 {
        let check = &body[index - 4..index];
        if check[0].mnemonic() == Mnemonic::Mov
            && check[0].is_ip_rel_memory_operand()
            && check[1].code() == Code::Mov_r64_rm64
            && check[1].memory_base() == check[0].op0_register()
            && check[2].mnemonic() == Mnemonic::Cmp
            && check[2].memory_base() == Register::RBP
            && check[3].mnemonic() == Mnemonic::Jne
        {
            return Ok(index - 4);
        }
    }
    Ok(index)
}

fn string_cleanups(
    image: &Image<'_>,
    body: &[Instruction],
    slot: i64,
) -> Result<Vec<Range<usize>>> {
    let mut result = Vec::new();
    for (index, window) in body.windows(3).enumerate() {
        let branch = if image.format() == object::BinaryFormat::Pe
            && window[0].code() == Code::Mov_r64_rm64
            && window[0].op0_register() == Register::RAX
            && window[0].memory_base() == Register::RBP
            && window[0].memory_displacement64() as i64 == slot + 24
            && window[1].mnemonic() == Mnemonic::Cmp
            && window[1].op0_register() == Register::RAX
            && window[1].op1_kind() == OpKind::Immediate8to64
            && window[1].immediate8to64() == 16
            && window[2].mnemonic() == Mnemonic::Jb
        {
            index + 2
        } else if image.format() == object::BinaryFormat::MachO
            && window[0].code() == Code::Test_rm8_imm8
            && window[0].memory_base() == Register::RBP
            && window[0].memory_displacement64() as i64 == slot
            && window[0].immediate8() == 1
            && window[1].mnemonic() == Mnemonic::Je
        {
            index + 1
        } else {
            continue;
        };
        let target = body[branch].near_branch_target();
        let mut end = position(body, target)?;
        if end <= index {
            let Some(jump) = body[branch + 1..].iter().position(|instruction| {
                instruction.mnemonic() == Mnemonic::Jmp
                    && instruction.near_branch_target() == target
            }) else {
                continue;
            };
            end = branch + 1 + jump;
        }
        result.push(index..end);
    }
    Ok(result)
}

fn destroy(body: &mut Body<'_, '_>, range: Range<usize>, slot: i64, target: u64) -> Result<()> {
    let mut code = CodeAssembler::new(64)?;
    if body.image.format() == object::BinaryFormat::MachO {
        code.lea(rdi, ptr(rbp + slot))?;
    } else {
        code.lea(rcx, ptr(rbp + slot))?;
    }
    code.call(target)?;
    body.replace(range, &mut code)
}

fn compare(code: &mut CodeAssembler, message: AsmMemoryOperand) -> Result<()> {
    let mut ready = code.create_label();
    code.cmp(message + 8, 47)?;
    code.je(ready)?;
    code.cmp(message + 8, 49)?;
    code.jne(ready)?;
    code.cmp(message + 12, 8)?;
    code.set_label(&mut ready)?;
    Ok(())
}

fn worker(image: &Image<'_>, native: &Native, references: &References) -> Result<Vec<Edit>> {
    let mut output = Body::new(image, &native.worker)?;
    let body = output.original.clone();
    let image_check = call(&body, native.image_check)?;
    let format = call(&body, native.extension)?;
    let filename = call(&body, native.filename.start)?;
    let suffix = stack_argument(&body, filename, Register::R8)?;
    let destination = stack_argument(&body, filename, Register::RCX)?;
    let temporary = stack_argument(&body, format, Register::RDX)?;
    let formats = stack_argument(&body, format, Register::RCX)?;
    let utf8 = call(&body, native.utf8)?;
    let utf8_start = argument(&body, utf8, Register::RCX)?
        .ip()
        .min(argument(&body, utf8, Register::RDX)?.ip());
    let utf8_start = position(&body, utf8_start)?;
    let format_start = argument(&body, format, Register::RCX)?
        .ip()
        .min(argument(&body, format, Register::RDX)?.ip())
        .min(argument(&body, format, Register::R8)?.ip());
    let format_start = position(&body, format_start)?;
    let check = body[image_check + 1..]
        .iter()
        .position(|instruction| {
            instruction.mnemonic() == Mnemonic::Test
                && instruction.op0_register() == Register::AL
                && instruction.op1_register() == Register::AL
        })
        .map(|index| image_check + 1 + index)
        .ok_or("找不到图片类型检查结果")?;
    if body[check + 1].mnemonic() != Mnemonic::Je || check + 2 >= utf8_start {
        return Err("无法识别图片格式处理分支".into());
    }
    for (slot, before) in [(suffix, image_check), (destination, format)] {
        if !body[..before].iter().any(|instruction| {
            instruction.code() == Code::Mov_rm64_imm32
                && instruction.memory_base() == Register::RBP
                && instruction.memory_displacement64() as i64 == slot + 24
                && instruction.immediate32to64() == 15
        }) {
            return Err("无法识别图片后缀的内联存储".into());
        }
    }
    let owner = unique(
        body[..image_check]
            .iter()
            .filter_map(|instruction| {
                (instruction.mnemonic() == Mnemonic::Mov
                    && instruction.op0_kind() == OpKind::Memory
                    && instruction.memory_base() == Register::RBP
                    && instruction.op1_register() == Register::RDI)
                    .then_some(instruction.memory_displacement64() as i64)
            })
            .collect(),
        "资源结果对象存储",
    )?;
    let zero = unique(
        body[..image_check]
            .iter()
            .enumerate()
            .filter_map(|(index, instruction)| {
                (instruction.mnemonic() == Mnemonic::Movups
                    && instruction.op0_kind() == OpKind::Memory
                    && instruction.memory_base() == Register::RCX
                    && instruction.op1_register() == Register::XMM0)
                    .then_some(index)
            })
            .collect(),
        "资源结果所有权转移",
    )?;
    if body[image_check - 1].mnemonic() != Mnemonic::Mov
        || body[image_check - 1].op0_register() != Register::RCX
        || body[image_check - 1].op1_register() != Register::R14
    {
        return Err("无法识别复制消息参数".into());
    }
    let suffix_cleanup = string_cleanups(image, &body, suffix)?;
    let [initial, final_cleanup] = &suffix_cleanup[..] else {
        return Err("无法识别资源后缀清理".into());
    };
    let failed = body[final_cleanup.start].ip();
    let temporary_cleanup = unique(
        string_cleanups(image, &body, temporary)?,
        "资源路径文字清理",
    )?;
    let mut code = CodeAssembler::new(64)?;
    let mut transfer = code.create_label();
    let mut ready = code.create_label();
    code.mov(esi, -1)?;
    compare(&mut code, dword_ptr(r14))?;
    code.jne(transfer)?;
    code.xor(esi, esi)?;
    code.movups(ptr(rbp + owner), xmm0)?;
    code.jmp(ready)?;
    code.set_label(&mut transfer)?;
    code.add_instruction(body[zero])?;
    code.set_label(&mut ready)?;
    output.replace(zero..zero + 1, &mut code)?;

    let mut code = CodeAssembler::new(64)?;
    let mut prepare = code.create_label();
    code.add_instruction(body[check])?;
    code.jne(prepare)?;
    code.test(esi, esi)?;
    code.js(body[check + 1].near_branch_target())?;
    code.set_label(&mut prepare)?;
    output.replace(check..check + 2, &mut code)?;

    let mut code = CodeAssembler::new(64)?;
    let mut key = code.create_label();
    let mut ready = code.create_label();
    code.test(esi, esi)?;
    code.jns(key)?;
    for instruction in &body[check + 2..utf8_start] {
        code.add_instruction(*instruction)?;
    }
    code.jmp(ready)?;
    code.set_label(&mut key)?;
    code.lea(rcx, ptr(rbp + destination))?;
    code.call(native.key)?;
    code.set_label(&mut ready)?;
    output.replace(check + 2..utf8_start, &mut code)?;

    let mut code = CodeAssembler::new(64)?;
    let mut md5 = code.create_label();
    let mut ready = code.create_label();
    code.test(esi, esi)?;
    code.jns(md5)?;
    for instruction in &body[utf8_start..format_start] {
        code.add_instruction(*instruction)?;
    }
    code.jmp(ready)?;
    code.set_label(&mut md5)?;
    code.lea(rcx, ptr(rbp + temporary))?;
    code.mov(rdx, r14)?;
    code.call(native.md5)?;
    code.set_label(&mut ready)?;
    output.replace(utf8_start..format_start, &mut code)?;

    let mut code = CodeAssembler::new(64)?;
    let mut data = code.create_label();
    let mut data_failed = code.create_label();
    let mut gif = code.create_label();
    let mut assigned = code.create_label();
    code.test(esi, esi)?;
    code.jns(data)?;
    for instruction in &body[format_start..initial.start] {
        code.add_instruction(*instruction)?;
    }
    code.jmp(body[initial.end].ip())?;
    code.set_label(&mut data)?;
    code.cmp(qword_ptr(rbp + temporary + 16), 0)?;
    code.je(data_failed)?;
    code.lea(rcx, ptr(rbp + owner))?;
    code.lea(rdx, ptr(rbp + temporary))?;
    code.lea(r8, ptr(rbp + destination))?;
    code.xor(r9d, r9d)?;
    code.call(native.read)?;
    code.mov(rbx, qword_ptr(rax))?;
    code.test(rbx, rbx)?;
    code.jz(data_failed)?;
    code.cmp(qword_ptr(rbx + 16), 12)?;
    code.jb(data_failed)?;
    code.mov(rcx, rbx)?;
    code.cmp(qword_ptr(rbx + 24), 16)?;
    code.cmovae(rcx, qword_ptr(rbx))?;
    code.call(native.format)?;
    code.mov(edx, 4)?;
    code.xor(r9d, r9d)?;
    let mut original = code.create_label();
    code.add_instruction(Instruction::with2(Code::Cmp_rm32_imm8, Register::EAX, 7)?)?;
    code.jne(original)?;
    code.inc(esi)?;
    code.jmp(gif)?;
    code.set_label(&mut original)?;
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
            code.inc(edx)?;
        }
        if previous.as_bytes().get(..4) != Some(&bytes[..4]) {
            code.mov(ecx, u32::from_le_bytes(bytes[..4].try_into()?))?;
        }
        if let Some(&last) = bytes.get(4)
            && previous.as_bytes().get(4) != Some(&last)
        {
            code.mov(r9b, i32::from(last))?;
        }
        code.add_instruction(Instruction::with2(
            Code::Cmp_rm32_imm8,
            Register::EAX,
            kind,
        )?)?;
        code.je(assigned)?;
        previous = extension;
    }
    code.mov(rcx, rbx)?;
    code.cmp(qword_ptr(rbx + 24), 16)?;
    code.cmovae(rcx, qword_ptr(rbx))?;
    code.cmp(dword_ptr(rcx), 0x3846_4947)?;
    code.jne(data_failed)?;
    code.cmp(word_ptr(rcx + 4), 0x6137)?;
    code.je(gif)?;
    code.cmp(word_ptr(rcx + 4), 0x6139)?;
    code.jne(data_failed)?;
    code.set_label(&mut gif)?;
    code.mov(ecx, 0x6669_672e)?;
    code.mov(edx, 4)?;
    code.xor(r9d, r9d)?;
    code.set_label(&mut assigned)?;
    code.mov(dword_ptr(rbp + formats), ecx)?;
    code.mov(byte_ptr(rbp + formats + 4), r9b)?;
    code.mov(byte_ptr(rbp + formats + 5), 0)?;
    code.mov(qword_ptr(rbp + formats + 16), rdx)?;
    code.mov(qword_ptr(rbp + formats + 24), 15)?;
    code.jmp(body[initial.end].ip())?;
    code.set_label(&mut data_failed)?;
    code.xor(ebx, ebx)?;
    code.jmp(body[temporary_cleanup.start].ip())?;
    output.replace(format_start..initial.start, &mut code)?;

    output.replace(initial.clone(), &mut CodeAssembler::new(64)?)?;
    let reset = unique(
        body.windows(3)
            .enumerate()
            .filter_map(|(index, window)| {
                (window[0].code() == Code::Mov_rm64_imm32
                    && window[0].memory_base() == Register::RBP
                    && window[0].memory_displacement64() as i64 == formats + 16
                    && window[0].immediate32to64() == 0
                    && window[1].code() == Code::Mov_rm64_imm32
                    && window[1].memory_base() == Register::RBP
                    && window[1].memory_displacement64() as i64 == formats + 24
                    && window[1].immediate32to64() == 15
                    && window[2].code() == Code::Mov_rm8_imm8
                    && window[2].memory_base() == Register::RBP
                    && window[2].memory_displacement64() as i64 == formats
                    && window[2].immediate8() == 0)
                    .then_some(index)
            })
            .collect(),
        "已转移的图片格式临时值",
    )?;
    output.replace(reset..reset + 3, &mut CodeAssembler::new(64)?)?;
    destroy(
        &mut output,
        temporary_cleanup,
        temporary,
        native.string_destroy,
    )?;
    let mut code = CodeAssembler::new(64)?;
    code.lea(rcx, ptr(rbp + destination))?;
    code.call(native.string_destroy)?;
    code.test(rbx, rbx)?;
    code.je(failed)?;
    output.replace(
        unique(
            string_cleanups(image, &body, destination)?,
            "默认图片后缀清理",
        )?,
        &mut code,
    )?;
    destroy(
        &mut output,
        final_cleanup.clone(),
        suffix,
        native.string_destroy,
    )?;
    destroy(
        &mut output,
        final_cleanup.end..epilogue(&body)?,
        owner,
        native.shared_destroy,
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
                (window[0].mnemonic() == Mnemonic::Test
                    && window[0].op0_register() == Register::BL
                    && window[0].op1_register() == Register::BL
                    && window[1].mnemonic() == Mnemonic::Je)
                    .then_some(index)
            })
            .collect(),
        "资源复制完成检查",
    )?;
    let mut code = CodeAssembler::new(64)?;
    let mut original = code.create_label();
    code.test(esi, esi)?;
    code.js(original)?;
    code.lea(rcx, ptr(rbp + destination))?;
    code.mov(rdx, rbx)?;
    code.mov(r8d, 1)?;
    code.call(native.write)?;
    code.cdqe()?;
    code.cmp(rax, qword_ptr(rbx + 16))?;
    code.sete(bl)?;
    code.jne(body[copied].ip())?;
    code.test(esi, esi)?;
    code.je(body[copied].ip())?;
    code.lea(rcx, ptr(rbp + destination))?;
    code.mov(rdx, rcx)?;
    code.mov(r8d, 92)?;
    code.mov(r9d, esi)?;
    code.call(native.image_copy)?;
    code.mov(bl, al)?;
    code.jmp(body[copied].ip())?;
    code.set_label(&mut original)?;
    code.add_instruction(body[construction])?;
    output.replace(construction..construction + 1, &mut code)?;
    let status = body[..copied]
        .iter()
        .rposition(|instruction| {
            instruction.mnemonic() == Mnemonic::Mov
                && instruction.op0_register() == Register::EBX
                && instruction.op1_register() == Register::EAX
        })
        .ok_or("找不到复制结果存储")?;
    destroy(&mut output, status + 1..copied, formats, native.set_destroy)?;
    let tail = body
        .iter()
        .rposition(|instruction| instruction.mnemonic() == Mnemonic::Ret)
        .ok_or("找不到复制工作函数返回")?
        + 1;
    if tail < body.len() {
        let removed = body[tail].ip()..native.worker.end;
        if output.instructions.iter().any(|instruction| {
            instruction.op0_kind() == OpKind::NearBranch64
                && removed.contains(&instruction.near_branch_target())
        }) || body[tail..].iter().any(|instruction| {
            callers(references, instruction.ip())
                .iter()
                .any(|function| function.start != native.worker.start)
        }) {
            return Err("复制工作函数尾部仍有引用".into());
        }
        output.replace(tail..body.len(), &mut CodeAssembler::new(64)?)?;
    }
    output.finish()
}

fn compact_data(body: &mut Body<'_, '_>, destroy: u64) -> Result<()> {
    let function = function(body.image, destroy)?;
    let targets: Vec<_> = body
        .image
        .instructions(&function)?
        .iter()
        .filter(|instruction| {
            matches!(instruction.mnemonic(), Mnemonic::Call | Mnemonic::Jmp)
                && instruction.op0_kind() == OpKind::NearBranch64
                && !function.contains(&instruction.near_branch_target())
        })
        .map(Instruction::near_branch_target)
        .collect();
    if targets.is_empty() {
        return Err("找不到图像数据清理调用".into());
    }
    let original = body.original.clone();
    for (index, window) in original.windows(3).enumerate() {
        let register = window[0].op0_register();
        if window[0].code() != Code::Mov_r64_rm64
            || window[0].op1_kind() != OpKind::Memory
            || window[1].mnemonic() != Mnemonic::Test
            || window[1].op0_register() != register
            || window[1].op1_register() != register
            || window[2].mnemonic() != Mnemonic::Je
        {
            continue;
        }
        let target = window[2].near_branch_target();
        let mut end = position(&original, target)?;
        if end <= index {
            let Some(jump) = original[index + 3..].iter().position(|instruction| {
                instruction.mnemonic() == Mnemonic::Jmp
                    && instruction.near_branch_target() == target
            }) else {
                continue;
            };
            end = index + 4 + jump;
        }
        let cleanup = &original[index..end];
        if calls(cleanup).map(|(_, target)| target).collect::<Vec<_>>() != targets {
            continue;
        }
        let saved = cleanup.iter().find(|instruction| {
            instruction.mnemonic() == Mnemonic::Mov
                && instruction.op0_kind() == OpKind::Register
                && instruction.op1_kind() == OpKind::Register
                && instruction.op1_register() == Register::EAX
        });
        let mut code = CodeAssembler::new(64)?;
        if let Some(saved) = saved {
            code.add_instruction(*saved)?;
        }
        let mut address = window[0];
        address.set_code(Code::Lea_r64_m);
        address.set_op0_register(if body.image.format() == object::BinaryFormat::MachO {
            Register::RDI
        } else {
            Register::RCX
        });
        code.add_instruction(address)?;
        code.call(destroy)?;
        if let Some(saved) = saved {
            code.add_instruction(Instruction::with2(
                Code::Mov_r32_rm32,
                Register::EAX,
                saved.op0_register(),
            )?)?;
        }
        if original[end - 1].mnemonic() == Mnemonic::Jmp {
            code.add_instruction(original[end - 1])?;
        }
        body.replace(index..end, &mut code)?;
    }
    Ok(())
}

fn encoder(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let mut output = Body::new(image, &native.encoder)?;
    let body = output.original.clone();
    let macos = image.format() == object::BinaryFormat::MachO;
    let parameter = if macos { Register::EDX } else { Register::R8D };
    let guard = unique(
        body.windows(2)
            .enumerate()
            .filter_map(|(index, window)| {
                (window[0].mnemonic() == Mnemonic::Cmp
                    && window[0].op0_register() == parameter
                    && window[0].op1_kind() == OpKind::Immediate8to32
                    && window[0].immediate8to32() == 3
                    && window[1].mnemonic() == Mnemonic::Jne)
                    .then_some(index)
            })
            .collect(),
        "WXGF 输出格式条件",
    )?;
    let register = if macos {
        Register::XMM0
    } else {
        Register::XMM6
    };
    let options: Vec<_> = body
        .iter()
        .enumerate()
        .filter_map(|(index, instruction)| {
            (instruction.mnemonic() == Mnemonic::Movaps
                && instruction.op0_register() == register
                && instruction.is_ip_rel_memory_operand())
            .then_some(index)
        })
        .collect();
    if macos {
        let &first = options.first().ok_or("找不到 WXGF 编码选项")?;
        let store = body[first + 1];
        if store.mnemonic() != Mnemonic::Movaps
            || store.memory_base() != Register::RBP
            || store.op1_register() != Register::XMM0
        {
            return Err("无法识别 WXGF 编码选项存储".into());
        }
        let slot = store.memory_displacement64() as i64;
        let mut code = CodeAssembler::new(64)?;
        let mut ready = code.create_label();
        code.add_instruction(body[first])?;
        code.add_instruction(body[guard])?;
        code.je(ready)?;
        code.cmp(edx, 1)?;
        code.jne(body[guard + 1].near_branch_target())?;
        code.mov(eax, 3)?;
        code.movd(xmm0, eax)?;
        code.set_label(&mut ready)?;
        code.add_instruction(store)?;
        output.replace(guard..guard + 2, &mut code)?;
        output.replace(first..first + 2, &mut CodeAssembler::new(64)?)?;
        for &index in &options[1..] {
            if body[index].ip_rel_memory_address() != body[first].ip_rel_memory_address() {
                return Err("WXGF 编码选项不一致".into());
            }
            let mut code = CodeAssembler::new(64)?;
            code.movaps(xmm0, ptr(rbp + slot))?;
            output.replace(index..index + 1, &mut code)?;
        }
    } else {
        let options = unique(options, "WXGF 编码选项")?;
        let mut code = CodeAssembler::new(64)?;
        code.add_instruction(body[options])?;
        code.add_instruction(body[guard])?;
        code.je(body[guard + 1].next_ip())?;
        code.cmp(r8d, 1)?;
        code.jne(body[guard + 1].near_branch_target())?;
        code.mov(eax, 3)?;
        code.movd(xmm6, eax)?;
        output.replace(guard..guard + 2, &mut code)?;
        output.replace(options..options + 1, &mut CodeAssembler::new(64)?)?;
    }
    compact_data(&mut output, native.data_destroy)?;
    output.finish()
}

fn convert(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let mut output = Body::new(image, &native.convert)?;
    let body = output.original.clone();
    let macos = image.format() == object::BinaryFormat::MachO;
    if !macos
        && !body
            .iter()
            .take_while(|instruction| instruction.mnemonic() != Mnemonic::Call)
            .any(|instruction| {
                instruction.mnemonic() == Mnemonic::Mov
                    && instruction.op0_kind() == OpKind::Register
                    && instruction.op1_kind() == OpKind::Register
                    && instruction.op0_register() == Register::RDI
                    && instruction.op1_register() == Register::RDX
            })
    {
        return Err("无法识别图像转换目标路径".into());
    }
    let destination = if macos {
        saved(&body, Register::RSI)?
    } else {
        Register::RDI
    };
    let format = if macos { Register::EDX } else { Register::R8D };
    let parameter = argument(&body, call(&body, native.encoder.start)?, format)?;
    if parameter.code() != Code::Mov_r32_imm32 || parameter.immediate32() != 3 {
        return Err("无法识别图像转换格式参数".into());
    }
    let index = position(&body, parameter.ip())?;
    let mut code = CodeAssembler::new(64)?;
    let mut ready = code.create_label();
    code.add_instruction(parameter)?;
    if macos {
        code.movzx(r9d, byte_ptr(destination))?;
        code.shr(r9d, 1)?;
        code.cmovb(r9, qword_ptr(destination) + 8)?;
        code.lea(rax, ptr(destination) + 1)?;
        code.cmovb(rax, qword_ptr(destination) + 16)?;
        code.cmp(r9, 4)?;
        code.jb(ready)?;
    } else {
        code.mov(r9, qword_ptr(rdi + 16))?;
        code.cmp(r9, 4)?;
        code.jb(ready)?;
        code.mov(rax, rdi)?;
        code.cmp(qword_ptr(rdi + 24), 16)?;
        code.cmovae(rax, qword_ptr(rdi))?;
    }
    code.mov(eax, dword_ptr(rax + r9 - 4))?;
    code.or(eax, 0x2020_2000)?;
    code.cmp(eax, 0x6669_672e)?;
    code.jne(ready)?;
    if macos {
        code.mov(edx, 1)?;
    } else {
        code.mov(r8d, 1)?;
    }
    code.set_label(&mut ready)?;
    output.replace(index..index + 1, &mut code)?;
    compact_data(&mut output, native.data_destroy)?;
    output.finish()
}

fn compact_string(body: &mut Body<'_, '_>, target: u64) -> Result<()> {
    let macos = body.image.format() == object::BinaryFormat::MachO;
    let mut deallocations = Vec::new();
    if macos {
        let range = function(body.image, target)?;
        deallocations = body
            .image
            .instructions(&range)?
            .iter()
            .filter(|op| {
                matches!(op.mnemonic(), Mnemonic::Call | Mnemonic::Jmp)
                    && op.op0_kind() == OpKind::NearBranch64
                    && !range.contains(&op.near_branch_target())
            })
            .map(Instruction::near_branch_target)
            .collect();
        if deallocations.is_empty() {
            return Err("找不到字符串内存释放调用".into());
        }
    }
    let mut found = Vec::new();
    for instruction in &body.original {
        if instruction.memory_base() != Register::RBP {
            continue;
        }
        let slot = if macos
            && instruction.code() == Code::Test_rm8_imm8
            && instruction.immediate8() == 1
        {
            instruction.memory_displacement64() as i64
        } else if !macos
            && instruction.code() == Code::Mov_r64_rm64
            && instruction.op0_register() == Register::RAX
        {
            instruction.memory_displacement64() as i64 - 24
        } else {
            continue;
        };
        for range in string_cleanups(body.image, &body.original, slot)? {
            let reusable = if macos {
                calls(&body.original[range.clone()])
                    .map(|(_, target)| target)
                    .collect::<Vec<_>>()
                    == deallocations
            } else {
                body.original[range.clone()].iter().any(|instruction| {
                    instruction.mnemonic() == Mnemonic::Lea
                        && instruction.op0_register() == Register::RDX
                        && instruction.memory_base() == Register::RAX
                        && instruction.memory_displacement64() == 1
                })
            };
            if reusable {
                found.push((range.start, range.end, slot));
            }
        }
    }
    found.sort_unstable();
    found.dedup();
    let &(start, end, slot) = found.last().ok_or("找不到可复用的字符串清理")?;
    if macos {
        for (start, end, slot) in found {
            destroy(body, start..end, slot, target)?;
        }
        Ok(())
    } else {
        destroy(body, start..end, slot, target)
    }
}

fn schedule(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let mut output = Body::new(image, &native.schedule)?;
    let body = output.original.clone();
    let exists = call(&body, native.exists)?;
    let test = body[exists + 1..]
        .iter()
        .position(|instruction| instruction.mnemonic() == Mnemonic::Test)
        .map(|index| exists + 1 + index)
        .ok_or("找不到资源路径检查结果")?;
    if body[test].op0_register() != Register::AL
        || body[test].op1_register() != Register::AL
        || body[test + 1].mnemonic() != Mnemonic::Je
    {
        return Err("无法识别资源路径检查分支".into());
    }
    let mut code = CodeAssembler::new(64)?;
    code.add_instruction(body[test])?;
    code.jne(body[test + 1].next_ip())?;
    if image.format() == object::BinaryFormat::MachO {
        let (path_call, path_target) = calls(&body[..exists])
            .next_back()
            .ok_or("找不到消息资源路径调用")?;
        let setup = argument(&body, path_call, Register::RDI)?;
        let dst = argument(&body, position(&body, setup.ip())?, setup.op1_register())?;
        let start = position(&body, dst.ip())?
            .checked_sub(4)
            .ok_or("找不到路径初始化")?;
        let init = &body[start..start + 4];
        let callee = image.instructions(&function(image, path_target)?)?;
        let slot = dst.memory_displacement64();
        let duplicate = |seq: &[Instruction], base: Register, offset: u64| {
            seq.len() == 4
                && seq[0].code() == Code::Mov_r64_imm64
                && seq[1].code() == Code::Mov_rm64_r64
                && seq[1].op1_register() == seq[0].op0_register()
                && seq[1].memory_base() == base
                && seq[1].memory_displacement64() == offset.wrapping_add(16)
                && seq[2].mnemonic() == Mnemonic::Movaps
                && seq[2].is_ip_rel_memory_operand()
                && matches!(seq[3].mnemonic(), Mnemonic::Movaps | Mnemonic::Movups)
                && seq[3].op0_kind() == OpKind::Memory
                && seq[3].op1_register() == seq[2].op0_register()
                && seq[3].memory_base() == base
                && seq[3].memory_displacement64() == offset
        };
        let before = calls(&callee).next().ok_or("找不到路径构造")?.0;
        if dst.mnemonic() != Mnemonic::Lea
            || dst.memory_base() != Register::RBP
            || setup.mnemonic() != Mnemonic::Mov
            || !duplicate(init, Register::RBP, slot)
            || !callee[..before].windows(4).any(|seq| {
                duplicate(seq, Register::RDI, 0)
                    && seq[0].immediate64() == init[0].immediate64()
                    && image.data(seq[2].ip_rel_memory_address(), 16).ok()
                        == image.data(init[2].ip_rel_memory_address(), 16).ok()
            })
        {
            return Err("路径构造没有相同的初始值".into());
        }
        output.replace(start..start + 4, &mut CodeAssembler::new(64)?)?;
        let message = argument(&body, path_call, Register::RSI)?;
        if message.mnemonic() != Mnemonic::Mov
            || message.op1_kind() != OpKind::Register
            || !matches!(
                message.op1_register(),
                Register::RBX | Register::R12 | Register::R13 | Register::R14 | Register::R15
            )
        {
            return Err("找不到资源消息的保存寄存器".into());
        }
        compare(&mut code, dword_ptr(message.op1_register()))?;
    } else {
        compare(&mut code, dword_ptr(rdi))?;
    }
    code.jne(body[test + 1].near_branch_target())?;
    output.replace(test..test + 2, &mut code)?;
    output.finish()
}

fn filename(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let mut output = Body::new(image, &native.filename)?;
    let body = output.original.clone();
    let branch = unique(
        body.windows(2)
            .enumerate()
            .filter_map(|(index, window)| {
                (window[0].mnemonic() == Mnemonic::Cmp
                    && window[0].op0_register() == Register::RAX
                    && window[0].op1_kind() == OpKind::Immediate8to64
                    && window[0].immediate8to64() == 3
                    && window[1].mnemonic() == Mnemonic::Je)
                    .then_some(index)
            })
            .collect(),
        "图片文件命名分支",
    )?;
    if image.format() == object::BinaryFormat::MachO {
        let this = saved(&body, Register::RSI)?;
        let load = unique(
            body[..branch]
                .iter()
                .enumerate()
                .filter_map(|(i, op)| {
                    (op.mnemonic() == Mnemonic::Cmp
                        && op.op0_kind() == OpKind::Register
                        && op.op1_kind() == OpKind::Immediate8to64
                        && op.immediate8to64() == 49)
                        .then(|| argument(&body, i, op.op0_register()).ok())
                        .flatten()
                        .filter(|op| {
                            op.code() == Code::Mov_r32_rm32
                                && op.memory_base() == this
                                && op.memory_displacement64() == 8
                        })
                })
                .collect(),
            "文件名的消息类型",
        )?;
        let i = position(&body, load.ip())?;
        let mut code = CodeAssembler::new(64)?;
        let mut regular = code.create_label();
        code.add_instruction(load)?;
        compare(&mut code, dword_ptr(this))?;
        code.jne(regular)?;
        code.add_instruction(Instruction::with2(
            Code::Mov_r32_imm32,
            load.op0_register(),
            3u32,
        )?)?;
        code.set_label(&mut regular)?;
        output.replace(i..i + 1, &mut code)?;
        compact_string(&mut output, native.string_destroy)?;
        return output.finish();
    }
    let (message, start) = unique(
        body[..branch]
            .windows(3)
            .filter_map(|window| {
                (window[0].code() == Code::Mov_r32_rm32
                    && window[0].op0_register() == Register::EAX
                    && window[0].memory_displacement64() == 8
                    && window[1].mnemonic() == Mnemonic::Cmp
                    && window[1].op0_register() == Register::RAX
                    && window[1].op1_kind() == OpKind::Immediate8to64
                    && window[1].immediate8to64() == 49
                    && window[2].mnemonic() == Mnemonic::Jne)
                    .then_some((window[0].memory_base(), window[2].near_branch_target()))
            })
            .collect(),
        "消息类型合成",
    )?;
    let start = position(&body, start)?;
    let mut code = CodeAssembler::new(64)?;
    compare(&mut code, dword_ptr(message))?;
    code.je(body[branch + 1].near_branch_target())?;
    code.add_instruction(body[start])?;
    output.replace(start..start + 1, &mut code)?;
    compact_string(&mut output, native.string_destroy)?;
    output.finish()
}

fn clipboard(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let mut output = Body::new(image, &native.copy)?;
    let body = output.original.clone();
    let check = call(&body, native.image_check)?;
    let receiver = if image.format() == object::BinaryFormat::MachO {
        Register::RDI
    } else {
        Register::RCX
    };
    let source = unique(
        body[..check]
            .iter()
            .enumerate()
            .filter_map(|(index, i)| {
                let address = i.code() == Code::Lea_r64_m
                    && i.memory_base() == receiver
                    && i.memory_index() == Register::None
                    && i.memory_displacement64() as i64 == native.message_field;
                let offset = i.mnemonic() == Mnemonic::Add
                    && i.op0_register() == receiver
                    && i.op1_kind() == OpKind::Immediate32to64
                    && i.immediate32to64() == native.message_field;
                (address || offset).then_some(index)
            })
            .collect(),
        "剪贴板的消息参数",
    )?;
    let result = body[check + 1];
    if result.mnemonic() != Mnemonic::Mov
        || result.op0_kind() != OpKind::Register
        || !matches!(result.op1_register(), Register::AL | Register::EAX)
    {
        return Err("无法识别剪贴板图片标志".into());
    }
    let flag = body[check + 2..]
        .iter()
        .find(|i| {
            i.code() == Code::Mov_rm8_r8
                && i.op0_kind() == OpKind::Memory
                && i.op1_register().full_register() == result.op0_register().full_register()
        })
        .ok_or("找不到复制回调的图片标志")?
        .op1_register();
    let mut code = CodeAssembler::new(64)?;
    if image.format() == object::BinaryFormat::MachO {
        let dispatch = image.instructions(&native.delegate)?;
        let slots: BTreeSet<_> = dispatch
            .windows(2)
            .filter_map(|w| {
                let (call, cmp) = (&w[0], &w[1]);
                (call.code() == Code::Call_rm64
                    && call.op0_kind() == OpKind::Memory
                    && cmp.code() == Code::Cmp_rm32_imm8
                    && cmp.op0_register() == Register::EAX
                    && cmp.immediate8to32() == 10)
                    .then_some(call.memory_displacement64())
            })
            .collect();
        let slot = unique(slots.into_iter().collect(), "图片预览的聊天项类型调用")?;
        let method = pointed(image, native.view_table + slot)?;
        let getter = image.instructions(&function(image, method)?)?;
        let kind = unique(
            getter
                .iter()
                .take_while(|i| i.mnemonic() != Mnemonic::Ret)
                .filter(|i| {
                    i.code() == Code::Mov_r32_rm32
                        && i.op0_register() == Register::EAX
                        && i.memory_base() == receiver
                        && i.memory_index() == Register::None
                })
                .map(|i| i.memory_displacement64() as i64)
                .collect(),
            "聊天项类型字段",
        )?;
        code.add_instruction(body[source])?;
        code.cmp(
            dword_ptr(body[source].op0_register()) + (kind - native.message_field),
            22,
        )?;
        code.add_instruction(Instruction::with1(Code::Sete_rm8, flag)?)?;
    } else {
        code.lea(rax, ptr(Register::RIP) + native.view_table)?;
        code.add_instruction(Instruction::with2(
            Code::Cmp_rm64_r64,
            iced_x86::MemoryOperand::with_base(receiver),
            Register::RAX,
        )?)?;
        code.add_instruction(Instruction::with1(Code::Sete_rm8, flag)?)?;
        code.add_instruction(body[source])?;
    }
    output.replace(source..source + 1, &mut code)?;
    let mut code = CodeAssembler::new(64)?;
    if result.op1_register() == Register::AL {
        code.add_instruction(Instruction::with2(Code::Or_rm8_r8, flag, Register::AL)?)?;
    } else {
        code.add_instruction(Instruction::with2(Code::Or_rm8_r8, Register::AL, flag)?)?;
        code.add_instruction(result)?;
    }
    output.replace(check + 1..check + 2, &mut code)?;
    if image.format() == object::BinaryFormat::MachO {
        // Release the clipboard callback's temporary owner with its own unwind destructor.
        let returned = epilogue(&body)?;
        let original_drop = image.instructions(&function(image, native.shared_destroy)?)?;
        let release = original_drop
            .iter()
            .find(|op| op.code() == Code::Jmp_rel32_64)
            .map(Instruction::near_branch_target);
        if let Some(release) = release {
            let cleanups = calls(&body[returned..])
                .filter_map(|(index, t)| {
                    stack_argument(&body, returned + index, Register::RDI)
                        .ok()
                        .map(|slot| (slot, t))
                })
                .collect::<Vec<_>>();
            for (index, w) in body[..returned].windows(13).enumerate() {
                let slot = w[0].memory_displacement64() as i64 - 8;
                let reg = w[0].op0_register();
                if w[0].code() != Code::Mov_r64_rm64
                    || w[0].memory_base() != Register::RBP
                    || w[1].mnemonic() != Mnemonic::Test
                    || w[1].op0_register() != reg
                    || w[1].op1_register() != reg
                    || w[2].mnemonic() != Mnemonic::Je
                    || w[2].near_branch_target() != w[12].ip()
                    || w[3].mnemonic() != Mnemonic::Mov
                    || w[3].op0_register() != Register::RAX
                    || w[3].immediate32to64() != -1
                    || w[4].mnemonic() != Mnemonic::Xadd
                    || !w[4].has_lock_prefix()
                    || w[4].memory_base() != reg
                    || w[4].memory_displacement64() != 8
                    || w[4].op1_register() != Register::RAX
                    || w[5].mnemonic() != Mnemonic::Test
                    || w[5].op0_register() != Register::RAX
                    || w[5].op1_register() != Register::RAX
                    || w[6].mnemonic() != Mnemonic::Jne
                    || w[6].near_branch_target() != w[12].ip()
                {
                    continue;
                }
                if w[7].code() != Code::Mov_r64_rm64
                    || w[7].op0_register() != Register::RAX
                    || w[7].memory_base() != reg
                    || w[7].memory_displacement64() != 0
                    || [8, 10].iter().any(|&i| {
                        w[i].mnemonic() != Mnemonic::Mov
                            || w[i].op0_register() != Register::RDI
                            || w[i].op1_register() != reg
                    })
                    || w[9].code() != Code::Call_rm64
                    || w[9].memory_base() != Register::RAX
                    || w[9].memory_displacement64() != 16
                    || w[12].mnemonic() != Mnemonic::Mov
                    || w[12].op0_register() != reg
                    || w[12].memory_base() == reg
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
                let drop = image.instructions(&function(image, *target)?)?;
                if drop.len() != original_drop.len()
                    || !drop.iter().zip(&original_drop).all(|(a, b)| {
                        let mut a = *a;
                        let mut b = *b;
                        if a.is_jcc_short_or_near() && b.is_jcc_short_or_near() {
                            a.set_near_branch64(a.near_branch_target() - *target);
                            b.set_near_branch64(b.near_branch_target() - native.shared_destroy);
                        }
                        a == b
                    })
                {
                    continue;
                }
                destroy(&mut output, index..end, slot, *target)?;
                break;
            }
        }
    }
    output.finish()
}

fn empty(image: &Image<'_>, address: u64) -> Result<bool> {
    let mut decoder = Decoder::with_ip(64, image.data(address, 16)?, address, DecoderOptions::NONE);
    let mut first = decoder.decode();
    if first.code() == Code::Push_r64 && first.op0_register() == Register::RBP {
        let frame = decoder.decode();
        let leave = decoder.decode();
        if frame.mnemonic() != Mnemonic::Mov
            || frame.op0_register() != Register::RBP
            || frame.op1_register() != Register::RSP
            || leave.code() != Code::Pop_r64
            || leave.op0_register() != Register::RBP
        {
            return Ok(false);
        }
        first = decoder.decode();
    }
    Ok(first.mnemonic() == Mnemonic::Ret)
}

fn menu(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let mut output = Body::new(image, &native.menu)?;
    let body = output.original.clone();
    let macos = image.format() == object::BinaryFormat::MachO;
    let this = if macos {
        saved(&body, Register::RDI)?
    } else {
        Register::RSI
    };
    let table = unique(tables(image, referenced(&body))?, "表情菜单回调")?;
    let table_index = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, instruction)| {
                (instruction.is_ip_rel_memory_operand()
                    && instruction.ip_rel_memory_address() == table)
                    .then_some(index)
            })
            .collect(),
        "表情菜单回调构造",
    )?;
    let callback = &body[table_index + 1];
    if callback.mnemonic() != Mnemonic::Mov
        || callback.memory_base() != Register::RBP
        || callback.op1_register() != Register::RAX
    {
        return Err("无法识别表情菜单回调存储".into());
    }
    let storage = callback.memory_displacement64() as i64;
    let action_register = if macos { Register::ESI } else { Register::EDX };
    let action = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, instruction)| {
                (instruction.code() == Code::Mov_r32_imm32
                    && instruction.op0_register() == action_register
                    && instruction.immediate32() == 0x3f9)
                    .then_some(index)
            })
            .collect(),
        "添加表情菜单项",
    )?;
    let append = calls(&body[action..])
        .next()
        .map(|(index, _)| action + index)
        .ok_or("找不到表情菜单添加调用")?;
    let role_register = if macos { Register::RCX } else { Register::R9 };
    let role_slot = stack_argument(&body, append, role_register)?;
    let role = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, instruction)| {
                (instruction.code() == Code::Mov_rm32_imm32
                    && instruction.memory_base() == Register::RBP
                    && instruction.memory_displacement64() as i64 == role_slot
                    && instruction.immediate32() == 11)
                    .then_some(index)
            })
            .collect(),
        "表情菜单类型",
    )?;
    let (text, text_getter) = if macos {
        let copy = image.instructions(&function(image, native.copy_text)?)?;
        let catalog = copy
            .iter()
            .find(|op| op.is_ip_rel_memory_operand())
            .ok_or("找不到菜单文字目录")?
            .ip_rel_memory_address();
        let mut labels = Vec::new();
        for (index, target) in calls(&body[..role]) {
            let Ok(range) = function(image, target) else {
                continue;
            };
            if image
                .instructions(&range)?
                .iter()
                .find(|op| op.is_ip_rel_memory_operand())
                .is_some_and(|op| op.ip_rel_memory_address() == catalog)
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
            .rfind(|op| op.code() == Code::Jmp_rel32_64)
            .ok_or("找不到菜单构造返回")?
            .near_branch_target()
    };
    let finish = body
        .iter()
        .enumerate()
        .skip(append + 1)
        .rfind(|(_, op)| op.code() == Code::Jmp_rel32_64 && op.near_branch_target() == returned)
        .map(|(index, _)| index)
        .ok_or("找不到菜单构造返回")?;
    let (initialize, context, context_start) = if macos {
        let input = saved(&body, Register::RSI)?;
        let context = unique(
            calls(&body[..table_index])
                .filter_map(|(index, _)| {
                    argument(&body, index, Register::RDI)
                        .ok()
                        .filter(|op| {
                            op.code() == Code::Mov_r64_rm64
                                && op.memory_base() == input
                                && op.memory_displacement64() == 0
                        })
                        .map(|_| index)
                })
                .collect(),
            "菜单上下文",
        )?;
        let context_start = position(&body, argument(&body, context, Register::RDI)?.ip())?;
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
                op.code() == Code::Mov_r64_rm64
                    && op.memory_base() == input
                    && op.memory_displacement64() == 8
            })
            .ok_or("找不到继承菜单参数初始化")?;
        (initialize..context_start, context, context_start)
    } else {
        let mut inherited = Vec::new();
        for (index, target) in calls(&body[..table_index]) {
            let bytes = image.data(target, 16)?;
            if Decoder::with_ip(64, bytes, target, DecoderOptions::NONE)
                .into_iter()
                .any(|instruction| {
                    instruction.code() == Code::Mov_r64_rm64
                        && instruction.op0_register() == Register::RSI
                        && instruction.memory_base() == Register::RDX
                        && instruction.memory_displacement64() == 8
                })
            {
                inherited.push(index);
            }
        }
        let inherited = unique(inherited, "继承菜单调用")?;
        let initialize = body[..inherited]
            .iter()
            .rposition(|instruction| {
                instruction.mnemonic() == Mnemonic::Xorps
                    && instruction.op0_register() == Register::XMM0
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
        .position(|instruction| {
            instruction.code() == Code::Mov_r64_rm64
                && instruction.memory_base() == this
                && instruction.memory_displacement64() as i64 == native.info_field
        })
        .map(|index| context + 1 + index)
        .ok_or("找不到表情可用性检查")?;
    let receiver = if macos { Register::RDI } else { Register::RCX };
    let available = if macos {
        body[information + 1..]
            .iter()
            .position(|op| {
                op.mnemonic() == Mnemonic::Lea
                    && op.op0_register() == receiver
                    && op.memory_base() == this
                    && op.memory_displacement64() as i64 == native.message_field
            })
            .map(|index| information + 1 + index)
            .ok_or("找不到表情收藏条件")?
    } else {
        information + 3
    };
    if body[available].mnemonic() != Mnemonic::Lea
        || body[available].op0_register() != receiver
        || body[available].memory_base() != this
        || body[available].memory_displacement64() as i64 != native.message_field
    {
        return Err("无法识别表情收藏条件".into());
    }
    let mut code = CodeAssembler::new(64)?;
    code.mov(dword_ptr(rbp + role_slot), 1)?;
    output.replace(initialize, &mut code)?;
    let mut code = CodeAssembler::new(64)?;
    let mut favorite = code.create_label();
    let mut favorite_only = code.create_label();
    if !macos {
        code.cmp(dword_ptr(rbp + role_slot), 1)?;
        code.jne(favorite)?;
    }
    if macos {
        code.lea(rdi, ptr(this) + native.message_field)?;
        code.call(native.copy_blocked)?;
        code.test(al, al)?;
        code.jne(favorite_only)?;
        code.lea(rdi, ptr(rbp + storage))?;
        code.mov(rsi, qword_ptr(this) + native.info_field)?;
        code.call(native.path)?;
        code.movzx(eax, byte_ptr(rbp + storage))?;
        code.shr(eax, 1)?;
        code.cmovb(rax, qword_ptr(rbp + storage + 8))?;
        code.test(rax, rax)?;
        code.setne(byte_ptr(rbp + role_slot))?;
        code.lea(rdi, ptr(rbp + storage))?;
        code.call(native.path_destroy)?;
        code.cmp(dword_ptr(rbp + role_slot), 1)?;
        code.je(body[text].ip())?;
    } else {
        code.lea(rcx, ptr(rsi + native.message_field))?;
        code.call(native.copy_blocked)?;
        code.test(al, al)?;
        code.jne(favorite_only)?;
        code.mov(rcx, qword_ptr(rsi + native.info_field))?;
        code.lea(rdx, ptr(rbp + storage))?;
        code.call(native.path)?;
        code.mov(rbx, qword_ptr(rbp + storage + 16))?;
        code.lea(rcx, ptr(rbp + storage))?;
        code.call(native.path_destroy)?;
        code.test(rbx, rbx)?;
        code.jne(body[table_index].ip())?;
    }
    code.set_label(&mut favorite_only)?;
    code.mov(dword_ptr(rbp + role_slot), 11)?;
    code.set_label(&mut favorite)?;
    code.add_instruction(body[available])?;
    let repeat = if macos {
        code.assemble_options(
            output.cursor,
            iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS,
        )?
        .label_ip(&favorite_only)?
    } else {
        body[context_start].ip()
    };
    output.replace(available..available + 1, &mut code)?;
    let mut code = CodeAssembler::new(64)?;
    let mut chosen = code.create_label();
    code.add_instruction(body[table_index])?;
    code.cmp(dword_ptr(rbp + role_slot), 1)?;
    code.jne(chosen)?;
    code.lea(rax, ptr(Register::RIP) + native.copy_table)?;
    code.set_label(&mut chosen)?;
    output.replace(table_index..table_index + 1, &mut code)?;
    output.replace(role..role + 1, &mut CodeAssembler::new(64)?)?;
    let mut code = CodeAssembler::new(64)?;
    let mut original = code.create_label();
    let mut ready = code.create_label();
    code.cmp(dword_ptr(rbp + role_slot), 1)?;
    code.jne(original)?;
    code.call(native.copy_text)?;
    code.jmp(ready)?;
    code.set_label(&mut original)?;
    code.call(text_getter)?;
    code.set_label(&mut ready)?;
    output.replace(text..text + 1, &mut code)?;
    let mut code = CodeAssembler::new(64)?;
    let mut ready = code.create_label();
    code.add_instruction(body[action])?;
    code.cmp(dword_ptr(rbp + role_slot), 1)?;
    code.jne(ready)?;
    if macos {
        code.mov(esi, 0x3f0)?;
    } else {
        code.mov(edx, 0x3f0)?;
    }
    code.set_label(&mut ready)?;
    output.replace(action..action + 1, &mut code)?;
    for (index, instruction) in body.iter().enumerate().take(finish).skip(append + 1) {
        if matches!(instruction.mnemonic(), Mnemonic::Je | Mnemonic::Jne)
            && instruction.near_branch_target() == returned
        {
            let mut branch = *instruction;
            branch.set_near_branch64(body[finish].ip());
            let mut code = CodeAssembler::new(64)?;
            code.add_instruction(branch)?;
            output.replace(index..index + 1, &mut code)?;
        }
    }
    let mut code = CodeAssembler::new(64)?;
    code.cmp(dword_ptr(rbp + role_slot), 1)?;
    code.jne(returned)?;
    if !macos {
        code.mov(dword_ptr(rbp + role_slot), 11)?;
    }
    code.jmp(repeat)?;
    output.replace(finish..finish + 1, &mut code)?;
    compact_string(&mut output, native.string_destroy)?;
    output.finish()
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
    let mut output = Body::new(image, &native.click)?;
    let body = output.original.clone();
    let invoked = unique(
        body.iter()
            .enumerate()
            .filter_map(|(index, instruction)| {
                (instruction.code() == Code::Call_rm64
                    && instruction.op0_kind() == OpKind::Memory
                    && instruction.memory_displacement64() == delegate)
                    .then_some(index)
            })
            .collect(),
        "图片预览分派调用",
    )?;
    let receiver = if image.format() == object::BinaryFormat::MachO {
        Register::RDI
    } else {
        Register::RCX
    };
    let this = saved(&body, receiver)?;
    let mut code = CodeAssembler::new(64)?;
    compare(&mut code, dword_ptr(this) + native.message_field)?;
    code.je(body[epilogue(&body)?].ip())?;
    code.add_instruction(body[invoked + 1])?;
    output.replace(invoked + 1..invoked + 2, &mut code)?;
    compact_string(&mut output, native.string_destroy)?;
    edits.extend(output.finish()?);
    let mut output = Body::new(image, &native.delegate)?;
    let body = output.original.clone();
    let kinds: BTreeSet<_> = body
        .iter()
        .filter(|instruction| {
            instruction.mnemonic() == Mnemonic::Cmp
                && instruction.op0_register() == Register::EAX
                && instruction.op1_kind() == OpKind::Immediate8to32
        })
        .map(Instruction::immediate8to32)
        .collect();
    if kinds != BTreeSet::from([10, 11, 12, 13, 26]) {
        return Err("无法识别媒体预览类型集合".into());
    }
    let branch = unique(
        body.windows(2)
            .enumerate()
            .filter_map(|(index, window)| {
                (window[0].mnemonic() == Mnemonic::Cmp
                    && window[0].op0_register() == Register::EAX
                    && window[0].op1_kind() == OpKind::Immediate8to32
                    && window[0].immediate8to32() == 10
                    && window[1].mnemonic() == Mnemonic::Je)
                    .then_some(index)
            })
            .collect(),
        "图片预览类型检查",
    )?;
    let start = unique(
        body.windows(2)
            .filter_map(|window| {
                (window[0].mnemonic() == Mnemonic::Cmp
                    && window[0].op0_register() == Register::EAX
                    && window[0].op1_kind() == OpKind::Immediate8to32
                    && window[0].immediate8to32() == 26
                    && window[1].mnemonic() == Mnemonic::Jne)
                    .then_some(window[1].near_branch_target())
            })
            .collect(),
        "普通消息预览分派",
    )?;
    let start = position(&body, start)?;
    let accepted = body[branch + 1].near_branch_target();
    let end = position(&body, accepted)?;
    let returned = if image.format() == object::BinaryFormat::MachO {
        body[epilogue(&body)?].ip()
    } else {
        body.last()
            .filter(|instruction| instruction.mnemonic() == Mnemonic::Jmp)
            .ok_or("找不到预览分派返回")?
            .near_branch_target()
    };
    let mut code = CodeAssembler::new(64)?;
    code.lea(edx, ptr(rax - 10))?;
    code.cmp(edx, 3)?;
    code.jbe(accepted)?;
    code.cmp(eax, 22)?;
    code.je(accepted)?;
    code.jmp(returned)?;
    output.replace(start..end, &mut code)?;
    if image.format() == object::BinaryFormat::Pe {
        let tail = body
            .iter()
            .rposition(|instruction| instruction.mnemonic() == Mnemonic::Ret)
            .ok_or("找不到预览分派结束位置")?
            + 1;
        output.replace(tail..body.len(), &mut CodeAssembler::new(64)?)?;
    }
    edits.extend(output.finish()?);
    Ok(edits)
}

fn preview(image: &Image<'_>, native: &Native, references: &References) -> Result<Vec<Edit>> {
    let mut output = Body::new(image, &native.preview)?;
    let body = output.original.clone();
    let macos = image.format() == object::BinaryFormat::MachO;
    let parameters = if macos {
        [Register::RDI, Register::RSI]
    } else {
        [Register::RCX, Register::RDX]
    };
    let mut types = Vec::new();
    for (index, target) in calls(&body) {
        let Ok(function) = function(image, target) else {
            continue;
        };
        types.extend(
            image
                .instructions(&function)?
                .iter()
                .take_while(|instruction| instruction.mnemonic() != Mnemonic::Call)
                .filter_map(|instruction| {
                    (instruction.code() == Code::Mov_rm32_r32
                        && instruction.op0_kind() == OpKind::Memory
                        && instruction.memory_base() == parameters[0]
                        && instruction.memory_index() == Register::None
                        && instruction.op1_register().full_register() == parameters[1])
                        .then_some((index, target, instruction.memory_displacement64() as i64))
                }),
        );
    }
    let (type_call, type_setter, kind) = unique(types, "预览项目类型设置")?;
    let mut setters = BTreeSet::new();
    for caller in callers(references, type_setter) {
        let instructions = image.instructions(&caller)?;
        let emoticon = calls(&instructions).any(|(index, target)| {
            target == type_setter
                && argument(&instructions, index, parameters[1]).is_ok_and(|argument| {
                    argument.code() == Code::Mov_r32_imm32 && argument.immediate32() == 3
                })
        });
        if !emoticon {
            continue;
        }
        for (_, target) in calls(&instructions) {
            let Ok(function) = function(image, target) else {
                continue;
            };
            let setter = image.instructions(&function)?;
            if (!macos && calls(&setter).next().is_some())
                || !setter
                    .iter()
                    .take_while(|instruction| instruction.mnemonic() != Mnemonic::Call)
                    .any(|instruction| {
                        instruction.code() == Code::Mov_r64_rm64
                            && instruction.memory_base() == parameters[1]
                            && instruction.memory_displacement64() == 8
                    })
            {
                continue;
            }
            let receivers: BTreeSet<_> = setter
                .iter()
                .take_while(|op| op.mnemonic() != Mnemonic::Call)
                .filter_map(|op| {
                    (op.mnemonic() == Mnemonic::Mov
                        && op.op0_kind() == OpKind::Register
                        && op.op1_register() == parameters[0])
                        .then_some(op.op0_register())
                })
                .chain([parameters[0]])
                .collect();
            let fields = setter
                .iter()
                .filter(|instruction| {
                    instruction.op0_kind() == OpKind::Memory
                        && receivers.contains(&instruction.memory_base())
                        && instruction.memory_index() == Register::None
                })
                .flat_map(|instruction| {
                    let offset = instruction.memory_displacement64() as i64;
                    let size = if instruction.code() == Code::Mov_rm64_r64 {
                        8
                    } else if macos
                        && matches!(instruction.mnemonic(), Mnemonic::Movups | Mnemonic::Movaps)
                    {
                        16
                    } else {
                        0
                    };
                    (offset..offset + size).step_by(8)
                })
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
        Register::R14
    };
    let mut code = CodeAssembler::new(64)?;
    let mut ready = code.create_label();
    compare(&mut code, dword_ptr(message))?;
    code.jne(ready)?;
    if macos {
        code.mov(esi, 3)?;
    } else {
        code.mov(edx, 3)?;
    }
    code.set_label(&mut ready)?;
    code.call(type_setter)?;
    output.replace(type_call..type_call + 1, &mut code)?;
    if macos {
        let item = stack_argument(&body, type_call, Register::RDI)?;
        let from = stack_argument(&body, constructor, Register::RDI)?;
        let to = stack_argument(&body, binding, Register::RSI)?;
        let source = position(&body, argument(&body, constructor, Register::RDI)?.ip())?;
        let slot = |op: &Instruction, offset| {
            op.memory_base() == Register::RBP
                && op.memory_index() == Register::None
                && op.memory_displacement64() as i64 == offset
        };
        let [read, write, zero, empty, ..] = &body[constructor + 1..binding] else {
            return Err("找不到预览结果的所有权转移".into());
        };
        let vector = read.op0_register();
        if from == to
            || !vector.is_xmm()
            || !matches!(
                read.mnemonic(),
                Mnemonic::Movapd | Mnemonic::Movaps | Mnemonic::Movups | Mnemonic::Movupd
            )
            || write.mnemonic() != read.mnemonic()
            || read.op1_kind() != OpKind::Memory
            || !slot(read, from)
            || write.op0_kind() != OpKind::Memory
            || !slot(write, to)
            || write.op1_register() != vector
            || !matches!(
                zero.mnemonic(),
                Mnemonic::Xorps | Mnemonic::Xorpd | Mnemonic::Pxor
            )
            || zero.op0_register() != vector
            || zero.op1_register() != vector
            || empty.mnemonic() != write.mnemonic()
            || empty.op1_register() != vector
            || !slot(empty, from)
        {
            return Err("无法识别预览结果的转移和清空".into());
        }
        let mut code = CodeAssembler::new(64)?;
        code.lea(rdi, ptr(rbp + to))?;
        output.replace(source..source + 1, &mut code)?;
        output.replace(
            constructor + 1..constructor + 3,
            &mut CodeAssembler::new(64)?,
        )?;
        let mut code = CodeAssembler::new(64)?;
        let mut original = code.create_label();
        let mut ready = code.create_label();
        code.cmp(dword_ptr(rbp + item + kind), 3)?;
        code.jne(original)?;
        code.add_instruction(Instruction::with2(
            Code::Mov_r64_rm64,
            Register::RSI,
            message,
        )?)?;
        code.call(native.info)?;
        code.jmp(ready)?;
        code.set_label(&mut original)?;
        code.call(native.loader)?;
        code.set_label(&mut ready)?;
        output.replace(constructor..constructor + 1, &mut code)?;
        let mut code = CodeAssembler::new(64)?;
        let mut original = code.create_label();
        let mut ready = code.create_label();
        code.cmp(dword_ptr(rdi + kind), 3)?;
        code.jne(original)?;
        code.call(setter)?;
        code.jmp(ready)?;
        code.set_label(&mut original)?;
        code.call(binding_target)?;
        code.set_label(&mut ready)?;
        output.replace(binding..binding + 1, &mut code)?;
    } else {
        let parameter = stack_argument(&body, binding, Register::RDX)?;
        let allocation = calls(&body[..constructor])
            .next_back()
            .ok_or("找不到预览下载器分配")?
            .0
            - 1;
        if body[allocation].code() != Code::Mov_r32_imm32
            || body[allocation].op0_register() != Register::ECX
        {
            return Err("无法识别预览下载器分配参数".into());
        }
        let mut code = CodeAssembler::new(64)?;
        let mut original = code.create_label();
        code.cmp(dword_ptr(r12 + kind), 3)?;
        code.jne(original)?;
        code.lea(rcx, ptr(rbp + parameter))?;
        code.mov(rdx, r14)?;
        code.call(native.info)?;
        code.mov(rcx, r12)?;
        code.mov(rdx, rax)?;
        code.call(setter)?;
        code.lea(rcx, ptr(rbp + parameter))?;
        code.call(native.shared_destroy)?;
        code.mov(rax, r12)?;
        code.jmp(body[binding].next_ip())?;
        code.set_label(&mut original)?;
        code.add_instruction(body[allocation])?;
        output.replace(allocation..allocation + 1, &mut code)?;
    }
    compact_string(&mut output, native.string_destroy)?;
    output.finish()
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
