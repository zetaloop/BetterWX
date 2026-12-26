use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::{
    x86,
    x86::{
        Bitness::Bits64, Block, BlockLayout, Code, Decoder, Instruction, Label, Mnemonic,
        Modifiers, Record, Register as R, Repeat,
    },
};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{
        Image, References, Symbols, functions,
        x64::{self, Op},
    },
    progress::Progress,
    xlog,
};

const INIT: &str = "virtual mmui::MessageNotificationUIService::OnInit";
const LOAD: &str = "mmui::MessageNotificationUIService::LoadSystemTrayIfNeeded";
const CREATE: &str = "mmui::MessageNotificationUIService::CreateTrayWindowIfNeed";
const TIMER: &str = "mmui::MessageNotificationUIService::InitializeCheckHoverTimerIfNeed";
const SHOW: &str = "mmui::MessageNotificationUIService::TryShowTrayHoverWindow";
const HOVER: &str = "mmui::MessageNotificationUIService::TrayMouseHovered";
const HIDE: &str = "mmui::MessageNotificationUIService::HideTrayWindow";
const CLOSE: &str = "mmui::MessageNotificationUIService::OnHideUnreadWindow";
const DESTROY: &str = "virtual mmui::MessageNotificationUIService::~MessageNotificationUIService";
const UPDATE: &str = "mmui::MessageNotificationUIService::UpdateSession";
const FILTER: &str = "mmui::MessageNotificationUIService::ShouldFilter";
const ADD: &str = "mmui::MessageNotificationUIService::AddOrUpdateUnreadSession";
const WINDOW: &str = "mmui::UnreadMessageHoverWindow::UnreadMessageHoverWindow";
const HOVER_CLASS: &str = "mmui::UnreadMessageHoverWindow";
const DISPLAY: &str = "mmui::UnreadMessageHoverWindow::ShowUnreadMessageHoverWindow";
const ROUTER: &str = "mmui::AppRouter::Navigate";
const SUMMARY: &str = "virtual kernel::xweb::JsApiReadSubscriptionSessionSummary::Invoke";
const PREVIEW: &str = "mmui::ChatMasterViewModel::UpdateBrandDisorderIfNeeded";
const TASK: &str = "kernel::service::AgentCheckService::OnClientConfigReady";
const HEAD: &str = "mmui::ContactHeadView::SetUserName";
const AVATAR: &str = "kernel::service::ContactService::GetContactSmallHeadUrl";
const PATHS: &str = "kernel::datapathutil::InitDirs";
const MESSAGES: &str = "InitNewMessageNotify";
const DELETED: &str = "delete all message for:";
const ACCOUNT: &str = "mmkv_key_user_name";
const FUNCTIONS: &[&str] = &[
    INIT, LOAD, CREATE, TIMER, SHOW, HOVER, HIDE, CLOSE, DESTROY, UPDATE, FILTER, ADD, WINDOW,
    DISPLAY, ROUTER, SUMMARY, PREVIEW, TASK, HEAD, AVATAR, PATHS, MESSAGES, DELETED,
];
const CAPTURE: &str = "WebRTC.DesktopCapture.Win.WgcCaptureSessionStartResult";
const FACTORY: &str = "RoGetActivationFactory";
const STRING: &str = "WindowsCreateString";
const STRING_DELETE: &str = "WindowsDeleteString";
const STRING_BUFFER: &str = "WindowsGetStringRawBuffer";
const MANAGER: &str = "Microsoft.Windows.AppNotifications.AppNotificationManager";
const BUILDER: &str = "Microsoft.Windows.AppNotifications.Builder.AppNotificationBuilder";
const BOOTSTRAP: &str = "Microsoft.WindowsAppRuntime.Bootstrap.dll";
const MANAGER_IID: [u8; 16] = [
    0x8d, 0x0d, 0xfc, 0x6c, 0xa3, 0x84, 0x92, 0x55, 0xb4, 0xc6, 0xe3, 0xe7, 0xe7, 0xc6, 0x80, 0xe4,
];
const BUILDER_IID: [u8; 16] = [
    0x1f, 0xd3, 0x01, 0xe8, 0x03, 0xce, 0x5c, 0x50, 0xad, 0xec, 0x8a, 0x02, 0x72, 0x4e, 0xc9, 0xde,
];
const ARGUMENTS_IID: [u8; 16] = [
    0x9b, 0x6b, 0xc0, 0x52, 0x50, 0x2c, 0x37, 0x50, 0x94, 0x16, 0xa3, 0xbe, 0x47, 0xb9, 0xd5, 0xbd,
];
const FACTORY_IID: [u8; 16] = [0x35, 0, 0, 0, 0, 0, 0, 0, 0xc0, 0, 0, 0, 0, 0, 0, 0x46];
const HANDLER_IID: [u8; 16] = [
    0xb0, 0xb0, 0x09, 0x99, 0x99, 0xef, 0xce, 0x5b, 0x97, 0xc8, 0x78, 0x19, 0x0d, 0x41, 0x1b, 0x61,
];
const URI_IID: [u8; 16] = [
    0x6f, 0x79, 0xa9, 0x44, 0x3e, 0x72, 0xdf, 0x4f, 0xa2, 0x18, 0x03, 0x3e, 0x75, 0xb0, 0xc0, 0x84,
];
const ACTIVATION_IID: [u8; 16] = [
    0x37, 0x18, 0xe3, 0x53, 0x00, 0x66, 0x81, 0x4a, 0x93, 0x95, 0x75, 0xcf, 0xfe, 0x74, 0x6f, 0x94,
];
const UNKNOWN_IID: [u8; 16] = [0, 0, 0, 0, 0, 0, 0, 0, 0xc0, 0, 0, 0, 0, 0, 0, 0x46];

const MODES: &[Mode<()>] = &[
    Mode {
        id: "square",
        name: "方形头像",
        edits: (),
    },
    Mode {
        id: "circle",
        name: "圆形头像",
        edits: (),
    },
];

pub const FEATURE: Feature = Feature {
    id: "notify",
    name: "系统通知",
    description: "将托盘消息菜单改为接入系统通知，可选头像样式",
    modes: MODES,
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

#[cfg(windows)]
pub mod bootstrap;

struct Scan {
    symbols: Symbols,
}

struct Native {
    imports: Symbols,
    factory: u64,
    string: u64,
    utf8: u64,
    read_string: u64,
    loader: u64,
    delete_string: u64,
    destroy_string: u64,
    allocate: u64,
    free: u64,
    compare: u64,
    delegate: u64,
    module: u64,
    bind: u64,
    invoke: u64,
    post: u64,
    location: u64,
    source: u64,
    summary: u64,
    alert: u64,
    settings: u64,
    muted: u64,
    exposed: u64,
    state: i64,
    sessions: i64,
    title: i64,
    avatar: u64,
    registry: Registry,
    account: u64,
}

struct Registry {
    path: u64,
    destroy_path: u64,
    open: u64,
    read: u64,
    write: u64,
}

struct Constants {
    start: u64,
    entries: Vec<(u64, Vec<u8>)>,
}

impl Constants {
    fn new(end: u64) -> Self {
        Self {
            start: end,
            entries: Vec::new(),
        }
    }

    fn push(&mut self, bytes: Vec<u8>) -> u64 {
        self.start = (self.start - bytes.len() as u64) & !3;
        self.entries.push((self.start, bytes));
        self.start
    }
}

fn unique<T>(values: Vec<T>, description: &str) -> Result<T> {
    let [value]: [T; 1] = values
        .try_into()
        .map_err(|_| format!("无法唯一定位{description}"))?;
    Ok(value)
}

fn wide(value: &str) -> Vec<u8> {
    value
        .encode_utf16()
        .chain([0])
        .flat_map(u16::to_le_bytes)
        .collect()
}

fn calls(body: &[Record]) -> BTreeSet<u64> {
    body.iter().filter_map(Op::call_target).collect()
}

fn references(body: &[Record]) -> BTreeSet<u64> {
    body.iter()
        .filter_map(|op| {
            let i = op.instruction();
            (i.mnemonic() == Mnemonic::LEA).then_some(i.ip_relative_memory_address()?)
        })
        .collect()
}

fn pointed(image: &Image<'_>, address: u64) -> Result<u64> {
    Ok(u64::from_le_bytes(image.data(address, 8)?.try_into()?))
}

fn body(image: &Image<'_>, address: u64) -> Result<Vec<Record>> {
    match image.function(address)? {
        Some(function) => x64::instructions(image, &function),
        None => Ok(Vec::new()),
    }
}

fn tail(body: &[Record]) -> bool {
    body.iter().any(|op| {
        op.instruction().mnemonic() == Mnemonic::JMP && op.instruction().register(0).is_some()
    })
}

fn zero_argument(body: &[Record], index: usize, register: R) -> bool {
    x64::argument(body, index, register).is_ok_and(|op| {
        let i = op.instruction();
        i.mnemonic() == Mnemonic::XOR && i.operands().eq([register.into(); 2])
    })
}

fn methods(image: &Image<'_>, instructions: &[Record], slot: u64) -> Result<BTreeMap<u64, u64>> {
    let mut result = BTreeMap::new();
    for table in references(instructions) {
        let Ok(address) = pointed(image, table + slot * 8) else {
            continue;
        };
        if image
            .function(address)?
            .is_some_and(|function| function.start == address)
        {
            result.insert(table, address);
        }
    }
    Ok(result)
}

fn strings(
    image: &Image<'_>,
    symbols: &Symbols,
    references: &References,
    name: &str,
    matches: impl Fn(&[Record]) -> bool,
) -> Result<u64> {
    let mut found = Vec::new();
    for function in functions(name, symbols, references).values().cloned() {
        if matches(&x64::instructions(image, &function)?) {
            found.push(function.start);
        }
    }
    unique(found, name)
}

fn native(
    image: &Image<'_>,
    symbols: &Symbols,
    found: &BTreeMap<&str, Range<u64>>,
    refs: &References,
) -> Result<(Native, Range<u64>, Range<u64>, Record)> {
    let factory = strings(image, symbols, refs, FACTORY, tail)?;
    let string = strings(image, symbols, refs, STRING, |instructions| {
        instructions.iter().any(|op| {
            op.instruction().code() == Code::MOV_RM8_IMMB
                && op.memory().is_some_and(|m| m.displacement == 16)
                && op.instruction().immediate(1) == Some(0)
        })
    })?;
    let string_body = body(image, string)?;
    let loader = unique(
        x64::calls(&string_body)
            .filter_map(|(index, target)| {
                let address = x64::literal(&string_body, index, R::RCX).ok()?;
                symbols[STRING].contains(&address).then_some(target)
            })
            .collect(),
        "HSTRING API 加载函数",
    )?;
    let delete_string = strings(image, symbols, refs, STRING_DELETE, |instructions| {
        tail(instructions) && calls(instructions).contains(&loader)
    })?;
    let read_string = strings(image, symbols, refs, STRING_BUFFER, |instructions| {
        instructions.iter().any(|op| {
            op.instruction().code() == Code::MOV_GPR64_RM64
                && op.instruction().register(0) == Some(R::RCX)
                && op
                    .memory()
                    .is_some_and(|m| m.base == R::RCX && m.displacement == 8)
        })
    })?;
    let mut utf8 = Vec::new();
    for function in refs.get(string).into_iter().flatten() {
        if x64::instructions(image, function)?.iter().any(|op| {
            op.instruction().code() == Code::CMP_RM64_IMMB
                && op.instruction().immediate(1) == Some(8)
        }) {
            utf8.push(function.start);
        }
    }
    let utf8 = unique(utf8, "UTF-8 HSTRING 构造函数")?;
    let create = x64::instructions(image, &found[CREATE])?;
    let mut allocators = BTreeSet::new();
    for (index, target) in x64::calls(&create) {
        if x64::argument(&create, index, R::ECX).is_ok_and(|op| {
            let i = op.instruction();
            i.code() == Code::MOV_GPR32_IMM32 && i.immediate(1).is_some_and(|n| n > 16)
        }) {
            allocators.insert(target);
        }
    }
    let allocate = unique(allocators.into_iter().collect(), "原生对象分配函数")?;

    let deleted = x64::instructions(image, &found[DELETED])?;
    let mut bindings = Vec::new();
    let mut posts = Vec::new();
    for (index, target) in x64::calls(&deleted) {
        if let (Ok(invoke), Ok(destroy)) = (
            x64::literal(&deleted, index, R::RDX),
            x64::literal(&deleted, index, R::R8),
        ) && image.function(invoke)?.is_some()
            && image.function(destroy)?.is_some()
        {
            bindings.push((target, invoke));
        }
        if zero_argument(&deleted, index, R::R8D) && zero_argument(&deleted, index, R::R9D) {
            posts.push(target);
        }
    }
    let (bind, publish) = unique(bindings, "GUI 任务构造函数")?;
    let post = unique(posts, "GUI 任务队列")?;
    let publish = body(image, publish)?;
    let subject = unique(
        publish
            .array_windows()
            .filter_map(|[first, second]| {
                let m = second.memory()?;
                ([first, second].into_iter().all(|op| {
                    op.instruction().code() == Code::MOV_GPR64_RM64
                        && op.instruction().register(0) == Some(R::RAX)
                }) && m.base == R::RAX
                    && m.displacement > 16)
                    .then_some(m.displacement)
            })
            .collect(),
        "会话清空事件",
    )?;
    let subscriptions = x64::instructions(image, &found[MESSAGES])?;
    let callbacks = methods(image, &subscriptions, 2)?;
    let publisher = subscriptions
        .iter()
        .position(|op| {
            op.instruction().code() == Code::MOV_GPR64_RM64
                && op.memory().is_some_and(|m| {
                    !matches!(m.base, R::RSP | R::RBP) && m.displacement == subject
                })
        })
        .ok_or("找不到会话清空事件订阅")?;
    let clear = subscriptions[publisher..]
        .iter()
        .find_map(|op| {
            callbacks
                .get(&op.instruction().ip_relative_memory_address()?)
                .copied()
        })
        .ok_or("找不到会话清空回调")?;
    let clear = image.function(clear)?.ok_or("找不到会话清空函数")?;
    let mut message = Vec::new();
    for &callback in callbacks.values() {
        let instructions = body(image, callback)?;
        if calls(&instructions).contains(&found[UPDATE].start) {
            message.push(instructions);
        }
    }
    let message = unique(message, "新消息通知回调")?;
    let update = message
        .iter()
        .position(|op| op.call_target() == Some(found[UPDATE].start))
        .ok_or("找不到会话更新调用")?;
    let (alert_call, alert_target) = message
        .into_iter()
        .skip(update + 1)
        .find_map(|op| {
            let target = op.call_target()?;
            Some((op, target))
        })
        .ok_or("找不到原消息提醒调用")?;
    let alert = x64::instructions(
        image,
        &image
            .function(alert_target)?
            .ok_or("找不到原消息提醒函数")?,
    )?;
    let alert_calls = alert.iter().filter_map(Op::call_target).collect::<Vec<_>>();
    let settings = *alert_calls.first().ok_or("找不到通知设置")?;
    let muted = *alert_calls.get(1).ok_or("找不到全局通知开关")?;

    let window = x64::instructions(image, &found[WINDOW])?;
    let mut click = Vec::new();
    for address in methods(image, &window, 0)?.into_values() {
        if calls(&body(image, address)?).contains(&found[ROUTER].start) {
            click.push(image.function(address)?.ok_or("找不到通知点击函数")?);
        }
    }
    let click = unique(click, "通知条目点击函数")?;
    let mut destroy_string = Vec::new();
    for address in calls(&x64::instructions(image, &clear)?) {
        let instructions = body(image, address)?;
        if instructions.first().is_some_and(|op| {
            op.instruction().mnemonic() == Mnemonic::SUB
                && op.instruction().register(0) == Some(R::RSP)
        }) && instructions.iter().any(|op| {
            op.instruction().code() == Code::MOV_GPR64_RM64
                && op
                    .memory()
                    .is_some_and(|m| m.base == R::RCX && m.displacement == 24)
        }) && instructions
            .iter()
            .any(|op| op.instruction().code() == Code::JMP_RELBRD)
        {
            destroy_string.push(address);
        }
    }
    let destroy_string = unique(destroy_string, "字符串析构函数")?;
    let compare = unique(
        x64::instructions(image, &found[ADD])?
            .array_windows()
            .filter_map(|[op, test, set]| {
                (test.instruction().code() == Code::TEST_RM32_GPR32
                    && test.instruction().register(0) == Some(R::EAX)
                    && set.instruction().mnemonic() == Mnemonic::SETZ)
                    .then_some(op.call_target()?)
            })
            .collect(),
        "会话名称比较函数",
    )?;
    let summary_calls = calls(&x64::instructions(image, &found[SUMMARY])?);
    let preview_calls = calls(&x64::instructions(image, &found[PREVIEW])?);
    let mut summary = Vec::new();
    for &address in summary_calls.intersection(&preview_calls) {
        if references(&body(image, address)?)
            .iter()
            .any(|address| image.data(*address, 3).is_ok_and(|bytes| bytes == b": \0"))
        {
            summary.push(address);
        }
    }
    let summary = unique(summary, "消息摘要生成函数")?;

    let mut delegate = Vec::new();
    for function in functions(CAPTURE, symbols, refs).values() {
        for (table, address) in methods(image, &x64::instructions(image, function)?, 3)? {
            let instructions = body(image, address)?;
            if instructions.iter().any(|op| {
                op.instruction().code() == Code::CALL_NEAR_RM64
                    && op.memory().is_some_and(|m| m.displacement == 24)
            }) && instructions.iter().any(|op| {
                op.instruction().code() == Code::MOV_GPR64_RM64
                    && op.memory().is_some_and(|m| m.displacement == 16)
                    && op.instruction().register(0) == Some(R::RCX)
            }) {
                delegate.push(table);
            }
        }
    }
    delegate.sort_unstable();
    delegate.dedup();
    let delegate = unique(delegate, "WinRT 事件委托")?;
    let destructor = body(image, pointed(image, delegate + 32)?)?;
    let free = unique(calls(&destructor).into_iter().collect(), "原生对象释放函数")?;
    let module = unique(
        body(image, pointed(image, delegate + 16)?)?
            .iter()
            .filter_map(|op| {
                let i = op.instruction();
                (i.code() == Code::MOV_GPR64_RM64 && i.register(0) == Some(R::RCX))
                    .then_some(i.ip_relative_memory_address()?)
            })
            .collect(),
        "WinRT 模块引用",
    )?;
    let task = x64::instructions(image, &found[TASK])?;
    let mut invoke = Vec::new();
    for (index, target) in x64::calls(&task) {
        if target != bind {
            continue;
        }
        let Ok(address) = x64::literal(&task, index, R::RDX) else {
            continue;
        };
        let mut decoder = Decoder::new(Bits64, image.data(address, 16)?, address);
        if let (Ok(load), Ok(add), Ok(jump)) =
            (decoder.decode(), decoder.decode(), decoder.decode_record())
            && load.mnemonic() == Mnemonic::MOV
            && load.operands().eq([R::RAX.into(), R::RCX.into()])
            && add.mnemonic() == Mnemonic::ADD
            && add.register(0) == Some(R::RCX)
            && add.immediate(1) == Some(0x28)
            && jump.instruction().mnemonic() == Mnemonic::JMP
            && jump
                .memory()
                .is_some_and(|m| m.base == R::RAX && m.displacement == 0x20)
        {
            invoke.push(address);
        }
    }
    let invoke = unique(invoke, "任务执行器")?;
    let mut locations = BTreeSet::new();
    for (index, target) in x64::calls(&subscriptions) {
        if x64::literal(&subscriptions, index, R::RDX).is_ok_and(|a| symbols[MESSAGES].contains(&a))
            && let Ok(source) = x64::literal(&subscriptions, index, R::R8)
        {
            locations.insert((target, source));
        }
    }
    let (location, source) = unique(locations.into_iter().collect(), "任务来源信息")?;
    let timer = x64::instructions(image, &found[TIMER])?;
    let state = unique(
        timer
            .iter()
            .filter_map(|op| {
                let i = op.instruction();
                let mem = op.memory()?;
                (i.code() == Code::CMP_RM64_IMMB && mem.base == R::RCX && i.immediate(1) == Some(0))
                    .then_some(mem.displacement)
            })
            .collect(),
        "通知组件状态字段",
    )?;
    let mut sessions = BTreeSet::new();
    let mut exposed = BTreeSet::new();
    for [load, call, test] in alert.array_windows() {
        if load.instruction().code() == Code::MOV_GPR64_RM64
            && load.instruction().register(0) == Some(R::RCX)
            && load.memory().is_some_and(|m| m.displacement == 0)
            && let Some(address) = call.call_target()
            && test.instruction().code() == Code::TEST_RM8_GPR8
            && test.instruction().register(0) == Some(R::AL)
        {
            exposed.insert(address);
        }
    }
    for [a, b] in alert.array_windows() {
        if a.instruction().code() == Code::MOV_GPR64_RM64
            && b.instruction().code() == Code::MOV_GPR64_RM64
            && let (Some(left), Some(right)) = (a.memory(), b.memory())
            && left.base == right.base
            && !matches!(left.base, R::RSP | R::RBP)
            && left.displacement + 8 == right.displacement
        {
            sessions.insert(left.displacement);
        }
    }
    let sessions = unique(sessions.into_iter().collect(), "未读会话列表")?;
    let exposed = unique(exposed.into_iter().collect(), "会话提醒状态")?;
    let mut titles = BTreeSet::new();
    for method in methods(image, &window, 3)?.into_values() {
        for setter in calls(&body(image, method)?) {
            let setter = body(image, setter)?;
            if !calls(&setter).contains(&found[HEAD].start) {
                continue;
            }
            for op in &setter {
                if op.instruction().code() == Code::CMP_RM64_IMMB
                    && op.instruction().immediate(1) == Some(16)
                    && let Some(m) = op.memory()
                    && m.base == R::RAX
                    && m.displacement >= 24
                {
                    titles.insert(m.displacement - 24);
                }
            }
        }
    }
    let title = unique(titles.into_iter().collect(), "通知会话名称")?;
    let paths = x64::instructions(image, &found[PATHS])?;
    let path = unique(
        x64::calls(&paths)
            .filter_map(|(index, target)| {
                paths[..index]
                    .iter()
                    .rev()
                    .take_while(|op| op.call_target().is_none())
                    .any(|op| {
                        let i = op.instruction();
                        i.code() == Code::MOV_GPR32_IMM32
                            && i.register(0) == Some(R::ECX)
                            && i.immediate(1) == Some(6)
                    })
                    .then_some(target)
            })
            .collect(),
        "程序路径查询",
    )?;
    let deallocate = unique(
        body(image, destroy_string)?
            .iter()
            .filter_map(|op| {
                let i = op.instruction();
                (i.mnemonic() == Mnemonic::JMP).then_some(i.near_branch_target()?)
            })
            .collect(),
        "字符串内存释放函数",
    )?;
    let mut destroy_path = Vec::new();
    for address in calls(&paths) {
        let instructions = body(image, address)?;
        if instructions.iter().any(|op| {
            op.instruction().code() == Code::MOV_GPR64_RM64
                && op
                    .memory()
                    .is_some_and(|m| m.base == R::RCX && m.displacement == 24)
        }) && instructions.iter().any(|op| {
            op.instruction().code() == Code::CMP_RM64_IMMB
                && op.instruction().immediate(1) == Some(8)
        }) && instructions.iter().any(|op| {
            op.instruction().code() == Code::JMP_RELBRD
                && op.instruction().near_branch_target() == Some(deallocate)
        }) {
            destroy_path.push(address);
        }
    }
    let destroy_path = unique(destroy_path, "路径析构函数")?;
    let imports = image.imports()?;
    let mut open = Vec::new();
    for function in functions("RegOpenKeyExW", &imports, refs).values().cloned() {
        let instructions = x64::instructions(image, &function)?;
        let imported = instructions
            .iter()
            .filter_map(|op| {
                let i = op.instruction();
                (i.code() == Code::CALL_NEAR_RM64).then_some(i.ip_relative_memory_address()?)
            })
            .collect::<BTreeSet<_>>();
        if imported.contains(&imports["RegCloseKey"][0])
            && !imported.contains(&imports["RegCreateKeyExW"][0])
            && instructions.iter().any(|op| {
                op.instruction().mnemonic() == Mnemonic::AND
                    && op.instruction().immediate(1) == Some(0x300)
            })
        {
            open.push(function.start);
        }
    }
    let open = unique(open, "注册表打开方法")?;
    let mut read = Vec::new();
    for function in functions("RegQueryValueExW", &imports, refs)
        .values()
        .cloned()
    {
        if x64::instructions(image, &function)?.iter().any(|op| {
            op.instruction().code() == Code::CALL_NEAR_RM64
                && op.instruction().ip_relative_memory_address()
                    == Some(imports["ExpandEnvironmentStringsW"][0])
        }) {
            read.push(function.start);
        }
    }
    let read = unique(read, "注册表字符串读取方法")?;
    let mut write = Vec::new();
    for function in functions("RegSetValueExW", &imports, refs)
        .values()
        .cloned()
    {
        let instructions = x64::instructions(image, &function)?;
        if calls(&instructions).len() == 1
            && instructions.iter().any(|op| {
                op.instruction().code() == Code::MOV_GPR32_IMM32
                    && op.instruction().register(0) == Some(R::R9D)
                    && op.instruction().immediate(1) == Some(1)
            })
        {
            write.push(function.start);
        }
    }
    let write = unique(write, "注册表字符串写入方法")?;
    Ok((
        Native {
            imports,
            factory,
            string,
            utf8,
            read_string,
            loader,
            delete_string,
            destroy_string,
            allocate,
            free,
            compare,
            delegate,
            module,
            bind,
            invoke,
            post,
            location,
            source,
            summary,
            alert: alert_target,
            settings,
            muted,
            exposed,
            state,
            sessions,
            title,
            avatar: found[AVATAR].start,
            account: unique(symbols[ACCOUNT].clone(), "登录键")? + ACCOUNT.len() as u64 - 1,
            registry: Registry {
                path,
                destroy_path,
                open,
                read,
                write,
            },
        },
        click,
        clear,
        alert_call,
    ))
}

struct Frame {
    saved: Vec<(R, Label)>,
    stack: i32,
    prologue: Label,
}

impl Frame {
    fn begin(code: &mut Block, registers: &[R], stack: i32) -> Self {
        let mut saved = Vec::new();
        for &reg in registers {
            x86!(code; push {reg};);
            saved.push((reg, code.here()));
        }
        x86!(code; sub rsp, {stack};);
        Self {
            saved,
            stack,
            prologue: code.here(),
        }
    }

    fn end(&self, code: &mut Block) {
        x86!(code; add rsp, {self.stack};);
        for &(reg, _) in self.saved.iter().rev() {
            x86!(code; pop {reg};);
        }
        x86!(code; ret;);
    }

    fn unwind(&self, layout: &BlockLayout) -> Result<Vec<u8>> {
        let offset = |label| -> Result<u8> {
            Ok(u8::try_from(
                layout.label_offset(label).ok_or("找不到通知函数序言")?,
            )?)
        };
        let prologue = offset(self.prologue)?;
        let slots = self.saved.len() + if self.stack <= 128 { 1 } else { 2 };
        let mut unwind = vec![1, prologue, u8::try_from(slots)?, 0, prologue];
        if self.stack <= 128 {
            unwind.push((((self.stack / 8 - 1) as u8) << 4) | 2);
        } else {
            unwind.push(1);
            unwind.extend(u16::try_from(self.stack / 8)?.to_le_bytes());
        }
        for &(reg, label) in self.saved.iter().rev() {
            unwind.extend([offset(label)?, (reg.index() as u8) << 4]);
        }
        unwind.resize(unwind.len().next_multiple_of(4), 0);
        Ok(unwind)
    }
}

fn finish(
    image: &Image<'_>,
    function: &Range<u64>,
    mut code: Block,
    constants: Constants,
    frame: Frame,
) -> Result<Vec<Edit>> {
    frame.end(&mut code);
    let (bytes, layout) = code.encode(function.start)?;
    finish_bytes(image, function, bytes, constants, &frame.unwind(&layout)?)
}

fn finish_bytes(
    image: &Image<'_>,
    function: &Range<u64>,
    bytes: Vec<u8>,
    constants: Constants,
    unwind: &[u8],
) -> Result<Vec<Edit>> {
    let cursor = function.start + bytes.len() as u64;
    if cursor > constants.start {
        return Err(format!(
            "RVA {:#x} 的指令空间不足：需要 {} 字节，可用 {} 字节",
            function.start - image.base(),
            cursor - function.start + function.end - constants.start,
            function.end - function.start,
        )
        .into());
    }
    let mut edits = image.replace_function(function, bytes, unwind)?;
    for (address, bytes) in constants.entries.into_iter().rev() {
        let offset = image.offset(address)?;
        edits.push(Edit {
            range: offset..offset + bytes.len(),
            bytes,
        });
    }
    Ok(edits)
}

fn patch(image: &Image<'_>, range: Range<u64>, code: Block) -> Result<Edit> {
    let (mut bytes, _) = code.encode(range.start)?;
    let size = usize::try_from(range.end - range.start)?;
    if bytes.len() > size {
        return Err(format!("RVA {:#x} 的指令空间不足", range.start - image.base()).into());
    }
    bytes.resize(size, 0x90);
    let offset = image.offset(range.start)?;
    Ok(Edit {
        range: offset..offset + size,
        bytes,
    })
}

fn redirect(image: &Image<'_>, op: &Record, target: u64) -> Result<Edit> {
    let mut code = Block::new(Bits64);
    code.call(target);
    patch(image, op.ip()..op.end(), code)
}

fn com(code: &mut Block, method: i32) {
    x86!(code; mov rax, [rcx]; call qword [rax + {method * 8}];);
}

fn release(code: &mut Block, offset: i32) {
    let done = code.label();
    x86!(code; mov rcx, [rsp + {offset}]; test rcx, rcx; jz @{done};);
    com(code, 2);
    code.place(done);
}

fn hresult(code: &mut Block, failure: Label) {
    x86!(code; test eax, eax; js @{failure};);
}

impl Native {
    fn buffer(&self, code: &mut Block, constants: &mut Constants, slot: i32) {
        let name = constants.push(STRING_BUFFER.bytes().chain([0]).collect());
        x86!(code;
            lea rcx, [rip + @{name}];
            call @{self.loader};
            mov rcx, [rsp + {slot}];
            xor edx, edx;
            call rax;
        );
    }

    fn system(
        &self,
        code: &mut Block,
        constants: &mut Constants,
        library: &str,
        name: &str,
    ) -> Result<()> {
        let library = constants.push(wide(library));
        x86!(code;
            lea rcx, [rip + @{library}];
            call qword [rip + @{self.import("GetModuleHandleW")?}];
        );
        self.proc(code, constants, R::RAX, name)
    }

    fn group(&self, code: &mut Block, output: i32, view: i32) {
        x86!(code;
            movzx eax, byte [rip + @{self.account}];
            mov [rsp + {view + 16}], eax;
            lea rax, [rsp + {view + 16}];
            mov [rsp + {view}], rax;
            mov qword [rsp + {view + 8}], 1;
            lea rcx, [rsp + {output}];
            lea rdx, [rsp + {view}];
            call @{self.string};
        );
    }

    fn import(&self, name: &str) -> Result<u64> {
        self.imports
            .get(name)
            .and_then(|addresses| addresses.first())
            .copied()
            .ok_or_else(|| format!("找不到导入函数 {name}").into())
    }

    fn proc(
        &self,
        code: &mut Block,
        constants: &mut Constants,
        module: R,
        name: &str,
    ) -> Result<()> {
        let name = constants.push(name.bytes().chain([0]).collect());
        x86!(code;
            mov rcx, {module};
            lea rdx, [rip + @{name}];
            call qword [rip + @{self.import("GetProcAddress")?}];
        );
        Ok(())
    }

    fn literal(
        &self,
        code: &mut Block,
        constants: &mut Constants,
        value: &str,
        output: i32,
        view: i32,
    ) -> u64 {
        let value_address = constants.push(wide(value));
        x86!(code;
            lea rax, [rip + @{value_address}];
            mov [rsp + {view}], rax;
            mov qword [rsp + {view + 8}], {value.encode_utf16().count() as i32};
            lea rcx, [rsp + {output}];
            lea rdx, [rsp + {view}];
            call @{self.string};
        );
        value_address
    }

    fn text(&self, code: &mut Block, source: R, output: i32, view: i32) {
        x86!(code;
            mov r8, [{source} + 16];
            mov rax, {source};
            cmp qword [{source} + 24], 16;
            cmovnb rax, [{source}];
            mov [rsp + {view}], rax;
            mov [rsp + {view + 8}], r8;
            lea rcx, [rsp + {output}];
            lea rdx, [rsp + {view}];
            call @{self.utf8};
        );
    }

    fn activate(
        &self,
        code: &mut Block,
        constants: &mut Constants,
        class: &str,
        iid: &[u8; 16],
        slots: [i32; 3],
    ) -> (u64, u64) {
        let [output, string, view] = slots;
        let class = self.literal(code, constants, class, string, view);
        let iid = constants.push(iid.to_vec());
        x86!(code;
            mov rcx, [rsp + {string + 8}];
            lea rdx, [rip + @{iid}];
            lea r8, [rsp + {output}];
            call @{self.factory};
            mov edi, eax;
            mov rcx, [rsp + {string + 8}];
            call @{self.delete_string};
            mov eax, edi;
        );
        (class, iid)
    }

    fn trace(&self, code: &mut Block, constants: &mut Constants, message: &str) -> Result<()> {
        let message = constants.push(message.bytes().chain([0]).collect());
        x86!(code;
            lea rcx, [rip + @{message}];
            call qword [rip + @{self.import("OutputDebugStringA")?}];
        );
        Ok(())
    }
}

// Moving a moc name to the retired timer's constants frees its writable storage.
fn hover_string<'a>(
    image: &Image<'a>,
    symbols: &Symbols,
    refs: &References,
) -> Result<(u64, u64, &'a [u8])> {
    let (base, data) = image.writable_data()?;
    let class = unique(
        symbols[HOVER_CLASS]
            .iter()
            .copied()
            .filter(|a| (base..base + data.len() as u64).contains(a))
            .collect(),
        "悬浮窗口类名",
    )?;
    let mut header = class;
    let mut storage: Option<(u64, u64, &[u8])> = None;
    for bytes in data[..(class - base) as usize].rchunks_exact(24) {
        header -= 24;
        if bytes[..4] != [0xff; 4] || bytes[8..12] != [0; 4] {
            break;
        }
        let length = u64::from(u32::from_le_bytes(bytes[4..8].try_into()?));
        let offset = i64::from_le_bytes(bytes[16..24].try_into()?);
        let Some(name) = header.checked_add_signed(offset) else {
            break;
        };
        if name == class {
            if length as usize == HOVER_CLASS.len()
                && let Some(storage) = storage
            {
                return Ok(storage);
            }
            break;
        }
        if (class..base + data.len() as u64).contains(&name)
            && let Some(text) = data[(name - base) as usize..].get(..=length as usize)
            && text.last() == Some(&0)
            && name.next_multiple_of(8) + 8 <= name + length
            && storage.is_none_or(|(_, _, old)| text.len() < old.len())
            && (name..name + length).all(|a| refs.get(a).is_none())
        {
            storage = Some((header, name.next_multiple_of(8), text));
        }
    }
    Err("找不到可复用的悬浮窗口名称存储".into())
}

fn runtime(
    image: &Image<'_>,
    function: &Range<u64>,
    native: &Native,
    (header, once, text): (u64, u64, &[u8]),
) -> Result<Vec<Edit>> {
    let mut code = Block::new(Bits64);
    let mut constants = Constants::new(function.end);
    let frame = Frame::begin(&mut code, &[R::RBX, R::RSI, R::RDI], 0x30);
    let ready = code.label();
    let error = code.label();
    let failed = code.label();
    let retry = code.label();
    let done = code.label();
    let library = constants.push(wide(BOOTSTRAP));
    x86!(code;
        lea rbx, [rip + @{once}];
        mov rcx, rbx;
        xor edx, edx;
        lea r8, [rsp + 0x20];
        xor r9d, r9d;
        call qword [rip + @{native.import("InitOnceBeginInitialize")?}];
        mov edi, 0x8000_4005;
        test eax, eax;
        jz @{done};
        cmp dword [rsp + 0x20], 0;
        jz @{ready};
        lea rcx, [rip + @{library}];
        xor edx, edx;
        mov r8d, 0xa00; // LOAD_LIBRARY_SEARCH_APPLICATION_DIR | LOAD_LIBRARY_SEARCH_SYSTEM32
        call qword [rip + @{native.import("LoadLibraryExW")?}];
        mov rsi, rax;
        test rax, rax;
        jz @{error};
    );
    native.proc(&mut code, &mut constants, R::RSI, "MddBootstrapInitialize2")?;
    x86!(code;
        test rax, rax;
        jz @{error};
        mov ecx, 0x0002_0000;
        xor edx, edx;
        xor r8d, r8d;
        xor r9d, r9d;
        call rax;
        mov edi, eax;
    );
    hresult(&mut code, failed);
    // The SDK and queued actions live until process exit, across notification service instances.
    x86!(code;
        mov rcx, rbx;
        xor edx, edx;
        mov r8, rsi;
        call qword [rip + @{native.import("InitOnceComplete")?}];
        @{ready}: xor edi, edi;
        jmp @{done};
        @{error}: call qword [rip + @{native.import("GetLastError")?}];
        mov edi, eax;
        or edi, 0x8007_0000;
        @{failed}: test rsi, rsi;
        jz @{retry};
        mov rcx, rsi;
        call qword [rip + @{native.import("FreeLibrary")?}];
        @{retry}: mov rcx, rbx;
        mov edx, 4; // INIT_ONCE_INIT_FAILED
        xor r8d, r8d;
        call qword [rip + @{native.import("InitOnceComplete")?}];
        @{done}: mov eax, edi;
    );
    let name = constants.push(text.to_vec());
    let mut edits = finish(image, function, code, constants, frame)?;
    let offset = image.offset(header + 16)?;
    edits.push(Edit {
        range: offset..offset + 8,
        bytes: (name as i64 - header as i64).to_le_bytes().to_vec(),
    });
    let offset = image.offset(once)?;
    edits.push(Edit {
        range: offset..offset + 8,
        bytes: vec![0; 8],
    });
    Ok(edits)
}

fn window(image: &Image<'_>, function: &Range<u64>, native: &Native) -> Result<Vec<Edit>> {
    let mut code = Block::new(Bits64);
    let mut constants = Constants::new(function.end);
    let frame = Frame::begin(&mut code, &[R::RBX, R::RDI], 0x58);
    let done = code.label();
    let path = code.label();
    let next = code.label();
    let identified = code.label();
    x86!(code; mov rbx, rcx; mov qword [rsp + 0x20], 0;);
    for (name, iid, offset) in [
        (BUILDER, &FACTORY_IID, 24),
        ("Windows.Foundation.Uri", &URI_IID, 32),
    ] {
        native.activate(&mut code, &mut constants, name, iid, [0x20, 0x28, 0x40]);
        hresult(&mut code, done);
        x86!(code;
            mov rax, [rsp + 0x20];
            mov [rbx + {offset}], rax;
            mov qword [rsp + 0x20], 0;
        );
    }
    x86!(code;
        mov ecx, 1;
        lea rdx, [rbx + 40];
        call @{native.registry.path};
        mov edi, 0x8000_4005;
        test al, al;
        jz @{done};
        lea rax, [rbx + 40];
        cmp qword [rbx + 64], 8;
        cmovnb rax, [rbx + 40];
        mov r8, rax;
        mov r9d, [rbx + 64];
        inc r9d;
        mov rcx, -1;
        xor edx, edx;
        call qword [rip + @{native.import("K32GetModuleFileNameExW")?}];
        test eax, eax;
        jz @{done};
        cmp rax, [rbx + 64];
        jnbe @{done};
        mov [rbx + 56], rax;
        lea rax, [rbx + 40];
        cmp qword [rbx + 64], 8;
        cmovnb rax, [rbx + 40];
        @{path}: cmp word [rax], 0;
        jz @{identified};
        cmp word [rax], {b'\\'};
        jnz @{next};
        mov word [rax], {b'.'};
        @{next}: add rax, 2;
        jmp @{path};
        @{identified}: xor edi, edi;
        @{done}:;
    );
    release(&mut code, 0x20);
    x86!(code; mov eax, edi;);
    finish(image, function, code, constants, frame)
}

fn create(
    image: &Image<'_>,
    found: &BTreeMap<&str, Range<u64>>,
    native: &Native,
    click: u64,
) -> Result<(Vec<Edit>, [u64; 2])> {
    let mut code = Block::new(Bits64);
    let mut constants = Constants::new(found[CREATE].end);
    let frame = Frame::begin(&mut code, &[R::RBX, R::RSI, R::RDI], 0x80);
    let cleanup = code.label();
    let done = code.label();
    let module = code.label();
    x86!(code;
        mov rbx, rcx;
        call @{found[LOAD].start};
        cmp qword [rbx + {native.state}], 0;
        jnz @{done};
        mov qword [rsp + 0x20], 0;
        mov qword [rsp + 0x28], 0;
        mov ecx, 120;
        call @{native.allocate};
        mov rsi, rax;
        mov rdi, rsi;
        xor eax, eax;
        mov ecx, 15;
        stosq => Modifiers { repeat: Repeat::Rep, ..Modifiers::new() };
        mov qword [rsi + 64], 7;
        mov [rbx + {native.state}], rsi;
        call @{found[TIMER].start};
        mov edi, eax;
    );
    hresult(&mut code, cleanup);
    let (class, iid) = native.activate(
        &mut code,
        &mut constants,
        MANAGER,
        &MANAGER_IID,
        [0x20, 0x30, 0x50],
    );
    hresult(&mut code, cleanup);
    x86!(code; mov rcx, [rsp + 0x20]; mov rdx, rsi;);
    com(&mut code, 6);
    x86!(code; mov edi, eax;);
    hresult(&mut code, cleanup);
    x86!(code;
        mov rcx, rsi;
        call @{found[WINDOW].start};
        mov edi, eax;
    );
    hresult(&mut code, cleanup);
    x86!(code;
        mov ecx, 32;
        call @{native.allocate};
        mov [rsp + 0x28], rax;
        lea rdx, [rip + @{native.delegate}];
        mov [rax], rdx;
        mov dword [rax + 8], 0;
        mov dword [rax + 12], 1;
        mov qword [rax + 16], 0;
        lea rdx, [rip + @{click}];
        mov [rax + 24], rdx;
        mov rcx, [rip + @{native.module}];
        test rcx, rcx;
        jz @{module};
    );
    com(&mut code, 1);
    x86!(code;
        @{module}: mov rcx, [rsi];
        mov rdx, [rsp + 0x28];
        lea r8, [rsi + 8];
    );
    com(&mut code, 9);
    x86!(code; mov edi, eax;);
    hresult(&mut code, cleanup);
    x86!(code; mov rcx, [rsi];);
    com(&mut code, 6);
    x86!(code; mov edi, eax;);
    hresult(&mut code, cleanup);
    x86!(code;
        mov rcx, rsi;
        call @{found[DISPLAY].start};
        mov edi, eax;
        test edi, edi;
        jle @{cleanup};
    );
    native.trace(
        &mut code,
        &mut constants,
        "Notification title registration failed.\n",
    )?;
    code.place(cleanup);
    release(&mut code, 0x28);
    release(&mut code, 0x20);
    x86!(code;
        test edi, edi;
        jns @{done};
        mov rcx, rbx;
        call @{found[CLOSE].start};
    );
    native.trace(
        &mut code,
        &mut constants,
        "AppNotificationManager initialization failed.\n",
    )?;
    code.place(done);
    Ok((
        finish(image, &found[CREATE], code, constants, frame)?,
        [class, iid],
    ))
}

fn registration(image: &Image<'_>, function: &Range<u64>, native: &Native) -> Result<Vec<Edit>> {
    let mut code = Block::new(Bits64);
    let mut constants = Constants::new(function.end);
    let frame = Frame::begin(&mut code, &[R::RSI, R::RDI], 0xe8);
    let cleanup = code.label();
    let named = code.label();
    x86!(code; mov rsi, rcx; xor edi, edi;);
    let names = [
        r"Software\Classes\AppUserModelId",
        "NotificationGUID",
        "DisplayName",
        "微信",
    ]
    .map(|name| constants.push(wide(name)));
    x86!(code;
        lea rcx, [rsi + 72];
        call qword [rip + @{native.import("CoCreateGuid")?}];
        mov edi, eax;
    );
    hresult(&mut code, cleanup);
    x86!(code;
        lea rcx, [rsi + 72];
        lea rdx, [rsp + 0x60];
        mov r8d, 39;
        call qword [rip + @{native.import("StringFromGUID2")?}];
        lea rax, [rsp + 0x60];
        mov [rsp + 0xb0], rax;
        mov qword [rsp + 0xb8], 38;
        lea rcx, [rsp + 0xc0];
        lea rdx, [rsp + 0xb0];
        call @{native.string};
        mov rax, [rsp + 0xc8];
        mov [rsi + 96], rax;
    );
    let automation = constants.push(wide("oleaut32.dll"));
    x86!(code;
        lea rcx, [rip + @{automation}];
        call qword [rip + @{native.import("LoadLibraryW")?}];
        mov [rsi + 104], rax;
        mov edi, 0x8000_4005;
        test rax, rax;
        jz @{cleanup};
    );
    native.proc(&mut code, &mut constants, R::RAX, "RevokeActiveObject")?;
    x86!(code; mov [rsi + 112], rax;);
    native.group(&mut code, 0x48, 0xb0);
    x86!(code;
        mov rax, [rsp + 0x50];
        mov [rsi + 16], rax;
        xor edi, edi;
        mov rax, [rsi + 104];
    );
    native.proc(&mut code, &mut constants, R::RAX, "RegisterActiveObject")?;
    x86!(code;
        mov rcx, [rsi];
        lea rdx, [rsi + 72];
        xor r8d, r8d;
        lea r9, [rsi + 88];
        call rax;
        mov edi, eax;
    );
    hresult(&mut code, cleanup);
    x86!(code; xorps xmm0, xmm0;);
    for offset in [0x30, 0x40, 0x50, 0x60, 0x70] {
        x86!(code; movups [rsp + {offset}], xmm0;);
    }
    x86!(code;
        mov qword [rsp + 0x78], 7;
        lea rcx, [rsp + 0x30];
        mov rdx, -0x7fff_ffff;
        lea r8, [rip + @{names[0]}];
        mov r9d, 0x20019;
        call @{native.registry.open};
        mov edi, eax;
        test edi, edi;
        jnz @{named};
        lea rcx, [rsp + 0x48];
        mov rdx, [rsp + 0x30];
        lea r8, [rsi + 40];
        cmp qword [rsi + 64], 8;
        cmovnb r8, [rsi + 40];
        mov r9d, 0x20019;
        call @{native.registry.open};
        mov edi, eax;
        test edi, edi;
        jnz @{named};
        lea rcx, [rsp + 0x48];
        lea rdx, [rip + @{names[1]}];
        lea r8, [rsp + 0x60];
        call @{native.registry.read};
        mov edi, eax;
        test edi, edi;
        jnz @{named};
        lea rcx, [rsp + 0x48];
        mov rdx, [rsp + 0x30];
        lea r8, [rsp + 0x60];
        cmp qword [rsp + 0x78], 8;
        cmovnb r8, [rsp + 0x60];
        mov r9d, 2;
        call @{native.registry.open};
        mov edi, eax;
        test edi, edi;
        jnz @{named};
        lea rcx, [rsp + 0x48];
        lea rdx, [rip + @{names[2]}];
        lea r8, [rip + @{names[3]}];
        call @{native.registry.write};
        mov edi, eax;
        @{named}: lea rcx, [rsp + 0x60];
        call @{native.registry.destroy_path};
    );
    for offset in [0x48, 0x30] {
        let closed = code.label();
        x86!(code;
            mov rcx, [rsp + {offset}];
            test rcx, rcx;
            jz @{closed};
            call qword [rip + @{native.import("RegCloseKey")?}];
            @{closed}:;
        );
    }
    x86!(code;
        test edi, edi;
        jz @{cleanup};
        mov edi, 1;
        @{cleanup}: mov eax, edi;
    );
    finish(image, function, code, constants, frame)
}

fn close(image: &Image<'_>, function: &Range<u64>, native: &Native) -> Result<Vec<Edit>> {
    let mut code = Block::new(Bits64);
    let constants = Constants::new(function.end);
    let frame = Frame::begin(&mut code, &[R::RBX], 0x70);
    let done = code.label();
    let package = code.label();
    let revoked = code.label();
    let unloaded = code.label();
    let cleared = code.label();
    x86!(code;
        mov rbx, [rcx + {native.state}];
        test rbx, rbx;
        jz @{done};
        mov qword [rcx + {native.state}], 0;
        cmp dword [rbx + 88], 0;
        jz @{revoked};
        mov ecx, [rbx + 88];
        xor edx, edx;
        call qword [rbx + 112];
        @{revoked}: mov rcx, [rbx];
        test rcx, rcx;
        jz @{package};
        cmp qword [rbx + 16], 0;
        jz @{cleared};
        mov qword [rsp + 0x20], 0;
        mov rcx, [rbx];
        mov rdx, [rbx + 16];
        lea r8, [rsp + 0x20];
    );
    com(&mut code, 18);
    release(&mut code, 0x20);
    x86!(code; mov rcx, [rbx]; @{cleared}: mov rdx, [rbx + 8];);
    com(&mut code, 10);
    x86!(code; mov rcx, [rbx];);
    com(&mut code, 7);
    x86!(code; mov rcx, [rbx];);
    com(&mut code, 2);
    x86!(code;
        @{package}: mov rcx, [rbx + 96];
        call @{native.delete_string};
        mov rcx, [rbx + 16];
        call @{native.delete_string};
    );
    for offset in [32, 24] {
        let released = code.label();
        x86!(code;
            mov rcx, [rbx + {offset}];
            test rcx, rcx;
            jz @{released};
        );
        com(&mut code, 2);
        code.place(released);
    }
    x86!(code;
        lea rcx, [rbx + 40];
        call @{native.registry.destroy_path};
        mov rcx, [rbx + 104];
        test rcx, rcx;
        jz @{unloaded};
        call qword [rip + @{native.import("FreeLibrary")?}];
        @{unloaded}: mov rcx, rbx;
        call @{native.free};
        @{done}:;
    );
    finish(image, function, code, constants, frame)
}

fn clear(
    image: &Image<'_>,
    function: &Range<u64>,
    native: &Native,
    manager: [u64; 2],
) -> Result<Vec<Edit>> {
    let mut code = Block::new(Bits64);
    let mut constants = Constants::new(function.end);
    let frame = Frame::begin(&mut code, &[R::RBX, R::RSI, R::RDI], 0xb0);
    let cleanup = code.label();
    let done = code.label();
    x86!(code;
        mov rbx, rdx;
        xorps xmm0, xmm0;
        movups [rsp + 0x20], xmm0;
        movq qword [rsp + 0x30], xmm0;
        movq qword [rsp + 0x40], xmm0;
        movq qword [rsp + 0x90], xmm0;
        lea rax, [rip + @{manager[0]}];
        mov [rsp + 0x68], rax;
        mov qword [rsp + 0x70], {MANAGER.encode_utf16().count() as i32};
        lea rcx, [rsp + 0x50];
        lea rdx, [rsp + 0x68];
        call @{native.string};
        mov rcx, [rsp + 0x58];
        lea rdx, [rip + @{manager[1]}];
        lea r8, [rsp + 0x20];
        call @{native.factory};
        mov edi, eax;
        mov rcx, [rsp + 0x58];
        call @{native.delete_string};
        test edi, edi;
        js @{cleanup};
        mov rcx, [rsp + 0x20];
        lea rdx, [rsp + 0x28];
    );
    com(&mut code, 6);
    x86!(code; mov edi, eax;);
    hresult(&mut code, cleanup);
    native.text(&mut code, R::RBX, 0x38, 0x68);
    native.group(&mut code, 0x88, 0x68);
    x86!(code;
        mov rcx, [rsp + 0x28];
        mov rdx, [rsp + 0x40];
        mov r8, [rsp + 0x90];
        lea r9, [rsp + 0x30];
    );
    com(&mut code, 17);
    x86!(code; mov edi, eax; @{cleanup}:;);
    release(&mut code, 0x30);
    release(&mut code, 0x28);
    release(&mut code, 0x20);
    x86!(code;
        mov rcx, [rsp + 0x40];
        call @{native.delete_string};
        mov rcx, [rsp + 0x90];
        call @{native.delete_string};
        test edi, edi;
        jns @{done};
    );
    native.trace(&mut code, &mut constants, "Notification cleanup failed.\n")?;
    x86!(code; @{done}: mov eax, edi;);
    finish(image, function, code, constants, frame)
}

fn fluent(code: &mut Block, method: i32, cleanup: Label) {
    com(code, method);
    x86!(code; mov edi, eax;);
    release(code, 0x20);
    x86!(code; test edi, edi; js @{cleanup};);
}

fn show(
    image: &Image<'_>,
    function: &Range<u64>,
    native: &Native,
    mut common: Vec<Edit>,
) -> Result<Vec<Mode>> {
    let mut code = Block::new(Bits64);
    let mut constants = Constants::new(function.end);
    let frame = Frame::begin(&mut code, &[R::RBX, R::RSI, R::RDI, R::R14], 0x118);
    let next = code.label();
    let advance = code.label();
    let matched = code.label();
    let cleanup = code.label();
    let build = code.label();
    let after_crop = code.label();
    let done = code.label();
    x86!(code;
        mov rbx, rcx;
        mov rsi, rdx;
        call @{native.alert};
        cmp qword [rbx + {native.state}], 0;
        jz @{done};
        call @{native.settings};
        mov rcx, rax;
        call @{native.muted};
        test al, al;
        jnz @{done};
        mov r14, [rbx + {native.sessions}];
        @{next}: cmp r14, [rbx + {native.sessions + 8}];
        jz @{done};
        mov rdi, [r14];
        mov r8, [rsi + 16];
        cmp r8, [rdi + 16];
        jnz @{advance};
        mov rcx, rdi;
        cmp qword [rdi + 24], 16;
        cmovnb rcx, [rdi];
        mov rdx, rsi;
        cmp qword [rsi + 24], 16;
        cmovnb rdx, [rsi];
        call @{native.compare};
        test eax, eax;
        jz @{matched};
        @{advance}: add r14, 16;
        jmp @{next};
        @{matched}: mov rcx, rdi;
        call @{native.exposed};
        test al, al;
        jz @{done};
        lea rdi, [rsp + 0x20];
        xor eax, eax;
        mov ecx, 0x1e;
        stosq => Modifiers { repeat: Repeat::Rep, ..Modifiers::new() };
        mov rcx, rsi;
        lea rdx, [rsp + 0xd0];
        call @{native.summary};
    );
    native.text(&mut code, R::RSI, 0x48, 0xc0);
    x86!(code; lea r14, [rsi + {native.title}];);
    native.text(&mut code, R::R14, 0x60, 0xc0);
    x86!(code; lea r14, [rsp + 0xd0];);
    native.text(&mut code, R::R14, 0x78, 0xc0);
    native.literal(&mut code, &mut constants, "session", 0x90, 0xc0);
    x86!(code;
        mov rcx, [rbx + {native.state}];
        mov rcx, [rcx + 24];
        lea rdx, [rsp + 0x30];
    );
    com(&mut code, 6);
    x86!(code; mov edi, eax;);
    hresult(&mut code, cleanup);
    let iid = constants.push(BUILDER_IID.to_vec());
    x86!(code;
        mov rcx, [rsp + 0x30];
        lea rdx, [rip + @{iid}];
        lea r8, [rsp + 0x38];
    );
    com(&mut code, 0);
    x86!(code; mov edi, eax;);
    hresult(&mut code, cleanup);
    x86!(code;
        mov rcx, [rsp + 0x38];
        mov rdx, [rsp + 0x98];
        mov r8, [rsp + 0x50];
        lea r9, [rsp + 0x20];
    );
    fluent(&mut code, 6, cleanup);
    x86!(code; mov rcx, [rsp + 0x98]; call @{native.delete_string};);
    native.literal(&mut code, &mut constants, "source", 0x90, 0xc0);
    x86!(code;
        mov rcx, [rsp + 0x38];
        mov rdx, [rsp + 0x98];
        mov rax, [rbx + {native.state}];
        mov r8, [rax + 96];
        lea r9, [rsp + 0x20];
    );
    fluent(&mut code, 6, cleanup);
    x86!(code;
        mov rcx, [rsp + 0x38];
        mov rax, [rbx + {native.state}];
        mov rdx, [rax + 16];
        lea r8, [rsp + 0x20];
    );
    fluent(&mut code, 34, cleanup);
    for offset in [0x68, 0x80] {
        x86!(code;
            mov rcx, [rsp + 0x38];
            mov rdx, [rsp + {offset}];
            lea r8, [rsp + 0x20];
        );
        fluent(&mut code, 10, cleanup);
    }
    x86!(code; mov rcx, [rsp + 0x38]; lea rdx, [rsp + 0x20];);
    fluent(&mut code, 26, cleanup);
    x86!(code;
        mov rcx, [rsp + 0x38];
        mov rdx, [rsp + 0x50];
        lea r8, [rsp + 0x20];
    );
    fluent(&mut code, 33, cleanup);
    x86!(code;
        lea rdx, [rsp + 0xf0];
        mov r8, rsi;
        call @{native.avatar};
        cmp qword [rsp + 0x100], 0;
        jz @{build};
        lea r14, [rsp + 0xf0];
    );
    native.text(&mut code, R::R14, 0xa8, 0xc0);
    x86!(code;
        mov rcx, [rbx + {native.state}];
        mov rcx, [rcx + 32];
        mov rdx, [rsp + 0xb0];
        lea r8, [rsp + 0x28];
    );
    com(&mut code, 6);
    x86!(code; mov edi, eax;);
    hresult(&mut code, cleanup);
    x86!(code;
        mov rcx, [rsp + 0x38];
        mov rdx, [rsp + 0x28];
        mov r8d, 0;
        @{after_crop}: lea r9, [rsp + 0x20];
    );
    fluent(&mut code, 18, cleanup);
    x86!(code; @{build}: mov rcx, [rsp + 0x38]; lea rdx, [rsp + 0x40];);
    com(&mut code, 32);
    x86!(code; mov edi, eax;);
    hresult(&mut code, cleanup);
    x86!(code;
        mov rcx, [rbx + {native.state}];
        mov rcx, [rcx];
        mov rdx, [rsp + 0x40];
    );
    com(&mut code, 11);
    x86!(code; mov edi, eax; @{cleanup}:;);
    for offset in [0x40, 0x38, 0x30, 0x28] {
        release(&mut code, offset);
    }
    for offset in [0xb0, 0x98, 0x80, 0x68, 0x50] {
        x86!(code; mov rcx, [rsp + {offset}]; call @{native.delete_string};);
    }
    for offset in [0xf0, 0xd0] {
        x86!(code; lea rcx, [rsp + {offset}]; call @{native.destroy_string};);
    }
    x86!(code; test edi, edi; jns @{done};);
    native.trace(
        &mut code,
        &mut constants,
        "AppNotificationManager::Show failed.\n",
    )?;
    code.place(done);
    frame.end(&mut code);
    let (bytes, layout) = code.encode(function.start)?;
    let end = layout
        .label_offset(after_crop)
        .ok_or("找不到头像裁剪参数")?;
    let body = common.len();
    common.extend(finish_bytes(
        image,
        function,
        bytes,
        constants,
        &frame.unwind(&layout)?,
    )?);
    Ok(MODES
        .iter()
        .zip([0u32, 1])
        .map(|(mode, crop)| {
            let mut edits = common.clone();
            edits[body].bytes[end - 4..end].copy_from_slice(&crop.to_le_bytes());
            mode.with(edits)
        })
        .collect())
}

pub fn avatar_mode(
    current: &crate::data::Data,
    modes: &[Mode<crate::feature::Edits>],
    target: &std::path::Path,
) -> Option<usize> {
    let [square, circle] = modes else { return None };
    let (show, _) = square
        .edits
        .get(target)?
        .iter()
        .zip(circle.edits.get(target)?)
        .find(|(a, b)| a.range == b.range && a.bytes != b.bytes)?;
    let bytes = current.get(show.range.clone())?;
    let body = Decoder::new(Bits64, &bytes, 0)
        .records()
        .map_while(std::result::Result::ok)
        .take_while(|op| op.instruction().mnemonic() != Mnemonic::RET)
        .collect::<Vec<_>>();
    // SetAppLogoOverride's crop argument also identifies a display function built with a different layout.
    let mut choices = body.iter().enumerate().filter_map(|(i, op)| {
        let mem = op.memory()?;
        if op.instruction().code() != Code::CALL_NEAR_RM64
            || mem.base != R::RAX
            || mem.displacement != 18 * 8
        {
            return None;
        }
        let crop = x64::argument(&body, i, R::R8).ok()?.instruction();
        let value = crop.immediate(1)?;
        (crop.code() == Code::MOV_GPR32_IMM32 && value < 2).then_some(value as usize)
    });
    choices.next().filter(|_| choices.next().is_none())
}

fn click(
    image: &Image<'_>,
    function: &Range<u64>,
    native: &Native,
    route: u64,
    destroy: u64,
) -> Result<Vec<Edit>> {
    let mut code = Block::new(Bits64);
    let mut constants = Constants::new(function.end);
    let frame = Frame::begin(&mut code, &[R::RBX, R::RSI, R::RDI], 0x50);
    x86!(code;
        mov rsi, r8;
        mov rdi, rdx;
        mov ecx, 0x38;
        call @{native.allocate};
        mov rbx, rax;
        mov rcx, rbx;
        lea rdx, [rip + @{native.invoke}];
        lea r8, [rip + @{destroy}];
        call @{native.bind};
        lea rax, [rip + @{route}];
        mov [rbx + 0x20], rax;
        mov [rbx + 0x28], rsi;
        mov [rbx + 0x30], rdi;
        mov rcx, rsi;
    );
    com(&mut code, 1);
    x86!(code; mov rcx, rdi;);
    com(&mut code, 1);
    x86!(code; mov [rsp + 0x20], rbx;);
    let name = constants.push(b"NotificationInvoked\0".to_vec());
    x86!(code;
        lea rcx, [rsp + 0x30];
        lea rdx, [rip + @{name}];
        lea r8, [rip + @{native.source}];
        xor r9d, r9d;
        call @{native.location};
        lea rcx, [rsp + 0x30];
        lea rdx, [rsp + 0x20];
        xor r8d, r8d;
        xor r9d, r9d;
        call @{native.post};
        xor eax, eax;
    );
    finish(image, function, code, constants, frame)
}

fn destroy(image: &Image<'_>, function: &Range<u64>, native: &Native) -> Result<Vec<Edit>> {
    let mut code = Block::new(Bits64);
    let frame = Frame::begin(&mut code, &[R::RBX], 0x20);
    x86!(code; mov rbx, rcx;);
    for offset in [0x28, 0x30] {
        x86!(code; mov rcx, [rbx + {offset}];);
        com(&mut code, 2);
    }
    x86!(code; mov rcx, rbx; call @{native.free};);
    finish(image, function, code, Constants::new(function.end), frame)
}

fn route(
    image: &Image<'_>,
    function: &Range<u64>,
    native: &Native,
    router: u64,
) -> Result<Vec<Edit>> {
    let mut code = Block::new(Bits64);
    let mut constants = Constants::new(function.end);
    let frame = Frame::begin(&mut code, &[R::RBX, R::RSI, R::RDI, R::R14], 0x148);
    let cleanup = code.label();
    let local = code.label();
    let done = code.label();
    x86!(code;
        mov rbx, rcx;
        lea rdi, [rsp + 0x30];
        xor eax, eax;
        mov ecx, 0x23;
        stosq => Modifiers { repeat: Repeat::Rep, ..Modifiers::new() };
    );
    let arguments = constants.push(ARGUMENTS_IID.to_vec());
    x86!(code;
        mov rcx, [rbx];
        lea rdx, [rip + @{arguments}];
        lea r8, [rsp + 0x30];
    );
    com(&mut code, 0);
    hresult(&mut code, cleanup);
    x86!(code; mov rcx, [rsp + 0x30]; lea rdx, [rsp + 0x38];);
    com(&mut code, 6);
    hresult(&mut code, cleanup);
    native.literal(&mut code, &mut constants, "source", 0x48, 0x60);
    x86!(code;
        mov rcx, [rsp + 0x38];
        mov rdx, [rsp + 0x50];
        lea r8, [rsp + 0x40];
    );
    com(&mut code, 6);
    hresult(&mut code, cleanup);
    native.buffer(&mut code, &mut constants, 0x40);
    x86!(code; mov r14, rax;);
    native.system(&mut code, &mut constants, "ole32.dll", "CLSIDFromString")?;
    x86!(code;
        mov rcx, r14;
        lea rdx, [rsp + 0x80];
        call rax;
    );
    hresult(&mut code, cleanup);
    let library = constants.push(wide("oleaut32.dll"));
    x86!(code;
        lea rcx, [rip + @{library}];
        call qword [rip + @{native.import("LoadLibraryW")?}];
        mov [rsp + 0xb0], rax;
        test rax, rax;
        jz @{cleanup};
    );
    native.proc(&mut code, &mut constants, R::RAX, "GetActiveObject")?;
    x86!(code;
        lea rcx, [rsp + 0x80];
        xor edx, edx;
        lea r8, [rsp + 0x90];
        call rax;
    );
    hresult(&mut code, cleanup);
    let unknown = constants.push(UNKNOWN_IID.to_vec());
    x86!(code;
        mov rcx, [rbx + 8];
        lea rdx, [rip + @{unknown}];
        lea r8, [rsp + 0x98];
    );
    com(&mut code, 0);
    hresult(&mut code, cleanup);
    x86!(code;
        mov rax, [rsp + 0x90];
        cmp rax, [rsp + 0x98];
        jz @{local};
    );
    let activation = constants.push(ACTIVATION_IID.to_vec());
    x86!(code;
        mov rcx, [rsp + 0x90];
        lea rdx, [rip + @{activation}];
        lea r8, [rsp + 0xa0];
    );
    com(&mut code, 0);
    hresult(&mut code, cleanup);
    x86!(code; mov rcx, [rbx]; lea rdx, [rsp + 0xa8];);
    com(&mut code, 6);
    hresult(&mut code, cleanup);
    native.system(
        &mut code,
        &mut constants,
        "ole32.dll",
        "CoAllowSetForegroundWindow",
    )?;
    x86!(code;
        mov rcx, [rsp + 0xa0];
        xor edx, edx;
        call rax;
    );
    native.buffer(&mut code, &mut constants, 0xa8);
    x86!(code; mov r8, rax; mov rcx, [rsp + 0xa0];);
    let empty = constants.push(wide(""));
    x86!(code;
        lea rdx, [rip + @{empty}];
        xor r9d, r9d;
        mov qword [rsp + 0x20], 0;
    );
    com(&mut code, 3);
    x86!(code; jmp @{cleanup}; @{local}:;);
    for offset in [0x40, 0x50] {
        x86!(code;
            mov rcx, [rsp + {offset}];
            call @{native.delete_string};
            mov qword [rsp + {offset}], 0;
        );
    }
    native.literal(&mut code, &mut constants, "session", 0x48, 0x60);
    x86!(code;
        mov rcx, [rsp + 0x38];
        mov rdx, [rsp + 0x50];
        lea r8, [rsp + 0x40];
    );
    com(&mut code, 6);
    hresult(&mut code, cleanup);
    x86!(code;
        mov rax, [rsp + 0x48];
        mov [rsp + 0xb8], rax;
        mov rax, [rsp + 0x40];
        mov [rsp + 0xc0], rax;
        lea rcx, [rsp + 0xb8];
        lea rdx, [rsp + 0xd0];
        call @{native.read_string};
        mov dword [rsp + 0xf0], 3;
        mov byte [rsp + 0xf4], 1;
        lea rcx, [rsp + 0xd0];
        call @{router};
        @{cleanup}: lea rcx, [rsp + 0xd0];
        call @{native.destroy_string};
    );
    for offset in [0xa0, 0x98, 0x90, 0x38, 0x30] {
        release(&mut code, offset);
    }
    for offset in [0xa8, 0x50, 0x40] {
        x86!(code; mov rcx, [rsp + {offset}]; call @{native.delete_string};);
    }
    x86!(code;
        mov rcx, [rsp + 0xb0];
        test rcx, rcx;
        jz @{done};
        call qword [rip + @{native.import("FreeLibrary")?}];
        @{done}:;
    );
    finish(image, function, code, constants, frame)
}

fn delegate(image: &Image<'_>, native: &Native) -> Result<Vec<Edit>> {
    let query = image
        .function(pointed(image, native.delegate)?)?
        .ok_or("找不到事件接口查询函数")?;
    let original = x64::decoder(image, &query)?
        .flatten()
        .filter_map(|i| {
            matches!(i.code(), Code::XOR_EAX_IMM32 | Code::XOR_RM32_IMM32)
                .then_some(i.immediate(1)? as u32)
        })
        .collect::<Vec<_>>();
    let original = original.last_chunk::<4>().ok_or("找不到原事件接口 IID")?;
    let mut code = Block::new(Bits64);
    let mut constants = Constants::new(query.end);
    let frame = Frame::begin(&mut code, &[], 0x28);
    let matched = code.label();
    let done = code.label();
    x86!(code; mov qword [r8], 0; movups xmm0, [rdx];);
    for iid in [
        UNKNOWN_IID.to_vec(),
        original
            .iter()
            .flat_map(|value| value.to_le_bytes())
            .collect(),
        HANDLER_IID.to_vec(),
    ] {
        let iid = constants.push(iid);
        x86!(code;
            movups xmm1, [rip + @{iid}];
            pcmpeqd xmm1, xmm0;
            movmskps eax, xmm1;
            cmp al, 15;
            jz @{matched};
        );
    }
    x86!(code;
        mov eax, 0x8000_4002;
        jmp @{done};
        @{matched}: mov [r8], rcx;
    );
    com(&mut code, 1);
    x86!(code; xor eax, eax; @{done}:;);
    finish(image, &query, code, constants, frame)
}

fn saved_argument(body: &[Record], argument: R) -> Result<R> {
    unique(
        body.iter()
            .take_while(|op| !op.instruction().flow().is_call())
            .filter_map(|op| {
                let i = op.instruction();
                let dest = i.register(0)?;
                (i.mnemonic() == Mnemonic::MOV
                    && i.register(1) == Some(argument)
                    && dest != argument)
                    .then_some(dest)
            })
            .collect(),
        "通知函数保存的参数",
    )
}

fn window_block(body: &[Record], offset: i64) -> Result<Range<u64>> {
    let ranges = body
        .array_windows()
        .filter_map(|[load, test, branch]| {
            (load.instruction().code() == Code::MOV_GPR64_RM64
                && load.instruction().register(0) == Some(R::RCX)
                && load.memory()?.displacement == offset
                && test.instruction().mnemonic() == Mnemonic::TEST
                && test.instruction().register(0) == Some(R::RCX)
                && branch.instruction().mnemonic() == Mnemonic::JZ)
                .then_some(load.ip()..branch.instruction().near_branch_target()?)
        })
        .collect::<Vec<_>>();
    unique(
        ranges
            .iter()
            .filter(|range| {
                !ranges
                    .iter()
                    .any(|other| other.start < range.start && other.end >= range.end)
            })
            .cloned()
            .collect(),
        "原悬浮窗口操作",
    )
}

fn prepare(
    image: &Image<'_>,
    symbols: &Symbols,
    found: &BTreeMap<&str, Range<u64>>,
    references: &References,
    progress: &Progress,
) -> Result<Vec<Mode>> {
    let step = progress.activity("定位系统通知");
    let (native, click_function, clear_function, alert_call) =
        native(image, symbols, found, references)?;
    let mut edits = runtime(
        image,
        &found[TIMER],
        &native,
        hover_string(image, symbols, references)?,
    )?;
    edits.extend(window(image, &found[WINDOW], &native)?);
    edits.extend(registration(image, &found[DISPLAY], &native)?);
    edits.extend(close(image, &found[CLOSE], &native)?);
    edits.extend(delegate(image, &native)?);
    let (creation, manager) = create(image, found, &native, click_function.start)?;
    edits.extend(creation);
    edits.extend(clear(image, &clear_function, &native, manager)?);
    edits.extend(click(
        image,
        &click_function,
        &native,
        found[HOVER].start,
        found[HIDE].start,
    )?);
    edits.extend(route(image, &found[HOVER], &native, found[ROUTER].start)?);
    edits.extend(destroy(image, &found[HIDE], &native)?);
    for name in [HOVER, HIDE, DISPLAY] {
        for caller in references.get(found[name].start).into_iter().flatten() {
            if caller.start == found[SHOW].start {
                continue;
            }
            for op in x64::instructions(image, caller)? {
                let inst = op.instruction();
                if !matches!(inst.mnemonic(), Mnemonic::CALL | Mnemonic::JMP)
                    || inst.near_branch_target() != Some(found[name].start)
                {
                    continue;
                }
                let offset = image.offset(op.ip())?;
                if edits.iter().any(|edit| edit.range.contains(&offset)) {
                    continue;
                }
                let mut bytes = vec![0x90; op.bytes().len()];
                if inst.mnemonic() == Mnemonic::JMP {
                    bytes[0] = 0xc3;
                }
                edits.push(Edit {
                    range: offset..offset + bytes.len(),
                    bytes,
                });
            }
        }
    }
    let init = x64::instructions(image, &found[INIT])?;
    let load = unique(
        init.iter()
            .filter(|op| op.call_target() == Some(found[LOAD].start))
            .collect(),
        "通知初始化调用",
    )?;
    edits.push(redirect(image, load, found[CREATE].start)?);
    edits.push(redirect(image, &alert_call, found[SHOW].start)?);
    let destructor = x64::instructions(image, &found[DESTROY])?;
    let receiver = saved_argument(&destructor, R::RCX)?;
    let mut code = Block::new(Bits64);
    code.push(Instruction::new(
        Code::MOV_GPR64_RM64,
        &[R::RCX.into(), receiver.into()],
    )?)
    .call(found[CLOSE].start);
    edits.push(patch(
        image,
        window_block(&destructor, native.state - 8)?,
        code,
    )?);
    let update = x64::instructions(image, &found[UPDATE])?;
    let session = saved_argument(&update, R::RDX)?;
    let range = window_block(&update, native.state - 8)?;
    let mut code = Block::new(Bits64);
    code.push(Instruction::new(
        Code::MOV_GPR64_RM64,
        &[R::RCX.into(), session.into()],
    )?)
    .call(found[FILTER].start);
    x86!(code; test al, al; jz @{range.end};);
    code.push(Instruction::new(
        Code::MOV_GPR64_RM64,
        &[R::RDX.into(), session.into()],
    )?)
    .call(clear_function.start);
    edits.push(patch(image, range, code)?);
    for (name, address) in [
        ("通知显示", found[SHOW].start),
        ("通知点击", click_function.start),
        ("通知清理", clear_function.start),
        ("消息摘要", native.summary),
        ("GUI 派发", native.post),
    ] {
        step.record(format!("{name}；RVA 0x{:08X}", address - image.base()));
    }
    let modes = show(image, &found[SHOW], &native, edits)?;
    step.finish("系统通知");
    Ok(modes)
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let mut symbols = xlog::find(image, FUNCTIONS, progress)?;
    let values = [
        CAPTURE,
        FACTORY,
        STRING,
        STRING_DELETE,
        STRING_BUFFER,
        ACCOUNT,
        HOVER_CLASS,
    ]
    .map(|name| (name, name.bytes().chain([0]).collect::<Vec<_>>()));
    symbols.extend(image.find_many(values, progress)?);
    Ok(symbols)
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan { symbols })
}

impl Analysis for Scan {
    fn visit(
        &mut self,
        _image: &Image<'_>,
        _function: &Range<u64>,
        _references: &References,
        _progress: &Progress,
    ) -> Result<Vec<Edit>> {
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let mut found = BTreeMap::new();
        for &name in FUNCTIONS {
            found.insert(
                name,
                unique(
                    functions(name, &self.symbols, references)
                        .values()
                        .cloned()
                        .collect(),
                    name,
                )?,
            );
        }
        prepare(image, &self.symbols, &found, references, progress)
    }
}
