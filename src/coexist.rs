use std::{
    collections::BTreeMap,
    fs,
    io::ErrorKind,
    ops::Range,
    path::{Path, PathBuf},
};

use niceasm::{
    x86,
    x86::{
        Bitness::Bits64, Block, Code, FlowKind, Mnemonic, Modifiers, Record, Register as R, Repeat,
    },
};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{
        Image, References, Symbols, functions, strings,
        x64::{self, Op, argument, instructions},
    },
    progress::Progress,
    store, xlog,
};

mod ipc;
mod launch;
mod lock;
mod notice;
mod scope;

const INIT: &str = "kernel::datapathutil::InitDirs";
const OTHER: &str = "kernel::service::NativeIpcService::ForwardExistedProcessExceptSelf";
const WINDOW: &str = "xWechatWindow";
const MUTEX: &str = "XWeChat_App_Instance_Identity_Mutex_Name";
const CLASS: &str = "Chrome_MessageWindow";
const LOCKED: &str = "mmkv_key_logout_locked_flag";
const FUNCTIONS: &[&str] = &[INIT, OTHER, LOCKED];
const KEYS: &[&str] = &[
    "mmkv_key_user_name",
    "mmkv_key_auto_login_flag",
    "mmkv_key_push_login_url_expired_time",
    "mmkv_key_nick_name",
    "mmkv_key_auto_auth_key",
    "mmkv_key_head_img_url",
    "mmkv_key_pc_account_name",
    "mmkv_key_server_id",
    LOCKED,
];

pub const FEATURE: Feature = Feature {
    id: "coexist",
    name: "多账号共存",
    description: "主程序加上各个共存字母入口，分别记住各自的账号，共用程序文件和聊天数据",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

pub fn letter(value: &str) -> Result<char> {
    let [value] = value.as_bytes() else {
        return Err("入口名称应为一个英文字母".into());
    };
    if !value.is_ascii_alphabetic() {
        return Err("入口名称应为一个英文字母".into());
    }
    Ok(char::from(value.to_ascii_uppercase()))
}

#[cfg(not(target_os = "macos"))]
pub fn entry(target: &Path, letter: char) -> Result<PathBuf> {
    let directory = target
        .parent()
        .and_then(Path::parent)
        .ok_or("找不到微信安装目录")?;
    let launcher = directory.join("Weixin.exe");
    let metadata = fs::metadata(&launcher)
        .map_err(|error| format!("无法读取 {}：{error}", store::display(&launcher)))?;
    if !metadata.is_file() {
        return Err("Weixin.exe 不是文件".into());
    }
    Ok(directory.join(letter.to_string()))
}

#[cfg(target_os = "macos")]
pub fn entry(target: &Path, letter: char) -> Result<PathBuf> {
    let bundle = crate::install::bundle(target)?;
    let mut name = bundle.file_stem().ok_or("找不到微信应用名称")?.to_owned();
    name.push(format!("{letter}.app"));
    Ok(bundle.with_file_name(name))
}
pub fn launch_path(entry: &Path) -> PathBuf {
    if cfg!(target_os = "macos") {
        entry.to_owned()
    } else {
        entry.join("Weixin.exe")
    }
}

enum Entry {
    Missing,
    Owned,
    Other,
}

fn identify(path: &Path) -> Result<Entry> {
    match fs::symlink_metadata(path) {
        Ok(metadata) if owned(path, metadata.file_type())? => Ok(Entry::Owned),
        Ok(_) => Ok(Entry::Other),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(Entry::Missing),
        Err(error) => Err(error.into()),
    }
}

pub fn exists(path: &Path) -> Result<bool> {
    match identify(path)? {
        Entry::Missing => Ok(false),
        Entry::Owned => Ok(true),
        Entry::Other => Err(format!("{} 不是共存入口", store::display(path)).into()),
    }
}

pub fn remove(path: &Path, progress: &Progress) -> Result<()> {
    if !exists(path)? {
        return Err(format!("{} 不存在", store::display(path)).into());
    }
    remove_entry(path, progress)
}

pub fn cleanup(target: &Path, progress: &Progress) -> Result<bool> {
    let mut changed = false;
    for letter in (b'A'..=b'Z').map(char::from) {
        progress.check()?;
        let path = entry(target, letter)?;
        if matches!(identify(&path)?, Entry::Owned) {
            remove_entry(&path, progress)?;
            changed = true;
        }
    }
    Ok(changed)
}

#[cfg(not(target_os = "macos"))]
fn owned(path: &Path, kind: fs::FileType) -> Result<bool> {
    if !kind.is_symlink() {
        return Ok(false);
    }
    let directory = path.parent().ok_or("入口缺少父目录")?;
    let target = fs::read_link(path)
        .map_err(|error| format!("无法读取 {} 的联接目标：{error}", store::display(path)))?;
    match directory.join(target).canonicalize() {
        Ok(target) => Ok(target == directory.canonicalize()?),
        Err(error) if matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
            Ok(false)
        }
        Err(error) => Err(error.into()),
    }
}

#[cfg(windows)]
fn remove_entry(path: &Path, progress: &Progress) -> Result<()> {
    let step = progress.activity("删除目录联接");
    step.detail(store::display(path));
    progress.check()?;
    fs::remove_dir(path)?;
    step.finish(store::display(path));
    Ok(())
}

#[cfg(not(any(windows, target_os = "macos")))]
fn remove_entry(_path: &Path, _progress: &Progress) -> Result<()> {
    Err("删除共存入口需要 Windows".into())
}

#[cfg(windows)]
pub fn create(_target: &Path, path: &Path, progress: &Progress) -> Result<()> {
    use std::{
        fs::OpenOptions,
        io,
        os::windows::{ffi::OsStrExt, fs::OpenOptionsExt, io::AsRawHandle},
        ptr::null_mut,
    };

    use windows_sys::Win32::{
        Storage::FileSystem::{FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OPEN_REPARSE_POINT},
        System::{
            IO::DeviceIoControl, Ioctl::FSCTL_SET_REPARSE_POINT,
            SystemServices::IO_REPARSE_TAG_MOUNT_POINT,
        },
    };

    let directory = path.parent().ok_or("入口缺少父目录")?.canonicalize()?;
    let mut substitute: Vec<u16> = directory.as_os_str().encode_wide().collect();
    // Junction targets use the NT path namespace.
    substitute[1] = u16::from(b'?');
    let display: Vec<u16> = store::display(&directory).encode_utf16().collect();
    let size = u16::try_from(12 + (substitute.len() + display.len()) * 2)?;
    let substitute_size = u16::try_from(substitute.len() * 2)?;
    let mut buffer = Vec::new();
    buffer.extend_from_slice(&IO_REPARSE_TAG_MOUNT_POINT.to_le_bytes());
    for value in [
        size,
        0,
        0,
        substitute_size,
        substitute_size + 2,
        u16::try_from(display.len() * 2)?,
    ] {
        buffer.extend_from_slice(&value.to_le_bytes());
    }
    buffer.extend(
        substitute
            .into_iter()
            .chain([0])
            .chain(display)
            .chain([0])
            .flat_map(u16::to_le_bytes),
    );
    let step = progress.activity("创建目录联接");
    step.detail(format!(
        "{} → {}",
        store::display(path),
        store::display(&directory)
    ));
    progress.check()?;
    fs::create_dir(path)?;
    let result = (|| -> io::Result<()> {
        let handle = OpenOptions::new()
            .write(true)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT | FILE_FLAG_BACKUP_SEMANTICS)
            .open(path)?;
        let mut returned = 0;
        if unsafe {
            DeviceIoControl(
                handle.as_raw_handle(),
                FSCTL_SET_REPARSE_POINT,
                buffer.as_ptr().cast(),
                buffer.len() as u32,
                null_mut(),
                0,
                &mut returned,
                null_mut(),
            )
        } == 0
        {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    })();
    if let Err(error) = result {
        if let Err(remove) = fs::remove_dir(path) {
            return Err(format!("创建入口失败：{error}；无法移除空目录：{remove}").into());
        }
        return Err(error.into());
    }
    step.finish(store::display(&path.join("Weixin.exe")));
    Ok(())
}

#[cfg(not(any(windows, target_os = "macos")))]
pub fn create(_target: &Path, _path: &Path, _progress: &Progress) -> Result<()> {
    Err("创建共存入口需要 Windows".into())
}

#[cfg(target_os = "macos")]
mod bundle;
#[cfg(target_os = "macos")]
pub use bundle::create;
#[cfg(target_os = "macos")]
use bundle::{owned, remove_entry};

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
    emitted: bool,
}

fn wide(value: &str) -> Vec<u8> {
    value
        .encode_utf16()
        .chain([0])
        .flat_map(u16::to_le_bytes)
        .collect()
}

fn address(symbols: &Symbols, name: &str) -> Result<u64> {
    let values = symbols.get(name).ok_or_else(|| format!("找不到{name}"))?;
    let [address] = values[..] else {
        return Err(format!("无法唯一定位{name}").into());
    };
    Ok(address)
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let (mut symbols, mut values) = match image.format() {
        object::BinaryFormat::Pe => (
            xlog::find(image, &[INIT, OTHER], progress)?,
            [WINDOW, MUTEX, CLASS]
                .map(|name| (name, wide(name)))
                .to_vec(),
        ),
        object::BinaryFormat::MachO => (
            xlog::methods(image, &launch::METHODS, progress)?,
            Vec::new(),
        ),
        _ => return Err("无法分析该映像的共存入口".into()),
    };
    values.extend(
        KEYS.iter()
            .map(|&name| (name, name.bytes().chain([0]).collect())),
    );
    symbols.extend(image.find_many(values, progress)?);
    for &name in KEYS {
        address(&symbols, name)?;
    }
    if image.format() == object::BinaryFormat::Pe {
        address(&symbols, WINDOW)?;
        address(&symbols, MUTEX)?;
    }
    Ok(symbols)
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        emitted: false,
        found: BTreeMap::new(),
    })
}

impl Analysis for Scan {
    fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Edit>> {
        let mach = image.format() == object::BinaryFormat::MachO;
        let names = if mach { launch::FUNCTIONS } else { FUNCTIONS };
        for &name in names {
            let candidates = functions(name, &self.symbols, references);
            if !candidates.contains_key(&function.start) {
                continue;
            }
            if mach {
                if launch::matches(name, function.start, &self.symbols, references) {
                    crate::image::locate(&mut self.found, name, function, image, progress)?;
                }
            } else if self
                .found
                .insert(name, function.clone())
                .is_some_and(|f| f != *function)
            {
                return Err(format!("无法唯一定位{name}").into());
            }
        }
        if mach {
            launch::acquisition(
                image,
                &self.symbols,
                references,
                &mut self.found,
                function,
                progress,
            )?;
            return Ok(Vec::new());
        }
        if self.emitted || self.found.len() != names.len() {
            return Ok(Vec::new());
        }
        let edits = prepare(image, &self.symbols, &self.found, progress)?;
        self.emitted = true;
        Ok(edits)
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let edits = if self.emitted {
            Vec::new()
        } else if image.format() == object::BinaryFormat::MachO {
            launch::prepare(image, &self.symbols, &self.found, references, progress)?
        } else {
            return Err("找不到完整的共存初始化流程".into());
        };
        Ok(vec![Mode::enabled(edits)])
    }
}

fn initialize(
    image: &Image<'_>,
    function: &Range<u64>,
    symbols: &Symbols,
    locked: u64,
    imports: &Symbols,
) -> Result<Vec<Edit>> {
    let mut targets = KEYS
        .iter()
        .map(|key| Ok(address(symbols, key)? + key.len() as u64 - 1))
        .collect::<Result<Vec<_>>>()?;
    for name in [MUTEX, WINDOW] {
        targets.push(address(symbols, name)? + (name.len() as u64 - 1) * 2);
    }
    targets.sort_unstable();
    let first = targets[0];
    let size = u32::try_from(targets[targets.len() - 1] - first + 1)?;
    image.data(first, size as usize)?;
    let protect = address(imports, "VirtualProtect")?;
    let body = instructions(image, function)?;
    let failures = body
        .array_windows()
        .filter_map(|[a, b, c, d]| {
            let target = b.instruction().near_branch_target()?;
            ([a, c].into_iter().all(|op| {
                let i = op.instruction();
                i.code() == Code::CMP_RM64_IMMB
                    && i.ip_relative_memory_address().is_some()
                    && i.immediate(1) == Some(0)
            }) && [b, d].into_iter().all(|op| {
                op.instruction().mnemonic() == Mnemonic::JZ
                    && op.instruction().near_branch_target() == Some(target)
            }))
            .then_some(target)
        })
        .collect::<Vec<_>>();
    let [failure] = failures[..] else {
        return Err("无法定位目录初始化失败处理".into());
    };
    let constructors = body
        .array_windows()
        .filter_map(|[receiver, call, slot, kind, input, query]| {
            (transfer(receiver, R::RCX, R::RSI)
                && call.call_target().is_some()
                && slot.instruction().mnemonic() == Mnemonic::NOP
                && kind.instruction().code() == Code::MOV_GPR32_IMM32
                && kind.instruction().register(0) == Some(R::ECX)
                && kind.instruction().immediate(1) == Some(6)
                && transfer(input, R::RDX, R::RSI))
            .then_some((slot.ip(), query.call_target()?))
        })
        .collect::<Vec<_>>();
    let [(insert, query)] = constructors[..] else {
        return Err("无法定位目录对象的初始化位置".into());
    };
    let (cleanup, drop) = strings::msvc(image, function, &body, failure)?;
    let mut code = Block::new(Bits64);
    let labels = code.map_entries(&body);
    let failure = x64::target(&labels, failure);
    for (index, op) in body.iter().enumerate() {
        code.place(labels.label(index));
        if op.ip() == insert {
            let done = code.label();
            // Logging calls reserve outgoing stack argument slots here.
            x86!(code;
                mov ecx, 3;
                mov rdx, rsi;
                call @{query};
                test al, al;
                jz @{failure};
                mov rax, [rsi + 16];
                cmp rax, 2;
                jb @{done};
                mov rdx, rsi;
                cmp qword [rsi + 24], 8;
                cmovnb rdx, [rsi];
                cmp word [rdx + rax*2 - 4], 92;
                jnz @{done};
                movzx eax, word [rdx + rax*2 - 2];
                and eax, -33;
                lea ecx, [rax - {i32::from(b'A')}];
                cmp ecx, {b'Z' - b'A'};
                jnbe @{done};
                mov [rsp + 40], al;
                lea rcx, [rip + @{first}];
                mov edx, {size};
                mov r8d, 8;
                lea r9, [rsp + 32];
                call qword [rip + @{protect}];
                test eax, eax;
                jz @{failure};
                mov dl, [rsp + 40];
            );
            for &address in &targets {
                x86!(code; mov [rip + @{address}], dl;);
            }
            x86!(code;
                mov rax, [rip + @{locked}];
                mov [rax + {LOCKED.len() as i32 - 1}], dl;
                lea rcx, [rip + @{first}];
                mov edx, {size};
                mov r8d, [rsp + 32];
                lea r9, [rsp + 36];
                call qword [rip + @{protect}];
                test eax, eax;
                jz @{failure};
                @{done}: nop;
            );
        } else if let Some(c) = cleanup.iter().find(|c| c.range.contains(&index)) {
            if c.range.start == index {
                x86!(code; lea rcx, [rbp + {c.object}]; call @{drop};);
            }
        } else {
            x64::emit(&mut code, &labels, op);
        }
    }
    x64::reencode(image, function, &labels, code.encode(function.start)?)
}

fn transfer(op: &Record, dest: R, src: R) -> bool {
    let i = op.instruction();
    i.mnemonic() == Mnemonic::MOV && i.operands().eq([dest.into(), src.into()])
}

fn forward(
    image: &Image<'_>,
    function: &Range<u64>,
    symbols: &Symbols,
    imports: &Symbols,
) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let pid = address(imports, "GetCurrentProcessId")?;
    let candidates = body
        .array_windows()
        .filter_map(|[call, cmp, jump]| {
            (call.instruction().ip_relative_memory_address() == Some(pid)
                && cmp.instruction().mnemonic() == Mnemonic::CMP
                && cmp
                    .instruction()
                    .operands()
                    .eq([R::EDI.into(), R::EAX.into()])
                && jump.instruction().mnemonic() == Mnemonic::JNZ)
                .then_some((call.ip(), jump, jump.instruction().near_branch_target()?))
        })
        .collect::<Vec<_>>();
    let [(site, branch, found)] = candidates[..] else {
        return Err("无法定位其它实例的进程判断".into());
    };
    let next = branch.end();
    let checks = body
        .array_windows()
        .filter_map(|[test, jump]| {
            (test.ip() < site
                && test.instruction().mnemonic() == Mnemonic::TEST
                && test.instruction().operands().eq([R::RSI.into(); 2])
                && jump.instruction().mnemonic() == Mnemonic::JZ)
                .then_some(test.ip())
        })
        .collect::<Vec<_>>();
    let [check] = checks[..] else {
        return Err("无法定位消息窗口的查找结果".into());
    };
    let find = address(imports, "FindWindowExW")?;
    let enumerate = &body[body.partition_point(|q| q.ip() < next)..];
    let lookup = enumerate
        .iter()
        .position(|op| op.instruction().flow().kind != FlowKind::Next)
        .filter(|&i| {
            let inst = enumerate[i].instruction();
            inst.code() == Code::CALL_NEAR_RM64 && inst.ip_relative_memory_address() == Some(find)
        })
        .ok_or("找不到原消息窗口枚举")?;
    let parent = argument(enumerate, lookup, R::RCX)?.instruction();
    let class = x64::literal(enumerate, lookup, R::R8)?;
    let title = argument(enumerate, lookup, R::R9)?;
    let window = address(symbols, WINDOW)?;
    let [result, resume, ..] = &enumerate[lookup + 1..] else {
        return Err("找不到窗口枚举的后续操作".into());
    };
    if parent.immediate(1) != Some((-3i64) as u64)
        || !symbols[CLASS].contains(&class)
        || title.instruction().mnemonic() != Mnemonic::LEA
        || title.instruction().ip_relative_memory_address() != Some(window)
        || argument(enumerate, lookup, R::RDX)?
            .instruction()
            .register(1)
            != Some(R::RSI)
        || !transfer(result, R::RSI, R::RAX)
    {
        return Err("无法识别原消息窗口枚举参数与结果".into());
    }
    let begin = body
        .iter()
        .find(|op| {
            op.instruction().code() == Code::MOV_RM64_IMM32
                && op.memory().is_some_and(|m| m.base == R::RBP)
                && op.instruction().immediate(1) == Some((-2i64) as u64)
        })
        .ok_or("找不到消息窗口查找的函数入口")?
        .end();
    let text = address(imports, "GetWindowTextW")?;
    let mut code = Block::new(Bits64);
    let classify = code.label();
    let len = u32::try_from(WINDOW.len())?;
    x86!(code;
        xor esi, esi;
        jmp @{next};
        @{classify}: mov rcx, rsi;
        lea rdx, [rsp + 32];
        mov r8d, {len + 2};
        call qword [rip + @{text}];
        cmp eax, {len};
        jnz @{next};
        movzx eax, word [rsp + {32 + (len - 1) * 2}];
        cmp eax, {b'w'};
        jz @prefix;
        sub eax, {b'A'};
        cmp eax, {b'Z' - b'A'};
        jnbe @{next};
        @prefix: mov r10, rsi;
        mov r11, rdi;
        lea rsi, [rsp + 32];
        lea rdi, [rip + @{window}];
        mov ecx, {len - 1};
        cmpsw => Modifiers { repeat: Repeat::Rep, ..Modifiers::new() };
        mov rsi, r10;
        mov rdi, r11;
        jnz @{next};
        jmp @{found};
    );
    let (filter, layout) = code.encode(begin)?;
    let mut other = Block::new(Bits64);
    other.branch(
        Mnemonic::JNZ,
        layout.label_ip(classify).ok_or("找不到消息窗口名称检查")?,
    );
    let mut any_title = Block::new(Bits64);
    x86!(any_title; xor r9d, r9d;);
    let mut validate = Block::new(Bits64);
    validate.jmp(check);
    let mut edits = Vec::new();
    for (start, end, mut bytes) in [
        (begin, check, filter),
        (branch.ip(), next, other.encode(branch.ip())?.0),
        (title.ip(), title.end(), any_title.encode(title.ip())?.0),
        (resume.ip(), resume.end(), validate.encode(resume.ip())?.0),
    ] {
        let length = end
            .checked_sub(start)
            .filter(|&len| len >= bytes.len() as u64)
            .ok_or("原消息窗口查找代码的空间不足")? as usize;
        bytes.resize(length, 0x90);
        let offset = image.offset(start)?;
        edits.push(Edit {
            range: offset..offset + length,
            bytes,
        });
    }
    for state in image.exception_states(function.start)? {
        if (begin..check).contains(&state.instruction) && state.state != -1 {
            edits.push(Edit {
                range: state.offset + 4..state.offset + 8,
                bytes: (-1i32).to_le_bytes().to_vec(),
            });
        }
    }
    Ok(edits)
}

fn prepare(
    image: &Image<'_>,
    symbols: &Symbols,
    found: &BTreeMap<&str, Range<u64>>,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let step = progress.activity("准备共存数据");
    let constructor = instructions(image, &found[LOCKED])?;
    let objects = constructor
        .iter()
        .filter_map(|op| {
            let i = op.instruction();
            (i.code() == Code::MOV_RM64_GPR64 && i.register(1) == Some(R::RAX))
                .then_some(i.ip_relative_memory_address()?)
        })
        .filter(|&object| {
            [16, 24].into_iter().all(|offset| {
                constructor.iter().any(|op| {
                    let i = op.instruction();
                    i.code() == Code::MOV_RM64_IMM32
                        && i.ip_relative_memory_address() == Some(object + offset)
                        && i.immediate(1).is_some_and(|n| {
                            if offset == 16 {
                                n == LOCKED.len() as u64
                            } else {
                                n >= LOCKED.len() as u64
                            }
                        })
                })
            })
        })
        .collect::<Vec<_>>();
    let [locked] = objects[..] else {
        return Err("无法唯一定位锁定配置键对象".into());
    };
    step.finish(format!("{LOCKED}；RVA 0x{:08X}", locked - image.base(),));
    let imports = image.imports()?;
    let step = progress.activity("准备目录身份初始化");
    let mut edits = initialize(image, &found[INIT], symbols, locked, &imports)?;
    step.finish(format!(
        "{INIT}；RVA 0x{:08X}",
        found[INIT].start - image.base()
    ));
    let step = progress.activity("准备实例间唤起");
    edits.extend(forward(image, &found[OTHER], symbols, &imports)?);
    step.finish(format!(
        "{OTHER}；RVA 0x{:08X}",
        found[OTHER].start - image.base()
    ));
    Ok(edits)
}
