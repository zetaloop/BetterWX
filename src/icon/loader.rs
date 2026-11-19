use std::{collections::BTreeMap, ops::Range};

use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use exarmo_aarch64::{BranchKind, Mnemonic as ArmMnemonic, Operand};
use iced_x86::{
    Code, Instruction, MemoryOperand, Mnemonic, Register,
    code_asm::{CodeAssembler, rax, rbx, rdi, rdx},
};
use object::Architecture;

use crate::{
    Result,
    feature::Edit,
    image::{Image, arm64},
    progress::Step,
};

const LOAD: &str = "nsImageFromQtResource:";

type Chains<'a> = Option<&'a BTreeMap<u64, u64>>;

fn resolved(chains: Chains<'_>, slot: u64, bytes: &[u8; 8]) -> Option<u64> {
    match chains {
        Some(table) => table.get(&slot).copied(),
        None => Some(u64::from_le_bytes(*bytes)),
    }
}

fn slots<'a>(
    chains: Chains<'a>,
    start: u64,
    bytes: &'a [u8],
) -> impl Iterator<Item = (u64, u64)> + 'a {
    bytes
        .as_chunks::<8>()
        .0
        .iter()
        .enumerate()
        .filter_map(move |(index, bytes)| {
            let slot = start + index as u64 * 8;
            Some((slot, resolved(chains, slot, bytes)?))
        })
}

fn method(image: &Image<'_>, chains: Chains<'_>) -> Result<Range<u64>> {
    let (start, classes) = image.section("__objc_classlist")?;
    let pointer = |address| -> Result<u64> {
        resolved(chains, address, image.data(address, 8)?.try_into()?)
            .ok_or_else(|| format!("找不到 Objective-C 指针 {address:#x}").into())
    };
    let class = b"StatusBarController\0";
    for (_, address) in slots(chains, start, classes) {
        let info = pointer(address + 32)? & !7;
        let name = pointer(info + 24)?;
        if image.data(name, class.len()).ok() != Some(class) {
            continue;
        }
        let methods = pointer(info + 32)?;
        let header = image.data(methods, 8)?;
        let flags = u32::from_le_bytes(header[..4].try_into()?);
        let count = u32::from_le_bytes(header[4..].try_into()?);
        let stride = u64::from(flags & 0xfffc);
        for i in 0..u64::from(count) {
            let entry = methods + 8 + i * stride;
            let (name, imp) = if flags >> 31 != 0 {
                let bytes = image.data(entry, 12)?;
                let relative = |at: usize| -> Result<u64> {
                    Ok((entry + at as u64)
                        .checked_add_signed(i64::from(i32::from_le_bytes(
                            bytes[at..at + 4].try_into()?,
                        )))
                        .ok_or("方法地址溢出")?)
                };
                let address = relative(0)?;
                (
                    if flags & 0x4000_0000 == 0 {
                        pointer(address)?
                    } else {
                        address
                    },
                    relative(8)?,
                )
            } else {
                (pointer(entry)?, pointer(entry + 16)?)
            };
            if image.data(name, LOAD.len() + 1).ok() == Some(b"nsImageFromQtResource:\0") {
                return image
                    .function(imp)?
                    .filter(|f| f.start == imp)
                    .ok_or_else(|| "找不到菜单栏图标读取函数".into());
            }
        }
    }
    Err("找不到菜单栏图标读取方法".into())
}

fn selectors(image: &Image<'_>, chains: Chains<'_>, name: &[u8]) -> Result<Vec<u64>> {
    let (start, entries) = image.section("__objc_selrefs")?;
    let (base, strings) = image.section("__objc_methname")?;
    let matches: Vec<_> = slots(chains, start, entries)
        .filter_map(|(slot, value)| {
            let off = usize::try_from(value.checked_sub(base)?).ok()?;
            strings.get(off..)?.starts_with(name).then_some(slot)
        })
        .collect();
    if matches.is_empty() {
        return Err(format!(
            "无法定位方法选择器 {}",
            String::from_utf8_lossy(&name[..name.len() - 1])
        )
        .into());
    }
    Ok(matches)
}

struct Native {
    append: u64,
    utf8: Vec<u64>,
    template: Vec<u64>,
    home: u64,
    retain: u64,
    send: u64,
}

impl Native {
    fn read(image: &Image<'_>, chains: Chains<'_>) -> Result<Self> {
        let imports = image.imports()?;
        let (start, bytes) = image.section("__stubs")?;
        let stubs = start..start + bytes.len() as u64;
        let import = |name: &str, stub: bool| -> Result<u64> {
            let mut sites = imports
                .get(name)
                .into_iter()
                .flatten()
                .copied()
                .filter(|a| stubs.contains(a) == stub);
            match (sites.next(), sites.next()) {
                (Some(a), None) => Ok(a),
                _ => Err(format!("无法唯一定位 {name}").into()),
            }
        };
        Ok(Self {
            append: selectors(image, chains, b"stringByAppendingPathComponent:\0")?[0],
            utf8: selectors(image, chains, b"UTF8String\0")?,
            template: selectors(image, chains, b"setTemplate:\0")?,
            home: import("_NSHomeDirectory", true)?,
            retain: import("_objc_retainAutoreleasedReturnValue", true)?,
            send: import(
                "_objc_msgSend",
                image.architecture() == Architecture::Aarch64,
            )?,
        })
    }
}

fn edit(image: &Image<'_>, address: u64, bytes: Vec<u8>) -> Result<Edit> {
    let offset = image.offset(address)?;
    Ok(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    })
}

// The original landing pad releases the retained NSString. The QByteArray is owned only after its constructor returns.
struct PathCode {
    start: u64,
    limit: u64,
    owned: u64,
    bytes: Vec<u8>,
    template: u64,
    mono: u8,
    color: u8,
}

pub(super) fn prepare(image: &Image<'_>, step: &Step) -> Result<(Vec<Edit>, [Edit; 2])> {
    let chains = image.chained_pointers()?;
    let f = method(image, chains)?;
    let api = Native::read(image, chains)?;
    let path = match image.architecture() {
        Architecture::X86_64 => x64(image, &f, &api)?,
        Architecture::Aarch64 => arm(image, &f, &api)?,
        _ => return Err("无法分析该架构的菜单栏图标".into()),
    };
    let end = path.start + path.bytes.len() as u64;
    if end > path.limit {
        return Err(format!(
            "图标路径需要 {} 字节，可用 {} 字节",
            path.bytes.len(),
            path.limit - path.start
        )
        .into());
    }
    let sites = image.exception_sites(f.start)?;
    let [initial, owner, rest @ ..] = sites.as_slice() else {
        return Err("找不到图标路径的异常清理范围".into());
    };
    if initial.range.start != f.start
        || initial.landing != 0
        || owner.landing == 0
        || rest.first().is_none_or(|s| s.range.start < end)
    {
        return Err("无法识别图标路径的异常清理".into());
    }
    let mut code = path.bytes;
    match image.architecture() {
        Architecture::X86_64 => code.resize((path.limit - path.start) as usize, 0x90),
        Architecture::Aarch64 => {
            while code.len() < (path.limit - path.start) as usize {
                code.extend(0xd503201fu32.to_le_bytes());
            }
        }
        _ => unreachable!(),
    }
    let edits = vec![
        edit(image, path.start, code)?,
        initial.edit(f.start, f.start..path.owned, 0)?,
        owner.edit(f.start, path.owned..end, owner.landing)?,
    ];
    if image.data(path.template, 1)? != [path.mono] {
        return Err("无法识别图标的模板参数".into());
    }
    step.record(format!(
        "StatusBarController::{LOAD}；RVA {:#x}",
        f.start - image.base()
    ));
    Ok((
        edits,
        [
            edit(image, path.template, vec![path.mono])?,
            edit(image, path.template, vec![path.color])?,
        ],
    ))
}

fn x64(image: &Image<'_>, f: &Range<u64>, api: &Native) -> Result<PathCode> {
    let b = image.instructions(f)?;
    let pos =
        |pred: &dyn Fn(&Instruction) -> bool| b.iter().position(pred).ok_or("找不到图标路径参数");
    let load = |i: &Instruction, selectors: &[u64]| {
        i.code() == Code::Mov_r64_rm64
            && i.op0_register() == Register::RSI
            && i.is_ip_rel_memory_operand()
            && selectors.contains(&i.ip_rel_memory_address())
    };
    let send = |i: &Instruction| {
        i.code() == Code::Call_rm64
            && i.is_ip_rel_memory_operand()
            && i.ip_rel_memory_address() == api.send
    };
    let start = b[pos(&|i| {
        i.mnemonic() == Mnemonic::Mov
            && i.op0_register() == Register::RDI
            && i.op1_register() == Register::RDX
    })?]
    .ip();
    let sel = pos(&|i| load(i, &api.utf8))?;
    let call = sel
        + b[sel..]
            .iter()
            .position(send)
            .ok_or("找不到 UTF8String 调用")?;
    let slot = b[sel..call]
        .iter()
        .find(|i| {
            i.code() == Code::Mov_rm64_r64
                && i.memory_base() == Register::RBP
                && i.op1_register() == Register::RAX
        })
        .ok_or("找不到图标路径所有者")?;
    let ctor = call
        + 1
        + b[call + 1..]
            .iter()
            .position(|i| i.code() == Code::Call_rel32_64)
            .ok_or("找不到图标路径字节串构造")?;
    let buffer = b[call + 1..ctor]
        .iter()
        .find(|i| {
            i.code() == Code::Lea_r64_m
                && i.op0_register() == Register::RDI
                && i.memory_base() == Register::RBP
        })
        .ok_or("找不到图标路径字节串")?;
    let limit = b[ctor + 1..]
        .iter()
        .find(|i| {
            i.code() == Code::Mov_r64_rm64
                && i.memory_base() == Register::RBP
                && i.memory_displacement64() == buffer.memory_displacement64()
        })
        .ok_or("找不到图标路径字节串读取")?
        .ip();
    let template = pos(&|i| load(i, &api.template))?;
    let setter = template
        + b[template..]
            .iter()
            .position(send)
            .ok_or("找不到图标模板调用")?;
    let arg = b[template..setter]
        .iter()
        .find(|i| {
            i.code() == Code::Mov_r32_imm32
                && i.op0_register() == Register::EDX
                && i.immediate32() == 1
        })
        .ok_or("找不到图标模板值")?;
    let relative = |addr| MemoryOperand::with_base_displ_size(Register::RIP, addr as i64, 4);
    let mut code = CodeAssembler::new(64)?;
    code.mov(rbx, rdx)?;
    code.call(api.home)?;
    code.mov(rdi, rax)?;
    code.mov(rdx, rbx)?;
    code.add_instruction(Instruction::with2(
        Code::Mov_r64_rm64,
        Register::RSI,
        relative(api.append),
    )?)?;
    code.add_instruction(Instruction::with1(Code::Call_rm64, relative(api.send))?)?;
    code.mov(rdi, rax)?;
    code.call(api.retain)?;
    code.add_instruction(*slot)?;
    let owned = start + code.assemble(start)?.len() as u64;
    code.mov(rdi, rax)?;
    code.add_instruction(b[sel])?;
    for i in &b[call..=ctor] {
        code.add_instruction(*i)?;
    }
    Ok(PathCode {
        start,
        limit,
        owned,
        bytes: code.assemble(start)?,
        template: arg.next_ip() - 4,
        mono: 1,
        color: 0,
    })
}

fn arm(image: &Image<'_>, f: &Range<u64>, api: &Native) -> Result<PathCode> {
    use arm64::{Assembler, Op};
    let b = arm64::instructions(image, f)?;
    let target = |op: &Op| op.branch().target;
    let reg = |op: &Op, n| op.register(n).map(|r| r.num());
    let lookup = |before: &[Op]| -> Option<u64> {
        let ldr = before
            .iter()
            .rposition(|op| op.mnemonic() == ArmMnemonic::Ldr && reg(op, 0) == Some(1))?;
        let slot = before[ldr].memory()?;
        let page = before[..ldr].iter().rfind(|op| op.writes(slot.base))?;
        if page.mnemonic() != ArmMnemonic::Adrp {
            return None;
        }
        page.instruction.operands().iter().find_map(|operand| {
            if let Operand::Label { offset, pc } = operand {
                pc.target(page.address, *offset, 64)
                    .checked_add_signed(slot.offset)
            } else {
                None
            }
        })
    };
    let message = |i: usize, selectors: &[u64]| -> bool {
        let Some(t) = target(&b[i]) else {
            return false;
        };
        if t == api.send {
            return lookup(&b[..i]).is_some_and(|slot| selectors.contains(&slot));
        }
        let Ok((base, stubs)) = image.section("__objc_stubs") else {
            return false;
        };
        (base..base + stubs.len() as u64).contains(&t)
            && arm64::instructions(image, &(t..t + 8))
                .is_ok_and(|ops| lookup(&ops).is_some_and(|slot| selectors.contains(&slot)))
    };
    let send = |sel| {
        b.iter()
            .enumerate()
            .position(|(i, op)| op.branch().kind == BranchKind::DirectCall && message(i, sel))
            .ok_or("找不到菜单栏图标的方法调用")
    };
    let utf = send(&api.utf8)?;
    let setter = send(&api.template)?;
    let arg = arm64::argument(&b, setter, 2)?;
    if arm64::value(&b, setter, 2) != Some(1) || b[arg].word != 0x52800022 {
        return Err("无法识别模板显示参数".into());
    }
    let start = b[..utf]
        .iter()
        .find(|op| {
            op.mnemonic() == ArmMnemonic::Mov && reg(op, 0) == Some(19) && reg(op, 1) == Some(2)
        })
        .ok_or("找不到图标路径输入")?
        .address;
    let ctor = utf
        + 1
        + b[utf + 1..]
            .iter()
            .position(|op| op.branch().kind == BranchKind::DirectCall)
            .ok_or("找不到图标路径字节串构造")?;
    let slot = arm64::pointer(&b, ctor, 0)?;
    let limit = b[ctor + 1..]
        .iter()
        .find(|op| {
            matches!(op.mnemonic(), ArmMnemonic::Ldr | ArmMnemonic::Ldur)
                && op.memory() == Some(slot)
        })
        .ok_or("找不到图标路径字节串读取")?
        .address;
    let mut code = Assembler::new(start as usize);
    let selector = |code: &mut Assembler, addr: u64| {
        dynasm!(code; .arch aarch64; adrp x8, extern (addr & !4095) as usize; ldr x1,[x8,(addr & 4095) as u32]);
    };
    dynasm!(code; .arch aarch64; mov x19,x2; bl extern api.home as usize; mov x2,x19);
    selector(&mut code, api.append);
    dynasm!(code; .arch aarch64; bl extern api.send as usize; bl extern api.retain as usize; mov x19,x0);
    let owned = start + code.offset().0 as u64;
    let utf_target = target(&b[utf]).ok_or("找不到 UTF8String 入口")?;
    if utf_target == api.send {
        selector(
            &mut code,
            lookup(&b[..utf]).ok_or("找不到 UTF8String 的选择器")?,
        );
    }
    dynasm!(code; .arch aarch64; bl extern utf_target as usize);
    for op in &b[utf + 1..ctor] {
        code.push_u32(op.word);
    }
    let ctor = target(&b[ctor]).ok_or("找不到图标路径字节串构造")?;
    dynasm!(code; .arch aarch64; bl extern ctor as usize);
    Ok(PathCode {
        start,
        limit,
        owned,
        bytes: code.finalize()?,
        template: b[arg].address,
        mono: 0x22,
        color: 0x02,
    })
}
