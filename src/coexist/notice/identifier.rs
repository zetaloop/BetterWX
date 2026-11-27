use super::*;
use crate::image::{ExceptionSite, arm64};

pub(super) const DELIVERED: &str = "removeDeliveredNotificationsInBackgroundThread:";
pub(super) const PENDING: &str = "removePendingNotificationsInBackgroundThread:";

struct Api {
    slot: u64,
    format: u64,
    append: u64,
    send: u64,
    remove: [Vec<u64>; 2],
    retain: u64,
    release: u64,
    autorelease: u64,
    length: u64,
    array: u64,
    callbacks: u64,
}

// Direct calls with a nil receiver return the retained identifier; Objective-C callers remove it.
pub(super) fn prepare(
    image: &Image<'_>,
    post: &Range<u64>,
    o: &Origin,
    imports: &Symbols,
    slot: u64,
) -> Result<(publish::Fields, i64, Vec<Edit>)> {
    let chains = image.chained_pointers()?;
    let remove = o.identifier.clone();
    let (start, bytes) = image.section("__stubs")?;
    let stubs = start..start + bytes.len() as u64;
    let arm = image.architecture() == object::Architecture::Aarch64;
    let target = |s| objc::import(imports, &stubs, s, true);
    let api = Api {
        slot,
        format: objc::string(image, chains, c"%@:%d")?,
        append: objc::selectors(image, chains, "stringByAppendingFormat:")?[0],
        send: o.send,
        remove: [
            objc::selectors(image, chains, DELIVERED)?,
            objc::selectors(image, chains, PENDING)?,
        ],
        retain: objc::import(imports, &stubs, "_objc_retain", arm)?,
        release: objc::import(imports, &stubs, "_objc_release", arm)?,
        autorelease: target("_objc_autorelease")?,
        length: target("_CFStringGetLength")?,
        array: target("_CFArrayCreate")?,
        callbacks: objc::import(imports, &stubs, "_kCFTypeArrayCallBacks", false)?,
    };
    let (area, site, empty, call, mut body, saved) = if arm {
        arm_code(image, post, &remove, &api)?
    } else {
        x64_code(image, post, &remove, &api)?
    };
    let (base, strings) = image.section("__cfstring")?;
    if !(base..base + strings.len() as u64).contains(&empty) || image.data(empty + 24, 8)? != [0; 8]
    {
        return Err("找不到通知编号的原生空字符串".into());
    }
    let clean = image.exception_sites(remove.start)?;
    let mut edits = Vec::new();
    let n = (remove.end - remove.start) as usize;
    if body.len() > n {
        return Err(format!("通知编号需要 {} 字节，可用 {n}", body.len()).into());
    }
    if arm {
        while body.len() < n {
            body.extend(0xd503201fu32.to_le_bytes());
        }
    } else {
        body.resize(n, 0x90);
    }
    let off = image.offset(remove.start)?;
    edits.push(Edit {
        range: off..off + n,
        bytes: body,
    });
    let (first, last) = clean
        .first()
        .zip(clean.last())
        .ok_or("缺少按编号移除通知的异常表")?;
    edits.push(ExceptionSite::table(
        remove.start,
        first.record.start..last.record.end,
        [(remove, 0, 0)],
    )?);
    Ok((
        publish::Fields {
            area,
            construct: site,
            code: call,
        },
        saved,
        edits,
    ))
}

type Encoding = (Range<u64>, u64, u64, Vec<u8>, Vec<u8>, i64);

fn x64_code(
    image: &Image<'_>,
    post: &Range<u64>,
    remove: &Range<u64>,
    api: &Api,
) -> Result<Encoding> {
    use iced_x86::{Code, Instruction, Mnemonic, OpKind, Register::*, code_asm::*};
    let bad = "通知编号的对象或栈布局不匹配";
    let p = image.instructions(post)?;
    let length = objc::selectors(image, image.chained_pointers()?, "length")?;
    let pos = p
        .iter()
        .position(|q| q.is_ip_rel_memory_operand() && length.contains(&q.ip_rel_memory_address()))
        .ok_or(bad)?;
    let site = pos
        + p[pos..]
            .iter()
            .position(|q| q.mnemonic() == Mnemonic::Call)
            .ok_or(bad)?;
    let test = site + 2;
    if p[pos - 1].op0_register() != R12
        || p[pos - 1].op1_register() != RAX
        || p[site + 1].op0_register() != RCX
        || p[site + 1].op1_register() != R12
        || p[test].mnemonic() != Mnemonic::Test
        || p[test + 1].mnemonic() != Mnemonic::Jne
    {
        return Err(bad.into());
    }
    let join = p
        .binary_search_by_key(&p[test + 1].near_branch_target(), Instruction::ip)
        .map_err(|_| bad)?;
    let save = p[join];
    let empty = p[join - 1];
    if save.mnemonic() != Mnemonic::Mov
        || save.memory_base() != RBP
        || save.op1_register() != RCX
        || empty.mnemonic() != Mnemonic::Lea
        || !empty.is_ip_rel_memory_operand()
        || empty.op0_register() != RCX
        || !p[test + 2..join].iter().any(|q| {
            q.mnemonic() == Mnemonic::Call
                && q.is_ip_rel_memory_operand()
                && q.ip_rel_memory_address() == api.release
        })
    {
        return Err(bad.into());
    }
    let empty = empty.ip_rel_memory_address();
    let area = p[pos].ip()..save.next_ip();
    if p.iter().any(|q| {
        !area.contains(&q.ip())
            && (q.is_jcc_short_or_near() || q.is_jmp_short_or_near())
            && (area.start + 1..area.end).contains(&q.near_branch_target())
    }) {
        return Err(bad.into());
    }
    let mut c = CodeAssembler::new(64)?;
    for q in &p[pos + 1..site] {
        if q.mnemonic() != Mnemonic::Mov {
            return Err(bad.into());
        }
        if q.op0_kind() == OpKind::Memory && q.memory_base() == RBP {
            c.add_instruction(*q)?;
        } else if !(q.op0_register() == RDI && q.op1_register() == RAX) {
            return Err(bad.into());
        }
    }
    c.mov(rdx, r12)?;
    c.xor(edi, edi)?;
    c.call(remove.start)?;
    c.mov(qword_ptr(rbp + save.memory_displacement64() as i64), rax)?;
    c.mov(rdi, r12)?;
    let rip = super::super::relative;
    c.add_instruction(Instruction::with1(Code::Call_rm64, rip(api.release))?)?;
    let call = c.assemble(area.start)?;

    let b = image.instructions(remove)?;
    let reg = b
        .iter()
        .position(|q| {
            q.mnemonic() == Mnemonic::Mov && q.op0_register() == RDI && q.op1_register() == RDX
        })
        .ok_or(bad)?;
    let guard = b[..reg]
        .iter()
        .find(|q| q.op0_register() == RAX && q.is_ip_rel_memory_operand())
        .ok_or(bad)?
        .ip_rel_memory_address();
    if !b[..reg]
        .iter()
        .any(|q| q.op0_register() == R14 && q.op1_register() == RDI)
        || !b[..reg]
            .iter()
            .any(|q| q.mnemonic() == Mnemonic::Push && q.op0_register() == R15)
    {
        return Err(bad.into());
    }
    let g = b
        .iter()
        .rposition(|q| q.is_ip_rel_memory_operand() && q.ip_rel_memory_address() == guard)
        .ok_or(bad)?;
    if b[g + 2].mnemonic() != Mnemonic::Cmp
        || b[g + 2].memory_base() != RBP
        || b[g + 3].mnemonic() != Mnemonic::Jne
    {
        return Err(bad.into());
    }
    let ret = b[g + 4..]
        .iter()
        .position(|q| q.mnemonic() == Mnemonic::Ret)
        .ok_or(bad)?
        + g
        + 4;
    if !b[ret + 1].is_call_near()
        || !api.remove.iter().all(|sel| {
            b.iter()
                .any(|q| q.is_ip_rel_memory_operand() && sel.contains(&q.ip_rel_memory_address()))
        })
    {
        return Err(bad.into());
    }
    let mut c = CodeAssembler::new(64)?;
    let (mut make, mut publish, mut done, mut fail) = (
        c.create_label(),
        c.create_label(),
        c.create_label(),
        c.create_label(),
    );
    let load = |c: &mut CodeAssembler, r, a| {
        c.add_instruction(Instruction::with2(Code::Mov_r64_rm64, r, rip(a))?)
    };
    let addr = |c: &mut CodeAssembler, r, a| {
        c.add_instruction(Instruction::with2(Code::Lea_r64_m, r, rip(a))?)
    };
    c.mov(rbx, rdx)?;
    load(&mut c, R15, api.send)?;
    c.test(r14, r14)?;
    c.jz(make)?;
    c.test(rbx, rbx)?;
    c.jz(done)?;
    c.mov(rdi, rbx)?;
    c.call(api.length)?;
    c.test(rax, rax)?;
    c.jz(done)?;
    c.set_label(&mut make)?;
    addr(&mut c, RDI, empty)?;
    c.test(rbx, rbx)?;
    c.cmovz(rbx, rdi)?;
    c.mov(rcx, rbx)?;
    load(&mut c, RAX, api.slot)?;
    c.movzx(r8d, byte_ptr(rax))?;
    addr(&mut c, RDX, api.format)?;
    load(&mut c, RSI, api.append)?;
    c.xor(eax, eax)?;
    c.call(r15)?;
    c.test(r14, r14)?;
    c.jz(publish)?;
    c.test(rax, rax)?;
    c.jz(done)?;
    c.mov(qword_ptr(rsp), rax)?;
    c.xor(edi, edi)?;
    c.mov(rsi, rsp)?;
    c.mov(edx, 1)?;
    load(&mut c, RCX, api.callbacks)?;
    c.call(api.array)?;
    c.mov(rdi, rax)?;
    c.call(api.autorelease)?;
    c.mov(rbx, rax)?;
    c.test(rbx, rbx)?;
    c.jz(done)?;
    for s in &api.remove {
        c.mov(rdi, r14)?;
        c.mov(rdx, rbx)?;
        load(&mut c, RSI, s[0])?;
        c.call(r15)?;
    }
    c.jmp(done)?;
    c.set_label(&mut publish)?;
    c.mov(rdi, rax)?;
    c.add_instruction(Instruction::with1(Code::Call_rm64, rip(api.retain))?)?;
    c.set_label(&mut done)?;
    load(&mut c, RCX, guard)?;
    c.mov(rcx, qword_ptr(rcx))?;
    c.cmp(
        rcx,
        qword_ptr(rbp + b[g + 2].memory_displacement64() as i64),
    )?;
    c.jne(fail)?;
    for q in &b[g + 4..=ret] {
        c.add_instruction(*q)?;
    }
    c.set_label(&mut fail)?;
    c.call(b[ret + 1].near_branch_target())?;
    let mut body = image
        .data(remove.start, (b[reg].ip() - remove.start) as usize)?
        .to_vec();
    body.extend(c.assemble(b[reg].ip())?);
    Ok((
        area,
        p[site].ip(),
        empty,
        call,
        body,
        save.memory_displacement64() as i64,
    ))
}

fn arm_code(
    image: &Image<'_>,
    post: &Range<u64>,
    remove: &Range<u64>,
    api: &Api,
) -> Result<Encoding> {
    use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
    use exarmo_aarch64::{Mnemonic, Operand};
    let bad = "通知编号的原生分派不匹配";
    let p = arm64::instructions(image, post)?;
    let retained = p
        .windows(2)
        .position(|w| w.iter().all(|q| q.branch().target == Some(api.retain)))
        .ok_or(bad)?;
    let length = objc::selectors(image, image.chained_pointers()?, "length")?;
    let i = (retained + 2..p.len())
        .find(|&i| objc::arm_selector(image, &p, i, api.send).is_some_and(|a| length.contains(&a)))
        .ok_or(bad)?;
    if p[retained - 1].word != 0xaa1603e0
        || p[i + 1].word != 0xaa1603f7
        || p[i + 2].mnemonic() != Mnemonic::Cbnz
    {
        return Err(bad.into());
    }
    let end = p[i + 2].branch().target.ok_or(bad)?;
    let j = p
        .binary_search_by_key(&end, |q| q.address)
        .map_err(|_| bad)?;
    if p[j - 4].word != 0xaa1603e0
        || p[j - 3].branch().target != Some(api.release)
        || p[j - 2].mnemonic() != Mnemonic::Adrp
        || p[j - 1].word & 0xffc003ff != 0x910002f7
    {
        return Err(bad.into());
    }
    let page = p[j - 2]
        .instruction
        .operands()
        .iter()
        .find_map(|op| {
            if let Operand::Label { offset, pc } = op {
                Some(pc.target(p[j - 2].address, *offset, 64))
            } else {
                None
            }
        })
        .ok_or(bad)?;
    let empty = page + u64::from((p[j - 1].word >> 10) & 4095);
    let area = p[retained + 2].address..end;
    if p.iter().any(|q| {
        !area.contains(&q.address)
            && q.branch()
                .target
                .is_some_and(|a| (area.start + 1..area.end).contains(&a))
    }) {
        return Err(bad.into());
    }
    let mut c = arm64::Assembler::new(area.start as usize);
    dynasm!(c;.arch aarch64;mov x2,x22;mov x0,xzr;bl extern remove.start as usize;mov x23,x0;mov x0,x22;bl extern api.release as usize);
    let call = c.finalize()?;
    let b = arm64::instructions(image, remove)?;
    let reg = b
        .iter()
        .position(|q| q.branch().target == Some(api.retain))
        .ok_or(bad)?;
    if b[reg - 1].word != 0xaa0203e0
        || ![0xaa0203f3, 0xaa0003f4]
            .into_iter()
            .all(|w| b[..reg - 1].iter().any(|q| q.word == w))
    {
        return Err(bad.into());
    }
    let ret = b
        .iter()
        .position(|q| q.mnemonic() == Mnemonic::Ret)
        .ok_or(bad)?;
    let end = b[..ret]
        .iter()
        .rposition(|q| q.branch().target == Some(api.release))
        .ok_or(bad)?
        + 1;
    if b[end].mnemonic() != Mnemonic::Ldr
        || b[end]
            .memory()
            .is_none_or(|s| s.base != 31 || s.offset < 16)
    {
        return Err(bad.into());
    }
    let origin = b[reg - 1].address;
    let mut c = arm64::Assembler::new(origin as usize);
    let slot = api.slot;
    let fmt = api.format;
    let append = api.append;
    let array = api.callbacks;
    dynasm!(c;.arch aarch64;cbz x20,>make;cbz x19,>done;mov x0,x19;bl extern api.length as usize;cbz x0,>done
        ;make:;adrp x0,extern (empty&!4095) as usize;add x0,x0,(empty&4095) as u32;cmp x19,0;csel x19,x0,x19,eq
        ;adrp x8,extern (slot&!4095) as usize;ldr x8,[x8,(slot&4095) as u32];ldrb w8,[x8];stp x19,x8,[sp]
        ;adrp x2,extern (fmt&!4095) as usize;add x2,x2,(fmt&4095) as u32
        ;adrp x8,extern (append&!4095) as usize;ldr x1,[x8,(append&4095) as u32];bl extern api.send as usize
        ;cbz x20,>publish;cbz x0,>done;str x0,[sp];mov x0,xzr;mov x1,sp;mov w2,1
        ;adrp x8,extern (array&!4095) as usize;ldr x3,[x8,(array&4095) as u32];bl extern api.array as usize
        ;bl extern api.autorelease as usize;cbz x0,>done;mov x19,x0);
    for sels in &api.remove {
        let j = unique(
            (0..b.len()).filter(|&j| {
                objc::arm_selector(image, &b, j, api.send).is_some_and(|a| sels.contains(&a))
            }),
            "通知移除调用",
        )?;
        let target = b[j].branch().target.ok_or(bad)?;
        let s = sels[0];
        dynasm!(c;.arch aarch64;mov x0,x20;mov x2,x19);
        if target == api.send {
            dynasm!(c;.arch aarch64;adrp x8,extern (s&!4095) as usize;ldr x1,[x8,(s&4095) as u32]);
        }
        dynasm!(c;.arch aarch64;bl extern target as usize);
    }
    dynasm!(c;.arch aarch64;b >done;publish:;bl extern api.retain as usize;done:);
    for q in &b[end..=ret] {
        if q.mnemonic() == Mnemonic::Adrp {
            let page = q
                .instruction
                .operands()
                .iter()
                .find_map(|o| match o {
                    Operand::Label { offset, pc } => Some(pc.target(q.address, *offset, 64)),
                    _ => None,
                })
                .ok_or(bad)?;
            if q.register(0).is_none_or(|r| r.num() != 9) {
                return Err(bad.into());
            }
            dynasm!(c;.arch aarch64;adrp x9,extern page as usize);
        } else if q.word & 0xff00_001f == 0x5400_0001 {
            dynasm!(c;.arch aarch64;b.ne >fail);
        } else {
            c.push_u32(q.word);
        }
    }
    let fail = b[ret + 1].branch().target.ok_or(bad)?;
    dynasm!(c;.arch aarch64;fail:;bl extern fail as usize);
    let mut body = image
        .data(remove.start, (origin - remove.start) as usize)?
        .to_vec();
    body.extend(c.finalize()?);
    Ok((area, p[i].address, empty, call, body, 0))
}
