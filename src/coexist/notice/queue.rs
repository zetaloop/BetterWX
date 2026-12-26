use super::*;
use crate::image::arm64::Op;
use crate::image::{ExceptionSite, arm64};

const MAKE: &str = "requestWithIdentifier:content:trigger:";
const CENTER: &str = "currentNotificationCenter";
const SUBMIT: &str = "addNotificationRequest:withCompletionHandler:";

pub(super) fn prepare(
    image: &Image<'_>,
    post: &Range<u64>,
    origin: &Origin,
    imports: &Symbols,
) -> Result<Vec<Edit>> {
    let chains = image.chained_pointers()?;
    let ids = [MAKE, CENTER, SUBMIT, "userInfo", "isEqual:"]
        .map(|s| objc::selectors(image, chains, s))
        .into_iter()
        .collect::<Result<Vec<_>>>()?;
    let arm = image.architecture() == object::Architecture::Aarch64;
    let (base, bytes) = image.section("__stubs")?;
    let lookup = objc::import(
        imports,
        &(base..base + bytes.len() as u64),
        "_CFDictionaryGetValue",
        true,
    )?;
    let mut candidates = Vec::new();
    for address in image.addresses(post)? {
        let Some(f) = image.function(address)?.filter(|f| f.start == address) else {
            continue;
        };
        let found = if arm {
            let b = arm64::instructions(image, &f)?;
            (0..b.len())
                .filter_map(|i| objc::arm_selector(image, &b, i, origin.send))
                .collect::<Vec<_>>()
        } else {
            image
                .instructions(&f)?
                .iter()
                .filter(|i| i.is_ip_rel_memory_operand())
                .map(|i| i.ip_rel_memory_address())
                .collect()
        };
        if ids[..3]
            .iter()
            .all(|ss| found.iter().any(|a| ss.contains(a)))
        {
            candidates.push(f);
        }
    }
    let f = unique(candidates.into_iter(), "系统通知提交回调")?;
    let code = if arm {
        arm_queue(image, &f, origin, &ids, lookup)?
    } else {
        x64_queue(image, &f, origin, &ids, lookup)?
    };
    let room = f.end - f.start;
    if code.len() as u64 > room {
        return Err(format!("通知提交需要 {} 字节，可用 {room}", code.len()).into());
    }
    let start = image.offset(f.start)?;
    let rows = image.exception_sites(f.start)?;
    let (first, last) = rows.first().zip(rows.last()).ok_or("通知提交缺少异常表")?;
    Ok(vec![
        Edit {
            range: start..start + code.len(),
            bytes: code,
        },
        ExceptionSite::table(f.start, first.record.start..last.record.end, [(f, 0, 0)])?,
    ])
}

fn x64_queue(
    image: &Image<'_>,
    f: &Range<u64>,
    o: &Origin,
    ids: &[Vec<u64>],
    lookup: u64,
) -> Result<Vec<u8>> {
    use iced_x86::{Code, Instruction, Mnemonic, Register, code_asm::*};
    let b = image.instructions(f)?;
    let bad = "系统通知提交的对象来源不匹配";
    let at = |s: usize| {
        unique(
            b.iter().enumerate().filter_map(|(i, v)| {
                (v.is_ip_rel_memory_operand() && ids[s].contains(&v.ip_rel_memory_address()))
                    .then_some(i)
            }),
            "提交方法",
        )
    };
    let [make, center, submit] = [at(0)?, at(1)?, at(2)?];
    let class = |range: &[Instruction], r| -> Result<u64> {
        Ok(range
            .iter()
            .rev()
            .find(|q| {
                q.mnemonic() == Mnemonic::Mov
                    && q.op0_register() == r
                    && q.is_ip_rel_memory_operand()
            })
            .ok_or(bad)?
            .ip_rel_memory_address())
    };
    let request = class(&b[..make], Register::RAX)?;
    let un = class(&b[make..center], Register::RDI)?;
    let captures = &b[..make];
    let captured = |r| -> Result<i64> {
        Ok(captures
            .iter()
            .find(|q| {
                q.mnemonic() == Mnemonic::Mov
                    && q.op0_register() == r
                    && q.memory_base() == Register::RDI
            })
            .ok_or(bad)?
            .memory_displacement64() as i64)
    };
    let (id, content) = (captured(Register::RDX)?, captured(Register::RCX)?);
    let n = image.prologue(f)?;
    let head = image.data(f.start, n)?;
    if ![Register::RBX, Register::R14, Register::R15]
        .into_iter()
        .all(|r| {
            b.iter()
                .take_while(|v| v.ip() < f.start + n as u64)
                .any(|v| v.mnemonic() == Mnemonic::Push && v.op0_register() == r)
        })
    {
        return Err(bad.into());
    }
    let ep = b[submit..]
        .iter()
        .position(|v| v.mnemonic() == Mnemonic::Add && v.op0_register() == Register::RSP)
        .map(|i| i + submit)
        .ok_or(bad)?;
    let last = b[ep..]
        .iter()
        .position(|v| v.mnemonic() != Mnemonic::Pop && v.mnemonic() != Mnemonic::Add)
        .map(|i| i + ep)
        .ok_or(bad)?;
    if b[last].mnemonic() != Mnemonic::Jmp {
        return Err(bad.into());
    }
    let mut c = CodeAssembler::new(64)?;
    let mut tag = c.create_label();
    let mut send = c.create_label();
    let mut done = c.create_label();
    let rip = super::super::relative;
    let load = |c: &mut CodeAssembler, r, p| -> Result<()> {
        c.add_instruction(Instruction::with2(Code::Mov_r64_rm64, r, rip(p))?)?;
        Ok(())
    };
    let msg = |c: &mut CodeAssembler, id: usize| -> Result<()> {
        load(c, Register::RSI, ids[id][0])?;
        c.call(r15)?;
        Ok(())
    };
    c.mov(rbx, rdi)?;
    load(&mut c, Register::R15, o.send)?;
    c.mov(rdi, qword_ptr(rbx + content))?;
    msg(&mut c, 3)?;
    c.test(rax, rax)?;
    c.jz(tag)?;
    c.mov(rdi, rax)?;
    c.add_instruction(Instruction::with2(
        Code::Lea_r64_m,
        Register::RSI,
        rip(o.metadata),
    )?)?;
    c.call(lookup)?;
    c.set_label(&mut tag)?;
    c.xchg(r14, rax)?;
    c.add_instruction(Instruction::with2(
        Code::Lea_r64_m,
        Register::RSI,
        rip(o.keys[0]),
    )?)?;
    c.mov(rdi, qword_ptr(rsi + 8))?;
    c.call(o.get)?;
    c.cmp(rax, r14)?;
    c.je(send)?;
    c.mov(rdi, rax)?;
    c.mov(rdx, r14)?;
    msg(&mut c, 4)?;
    c.test(al, al)?;
    c.je(done)?;
    c.set_label(&mut send)?;
    load(&mut c, Register::RDI, request)?;
    c.mov(rdx, qword_ptr(rbx + id))?;
    c.mov(rcx, qword_ptr(rbx + content))?;
    c.xor(r8d, r8d)?;
    msg(&mut c, 0)?;
    c.xchg(rbx, rax)?;
    load(&mut c, Register::RDI, un)?;
    msg(&mut c, 1)?;
    c.mov(rdi, rax)?;
    c.mov(rdx, rbx)?;
    c.xor(ecx, ecx)?;
    msg(&mut c, 2)?;
    c.set_label(&mut done)?;
    for op in &b[ep..last] {
        c.add_instruction(*op)?;
    }
    c.ret()?;
    let mut code = head.to_vec();
    code.extend(c.assemble(f.start + n as u64)?);
    Ok(code)
}

fn arm_queue(
    image: &Image<'_>,
    f: &Range<u64>,
    o: &Origin,
    ids: &[Vec<u64>],
    lookup: u64,
) -> Result<Vec<u8>> {
    use niceasm::{
        aarch64,
        aarch64::{Block, Mnemonic, Register},
    };
    let b = arm64::instructions(image, f)?;
    let bad = "系统通知提交的寄存器来源不匹配";
    let original = |s: usize| {
        unique(
            (0..b.len()).filter(|&i| {
                objc::arm_selector(image, &b, i, o.send).is_some_and(|p| ids[s].contains(&p))
            }),
            "通知提交调用",
        )
    };
    let sites = [original(0)?, original(1)?, original(2)?];
    let pair = b[..sites[0]]
        .iter()
        .find(|q| {
            q.mnemonic() == Mnemonic::LDP
                && q.reg(0) == Some(2)
                && q.reg(1) == Some(3)
                && q.memory().is_some_and(|m| m.base == 0)
        })
        .ok_or(bad)?;
    let id = pair.memory().ok_or(bad)?.offset;
    let pro = b
        .iter()
        .position(|q| q.mnemonic() == Mnemonic::ADD && q.reg(0) == Some(29))
        .ok_or(bad)?
        + 1;
    if !(19..=22).all(|r| {
        b[..pro]
            .iter()
            .any(|q| q.mnemonic() == Mnemonic::STP && (0..2).any(|i| q.reg(i) == Some(r)))
    }) {
        return Err(bad.into());
    }
    let ep = b[sites[2] + 1..]
        .iter()
        .position(|q| q.mnemonic() == Mnemonic::LDP)
        .ok_or(bad)?
        + sites[2]
        + 1;
    let last = b[ep..]
        .iter()
        .position(|q| q.mnemonic() != Mnemonic::LDP && q.mnemonic() != Mnemonic::ADD)
        .ok_or(bad)?
        + ep;
    if b[last].mnemonic() != Mnemonic::B {
        return Err(bad.into());
    }
    let mut targets = [o.send; 5];
    for (n, &i) in sites.iter().enumerate() {
        targets[n] = b[i].instruction().branch_target().ok_or(bad)?;
    }
    if let Ok((start, stubs)) = image.section("__objc_stubs") {
        for (i, stub) in stubs.as_chunks::<32>().0.iter().enumerate() {
            let pc = start + 32 * i as u64;
            let mut ops = aarch64::Decoder::new(stub, pc).records();
            let (Some(Ok(page)), Some(Ok(load))) = (ops.next(), ops.next()) else {
                continue;
            };
            if page.mnemonic() != Mnemonic::ADRP
                || page.register(0) != Some(Register::X1)
                || load.mnemonic() != Mnemonic::LDR
                || load.register(0) != Some(Register::X1)
            {
                continue;
            }
            let Some(address) = load
                .memory()
                .filter(|m| m.base == 1)
                .and_then(|m| page.label()?.checked_add_signed(m.offset))
            else {
                continue;
            };
            for s in [3, 4] {
                if ids[s].contains(&address) {
                    targets[s] = pc;
                }
            }
        }
    }
    let mut c = Block::new();
    let mut classes = [0; 2];
    for s in 0..2 {
        if targets[s] != o.send {
            continue;
        }
        let i = sites[s];
        let arg = arm64::argument(&b, i, 0)?;
        classes[s] = if b[arg].mnemonic() == Mnemonic::MOV {
            objc::arm_pointer(&b[..arg], b[arg].reg(1).ok_or(bad)?)
        } else {
            objc::arm_pointer(&b[..i], 0)
        }
        .ok_or(bad)?;
    }
    let page = ids[0][0] & !4095;
    let class_page = classes[0] & !4095;
    if targets[0] == o.send {
        aarch64!(c; adrp x21, @{page}; adrp x22, @{class_page};);
    }
    let msg = |c: &mut Block, s: usize| {
        let p = ids[s][0];
        let target = targets[s];
        if target == o.send {
            if s < 2 {
                let slot = classes[s];
                if targets[0] == o.send && slot & !4095 == class_page {
                    aarch64!(c; ldr x0, [x22, :lo12:@{slot}];);
                } else {
                    aarch64!(c; adrp x8, @{slot}; ldr x0, [x8, :lo12:@{slot}];);
                }
            }
            if targets[0] == o.send && p & !4095 == page {
                aarch64!(c; ldr x1, [x21, :lo12:@{p}];);
            } else {
                aarch64!(c; adrp x8, @{p}; ldr x1, [x8, :lo12:@{p}];);
            }
        }
        c.branch(Mnemonic::BL, target);
    };
    let submit = c.label();
    let done = c.label();
    let meta = o.metadata;
    let keys = o.keys[0];
    aarch64!(c; mov x19, x0; ldr x0, [x19, #{id + 8}];);
    msg(&mut c, 3);
    aarch64!(c;
        cbz x0, @tag;
        adrp x1, @{meta};
        add x1, x1, :lo12:@{meta};
        bl @{lookup};
        @tag: mov x20, x0;
        adrp x1, @{keys};
        add x1, x1, :lo12:@{keys};
        ldr x0, [x1, #8];
        bl @{o.get};
        cmp x0, x20;
        b.eq @{submit};
        mov x2, x20;
    );
    msg(&mut c, 4);
    aarch64!(c;
        cbz w0, @{done};
        @{submit}: ldp x2, x3, [x19, #{id}];
        mov x4, xzr;
    );
    msg(&mut c, 0);
    aarch64!(c; mov x19, x0;);
    msg(&mut c, 1);
    aarch64!(c; mov x2, x19; mov x3, xzr;);
    msg(&mut c, 2);
    c.place(done);
    for op in &b[ep..last] {
        c.push(op);
    }
    aarch64!(c; ret;);
    let mut code = image.data(f.start, pro * 4)?.to_vec();
    c.encode_into(b[pro].ip(), &mut code)?;
    Ok(code)
}
