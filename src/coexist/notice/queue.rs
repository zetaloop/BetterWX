use super::*;
use crate::image::arm64::Op;
use crate::image::{ExceptionSite, arm64, x64};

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
            x64::decoder(image, &f)?
                .flatten()
                .filter_map(|inst| inst.ip_relative_memory_address())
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
    use niceasm::{
        x86,
        x86::{Bitness::Bits64, Block, Mnemonic, Record, Register as R},
    };
    use x64::Op;
    let b = x64::instructions(image, f)?;
    let bad = "系统通知提交的对象来源不匹配";
    let at = |s: usize| {
        unique(
            b.iter().enumerate().filter_map(|(i, v)| {
                ids[s]
                    .contains(&v.instruction().ip_relative_memory_address()?)
                    .then_some(i)
            }),
            "提交方法",
        )
    };
    let [make, center, submit] = [at(0)?, at(1)?, at(2)?];
    let class = |range: &[Record], r| {
        range
            .iter()
            .rev()
            .find_map(|op| {
                let inst = op.instruction();
                (inst.mnemonic() == Mnemonic::MOV && inst.register(0) == Some(r))
                    .then_some(inst.ip_relative_memory_address()?)
            })
            .ok_or(bad)
    };
    let request = class(&b[..make], R::RAX)?;
    let un = class(&b[make..center], R::RDI)?;
    let captured = |r| {
        b[..make]
            .iter()
            .find_map(|op| {
                let inst = op.instruction();
                let mem = op.memory()?;
                (inst.mnemonic() == Mnemonic::MOV
                    && inst.register(0) == Some(r)
                    && mem.base == R::RDI)
                    .then_some(mem.displacement)
            })
            .ok_or(bad)
    };
    let (id, content) = (captured(R::RDX)?, captured(R::RCX)?);
    let n = image.prologue(f)?;
    let head = image.data(f.start, n)?;
    if ![R::RBX, R::R14, R::R15].into_iter().all(|r| {
        b.iter()
            .take_while(|op| op.ip() < f.start + n as u64)
            .any(|op| {
                op.instruction().mnemonic() == Mnemonic::PUSH
                    && op.instruction().register(0) == Some(r)
            })
    }) {
        return Err(bad.into());
    }
    let ep = submit
        + b[submit..]
            .iter()
            .position(|op| {
                op.instruction().mnemonic() == Mnemonic::ADD
                    && op.instruction().register(0) == Some(R::RSP)
            })
            .ok_or(bad)?;
    let last = ep
        + b[ep..]
            .iter()
            .position(|op| !matches!(op.instruction().mnemonic(), Mnemonic::POP | Mnemonic::ADD))
            .ok_or(bad)?;
    if b[last].instruction().mnemonic() != Mnemonic::JMP {
        return Err(bad.into());
    }
    let mut c = Block::new(Bits64);
    x86!(c;
        mov rbx, rdi;
        mov r15, [rip + @{o.send}];
        mov rdi, [rbx + {content}];
        mov rsi, [rip + @{ids[3][0]}];
        call r15;
        test rax, rax;
        jz @tag;
        mov rdi, rax;
        lea rsi, [rip + @{o.metadata}];
        call @{lookup};
        @tag: xchg r14, rax;
        lea rsi, [rip + @{o.keys[0]}];
        mov rdi, [rsi + 8];
        call @{o.get};
        cmp rax, r14;
        jz @send;
        mov rdi, rax;
        mov rdx, r14;
        mov rsi, [rip + @{ids[4][0]}];
        call r15;
        test al, al;
        jz @done;
        @send: mov rdi, [rip + @{request}];
        mov rdx, [rbx + {id}];
        mov rcx, [rbx + {content}];
        xor r8d, r8d;
        mov rsi, [rip + @{ids[0][0]}];
        call r15;
        xchg rbx, rax;
        mov rdi, [rip + @{un}];
        mov rsi, [rip + @{ids[1][0]}];
        call r15;
        mov rdi, rax;
        mov rdx, rbx;
        xor ecx, ecx;
        mov rsi, [rip + @{ids[2][0]}];
        call r15;
        @done:;
    );
    for op in &b[ep..last] {
        c.push(op);
    }
    x86!(c; ret;);
    let mut code = head.to_vec();
    c.encode_into(f.start + n as u64, &mut code)?;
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
