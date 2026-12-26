use super::*;
use crate::image::{
    strings,
    x64::{self, Op},
};
use niceasm::{
    x86,
    x86::{Bitness::Bits64, Block, Mnemonic as M, Record, Register as R},
};

pub(super) fn summary(image: &Image<'_>, f: &Range<u64>) -> Result<bool> {
    let decoder = x64::decoder(image, f)?;
    let mut prev = None;
    let mut kind = None;
    for op in decoder.records().map_while(|op| op.ok()) {
        if op.instruction().mnemonic() == M::CMP
            && let Some(t) = prev
        {
            match op.instruction().immediate(1) {
                Some(1) => kind = Some(t),
                Some(49) => return Ok(kind == Some(t)),
                _ => {}
            }
        }
        prev = op.call_target();
    }
    Ok(false)
}

pub(super) fn variadic(image: &Image<'_>, f: &Range<u64>, inner: u64) -> bool {
    let Ok(body) = x64::instructions(image, f) else {
        return false;
    };
    let arg = if image.format() == BinaryFormat::Pe {
        R::R8
    } else {
        R::RDX
    };
    x64::calls(&body).any(|(i, target)| {
        target == inner
            && x64::argument(&body, i, arg).is_ok_and(|op| {
                op.instruction().mnemonic() == M::LEA
                    && op
                        .memory()
                        .is_some_and(|m| m.base == R::RSP || m.base == R::RBP)
            })
    })
}

pub(super) fn header(image: &Image<'_>, f: &Range<u64>) -> Result<Option<Header>> {
    let mac = image.format() == BinaryFormat::MachO;
    let message = if mac { R::R14 } else { R::RSI };
    let input = if mac { R::RSI } else { R::RDX };
    let decoder = x64::decoder(image, f)?;
    let mut b = Vec::new();
    for op in decoder.records().map_while(|op| op.ok()) {
        let dispatch =
            op.instruction().mnemonic() == M::JMP && op.instruction().register(0) == Some(R::RAX);
        b.push(op);
        if dispatch {
            break;
        }
    }
    if !b.iter().any(|op| {
        op.instruction().mnemonic() == M::MOV
            && op
                .instruction()
                .operands()
                .eq([message.into(), input.into()])
    }) {
        return Ok(None);
    }
    let Some(index) = b.windows(3).rposition(|w| {
        w[0].instruction().mnemonic() == M::MOV
            && w[0]
                .memory()
                .is_some_and(|m| m.base == message && m.displacement == 8 && m.size == 4)
            && w[1].instruction().mnemonic() == M::LEA
            && w[1].memory().is_some_and(|m| m.displacement == -1)
            && w[2].instruction().mnemonic() == M::CMP
            && w[2].instruction().immediate(1) == Some(38)
    }) else {
        return Ok(None);
    };
    let dest = if mac { R::RDI } else { R::RBX };
    let Some((i, format, output)) = x64::calls(&b[..index]).find_map(|(i, target)| {
        let op = x64::argument(&b, i, dest).ok()?;
        (op.instruction().mnemonic() == M::LEA
            && op.memory()?.base == R::RBP
            && x64::argument(&b, i, input).ok()?.instruction().register(1) == Some(R::RAX)
            && b[..i]
                .iter()
                .rev()
                .take_while(|o| !o.instruction().flow().is_call())
                .any(|o| o.memory().is_some_and(|m| m.base == R::RSP && m.size == 4)))
        .then_some((i, target, op))
    }) else {
        return Ok(None);
    };
    let end = if mac {
        let Some(free) = b[i + 1..index].windows(2).find(|w| {
            w[0].instruction().mnemonic() == M::AND
                && w[0].instruction().immediate(1) == Some(u64::MAX - 1)
                && w[1].call_target().is_some()
        }) else {
            return Ok(None);
        };
        free[1].end()
    } else {
        b[index].ip()
    };
    Ok(Some(Header {
        area: output.ip()..end,
        call: b[i].ip(),
        format,
        temporary: output.memory().unwrap().displacement,
    }))
}

pub(super) struct Source {
    node: R,
    field: i64,
}

fn patch(image: &Image<'_>, range: Range<u64>, bytes: Vec<u8>) -> Result<Edit> {
    if range.start + bytes.len() as u64 > range.end {
        return Err("复制消息查找空间不足".into());
    }
    let offset = image.offset(range.start)?;
    Ok(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    })
}

pub(super) fn source(
    image: &Image<'_>,
    task: &Range<u64>,
    site: u64,
) -> Result<(Source, Vec<Edit>)> {
    let b = x64::instructions(image, task)?;
    let i = b
        .binary_search_by_key(&site, |op| op.ip())
        .map_err(|_| "找不到复制调用")?;
    let mac = image.format() == BinaryFormat::MachO;
    let arg = if mac { R::RDI } else { R::RCX };
    let (before, rest) = b.split_at(i);
    let (check, _) = x64::calls(rest)
        .nth(if mac { 2 } else { 1 })
        .ok_or("找不到复制资源检查")?;
    let [prefix @ .., load, test, skip] = &rest[..check] else {
        return Err("找不到原消息检查".into());
    };
    let field = load.memory().ok_or("找不到原消息指针")?;
    let node = field.base;
    let done = skip
        .instruction()
        .near_branch_target()
        .ok_or("找不到复制资源出口")?;
    if load.instruction().mnemonic() != M::MOV
        || load.instruction().register(0) != Some(arg)
        || field.size != 8
        || field.index != R::INVALID
        || test.instruction().mnemonic() != M::TEST
        || !test.instruction().operands().eq([arg.into(); 2])
        || skip.instruction().mnemonic() != M::JZ
        || !rest[check + 1..]
            .iter()
            .take_while(|o| !o.instruction().flow().is_call())
            .any(|op| op.instruction() == load.instruction())
    {
        return Err("无法确认复制资源的原消息".into());
    }
    let mut c = Block::new(Bits64);
    let missing = c.label();
    let ready = c.label();
    let mut edits = Vec::new();
    let key_check = |op: &Record| {
        op.instruction().mnemonic() == M::CMP
            && op
                .memory()
                .is_some_and(|m| m.base == node && m.displacement + 8 == field.displacement)
    };
    if mac {
        let [.., record, output] = before else {
            return Err("缺少复制参数".into());
        };
        let [_, test, short, _, _, _, free, tail @ ..] = prefix else {
            return Err("找不到复制结果的字符串清理".into());
        };
        let (transfer, lookup) = tail.split_at_checked(4).ok_or("缺少复制结果转移")?;
        if !matches!(node, R::R13 | R::R15)
            || record.instruction().register(0) != Some(R::RSI)
            || output.instruction().register(0) != Some(R::RDI)
            || test.instruction().mnemonic() != M::TEST
            || short.instruction().near_branch_target() != Some(transfer[0].ip())
            || free.call_target().is_none()
            || !lookup
                .first()
                .is_some_and(|op| op.instruction().register(0) == Some(node))
            || !lookup.iter().any(key_check)
            || !before
                .iter()
                .rev()
                .take_while(|op| !op.instruction().flow().is_jump())
                .any(|op| {
                    op.instruction().mnemonic() == M::MOVDQA
                        && op.memory().is_some_and(|m| {
                            test.memory().is_some_and(|s| {
                                s.base == m.base && s.displacement == m.displacement
                            })
                        })
                })
        {
            return Err("无法确认复制消息查找".into());
        }
        // The destination is still the empty string constructed immediately before the call.
        for op in transfer {
            c.push(op);
        }
        x86!(c; test {node},{node}; jz @{done}; jmp @{load.ip()}; @{missing}: xor {node},{node}; @{ready}:;);
        c.push(record).jmp(output.ip());
        let begin = c.here();
        let labels = c.map_entries(lookup);
        for (j, op) in lookup.iter().enumerate() {
            c.place(labels.label(j));
            let inst = op.instruction();
            if inst.near_branch_target() == Some(done) {
                c.branch(inst.mnemonic(), missing);
            } else if inst.mnemonic() != M::NOP {
                x64::emit(&mut c, &labels, op);
            }
        }
        c.jmp(ready);
        let start = test.ip();
        let (bytes, layout) = c.encode(start)?;
        let mut enter = Block::new(Bits64);
        enter.jmp(layout.label_ip(begin).ok_or("找不到消息查找入口")?);
        edits.push(patch(
            image,
            record.ip()..output.ip(),
            enter.encode(record.ip())?.0,
        )?);
        edits.push(patch(image, start..load.ip(), bytes)?);
    } else {
        let end = prefix
            .binary_search_by_key(&done, |op| op.ip())
            .map_err(|_| "找不到资源检查出口")?;
        let [.., record, _, _, fill, store, _, _, _, clear, _, output] = before else {
            return Err("缺少复制结果初始化".into());
        };
        let init = &before[before.len() - 6..before.len() - 1];
        let [.., sentinel, empty, key, miss] = prefix else {
            return Err("找不到消息编号比较".into());
        };
        let (result, tree) = prefix[..end]
            .split_at_checked(6)
            .ok_or("缺少复制结果转移")?;
        let [lookup @ .., zero, _, branch] = tree else {
            return Err("缺少复制消息索引".into());
        };
        if node != R::R14
            || fill.instruction().mnemonic() != M::MOV
            || fill.instruction().immediate(1).is_none()
            || store.memory().is_none()
            || store.memory().map(|m| m.displacement) != clear.memory().map(|m| m.displacement)
            || output.instruction().mnemonic() != M::LEA
            || output.instruction().register(0) != Some(arg)
            || record.instruction().register(0) != Some(R::RDX)
            || record.memory().is_none()
            || lookup.first().and_then(Op::memory) != record.memory()
            || zero.instruction().mnemonic() != M::XOR
            || branch.instruction().near_branch_target() != Some(sentinel.ip())
            || sentinel.instruction().register(0) != Some(node)
            || empty.instruction().near_branch_target() != Some(done)
            || !key_check(key)
            || miss.instruction().near_branch_target() != Some(done)
        {
            return Err("无法确认复制消息索引".into());
        }
        let start = fill.ip();
        let states = image.exception_states(task.start)?;
        if states
            .iter()
            .any(|s| site < s.instruction && s.instruction < done)
        {
            return Err("复制消息清理状态不匹配".into());
        }
        for op in init {
            c.push(op);
        }
        let labels = c.map_entries(tree);
        for (j, op) in lookup.iter().enumerate() {
            c.place(labels.label(j));
            if op.instruction().mnemonic() != M::NOP {
                x64::emit(&mut c, &labels, op);
            }
        }
        c.place(labels.label(lookup.len())).push(zero);
        c.push(sentinel)
            .branch(M::JZ, missing)
            .push(key)
            .branch(M::JZ, ready);
        x86!(c; @{missing}: xor {node},{node}; @{ready}:;);
        c.push(record).push(output);
        for op in result {
            c.push(op);
        }
        x86!(c; test {node},{node}; jz @{done}; jmp @{load.ip()};);
        edits.push(patch(image, start..done, c.encode(start)?.0)?);
    }
    Ok((
        Source {
            node,
            field: field.displacement,
        },
        edits,
    ))
}

// Formatting the date can reuse the caller's map register. Its entry value is in the prologue spill.
fn saved_node(body: &[Record], node: R) -> Result<i64> {
    let mut sp = 0;
    let mut frame = None;
    let mut slot = None;
    for op in body {
        let inst = op.instruction();
        match inst.mnemonic() {
            M::PUSH => {
                sp -= 8;
                if inst.register(0) == Some(node) {
                    slot = Some(sp);
                }
            }
            M::SUB if inst.register(0) == Some(R::RSP) => {
                sp -= inst.immediate(1).ok_or("找不到栈大小")? as i64
            }
            M::MOV if inst.register(0) == Some(R::RBP) && inst.register(1) == Some(R::RSP) => {
                frame = Some(sp)
            }
            M::LEA
                if inst.register(0) == Some(R::RBP)
                    && op.memory().is_some_and(|m| m.base == R::RSP) =>
            {
                frame = Some(sp + op.memory().unwrap().displacement);
            }
            _ => break,
        }
    }
    slot.zip(frame)
        .map(|(s, f)| s - f)
        .ok_or_else(|| "找不到消息节点保存位置".into())
}

pub(super) fn compile(
    image: &Image<'_>,
    f: &Range<u64>,
    h: &Header,
    api: &Reference,
    append: u64,
    source: Source,
) -> Result<Compiled> {
    let mac = image.format() == BinaryFormat::MachO;
    let b = x64::decoder(image, f)?
        .records()
        .map_while(|op| op.ok())
        .collect::<Vec<_>>();
    let mut c = Block::new(Bits64);
    let name = c.label();
    let text = c.label();
    let ellipsis = c.label();
    let finish = c.label();
    let slot = h.temporary;
    let (arg, output) = if mac {
        (R::RDI, R::R13)
    } else {
        (R::RCX, R::RBX)
    };
    let saved = b
        .iter()
        .take_while(|o| o.ip() < h.area.start)
        .find_map(|o| {
            (o.instruction().mnemonic() == M::MOV
                && o.instruction().register(1) == Some(arg)
                && o.memory()?.base == R::RBP)
                .then_some(o.memory()?)
        })
        .ok_or("找不到复制输出字符串的栈槽")?;
    x86!(c; mov {output},{saved}; mov {arg},{output};);
    let call = b
        .binary_search_by_key(&h.call, |o| o.ip())
        .map_err(|_| "找不到复制时间格式化调用")?;
    let format = x64::argument(&b, call, if mac { R::RSI } else { R::RDX })?;
    for o in b[..call].iter().filter(|o| o.ip() >= format.ip()) {
        c.push(o);
    }
    let (temp, fmt, drop) = if mac {
        let (drop, free) = strings::libcxx_destructor(image, &b)?;
        if !b
            .iter()
            .any(|o| o.end() == h.area.end && o.call_target() == Some(free))
        {
            return Err("复制时间的临时字符串释放不匹配".into());
        }
        (R::RBX, R::R15, drop)
    } else {
        let (_, drop) = strings::msvc(image, f, &b, f.end)?;
        (R::RDI, R::R14, drop)
    };
    // Append the timestamp directly. The temporary can then serve both reference fields.
    let second = c.label();
    let got = c.label();
    let node = saved_node(&b, source.node)?;
    let field = source.field;
    x86!(c;
        call @{append};
        mov {temp},[rbp+{node}];
        test {temp},{temp};
        jz @skip_quote;
        mov {arg},[{temp}+{field}];
        call @{api.id};
        test rax,rax;
        jnz @reference;
        @skip_quote: jmp @{finish};
        @reference: mov {arg},[{temp}+{field}];
        call @{api.get};
        mov r12,rax;
        lea {temp},[rbp + {slot}];
        lea {fmt},[rip + @{name}];
    );
    if mac {
        x86!(c; mov rdi,rbx; mov rsi,rax;);
    } else {
        x86!(c; mov rcx,rax; mov rdx,rdi;);
    }
    x86!(c; call @{api.name}; jmp @{got}; @{second}: lea {fmt},[rip + @{text}];);
    if mac {
        x86!(c; mov rdi,rbx; mov rsi,r12;);
    } else {
        x86!(c; mov rcx,r12; mov rdx,rdi;);
    }
    x86!(c; xor r12d,r12d; call @{api.text};);
    if !mac {
        x86!(c; nop;);
    }
    c.place(got);
    let live = c.here();
    if mac {
        x86!(c; lea r9,[rbx+1]; test byte [rbx],1; cmovnz r9,[rbx+16];);
    } else {
        x86!(c; mov r9,rdi; cmp qword [rdi+24],16; cmovnb r9,[rdi];);
    }
    // Keep the last non-space end. Continuation bytes belong to the current character.
    x86!(c;
        @skip: mov al,[r9];
        test al,al;
        jz @begin;
        cmp al,32;
        jnbe @begin;
        inc r9;
        jmp @skip;
        @begin: mov r10,r9;
        mov r8,r9;
        mov ecx,{LIMIT};
        @scan: mov al,[r8];
        test al,al;
        jz @ready;
        inc r8;
        cmp al,0xc0;
        jl @include;
        dec ecx;
        cmp al,32;
        jnbe @visible;
        mov byte [r8-1],32;
        jmp @scan;
        @visible: test ecx,ecx;
        js @more;
        @include: mov r10,r8;
        jmp @scan;
        @more: lea r8,[rip + @{ellipsis}];
        @ready: sub r10,r9;
    );
    if mac {
        x86!(c; mov rdi,r13; mov rsi,r15; mov edx,r10d; mov rcx,r9; xor eax,eax;);
    } else {
        x86!(c; mov rcx,rbx; mov rdx,r14; mov [rsp+32],r8; mov r8d,r10d;);
    }
    x86!(c; call @{append};);
    if !mac {
        x86!(c; nop;);
    }
    let done = c.here();
    x86!(c; mov {arg},{temp}; call @{drop}; test r12,r12; jnz @{second}; @{finish}:;);
    let newline = c.label();
    if !mac {
        x86!(c; mov rcx,rbx; lea rdx,[rip + @{newline}]; call @{append}; nop;);
    }
    let end = c.here();
    x86!(c; jmp @{h.area.end};);
    c.place(name).bytes(NAME.as_bytes()).place(text).bytes(TEXT);
    c.place(ellipsis).bytes("…\0".as_bytes());
    if !mac {
        c.place(newline).bytes(b"\n\0");
    }
    let (bytes, layout) = c.encode(h.area.start)?;
    let addr = |l| layout.label_ip(l).ok_or("缺少引用字符串位置");
    Ok(Compiled {
        bytes,
        live: addr(live)?..addr(done)?,
        end: addr(end)?,
    })
}
