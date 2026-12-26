use super::*;
use crate::image::arm64::{self, Op};
use niceasm::{
    aarch64,
    aarch64::{Block, Mnemonic as M, Operand},
};

pub(super) fn summary(image: &Image<'_>, f: &Range<u64>) -> Result<bool> {
    let mut prev = None;
    let mut kind = None;
    for op in arm64::decoder(image, f)?.records().map_while(|op| op.ok()) {
        if op.mnemonic() == M::CMP
            && let Some(t) = prev
        {
            match op.instruction().preferred().operand(1) {
                Some(Operand::Immediate(1)) => kind = Some(t),
                Some(Operand::Immediate(49)) => return Ok(kind == Some(t)),
                _ => {}
            }
        }
        prev = op.call_target();
    }
    Ok(false)
}

pub(super) fn variadic(image: &Image<'_>, f: &Range<u64>, inner: u64) -> bool {
    let Ok(body) = arm64::instructions(image, f) else {
        return false;
    };
    body.array_windows().any(|[prev, call]| {
        call.call_target() == Some(inner)
            && prev.reg(0) == Some(2)
            && prev.adjustment()
                == Some(arm64::Slot {
                    base: 29,
                    offset: 16,
                })
    })
}

pub(super) fn header(image: &Image<'_>, f: &Range<u64>) -> Result<Option<Header>> {
    let b = arm64::decoder(image, f)?
        .records()
        .map_while(|op| op.ok())
        .take_while(|op| op.mnemonic() != M::RET)
        .collect::<Vec<_>>();
    let Some(index) = b.windows(2).position(|w| {
        w[0].mnemonic() == M::LDR
            && w[0].memory()
                == Some(arm64::Slot {
                    base: 20,
                    offset: 8,
                })
            && w[1].mnemonic() == M::CMP
            && w[0].reg(0) == w[1].reg(0)
            && w[1].instruction().preferred().operand(1) == Some(Operand::Immediate(21))
    }) else {
        return Ok(None);
    };
    let Some([output, _arg, call]) = b[..index].array_windows().find(|[output, arg, call]| {
        output.reg(0) == Some(8)
            && output.adjustment().is_some_and(|m| m.base == 29)
            && arg.mnemonic() == M::STR
            && arg.memory()
                == Some(arm64::Slot {
                    base: 31,
                    offset: 0,
                })
            && call.call_target().is_some()
    }) else {
        return Ok(None);
    };
    if ![(20, 0), (19, 8)].iter().all(|&(dst, src)| {
        b[..index]
            .iter()
            .any(|o| o.mnemonic() == M::MOV && o.reg(0) == Some(dst) && o.reg(1) == Some(src))
    }) {
        return Ok(None);
    }
    Ok(Some(Header {
        area: output.ip()..b[index].ip(),
        call: call.ip(),
        format: call.call_target().unwrap(),
        temporary: output.adjustment().unwrap().offset,
    }))
}

pub(super) fn source(image: &Image<'_>, task: &Range<u64>, site: u64) -> Result<Vec<Edit>> {
    let b = arm64::instructions(image, task)?;
    let i = b
        .binary_search_by_key(&site, |op| op.ip())
        .map_err(|_| "找不到复制调用")?;
    let [.., record, output] = &b[..i] else {
        return Err("缺少复制参数".into());
    };
    let rest = &b[i + 1..];
    let check = rest
        .iter()
        .enumerate()
        .filter_map(|(i, op)| op.call_target().map(|_| i))
        .nth(1)
        .ok_or("找不到复制资源检查")?;
    let [test, short, _, _, _, free, tail @ .., load, skip] = &rest[..check] else {
        return Err("找不到复制结果的字符串清理".into());
    };
    let (transfer, lookup) = tail.split_at_checked(4).ok_or("缺少复制结果转移")?;
    let done = skip.label().ok_or("找不到复制资源出口")?;
    if record.mnemonic() != M::LDR
        || record.reg(0) != Some(0)
        || output.reg(0) != Some(8)
        || short.label() != Some(transfer[0].ip())
        || free.call_target().is_none()
        || !lookup.first().is_some_and(|op| op.reg(0) == Some(22))
        || load.mnemonic() != M::LDR
        || load.reg(0) != Some(0)
        || load.memory()
            != Some(arm64::Slot {
                base: 22,
                offset: 40,
            })
        || !lookup.iter().any(|op| {
            op.memory()
                == Some(arm64::Slot {
                    base: 22,
                    offset: 32,
                })
        })
        || skip.mnemonic() != M::CBZ
        || !rest
            .get(check + 2)
            .is_some_and(|op| op.instruction() == load.instruction())
    {
        return Err("无法确认复制消息查找".into());
    }
    let mut c = Block::new();
    for op in transfer {
        c.push(op);
    }
    aarch64!(c; cbz x22,@{done}; b @{load.ip()};);
    let missing = c.here();
    aarch64!(c; mov x22,xzr;);
    let ready = c.here();
    c.push(record).branch(M::B, output.ip());
    let begin = c.here();
    let labels = c.map_entries(lookup);
    for (j, op) in lookup.iter().enumerate() {
        c.place(labels.label(j));
        if op.label() == Some(done) {
            c.push_target(op, missing);
        } else {
            c.push_mapped(&labels, op);
        }
    }
    c.branch(M::B, ready);
    let start = test.ip();
    let (bytes, layout) = c.encode(start)?;
    let mut enter = Block::new();
    enter.branch(M::B, layout.label_ip(begin).ok_or("找不到消息查找入口")?);
    Ok(vec![
        arm64::patch(image, record.ip()..output.ip(), enter)?,
        arm64::padded(image, start..load.ip(), bytes)?,
    ])
}

pub(super) fn compile(
    image: &Image<'_>,
    f: &Range<u64>,
    h: &Header,
    api: &Reference,
    append: u64,
) -> Result<Compiled> {
    if arm64::instructions(image, &(f.start..h.area.start))?
        .iter()
        .any(|op| op.writes(22))
    {
        return Err("复制原消息寄存器已占用".into());
    }
    let b = arm64::instructions(image, &h.area)?;
    let free = unique(
        b.array_windows().filter_map(|[mask, call]| {
            (mask.mnemonic() == M::AND
                && mask.reg(0) == Some(1)
                && mask.instruction().preferred().operand(2)
                    == Some(Operand::Immediate(i64::MAX as u64)))
            .then_some(call.call_target()?)
        }),
        "临时字符串释放",
    )?;
    let drop = arm64::string_destructor(image, f, free)?;
    let mut c = Block::new();
    let name = c.label();
    let text = c.label();
    let ellipsis = c.label();
    let newline = c.label();
    let finish = c.label();
    let second = c.label();
    c.push(b[1]);
    aarch64!(c;
        mov x1,x0;
        mov x0,x19;
        bl @{append};
        cbz x22,@{finish};
        ldr x0,[x22,#40];
        bl @{api.id};
        cbz x0,@{finish};
        ldr x0,[x22,#40];
        bl @{api.get};
        mov x21,x0;
        sub x22,x29,#{-h.temporary};
        adr x23,@{name};
        mov x8,x22;
        bl @{api.name};
        b @got;
        @{second}: mov x0,x21;
        mov x21,xzr;
        adr x23,@{text};
        mov x8,x22;
        bl @{api.text};
        @got:;
    );
    let live = c.here();
    aarch64!(c;
        ldrsb w8,[x22,#23];
        ldr x9,[x22];
        cmp w8,#0;
        csel x9,x9,x22,lt;
        @skip: ldrb w8,[x9];
        cbz w8,@begin;
        cmp w8,#32;
        b.hi @begin;
        add x9,x9,#1;
        b @skip;
        @begin: mov x10,x9;
        mov x11,x9;
        mov w12,#{LIMIT};
        @scan: ldrsb w8,[x11];
        cbz w8,@ready;
        add x11,x11,#1;
        cmn w8,#64;
        b.lt @include;
        sub w12,w12,#1;
        cmp w8,#32;
        b.hi @visible;
        mov w8,#32;
        sturb w8,[x11,#-1];
        b @scan;
        @visible: tbnz w12,#31,@more;
        @include: mov x10,x11;
        b @scan;
        @more: adr x11,@{ellipsis};
        @ready: sub x10,x10,x9;
        stp x10,x9,[sp];
        str x11,[sp,#16];
        mov x0,x19;
        mov x1,x23;
        bl @{append};
    );
    let done = c.here();
    aarch64!(c;
        mov x0,x22;
        bl @{drop};
        cbnz x21,@{second};
        @{finish}: mov x0,x19;
        adr x1,@{newline};
        bl @{append};
    );
    let end = c.here();
    aarch64!(c; b @{h.area.end};);
    c.place(name).bytes(NAME.as_bytes()).place(text).bytes(TEXT);
    c.place(ellipsis)
        .bytes("…\0".as_bytes())
        .place(newline)
        .bytes(b"\n\0")
        .align(4);
    let (bytes, layout) = c.encode(h.area.start)?;
    let addr = |l| layout.label_ip(l).ok_or("缺少引用字符串位置");
    Ok(Compiled {
        bytes,
        live: addr(live)?..addr(done)?,
        end: addr(end)?,
    })
}
