use super::*;
use crate::image::arm64::{Op, instructions};
use niceasm::{
    aarch64,
    aarch64::{Block, Mnemonic, Operand, Record},
};

fn same_drop(native: &[Record], inline: &[Record], arg: Record) -> bool {
    let nret = native
        .iter()
        .position(|q| q.mnemonic() == Mnemonic::RET)
        .unwrap_or(0);
    let normal = &native[..nret];
    let Some(start) = normal.iter().position(|q| {
        q.mnemonic() == Mnemonic::LDR && q.memory().is_some_and(|m| m.base == 0 && m.offset == 0)
    }) else {
        return false;
    };
    let Some(end) = normal.iter().rposition(|q| q.mnemonic() == Mnemonic::BL) else {
        return false;
    };
    let Some(n) = native.get(start + 1..=end) else {
        return false;
    };
    let off = i64::from((arg.word() >> 10) & 4095);
    let i = if inline.first().is_some_and(|q| {
        q.mnemonic() == Mnemonic::LDR && q.memory().is_some_and(|m| m.base == 31 && m.offset == off)
    }) {
        &inline[1..]
    } else {
        inline
    };
    if i.len() != n.len() || i.is_empty() {
        return false;
    }
    let (Some(np), Some(ip)) = (native[start].register(0), i[0].memory()) else {
        return false;
    };
    let Some(saved) = start.checked_sub(1).and_then(|j| native[j].register(0)) else {
        return false;
    };
    let norm = |q: Record, reg: u8, base: u8, disp: i64| {
        let mut w = q.word();
        if q.mnemonic() == Mnemonic::LDR
            && q.reg(0) == Some(reg)
            && q.memory()
                .is_some_and(|m| m.base == base && m.offset == disp)
        {
            w = (w & 0xffc00000) | 30 << 5 | 26;
        } else if q.memory().is_some_and(|m| m.base == reg) {
            w = (w & !(31 << 5)) | 26 << 5;
        }
        if q.mnemonic() == Mnemonic::MOV && q.reg(1) == Some(reg) {
            w = (w & !(31 << 16)) | 26 << 16;
        }
        w
    };
    n.iter().zip(i).all(|(&p, &q)| {
        if p.mnemonic() == Mnemonic::BL {
            q.mnemonic() == Mnemonic::BL
                && p.instruction().branch_target() == q.instruction().branch_target()
        } else {
            norm(p, np.number(), saved.number(), 0) == norm(q, ip.base, 31, off)
        }
    })
}

pub(super) fn encode(
    image: &Image<'_>,
    api: &Api,
    function: &Range<u64>,
    shape: &Shape,
    exits: Option<&[u64]>,
) -> Result<Code> {
    let b = instructions(image, function)?;
    let at = |a: u64| {
        b.get(((a - function.start) / 4) as usize)
            .copied()
            .ok_or("找不到登录回调指令")
    };
    let arg = |call: u64| -> Result<Record> {
        let op = at(call - 4)?;
        if op.word() & 0xffc003ff != 0x910003e0 {
            return Err("析构参数不是栈内对象".into());
        }
        Ok(op)
    };
    let area = &shape.area;
    if b.iter().any(|q| {
        !area.contains(&q.ip())
            && q.instruction()
                .branch_target()
                .is_some_and(|a| area.start < a && a < area.end)
    }) {
        return Err("对象清理区间有其他分支入口".into());
    }
    let logout = exits.is_some();
    let entry = if logout {
        b.windows(2)
            .find(|w| {
                w[0].word() == 0xb8408428
                    && w[1].mnemonic() == Mnemonic::STR
                    && w[1].memory().is_some_and(|m| m.base == 31 && m.offset == 0)
            })
            .map(|w| w[0])
    } else {
        b.windows(3)
            .find(|w| {
                w[0].word() == 0x52800040
                    && w[1].mnemonic() == Mnemonic::BL
                    && w[2].mnemonic() == Mnemonic::CBZ
            })
            .map(|w| w[0])
    }
    .ok_or("找不到登录状态初始化入口")?;
    let last = if let Some(exits) = exits {
        let load = at(area.start)?
            .memory()
            .filter(|m| m.base == 31)
            .ok_or("找不到登出回调的栈对象")?;
        let mut args = exits
            .iter()
            .filter_map(|&a| arg(a).ok())
            .filter(|op| i64::from((op.word() >> 10) & 4095) == load.offset);
        args.next().ok_or("登出对象缺少对应的异常析构")?
    } else {
        arg(shape.last.0)?
    };
    let origin = area.start;
    let native = instructions(
        image,
        &image.function(shape.destructor)?.ok_or("找不到析构函数")?,
    )?;
    let segment =
        |lo, hi| &b[((lo - function.start) / 4) as usize..((hi - function.start) / 4) as usize];
    let mut second = origin;
    let mut c = Block::new();
    let mut states = Vec::new();
    if let Some((a, state, signal)) = shape.first {
        let own = at(signal.0 - 4)?;
        if own.word() != 0xaa1303e0 {
            return Err("找不到登录信号的接收对象".into());
        }
        if !same_drop(&native, segment(origin, own.ip()), arg(a)?) {
            return Err("登录临时对象的释放与原生析构不同".into());
        }
        second = signal.0 + 4;
        states.push((c.here(), Some(state)));
        c.push(arg(a)?);
        aarch64!(c; bl @{shape.destructor};);
        states.push((c.here(), Some(signal.0)));
        c.push(own);
        aarch64!(c; bl @{signal.1};);
    }
    if !same_drop(&native, segment(second, area.end), last) {
        return Err("登录状态对象的释放与原生析构不同".into());
    }
    states.push((c.here(), Some(shape.last.1)));
    c.push(last);
    aarch64!(c; bl @{shape.destructor}; b @{area.end};);
    let stamp = c.here();
    states.push((stamp, None));
    if logout {
        aarch64!(c; mov x2, xzr;);
    } else {
        aarch64!(c;
            sub sp, sp, #64;
            mov w8, #8;
            str w8, [sp, #48];
            adrp x8, @{api.task};
            ldr x8, [x8, :lo12:@{api.task}];
            ldr w0, [x8];
            mov w1, #15;
            mov x2, sp;
            add x3, sp, #48;
            bl @{api.info};
            mov x2, xzr;
            cbnz w0, @done;
            add x0, sp, #32;
            mov w1, #16;
            bl @{api.random};
            mov x0, xzr;
            mov x1, sp;
            mov w2, #48;
            bl @{api.data};
            bl @{api.autorelease};
            mov x2, x0;
            @done: add sp, sp, #64;
        );
    }
    aarch64!(c;
        adrp x1, @{api.keys};
        add x1, x1, :lo12:@{api.keys};
        ldr x0, [x1, #8];
        mov w3, #0x301;
        bl @{api.store};
    );
    if logout {
        let save = b
            .iter()
            .take_while(|q| q.ip() < entry.ip())
            .find(|q| q.mnemonic() == Mnemonic::MOV && q.reg(1) == Some(1))
            .and_then(|q| q.register(0))
            .filter(|r| (19..29).contains(&r.number()))
            .ok_or("找不到登出参数保存")?;
        aarch64!(c; mov x1, {save};);
    }
    c.push(entry);
    c.branch(Mnemonic::B, entry.ip() + 4);
    let (body, layout) = c.encode(origin)?;
    let address = |label| layout.label_ip(label).ok_or("缺少登录状态标签");
    let head = aarch64::assemble(
        Mnemonic::B,
        &[Operand::Address(address(stamp)?)],
        entry.ip(),
    )?;
    Ok(Code {
        entry: edit(image, entry.ip(), head.to_le_bytes().to_vec())?,
        body: edit(image, origin, body)?,
        states: states
            .into_iter()
            .map(|(label, site)| Ok((address(label)?, site)))
            .collect::<Result<_>>()?,
    })
}
