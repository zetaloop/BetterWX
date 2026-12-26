use super::*;
use crate::image::arm64::{Assembler, Op, instructions};
use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use niceasm::aarch64::{Mnemonic, Record};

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
    let mut c = Assembler::new(origin as usize);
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
        states.push((origin, Some(state)));
        c.push_u32(arg(a)?.word());
        dynasm!(c;.arch aarch64;bl extern shape.destructor as usize);
        states.push((origin + c.offset().0 as u64, Some(signal.0)));
        c.push_u32(own.word());
        dynasm!(c;.arch aarch64;bl extern signal.1 as usize);
    }
    if !same_drop(&native, segment(second, area.end), last) {
        return Err("登录状态对象的释放与原生析构不同".into());
    }
    states.push((origin + c.offset().0 as u64, Some(shape.last.1)));
    c.push_u32(last.word());
    dynasm!(c;.arch aarch64;bl extern shape.destructor as usize;b extern area.end as usize);
    let stamp = origin + c.offset().0 as u64;
    states.push((stamp, None));
    if logout {
        dynasm!(c;.arch aarch64;mov x2,xzr);
    } else {
        dynasm!(c;.arch aarch64
            ; sub sp,sp,64
            ; mov w8,8;str w8,[sp,48]
            ; adrp x8,extern (api.task&!4095) as usize;ldr x8,[x8,(api.task&4095) as u32];ldr w0,[x8]
            ; mov w1,15;mov x2,sp;add x3,sp,48;bl extern api.info as usize
            ; mov x2,xzr;cbnz w0,>done
            ; add x0,sp,32;mov w1,16;bl extern api.random as usize
            ; mov x0,xzr;mov x1,sp;mov w2,48;bl extern api.data as usize
            ; bl extern api.autorelease as usize;mov x2,x0
            ; done:;add sp,sp,64
        );
    }
    dynasm!(c;.arch aarch64
        ; adrp x1,extern (api.keys&!4095) as usize;add x1,x1,(api.keys&4095) as u32;ldr x0,[x1,8]
        ; mov w3,0x301;bl extern api.store as usize
    );
    if logout {
        let save = b
            .iter()
            .take_while(|q| q.ip() < entry.ip())
            .find(|q| q.mnemonic() == Mnemonic::MOV && q.reg(1) == Some(1))
            .and_then(|q| q.register(0))
            .map(|r| r.number())
            .filter(|r| (19..29).contains(r))
            .ok_or("找不到登出参数保存")?;
        c.push_u32(0xaa0003e1 | u32::from(save) << 16);
    }
    c.push_u32(entry.word());
    dynasm!(c;.arch aarch64;b extern (entry.ip()+4) as usize);
    let mut head = Assembler::new(entry.ip() as usize);
    dynasm!(head;.arch aarch64;b extern stamp as usize);
    Ok(Code {
        entry: edit(image, entry.ip(), head.finalize()?)?,
        body: edit(image, origin, c.finalize()?)?,
        states,
    })
}
