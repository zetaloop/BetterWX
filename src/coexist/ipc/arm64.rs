use super::*;
use crate::image::arm64::{self, Op, instructions};
use niceasm::{
    aarch64,
    aarch64::{Block, Mnemonic, Operand, Record, Register, RegisterClass},
};

fn slot(image: &Image<'_>, b: &[Record], i: usize, send: u64) -> Option<u64> {
    if let Some(a) = objc::arm_selector(image, b, i, send) {
        return Some(a);
    }
    let t = b[i].call_target()?;
    if !["__objc_stubs", "__objc_clsstubs"].into_iter().any(|n| {
        image
            .section(n)
            .is_ok_and(|(s, b)| (s..s + b.len() as u64).contains(&t))
    }) {
        return None;
    }
    let code = instructions(image, &(t..t + 16)).ok()?;
    let pair = code.windows(2).find(|v| {
        v[0].mnemonic() == Mnemonic::ADRP
            && v[0].reg(0) == Some(1)
            && v[1].mnemonic() == Mnemonic::LDR
            && v[1].reg(0) == Some(1)
            && v[1].memory().is_some_and(|s| s.base == 1)
    })?;
    let p = pair[0].label()?;
    p.checked_add_signed(pair[1].memory()?.offset)
}

pub(super) fn prepare(
    image: &Image<'_>,
    api: &Interface,
    channel: &Range<u64>,
    post: &Range<u64>,
    init: &Range<u64>,
    handle: &Range<u64>,
) -> Result<Vec<Edit>> {
    let body = instructions(image, channel)?;
    let begin = body
        .iter()
        .position(|op| {
            op.mnemonic() == Mnemonic::MOV && op.reg(0) == Some(19) && op.reg(1) == Some(1)
        })
        .ok_or("找不到命令发送的参数保存")?;
    let end = body
        .iter()
        .position(|op| op.mnemonic() == Mnemonic::RET)
        .ok_or("找不到命令发送的原生返回")?;
    let ep = body[..end]
        .iter()
        .rposition(|op| {
            !(op.mnemonic() == Mnemonic::LDP
                || op.mnemonic() == Mnemonic::ADD && op.reg(0) == Some(31))
        })
        .unwrap()
        + 1;
    if !body[..begin].iter().any(|op| {
        op.mnemonic() == Mnemonic::STP
            && (0..2).any(|n| op.reg(n) == Some(19))
            && op.memory().is_some_and(|s| s.base == 31 && s.offset >= 8)
    }) || ep >= end
        || !body[ep..end]
            .iter()
            .any(|op| op.mnemonic() == Mnemonic::LDP && (0..2).any(|n| op.reg(n) == Some(19)))
    {
        return Err("启动名称转换没有保留原栈布局".into());
    }
    let a = channel.start;
    let mut b = image.data(a, begin * 4)?.to_vec();
    let mut c = Block::new();
    aarch64!(c;
        mov x19, x0;
        cbz x0, @outgoing;
        adrp x1, @{api.name};
        ldr x1, [x1, :lo12:@{api.name}];
        bl @{api.send};
        mov x19, x0;
        cbz x0, @end;
        b @own;
        @outgoing: mov w0, w1;
        cbnz w0, @build;
        @own: bl @{api.pid};
        @build: str x0, [sp];
        adrp x0, @{api.canonical};
        add x0, x0, :lo12:@{api.canonical};
        adrp x1, @{api.format};
        ldr x1, [x1, :lo12:@{api.format}];
        adrp x2, @{api.fmt};
        add x2, x2, :lo12:@{api.fmt};
        bl @{api.send};
        cbz x19, @end;
        mov x1, x0;
        mov x0, x19;
        bl @{api.equal};
        tst w0, #255;
        adrp x0, @{api.canonical};
        add x0, x0, :lo12:@{api.canonical};
        csel x0, x0, x19, ne;
        @end:;
    );
    c.encode_into(body[begin].ip(), &mut b)?;
    b.extend(image.data(body[ep].ip(), (end - ep + 1) * 4)?);
    if b.len() as u64 > channel.end - a {
        return Err("启动通道名称超过原函数范围".into());
    }
    let mut edits = vec![item(image, a, b)?];
    let b = instructions(image, handle)?;
    let hits = b
        .iter()
        .enumerate()
        .filter(|(_, o)| o.call_target() == Some(api.strlen))
        .filter_map(|(i, _)| {
            let u = b[..i].iter().rposition(|o| o.call_target().is_some())?;
            if !slot(image, &b, u, api.send).is_some_and(|s| api.text.contains(&s)) {
                return None;
            }
            let n = (0..u)
                .rev()
                .find(|&j| slot(image, &b, j, api.send).is_some_and(|s| api.names.contains(&s)))?;
            Some(b[n])
        })
        .collect::<Vec<_>>();
    let [name] = hits[..] else {
        return Err("无法唯一定位启动通知的名称读取".into());
    };
    edits.push(arm64::call_patch(image, name.ip(), a)?);

    let b = instructions(image, post)?;
    let p = b
        .iter()
        .position(|op| op.call_target() == Some(api.pid))
        .ok_or("找不到发送进程编号")?;
    let save = b[..p]
        .iter()
        .find(|op| {
            op.mnemonic() == Mnemonic::MOV
                && op.reg(1) == Some(0)
                && op.reg(0).is_some_and(|n| (19..29).contains(&n))
        })
        .and_then(|op| op.reg(0))
        .ok_or("找不到接收进程编号保存")?;
    let format = b[p + 1..]
        .iter()
        .position(|op| op.call_target().is_some())
        .unwrap()
        + p
        + 1;
    let save_w = Register::new(RegisterClass::W, save).ok_or("找不到接收进程编号保存")?;
    let mut c = Block::new();
    aarch64!(c; mov w1, {save_w}; mov x0, xzr;);
    edits.push(region(
        image,
        b[p].ip()..b[format].ip(),
        c.encode(b[p].ip())?.0,
    )?);
    edits.push(arm64::call_patch(image, b[format].ip(), a)?);
    let n = (format + 1..b.len())
        .find(|&i| slot(image, &b, i, api.send).is_some_and(|s| api.utf8.contains(&s)))
        .ok_or("找不到启动名称的字符串转换")?;
    let start = b[..n]
        .iter()
        .rposition(|op| {
            op.mnemonic() == Mnemonic::LDRSB
                && op
                    .memory()
                    .is_some_and(|s| s.base == save && s.offset == 23)
        })
        .ok_or("无法识别通道名的长短字符串分派")?;
    let start = if b[start - 1].mnemonic() == Mnemonic::LDR && b[start - 1].reg(0) == Some(0) {
        start - 1
    } else {
        start
    };
    let hold = (format + 1..n)
        .find(|&i| b[i].call_target() == Some(api.retain))
        .and_then(|i| b[i + 1].register(0))
        .ok_or("找不到接收进程的 NSString")?;
    let owned = (n + 1..b.len())
        .find(|&i| b[i].call_target() == Some(api.retain))
        .ok_or("找不到通道名的所有权转移")?
        + 1;
    if b[owned].mnemonic() != Mnemonic::MOV
        || b[owned].reg(0) != Some(save)
        || b[owned].reg(1) != Some(0)
    {
        return Err("无法识别通知名的所有权保存".into());
    }
    let mut c = Block::new();
    aarch64!(c; mov x0, {hold}; mov {hold}, xzr;);
    edits.push(region(
        image,
        b[start].ip()..b[owned].ip(),
        c.encode(b[start].ip())?.0,
    )?);

    let b = instructions(image, init)?;
    let n = b
        .windows(2)
        .position(|w| {
            w[0].mnemonic() == Mnemonic::ADRP
                && w[0].register(0) == Some(Register::X4)
                && w[1].mnemonic() == Mnemonic::ADD
                && w[1].register(0) == Some(Register::X4)
                && w[1].register(1) == Some(Register::X4)
                && w[0].label() == Some(api.canonical & !4095)
                && w[1].instruction().operand(2) == Some(Operand::Immediate(api.canonical & 4095))
        })
        .ok_or("找不到启动通道订阅")?;
    let add = (n..b.len())
        .find(|&i| b[i].call_target().is_some())
        .ok_or("找不到添加观察者调用")?;
    let add_call = b[add].call_target().unwrap();
    let locate = |i: usize| -> Result<usize> {
        Ok(b[..i]
            .iter()
            .rposition(|op| op.mnemonic() == Mnemonic::ADRP && op.reg(0) == Some(4))
            .ok_or("找不到相邻的通道名")?)
    };
    let prevname = locate(n)?;
    let prev = (prevname..n)
        .find(|&i| b[i].call_target() == Some(add_call))
        .ok_or("相邻通道没有使用同一订阅调用")?;
    let next = (add + 1..b.len())
        .find(|&i| b[i].mnemonic() == Mnemonic::ADRP && b[i].reg(0) == Some(4))
        .ok_or("找不到后一项通知登记")?;
    let reg = b[prev + 1..n]
        .iter()
        .rev()
        .find(|op| op.mnemonic() == Mnemonic::MOV && op.reg(1) == Some(0))
        .and_then(|op| op.register(0))
        .ok_or("找不到通知中心寄存器")?;
    let action = b[n + 2..add]
        .iter()
        .find(|op| op.mnemonic() == Mnemonic::MOV && op.reg(0) == Some(3))
        .and_then(|op| op.register(1))
        .ok_or("找不到通知选择器")?;
    let who = b[n + 2..add]
        .iter()
        .find(|op| op.mnemonic() == Mnemonic::MOV && op.reg(0) == Some(2))
        .and_then(|op| op.register(1))
        .ok_or("找不到通知观察者")?;
    let sel = b[n + 2..add]
        .iter()
        .find(|op| op.mnemonic() == Mnemonic::MOV && op.reg(0) == Some(1))
        .and_then(|op| op.register(1));
    let before = &b[prev + 1..n];
    let after = &b[add + 1..next];
    if ![before, after].into_iter().all(|w| {
        w[0].mnemonic() == Mnemonic::MOV
            && w[0].register(1) == Some(reg)
            && w[1].call_target() == Some(api.release)
            && w.iter().filter_map(Op::call_target).count() == 3
            && w.iter().any(|o| o.call_target() == Some(api.retain))
    }) || !before
        .iter()
        .map(Record::instruction)
        .eq(after.iter().map(Record::instruction))
        || !(19..29).contains(&who.number())
        || !(19..29).contains(&action.number())
    {
        return Err("相邻的分布式通知中心或清理状态不同".into());
    }
    let range = b[prev + 1].ip()..b[next].ip();
    let mut c = Block::new();
    aarch64!(c;
        adrp x8, @{api.marker};
        ldr x8, [x8, :lo12:@{api.marker}];
        ldrb w8, [x8];
        cmp w8, #{b'm'};
        b.ne @private;
        mov x0, {who};
        adrp x1, @{api.sso};
        add x1, x1, :lo12:@{api.sso};
        bl @{api.register};
        @private: mov x0, xzr;
        mov w1, wzr;
        bl @{a};
        mov x4, x0;
        mov x0, {reg};
    );
    if let Some(s) = sel {
        aarch64!(c; mov x1, {s};);
    }
    aarch64!(c;
        mov x2, {who};
        mov x3, {action};
        mov x5, xzr;
        mov w6, #4;
        bl @{add_call};
        mov x0, {reg};
    );
    edits.push(region(image, range.clone(), c.encode(range.start)?.0)?);
    edits.push(cleanup(image, init, range, b[add].ip())?);
    Ok(edits)
}
