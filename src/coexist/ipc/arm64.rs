use super::*;
use crate::image::arm64::{Assembler, Op, instructions};
use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use exarmo_aarch64::Mnemonic;

fn r(op: Op, n: usize) -> Option<u8> {
    op.register(n).map(|r| r.num())
}
#[allow(clippy::useless_conversion)]
fn addr(c: &mut Assembler, n: u8, a: u64) {
    dynasm!(c;.arch aarch64;adrp X(n),extern (a&!4095) as usize;add XSP(n),XSP(n),(a&4095) as u32);
}
#[allow(clippy::useless_conversion)]
fn load(c: &mut Assembler, n: u8, a: u64) {
    dynasm!(c;.arch aarch64;adrp X(n),extern (a&!4095) as usize;ldr X(n),[X(n),(a&4095) as u32]);
}
fn branch(op: Op) -> Option<u64> {
    (op.mnemonic() == Mnemonic::Bl)
        .then(|| op.branch().target)
        .flatten()
}

fn slot(image: &Image<'_>, b: &[Op], i: usize, send: u64) -> Option<u64> {
    if let Some(a) = objc::arm_selector(image, b, i, send) {
        return Some(a);
    }
    let t = branch(b[i])?;
    if !["__objc_stubs", "__objc_clsstubs"].into_iter().any(|n| {
        image
            .section(n)
            .is_ok_and(|(s, b)| (s..s + b.len() as u64).contains(&t))
    }) {
        return None;
    }
    let code = instructions(image, &(t..t + 16)).ok()?;
    let pair = code.windows(2).find(|v| {
        v[0].mnemonic() == Mnemonic::Adrp
            && r(v[0], 0) == Some(1)
            && v[1].mnemonic() == Mnemonic::Ldr
            && r(v[1], 0) == Some(1)
            && v[1].memory().is_some_and(|s| s.base == 1)
    })?;
    let p = pair[0].instruction.operands().iter().find_map(|o| {
        if let exarmo_aarch64::Operand::Label { offset, pc } = o {
            Some(pc.target(pair[0].address, *offset, 64))
        } else {
            None
        }
    })?;
    p.checked_add_signed(pair[1].memory()?.offset)
}

#[allow(clippy::useless_conversion)]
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
            op.mnemonic() == Mnemonic::Mov && r(*op, 0) == Some(19) && r(*op, 1) == Some(1)
        })
        .ok_or("找不到命令发送的参数保存")?;
    let end = body
        .iter()
        .position(|op| op.mnemonic() == Mnemonic::Ret)
        .ok_or("找不到命令发送的原生返回")?;
    let ep = body[..end]
        .iter()
        .rposition(|op| {
            !(op.mnemonic() == Mnemonic::Ldp
                || op.mnemonic() == Mnemonic::Add && r(*op, 0) == Some(31))
        })
        .unwrap()
        + 1;
    if !body[..begin].iter().any(|op| {
        op.mnemonic() == Mnemonic::Stp
            && (0..2).any(|n| r(*op, n) == Some(19))
            && op.memory().is_some_and(|s| s.base == 31 && s.offset >= 8)
    }) || ep >= end
        || !body[ep..end]
            .iter()
            .any(|op| op.mnemonic() == Mnemonic::Ldp && (0..2).any(|n| r(*op, n) == Some(19)))
    {
        return Err("启动名称转换没有保留原栈布局".into());
    }
    let a = channel.start;
    let mut b = image.data(a, begin * 4)?.to_vec();
    let mut c = Assembler::new(body[begin].address as usize);
    dynasm!(c;.arch aarch64;mov x19,x0;cbz x0,>outgoing);
    load(&mut c, 1, api.name);
    dynasm!(c;.arch aarch64;bl extern api.send as usize;mov x19,x0;cbz x0,>end;b >own
        ;outgoing:;mov w0,w1;cbnz w0,>build;own:;bl extern api.pid as usize;build:;str x0,[sp]);
    addr(&mut c, 0, api.canonical);
    load(&mut c, 1, api.format);
    addr(&mut c, 2, api.fmt);
    dynasm!(c;.arch aarch64;bl extern api.send as usize;cbz x19,>end;mov x1,x0;mov x0,x19;bl extern api.equal as usize;tst w0,255);
    addr(&mut c, 0, api.canonical);
    dynasm!(c;.arch aarch64;csel x0,x0,x19,ne;end:);
    b.extend(c.finalize()?);
    b.extend(image.data(body[ep].address, (end - ep + 1) * 4)?);
    if b.len() as u64 > channel.end - a {
        return Err("启动通道名称超过原函数范围".into());
    }
    let mut edits = vec![item(image, a, b)?];
    let b = instructions(image, handle)?;
    let hits = b
        .iter()
        .enumerate()
        .filter(|(_, o)| branch(**o) == Some(api.strlen))
        .filter_map(|(i, _)| {
            let u = b[..i].iter().rposition(|o| branch(*o).is_some())?;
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
    let mut c = Assembler::new(name.address as usize);
    dynasm!(c;.arch aarch64;bl extern a as usize);
    edits.push(item(image, name.address, c.finalize()?)?);

    let b = instructions(image, post)?;
    let p = b
        .iter()
        .position(|op| branch(*op) == Some(api.pid))
        .ok_or("找不到发送进程编号")?;
    let save = b[..p]
        .iter()
        .find(|op| {
            op.mnemonic() == Mnemonic::Mov
                && r(**op, 1) == Some(0)
                && r(**op, 0).is_some_and(|n| (19..29).contains(&n))
        })
        .and_then(|op| r(*op, 0))
        .ok_or("找不到接收进程编号保存")?;
    let format = b[p + 1..]
        .iter()
        .position(|op| branch(*op).is_some())
        .unwrap()
        + p
        + 1;
    let mut c = Assembler::new(b[p].address as usize);
    dynasm!(c;.arch aarch64;mov w1,W(save);mov x0,xzr);
    edits.push(region(
        image,
        b[p].address..b[format].address,
        c.finalize()?,
    )?);
    let mut c = Assembler::new(b[format].address as usize);
    dynasm!(c;.arch aarch64;bl extern a as usize);
    edits.push(item(image, b[format].address, c.finalize()?)?);
    let n = (format + 1..b.len())
        .find(|&i| slot(image, &b, i, api.send).is_some_and(|s| api.utf8.contains(&s)))
        .ok_or("找不到启动名称的字符串转换")?;
    let start = b[..n]
        .iter()
        .rposition(|op| {
            op.mnemonic() == Mnemonic::Ldrsb
                && op
                    .memory()
                    .is_some_and(|s| s.base == save && s.offset == 23)
        })
        .ok_or("无法识别通道名的长短字符串分派")?;
    let start = if b[start - 1].mnemonic() == Mnemonic::Ldr && r(b[start - 1], 0) == Some(0) {
        start - 1
    } else {
        start
    };
    let hold = (format + 1..n)
        .find(|&i| branch(b[i]) == Some(api.retain))
        .and_then(|i| r(b[i + 1], 0))
        .ok_or("找不到接收进程的 NSString")?;
    let owned = (n + 1..b.len())
        .find(|&i| branch(b[i]) == Some(api.retain))
        .ok_or("找不到通道名的所有权转移")?
        + 1;
    if b[owned].mnemonic() != Mnemonic::Mov
        || r(b[owned], 0) != Some(save)
        || r(b[owned], 1) != Some(0)
    {
        return Err("无法识别通知名的所有权保存".into());
    }
    let mut c = Assembler::new(b[start].address as usize);
    dynasm!(c;.arch aarch64;mov x0,X(hold);mov X(hold),xzr);
    edits.push(region(
        image,
        b[start].address..b[owned].address,
        c.finalize()?,
    )?);

    let b = instructions(image, init)?;
    let n=b.windows(2).position(|w|w[0].mnemonic()==Mnemonic::Adrp&&r(w[0],0)==Some(4)&&w[1].mnemonic()==Mnemonic::Add&&r(w[1],0)==Some(4)&&r(w[1],1)==Some(4)
        &&w[0].instruction.operands().iter().any(|o|matches!(o,exarmo_aarch64::Operand::Label{offset,pc} if pc.target(w[0].address,*offset,64)==api.canonical&!4095))
        &&w[1].instruction.operands().iter().any(|o|matches!(o,exarmo_aarch64::Operand::Imm{value,..} if *value as u64==api.canonical&4095))).ok_or("找不到启动通道订阅")?;
    let add = (n..b.len())
        .find(|&i| branch(b[i]).is_some())
        .ok_or("找不到添加观察者调用")?;
    let add_call = branch(b[add]).unwrap();
    let locate = |i: usize| -> Result<usize> {
        Ok(b[..i]
            .iter()
            .rposition(|op| op.mnemonic() == Mnemonic::Adrp && r(*op, 0) == Some(4))
            .ok_or("找不到相邻的通道名")?)
    };
    let prevname = locate(n)?;
    let prev = (prevname..n)
        .find(|&i| branch(b[i]) == Some(add_call))
        .ok_or("相邻通道没有使用同一订阅调用")?;
    let next = (add + 1..b.len())
        .find(|&i| b[i].mnemonic() == Mnemonic::Adrp && r(b[i], 0) == Some(4))
        .ok_or("找不到后一项通知登记")?;
    let reg = b[prev + 1..n]
        .iter()
        .rev()
        .find(|op| op.mnemonic() == Mnemonic::Mov && r(**op, 1) == Some(0))
        .and_then(|op| r(*op, 0))
        .ok_or("找不到通知中心寄存器")?;
    let action = b[n + 2..add]
        .iter()
        .find(|op| op.mnemonic() == Mnemonic::Mov && r(**op, 0) == Some(3))
        .and_then(|op| r(*op, 1))
        .ok_or("找不到通知选择器")?;
    let who = b[n + 2..add]
        .iter()
        .find(|op| op.mnemonic() == Mnemonic::Mov && r(**op, 0) == Some(2))
        .and_then(|op| r(*op, 1))
        .ok_or("找不到通知观察者")?;
    let sel = b[n + 2..add]
        .iter()
        .find(|op| op.mnemonic() == Mnemonic::Mov && r(**op, 0) == Some(1))
        .and_then(|op| r(*op, 1));
    if ![b[prev + 1..n].to_vec(), b[add + 1..next].to_vec()]
        .into_iter()
        .all(|w| {
            w[0].mnemonic() == Mnemonic::Mov
                && r(w[0], 1) == Some(reg)
                && branch(w[1]) == Some(api.release)
                && w.iter().filter_map(|o| branch(*o)).count() == 3
                && w.iter().any(|o| branch(*o) == Some(api.retain))
        })
        || !b[prev + 1..n].iter().map(|op| op.word).eq(b[add + 1..next]
            .iter()
            .map(|op| op.word)
            .enumerate()
            .map(|(i, w)| {
                if branch(b[add + 1 + i]).is_some()
                    && branch(b[add + 1 + i]) == branch(b[prev + 1 + i])
                {
                    b[prev + 1 + i].word
                } else {
                    w
                }
            }))
        || !(19..29).contains(&who)
        || !(19..29).contains(&action)
    {
        return Err("相邻的分布式通知中心或清理状态不同".into());
    }
    let range = b[prev + 1].address..b[next].address;
    let mut c = Assembler::new(range.start as usize);
    load(&mut c, 8, api.marker);
    dynasm!(c;.arch aarch64;ldrb w8,[x8];cmp w8,b'm' as u32;b.ne >private;mov x0,X(who));
    addr(&mut c, 1, api.sso);
    dynasm!(c;.arch aarch64;bl extern api.register as usize;private:;mov x0,xzr;mov w1,wzr;bl extern a as usize;mov x4,x0;mov x0,X(reg));
    if let Some(s) = sel {
        dynasm!(c;.arch aarch64;mov x1,X(s));
    }
    dynasm!(c;.arch aarch64;mov x2,X(who);mov x3,X(action);mov x5,xzr;mov w6,4;bl extern add_call as usize;mov x0,X(reg));
    edits.push(region(image, range.clone(), c.finalize()?)?);
    edits.push(cleanup(image, init, range, b[add].address)?);
    Ok(edits)
}
