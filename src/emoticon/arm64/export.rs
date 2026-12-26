use super::*;
use crate::image::{
    ExceptionSite,
    arm64::{Assembler, Op, argument, instructions, patch, pointer, value},
};
use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use niceasm::aarch64::{FlowKind, Mnemonic};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Api {
    pub md5: u64,
    pub key: u64,
    pub read: u64,
    pub format: u64,
    pub write: u64,
    pub string_drop: u64,
    pub shared_drop: u64,
    pub encoder: u64,
}
pub(super) fn api(
    image: &Image<'_>,
    refs: &References,
    found: &Functions,
    worker: &Range<u64>,
) -> Result<Api> {
    let named = |k: &str| unique(found[k].values().cloned().collect(), k);
    let imports = image.imports()?;
    let (stub, bytes) = image.section("__stubs")?;
    let stubs = stub..stub + bytes.len() as u64;
    let cast = unique(
        imports
            .get("___dynamic_cast")
            .into_iter()
            .flatten()
            .copied()
            .filter(|p| stubs.contains(p))
            .collect(),
        "消息类型转换",
    )?;
    let types = |r: &Range<u64>| -> Result<BTreeSet<(u64, u64)>> {
        image
            .calls(r)?
            .into_iter()
            .filter(|(_, t)| *t == cast)
            .map(|(pc, _)| Ok((image.literal(r, pc, 1)?, image.literal(r, pc, 2)?)))
            .collect()
    };
    let meta = named(INFO)?;
    let typeset = types(&meta)?;
    let rs = typeset
        .iter()
        .flat_map(|(_, t)| refs.get(*t).into_iter().flatten())
        .map(|r| (r.start, r))
        .collect::<BTreeMap<_, _>>();
    let md5 = unique(
        rs.into_values()
            .filter_map(|r| {
                let calls = image.calls(r).ok()?;
                (calls.first()?.1 == cast
                    && calls.iter().filter(|(_, t)| *t == cast).count() == typeset.len()
                    && types(r).ok()? == typeset)
                    .then_some(r.start)
            })
            .collect(),
        "表情消息摘要",
    )?;
    let wrap = named(BUFFER)?;
    let calls = image.calls(&wrap)?;
    let b = instructions(image, &wrap)?;
    let read_call = unique(
        calls
            .iter()
            .filter(|(_, t)| found[READ].contains_key(t))
            .copied()
            .collect(),
        "表情管理器读取",
    )?;
    let offset = |pc| (pc - wrap.start) as usize / 4;
    let keyslot = pointer(&b, offset(read_call.0), 1)?;
    let key = unique(
        calls
            .into_iter()
            .take_while(|(pc, _)| *pc < read_call.0)
            .filter(|(pc, _)| pointer(&b, offset(*pc), 8).is_ok_and(|s| s == keyslot))
            .map(|(_, t)| t)
            .collect(),
        "缓存密钥",
    )?;
    let read = named(SYNC_READ)?.start;
    let mut formats = BTreeSet::new();
    for (_, t) in image.calls(&named(FORMAT)?)? {
        let Some(r) = image.function(t)? else {
            continue;
        };
        if r.start != t {
            continue;
        }
        let b = instructions(image, &r)?;
        if b.windows(2).any(|w| {
            w[0].mnemonic() == Mnemonic::LDRB
                && w[0].memory().is_some_and(|s| s.base == 0 && s.offset == 1)
                && w[1].word() & 0xfffffc1f == 0x7103601f
        }) && b.iter().any(|op| op.word() & 0xfffffc1f == 0x7103fc1f)
        {
            formats.insert(t);
        }
    }
    let format = unique(formats.into_iter().collect(), "图片文件头识别")?;
    let mut writes = BTreeSet::new();
    for r in found[WRITE].values() {
        let b = instructions(image, r)?;
        let head = &b[..b
            .iter()
            .position(|op| op.call_target().is_some())
            .unwrap_or(b.len())];
        if head.iter().any(|op| {
            op.mnemonic() == Mnemonic::STR
                && op.reg(0) == Some(2)
                && op.memory().is_some_and(|s| matches!(s.base, 29 | 31))
        }) && image
            .calls(r)?
            .iter()
            .any(|(_, t)| found[WRITE].contains_key(t))
            && b.iter().any(|op| {
                op.mnemonic() == Mnemonic::LDRSB && op.memory().is_some_and(|s| s.offset == 23)
            })
        {
            writes.insert(r.start);
        }
    }
    let write = unique(writes.into_iter().collect(), "文件缓冲写入")?;
    let b = instructions(image, worker)?;
    let ret = b
        .iter()
        .position(|op| op.mnemonic() == Mnemonic::RET)
        .ok_or("复制函数缺少返回")?;
    let term = |name: &str| {
        unique(
            imports
                .get(name)
                .into_iter()
                .flatten()
                .copied()
                .filter(|p| stubs.contains(p))
                .collect(),
            name,
        )
    };
    let resume = term("__Unwind_Resume")?;
    let cleanup = b
        .iter()
        .rposition(|op| op.instruction().branch_target() == Some(resume))
        .ok_or("缺少复制异常展开")?;
    let shared_drop = b[ret..cleanup]
        .iter()
        .rev()
        .find_map(Op::call_target)
        .ok_or("缺少复制结果析构")?;
    let mut strings = BTreeSet::new();
    for (_, t) in image.calls(worker)? {
        let Some(r) = image.function(t)? else {
            continue;
        };
        if r.start != t {
            continue;
        }
        let b = instructions(image, &r)?;
        if b.first().is_some_and(|op| {
            op.mnemonic() == Mnemonic::LDRSB
                && op.memory().is_some_and(|s| s.base == 0 && s.offset == 23)
        }) && image
            .calls(&r)?
            .iter()
            .map(|(_, t)| *t)
            .eq([term("__ZdlPvm")?])
        {
            strings.insert(t);
        }
    }
    let string_drop = unique(strings.into_iter().collect(), "复制字符串析构")?;
    let convert = named(CONVERT)?;
    let b = instructions(image, &convert)?;
    let encoder = unique(
        image
            .calls(&convert)?
            .into_iter()
            .filter(|(pc, _)| value(&b, ((pc - convert.start) / 4) as usize, 1) == Some(3))
            .map(|(_, t)| t)
            .collect(),
        "贴图编码器",
    )?;
    Ok(Api {
        md5,
        key,
        read,
        format,
        write,
        string_drop,
        shared_drop,
        encoder,
    })
}

#[allow(clippy::useless_conversion)]
pub(super) fn schedule(image: &Image<'_>, range: &Range<u64>) -> Result<Vec<Edit>> {
    let b = instructions(image, range)?;
    let calls = image.calls(range)?;
    let [(path, _), (exists, _), ..] = calls.as_slice() else {
        return Err("找不到复制路径检查".into());
    };
    let index = |a: u64| ((a - range.start) / 4) as usize;
    let gate = b[index(*exists) + 1];
    let failure = gate.instruction().branch_target().ok_or("缺少无路径分支")?;
    if gate.word() & 0xfff8001f != 0x36000000 {
        return Err("无法识别复制路径检查".into());
    }
    let success = gate.ip() + 4;
    let base = unique(
        b[..index(*path)]
            .iter()
            .filter(|op| op.mnemonic() == Mnemonic::MOV && op.reg(1) == Some(0))
            .filter_map(|op| op.reg(0))
            .collect(),
        "复制任务保存对象",
    )?;
    let arg = b[crate::image::arm64::argument(&b, index(*path), 0)?];
    let slot = arg
        .adjustment()
        .filter(|_| arg.mnemonic() == Mnemonic::ADD)
        .ok_or("找不到消息参数偏移")?;
    if slot.base != 0 {
        return Err("找不到消息对象基址".into());
    }
    let offset = i32::try_from(slot.offset)? + 8;
    let result_end = index(failure) - 1;
    let end = b[result_end]
        .instruction()
        .branch_target()
        .ok_or("缺少成功任务返回")?;
    let begin = b[..result_end]
        .iter()
        .rposition(|op| {
            op.mnemonic() == Mnemonic::CBZ && op.instruction().branch_target() == Some(end)
        })
        .ok_or("找不到原生所有权清理")?;
    let reg = b[begin].reg(0).ok_or("找不到结果所有者")?;
    let owner = unique(
        b[index(success)..begin]
            .iter()
            .filter(|op| op.mnemonic() == Mnemonic::STP && op.reg(1) == Some(reg))
            .filter_map(|op| op.memory().filter(|s| s.base == 31))
            .map(|s| s.offset)
            .collect(),
        "复制结果临时所有者",
    )?;
    let release = b[result_end - 1]
        .instruction()
        .branch_target()
        .ok_or("缺少任务引用释放")?;
    let ret = b
        .iter()
        .position(|op| op.mnemonic() == Mnemonic::RET)
        .ok_or("缺少任务返回")?;
    let drop = unique(
        calls
            .iter()
            .filter(|(pc, _)| {
                *pc > b[ret].ip()
                    && pointer(&b, index(*pc), 0).is_ok_and(|s| s.base == 31 && s.offset == owner)
            })
            .filter_map(|(_, t)| {
                let r = image.function(*t).ok()??;
                let ops = instructions(image, &r).ok()?;
                (ops.iter()
                    .any(|op| op.instruction().branch_target() == Some(release))
                    && ops
                        .iter()
                        .any(|op| op.memory().is_some_and(|s| s.base == 0 && s.offset == 8)))
                .then_some(*t)
            })
            .collect(),
        "复制结果原生析构",
    )?;
    let cleanup = b[begin].ip();
    let test = cleanup + 12;
    let mut c = Assembler::new(cleanup as usize);
    dynasm!(c; .arch aarch64
        ; add x0, sp, owner as u32
        ; bl extern drop as usize
        ; b extern end as usize
        ; ldp w8, w9, [X(base), offset]
        ; cmp w8, 47
        ; b.eq extern success as usize
        ; cmp w8, 49
        ; ccmp w9, 8, 0, eq
        ; b.eq extern success as usize
        ; b extern failure as usize
    );
    let mut pred = Assembler::new(gate.ip() as usize);
    dynasm!(pred; .arch aarch64; tbz w0, 0, extern test as usize);
    if b[result_end].instruction().flow().kind != FlowKind::DirectJump {
        return Err("缺少成功任务延续点".into());
    }
    Ok(vec![
        patch(image, gate.ip()..success, pred)?,
        patch(image, cleanup..failure, c)?,
    ])
}

pub(super) fn filename(image: &Image<'_>, f: &Range<u64>) -> Result<Vec<Edit>> {
    let body = instructions(image, f)?;
    let i = unique(
        body.windows(8)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[2].mnemonic() == Mnemonic::CMP
                    && w[3].instruction().branch_target().is_some()
                    && w[4].word() == 0xf1000d1f
                    && w[5].word() & 0xff00001f == 0x54000000
                    && w[6].word() == 0xf100ad1f
                    && w[7].word() & 0xff00001f == 0x54000001
                    && value(&body, i + 2, 9) == Some((6u64 << 32) | 48))
                .then_some(i)
            })
            .collect(),
        "文件名消息分类",
    )?;
    let low = body[i].ip();
    let high = body[i + 3]
        .instruction()
        .branch_target()
        .ok_or("文件分类目标")?;
    let j = ((high - f.start) / 4) as usize;
    let pic = body[i + 5]
        .instruction()
        .branch_target()
        .ok_or("图片命名")?;
    let other = body[i + 7]
        .instruction()
        .branch_target()
        .ok_or("文件名分派")?;
    let file = body[j + 3]
        .instruction()
        .branch_target()
        .ok_or("附件命名")?;
    if value(&body, j + 2, 9) != Some((6u64 << 32) | 49)
        || value(&body, j + 6, 9) != Some((130u64 << 32) | 49)
        || body[j + 7].instruction().branch_target() != Some(other)
    {
        return Err("附件消息分类不同".into());
    }
    let mut c = Assembler::new(low as usize);
    dynasm!(c; .arch aarch64
        ; cmp w8, 49
        ; b.eq extern high as usize
        ; cmp w8, 47
        ; b.eq extern pic as usize
        ; cmp w8, 3
        ; b.eq extern pic as usize
        ; cmp w8, 43
        ; b.ne extern other as usize
    );
    let mut sub = Assembler::new(high as usize);
    dynasm!(sub; .arch aarch64
        ; lsr x8, x8, 32
        ; cmp w8, 8
        ; b.eq extern pic as usize
        ; cmp w8, 6
        ; b.eq extern file as usize
        ; cmp w8, 130
        ; b.ne extern other as usize
    );
    Ok(vec![
        patch(image, low..low + 32, c)?,
        patch(image, high..high + 32, sub)?,
    ])
}

#[allow(clippy::useless_conversion)]
pub(super) fn clipboard(image: &Image<'_>, f: &Range<u64>, kind: i64) -> Result<Vec<Edit>> {
    let b = instructions(image, f)?;
    let first = b
        .iter()
        .position(|op| op.call_target().is_some())
        .ok_or("缺少复制消息类型查询")?;
    let flag = b[first + 1]
        .reg(0)
        .filter(|_| b[first + 1].mnemonic() == Mnemonic::MOV && b[first + 1].reg(1) == Some(0))
        .ok_or("找不到剪贴板格式标记")?;
    let this = unique(
        b[..first]
            .iter()
            .filter(|op| op.mnemonic() == Mnemonic::MOV && op.reg(1) == Some(0))
            .filter_map(|op| op.reg(0))
            .collect(),
        "剪贴板聊天项",
    )?;
    let mark = b
        .iter()
        .position(|op| {
            matches!(op.mnemonic(), Mnemonic::STRB | Mnemonic::STURB) && op.reg(0) == Some(flag)
        })
        .ok_or("缺少图片标记存储")?;
    let i = unique(
        b[..mark]
            .windows(6)
            .enumerate()
            .filter_map(|(i, w)| {
                (w[0].mnemonic() == Mnemonic::CBZ
                    && w[3].mnemonic() == Mnemonic::LDADD
                    && w[4].mnemonic() == Mnemonic::LDR
                    && w[5].mnemonic() == Mnemonic::CBZ
                    && w[0].instruction().branch_target() == w[5].instruction().branch_target())
                .then_some(i)
            })
            .collect(),
        "复制结果引用交接",
    )?;
    let source = b[i - 2].memory().ok_or("复制结果来源")?;
    let dest = b[i - 1].memory().ok_or("复制结果存储")?;
    let control = b[i + 4].memory().ok_or("复制结果控制块")?;
    let end = b[i].instruction().branch_target().ok_or("复制结果延续点")?;
    if source.base != 31
        || dest.base != 31
        || source.offset == dest.offset
        || control.offset != source.offset + 8
        || control.base != source.base
        || !matches!(
            (b[i - 2].mnemonic(), b[i - 1].mnemonic()),
            (Mnemonic::LDP, Mnemonic::STP) | (Mnemonic::LDR, Mnemonic::STR)
        )
        || !b[i..((end - f.start) / 4) as usize]
            .iter()
            .any(|op| op.mnemonic() == Mnemonic::LDADDAL)
    {
        return Err("消息引用转移不一致".into());
    }
    // The destination owns the same reference; the temporary was immediately destroyed.
    let from = b[i].ip();
    let mut c = Assembler::new(from as usize);
    dynasm!(c; .arch aarch64
        ; ldr w8, [X(this), kind as u32]
        ; cmp w8, 22
        ; cset w8, eq
        ; orr W(flag), W(flag), w8
        ; b extern end as usize
    );
    Ok(vec![patch(image, from..from + 20, c)?])
}

#[allow(clippy::useless_conversion)]
pub(super) fn worker(
    image: &Image<'_>,
    f: &Range<u64>,
    filename: u64,
    extension: u64,
    image_copy: u64,
    api: &Api,
    map: &BTreeMap<u64, u64>,
) -> Result<Vec<Edit>> {
    let b = instructions(image, f)?;
    let calls = image.calls(f)?;
    let index = |pc: u64| ((pc - f.start) / 4) as usize;
    let named = |addr| -> Result<usize> {
        unique(
            calls
                .iter()
                .filter(|(_, t)| *t == addr)
                .map(|(pc, _)| index(*pc))
                .collect(),
            "复制资源调用",
        )
    };
    let name = named(filename)?;
    let ext = named(extension)?;
    let check = index(calls[0].0);
    let utf = calls[1].1;
    let suffix = pointer(&b, name, 1)?;
    let dest = pointer(&b, name, 8)?;
    let key = pointer(&b, ext, 1)?;
    let native = unique(
        calls
            .iter()
            .filter(|(pc, _)| *pc > b[name].ip() && value(&b, index(*pc), 6) == Some(92))
            .map(|(pc, _)| index(*pc))
            .collect(),
        "复制源文件",
    )?;
    let buf = pointer(&b, native, 5)?;
    let wrap = |i: usize, r| -> Result<(u8, u32)> {
        let arg = b[argument(&b, i, r)?];
        let slot = arg
            .adjustment()
            .filter(|_| arg.mnemonic() == Mnemonic::ADD)
            .ok_or("缺少复制对象字段")?;
        Ok((slot.base, u32::try_from(slot.offset)?))
    };
    let (capture, source) = wrap(native, 0)?;
    let (_, message) = wrap(name, 0)?;
    let hold = b[..check]
        .iter()
        .position(|op| {
            op.mnemonic() == Mnemonic::STP
                && op.memory().is_some_and(|s| s.base == 0)
                && op.reg(0) == Some(31)
        })
        .ok_or("复制结果未交接")?;
    let owner = b[hold - 1].memory().ok_or("缺少结果所有权暂存")?;
    let pair = (b[hold - 1].mnemonic() == Mnemonic::STP).then(|| b[hold - 1].word());
    let pre = argument(&b, check, 0)?;
    let ok = b[native + 1..]
        .iter()
        .position(|o| o.mnemonic() == Mnemonic::CBZ && o.word() >> 31 == 0)
        .ok_or("缺少复制成功判断")?
        + native
        + 1;
    let existing = |pc| map.get(&pc).copied().ok_or("复制路径未对应原生函数");
    let success = existing(b[ok + 1].ip())?;
    let failed_pc = b[ok]
        .instruction()
        .branch_target()
        .ok_or("缺少复制失败路径")?;
    let failed = existing(failed_pc)?;
    let suffix_pc = calls
        .iter()
        .find(|(pc, t)| *pc >= failed_pc && *t == api.string_drop)
        .ok_or("缺少复制目标清理")?
        .0
        + 4;
    let no_name = existing(suffix_pc)?;
    let ordinary = existing(b[name + 1].ip())?;
    let mut c = Assembler::new(f.start as usize);
    for op in &b[..pre] {
        c.push_u32(op.word());
    }
    dynasm!(c; .arch aarch64
        ; mov x19, x0
        ; movn w20, 0
    );
    buf.address(&mut c, 8);
    dynasm!(c; .arch aarch64
        ; stp xzr, xzr, [x8]
        ; ldp w8, w9, [x19, (message+8)as i32]
        ; cmp w8, 47
        ; b.eq >sticker
        ; cmp w8, 49
        ; ccmp w9, 8, 0, eq
        ; b.eq >sticker
        ; add x0, x19, message
        ; bl extern calls[0].1 as usize
        ; cbz w0, >name
    );
    dest.address(&mut c, 8);
    dynasm!(c; .arch aarch64
        ; add x0, x19, source
        ; bl extern utf as usize
        ; b >input
    );
    dynasm!(c; .arch aarch64
        ; sticker:
        ; mov w20, 0
    );
    dest.address(&mut c, 8);
    dynasm!(c; .arch aarch64
        ; add x0, x19, message
        ; bl extern api.md5 as usize
    );
    dynasm!(c; .arch aarch64
        ; input:
        ; tbz w20, 31, >decrypt
    );
    key.address(&mut c, 1);
    dynasm!(c; .arch aarch64
        ; adr x9, >table
        ; ldr x8, [x9, 8]
        ; str x8, [x1]
        ; mov w8, 4
        ; strb w8, [x1, 23]
    );
    suffix.address(&mut c, 8);
    dest.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern extension as usize
        ; b >release
    );
    dynasm!(c; .arch aarch64; decrypt:);
    dest.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; ldrsb x8, [x0, 23]
        ; tbz x8, 63, >size
        ; ldr x8, [x0, 8]
        ; size:
        ; cbz x8, >release
    );
    key.address(&mut c, 8);
    dynasm!(c; .arch aarch64; bl extern api.key as usize);
    buf.address(&mut c, 8);
    dest.address(&mut c, 0);
    key.address(&mut c, 1);
    dynasm!(c; .arch aarch64
        ; mov x2, 0
        ; bl extern api.read as usize
    );
    key.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern api.string_drop as usize
        ; release:
    );
    dest.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern api.string_drop as usize
        ; tbnz w20, 31, >name
    );
    buf.load(&mut c, 21);
    dynasm!(c; .arch aarch64
        ; cbz x21, >invalid
        ; ldrsb x22, [x21, 23]
        ; mov x0, x21
        ; tbz x22, 63, >length
        ; ldp x0, x22, [x21]
        ; length:
        ; cmp x22, 12
        ; b.lo >invalid
        ; bl extern api.format as usize
        ; sub w8, w0, 1
        ; cmp w8, 7
        ; b.ls >known
        ; ldrsb x8, [x21, 23]
        ; ldr x9, [x21]
        ; cmp x8, 0
        ; csel x9, x9, x21, mi
        ; ldr w8, [x9]
        ; mov w10, 0x4947
        ; movk w10, 0x3846, LSL 16
        ; cmp w8, w10
        ; b.ne >invalid
        ; ldrh w8, [x9, 4]
        ; mov w10, 0x6137
        ; cmp w8, w10
        ; add w10, w10, 2
        ; ccmp w8, w10, 4, ne
        ; b.ne >invalid
        ; mov w0, 0
        ; known:
        ; cmp w0, 7
        ; cset w20, eq
        ; adr x9, >table
        ; ldr x9, [x9, w0, UXTW 3]
    );
    suffix.address(&mut c, 8);
    dynasm!(c; .arch aarch64
        ; str x9, [x8]
        ; lsr x9, x9, 56
        ; strb w9, [x8, 23]
        ; b >name
        ; invalid:
    );
    buf.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern api.shared_drop as usize
        ; b >empty
        ; name:
    );
    dest.address(&mut c, 8);
    dynasm!(c; .arch aarch64; add x0, x19, message);
    suffix.address(&mut c, 1);
    dynasm!(c; .arch aarch64
        ; bl extern filename as usize
        ; tbnz w20, 31, >ordinary
    );
    dest.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; mov x1, x21
        ; mov w2, 1
        ; bl extern api.write as usize
        ; cmp x22, w0, SXTW
        ; cset w22, eq
        ; b.ne >done
        ; cbz w20, >done
    );
    dest.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; mov x1, x0
        ; mov w2, 92
        ; mov w3, 1
        ; bl extern image_copy as usize
        ; mov w22, w0
        ; done:
    );
    buf.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern api.shared_drop as usize
        ; cmp w22, 0
    );
    let reload = |c: &mut Assembler| {
        if let Some(w) = pair {
            c.push_u32(w | 0x00400000);
        }
    };
    reload(&mut c);
    dynasm!(c; .arch aarch64
        ; b.ne extern success as usize
        ; b extern failed as usize
        ; empty:
    );
    reload(&mut c);
    dynasm!(c; .arch aarch64
        ; b extern no_name as usize
        ; ordinary:
    );
    if capture != 19 {
        dynasm!(c; .arch aarch64; mov X(capture), x19);
    }
    reload(&mut c);
    dynasm!(c; .arch aarch64; b extern ordinary as usize);
    let here = |c: &Assembler| f.start + c.offset().0 as u64;
    let hk = here(&c);
    dynasm!(c; .arch aarch64; mov x19, x0);
    key.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern api.string_drop as usize
        ; b >tmp
    );
    let ht = here(&c);
    dynasm!(c; .arch aarch64
        ; mov x19, x0
        ; tmp:
    );
    dest.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern api.string_drop as usize
        ; b >suffix
    );
    let hn = here(&c);
    dynasm!(c; .arch aarch64; mov x19, x0);
    buf.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern api.shared_drop as usize
        ; b >suffix
    );
    let hp = here(&c);
    dynasm!(c; .arch aarch64; mov x19, x0);
    buf.address(&mut c, 0);
    dynasm!(c; .arch aarch64; bl extern api.shared_drop as usize);
    dest.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern api.string_drop as usize
        ; b >suffix
    );
    let hs = here(&c);
    dynasm!(c; .arch aarch64
        ; mov x19, x0
        ; suffix:
    );
    suffix.address(&mut c, 0);
    dynasm!(c; .arch aarch64; bl extern api.string_drop as usize);
    owner.address(&mut c, 0);
    dynasm!(c; .arch aarch64
        ; bl extern api.shared_drop as usize
        ; mov x0, x19
    );
    let resume = calls.last().ok_or("复制异常恢复缺失")?.1;
    dynasm!(c; .arch aarch64
        ; bl extern resume as usize
        ; table:
    );
    let end = c.offset().0;
    for ext in [
        ".gif", ".jpg", ".png", ".tiff", ".bmp", ".heic", ".heif", ".gif", ".webp",
    ] {
        let mut data = [0; 8];
        data[..ext.len()].copy_from_slice(ext.as_bytes());
        data[7] = ext.len() as u8;
        c.extend(data);
    }
    let bytes = c.finalize()?;
    if bytes.len() as u64 > f.end - f.start {
        return Err(format!(
            "复制任务需要 {} 字节，可用 {}",
            bytes.len(),
            f.end - f.start
        )
        .into());
    }
    let mut groups: Vec<(Range<u64>, u64)> = vec![];
    let labels = [
        (calls[0].1, hs),
        (utf, hs),
        (api.md5, hs),
        (extension, ht),
        (api.key, ht),
        (api.read, hk),
        (api.format, hn),
        (filename, hn),
        (api.write, hp),
        (image_copy, hp),
        (resume, 0),
    ];
    for (i, word) in bytes[..end].as_chunks::<4>().0.iter().enumerate() {
        let pc = f.start + i as u64 * 4;
        let w = u32::from_le_bytes(*word);
        if w >> 26 != 37 {
            continue;
        }
        let t = pc.wrapping_add_signed(i64::from(((w << 6) as i32) >> 4));
        let Some((_, l)) = labels.iter().find(|(a, _)| *a == t) else {
            continue;
        };
        if let Some((r, prev)) = groups.last_mut()
            && prev == l
        {
            r.end = pc + 4;
        } else {
            groups.push((pc..pc + 4, *l));
        }
    }
    let off = image.offset(f.start)?;
    let mut edits = vec![Edit {
        range: off..off + bytes.len(),
        bytes,
    }];
    let sites = image.exception_sites(f.start)?;
    let start = sites.first().ok_or("复制任务缺少异常记录")?.record.start;
    let end = sites.last().unwrap().record.end;
    edits.push(ExceptionSite::table(
        f.start,
        start..end,
        groups.into_iter().map(|(r, pad)| (r, pad, 0)),
    )?);
    Ok(edits)
}
