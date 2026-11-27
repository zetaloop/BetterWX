use std::ops::Range;

use crate::{
    Result,
    feature::Edit,
    image::{ExceptionSite, Image, Symbols, objc},
};

mod arm64;
mod x64;

struct Api {
    keys: u64,
    task: u64,
    info: u64,
    random: u64,
    data: u64,
    autorelease: u64,
    store: u64,
}

type Call = (u64, u64);

struct Shape {
    area: Range<u64>,
    first: Option<(u64, u64, Call)>,
    last: (u64, u64),
    destructor: u64,
}

struct Code {
    entry: Edit,
    body: Edit,
    states: Vec<(u64, Option<u64>)>,
}

fn edit(image: &Image<'_>, address: u64, bytes: Vec<u8>) -> Result<Edit> {
    let start = image.offset(address)?;
    Ok(Edit {
        range: start..start + bytes.len(),
        bytes,
    })
}

fn unwind(
    image: &Image<'_>,
    function: u64,
    area: &Range<u64>,
    states: &[(u64, Option<u64>)],
) -> Result<Edit> {
    let rows = image.exception_sites(function)?;
    let records =
        rows.first().ok_or("缺少登录回调异常表")?.record.start..rows.last().unwrap().record.end;
    if rows.iter().any(|s| area.contains(&s.landing)) {
        return Err("登录回调清理入口位于改写范围内".into());
    }
    let mut parts: Vec<(Range<u64>, u64, u64)> = Vec::new();
    let mut add = |r: Range<u64>, landing: u64, action: u64| {
        if !r.is_empty() {
            if let Some((prev, l, a)) = parts.last_mut()
                && prev.end == r.start
                && *l == landing
                && *a == action
            {
                prev.end = r.end;
            } else {
                parts.push((r, landing, action));
            }
        }
    };
    for s in &rows {
        add(
            s.range.start..s.range.end.min(area.start),
            s.landing,
            s.action,
        );
    }
    for (i, &(start, origin)) in states.iter().enumerate() {
        let (landing, action) = if let Some(at) = origin {
            let s = rows
                .iter()
                .find(|s| s.range.contains(&at))
                .ok_or("缺少原生对象清理状态")?;
            (s.landing, s.action)
        } else {
            (0, 0)
        };
        add(
            start..states.get(i + 1).map_or(area.end, |s| s.0),
            landing,
            action,
        );
    }
    for s in &rows {
        add(
            s.range.start.max(area.end)..s.range.end,
            s.landing,
            s.action,
        );
    }
    ExceptionSite::table(function, records, parts)
}

pub fn prepare(
    image: &Image<'_>,
    login: &Range<u64>,
    logout: &Range<u64>,
    keys: [u64; 2],
    imports: &Symbols,
) -> Result<Vec<Edit>> {
    if keys[1] != keys[0] + 8 {
        return Err("通知字典键指针未相邻存放".into());
    }
    let arm = image.architecture() == object::Architecture::Aarch64;
    let width = if arm { 4 } else { 5 };
    let (base, stubs) = image.section("__stubs")?;
    let stub = |s| objc::import(imports, &(base..base + stubs.len() as u64), s, true);
    let api = Api {
        keys: keys[0],
        task: objc::import(
            imports,
            &(base..base + stubs.len() as u64),
            "_mach_task_self_",
            false,
        )?,
        info: stub("_task_info")?,
        random: stub("_arc4random_buf")?,
        data: stub("_CFDataCreate")?,
        autorelease: stub("_objc_autorelease")?,
        store: stub("_objc_setAssociatedObject")?,
    };
    let calls = image.calls(login)?;
    // Both locals are destroyed on the normal path, with the Qt login signal between them.
    let mut pairs = calls.windows(8).filter(|w| {
        w[1].1 == w[5].1
            && w[2].1 == w[6].1
            && w[3].1 == w[7].1
            && w[1].1 != w[2].1
            && w[2].1 != w[3].1
    });
    let pair = pairs
        .next()
        .filter(|_| pairs.next().is_none())
        .ok_or("无法唯一定位登录回调的两次对象释放")?;
    let frees = [pair[1].1, pair[2].1, pair[3].1];
    let mut candidates: Vec<(u64, Vec<u64>)> = Vec::new();
    let tail = &calls[calls.partition_point(|c| c.0 <= pair[7].0)..];
    for &(pc, dtor) in tail {
        if let Some((_, sites)) = candidates.iter_mut().find(|(t, _)| *t == dtor) {
            sites.push(pc);
        } else if let Some(f) = image.function(dtor)?.filter(|f| f.start == dtor)
            && image.calls(&f)?.iter().take(3).map(|c| c.1).eq(frees)
        {
            candidates.push((dtor, vec![pc]));
        }
    }
    let [(dtor, sites)] = candidates.as_slice() else {
        return Err("无法唯一定位登录对象的原生析构".into());
    };
    let [a, b] = sites[..] else {
        return Err("登录对象的异常析构不成对".into());
    };
    let shape = Shape {
        area: pair[0].0 + width..pair[7].0 + width,
        first: Some((a, pair[1].0, pair[4])),
        last: (b, pair[5].0),
        destructor: *dtor,
    };
    let off = image.calls(logout)?;
    let mut drops = off
        .windows(3)
        .filter(|w| w.iter().map(|c| c.1).eq(frees))
        .rev();
    let last = drops.next().ok_or("找不到登出回调的对象释放")?;
    let prev = drops.next().ok_or("找不到登出对象的初始读取")?;
    let area = prev[2].0 + width..last[2].0 + width;
    let mut edits = Vec::new();
    for (f, on) in [(login, true), (logout, false)] {
        let encode = if arm { arm64::encode } else { x64::encode };
        let (span, code) = if on {
            (shape.area.clone(), encode(image, &api, f, &shape, None)?)
        } else {
            let shape = Shape {
                area: area.clone(),
                destructor: *dtor,
                first: None,
                last: (0, last[0].0),
            };
            let sites = off
                .iter()
                .filter(|c| c.0 >= area.end && c.1 == *dtor)
                .map(|c| c.0)
                .collect::<Vec<_>>();
            (area.clone(), encode(image, &api, f, &shape, Some(&sites))?)
        };
        let used = code.body.bytes.len();
        let room = span.end - span.start;
        if used as u64 > room {
            return Err(format!("通知登录标记需要 {used} 字节，可用 {room}").into());
        }
        edits.push(unwind(image, f.start, &span, &code.states)?);
        edits.extend([code.entry, code.body]);
    }
    Ok(edits)
}
