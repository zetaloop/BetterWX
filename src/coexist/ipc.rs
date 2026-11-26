use crate::{
    Result,
    feature::Edit,
    image::{ExceptionSite, Image, References, Symbols, objc},
};
use std::ops::Range;

mod arm64;
mod x64;

pub(super) struct Interface {
    canonical: u64,
    fmt: u64,
    marker: u64,
    send: u64,
    pid: u64,
    equal: u64,
    format: u64,
    name: u64,
    names: Vec<u64>,
    utf8: Vec<u64>,
    register: u64,
    release: u64,
    retain: u64,
    strlen: u64,
    text: Vec<u64>,
    sso: u64,
}

fn item(image: &Image<'_>, a: u64, b: Vec<u8>) -> Result<Edit> {
    let s = image.offset(a)?;
    Ok(Edit {
        range: s..s + b.len(),
        bytes: b,
    })
}

fn region(image: &Image<'_>, r: Range<u64>, mut b: Vec<u8>) -> Result<Edit> {
    let n = usize::try_from(r.end - r.start)?;
    if b.len() > n {
        return Err(format!("启动通知代码需要 {} 字节，可用 {n}", b.len()).into());
    }
    if image.architecture() == object::Architecture::Aarch64 {
        while b.len() < n {
            b.extend(0xd503201fu32.to_le_bytes());
        }
    } else {
        b.resize(n, 0x90);
    }
    item(image, r.start, b)
}

// Only the observer's one retained distributed center stays live across this range.
fn cleanup(image: &Image<'_>, f: &Range<u64>, area: Range<u64>, site: u64) -> Result<Edit> {
    let rows = image.exception_sites(f.start)?;
    let state = rows
        .iter()
        .find(|s| s.range.contains(&site))
        .ok_or("找不到启动通知登记的清理状态")?;
    if state.landing == 0 {
        return Err("通知中心没有对应的释放入口".into());
    }
    let mut parts = vec![];
    for s in &rows {
        if s.range.start < area.start {
            parts.push((
                s.range.start..s.range.end.min(area.start),
                s.landing,
                s.action,
            ));
        }
    }
    parts.push((area.clone(), state.landing, state.action));
    for s in &rows {
        if s.range.end > area.end {
            parts.push((
                s.range.start.max(area.end)..s.range.end,
                s.landing,
                s.action,
            ));
        }
    }
    ExceptionSite::table(
        f.start,
        rows.first().unwrap().record.start..rows.last().unwrap().record.end,
        parts,
    )
}

pub fn prepare(
    image: &Image<'_>,
    refs: &References,
    root: &Range<u64>,
    imports: &Symbols,
    marker: u64,
    sso: u64,
) -> Result<Vec<Edit>> {
    let chains = image.chained_pointers()?;
    let (s, st) = image.section("__stubs")?;
    let range = s..s + st.len() as u64;
    let arm = image.architecture() == object::Architecture::Aarch64;
    let import = |n| objc::import(imports, &range, n, true);
    let sel = |n| objc::selectors(image, chains, n);
    let (base, data) = image.section("__cfstring")?;
    let cf = |str: &std::ffi::CStr| -> Result<u64> {
        let mut vs = Vec::new();
        for (i, b) in data.as_chunks::<32>().0.iter().enumerate() {
            let o = base + i as u64 * 32;
            if u64::from_le_bytes(b[24..].try_into()?) == str.to_bytes().len() as u64
                && let Some(a) = objc::resolved(chains, o + 16, b[16..24].try_into()?)
                && image.data(a, str.to_bytes_with_nul().len()).ok()
                    == Some(str.to_bytes_with_nul())
            {
                vs.push(o);
            }
        }
        let [a] = vs[..] else {
            return Err(format!("无法唯一定位通知常量 {str:?}").into());
        };
        Ok(a)
    };
    let init = objc::method(image, chains, c"NotificationDelegate", c"initWithCallback:")?;
    let receive = objc::method(
        image,
        chains,
        c"NotificationDelegate",
        c"handleNotification:",
    )?;
    let funcs: std::collections::BTreeSet<_> = sel("handleNotification:")?
        .into_iter()
        .flat_map(|a| {
            refs.get(a)
                .into_iter()
                .flatten()
                .filter(|f| f.start != init.start)
                .map(|f| f.start)
        })
        .collect();
    let [register] = funcs.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法唯一定位命名通知订阅".into());
    };
    let api = Interface {
        canonical: cf(c"wechat_command_line")?,
        fmt: cf(c"%d")?,
        marker,
        send: objc::import(imports, &range, "_objc_msgSend", arm)?,
        pid: import("_getpid")?,
        equal: import("_CFEqual")?,
        format: sel("stringByAppendingFormat:")?[0],
        name: sel("name")?[0],
        names: sel("name")?,
        utf8: sel("stringWithUTF8String:")?,
        register,
        release: objc::import(imports, &range, "_objc_release", arm)?,
        strlen: import("_strlen")?,
        text: sel("UTF8String")?,
        retain: import("_objc_retainAutoreleasedReturnValue")?,
        sso,
    };
    let mut paths = vec![];
    for (_, t) in image.calls(root)? {
        if let Some(f) = image.function(t)?.filter(|f| f.start == t) {
            let calls = image.calls(&f)?;
            for (_, u) in &calls {
                if let Some(post) = image.function(*u)?.filter(|f| f.start == *u)
                    && image.calls(&post)?.iter().any(|&(_, t)| t == api.pid)
                {
                    paths.push((f.clone(), post));
                }
            }
        }
    }
    let [(sender, post)] = paths.as_slice() else {
        return Err("无法定位原生启动通知发送路径".into());
    };
    for (target, caller) in [(sender, root), (post, sender)] {
        let cs = refs
            .get(target.start)
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
        if cs != [caller] {
            return Err("启动命令发送器还有其他调用者".into());
        }
    }
    let mut edits = if arm {
        arm64::prepare(image, &api, sender, post, &init, &receive)?
    } else {
        x64::prepare(image, &api, sender, post, &init, &receive)?
    };
    let mut literal = vec![0; 24];
    let name = b"wechat_command_line";
    let i = usize::from(!arm);
    literal[i..i + name.len()].copy_from_slice(name);
    if arm {
        literal[23] = name.len() as u8;
    } else {
        literal[0] = (name.len() * 2) as u8;
    }
    edits.push(item(image, sso, literal)?);
    let ls = image.exception_sites(sender.start)?;
    if let (Some(h), Some(t)) = (ls.first(), ls.last()) {
        edits.push(ExceptionSite::table(
            sender.start,
            h.record.start..t.record.end,
            [(sender.clone(), 0, 0)],
        )?);
    }
    Ok(edits)
}
