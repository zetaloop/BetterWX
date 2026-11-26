use std::{collections::BTreeSet, ops::Range};

use crate::{
    Result,
    feature::Edit,
    image::{Image, References, Symbols},
};

mod arm64;
mod route;
mod x64;

pub struct Lock {
    pub file: u64,
    pub descriptor: i64,
    pub close: u64,
    pub close_site: u64,
    pub fcntl: u64,
    pub edits: Vec<Edit>,
}

pub fn prepare(
    image: &Image<'_>,
    function: &Range<u64>,
    references: &References,
    imports: &Symbols,
    marker: u64,
) -> Result<Lock> {
    let api = imports.get("_fcntl").ok_or("找不到 fcntl")?;
    let backends: BTreeSet<_> = api
        .iter()
        .flat_map(|site| references.get(*site).into_iter().flatten())
        .map(|r| r.start)
        .collect();
    let calls = image.calls(function)?;
    let mut paths = Vec::new();
    for &(site, target) in &calls {
        let Some(wrapper) = image.function(target)?.filter(|r| r.start == target) else {
            continue;
        };
        for (_, backend) in image.calls(&wrapper)? {
            if backends.contains(&backend)
                && let Some(worker) = image.function(backend)?.filter(|r| r.start == backend)
            {
                for (syscall, fcntl) in image.calls(&worker)? {
                    if api.contains(&fcntl) {
                        paths.push((site, worker.clone(), syscall, fcntl));
                    }
                }
            }
        }
    }
    let [(site, worker, syscall, fcntl)] = paths.as_slice() else {
        return Err("无法唯一定位实例文件锁调用".into());
    };
    let file = image.literal(function, *site, 0)?;
    let close = calls
        .iter()
        .copied()
        .filter(|(pc, _)| *pc > *site && image.literal(function, *pc, 0).ok() == Some(file))
        .collect::<Vec<_>>();
    let [(close_site, close)] = close[..] else {
        return Err("无法唯一定位实例锁文件关闭调用".into());
    };
    let (descriptor, edits) = match image.architecture() {
        object::Architecture::Aarch64 => {
            arm64::acquire(image, function, *site, file, marker, worker, *syscall)?
        }
        object::Architecture::X86_64 => {
            x64::acquire(image, function, *site, file, marker, worker, *syscall)?
        }
        _ => return Err("无法分析该架构的实例锁".into()),
    };
    Ok(Lock {
        file,
        descriptor,
        close,
        close_site,
        fcntl: *fcntl,
        edits,
    })
}
