use std::{
    fs::{self, OpenOptions},
    io::{ErrorKind, Write},
    os::unix::fs::OpenOptionsExt,
    path::Path,
};

use objc2_foundation::{NSFileManager, NSURL};

use crate::{Result, install, progress::Progress, store};

fn script(source: &Path) -> Result<String> {
    let quote = |p: &std::ffi::OsStr| {
        p.to_str()
            .map(|s| s.replace('\'', "'\\''"))
            .ok_or("微信应用路径不是有效文字")
    };
    let parent = quote(source.parent().ok_or("入口缺少父目录")?.as_os_str())?;
    let app = quote(source.file_name().ok_or("找不到微信应用名称")?)?;
    Ok(format!(
        "#!/bin/sh\n'{parent}/'\"${{0##*/}}\"'.app/Contents/MacOS/../../../{app}/Contents/MacOS/WeChat' \"$@\" &\n"
    ))
}

pub fn create(target: &Path, entry: &Path, progress: &Progress) -> Result<()> {
    let source = install::bundle(target)?.canonicalize()?;
    let name = entry.file_stem().ok_or("入口缺少名称")?;
    let step = progress.activity("创建共存入口");
    step.detail(format!(
        "{} → {}",
        store::display(entry),
        store::display(&source)
    ));
    progress.check()?;
    let temporary = tempfile::tempdir_in(entry.parent().ok_or("入口缺少父目录")?)?;
    let app = temporary
        .path()
        .join(entry.file_name().ok_or("入口缺少名称")?);
    let binary = app.join("Contents/MacOS");
    fs::create_dir_all(&binary)?;
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o755)
        .open(binary.join(name))?
        .write_all(script(&source)?.as_bytes())?;
    let url = |p: &Path| NSURL::from_file_path(p).ok_or("无法读取应用路径");
    NSFileManager::defaultManager()
        .moveItemAtURL_toURL_error(&*url(&app)?, &*url(entry)?)
        .map_err(|error| error.to_string())?;
    step.finish(store::display(entry));
    Ok(())
}

pub fn exists(entry: &Path) -> Result<bool> {
    let name = entry
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or("入口缺少名称")?;
    let stem = name
        .strip_suffix(|c: char| c.is_ascii_uppercase())
        .filter(|s| !s.is_empty())
        .ok_or("入口缺少账号字母")?;
    let contents = entry.join("Contents");
    let directory = contents.join("MacOS");
    let binary = directory.join(name);
    for path in [entry, &contents, &directory, &binary] {
        match fs::symlink_metadata(path) {
            Err(e) if path == entry && e.kind() == ErrorKind::NotFound => return Ok(false),
            Ok(m) if path == binary && m.is_file() || path != binary && m.is_dir() => {}
            Err(e) => return Err(e.into()),
            _ => return Err(format!("{} 不是共存入口", store::display(entry)).into()),
        }
    }
    let source = entry
        .parent()
        .ok_or("入口缺少父目录")?
        .canonicalize()?
        .join(format!("{stem}.app"));
    if fs::read(binary)? != script(&source)?.as_bytes() {
        return Err(format!("{} 不是共存入口", store::display(entry)).into());
    }
    Ok(true)
}

pub fn remove(entry: &Path, progress: &Progress) -> Result<()> {
    if !exists(entry)? {
        return Err(format!("{} 不存在", store::display(entry)).into());
    }
    let step = progress.activity("删除共存入口");
    step.detail(store::display(entry));
    progress.check()?;
    fs::remove_dir_all(entry)?;
    step.finish(store::display(entry));
    Ok(())
}
