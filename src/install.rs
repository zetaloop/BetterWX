use std::path::{Path, PathBuf};

use crate::Result;

#[cfg(windows)]
fn directory() -> Result<Option<PathBuf>> {
    use std::io::ErrorKind;

    use winreg::{RegKey, enums::HKEY_CURRENT_USER};

    let key = match RegKey::predef(HKEY_CURRENT_USER).open_subkey("Software\\Tencent\\Weixin") {
        Ok(key) => key,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    Ok(Some(PathBuf::from(
        key.get_value::<String, _>("InstallPath")?,
    )))
}

#[cfg(not(any(windows, target_os = "macos")))]
fn directory() -> Result<Option<PathBuf>> {
    Ok(None)
}

#[cfg(not(target_os = "macos"))]
pub fn scan() -> Result<Vec<PathBuf>> {
    let Some(directory) = directory()? else {
        return Ok(Vec::new());
    };
    versions(&directory)
}

#[cfg(target_os = "macos")]
pub fn scan() -> Result<Vec<PathBuf>> {
    use objc2_app_kit::NSWorkspace;
    use objc2_foundation::ns_string;

    let applications = NSWorkspace::sharedWorkspace()
        .URLsForApplicationsWithBundleIdentifier(ns_string!("com.tencent.xinWeChat"));
    let mut versions = Vec::new();
    for application in applications.iter() {
        let path = application.to_file_path().ok_or("无法读取应用路径")?;
        let target = path.join("Contents/Resources/wechat.dylib");
        if !target.is_file() {
            continue;
        }
        let version = version(&target)?
            .split('.')
            .map(str::parse::<u32>)
            .collect::<std::result::Result<Vec<_>, _>>()?;
        versions.push((version, target.canonicalize()?));
    }
    versions.sort_by(|left, right| right.cmp(left));
    versions.dedup();
    Ok(versions.into_iter().map(|(_, path)| path).collect())
}

#[cfg(not(target_os = "macos"))]
fn versions(directory: &Path) -> Result<Vec<PathBuf>> {
    use std::fs;
    let mut versions = Vec::new();
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        let Ok(version) = name
            .split('.')
            .map(str::parse::<u32>)
            .collect::<std::result::Result<Vec<_>, _>>()
        else {
            continue;
        };
        let file = entry.path().join("Weixin.dll");
        if version.len() == 4 && file.is_file() {
            versions.push((version, file));
        }
    }
    versions.sort_by(|left, right| right.0.cmp(&left.0));
    Ok(versions.into_iter().map(|(_, file)| file).collect())
}

#[cfg(not(target_os = "macos"))]
pub fn previous(target: &Path) -> Result<Option<PathBuf>> {
    let Some(directory) = target.parent().and_then(Path::parent) else {
        return Ok(None);
    };
    let launcher = directory.join("Weixin.exe");
    if !launcher.is_file() {
        return Ok(None);
    }
    if directory.join(version(&launcher)?).join("Weixin.dll") != target {
        return Ok(None);
    }
    let versions = versions(directory)?;
    let Some(current) = versions.iter().position(|file| file == target) else {
        return Ok(None);
    };
    for file in &versions[current + 1..] {
        if backup(file, file)?.try_exists()? {
            return Ok(Some(file.clone()));
        }
    }
    Ok(None)
}

#[cfg(target_os = "macos")]
pub fn previous(target: &Path) -> Result<Option<PathBuf>> {
    let versions = scan()?;
    let Some(current) = versions.iter().position(|file| file == target) else {
        return Ok(None);
    };
    for file in &versions[current + 1..] {
        if backup(file, file)?.try_exists()? {
            return Ok(Some(file.clone()));
        }
    }
    Ok(None)
}

#[cfg(not(target_os = "macos"))]
pub fn backup(target: &Path, primary: &Path) -> Result<PathBuf> {
    let directory = target.parent().ok_or("目标文件缺少父目录")?;
    if Some(directory) == primary.parent() {
        return Ok(target.with_added_extension("bak"));
    }
    let name = target.file_name().ok_or("目标文件缺少名称")?;
    Ok(directory
        .join(version(target)?)
        .join(name)
        .with_added_extension("bak"))
}

#[cfg(target_os = "macos")]
pub fn backup(target: &Path, primary: &Path) -> Result<PathBuf> {
    let bundle = bundle(primary)?;
    let version = PathBuf::from(version(primary)?);
    if version.file_name() != Some(version.as_os_str()) {
        return Err("版本信息不是有效的目录名".into());
    }
    Ok(bundle
        .with_added_extension("bak")
        .join(version)
        .join(target.strip_prefix(bundle)?))
}

#[cfg(windows)]
pub fn version(path: &Path) -> Result<String> {
    use std::{io, os::windows::ffi::OsStrExt, ptr::null_mut};

    use windows_sys::Win32::Storage::FileSystem::{
        GetFileVersionInfoSizeW, GetFileVersionInfoW, VS_FIXEDFILEINFO, VerQueryValueW,
    };

    let path: Vec<_> = path.as_os_str().encode_wide().chain(Some(0)).collect();
    let size = unsafe { GetFileVersionInfoSizeW(path.as_ptr(), null_mut()) };
    if size == 0 {
        return Err(io::Error::last_os_error().into());
    }
    let mut data = vec![0u8; size as usize];
    if unsafe { GetFileVersionInfoW(path.as_ptr(), 0, size, data.as_mut_ptr().cast()) } == 0 {
        return Err(io::Error::last_os_error().into());
    }
    let mut value = null_mut();
    let mut length = 0;
    if unsafe {
        VerQueryValueW(
            data.as_ptr().cast(),
            [u16::from(b'\\'), 0].as_ptr(),
            &mut value,
            &mut length,
        )
    } == 0
        || value.is_null()
        || (length as usize) < size_of::<VS_FIXEDFILEINFO>()
    {
        return Err("无法读取文件版本".into());
    }
    let version = unsafe { value.cast::<VS_FIXEDFILEINFO>().read_unaligned() };
    Ok(format!(
        "{}.{}.{}.{}",
        version.dwFileVersionMS >> 16,
        version.dwFileVersionMS & 0xffff,
        version.dwFileVersionLS >> 16,
        version.dwFileVersionLS & 0xffff,
    ))
}

#[cfg(target_os = "macos")]
pub fn version(path: &Path) -> Result<String> {
    property(path, "WeChatBundleVersion")
}

#[cfg(target_os = "macos")]
pub fn entry(path: &Path) -> Result<PathBuf> {
    Ok(bundle(path)?
        .join("Contents/MacOS")
        .join(property(path, "CFBundleExecutable")?))
}

#[cfg(target_os = "macos")]
fn property(path: &Path, key: &str) -> Result<String> {
    use objc2::runtime::AnyObject;
    use objc2_foundation::{NSDictionary, NSString, NSURL};

    let path = bundle(path)?.join("Contents/Info.plist");
    let url = NSURL::from_file_path(path).ok_or("无法读取应用路径")?;
    let information =
        unsafe { NSDictionary::<NSString, AnyObject>::dictionaryWithContentsOfURL_error(&url) }
            .map_err(|error| error.to_string())?;
    let value = information
        .objectForKey(&NSString::from_str(key))
        .ok_or_else(|| format!("应用信息缺少 {key}"))?;
    Ok(value
        .downcast_ref::<NSString>()
        .ok_or_else(|| format!("应用信息 {key} 不是文字"))?
        .to_string())
}

#[cfg(not(any(windows, target_os = "macos")))]
pub fn version(_path: &Path) -> Result<String> {
    Err("读取系统文件版本需要 Windows".into())
}

#[cfg(target_os = "macos")]
pub fn bundle(path: &Path) -> Result<&Path> {
    path.ancestors()
        .find(|path| {
            path.extension()
                .is_some_and(|extension| extension.eq_ignore_ascii_case("app"))
        })
        .ok_or_else(|| "找不到微信应用包".into())
}

#[cfg(target_os = "macos")]
pub fn resolve(path: PathBuf) -> Result<PathBuf> {
    let target = bundle(&path)?.join("Contents/Resources/wechat.dylib");
    if !target.try_exists()? {
        return Err(format!("找不到 {}", target.display()).into());
    }
    Ok(target)
}

#[cfg(not(target_os = "macos"))]
pub fn resolve(path: PathBuf) -> Result<PathBuf> {
    if !path
        .extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case("exe"))
    {
        return Ok(path);
    }
    let target = path
        .parent()
        .ok_or("文件缺少父目录")?
        .join(version(&path)?)
        .join("Weixin.dll");
    if !target.try_exists()? {
        return Err(format!("找不到 {}", target.display()).into());
    }
    Ok(target)
}

pub fn pick() -> Result<Option<PathBuf>> {
    let extensions = if cfg!(target_os = "macos") {
        "*.app;*.dylib"
    } else {
        "*.exe;*.dll"
    };
    crate::dialog::pick("手动选择", vec![("微信程序", extensions)])?
        .map(resolve)
        .transpose()
}
