use std::{
    fs::{self, File},
    io::{self, Write},
    os::windows::io::AsRawHandle,
    path::{Path, PathBuf},
    sync::Mutex,
};

use tempfile::Builder;
use windows::{
    Foundation::Uri,
    Management::Deployment::{DeploymentOptions, PackageManager},
    System::ProcessorArchitecture,
    Win32::System::{
        Com::{COINIT_MULTITHREADED, CoInitializeEx, CoUninitialize},
        LibraryLoader::{GetProcAddress, LOAD_LIBRARY_SEARCH_SYSTEM32, LoadLibraryExW},
    },
    core::{HRESULT, HSTRING, Owned, PCWSTR, s},
};

use super::BOOTSTRAP;
use crate::{Result, install, progress::Progress, store};

const DLL: &[u8] = include_bytes!(concat!(
    env!("OUT_DIR"),
    "/Microsoft.WindowsAppRuntime.Bootstrap.dll"
));
const INSTALL: &str = "系统通知需要 Windows App Runtime 2（x64），请安装后重新启用：\nhttps://learn.microsoft.com/windows/apps/windows-app-sdk/downloads";

include!(concat!(env!("OUT_DIR"), "/bootstrap.rs"));

fn path(target: &Path) -> Result<PathBuf> {
    Ok(target
        .parent()
        .and_then(Path::parent)
        .ok_or("找不到微信安装目录")?
        .join(BOOTSTRAP))
}

pub fn pending(target: &Path, switching: bool) -> Result<Option<PathBuf>> {
    let path = path(target)?;
    if switching && path.is_file() {
        return Ok(None);
    }
    Ok((!path.try_exists()? || install::file_version(&path)? < VERSION).then_some(path))
}

pub fn cleanup_path(target: &Path) -> Result<Option<PathBuf>> {
    let path = path(target)?;
    Ok((path.try_exists()? && install::file_version(&path)? <= VERSION).then_some(path))
}

fn check() -> Result<()> {
    // Reloading Bootstrap can find the previous runtime after its package dependency is gone.
    static CHECKED: Mutex<bool> = Mutex::new(false);
    let mut checked = CHECKED.lock().expect("bootstrap lock poisoned");
    if *checked {
        return Ok(());
    }

    // Only load our embedded copy into the patcher. The installation may contain another DLL.
    let mut embedded = Builder::new().suffix(".dll").tempfile()?;
    embedded.write_all(DLL)?;
    let embedded = embedded.into_temp_path();
    let path = HSTRING::from(embedded.as_os_str());
    unsafe {
        let module = Owned::new(LoadLibraryExW(
            PCWSTR(path.as_ptr()),
            None,
            LOAD_LIBRARY_SEARCH_SYSTEM32,
        )?);
        let init = GetProcAddress(*module, s!("MddBootstrapInitialize2"))
            .ok_or("引导组件缺少初始化入口")?;
        let shutdown =
            GetProcAddress(*module, s!("MddBootstrapShutdown")).ok_or("引导组件缺少关闭入口")?;
        let init: unsafe extern "system" fn(u32, PCWSTR, u64, u32) -> HRESULT =
            std::mem::transmute(init);
        let shutdown: unsafe extern "system" fn() = std::mem::transmute(shutdown);
        init(0x0002_0000, PCWSTR::null(), 0, 0)
            .ok()
            .map_err(|e| format!("{e}\n{INSTALL}"))?;
        shutdown();
    }
    *checked = true;
    Ok(())
}

fn register(progress: &Progress) -> Result<()> {
    let manager = PackageManager::new()?;
    let user = HSTRING::new();
    let registered = manager.FindPackagesByUserSecurityIdNamePublisher(
        &user,
        &HSTRING::from("MicrosoftCorporationII.WinAppRuntime.Singleton"),
        &HSTRING::from(
            "CN=Microsoft Corporation, O=Microsoft Corporation, L=Redmond, S=Washington, C=US",
        ),
    )?;
    if registered.First()?.HasCurrent()? {
        return Ok(());
    }
    let mut frameworks = Vec::new();
    for package in manager.FindPackagesByUserSecurityIdPackageFamilyName(
        &user,
        &HSTRING::from("Microsoft.WindowsAppRuntime.2_8wekyb3d8bbwe"),
    )? {
        let id = package.Id()?;
        if id.Architecture()? == ProcessorArchitecture::X64 {
            let v = id.Version()?;
            frameworks.push(([v.Major, v.Minor, v.Build, v.Revision], package));
        }
    }
    let (_, framework) = frameworks
        .into_iter()
        .max_by_key(|(v, _)| *v)
        .ok_or(INSTALL)?;
    let directory = framework.InstalledPath()?.to_string();
    let uri = Uri::CreateUri(&HSTRING::from(format!(
        "file:///{}/MSIX/Singleton.msix",
        directory.replace('\\', "/")
    )))?;
    let step = progress.activity("登记系统通知服务");
    manager
        .AddPackageAsync(&uri, None, DeploymentOptions::None)?
        .join()?
        .ExtendedErrorCode()?
        .ok()?;
    step.finish("系统通知服务");
    Ok(())
}

pub fn initialize(target: &Path, reuse: bool, progress: &Progress) -> Result<bool> {
    struct Apartment;
    impl Drop for Apartment {
        fn drop(&mut self) {
            unsafe { CoUninitialize() };
        }
    }

    progress.check()?;
    let path = path(target)?;
    if reuse && path.is_file() {
        return Ok(false);
    }
    let launcher = File::open(path.with_file_name("Weixin.exe"))?;
    unsafe { CoInitializeEx(None, COINIT_MULTITHREADED).ok()? };
    let _apartment = Apartment;
    check()?;
    register(progress)?;
    // All versions share the launcher. Lock a byte outside its contents during replacement.
    if unsafe {
        windows_sys::Win32::Storage::FileSystem::LockFile(
            launcher.as_raw_handle(),
            u32::MAX - 1,
            0x7fff_ffff,
            1,
            0,
        )
    } == 0
    {
        return Err(io::Error::last_os_error().into());
    }
    match fs::read(&path) {
        Ok(current) if current == DLL || install::file_version(&path)? > VERSION => {
            return Ok(false);
        }
        Ok(_) => {}
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(e.into()),
    }
    store::write(&path, DLL, progress)?;
    Ok(true)
}

pub fn cleanup(target: &Path, progress: &Progress) -> Result<bool> {
    progress.check()?;
    let Some(path) = cleanup_path(target)? else {
        return Ok(false);
    };
    match fs::remove_file(&path) {
        Ok(()) => {
            progress.record("清理通知组件", &store::display(&path));
            Ok(true)
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(error.into()),
    }
}
