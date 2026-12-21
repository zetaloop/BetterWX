use std::{
    collections::{BTreeMap, btree_map::Entry},
    fs::{self, OpenOptions},
    io::{self, BufWriter, Read, Seek, Write},
    path::{Component, Path, PathBuf, Prefix},
    sync::{Arc, Mutex},
};

use object::{FileKind, read::ReadCache};
use tempfile::Builder;

use crate::{Result, data::Data, install, progress::Progress};

#[cfg(target_os = "macos")]
const SEAL: &str = "Contents/_CodeSignature/CodeResources";

pub struct Store {
    pub target: PathBuf,
    pub files: BTreeMap<PathBuf, File>,
    pub icon: std::sync::OnceLock<Option<&'static str>>,
}

pub struct File {
    pub target: PathBuf,
    backup: PathBuf,
    current: Data,
    view: std::result::Result<Data, String>,
    signature: Arc<Mutex<Option<std::result::Result<(), String>>>>,
    pub original: Arc<Vec<u8>>,
    pub enabled: BTreeMap<String, usize>,
    pub issue: Option<String>,
    pub source_issue: Option<String>,
    pub confirmed: bool,
}

pub struct Content {
    pub data: Data,
    pub enabled: BTreeMap<String, usize>,
}

pub enum WriteError {
    Occupied,
    Failed(String),
}

pub fn display(path: &Path) -> String {
    let text = path.to_string_lossy();
    match path.components().next() {
        Some(Component::Prefix(prefix)) => match prefix.kind() {
            Prefix::VerbatimDisk(_) => text[4..].to_owned(),
            Prefix::VerbatimUNC(..) => format!(r"\\{}", &text[8..]),
            _ => text.into_owned(),
        },
        _ => text.into_owned(),
    }
}

pub fn read(path: &Path, progress: &Progress) -> Result<Vec<u8>> {
    let mut file = fs::File::open(path)?;
    let total = file.metadata()?.len();
    let mut data = Vec::with_capacity(total as usize);
    let mut buffer = vec![0; 1024 * 1024];
    loop {
        progress.check()?;
        let count = file.read(&mut buffer)?;
        if count == 0 {
            break;
        }
        data.extend_from_slice(&buffer[..count]);
    }
    progress.record(
        "载入文件",
        &path.file_name().unwrap_or_default().to_string_lossy(),
    );
    Ok(data)
}

pub fn write(path: &Path, data: &[u8], progress: &Progress) -> Result<()> {
    write_parts(path, data.len(), [data], progress)
}

fn write_parts<'a>(
    path: &Path,
    size: usize,
    parts: impl IntoIterator<Item = &'a [u8]>,
    progress: &Progress,
) -> Result<()> {
    let fail = |error: io::Error| format!("无法写入 {}：{error}", display(path));
    let parent = path.parent().ok_or("目标文件缺少父目录")?;
    fs::create_dir_all(parent).map_err(fail)?;
    let mut temporary = Builder::new()
        .make_in(parent, |temporary| {
            OpenOptions::new()
                .read(true)
                .write(true)
                .create_new(true)
                .open(temporary)
        })
        .map_err(fail)?;
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let step = progress.start("写入文件", size as u64, "字节");
    step.detail(name.as_ref());
    let mut completed = 0;
    {
        let mut output = BufWriter::with_capacity(1024 * 1024, temporary.as_file_mut());
        for part in parts {
            for chunk in part.chunks(1024 * 1024) {
                progress.check()?;
                output.write_all(chunk).map_err(fail)?;
                completed += chunk.len();
                step.set(completed as u64);
            }
        }
        output.flush().map_err(fail)?;
    }
    temporary.as_file().sync_all().map_err(fail)?;
    progress.check()?;
    #[cfg(target_os = "macos")]
    if path.try_exists()? {
        use objc2_foundation::{NSFileManager, NSFileManagerItemReplacementOptions, NSURL};

        let target = NSURL::from_file_path(path).ok_or("无法读取目标文件路径")?;
        let source = NSURL::from_file_path(temporary.path()).ok_or("无法读取临时文件路径")?;
        NSFileManager::defaultManager()
            .replaceItemAtURL_withItemAtURL_backupItemName_options_resultingItemURL_error(
                &target,
                &source,
                None,
                NSFileManagerItemReplacementOptions::empty(),
                None,
            )
            .map_err(|error| format!("无法写入 {}：{error}", display(path)))?;
    } else {
        temporary.persist(path).map_err(|error| fail(error.error))?;
    }
    #[cfg(not(target_os = "macos"))]
    temporary.persist(path).map_err(|error| fail(error.error))?;
    step.finish(format!("{name}；{size} 字节"));
    Ok(())
}

#[cfg(windows)]
fn occupied(error: &io::Error) -> bool {
    use windows_sys::Win32::Foundation::{ERROR_LOCK_VIOLATION, ERROR_SHARING_VIOLATION};

    matches!(
        error
            .raw_os_error()
            .and_then(|code| u32::try_from(code).ok()),
        Some(ERROR_SHARING_VIOLATION | ERROR_LOCK_VIOLATION)
    )
}

#[cfg(not(windows))]
fn occupied(_error: &io::Error) -> bool {
    false
}

#[cfg(windows)]
fn signature(path: &Path) -> Result<()> {
    use std::{os::windows::ffi::OsStrExt, ptr::from_mut};

    use windows::core::{Error, HRESULT};
    use windows_sys::Win32::{
        Foundation::{INVALID_HANDLE_VALUE, TRUST_E_BAD_DIGEST, TRUST_E_NOSIGNATURE},
        Security::WinTrust::{
            WINTRUST_ACTION_GENERIC_VERIFY_V2, WINTRUST_DATA, WINTRUST_DATA_0, WINTRUST_FILE_INFO,
            WTD_CHOICE_FILE, WTD_STATEACTION_CLOSE, WTD_STATEACTION_VERIFY, WTD_UI_NONE,
            WinVerifyTrust,
        },
    };

    let path: Vec<_> = path.as_os_str().encode_wide().chain([0]).collect();
    let mut file = WINTRUST_FILE_INFO {
        cbStruct: size_of::<WINTRUST_FILE_INFO>() as u32,
        pcwszFilePath: path.as_ptr(),
        ..Default::default()
    };
    let mut data = WINTRUST_DATA {
        cbStruct: size_of::<WINTRUST_DATA>() as u32,
        dwUIChoice: WTD_UI_NONE,
        dwUnionChoice: WTD_CHOICE_FILE,
        Anonymous: WINTRUST_DATA_0 { pFile: &mut file },
        dwStateAction: WTD_STATEACTION_VERIFY,
        ..Default::default()
    };
    let mut action = WINTRUST_ACTION_GENERIC_VERIFY_V2;
    let status = unsafe {
        WinVerifyTrust(
            INVALID_HANDLE_VALUE,
            &mut action,
            from_mut(&mut data).cast(),
        )
    };
    data.dwStateAction = WTD_STATEACTION_CLOSE;
    unsafe {
        WinVerifyTrust(
            INVALID_HANDLE_VALUE,
            &mut action,
            from_mut(&mut data).cast(),
        );
    }
    match status {
        0 => Ok(()),
        TRUST_E_BAD_DIGEST => Err("文件内容存在改动".into()),
        TRUST_E_NOSIGNATURE => Err("文件缺少校验信息".into()),
        _ => Err(format!("无法检查文件改动：{}", Error::from_hresult(HRESULT(status)),).into()),
    }
}

#[cfg(target_os = "macos")]
fn signature(path: &Path) -> Result<()> {
    use std::ptr::{NonNull, null, null_mut};

    use objc2_core_foundation::{CFRetained, CFURL};
    use objc2_security::{
        SecCSFlags, SecCopyErrorMessageString, SecStaticCode, kSecCSCheckAllArchitectures,
        kSecCSStrictValidate,
    };

    // The bundle seal covers the entry, the module and their resource records.
    let url = CFURL::from_directory_path(install::bundle(path)?).ok_or("无法读取文件路径")?;
    let mut code = null();
    let status = unsafe {
        SecStaticCode::create_with_path(&url, SecCSFlags::DefaultFlags, NonNull::from(&mut code))
    };
    let status = if status == 0 {
        let code = NonNull::new(code.cast_mut()).ok_or("无法读取文件校验信息")?;
        let code = unsafe { CFRetained::from_raw(code) };
        unsafe {
            code.check_validity(
                SecCSFlags(kSecCSCheckAllArchitectures | kSecCSStrictValidate),
                None,
            )
        }
    } else {
        status
    };
    match status {
        0 => Ok(()),
        objc2_security::errSecCSUnsigned => Err("文件缺少校验信息".into()),
        objc2_security::errSecCSSignatureFailed
        | objc2_security::errSecCSResourcesInvalid
        | objc2_security::errSecCSBadResource => Err("文件内容存在改动".into()),
        _ => {
            let detail = unsafe { SecCopyErrorMessageString(status, null_mut()) }
                .map_or_else(|| status.to_string(), |message| message.to_string());
            Err(format!("无法检查文件改动：{detail}").into())
        }
    }
}

#[cfg(not(any(windows, target_os = "macos")))]
fn signature(_path: &Path) -> Result<()> {
    Err("检查文件改动需要 Windows".into())
}

#[cfg(target_os = "macos")]
fn port_entitlements(entry: &File, enabled: bool) -> Result<tempfile::NamedTempFile> {
    use objc2::runtime::AnyObject;
    use objc2_foundation::{
        NSArray, NSDictionary, NSMutableDictionary, NSString, NSURL, ns_string,
    };
    use std::process::Command;

    let file = tempfile::NamedTempFile::new()?;
    let url = NSURL::from_file_path(file.path()).ok_or("无法读取权限文件路径")?;
    let mut original = None;
    for image in crate::image::Image::parse(&entry.original)? {
        let arch = match image.architecture() {
            object::Architecture::Aarch64 => "arm64",
            object::Architecture::X86_64 => "x86_64",
            arch => return Err(format!("无法读取 {arch:?} 的签名权限").into()),
        };
        let output = Command::new("codesign")
            .args(["-d", "--arch", arch, "--xml", "--entitlements"])
            .arg(file.path())
            .arg(&entry.backup)
            .output()?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr)
                .trim()
                .to_owned()
                .into());
        }
        let values =
            unsafe { NSDictionary::<NSString, AnyObject>::dictionaryWithContentsOfURL_error(&url) }
                .map_err(|e| e.to_string())?;
        if original
            .as_ref()
            .is_some_and(|previous| previous != &values)
        {
            return Err("应用的架构切片具有不同的原始权限".into());
        }
        original = Some(values);
    }
    if enabled {
        let values = original.ok_or("应用缺少原始权限")?;
        let key = ns_string!("com.apple.security.temporary-exception.mach-lookup.local-name");
        let name = ns_string!("com.tencent.xinWeChat");
        let names = match values.objectForKey(key) {
            Some(list) => {
                let list = list
                    .downcast_ref::<NSArray>()
                    .ok_or("应用的端口权限不是数组")?;
                if list.containsObject(name) {
                    return Ok(file);
                }
                list.arrayByAddingObject(name)
            }
            None => NSArray::<AnyObject>::from_slice(&[name]),
        };
        let values = NSMutableDictionary::dictionaryWithDictionary(&values);
        values.insert(key, &names);
        unsafe { values.writeToURL_error(&url) }.map_err(|e| e.to_string())?;
    }
    Ok(file)
}

#[cfg(target_os = "macos")]
fn sign(path: &Path, entitlements: Option<&Path>, progress: &Progress) -> Result<()> {
    use std::process::Command;

    let step = progress.activity("保存应用");
    step.detail(display(path));
    let mut command = Command::new("codesign");
    command.args(["--force", "--sign", "-"]);
    if let Some(file) = entitlements {
        command
            .args([
                "--preserve-metadata=identifier,flags,runtime",
                "--entitlements",
            ])
            .arg(file);
    } else {
        command.arg("--preserve-metadata=identifier,entitlements,flags,runtime");
    }
    let output = command.arg(path).output()?;
    if !output.status.success() {
        return Err(format!(
            "无法保存 {} 的签名：{}",
            display(path),
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into());
    }
    step.finish(display(path));
    Ok(())
}

impl Store {
    pub fn open(target: &Path, progress: &Progress) -> Result<Self> {
        let target = fs::canonicalize(target)?;
        let mut store = Self {
            target: target.clone(),
            files: BTreeMap::new(),
            icon: Default::default(),
        };
        store.load(&target, progress)?;
        #[cfg(target_os = "macos")]
        for file in [
            install::entry(&target)?,
            install::bundle(&target)?.join(SEAL),
        ] {
            store.load(&file, progress)?;
        }
        Ok(store)
    }

    pub fn load(&mut self, target: &Path, progress: &Progress) -> Result<&File> {
        let target = fs::canonicalize(target)?;
        let backup = install::backup(&target, &self.target)?;
        let signature = self
            .files
            .values()
            .next()
            .filter(|_| cfg!(target_os = "macos"))
            .map(|file| file.signature.clone())
            .unwrap_or_default();
        Ok(match self.files.entry(target) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let file = File::open(entry.key(), backup, signature, progress)?;
                entry.insert(file)
            }
        })
    }

    pub fn write_error(&self, targets: &[PathBuf]) -> Option<WriteError> {
        let mut busy = false;
        for target in targets {
            let Err(error) = OpenOptions::new().write(true).open(target) else {
                continue;
            };
            if error.kind() == io::ErrorKind::NotFound {
                continue;
            }
            if occupied(&error) {
                busy = true;
            } else {
                return Some(WriteError::Failed(format!(
                    "无法写入 {}：{error}",
                    display(target)
                )));
            }
        }
        busy.then_some(WriteError::Occupied)
    }

    pub fn load_backups(&mut self, targets: &[PathBuf], progress: &Progress) -> Result<()> {
        for target in targets {
            if target.try_exists()? && install::backup(target, &self.target)?.try_exists()? {
                self.load(target, progress)?;
            }
        }
        Ok(())
    }

    pub fn changed(&self) -> Vec<PathBuf> {
        self.files
            .iter()
            .filter(|(_, file)| {
                file.current.matches(0, &file.original) != Some(true)
                    || file.current.len() != file.original.len()
            })
            .map(|(target, _)| target.clone())
            .collect()
    }

    pub fn originals(&self) -> Result<BTreeMap<PathBuf, Content>> {
        let changed = self.changed();
        if changed.is_empty()
            && let Some(issue) = self
                .files
                .values()
                .find_map(|file| file.source_issue.as_ref())
        {
            return Err(issue.clone().into());
        }
        Ok(changed
            .into_iter()
            .map(|target| {
                let data = Data::from(self.files[&target].original.clone());
                (
                    target,
                    Content {
                        data,
                        enabled: BTreeMap::new(),
                    },
                )
            })
            .collect())
    }

    pub fn save(
        &mut self,
        contents: BTreeMap<PathBuf, Content>,
        progress: &Progress,
    ) -> Result<()> {
        if contents.is_empty() {
            return Ok(());
        }
        for (target, content) in &contents {
            let file = &self.files[target];
            if file.current != content.data
                && !file.confirmed
                && let Some(issue) = &file.source_issue
            {
                return Err(issue.clone().into());
            }
        }
        #[cfg(target_os = "macos")]
        let mut contents = contents;
        #[cfg(target_os = "macos")]
        let signing = {
            let signatures = [
                install::entry(&self.target)?.canonicalize()?,
                install::bundle(&self.target)?.join(SEAL).canonicalize()?,
            ];
            let restoring = self.files.iter().all(|(target, file)| {
                let original = Data::from(file.original.clone());
                match contents.get(target) {
                    Some(content) => content.data == original,
                    None => file.current().is_ok_and(|current| current == &original),
                }
            });
            if restoring {
                for target in signatures {
                    contents.entry(target.clone()).or_insert_with(|| Content {
                        data: Data::from(self.files[&target].original.clone()),
                        enabled: BTreeMap::new(),
                    });
                }
                None
            } else {
                for target in &signatures {
                    self.files[target].backup(progress)?;
                }
                let targets: Vec<_> = contents
                    .iter()
                    .filter(|(target, content)| {
                        !signatures.contains(target)
                            && content.data != Data::from(self.files[*target].original.clone())
                    })
                    .map(|(target, _)| target.clone())
                    .collect();
                let primary = &self.files[&self.target];
                let id = crate::coexist::FEATURE.id;
                let active = contents
                    .get(&self.target)
                    .map_or(&primary.enabled, |c| &c.enabled)
                    .contains_key(id);
                let entitlements = (active || primary.enabled.contains_key(id))
                    .then(|| port_entitlements(&self.files[&signatures[0]], active))
                    .transpose()?;
                Some((signatures, targets, entitlements))
            }
        };
        let mut changed = false;
        #[cfg(target_os = "macos")]
        let mut refresh = std::collections::BTreeSet::new();
        let result = (|| -> Result<()> {
            for (target, content) in contents {
                progress.check()?;
                let file = self.files.get_mut(&target).expect("file not loaded");
                let differs = file.current != content.data;
                file.save(content, progress)?;
                changed |= differs;
            }
            #[cfg(target_os = "macos")]
            if let Some((signatures, targets, entitlements)) = signing {
                for target in targets {
                    progress.check()?;
                    refresh.insert(target.clone());
                    sign(&target, None, progress)?;
                }
                for target in &signatures {
                    self.files[target].check(progress)?;
                }
                progress.check()?;
                refresh.extend(signatures);
                sign(
                    install::bundle(&self.target)?,
                    entitlements.as_ref().map(|f| f.path()),
                    progress,
                )?;
            }
            Ok(())
        })();
        #[cfg(target_os = "macos")]
        let result = {
            changed |= !refresh.is_empty();
            let mut result = result;
            for target in refresh {
                let file = self.files.get_mut(&target).expect("file not loaded");
                let reloaded = file
                    .reload(progress, false)
                    .and_then(|()| file.current().map(|_| ()));
                if reloaded.is_ok() {
                    file.issue = None;
                    file.source_issue = None;
                }
                result = result.and(reloaded);
            }
            result
        };
        if changed {
            for file in self.files.values_mut() {
                file.signature
                    .lock()
                    .expect("signature lock poisoned")
                    .take();
            }
        }
        if let Err(error) = result {
            if changed
                || !error
                    .downcast_ref::<std::io::Error>()
                    .is_some_and(|error| error.kind() == std::io::ErrorKind::Interrupted)
            {
                self.files
                    .get_mut(&self.target)
                    .expect("primary file")
                    .issue = Some(error.to_string());
            }
            return Err(error);
        }
        Ok(())
    }
}

impl File {
    pub fn backed_up(&self) -> Result<bool> {
        Ok(self.backup.try_exists()?)
    }

    fn open(
        target: &Path,
        backup: PathBuf,
        signature: Arc<Mutex<Option<std::result::Result<(), String>>>>,
        progress: &Progress,
    ) -> Result<Self> {
        let backed_up = backup.try_exists()?;
        let original = Arc::new(read(if backed_up { &backup } else { target }, progress)?);
        let current = Data::from(original.clone());
        let mut file = Self {
            target: target.to_owned(),
            backup,
            view: Ok(current.clone()),
            signature,
            current,
            original,
            enabled: BTreeMap::new(),
            issue: None,
            source_issue: None,
            confirmed: false,
        };
        if backed_up {
            file.reload(progress, true)?;
        } else {
            let step = progress.activity("检查文件改动");
            step.detail(display(target));
            file.source_issue = file
                .signature()
                .err()
                .map(|error| format!("{} 缺少原版备份，{error}", display(target)));
            step.finish(file.source_issue.as_deref().unwrap_or("未发现改动"));
        }
        Ok(file)
    }

    fn signature(&self) -> Result<()> {
        self.signature
            .lock()
            .expect("signature lock poisoned")
            .get_or_insert_with(|| signature(&self.target).map_err(|error| error.to_string()))
            .clone()
            .map_err(Into::into)
    }

    pub fn current(&self) -> Result<&Data> {
        self.view.as_ref().map_err(|error| error.clone().into())
    }

    pub fn difference(&self, expected: &Data) -> Result<Option<usize>> {
        let difference = expected.difference(self.current()?);
        #[cfg(target_os = "macos")]
        if difference.is_none() {
            self.signature()?;
        }
        Ok(difference)
    }

    fn reload(&mut self, progress: &Progress, cancellable: bool) -> Result<()> {
        let mut file = fs::File::open(&self.target)?;
        let layout = if matches!(
            FileKind::parse(self.original.as_slice()),
            Ok(FileKind::MachO64 | FileKind::MachOFat32 | FileKind::MachOFat64)
        ) {
            let layout = {
                let cache = ReadCache::new(&mut file);
                crate::macho::Layout::read(&cache).and_then(|current| {
                    Ok((
                        crate::macho::Layout::read(self.original.as_slice())?,
                        current,
                    ))
                })
            };
            file.rewind()?;
            Some(layout)
        } else {
            None
        };
        let mut current = Data::default();
        let mut buffer = vec![0; 1024 * 1024];
        let mut changed = Vec::new();
        let mut offset = 0;
        loop {
            if cancellable {
                progress.check()?;
            }
            let count = file.read(&mut buffer)?;
            if count == 0 {
                break;
            }
            for bytes in buffer[..count].chunks(4096) {
                let end = offset + bytes.len();
                let range = match &layout {
                    Some(Ok((original, current))) => current.map(original, offset..end),
                    Some(Err(_)) => None,
                    None => Some(offset..end),
                };
                if let Some(range) =
                    range.filter(|range| self.original.get(range.clone()) == Some(bytes))
                {
                    if !changed.is_empty() {
                        let size = changed.len();
                        current.push(Arc::new(std::mem::take(&mut changed)), 0..size);
                    }
                    current.push(self.original.clone(), range);
                } else {
                    changed.extend_from_slice(bytes);
                }
                offset = end;
            }
        }
        let size = changed.len();
        current.push(Arc::new(changed), 0..size);
        self.view = match layout {
            Some(layout) => layout
                .and_then(|(original, layout)| layout.project(&original, &current, &self.original)),
            None => Ok(current.clone()),
        }
        .map_err(|error| error.to_string());
        #[cfg(target_os = "macos")]
        if self.target.ends_with(SEAL) {
            self.view = Ok(Data::from(self.original.clone()));
        }
        self.current = current;
        self.signature
            .lock()
            .expect("signature lock poisoned")
            .take();
        progress.record(
            "载入文件",
            &self
                .target
                .file_name()
                .unwrap_or_default()
                .to_string_lossy(),
        );
        Ok(())
    }

    fn check(&self, progress: &Progress) -> Result<()> {
        let mut file = fs::File::open(&self.target)?;
        let mut buffer = vec![0; 1024 * 1024];
        let mut offset = 0;
        let unchanged = loop {
            progress.check()?;
            let count = file.read(&mut buffer)?;
            if count == 0 {
                break offset == self.current.len();
            }
            if self.current.matches(offset, &buffer[..count]) != Some(true) {
                break false;
            }
            offset += count;
        };
        drop(file);
        progress.record(
            "读取当前文件",
            &self
                .target
                .file_name()
                .unwrap_or_default()
                .to_string_lossy(),
        );
        if !unchanged {
            return Err(format!("读取后目标文件发生了变化：{}", display(&self.target)).into());
        }
        Ok(())
    }

    fn backup(&self, progress: &Progress) -> Result<()> {
        if !self.backup.try_exists()? {
            write(&self.backup, &self.original, progress)?;
            #[cfg(target_os = "macos")]
            fs::set_permissions(&self.backup, fs::metadata(&self.target)?.permissions())?;
        }
        Ok(())
    }

    fn save(&mut self, content: Content, progress: &Progress) -> Result<()> {
        if self.current == content.data {
            self.enabled = content.enabled;
            self.issue = None;
            return Ok(());
        }
        self.check(progress)?;
        self.backup(progress)?;
        write_parts(
            &self.target,
            content.data.len(),
            content.data.chunks(),
            progress,
        )?;
        self.view = Ok(content.data.clone());
        self.current = content.data;
        self.signature
            .lock()
            .expect("signature lock poisoned")
            .take();
        self.enabled = content.enabled;
        self.issue = None;
        self.source_issue = None;
        Ok(())
    }
}
