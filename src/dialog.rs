use std::path::PathBuf;

use crate::Result;

#[cfg(windows)]
pub fn pick(title: &str, filters: Vec<(&str, &str)>) -> Result<Option<PathBuf>> {
    use std::sync::Once;

    use windows_sys::Win32::UI::WindowsAndMessaging::SetProcessDPIAware;

    static INIT: Once = Once::new();
    INIT.call_once(|| unsafe {
        SetProcessDPIAware();
    });
    let result = wfd::open_dialog(wfd::DialogParams {
        title,
        file_types: filters,
        options: wfd::FOS_PATHMUSTEXIST | wfd::FOS_FILEMUSTEXIST | wfd::FOS_STRICTFILETYPES,
        ..Default::default()
    });
    let error = match result {
        Ok(result) => return Ok(Some(result.selected_file_path)),
        Err(wfd::DialogError::UserCancelled) => return Ok(None),
        Err(wfd::DialogError::HResultFailed { error_method, .. }) => error_method,
        Err(wfd::DialogError::UnsupportedFilepath) => "Unsupported filepath".to_owned(),
    };
    Err(format!("other errors reported by implementation: {error}").into())
}

#[cfg(target_os = "macos")]
pub fn pick(title: &str, filters: Vec<(&str, &str)>) -> Result<Option<PathBuf>> {
    use objc2::MainThreadMarker;
    use objc2_app_kit::{
        NSApplication, NSApplicationActivationPolicy, NSModalResponseOK, NSOpenPanel,
    };
    use objc2_foundation::{NSArray, NSString};
    use objc2_uniform_type_identifiers::UTType;

    let mtm = MainThreadMarker::new().ok_or("文件选择器需要在主线程运行")?;
    let types = filters
        .iter()
        .flat_map(|(_, patterns)| patterns.split(';'))
        .map(|pattern| {
            let extension = pattern.trim_start_matches("*.");
            UTType::typeWithFilenameExtension(&NSString::from_str(extension))
                .ok_or_else(|| format!("无法识别文件类型：{extension}").into())
        })
        .collect::<Result<Vec<_>>>()?;
    let application = NSApplication::sharedApplication(mtm);
    let panel = NSOpenPanel::openPanel(mtm);
    panel.setTitle(Some(&NSString::from_str(title)));
    if !types.is_empty() {
        panel.setAllowedContentTypes(&NSArray::from_retained_slice(&types));
    }
    let policy = application.activationPolicy();
    application.setActivationPolicy(NSApplicationActivationPolicy::Accessory);
    let response = panel.runModal();
    application.setActivationPolicy(policy);
    if response != NSModalResponseOK {
        return Ok(None);
    }
    Ok(Some(
        panel
            .URL()
            .ok_or("没有选中文件")?
            .to_file_path()
            .ok_or("无法读取文件路径")?,
    ))
}

#[cfg(not(any(windows, target_os = "macos")))]
pub fn pick(_title: &str, _filters: Vec<(&str, &str)>) -> Result<Option<PathBuf>> {
    Err("系统文件选择器需要 Windows".into())
}
