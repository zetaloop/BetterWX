mod loader;

use std::{
    borrow::Cow,
    collections::BTreeMap,
    fs,
    io::ErrorKind,
    ops::Range,
    path::{Path, PathBuf},
};

use crate::{
    Result,
    feature::{self, Analysis, Edit, Feature, Mode, Prepared, Resources, Target},
    image::{Image, References, Symbols},
    progress::Progress,
    qrc,
    store::{self, Store},
};

const MENU: &str = "gui/icon/Status_Bar_Icon@2x";
const MENU_PNG: &str = "/gui/icon/Status_Bar_Icon@2x.png";
const ROOT: &str = "gui";
const ICON: &str = "gui/icon/tray_window_icon/wechat_icon_64x64";

pub const FEATURE: Feature = Feature {
    id: "tray-icon",
    name: "自定义托盘图标",
    description: "替换微信托盘图标",
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

fn root(target: &Path) -> Result<PathBuf> {
    if cfg!(target_os = "macos") {
        return Ok(std::env::home_dir()
            .ok_or("找不到用户主目录")?
            .join("Library/Containers/com.tencent.xinWeChat/Data"));
    }
    Ok(target.parent().ok_or("目标文件缺少父目录")?.to_owned())
}

pub fn path(target: &Path) -> Result<PathBuf> {
    let icon = if cfg!(target_os = "macos") {
        MENU
    } else {
        ICON
    };
    Ok(root(target)?.join(format!("{icon}.png")))
}

fn original<'a>(store: &'a Store, patch: &Prepared, progress: &Progress) -> Result<Cow<'a, [u8]>> {
    if let Some(range) = patch
        .resources
        .get(&store.target)
        .and_then(|resources| resources.get(ICON))
    {
        return store.files[&store.target]
            .original
            .get(range.clone())
            .map(Cow::Borrowed)
            .ok_or_else(|| "图标资源超出文件范围".into());
    }
    if cfg!(target_os = "macos") {
        let data = fs::read(store.target.with_file_name("wechat.rcc"))?;
        return Ok(qrc::file(&data, MENU_PNG, progress)?.to_vec().into());
    }
    Err("找不到内置托盘图标".into())
}

pub fn import(store: &Store, source: &Path, progress: &Progress) -> Result<()> {
    let data = fs::read(source)?;
    let step = progress.activity("读取图片");
    step.detail(store::display(source));
    let data = decode(data, progress)?;
    step.finish(format!("{} 字节", data.len()));
    let path = path(&store.target)?;
    fs::create_dir_all(path.parent().ok_or("图标文件缺少父目录")?)?;
    store::write(&path, &data, progress)
}

pub fn restore(store: &Store, patch: &Prepared, progress: &Progress) -> Result<()> {
    let path = path(&store.target)?;
    fs::create_dir_all(path.parent().ok_or("图标文件缺少父目录")?)?;
    store::write(&path, &original(store, patch, progress)?, progress)
}

pub fn initialize(store: &Store, patch: &Prepared, progress: &Progress) -> Result<()> {
    let path = path(&store.target)?;
    match fs::read(&path) {
        Ok(data) => validate(&data, progress)
            .map_err(|error| format!("{}：{error}", store::display(&path)))?,
        Err(error) if error.kind() == ErrorKind::NotFound => restore(store, patch, progress)?,
        Err(error) => return Err(error.into()),
    }
    Ok(())
}

pub fn cleanup(store: &mut Store, prepared: &[Prepared], progress: &Progress) -> Result<()> {
    let path = path(&store.target)?;
    let step = progress.activity("清理默认图标");
    match fs::read(&path) {
        Ok(data) => {
            let analyzed;
            let patch = match prepared.iter().find(|patch| patch.feature.id == FEATURE.id) {
                Some(patch) => patch,
                None => {
                    analyzed = feature::analyze(store, &[FEATURE], progress)?;
                    analyzed.first().ok_or("找不到图标分析结果")?
                }
            };
            patch.edits.as_ref().map_err(|error| error.clone())?;
            if data.as_slice() == original(store, patch, progress)?.as_ref() {
                progress.check()?;
                fs::remove_file(&path)?;
                step.record(format!("删除 {}", store::display(&path)));
            }
        }
        Err(error) if error.kind() == ErrorKind::NotFound => {}
        Err(error) => return Err(error.into()),
    }
    let root = root(&store.target)?;
    for directory in path
        .ancestors()
        .skip(1)
        .take_while(|directory| *directory != root)
    {
        progress.check()?;
        let mut entries = match fs::read_dir(directory) {
            Ok(entries) => entries,
            Err(error) if error.kind() == ErrorKind::NotFound => continue,
            Err(error) => return Err(error.into()),
        };
        let empty = entries.next().transpose()?.is_none();
        drop(entries);
        if empty {
            fs::remove_dir(directory)?;
            step.record(format!("删除 {}", store::display(directory)));
        }
    }
    step.finish("默认图标清理完成");
    Ok(())
}

pub fn pick() -> Result<Option<PathBuf>> {
    crate::dialog::pick("更换托盘图标", Vec::new())
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let native = image.format() == object::BinaryFormat::MachO;
    let icon = if native { MENU } else { ICON };
    let paths = image.find(icon, format!(":/{icon}\0").as_bytes(), progress)?;
    if paths.is_empty() {
        return Err("找不到托盘图标资源路径".into());
    }
    let names = if native {
        qrc::names(image, "Status_Bar_Icon@2x.png", progress)?
    } else {
        qrc::find(image, ROOT, progress)?
    };
    Ok(Symbols::from([
        (ROOT.to_owned(), names),
        (icon.to_owned(), paths),
    ]))
}

struct Scan {
    symbols: Symbols,
    qrc: qrc::Scan,
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    let path = if symbols.contains_key(MENU) {
        MENU_PNG.to_owned()
    } else {
        format!("/{ICON}.png")
    };
    let qrc = qrc::Scan::new(
        symbols[ROOT].clone(),
        BTreeMap::from([(path, ICON.to_owned())]),
    );
    Box::new(Scan { symbols, qrc })
}

impl Analysis for Scan {
    fn resources(&self) -> Resources {
        self.qrc.resources.clone()
    }

    fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        _references: &References,
        progress: &Progress,
    ) -> Result<Vec<Edit>> {
        self.qrc.visit(image, function, progress)?;
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        _references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let step = progress.activity("准备托盘图标");
        if let Some(range) = self.qrc.resources.get(ICON) {
            step.record(format!(
                "{}；offset 0x{:08X}；{} 字节",
                if self.symbols.contains_key(MENU) {
                    MENU
                } else {
                    ICON
                },
                range.start,
                range.len()
            ));
        } else if !self.symbols.contains_key(MENU) || !self.symbols[ROOT].is_empty() {
            return Err("找不到内置托盘图标".into());
        }
        let name = if self.symbols.contains_key(MENU) {
            MENU
        } else {
            ICON
        };
        let mut edits = self.symbols[name]
            .iter()
            .map(|&address| {
                let offset = image.offset(address)?;
                Ok(Edit {
                    range: offset..offset + 1,
                    bytes: vec![b'.'],
                })
            })
            .collect::<Result<Vec<_>>>()?;
        if name == MENU {
            let (path, [mono, color]) = loader::prepare(image, &step)?;
            edits.extend(path);
            let mut monochrome = edits.clone();
            monochrome.push(mono);
            edits.push(color);
            step.finish("菜单栏图标路径及显示模式");
            return Ok(vec![
                Mode {
                    id: "mono",
                    name: "单色",
                    edits: monochrome,
                },
                Mode {
                    id: "color",
                    name: "彩色",
                    edits,
                },
            ]);
        }
        step.finish(format!("{} 资源路径", edits.len()));
        Ok(vec![Mode::enabled(edits)])
    }
}

#[cfg(windows)]
struct Runtime;

#[cfg(windows)]
impl Drop for Runtime {
    fn drop(&mut self) {
        unsafe { windows::Win32::System::Com::CoUninitialize() };
    }
}

#[cfg(windows)]
fn decode(data: Vec<u8>, progress: &Progress) -> Result<Vec<u8>> {
    use std::ptr::{null, null_mut};

    use windows::Win32::{
        Graphics::Imaging::{
            CLSID_WICImagingFactory2, GUID_ContainerFormatIco, GUID_ContainerFormatPng,
            IWICImagingFactory, WICBitmapCacheOnLoad, WICBitmapEncoderNoCache,
            WICConvertBitmapSource, WICDecodeMetadataCacheOnLoad,
        },
        System::Com::{
            CLSCTX_INPROC_SERVER, COINIT_MULTITHREADED, CoCreateInstance, CoInitializeEx,
            STREAM_SEEK_END, STREAM_SEEK_SET, StructuredStorage::CreateStreamOnHGlobal,
        },
    };

    progress.check()?;
    unsafe { CoInitializeEx(None, COINIT_MULTITHREADED).ok()? };
    let _runtime = Runtime;
    unsafe {
        let factory: IWICImagingFactory =
            CoCreateInstance(&CLSID_WICImagingFactory2, None, CLSCTX_INPROC_SERVER)?;
        let stream = factory.CreateStream()?;
        stream.InitializeFromMemory(&data)?;
        let decoder =
            factory.CreateDecoderFromStream(&stream, null(), WICDecodeMetadataCacheOnLoad)?;
        let mut source = decoder.GetFrame(0)?;
        let format = decoder.GetContainerFormat()?;
        if format == GUID_ContainerFormatPng {
            factory.CreateBitmapFromSource(&source, WICBitmapCacheOnLoad)?;
            return Ok(data);
        }
        if format == GUID_ContainerFormatIco {
            let (mut width, mut height) = (0, 0);
            source.GetSize(&mut width, &mut height)?;
            let mut size = u64::from(width) * u64::from(height);
            for index in 1..decoder.GetFrameCount()? {
                progress.check()?;
                let frame = decoder.GetFrame(index)?;
                frame.GetSize(&mut width, &mut height)?;
                let area = u64::from(width) * u64::from(height);
                if area > size {
                    source = frame;
                    size = area;
                }
            }
        }
        let output = CreateStreamOnHGlobal(Default::default(), true)?;
        let encoder = factory.CreateEncoder(&GUID_ContainerFormatPng, null())?;
        encoder.Initialize(&output, WICBitmapEncoderNoCache)?;
        let mut frame = None;
        encoder.CreateNewFrame(&mut frame, null_mut())?;
        let frame = frame.ok_or("无法创建图像帧")?;
        frame.Initialize(None)?;
        let mut format = source.GetPixelFormat()?;
        frame.SetPixelFormat(&mut format)?;
        let bitmap = WICConvertBitmapSource(&format, &source)?;
        frame.WriteSource(&bitmap, null())?;
        frame.Commit()?;
        encoder.Commit()?;
        let mut size = 0;
        output.Seek(0, STREAM_SEEK_END, Some(&mut size))?;
        output.Seek(0, STREAM_SEEK_SET, None)?;
        let mut data = vec![0; usize::try_from(size)?];
        output
            .Read(data.as_mut_ptr().cast(), data.len().try_into()?, None)
            .ok()?;
        Ok(data)
    }
}

#[cfg(target_os = "macos")]
fn decode(data: Vec<u8>, progress: &Progress) -> Result<Vec<u8>> {
    use objc2::AnyThread;
    use objc2_app_kit::{
        NSBitmapImageFileType, NSBitmapImageRep, NSCompositingOperation, NSDeviceRGBColorSpace,
        NSGraphicsContext, NSImage, NSImageInterpolation, NSRectFillUsingOperation,
    };
    use objc2_foundation::{NSData, NSDictionary, NSPoint, NSRect, NSSize};

    progress.check()?;
    let source = NSImage::initWithData(NSImage::alloc(), &NSData::with_bytes(&data))
        .ok_or("无法读取图片")?;
    let size = source.size();
    if !(size.width > 0.0 && size.height > 0.0 && size.width.is_finite() && size.height.is_finite())
    {
        return Err("图片尺寸无效".into());
    }
    let width = 44;
    let height = 36;
    let bitmap = unsafe {
        NSBitmapImageRep::initWithBitmapDataPlanes_pixelsWide_pixelsHigh_bitsPerSample_samplesPerPixel_hasAlpha_isPlanar_colorSpaceName_bytesPerRow_bitsPerPixel(
            NSBitmapImageRep::alloc(), std::ptr::null_mut(), width, height, 8, 4, true, false, NSDeviceRGBColorSpace, 0, 0,
        )
    }.ok_or("无法创建图标位图")?;
    let context =
        NSGraphicsContext::graphicsContextWithBitmapImageRep(&bitmap).ok_or("无法绘制图标")?;
    let bounds = NSSize::new(width as f64, height as f64);
    let scale = (bounds.width / size.width).min(bounds.height / size.height);
    let size = NSSize::new(size.width * scale, size.height * scale);
    let origin = NSPoint::new(
        (bounds.width - size.width) * 0.5,
        (bounds.height - size.height) * 0.5,
    );
    NSGraphicsContext::saveGraphicsState_class();
    NSGraphicsContext::setCurrentContext(Some(&context));
    NSRectFillUsingOperation(
        NSRect::new(NSPoint::new(0., 0.), bounds),
        NSCompositingOperation::Clear,
    );
    context.setImageInterpolation(NSImageInterpolation::High);
    source.drawInRect(NSRect::new(origin, size));
    NSGraphicsContext::restoreGraphicsState_class();
    let png = unsafe {
        bitmap.representationUsingType_properties(NSBitmapImageFileType::PNG, &NSDictionary::new())
    }
    .ok_or("无法编码图标 PNG")?;
    Ok(png.to_vec())
}

#[cfg(not(any(windows, target_os = "macos")))]
fn decode(_data: Vec<u8>, _progress: &Progress) -> Result<Vec<u8>> {
    Err("图片转换需要 Windows 或 macOS".into())
}

#[cfg(windows)]
pub fn validate(data: &[u8], progress: &Progress) -> Result<()> {
    use std::ptr::null;

    use windows::Win32::{
        Graphics::Imaging::{
            CLSID_WICImagingFactory2, GUID_ContainerFormatPng, IWICImagingFactory,
            WICBitmapCacheOnLoad, WICDecodeMetadataCacheOnLoad,
        },
        System::Com::{
            CLSCTX_INPROC_SERVER, COINIT_MULTITHREADED, CoCreateInstance, CoInitializeEx,
        },
    };

    progress.check()?;
    unsafe { CoInitializeEx(None, COINIT_MULTITHREADED).ok()? };
    let _runtime = Runtime;
    unsafe {
        let factory: IWICImagingFactory =
            CoCreateInstance(&CLSID_WICImagingFactory2, None, CLSCTX_INPROC_SERVER)?;
        let stream = factory.CreateStream()?;
        stream.InitializeFromMemory(data)?;
        let decoder =
            factory.CreateDecoderFromStream(&stream, null(), WICDecodeMetadataCacheOnLoad)?;
        if decoder.GetContainerFormat()? != GUID_ContainerFormatPng {
            return Err("图标文件需要 PNG 格式".into());
        }
        factory.CreateBitmapFromSource(&decoder.GetFrame(0)?, WICBitmapCacheOnLoad)?;
    }
    Ok(())
}

#[cfg(target_os = "macos")]
pub fn validate(data: &[u8], progress: &Progress) -> Result<()> {
    use objc2_app_kit::NSBitmapImageRep;
    use objc2_foundation::NSData;
    progress.check()?;
    if !data.starts_with(b"\x89PNG\r\n\x1a\n") {
        return Err("图标文件需要 PNG 格式".into());
    }
    let bitmap =
        NSBitmapImageRep::imageRepWithData(&NSData::with_bytes(data)).ok_or("无法读取 PNG 图标")?;
    if bitmap.bitmapData().is_null() {
        return Err("无法读取图标像素".into());
    }
    Ok(())
}

#[cfg(not(any(windows, target_os = "macos")))]
pub fn validate(_data: &[u8], _progress: &Progress) -> Result<()> {
    Err("图片读取需要 Windows 或 macOS".into())
}
