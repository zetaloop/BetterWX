mod loader;

use std::{
    collections::BTreeSet,
    fs,
    io::ErrorKind,
    ops::Range,
    path::{Path, PathBuf},
};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Prepared, Target},
    image::{Image, References, Symbols},
    progress::Progress,
    qrc,
    store::{self, Store},
};

const ROOT: &str = "gui";
const MENU: [&str; 2] = [
    "gui/icon/tray_icon/wechat_tray_icon_mac",
    "gui/icon/Status_Bar_Icon@2x",
];
const TRAY: [&str; 2] = [
    "gui/icon/tray_icon/wechat_tray_icon_win",
    "gui/icon/tray_window_icon/wechat_icon_64x64",
];
const ICONS: [&str; 2] = if cfg!(target_os = "macos") {
    MENU
} else {
    TRAY
};

const MODES: &[Mode<()>] = &[
    Mode {
        id: "mono",
        name: "单色",
        edits: (),
    },
    Mode {
        id: "color",
        name: "彩色",
        edits: (),
    },
];

pub const FEATURE: Feature = Feature {
    id: "tray-icon",
    name: "自定义托盘图标",
    description: "替换微信托盘图标",
    modes: if cfg!(target_os = "macos") {
        MODES
    } else {
        &[Mode::enabled(())]
    },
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

fn resource(data: &[u8]) -> Option<&'static str> {
    ICONS
        .into_iter()
        .find(|name| memchr::memmem::find(data, format!("/{name}\0").as_bytes()).is_some())
}

fn installed(target: &Path) -> Result<&'static str> {
    use object::{Object, ObjectSection, read::ReadCache};

    let cache = ReadCache::new(fs::File::open(target)?);
    let (offset, size) = Image::ranges(&cache)?[0];
    let file = object::File::parse(cache.range(offset, size))?;
    let section = if cfg!(target_os = "macos") {
        "__cstring"
    } else {
        ".rdata"
    };
    let data = file
        .section_by_name(section)
        .ok_or("找不到图标字符串节")?
        .data()?;
    resource(data).ok_or_else(|| "找不到托盘图标资源路径".into())
}

fn path(target: &Path, name: &str) -> Result<PathBuf> {
    Ok(root(target)?.join(name).with_extension("png"))
}

fn name(store: &Store) -> Option<&'static str> {
    *store
        .icon
        .get_or_init(|| resource(&store.files[&store.target].original))
}

pub fn location(store: &Store) -> Result<PathBuf> {
    path(&store.target, name(store).ok_or("找不到托盘图标资源路径")?)
}

fn original(source: &mut qrc::Source<'_>, name: &str, progress: &Progress) -> Result<Vec<u8>> {
    let path = format!("/{name}.png");
    Ok(source
        .read(BTreeSet::from([path]), progress)?
        .into_values()
        .next()
        .expect("requested icon"))
}

pub fn import(target: &Path, source: &Path, progress: &Progress) -> Result<()> {
    let data = fs::read(source)?;
    let step = progress.activity("读取图片");
    step.detail(store::display(source));
    let data = decode(data, progress)?;
    step.finish(format!("{} 字节", data.len()));
    store::write(&path(target, installed(target)?)?, &data, progress)
}

pub fn restore(source: &mut qrc::Source<'_>, progress: &Progress) -> Result<()> {
    let name = installed(source.target)?;
    let path = path(source.target, name)?;
    store::write(&path, &original(source, name, progress)?, progress)
}

pub fn initialize(store: &Store, patch: &Prepared, progress: &Progress) -> Result<bool> {
    let name = name(store).ok_or("找不到托盘图标资源路径")?;
    let target = path(&store.target, name)?;
    for candidate in std::iter::once(name).chain(ICONS.into_iter().filter(|&n| n != name)) {
        let file = path(&store.target, candidate)?;
        let data = match fs::read(&file) {
            Ok(data) => data,
            Err(error) if error.kind() == ErrorKind::NotFound => continue,
            Err(error) => return Err(error.into()),
        };
        validate(&data, progress).map_err(|error| format!("{}：{error}", store::display(&file)))?;
        if file == target {
            return Ok(false);
        }
        store::write(&target, &data, progress)?;
        return Ok(true);
    }
    let mut source = qrc::Source::loaded(store, std::slice::from_ref(patch));
    store::write(&target, &original(&mut source, name, progress)?, progress)?;
    Ok(true)
}

pub fn cleanup(store: &Store, source: &mut qrc::Source<'_>, progress: &Progress) -> Result<bool> {
    let Some(name) = name(store) else {
        return Ok(false);
    };
    let root = root(source.target)?;
    let path = path(source.target, name)?;
    let step = progress.activity("清理默认图标");
    let mut changed = false;
    match fs::read(&path) {
        Ok(data) => {
            if data == original(source, name, progress)? {
                progress.check()?;
                fs::remove_file(&path)?;
                changed = true;
                step.record(format!("删除 {}", store::display(&path)));
            }
        }
        Err(error) if error.kind() == ErrorKind::NotFound => {}
        Err(error) => return Err(error.into()),
    }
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
            changed = true;
            step.record(format!("删除 {}", store::display(directory)));
        }
    }
    step.finish("默认图标清理完成");
    Ok(changed)
}

pub fn pick() -> Result<Option<PathBuf>> {
    crate::dialog::pick("更换托盘图标", Vec::new())
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let native = image.format() == object::BinaryFormat::MachO;
    let icons = if native { MENU } else { TRAY };
    let mut symbols = image.find_many(
        icons.map(|name| (name, format!(":/{name}\0").into_bytes())),
        progress,
    )?;
    symbols.retain(|_, paths| !paths.is_empty());
    match symbols.len() {
        0 => return Err("找不到托盘图标资源路径".into()),
        1 => {}
        _ => return Err("无法唯一定位托盘图标资源路径".into()),
    }
    symbols.insert(ROOT.to_owned(), qrc::names(image, ROOT, progress)?);
    Ok(symbols)
}

struct Scan {
    symbols: Symbols,
    qrc: qrc::Scan,
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    let qrc = qrc::Scan::new(symbols[ROOT].clone());
    Box::new(Scan { symbols, qrc })
}

impl Analysis for Scan {
    fn resources(&self) -> qrc::Tables {
        self.qrc.tables.clone()
    }

    fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        _references: &References,
        progress: &Progress,
    ) -> Result<Vec<Edit>> {
        if crate::image::functions(ROOT, &self.symbols, _references).contains_key(&function.start) {
            self.qrc.visit(image, function, progress)?;
        }
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        _references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let step = progress.activity("准备托盘图标");
        let mut edits = self
            .symbols
            .iter()
            .filter(|(name, _)| *name != ROOT)
            .flat_map(|(_, paths)| paths)
            .map(|&address| {
                let offset = image.offset(address)?;
                Ok(Edit {
                    range: offset..offset + 1,
                    bytes: vec![b'.'],
                })
            })
            .collect::<Result<Vec<_>>>()?;
        if image.format() == object::BinaryFormat::MachO {
            let (path, [mono, color]) = loader::prepare(image, &step)?;
            edits.extend(path);
            let mut monochrome = edits.clone();
            monochrome.push(mono);
            edits.push(color);
            step.finish("菜单栏图标路径及显示模式");
            return Ok(vec![MODES[0].with(monochrome), MODES[1].with(edits)]);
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
