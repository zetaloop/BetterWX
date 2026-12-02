use std::{collections::BTreeMap, ops::Range};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, Query, References, Symbols, functions},
    progress::Progress,
    xlog,
};

mod arm64;
mod x64;

const MENU: &str = "virtual mmui::ChatEmoticonItemViewModel::BuildContextMenuCustomizePart";
const CONSTRUCT: &str = "ChatEmoticonItemViewModel";
const CLICK: &str = "virtual mmui::ChatImageItemViewModel::OnBubbleClicked";
const RECORD: &str = "mmui::BaseMessageViewModel::OpenRecordPreview";
const PREVIEW: &str = "PreviewChatDownload";
const COPY: &str =
    "mmui::BaseChatMessageItemViewModel::OnMenuCopyMessageResource()::(lambda)::operator()";
const EXPORT: &str = "kernel::service::FileService::CopyToWriteAblePath(const kernel::MessageWrapper &)::(lambda)::operator()";
const DOWNLOAD: &str = "mmui::ChatFileItemViewModel::AddDownloadAction";
const BUFFER: &str = "kernel::manager::EmoticonManager::GetEmoticonDataWithMd5";
const INFO: &str = "kernel::EmoticonMsgInfo::GenMsgInfoFromMessage";
const EXTRA: &str = "virtual kernel::EmoticonMessageExtInfo::CopyFromOriginOnForward";
const READ: &str = "kernel::manager::ReadEmoticonData";
const SYNC_READ: &str = "kernel::manager::SyncReadEmoticonData";
const CONVERT: &str = "kernel::imageutil::ConvertWxam2Jpg";
const IMAGE_COPY: &str = "kernel::imageutil::CopyImage2Jpeg";
const FORMAT: &str = "kernel::imageutil::GetImageFormat";
const EXTENSION: &str = "kernel::imageutil::GetImageFormatStr";
const WRITE: &str = "kernel::fileutil::WriteFile";
const TEMP: &str = "RWTemp";
const NAMES: &[&str] = &[
    MENU, CONSTRUCT, CLICK, RECORD, PREVIEW, COPY, EXPORT, DOWNLOAD, BUFFER, INFO, EXTRA, READ,
    SYNC_READ, CONVERT, IMAGE_COPY, FORMAT, EXTENSION, WRITE,
];
const CONTEXTS: &[(&str, &str)] = &[
    (MENU, "chat_emoticon_item_view_model.cc"),
    (CLICK, "chat_image_item_view_model.cc"),
    (RECORD, "base_message_viewmodel.cc"),
    (EXPORT, "file_service.cc"),
];

type Functions = BTreeMap<&'static str, BTreeMap<u64, Range<u64>>>;

pub const FEATURE: Feature = Feature {
    id: "emoticon",
    name: "表情复制图片",
    description: "预览和复制动画表情",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Scan {
    symbols: Symbols,
}

struct Native {
    menu: Range<u64>,
    view_table: u64,
    copy: Range<u64>,
    schedule: Range<u64>,
    worker: Range<u64>,
    convert: Range<u64>,
    encoder: Range<u64>,
    filename: Range<u64>,
    click: Range<u64>,
    delegate: Range<u64>,
    preview: Range<u64>,
    loader: u64,
    info: u64,
    info_field: i64,
    message_field: i64,
    copy_table: u64,
    copy_text: u64,
    copy_blocked: u64,
    path: u64,
    exists: u64,
    path_destroy: u64,
    string_destroy: u64,
    shared_destroy: u64,
    set_destroy: u64,
    data_destroy: u64,
    utf8: u64,
    md5: u64,
    key: u64,
    read: u64,
    image_check: u64,
    format: u64,
    extension: u64,
    write: u64,
    image_copy: u64,
}

fn unique<T>(values: Vec<T>, name: &str) -> Result<T> {
    let count = values.len();
    let [value]: [T; 1] = values
        .try_into()
        .map_err(|_| format!("无法唯一定位{name}：找到 {count} 处"))?;
    Ok(value)
}

fn callers(references: &References, address: u64) -> Vec<Range<u64>> {
    references
        .get(address)
        .into_iter()
        .flatten()
        .map(|function| (function.start, function.clone()))
        .collect::<BTreeMap<_, _>>()
        .into_values()
        .collect()
}
fn preview_route(
    image: &Image<'_>,
    references: &References,
    record: u64,
    loader: u64,
    progress: &Progress,
) -> Result<(Range<u64>, Range<u64>, u64)> {
    use std::collections::BTreeSet;
    let delegate = unique(callers(references, record), "媒体预览分派")?;
    let targets: BTreeSet<_> = image
        .calls(&delegate)?
        .into_iter()
        .map(|(_, t)| t)
        .collect();
    let mut pending = vec![loader];
    let mut seen = BTreeSet::from([loader]);
    let mut previews = BTreeMap::new();
    while let Some(target) = pending.pop() {
        progress.check()?;
        for r in callers(references, target) {
            let edge = match image.architecture() {
                object::Architecture::X86_64 => image.instructions(&r)?.iter().any(|op| {
                    matches!(
                        op.mnemonic(),
                        iced_x86::Mnemonic::Call | iced_x86::Mnemonic::Jmp
                    ) && op.op0_kind() == iced_x86::OpKind::NearBranch64
                        && op.near_branch_target() == target
                }),
                object::Architecture::Aarch64 => crate::image::arm64::instructions(image, &r)?
                    .iter()
                    .any(|op| {
                        matches!(
                            op.mnemonic(),
                            exarmo_aarch64::Mnemonic::B | exarmo_aarch64::Mnemonic::Bl
                        ) && op.condition().is_none()
                            && op.branch().target == Some(target)
                    }),
                _ => false,
            };
            if !edge {
                continue;
            }
            if targets.contains(&r.start) {
                previews.insert((r.start, target), r);
            } else if seen.insert(r.start) {
                pending.push(r.start);
            }
        }
    }
    let ((_, target), r) = unique(previews.into_iter().collect(), "消息预览构造")?;
    Ok((delegate, r, target))
}

fn pointed(image: &Image<'_>, address: u64) -> Result<u64> {
    if let Some(&target) = image.pointers()?.get(&address) {
        return Ok(target);
    }
    Ok(u64::from_le_bytes(image.data(address, 8)?.try_into()?))
}

fn rtti(image: &Image<'_>, address: u64) -> Result<Option<(u64, i64)>> {
    let Some(previous) = address.checked_sub(8) else {
        return Ok(None);
    };
    let Ok(locator) = pointed(image, previous) else {
        return Ok(None);
    };
    if image.format() == object::BinaryFormat::MachO {
        let Some(start) = address.checked_sub(16) else {
            return Ok(None);
        };
        let pointers = image.pointers()?;
        if pointers.contains_key(&start) || !pointers.contains_key(&locator.wrapping_add(8)) {
            return Ok(None);
        }
        let offset = i64::from_le_bytes(image.data(start, 8)?.try_into()?);
        return Ok(Some((
            locator,
            offset.checked_neg().ok_or("虚表对象偏移溢出")?,
        )));
    }
    let Ok(data) = image.data(locator, 24) else {
        return Ok(None);
    };
    if u32::from_le_bytes(data[..4].try_into()?) != 1
        || image.base() + u64::from(u32::from_le_bytes(data[20..24].try_into()?)) != locator
    {
        return Ok(None);
    }
    Ok(Some((
        image.base() + u64::from(u32::from_le_bytes(data[12..16].try_into()?)),
        i64::from(u32::from_le_bytes(data[4..8].try_into()?)),
    )))
}

fn tables(image: &Image<'_>, addresses: impl IntoIterator<Item = u64>) -> Result<Vec<u64>> {
    let mut found = Vec::new();
    for address in addresses {
        if rtti(image, address)?.is_none() {
            continue;
        }
        let offset = if image.format() == object::BinaryFormat::MachO {
            0
        } else {
            16
        };
        if let Ok(target) = pointed(image, address + offset)
            && image.data(target, 1).is_ok()
        {
            found.push(address);
        }
    }
    Ok(found)
}

fn slots(image: &Image<'_>, method: u64, references: &References) -> Result<Vec<(u64, u64, i64)>> {
    let pointers;
    let entries = if image.format() == object::BinaryFormat::MachO {
        pointers = image
            .pointers()?
            .iter()
            .filter_map(|(&address, &target)| (target == method).then_some(address))
            .collect::<Vec<_>>();
        pointers.as_slice()
    } else {
        references.matches(None, &method.to_le_bytes())?
    };
    let mut found = Vec::new();
    for &slot in entries {
        if slot % 8 != 0 {
            continue;
        }
        let mut cursor = slot;
        while cursor >= image.base() + 8 {
            let pointer = pointed(image, cursor - 8)?;
            if image.data(pointer, 24).is_err() {
                break;
            }
            if let Some((_, offset)) = rtti(image, cursor)? {
                found.push((cursor, slot - cursor, offset));
                break;
            }
            cursor -= 8;
        }
    }
    Ok(found)
}

fn table(image: &Image<'_>, method: u64, references: &References) -> Result<(u64, u64)> {
    unique(
        slots(image, method, references)?
            .into_iter()
            .filter_map(|(table, slot, offset)| (offset == 0).then_some((table, slot)))
            .collect(),
        "消息视图虚函数表",
    )
}

fn names(image: &Image<'_>) -> Vec<(&'static str, &'static str)> {
    NAMES
        .iter()
        .map(|&name| {
            let symbol = if image.format() == object::BinaryFormat::MachO && name == COPY {
                "OnMenuCopyMessageResource"
            } else {
                name
            };
            (name, xlog::names(image, [symbol])[0])
        })
        .collect()
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let mut names: Vec<_> = names(image).into_iter().map(|(_, symbol)| symbol).collect();
    if image.format() == object::BinaryFormat::MachO {
        names.extend(CONTEXTS.iter().map(|(_, context)| *context));
        let mut symbols = xlog::methods(image, &names, progress)?;
        symbols.extend(xlog::literals(image, &[TEMP], progress)?);
        return Ok(symbols);
    }
    let mut symbols = xlog::find(image, &names, progress)?;
    let name: Vec<_> = TEMP
        .encode_utf16()
        .chain([0])
        .flat_map(u16::to_le_bytes)
        .collect();
    symbols.insert(TEMP.to_owned(), image.find(TEMP, &name, progress)?);
    Ok(symbols)
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan { symbols })
}

impl Analysis for Scan {
    fn queries(&self, image: &Image<'_>, references: &References) -> Vec<Query<'static>> {
        if image.format() != object::BinaryFormat::Pe {
            return Vec::new();
        }
        let mut queries = Vec::new();
        let mut add = |address: u64| {
            queries.push(Query {
                name: "虚函数入口",
                bytes: address.to_le_bytes().to_vec(),
                section: None,
            })
        };
        for symbol in [MENU, COPY, EXPORT, EXTRA, CLICK, RECORD] {
            let found = functions(symbol, &self.symbols, references);
            if matches!(symbol, EXPORT | EXTRA) {
                for &address in found.keys() {
                    add(address);
                }
            } else if found.len() == 1
                && let Some((&address, _)) = found.first_key_value()
            {
                if symbol == RECORD {
                    if let [delegate] = callers(references, address).as_slice() {
                        add(delegate.start);
                    }
                } else {
                    add(address);
                }
            }
        }
        queries
    }

    fn visit(
        &mut self,
        _image: &Image<'_>,
        _function: &Range<u64>,
        _references: &References,
        _progress: &Progress,
    ) -> Result<Vec<Edit>> {
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let mut found = Functions::new();
        for (name, symbol) in names(image).into_iter().chain([(TEMP, TEMP)]) {
            let mut candidates = functions(symbol, &self.symbols, references).into_owned();
            if image.format() == object::BinaryFormat::MachO
                && let Some((_, context)) = CONTEXTS.iter().find(|(key, _)| *key == name)
            {
                let sources = functions(context, &self.symbols, references);
                candidates.retain(|address, _| sources.contains_key(address));
            }
            found.insert(name, candidates);
        }
        let (step, edits) = match image.architecture() {
            object::Architecture::X86_64 => {
                let native = x64::find(image, &found, references, progress)?;
                let step = progress.activity("准备表情补丁");
                (step, x64::prepare(image, &native, references)?)
            }
            object::Architecture::Aarch64 => {
                let step = progress.activity("准备表情补丁");
                (step, arm64::prepare(image, references, &found, progress)?)
            }
            _ => return Err("无法分析该架构的表情处理".into()),
        };
        step.finish(format!("{} 处修改", edits.len()));
        Ok(vec![Mode::enabled(edits)])
    }
}
