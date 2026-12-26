use std::{collections::BTreeSet, ops::Range};

use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{ExceptionSite, Image, References, Symbols, functions},
    progress::Progress,
    xlog,
};

mod arm64;
mod x64;

pub const FEATURE: Feature = Feature {
    id: "copy-quotes",
    name: "复制带上引用",
    description: "复制聊天记录时用 > 标出被引用的消息",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan: |symbols| Box::new(Scan(symbols)),
    }],
};

const MIME: &str = "x-xwechat-multiselect-copy";
const METHODS: [&str; 3] = [
    "mmui::BaseChatBubbleReferItemViewModel::GetReferPartialText",
    "virtual mmui::BaseChatBubbleReferItemViewModel::NavigateToReferredMessage",
    "kernel::manager::GetOriginReferingMessage",
];
const LIMIT: u32 = 80;
const NAME: &str = "\n> %.*s%s：\0";
const TEXT: &[u8] = b"%.*s%s\0";

struct Scan(Symbols);

struct Reference {
    id: u64,
    get: u64,
    name: u64,
    text: u64,
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let mut symbols = xlog::methods(image, &xlog::names(image, METHODS), progress)?;
    symbols.extend(xlog::literals(image, &[MIME], progress)?);
    Ok(symbols)
}

fn unique<T>(mut items: impl Iterator<Item = T>, name: &str) -> Result<T> {
    match (items.next(), items.next()) {
        (Some(item), None) => Ok(item),
        _ => Err(format!("无法唯一定位{name}").into()),
    }
}

fn reference(image: &Image<'_>, symbols: &Symbols, refs: &References) -> Result<Reference> {
    let [partial, navigate, origin] = xlog::names(image, METHODS);
    let calls = |f: &Range<u64>| -> Result<Vec<u64>> {
        Ok(image.calls(f)?.into_iter().map(|(_, t)| t).collect())
    };
    let method = |name| {
        calls(&unique(
            functions(name, symbols, refs).values().cloned(),
            name,
        )?)
    };
    let origin = method(origin)?;
    let navigate = method(navigate)?;
    let partial = unique(functions(partial, symbols, refs).values().cloned(), partial)?;
    let &[message, get, ..] = calls(&partial)?.as_slice() else {
        return Err("找不到引用消息读取函数".into());
    };
    if !origin.contains(&get) {
        return Err("无法确认引用消息来源".into());
    }
    let users = || refs.get(get).into_iter().flatten();
    let id = unique(
        users().filter(|f| navigate.contains(&f.start)),
        "引用消息编号",
    )?;
    let check = calls(id)?;
    let bind = unique(
        users().filter(|f| {
            refs.get(partial.start)
                .into_iter()
                .flatten()
                .any(|p| p == *f)
        }),
        "引用气泡初始化",
    )?;
    let bind = calls(bind)?;
    // The bubble reads the author before choosing between the live view and the stored reference.
    let mut found = Vec::new();
    for f in users() {
        let c = calls(f)?;
        let Some(rest) = c
            .strip_prefix(&[message])
            .and_then(|s| s.strip_prefix(&check[..]))
        else {
            continue;
        };
        let [original, name, ..] = rest else { continue };
        if !bind.contains(original) {
            continue;
        }
        let Some(i) = rest.iter().position(|&t| t == message) else {
            continue;
        };
        for &text in &rest[i + 1..] {
            let Some(body) = image.function(text)?.filter(|r| r.start == text) else {
                continue;
            };
            let summary = match image.architecture() {
                Architecture::X86_64 => x64::summary(image, &body)?,
                Architecture::Aarch64 => arm64::summary(image, &body)?,
                _ => false,
            };
            if summary {
                found.push(Reference {
                    id: id.start,
                    get,
                    name: *name,
                    text,
                });
            }
        }
    }
    unique(found.into_iter(), "引用人和引用摘要")
}

// StringPrintf and StringAppendF are the variadic callers of the same formatter.
fn append(image: &Image<'_>, refs: &References, format: u64) -> Result<u64> {
    let outer = image.function(format)?.ok_or("找不到时间格式函数")?;
    let inner = image.calls(&outer)?.first().ok_or("找不到格式化调用")?.1;
    unique(
        refs.get(inner).into_iter().flatten().filter_map(|f| {
            if f.start == format {
                return None;
            }
            let variadic = match image.architecture() {
                Architecture::X86_64 => x64::variadic(image, f, inner),
                Architecture::Aarch64 => arm64::variadic(image, f, inner),
                _ => false,
            };
            variadic.then_some(f.start)
        }),
        "追加格式化文本",
    )
}

impl Analysis for Scan {
    fn visit(
        &mut self,
        _: &Image<'_>,
        _: &Range<u64>,
        _: &References,
        _: &Progress,
    ) -> Result<Vec<Edit>> {
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        refs: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let step = progress.activity("准备复制引用补丁");
        let api = reference(image, &self.0, refs)?;
        let mut candidates = BTreeSet::new();
        for &writer in functions(MIME, &self.0, refs).keys() {
            for task in refs.get(writer).into_iter().flatten() {
                let calls = image.calls(task)?;
                if let Some(end) = calls.iter().position(|&(_, t)| t == writer) {
                    candidates.extend(calls[..end].iter().map(|&(_, t)| t));
                }
            }
        }
        let mut found = Vec::new();
        for address in candidates {
            let Some(f) = image.function(address)?.filter(|r| r.start == address) else {
                continue;
            };
            let header = match image.architecture() {
                Architecture::X86_64 => x64::header(image, &f)?,
                Architecture::Aarch64 => arm64::header(image, &f)?,
                _ => None,
            };
            if let Some(header) = header {
                found.push((f, header));
            }
        }
        let (f, header) = unique(found.into_iter(), "逐条复制的时间和正文")?;
        let task = unique(refs.get(f.start).into_iter().flatten(), "逐条复制任务")?;
        let site = unique(
            image
                .calls(task)?
                .into_iter()
                .filter_map(|(ip, t)| (t == f.start).then_some(ip)),
            "逐条复制调用",
        )?;
        let append = append(image, refs, header.format)?;
        // The transcript item and the original message share a local ID but have different layouts.
        let (compiled, mut edits) = match image.architecture() {
            Architecture::X86_64 => {
                let (source, edits) = x64::source(image, task, site)?;
                (
                    x64::compile(image, &f, &header, &api, append, source)?,
                    edits,
                )
            }
            Architecture::Aarch64 => (
                arm64::compile(image, &f, &header, &api, append)?,
                arm64::source(image, task, site)?,
            ),
            _ => return Err("无法分析该架构的复制引用".into()),
        };
        edits.extend(compiled.edits(image, f.start, &header)?);
        step.finish(format!("{} 处修改", edits.len()));
        Ok(vec![Mode::enabled(edits)])
    }
}

struct Header {
    area: Range<u64>,
    format: u64,
    call: u64,
    temporary: i64,
}

struct Compiled {
    bytes: Vec<u8>,
    live: Range<u64>,
    end: u64,
}

impl Compiled {
    fn edits(self, image: &Image<'_>, function: u64, header: &Header) -> Result<Vec<Edit>> {
        let area = &header.area;
        let size = (area.end - area.start) as usize;
        if self.bytes.len() > size {
            return Err(format!("引用摘要需要 {} 字节，可用 {size} 字节", self.bytes.len()).into());
        }
        let offset = image.offset(area.start)?;
        let mut edits = vec![Edit {
            range: offset..offset + self.bytes.len(),
            bytes: self.bytes,
        }];
        // Reuse the formatted time's temporary and its cleanup for each returned string.
        if image.format() == BinaryFormat::Pe {
            let states = image.exception_states(function)?;
            let i = states.partition_point(|s| s.instruction < area.start);
            let j = states.partition_point(|s| s.instruction < area.end);
            let [live, output, end] = &states[i..j] else {
                return Err("找不到复制字符串的异常状态".into());
            };
            if i == 0
                || states[i - 1].state != output.state
                || live.state == output.state
                || end.state != -1
            {
                return Err("复制字符串的异常清理不匹配".into());
            }
            for (s, address) in [
                (live, self.live.start),
                (output, self.live.end),
                (end, self.end),
            ] {
                edits.push(Edit {
                    range: s.offset..s.offset + 4,
                    bytes: u32::try_from(address - image.base())?
                        .to_le_bytes()
                        .to_vec(),
                });
            }
        } else {
            let sites = image.exception_sites(function)?;
            let i = sites
                .iter()
                .position(|s| s.range.contains(&header.call))
                .ok_or("找不到时间格式化清理")?;
            let outer = &sites[i];
            let temp = sites[i + 1..]
                .iter()
                .find(|s| s.landing != 0 && s.range.start < area.end)
                .ok_or("缺少时间字符串清理")?;
            let last = sites[i..]
                .iter()
                .take_while(|s| s.range.start < area.end)
                .last()
                .unwrap();
            edits.push(ExceptionSite::table(
                function,
                outer.record.start..last.record.end,
                [
                    (
                        outer.range.start..self.live.start,
                        outer.landing,
                        outer.action,
                    ),
                    (self.live.clone(), temp.landing, temp.action),
                    (
                        self.live.end..last.range.end.max(self.end),
                        last.landing,
                        last.action,
                    ),
                ],
            )?);
        }
        Ok(edits)
    }
}
