use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, Query, References, Symbols, functions, locate},
    progress::Progress,
    xlog,
};

mod arm64;
mod x64;

const REVOKE: &str = "kernel::manager::MessageRevokeManager::CoReplaceOriginMessageByRevoke";
const DELETE: &str = "kernel::manager::MessageManager::DeleteMessages";
const SORT: &str = "kernel::manager::MessageStorage::CheckSortSeqIfNeeded";
const ADD: &str = "kernel::manager::MessageStorageImpl::CoAddMessageToDB";
const UNREAD: &str = "kernel::manager::SessionManager::UpdateSessionUnreadWithRevokedMessage";
const SESSION: &str = "kernel::manager::SessionStorageImpl::CoUpdateSessionWithRevokedMessageToDB";
const VIEW: &str = "virtual mmui::ChatMessageViewModel::OnMessageRevoke";
const GROUP: &str = "[group msg]add groupinfo in revoked group msg:";
const SUMMARY: &str = "kernel::service::SessionService::CoHandleMessageRevoke";
const REFRESH: &str = "kernel::service::SessionService::CoHandleRevokedMessageOutOfDate";
const TIME: &str = "revoketime\0";
const POSITION: &str = "invalid string position\0";
const PREFIX: &str = "已阻止 ";
const FILE: &str = "chat_message_viewmodel.cc";
const INSERT: &str =
    "__ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm";
const DELETION: &str = "原生删除包装函数";
const FUNCTIONS: [&str; 9] = [
    REVOKE, DELETE, SORT, ADD, UNREAD, SESSION, VIEW, SUMMARY, REFRESH,
];

pub const FEATURE: Feature = Feature {
    id: "revoke",
    name: "防撤回",
    description: "自己的消息仍可正常撤回",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Message {
    local: i64,
    server: i64,
}

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
    targets: BTreeSet<u64>,
    wrappers: BTreeMap<u64, BTreeSet<u64>>,
    plan: Option<x64::pe::Plan>,
}

fn unique<T>(values: Vec<T>, description: &str) -> Result<T> {
    let [value]: [T; 1] = values
        .try_into()
        .map_err(|_| format!("无法唯一定位{description}"))?;
    Ok(value)
}

fn cleanups(
    image: &Image<'_>,
    function: u64,
    host: Range<u64>,
    calls: Vec<(Range<u64>, u64)>,
) -> Result<Vec<Edit>> {
    let table = image.exception_sites(function)?;
    let inner = table
        .iter()
        .filter(|s| host.start <= s.range.start && s.range.end <= host.end)
        .collect::<Vec<_>>();
    if inner.len() != calls.len() {
        return Err("撤回异常调用表布局不符".into());
    }
    let mut edits = Vec::new();
    for (slot, (call, old)) in inner.into_iter().zip(calls) {
        let state = table
            .iter()
            .find(|s| s.range.contains(&old))
            .ok_or("缺少原生异常范围")?;
        if state.action != slot.action || state.landing == 0 {
            return Err("原生清理状态不匹配".into());
        }
        edits.push(slot.edit(function, call, state.landing)?);
    }
    for s in table
        .iter()
        .filter(|s| s.range.start < host.start && s.range.end > host.start)
    {
        edits.push(s.edit(function, s.range.start..host.start, s.landing)?);
    }
    for s in table
        .iter()
        .filter(|s| s.range.start < host.end && s.range.end > host.end)
    {
        edits.push(s.edit(function, host.end..s.range.end, s.landing)?);
    }
    Ok(edits)
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let mut names = xlog::names(image, FUNCTIONS).to_vec();
    match image.format() {
        BinaryFormat::Pe => {
            names.push(GROUP);
            let mut symbols = xlog::find(image, &names, progress)?;
            symbols.extend(image.find_many(
                [TIME, POSITION].map(|text| (text, text.as_bytes())),
                progress,
            )?);
            Ok(symbols)
        }
        BinaryFormat::MachO => {
            names.push(FILE);
            let mut symbols = xlog::methods(image, &names, progress)?;
            symbols.extend(xlog::literals(
                image,
                &[TIME.trim_end_matches('\0')],
                progress,
            )?);
            Ok(symbols)
        }
        _ => Err("无法分析该映像的消息撤回".into()),
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: BTreeMap::new(),
        targets: BTreeSet::new(),
        wrappers: BTreeMap::new(),
        plan: None,
    })
}

impl Analysis for Scan {
    fn queries(&self, _image: &Image<'_>, _references: &References) -> Vec<Query<'static>> {
        self.plan
            .as_ref()
            .map_or_else(Vec::new, x64::pe::Plan::queries)
    }

    fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Edit>> {
        let names = xlog::names(image, FUNCTIONS);
        let sources = match image.format() {
            BinaryFormat::Pe => None,
            BinaryFormat::MachO => Some(functions(FILE, &self.symbols, references)),
            _ => return Err("无法分析该映像的消息撤回".into()),
        };
        for (&name, symbol) in FUNCTIONS.iter().zip(names) {
            if !functions(symbol, &self.symbols, references).contains_key(&function.start)
                || (name == VIEW
                    && sources
                        .as_ref()
                        .is_some_and(|sources| !sources.contains_key(&function.start)))
            {
                continue;
            }
            if name == DELETE {
                if self.targets.insert(function.start) {
                    if image.format() == BinaryFormat::Pe {
                        locate(&mut self.found, name, function, image, progress)?;
                    } else {
                        progress.activity("定位函数").finish(format!(
                            "{name}；RVA 0x{:08X}",
                            function.start - image.base(),
                        ));
                    }
                }
                continue;
            }
            if locate(&mut self.found, name, function, image, progress)? && name == REVOKE {
                for target in image
                    .calls(function)?
                    .into_iter()
                    .map(|(_, target)| target)
                    .collect::<BTreeSet<_>>()
                {
                    if let Some(function) = image.function(target)? {
                        self.wrappers.insert(
                            target,
                            image
                                .calls(&function)?
                                .into_iter()
                                .map(|(_, target)| target)
                                .collect(),
                        );
                    }
                }
            }
        }
        for (&target, calls) in &self.wrappers {
            if !calls.is_disjoint(&self.targets) {
                let function = image.function(target)?.ok_or("找不到原生删除包装函数")?;
                locate(
                    &mut self.found,
                    DELETION,
                    &(target..function.end),
                    image,
                    progress,
                )?;
            }
        }
        if image.format() == BinaryFormat::Pe
            && self.plan.is_none()
            && FUNCTIONS.iter().all(|name| self.found.contains_key(name))
            && let Some(deletion) = self.found.get(DELETION)
        {
            self.plan = Some(x64::pe::message(
                image,
                &self.symbols,
                &self.found,
                deletion.start,
                progress,
            )?);
        }
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        for name in FUNCTIONS
            .into_iter()
            .filter(|name| *name != DELETE)
            .chain([DELETION])
        {
            if !self.found.contains_key(name) {
                return Err(format!("无法唯一定位{name}").into());
            }
        }
        if self.targets.is_empty() {
            return Err(format!("无法唯一定位{DELETE}").into());
        }
        let found = &self.found;
        let deletion = found[DELETION].start;
        let edits = match (image.format(), image.architecture()) {
            (BinaryFormat::Pe, Architecture::X86_64) => x64::pe::finish(
                image,
                self.plan.ok_or("找不到消息保留流程")?,
                &self.symbols,
                references,
                progress,
            )?,
            (BinaryFormat::MachO, architecture) => {
                let imports = image.imports()?;
                let mut insert = Vec::new();
                for &address in imports.get(INSERT).ok_or("找不到原生字符串插入函数")? {
                    for caller in references.get(address).into_iter().flatten() {
                        if image
                            .calls(caller)?
                            .iter()
                            .any(|(_, target)| *target == address)
                        {
                            insert.push(address);
                            break;
                        }
                    }
                }
                let insert = unique(insert, "原生字符串插入入口")?;
                match architecture {
                    Architecture::X86_64 => x64::macho::prepare(
                        image,
                        found,
                        &self.symbols,
                        references,
                        deletion,
                        insert,
                        progress,
                    )?,
                    Architecture::Aarch64 => arm64::prepare(
                        image,
                        found,
                        &self.symbols,
                        references,
                        deletion,
                        insert,
                        progress,
                    )?,
                    _ => return Err("无法分析该架构的消息撤回".into()),
                }
            }
            _ => return Err("无法分析该架构的消息撤回".into()),
        };
        Ok(vec![Mode::enabled(edits)])
    }
}
