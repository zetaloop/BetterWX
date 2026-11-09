use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions},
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
const FUNCTIONS: [&str; 9] = [
    REVOKE, DELETE, SORT, ADD, UNREAD, SESSION, VIEW, SUMMARY, REFRESH,
];

pub const FEATURE: Feature = Feature {
    id: "revoke",
    name: "防撤回",
    description: "自己的消息仍可正常撤回",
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
}

fn unique<T>(values: Vec<T>, description: &str) -> Result<T> {
    let [value]: [T; 1] = values
        .try_into()
        .map_err(|_| format!("无法唯一定位{description}"))?;
    Ok(value)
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
            names.extend([GROUP, TIME.trim_end_matches('\0'), FILE]);
            xlog::literals(image, &names, progress)
        }
        _ => Err("无法分析该映像的消息撤回".into()),
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan { symbols })
}

impl Analysis for Scan {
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
        let names = xlog::names(image, FUNCTIONS);
        let sources = match image.format() {
            BinaryFormat::Pe => None,
            BinaryFormat::MachO => Some(functions(FILE, &self.symbols, references)),
            _ => return Err("无法分析该映像的消息撤回".into()),
        };
        let mut found = BTreeMap::new();
        let mut targets = BTreeSet::new();
        for (&name, symbol) in FUNCTIONS.iter().zip(names) {
            let matches = functions(symbol, &self.symbols, references);
            if name == DELETE {
                if sources.is_none() {
                    unique(matches.values().cloned().collect(), name)?;
                }
                targets.extend(matches.keys().copied());
                continue;
            }
            found.insert(
                name,
                unique(
                    matches
                        .values()
                        .filter(|function| {
                            sources.as_ref().is_none_or(|sources| {
                                name != VIEW || sources.contains_key(&function.start)
                            })
                        })
                        .cloned()
                        .collect(),
                    name,
                )?,
            );
        }
        let mut wrappers = BTreeSet::new();
        for target in image
            .calls(&found[REVOKE])?
            .into_iter()
            .map(|(_, target)| target)
            .collect::<BTreeSet<_>>()
        {
            let Some(function) = image.function(target)? else {
                continue;
            };
            if image
                .calls(&function)?
                .iter()
                .any(|(_, target)| targets.contains(target))
            {
                wrappers.insert(target);
            }
        }
        let deletion = unique(wrappers.into_iter().collect(), "原生删除包装函数")?;
        let edits = match (image.format(), image.architecture()) {
            (BinaryFormat::Pe, Architecture::X86_64) => {
                x64::pe::prepare(image, &found, &self.symbols, references, deletion, progress)?
            }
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
                        &found,
                        &self.symbols,
                        references,
                        deletion,
                        insert,
                        progress,
                    )?,
                    Architecture::Aarch64 => arm64::prepare(
                        image,
                        &found,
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
