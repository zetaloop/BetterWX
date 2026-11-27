use std::{ffi::CStr, ops::Range};

use crate::{
    Result,
    feature::Edit,
    image::{Image, References, Symbols, functions, objc},
};

mod identifier;
mod publish;
mod queue;
mod service;
mod session;

pub(super) const LOGIN: &str = "WeChatApplication Did Login";
pub(super) const LOGOUT: &str = "WeChatApplication Will Logout";
pub(super) const APPLICATION: &str = "wechat_application.cc";

struct Origin {
    keys: [u64; 2],
    identifier: Range<u64>,
    metadata: u64,
    get: u64,
    send: u64,
}

fn unique<T>(mut values: impl Iterator<Item = T>, name: &str) -> Result<T> {
    values
        .next()
        .filter(|_| values.next().is_none())
        .ok_or_else(|| format!("无法唯一定位{name}").into())
}

fn origin(image: &Image<'_>, imports: &Symbols) -> Result<Origin> {
    let chains = image.chained_pointers()?;
    let (start, data) = image.section("__data")?;
    let pointers = image.pointers()?;
    let key = |s: &CStr| -> Result<u64> {
        let text = objc::string(image, chains, s)?;
        unique(
            pointers
                .range(start..start + data.len() as u64)
                .filter_map(|(&a, &v)| (v == text).then_some(a)),
            &s.to_string_lossy(),
        )
    };
    let (s, stubs) = image.section("__stubs")?;
    let stub = s..s + stubs.len() as u64;
    let arm = image.architecture() == object::Architecture::Aarch64;
    Ok(Origin {
        keys: [key(c"chatname")?, key(c"unique_id")?],
        identifier: objc::method(
            image,
            chains,
            c"MMNotificationService",
            c"removeNotificationByID:",
        )?,
        metadata: objc::string(image, chains, c"metadata")?,
        get: objc::import(imports, &stub, "_objc_getAssociatedObject", true)?,
        send: objc::import(imports, &stub, "_objc_msgSend", arm)?,
    })
}

pub(super) fn prepare(
    image: &Image<'_>,
    refs: &References,
    names: &Symbols,
    imports: &Symbols,
    slot: u64,
) -> Result<Vec<Edit>> {
    let origin = origin(image, imports)?;
    let unit = functions(APPLICATION, names, refs);
    let callback = |name| -> Result<Range<u64>> {
        unique(
            functions(name, names, refs)
                .iter()
                .filter(|(a, _)| unit.contains_key(*a))
                .map(|(_, r)| r.clone()),
            name,
        )
    };
    let chains = image.chained_pointers()?;
    let mut edits = session::prepare(
        image,
        &callback(LOGIN)?,
        &callback(LOGOUT)?,
        origin.keys,
        imports,
    )?;
    edits.extend(service::prepare(image, &origin, imports)?);
    let post = objc::method(
        image,
        chains,
        c"MMNotificationService",
        c"postNotification:content:chatName:uniqueId:AllowReply:",
    )?;
    edits.extend(publish::prepare(image, &post, &origin, imports, slot)?);
    edits.extend(queue::prepare(image, &post, &origin, imports)?);
    Ok(edits)
}
