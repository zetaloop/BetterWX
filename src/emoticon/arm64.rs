use super::*;
use std::collections::BTreeSet;

mod body;
mod export;
mod menu;
mod preview;
mod tail;
mod wxgf;

pub(super) fn prepare(
    image: &Image<'_>,
    refs: &References,
    found: &Functions,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let named = |k: &str| unique(found[k].values().cloned().collect(), k);
    let range = |t| -> Result<Range<u64>> {
        image
            .function(t)?
            .filter(|r| r.start == t)
            .ok_or_else(|| format!("找不到函数：{t:#x}").into())
    };
    let (delegate, view, loader) = super::preview_route(
        image,
        refs,
        named(RECORD)?.start,
        named(PREVIEW)?.start,
        progress,
    )?;
    let file = unique(callers(refs, named(DOWNLOAD)?.start), "文件消息菜单")?;
    let copy = named(COPY)?;
    let mut tables_found = BTreeSet::new();
    for t in tables(image, image.addresses(&file)?)? {
        let a = pointed(image, t + 48)?;
        if let Some(r) = image.function(a)?
            && r.start == a
            && image.calls(&r)?.iter().any(|(_, t)| *t == copy.start)
        {
            tables_found.insert(t);
        }
    }
    let table = unique(tables_found.into_iter().collect(), "复制菜单回调")?;
    let actions = menu::menu_api(image, found, &file, table)?;
    let copied = image
        .calls(&copy)?
        .into_iter()
        .map(|(_, t)| t)
        .collect::<BTreeSet<_>>();
    let extension = named(EXTENSION)?.start;
    let mut candidates = BTreeSet::new();
    for w in callers(refs, extension) {
        let names = image
            .calls(&w)?
            .into_iter()
            .filter(|(_, t)| found[TEMP].contains_key(t))
            .collect::<Vec<_>>();
        let [(_, filename)] = names.as_slice() else {
            continue;
        };
        for schedule in callers(refs, w.start) {
            if !found[EXPORT].contains_key(&schedule.start) {
                continue;
            }
            for (tab, _, _) in slots(image, schedule.start, refs)? {
                if callers(refs, tab).iter().any(|r| copied.contains(&r.start)) {
                    candidates.insert((schedule.start, w.start, *filename));
                }
            }
        }
    }
    let (schedule, worker, filename) = unique(candidates.into_iter().collect(), "资源复制任务")?;
    let worker = range(worker)?;
    let api = export::api(image, refs, found, &worker)?;
    let shared = tail::tail(image, refs, &worker, filename)?;
    let mut edits = preview::preview(image, refs, found, &view, loader)?;
    let (clicks, kind) = preview::click(image, refs, found, &view, &delegate)?;
    edits.extend(clicks);
    edits.extend(menu::menu(
        image,
        &named(MENU)?,
        table,
        actions,
        api.string_drop,
    )?);
    edits.extend(export::clipboard(image, &copy, kind)?);
    edits.extend(export::filename(image, &range(filename)?)?);
    edits.extend(export::schedule(image, &range(schedule)?)?);
    edits.extend(wxgf::encoder(image, &range(api.encoder)?)?);
    edits.extend(wxgf::convert(image, &named(CONVERT)?, api.encoder)?);
    edits.extend(export::worker(
        image,
        &worker,
        filename,
        extension,
        named(IMAGE_COPY)?.start,
        &api,
        &shared,
    )?);
    Ok(edits)
}
