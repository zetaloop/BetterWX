use super::*;
use crate::image::{ExceptionSite, arm64};
use niceasm::aarch64::{Block, EntryMap, Record};

pub(super) fn rewrite(
    image: &Image<'_>,
    function: &Range<u64>,
    ops: &[Record],
    mut change: impl FnMut(usize, &mut Block<'_>, &EntryMap) -> Result<Option<usize>>,
) -> Result<Vec<Edit>> {
    let mut code = Block::new();
    let labels = code.map_entries(ops);
    let mut i = 0;
    while i < ops.len() {
        code.place(labels.label(i));
        if let Some(end) = change(i, &mut code, &labels)? {
            i = end;
        } else {
            code.push_mapped(&labels, ops[i]);
            i += 1;
        }
    }
    let (bytes, sites) = arm64::reencode(image, function, code, &labels)?;
    let available = usize::try_from(function.end - function.start)?;
    if bytes.len() > available {
        return Err(format!("ARM64 函数需要 {} 字节，可用 {available} 字节", bytes.len()).into());
    }
    let offset = image.offset(function.start)?;
    let mut edits = vec![Edit {
        range: offset..offset + bytes.len(),
        bytes,
    }];
    if let (Some(start), Some(end)) = (sites.first(), sites.last()) {
        edits.push(ExceptionSite::table(
            function.start,
            start.record.start..end.record.end,
            sites
                .into_iter()
                .map(|site| (site.range, site.landing, site.action)),
        )?);
    }
    Ok(edits)
}
