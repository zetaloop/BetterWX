use super::template::Part;
use crate::{Result, feature::Edit, image::Image};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

pub(super) struct Directory<'a> {
    base: u64,
    address: u64,
    data: &'a [u8],
    common: Vec<u32>,
    indexes: Vec<(u64, usize, usize)>,
}

struct Page {
    offset: usize,
    width: usize,
    base: u64,
    encodings: Vec<u32>,
    rows: BTreeMap<u64, u32>,
}

fn word(data: &[u8], at: usize) -> Result<u32> {
    Ok(u32::from_le_bytes(
        data.get(at..at + 4).ok_or("展开信息超出范围")?.try_into()?,
    ))
}
fn short(data: &[u8], at: usize) -> Result<usize> {
    Ok(usize::from(u16::from_le_bytes(
        data.get(at..at + 2).ok_or("展开信息超出范围")?.try_into()?,
    )))
}
fn uleb(data: &[u8], at: &mut usize) -> Result<u64> {
    let mut rest = object::read::Bytes(data.get(*at..).ok_or("异常表超出范围")?);
    let value = rest.read_uleb128().map_err(|()| "无法读取异常表整数")?;
    *at = data.len() - rest.len();
    Ok(value)
}

impl<'a> Directory<'a> {
    pub fn new(image: &Image<'a>) -> Result<Self> {
        let (address, data) = image.section("__unwind_info")?;
        if word(data, 0)? != 1 {
            return Err("无法识别通知展开信息".into());
        }
        let start = word(data, 4)? as usize;
        let common = (0..word(data, 8)? as usize)
            .map(|i| word(data, start + i * 4))
            .collect::<Result<_>>()?;
        let start = word(data, 20)? as usize;
        let indexes = (0..word(data, 24)? as usize)
            .map(|i| {
                let at = start + i * 12;
                Ok((
                    image.base() + u64::from(word(data, at)?),
                    word(data, at + 4)? as usize,
                    word(data, at + 8)? as usize,
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Self {
            base: image.base(),
            address,
            data,
            common,
            indexes,
        })
    }

    fn index(&self, address: u64) -> Result<usize> {
        self.indexes
            .partition_point(|row| row.0 <= address)
            .checked_sub(1)
            .filter(|&i| i + 1 < self.indexes.len())
            .ok_or_else(|| "找不到通知展开页".into())
    }

    fn page(&self, index: usize) -> Result<Page> {
        let (base, position, _) = self.indexes[index];
        let offset = position + short(self.data, position + 4)?;
        let count = short(self.data, position + 6)?;
        let mut rows = BTreeMap::new();
        let mut encodings = Vec::new();
        let width = match word(self.data, position)? {
            2 => {
                for i in 0..count {
                    rows.insert(
                        self.base + u64::from(word(self.data, offset + i * 8)?),
                        word(self.data, offset + i * 8 + 4)?,
                    );
                }
                8
            }
            3 => {
                let local = position + short(self.data, position + 8)?;
                encodings.clone_from(&self.common);
                for i in 0..short(self.data, position + 10)? {
                    encodings.push(word(self.data, local + i * 4)?);
                }
                for i in 0..count {
                    let value = word(self.data, offset + i * 4)?;
                    rows.insert(
                        base + u64::from(value & 0x00ff_ffff),
                        *encodings
                            .get((value >> 24) as usize)
                            .ok_or("展开编码索引超出范围")?,
                    );
                }
                4
            }
            _ => return Err("无法识别通知展开页".into()),
        };
        if rows.len() != count {
            return Err("通知展开记录重复".into());
        }
        Ok(Page {
            offset,
            width,
            base,
            encodings,
            rows,
        })
    }

    pub fn encoding(&self, address: u64) -> Result<u32> {
        self.page(self.index(address)?)?
            .rows
            .range(..=address)
            .next_back()
            .map(|(_, &v)| v)
            .ok_or_else(|| "找不到通知展开编码".into())
    }

    fn exceptions(&self) -> Result<Vec<(u64, u64)>> {
        let start = self.indexes.first().ok_or("缺少展开索引")?.2;
        let end = self.indexes.last().ok_or("缺少展开索引")?.2;
        (start..end)
            .step_by(8)
            .map(|at| {
                Ok((
                    self.base + u64::from(word(self.data, at)?),
                    self.base + u64::from(word(self.data, at + 4)?),
                ))
            })
            .collect()
    }

    pub fn tables(&self, image: &Image<'_>, owners: &BTreeSet<u64>) -> Result<Range<u64>> {
        let entries = self.exceptions()?;
        let mut ranges = Vec::new();
        for &(function, address) in &entries {
            if !owners.contains(&function) {
                continue;
            }
            let (section, data) = image
                .sections()?
                .into_iter()
                .find(|(a, b)| *a <= address && address < *a + b.len() as u64)
                .ok_or("找不到通知异常表")?;
            let data = &data[usize::try_from(address - section)?..];
            if data.first() != Some(&255) {
                return Err("无法识别通知异常表起点".into());
            }
            let mut at = 2;
            let end = if data.get(1) != Some(&255) {
                let delta = usize::try_from(uleb(data, &mut at)?)?;
                Some(at + delta)
            } else {
                None
            };
            if data.get(at) != Some(&1) {
                return Err("无法识别通知异常调用编码".into());
            }
            at += 1;
            let size = usize::try_from(uleb(data, &mut at)?)?;
            let end = end.unwrap_or(at + size);
            if end < at + size || end > data.len() {
                return Err("通知异常表长度无效".into());
            }
            ranges.push(address..address + end as u64);
        }
        let start = ranges
            .iter()
            .map(|r| r.start)
            .min()
            .ok_or("缺少通知异常表")?;
        let end = ranges.iter().map(|r| r.end).max().ok_or("缺少通知异常表")?;
        let area = start..end;
        if entries
            .iter()
            .any(|(function, address)| area.contains(address) && !owners.contains(function))
        {
            return Err("通知异常表由其他函数共用".into());
        }
        Ok(area)
    }

    pub fn replace(
        &self,
        image: &Image<'_>,
        area: &Range<u64>,
        parts: &[Part],
        extra: &[(u64, u32)],
    ) -> Result<Vec<Edit>> {
        let mut frames = BTreeMap::new();
        let mut code = parts
            .iter()
            .filter(|p| p.encoding != 0 && area.contains(&p.address))
            .collect::<Vec<_>>();
        code.sort_by_key(|p| p.address);
        let mut previous = None;
        for part in &code {
            if previous != Some(part.encoding) {
                frames.insert(part.address, part.encoding);
            }
            previous = Some(part.encoding);
        }
        frames.extend(extra.iter().copied());
        let mut indexes =
            (self.index(area.start)?..=self.index(area.end)?).collect::<BTreeSet<_>>();
        for &(address, _) in extra {
            indexes.insert(self.index(address)?);
        }
        let mut edits = Vec::new();
        for index in indexes {
            let page = self.page(index)?;
            let limit = page.base..self.indexes[index + 1].0;
            let mut rows = page
                .rows
                .iter()
                .filter_map(|(&pc, &encoding)| (!area.contains(&pc)).then_some((pc, encoding)))
                .collect::<BTreeMap<_, _>>();
            if limit.contains(&area.end) && !rows.contains_key(&area.end) {
                rows.insert(area.end, self.encoding(area.end)?);
            }
            rows.extend(
                frames
                    .iter()
                    .filter_map(|(&pc, &encoding)| limit.contains(&pc).then_some((pc, encoding))),
            );
            let needed = page
                .rows
                .len()
                .checked_sub(rows.len())
                .ok_or("通知展开记录空间不足")?;
            let candidates = code
                .iter()
                .filter(|p| limit.contains(&p.address) && !rows.contains_key(&p.address))
                .map(|p| (p.address, p.encoding))
                .take(needed)
                .collect::<Vec<_>>();
            if candidates.len() != needed {
                return Err("通知展开记录不能原位替换".into());
            }
            rows.extend(candidates);
            if rows.keys().next() != page.rows.keys().next() {
                return Err("通知展开页起点发生变化".into());
            }
            let original = page.rows.into_iter().collect::<Vec<_>>();
            let rows = rows.into_iter().collect::<Vec<_>>();
            let Some(first) = rows.iter().zip(&original).position(|(a, b)| a != b) else {
                continue;
            };
            let last = rows
                .iter()
                .zip(&original)
                .rposition(|(a, b)| a != b)
                .expect("changed frame")
                + 1;
            let mut bytes = Vec::new();
            for &(pc, encoding) in &rows[first..last] {
                if page.width == 8 {
                    bytes.extend(u32::try_from(pc - self.base)?.to_le_bytes());
                    bytes.extend(encoding.to_le_bytes());
                } else {
                    let code = page
                        .encodings
                        .iter()
                        .position(|&v| v == encoding)
                        .ok_or("缺少通知函数的展开编码")?;
                    let relative = u32::try_from(pc - page.base)?;
                    if relative >= 1 << 24 {
                        return Err("通知展开记录超出页范围".into());
                    }
                    bytes.extend(((u32::from(u8::try_from(code)?) << 24) | relative).to_le_bytes());
                }
            }
            let offset = image
                .offset(self.address + page.offset as u64 + first as u64 * page.width as u64)?;
            edits.push(Edit {
                range: offset..offset + bytes.len(),
                bytes,
            });
        }
        Ok(edits)
    }
}
