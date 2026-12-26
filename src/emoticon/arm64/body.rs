use super::*;
use crate::image::arm64::{Assembler, instructions};
use niceasm::aarch64::Record;
use std::collections::BTreeMap;

pub(super) struct Body<'a, 'b> {
    image: &'a Image<'b>,
    f: Range<u64>,
    pub ops: Vec<Record>,
    changes: BTreeMap<usize, (usize, Vec<u32>)>,
}
impl<'a, 'b> Body<'a, 'b> {
    pub(super) fn new(image: &'a Image<'b>, f: &Range<u64>) -> Result<Self> {
        Ok(Self {
            image,
            f: f.clone(),
            ops: instructions(image, f)?,
            changes: BTreeMap::new(),
        })
    }
    pub(super) fn origin(&self) -> u64 {
        self.f.end + 4096
    }
    pub(super) fn code(&self) -> Assembler {
        Assembler::new(self.origin() as usize)
    }
    pub(super) fn replace(&mut self, range: Range<usize>, c: Assembler) -> Result<()> {
        let bytes = c.finalize()?;
        self.changes.insert(
            range.start,
            (
                range.end,
                bytes
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .copied()
                    .map(u32::from_le_bytes)
                    .collect(),
            ),
        );
        Ok(())
    }
    pub(super) fn finish(self) -> Result<Vec<Edit>> {
        let mut map = BTreeMap::new();
        let mut raw = Vec::new();
        let mut i = 0;
        while i < self.ops.len() {
            let a = self.ops[i].ip();
            let pc = self.f.start + raw.len() as u64 * 4;
            map.insert(a, pc);
            if let Some((end, words)) = self.changes.get(&i) {
                for (j, w) in words.iter().enumerate() {
                    raw.push((self.origin() + j as u64 * 4, *w, Some((pc, words.len()))));
                }
                i = *end;
            } else {
                raw.push((a, self.ops[i].word(), None));
                i += 1;
            }
        }
        map.insert(self.f.end, self.f.start + raw.len() as u64 * 4);
        if raw.len() as u64 * 4 > self.f.end - self.f.start {
            return Err(format!(
                "ARM64 函数需要 {} 字节，可用 {} 字节",
                raw.len() * 4,
                self.f.end - self.f.start
            )
            .into());
        }
        let mapped = |a: u64| -> Result<u64> {
            if self.f.contains(&a) || a == self.f.end {
                map.get(&a)
                    .copied()
                    .ok_or_else(|| format!("原生分支仍引用被替换的指令 {a:x}").into())
            } else {
                Ok(a)
            }
        };
        let mut bytes = Vec::new();
        for (idx, (old, mut w, inserted)) in raw.into_iter().enumerate() {
            let pc = self.f.start + idx as u64 * 4;
            let rel = if w & 0x7c000000 == 0x14000000 {
                Some((26, 0))
            } else if w & 0xff000010 == 0x54000000
                || w & 0x7e000000 == 0x34000000
                || w & 0x3b000000 == 0x18000000
            {
                Some((19, 5))
            } else if w & 0x7e000000 == 0x36000000 {
                Some((14, 5))
            } else {
                None
            };
            if let Some((bits, shift)) = rel {
                let mask = (1u32 << bits) - 1;
                let imm =
                    i64::from(((((w >> shift) & mask) << (32 - bits)) as i32) >> (32 - bits)) * 4;
                let target = old.wrapping_add_signed(imm);
                let target = if let Some((pc, n)) = inserted
                    && (self.origin()..=self.origin() + n as u64 * 4).contains(&target)
                {
                    pc + target - self.origin()
                } else if w & 0x3b000000 == 0x18000000 {
                    target
                } else {
                    mapped(target)?
                };
                let d = (target as i64 - pc as i64) / 4;
                if d < -(1i64 << (bits - 1)) || d >= 1i64 << (bits - 1) {
                    return Err("ARM64 分支距离超出指令范围".into());
                }
                w = (w & !(mask << shift)) | (((d as u32) & mask) << shift);
            } else if w & 0x1f000000 == 0x10000000 {
                let imm = (((w >> 29) & 3) | (((w >> 5) & 0x7ffff) << 2)) as i32;
                let imm = i64::from((imm << 11) >> 11);
                let page = w >> 31 != 0;
                let base = |a: u64| if page { (a >> 12) as i64 } else { a as i64 };
                let d = base(old) + imm - base(pc);
                if !(-(1i64 << 20)..(1i64 << 20)).contains(&d) {
                    return Err("ARM64 取址距离超出指令范围".into());
                }
                w = w & !(0x60ffffe0)
                    | (((d as u32) & 3) << 29)
                    | ((((d as u32) >> 2) & 0x7ffff) << 5);
            }
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        let offset = self.image.offset(self.f.start)?;
        let mut edits = vec![Edit {
            range: offset..offset + bytes.len(),
            bytes,
        }];
        let sites = self.image.exception_sites(self.f.start)?;
        if let Some(s) = sites.first() {
            let records = s.record.start..sites.last().unwrap().record.end;
            let rows = sites
                .iter()
                .map(|s| {
                    Ok((
                        mapped(s.range.start)?..mapped(s.range.end)?,
                        if s.landing != 0 {
                            mapped(s.landing)?
                        } else {
                            0
                        },
                        s.action,
                    ))
                })
                .collect::<Result<Vec<_>>>()?;
            edits.push(crate::image::ExceptionSite::table(
                self.f.start,
                records,
                rows,
            )?);
        }
        Ok(edits)
    }
}
