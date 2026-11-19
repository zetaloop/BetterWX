use std::collections::{BTreeMap, BTreeSet};

use crate::{
    Result,
    image::{Image, Symbols},
    progress::Progress,
};

pub type Records = BTreeMap<usize, BTreeMap<Vec<u8>, Vec<u64>>>;

pub fn names<'a, const N: usize>(image: &Image<'_>, names: [&'a str; N]) -> [&'a str; N] {
    if image.format() == object::BinaryFormat::MachO {
        names.map(|name| name.rsplit("::").next().expect("function name"))
    } else {
        names
    }
}

pub fn literals(image: &Image<'_>, names: &[&str], progress: &Progress) -> Result<Symbols> {
    if names.is_empty() || names.iter().any(|name| name.is_empty()) {
        return Err("缺少日志符号名称".into());
    }
    let found = image.find_many(
        names
            .iter()
            .map(|name| (*name, format!("{name}\0").into_bytes())),
        progress,
    )?;
    image.query(names);
    Ok(found)
}

pub struct Matcher<'a> {
    groups: [Vec<&'a str>; 128],
    short: Vec<&'a str>,
}

fn low_bits(bytes: &[u8; 8]) -> u8 {
    let bits = u64::from_le_bytes(*bytes) & 0x0101_0101_0101_0101;
    (bits.wrapping_mul(0x0102_0408_1020_4080) >> 56) as u8
}

// Adding a constant to every byte flips all low bits or none. Relative to bit zero,
// the other seven bits therefore match in the plaintext and in (payload ^ key).
fn group(bits: u8) -> usize {
    usize::from((if bits & 1 == 0 { bits } else { !bits }) >> 1)
}

impl<'a> Matcher<'a> {
    pub fn new(names: &'a BTreeSet<String>) -> Self {
        let mut groups: [Vec<_>; 128] = std::array::from_fn(|_| Vec::new());
        let mut short = Vec::new();
        for name in names {
            let bytes = name.as_bytes();
            let len = bytes.len().min(8);
            let mut prefix = [0; 8];
            prefix[..len].copy_from_slice(&bytes[..len]);
            // The terminating NUL also contributes a bit for names shorter than eight bytes.
            let stride = 1 << len.min(7);
            let first = group(low_bits(&prefix)) % stride;
            for index in (first..groups.len()).step_by(stride) {
                groups[index].push(name.as_str());
            }
            if len < 7 {
                short.push(name.as_str());
            }
        }
        Self { groups, short }
    }

    pub fn resolve(&self, sections: &[(u64, &[u8])], address: u64) -> Symbols {
        let mut found = Symbols::new();
        let section = sections.partition_point(|(base, _)| *base <= address);
        let Some((base, data)) = section.checked_sub(1).and_then(|index| sections.get(index))
        else {
            return found;
        };
        let Ok(offset) = usize::try_from(address - base) else {
            return found;
        };
        if offset >= data.len() {
            return found;
        }
        for width in [16, 20] {
            for start in [Some(offset), offset.checked_sub(width)]
                .into_iter()
                .flatten()
            {
                let Some((key, payload)) = data[start..].split_at_checked(width) else {
                    continue;
                };
                let names = match payload.first_chunk() {
                    Some(prefix) => {
                        &self.groups[group(low_bits(prefix) ^ low_bits(key.first_chunk().unwrap()))]
                    }
                    None => &self.short,
                };
                for &name in names {
                    let bytes = name.as_bytes();
                    let Some(record) = payload.get(..=bytes.len()) else {
                        continue;
                    };
                    let delta = record[0].wrapping_sub(key[0] ^ bytes[0]);
                    if record[bytes.len()].wrapping_sub(delta) == key[bytes.len() % width]
                        && bytes.iter().enumerate().all(|(index, &byte)| {
                            record[index].wrapping_sub(delta) ^ key[index % width] == byte
                        })
                    {
                        let target = base + start as u64;
                        found
                            .entry(name.to_owned())
                            .or_default()
                            .extend([target, target + width as u64]);
                    }
                }
            }
        }
        found
    }
}

fn decode(data: &[u8]) -> Option<Vec<u8>> {
    data.as_chunks::<2>()
        .0
        .iter()
        .map(|pair| {
            let high = char::from(pair[0]).to_digit(16)?;
            let low = char::from(pair[1]).to_digit(16)?;
            Some((high * 16 + low) as u8)
        })
        .collect()
}

fn parse(image: &Image<'_>, progress: &Progress) -> Result<Records> {
    let sections = image.sections()?;
    let total = sections.iter().map(|(_, data)| data.len() as u64).sum();
    let step = progress.start("解析日志字符串", total, "字节");
    let mut records = Records::new();
    let mut completed = 0;
    for (address, data) in sections {
        progress.check()?;
        step.detail(format!("搜索 RVA {:#x}", address - image.base()));
        for start in memchr::memchr_iter(0xa1, data) {
            let Some(header) = data.get(start..start + 6) else {
                continue;
            };
            if header[5] != 0xb1 {
                continue;
            }
            let Some(length) = decode(&header[1..5]) else {
                continue;
            };
            let length = u16::from_le_bytes([length[0], length[1]]) as usize;
            let end = start + 6 + length * 2;
            if data.get(end) != Some(&0xc1) {
                continue;
            }
            if let Some(ciphertext) = decode(&data[start + 6..end]) {
                records
                    .entry(ciphertext.len())
                    .or_default()
                    .entry(ciphertext)
                    .or_default()
                    .push(address + start as u64);
            }
            step.set(completed + end as u64);
            if step.sample() {
                step.detail(format!(
                    "RVA 0x{:08X}；length {length}；{:02X?}",
                    address + start as u64 - image.base(),
                    &data[start..=end],
                ));
            }
        }
        completed += data.len() as u64;
        step.set(completed);
    }
    step.finish(format!(
        "{} 字符串",
        records.values().map(BTreeMap::len).sum::<usize>()
    ));
    Ok(records)
}

fn records<'a>(image: &'a Image<'_>, progress: &Progress) -> Result<&'a Records> {
    Ok(image
        .logs
        .get_or_init(|| parse(image, progress).map_err(|error| error.to_string()))
        .as_ref()
        .map_err(|error| error.clone())?)
}

pub fn methods(image: &Image<'_>, names: &[&str], progress: &Progress) -> Result<Symbols> {
    if records(image, progress)?.is_empty() {
        literals(image, names, progress)
    } else {
        find(image, names, progress)
    }
}

pub fn find(image: &Image<'_>, names: &[&str], progress: &Progress) -> Result<Symbols> {
    let records = records(image, progress)?;
    if names.is_empty() {
        return Err("缺少日志符号名称".into());
    }
    let step = progress.activity("恢复日志符号");
    let mut streams = BTreeSet::new();
    let mut best = 0;
    let mut candidates = 0;
    for anchor in names {
        for ciphertext in records
            .get(&anchor.len())
            .into_iter()
            .flat_map(BTreeMap::keys)
        {
            progress.check()?;
            candidates += 1;
            let stream: Vec<_> = ciphertext
                .iter()
                .zip(anchor.bytes())
                .map(|(left, right)| left ^ right)
                .collect();
            let matched = names
                .iter()
                .filter(|name| {
                    if name.len() > stream.len() {
                        return false;
                    }
                    let encoded: Vec<_> = name
                        .bytes()
                        .zip(&stream)
                        .map(|(left, right)| left ^ right)
                        .collect();
                    records
                        .get(&encoded.len())
                        .is_some_and(|values| values.contains_key(&encoded))
                })
                .count();
            if matched > best {
                best = matched;
                streams.clear();
            }
            if matched == best {
                streams.insert(stream);
            }
            if step.sample() {
                step.detail(format!(
                    "{candidates} 个 XOR 候选；匹配 {matched}/{}；最佳 {best}/{}\n{anchor}",
                    names.len(),
                    names.len(),
                ));
            }
        }
    }
    let [stream] = &streams.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法唯一恢复日志符号的解码参数".into());
    };
    let addresses = names
        .iter()
        .map(|name| {
            if name.len() > stream.len() {
                return Err(format!("日志符号无法完整解码：{name}").into());
            }
            let encoded: Vec<_> = name
                .bytes()
                .zip(stream)
                .map(|(left, right)| left ^ right)
                .collect();
            let addresses = records
                .get(&encoded.len())
                .and_then(|values| values.get(&encoded))
                .ok_or_else(|| format!("找不到日志符号：{name}"))?;
            Ok(((*name).to_owned(), addresses.clone()))
        })
        .collect::<Result<_>>()?;
    step.finish(format!(
        "{} 符号；XOR 流 {} 字节",
        names.len(),
        stream.len()
    ));
    Ok(addresses)
}
