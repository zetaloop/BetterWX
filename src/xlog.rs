use std::collections::{BTreeMap, BTreeSet};

use crate::{
    Result,
    image::{Image, Symbols},
    progress::Progress,
};

pub type Records = BTreeMap<usize, BTreeMap<Vec<u8>, Vec<u64>>>;

pub fn literals(image: &Image<'_>, names: &[&str], progress: &Progress) -> Result<Symbols> {
    if names.is_empty() || names.iter().any(|name| name.is_empty()) {
        return Err("缺少日志符号名称".into());
    }
    let mut found = image.find_many(names.iter().map(|name| (*name, name.as_bytes())), progress)?;
    let sections = image.sections()?;
    let total = sections.iter().map(|(_, data)| data.len() as u64).sum();
    let step = progress.start("恢复日志符号", total, "字节");
    let overlap = 20
        + names
            .iter()
            .map(|name| name.len())
            .max()
            .unwrap_or_default();
    let mut completed = 0;
    for (address, data) in sections {
        for start in (0..data.len()).step_by(1024 * 1024) {
            progress.check()?;
            let end = (start + 1024 * 1024).min(data.len());
            let limit = end.saturating_add(overlap).min(data.len());
            for (name, addresses) in &mut found {
                let bytes = name.as_bytes();
                for key in [16, 20] {
                    for (offset, record) in data[start..limit]
                        .windows(key + 1 + bytes.len())
                        .take(end - start)
                        .enumerate()
                    {
                        let delta = record[key].wrapping_sub(record[0] ^ bytes[0]);
                        if bytes
                            .iter()
                            .copied()
                            .chain([0])
                            .enumerate()
                            .all(|(index, byte)| {
                                record[key + index].wrapping_sub(delta) ^ record[index % key]
                                    == byte
                            })
                        {
                            let base = address + (start + offset) as u64;
                            addresses.extend([base, base + key as u64]);
                        }
                    }
                }
            }
            step.set(completed + end as u64);
        }
        completed += data.len() as u64;
    }
    let literals = image.literals(progress)?;
    for (name, addresses) in &mut found {
        if let Some(values) = literals.get(name.as_bytes()) {
            addresses.extend(values);
        }
        addresses.sort_unstable();
        addresses.dedup();
        if addresses.is_empty() {
            return Err(format!("找不到日志符号：{name}").into());
        }
        step.record(format!("{name}：{} 处匹配", addresses.len()));
    }
    step.finish(format!("{} 符号", found.len()));
    Ok(found)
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

pub fn find(image: &Image<'_>, names: &[&str], progress: &Progress) -> Result<Symbols> {
    let records = image
        .logs
        .get_or_init(|| parse(image, progress).map_err(|error| error.to_string()))
        .as_ref()
        .map_err(|error| error.clone())?;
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
