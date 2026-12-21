use crate::{
    Result,
    image::{Image, Symbols, objc},
};
use object::{Object, ObjectSection, ObjectSymbol, Relocation, RelocationFlags, RelocationTarget};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::CStr,
    ops::Range,
};

pub(super) struct Part {
    pub name: String,
    pub source: Option<Range<u64>>,
    pub address: u64,
    pub bytes: Vec<u8>,
    pub encoding: u32,
}

impl Part {
    pub fn alignment(&self, arm: bool) -> u64 {
        match self.name.as_str() {
            "__literal16" => 16,
            "__literal8" => 8,
            _ if arm && self.encoding != 0 => 4,
            _ => 1,
        }
    }
}

pub(super) struct Template<'a> {
    file: object::File<'a>,
    pub parts: Vec<Part>,
    direct: BTreeMap<String, u64>,
    indirect: BTreeMap<String, u64>,
    pointers: BTreeMap<u64, u64>,
    thunks: BTreeMap<String, Stub>,
    pub arm: bool,
}
enum Stub {
    Pointer(u64),
    Selector(u64, u64),
}

fn integer(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().unwrap())
}
fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes.try_into().unwrap())
}
fn mapped(parts: &[Part], address: u64) -> Result<u64> {
    parts
        .iter()
        .find_map(|part| {
            part.source
                .as_ref()
                .filter(|r| r.contains(&address))
                .map(|r| part.address + address - r.start)
        })
        .ok_or_else(|| format!("找不到通知模板地址 {address:#x}").into())
}
fn pointer(file: &object::File<'_>, address: u64) -> Result<(Option<String>, u64)> {
    let section = file
        .sections()
        .find(|s| (s.address()..s.address() + s.size()).contains(&address))
        .ok_or("找不到通知指针所在的节")?;
    let offset = address - section.address();
    let raw = integer(&section.data()?[offset as usize..offset as usize + 8]);
    let relocation = section
        .relocations()
        .find(|(o, _)| *o == offset)
        .ok_or("通知指针缺少重定位记录")?
        .1;
    match relocation.target() {
        RelocationTarget::Symbol(i) => {
            let symbol = file.symbol_by_index(i)?;
            if symbol.is_undefined() {
                Ok((Some(symbol.name()?.to_owned()), raw))
            } else {
                Ok((None, symbol.address() + raw))
            }
        }
        RelocationTarget::Section(_) => Ok((None, raw)),
        _ => Err("无法识别通知指针的目标".into()),
    }
}
fn string<'a>(file: &object::File<'a>, address: u64) -> Result<&'a str> {
    let section = file
        .sections()
        .find(|s| (s.address()..s.address() + s.size()).contains(&address))
        .ok_or("找不到通知字符串所在的节")?;
    Ok(
        CStr::from_bytes_until_nul(&section.data()?[(address - section.address()) as usize..])?
            .to_str()?,
    )
}
fn branch(word: u32, from: u64, to: u64) -> Result<u32> {
    let delta = to as i64 - from as i64;
    if delta % 4 != 0 || !(-(1 << 27)..1 << 27).contains(&delta) {
        return Err("通知分支超出指令范围".into());
    }
    Ok((word & 0xfc000000) | ((delta >> 2) as u32 & 0x03ffffff))
}
fn page(word: u32, from: u64, to: u64) -> Result<u32> {
    let delta = (to >> 12) as i64 - (from >> 12) as i64;
    if !(-(1 << 20)..1 << 20).contains(&delta) {
        return Err("通知页地址超出指令范围".into());
    }
    let value = delta as u32 & 0x1fffff;
    Ok((word & 0x9f00001f) | (value & 3) << 29 | (value >> 2) << 5)
}

fn source_target(
    file: &object::File<'_>,
    section: &object::Section<'_, '_>,
    offset: u64,
    relocation: &Relocation,
) -> Result<Option<u64>> {
    let (base, external) = match relocation.target() {
        RelocationTarget::Symbol(i) => {
            let s = file.symbol_by_index(i)?;
            if s.is_undefined() {
                return Ok(None);
            }
            (s.address(), true)
        }
        RelocationTarget::Section(i) => (file.section_by_index(i)?.address(), false),
        _ => return Err("无法识别通知引用的目标".into()),
    };
    let RelocationFlags::MachO {
        r_type: object::macho::RelocationType(kind),
        r_length,
        r_pcrel,
    } = relocation.flags()
    else {
        return Err("无法识别通知引用的重定位格式".into());
    };
    let data = section.data()?;
    let width = 1usize << r_length;
    if !r_pcrel && kind == 0 && width == 8 {
        let value = integer(&data[offset as usize..offset as usize + 8]);
        return Ok(Some(if external { base + value } else { value }));
    }
    let word = word(&data[offset as usize..offset as usize + 4]);
    let mut addend = relocation.addend();
    if file.architecture() == object::Architecture::X86_64 {
        if !external {
            return Ok(Some(
                (section.address() + offset).wrapping_add_signed(i64::from(word as i32) - addend),
            ));
        }
        if r_pcrel {
            addend += width as i64
                + match kind {
                    6 => 1,
                    7 => 2,
                    8 => 4,
                    _ => 0,
                };
        }
        if relocation.has_implicit_addend() {
            addend += i64::from(word as i32);
        }
    } else if relocation.has_implicit_addend() {
        addend += match kind {
            2 => i64::from(((word & 0x03ffffff) as i32) << 6 >> 6) * 4,
            3 | 5 => {
                let imm = (((word >> 29) & 3) | ((word >> 5) & 0x7ffff) << 2) as i32;
                i64::from((imm << 11) >> 11) << 12
            }
            4 | 6 => {
                let scale = if word & 0x7f000000 == 0x11000000 {
                    0
                } else if word & 0x3b000000 == 0x39000000 {
                    if word & (1 << 26) != 0 && word & (1 << 23) != 0 {
                        4
                    } else {
                        word >> 30
                    }
                } else {
                    return Err("无法识别通知引用的页偏移".into());
                };
                i64::from(word >> 10 & 4095) << scale
            }
            _ => return Err(format!("无法识别通知引用的重定位类型 {kind}").into()),
        };
    }
    Ok(Some(base.wrapping_add_signed(addend)))
}

impl<'a> Template<'a> {
    pub fn new(
        image: &Image<'_>,
        input: &'a [u8],
        native: &Symbols,
        bindings: &Symbols,
        mut direct: BTreeMap<String, u64>,
        initialize: &str,
    ) -> Result<Self> {
        let file = object::File::parse(input)?;
        let arm = image.architecture() == object::Architecture::Aarch64;
        let chains = image.chained_pointers()?;
        let (base, bytes) = image.section("__stubs")?;
        let stubs = base..base + bytes.len() as u64;
        let bind = |name: &str| -> Result<u64> {
            bindings
                .get(name)
                .and_then(|p| p.first())
                .copied()
                .or_else(|| {
                    native
                        .get(name)
                        .and_then(|p| p.iter().copied().find(|p| !stubs.contains(p)))
                })
                .ok_or_else(|| format!("找不到通知符号绑定 {name}").into())
        };
        let send = objc::import(native, &stubs, "_objc_msgSend", arm)?;
        let text = file.section_by_name("__text").ok_or("通知模板缺少代码节")?;
        let code = text.data()?;
        let unwind = file
            .section_by_name("__compact_unwind")
            .ok_or("通知模板缺少展开记录")?;
        let mut parts = Vec::new();
        for (i, row) in unwind.data()?.as_chunks::<32>().0.iter().enumerate() {
            let (external, start) = pointer(&file, unwind.address() + i as u64 * 32)?;
            if external.is_some() {
                return Err("通知展开记录指向外部函数".into());
            }
            let len = u64::from(word(&row[8..12]));
            let encoding = word(&row[12..16]);
            if encoding == 0 {
                return Err("通知函数缺少展开编码".into());
            }
            if integer(&row[16..24]) != 0
                || integer(&row[24..]) != 0
                || unwind
                    .relocations()
                    .any(|(at, _)| (i as u64 * 32 + 16..i as u64 * 32 + 32).contains(&at))
            {
                return Err("通知模板包含独立异常处理".into());
            }
            let name = file
                .symbols()
                .filter(|s| s.section_index() == Some(text.index()) && s.address() == start)
                .filter_map(|s| s.name().ok())
                .find(|name| !name.starts_with("ltmp"))
                .ok_or("找不到通知函数名称")?;
            parts.push(Part {
                name: name.to_owned(),
                source: Some(start..start + len),
                address: 0,
                bytes: code
                    [(start - text.address()) as usize..(start - text.address() + len) as usize]
                    .to_vec(),
                encoding,
            });
        }
        parts.reverse();
        for section in file.sections() {
            if section.name()? == "__cstring" {
                let strings = section
                    .data()?
                    .split_inclusive(|byte| *byte == 0)
                    .collect::<Vec<_>>();
                let mut at = section.address();
                for bytes in strings {
                    let end = at + bytes.len() as u64;
                    parts.push(Part {
                        name: "__cstring".into(),
                        source: Some(at..end),
                        address: 0,
                        bytes: bytes.to_vec(),
                        encoding: 0,
                    });
                    at = end;
                }
            } else if matches!(section.name()?, "__const" | "__literal8" | "__literal16") {
                parts.push(Part {
                    name: section.name()?.to_owned(),
                    source: Some(section.address()..section.address() + section.size()),
                    address: 0,
                    bytes: section.data()?.to_vec(),
                    encoding: 0,
                });
            }
        }
        let mut pointers = BTreeMap::new();
        for section in file
            .sections()
            .filter(|s| matches!(s.name(), Ok("__objc_classrefs" | "__objc_selrefs")))
        {
            for slot in (section.address()..section.address() + section.size()).step_by(8) {
                let (name, target) = pointer(&file, slot)?;
                let address = if let Some(name) = name {
                    bind(&name)?
                } else {
                    objc::selectors(image, chains, string(&file, target)?)?[0]
                };
                pointers.insert(slot, address);
            }
        }
        let mut indirect = BTreeMap::new();
        let mut thunks = BTreeMap::new();
        {
            let locate = |address| {
                parts
                    .iter()
                    .position(|part| part.source.as_ref().is_some_and(|r| r.contains(&address)))
            };
            let mut todo = Vec::new();
            for name in [
                initialize,
                "_copyNotificationIdentifier",
                "_notificationUserInfo",
                "_retainNotificationForResponse",
                "_removeNotification",
                "_query",
                "_clearAll",
                "_clearDelivered",
                "_clearPending",
            ] {
                let value = file
                    .symbols()
                    .find(|s| s.name() == Ok(name))
                    .ok_or("找不到通知入口符号")?;
                todo.push(locate(value.address()).ok_or("找不到通知入口代码")?);
            }
            let mut live = BTreeSet::new();
            while let Some(i) = todo.pop() {
                if !live.insert(i) {
                    continue;
                }
                let range = parts[i].source.as_ref().ok_or("找不到通知代码来源")?;
                let section = file
                    .sections()
                    .find(|s| s.address() <= range.start && range.start < s.address() + s.size())
                    .ok_or("找不到通知代码所在的节")?;
                for (offset, relocation) in section
                    .relocations()
                    .filter(|(offset, _)| range.contains(&(section.address() + offset)))
                {
                    if let Some(target) = source_target(&file, &section, offset, &relocation)?
                        && let Some(j) = locate(target)
                    {
                        todo.push(j);
                    }
                }
            }
            let mut index = 0;
            parts.retain(|_| {
                let keep = live.contains(&index);
                index += 1;
                keep
            });
        }
        for symbol in file.symbols().filter(|s| s.is_undefined()) {
            let name = symbol.name()?;
            if direct.contains_key(name) {
                continue;
            }
            if let Some(selector) = name.strip_prefix("_objc_msgSend$") {
                let slots = objc::selectors(image, chains, selector)?;
                let found = image
                    .section("__objc_stubs")
                    .ok()
                    .and_then(|(start, bytes)| {
                        bytes
                            .as_chunks::<32>()
                            .0
                            .iter()
                            .enumerate()
                            .find_map(|(i, body)| {
                                let p = word(&body[..4]);
                                let q = word(&body[4..8]);
                                if p & 0x9f00001f != 0x90000001 || q & 0xffc003ff != 0xf9400021 {
                                    return None;
                                }
                                let pc = start + 32 * i as u64;
                                let imm = (((p >> 29) & 3) | ((p >> 5) & 0x7ffff) << 2) as i32;
                                let address = (pc & !4095)
                                    .wrapping_add_signed(i64::from((imm << 11) >> 11) << 12)
                                    + u64::from((q >> 10 & 4095) * 8);
                                slots.contains(&address).then_some(pc)
                            })
                    });
                if let Some(address) = found {
                    direct.insert(name.to_owned(), address);
                } else {
                    thunks.insert(name.to_owned(), Stub::Selector(slots[0], send));
                }
            } else {
                if let Ok(slot) = bind(name) {
                    indirect.insert(name.to_owned(), slot);
                }
                if let Some(stub) = native
                    .get(name)
                    .and_then(|v| v.iter().copied().find(|a| stubs.contains(a)))
                {
                    direct.insert(name.to_owned(), stub);
                }
            }
        }
        for (offset, relocation) in text.relocations() {
            let RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let symbol = file.symbol_by_index(index)?;
            if !symbol.is_undefined() {
                continue;
            }
            let name = symbol.name()?;
            let RelocationFlags::MachO { r_type, .. } = relocation.flags() else {
                return Err("无法识别通知代码的重定位格式".into());
            };
            if r_type.0 == 2 && !direct.contains_key(name) && !thunks.contains_key(name) {
                let slot = *indirect
                    .get(name)
                    .ok_or_else(|| format!("找不到通知分支 {offset:#x} 的符号绑定 {name}"))?;
                thunks.insert(name.to_owned(), Stub::Pointer(slot));
            }
        }
        for name in thunks.keys() {
            parts.push(Part {
                name: name.clone(),
                source: None,
                address: 0,
                bytes: vec![0; if arm { 12 } else { 11 }],
                encoding: if arm { 0x02000000 } else { 0x01000000 },
            });
        }
        Ok(Self {
            file,
            parts,
            direct,
            indirect,
            pointers,
            thunks,
            arm,
        })
    }

    pub fn address(&self, name: &str) -> Result<u64> {
        let symbol = self
            .file
            .symbols()
            .find(|s| s.name() == Ok(name))
            .ok_or_else(|| format!("找不到通知入口 {name}"))?;
        mapped(&self.parts, symbol.address())
    }

    pub fn relocate(&mut self) -> Result<()> {
        let Self {
            file,
            parts,
            direct,
            indirect,
            pointers,
            thunks,
            arm,
        } = self;
        let arm = *arm;
        let text = file.section_by_name("__text").ok_or("找不到通知代码")?;
        let code = text.data()?;
        for part in parts.iter().filter(|part| part.source.is_none()) {
            direct.insert(part.name.clone(), part.address);
        }
        for part in parts.iter_mut() {
            if let Some(stub) = thunks.get(&part.name) {
                if arm {
                    let (slot, is_selector) = match stub {
                        Stub::Pointer(slot) => (*slot, false),
                        Stub::Selector(slot, _) => (*slot, true),
                    };
                    let reg = if is_selector { 1 } else { 16 };
                    let a = page(0x90000000 | reg, part.address, slot)?;
                    if slot % 8 != 0 {
                        return Err("通知指针未对齐".into());
                    }
                    let b = 0xf9400000 | ((slot as u32 & 4095) >> 3) << 10 | reg << 5 | reg;
                    let c = match stub {
                        Stub::Pointer(_) => 0xd61f0200,
                        Stub::Selector(_, send) => branch(0x14000000, part.address + 8, *send)?,
                    };
                    part.bytes = [a, b, c].into_iter().flat_map(u32::to_le_bytes).collect();
                } else if let Stub::Pointer(slot) = stub {
                    let delta = i32::try_from(*slot as i64 - part.address as i64 - 11)?;
                    part.bytes = vec![0x55, 0x48, 0x89, 0xe5, 0x5d, 0xff, 0x25];
                    part.bytes.extend(delta.to_le_bytes());
                } else {
                    return Err("x64 通知选择器缺少原生调用入口".into());
                }
            }
        }
        let resolve = |relocation: &Relocation, got: bool| -> Result<u64> {
            match relocation.target() {
                RelocationTarget::Symbol(i) => {
                    let symbol = file.symbol_by_index(i)?;
                    if symbol.is_undefined() {
                        let table = if got { &*indirect } else { &*direct };
                        table.get(symbol.name()?).copied().ok_or_else(|| {
                            format!(
                                "通知符号尚未绑定：{}，间接引用：{got}",
                                symbol.name().unwrap_or("?")
                            )
                            .into()
                        })
                    } else if let Some(address) = pointers.get(&symbol.address()) {
                        Ok(*address)
                    } else {
                        mapped(parts, symbol.address())
                    }
                }
                RelocationTarget::Section(i) => mapped(parts, file.section_by_index(i)?.address()),
                _ => Err("无法识别通知重定位的目标类型".into()),
            }
        };
        let mut writes = Vec::new();
        let mut opcodes = Vec::new();
        for (offset, relocation) in text.relocations() {
            let old = text.address() + offset;
            if !parts
                .iter()
                .any(|p| p.source.as_ref().is_some_and(|r| r.contains(&old)))
            {
                continue;
            }
            let at = mapped(parts, old)?;
            let RelocationFlags::MachO {
                r_type: object::macho::RelocationType(r_type),
                r_length,
                r_pcrel,
            } = relocation.flags()
            else {
                return Err("无法识别通知重定位标记".into());
            };
            if r_length != 2 {
                return Err("通知指令重定位宽度不匹配".into());
            }
            let mut original = word(&code[offset as usize..offset as usize + 4]);
            let defined = match relocation.target() {
                RelocationTarget::Symbol(i) => !file.symbol_by_index(i)?.is_undefined(),
                _ => false,
            };
            if defined && arm && r_type == 6 {
                if original & 0xffc00000 != 0xf9400000 || original >> 10 & 4095 != 0 {
                    return Err("无法识别 ARM64 通知地址读取指令".into());
                }
                original = 0x91000000 | (original & 1023);
            } else if defined && !arm && r_type == 3 {
                if code[offset as usize - 2] != 0x8b {
                    return Err("无法识别 x64 通知地址读取指令".into());
                }
                opcodes.push((old - 2, 0x8d));
            }
            let local = !arm && matches!(relocation.target(), RelocationTarget::Section(_));
            let target = if local {
                let source =
                    old.wrapping_add_signed(i64::from(original as i32) - relocation.addend());
                if let Some(address) = pointers.get(&source) {
                    *address
                } else {
                    mapped(parts, source)?
                }
            } else {
                resolve(
                    &relocation,
                    if arm {
                        matches!(r_type, 5 | 6)
                    } else {
                        matches!(r_type, 3 | 4)
                    },
                )?
            };
            let mut addend = relocation.addend();
            let patched = if arm {
                match r_type {
                    2 => {
                        if relocation.has_implicit_addend() {
                            addend += i64::from(((original & 0x03ffffff) as i32) << 6 >> 6) * 4;
                        }
                        branch(original, at, target.wrapping_add_signed(addend))?
                    }
                    3 | 5 => {
                        let imm =
                            (((original >> 29) & 3) | ((original >> 5) & 0x7ffff) << 2) as i32;
                        if relocation.has_implicit_addend() {
                            addend += i64::from((imm << 11) >> 11) << 12;
                        }
                        page(original, at, target.wrapping_add_signed(addend))?
                    }
                    4 | 6 => {
                        let scale = if original & 0x7f000000 == 0x11000000 {
                            if original & (1 << 22) != 0 {
                                return Err("通知页内地址含额外移位".into());
                            }
                            0
                        } else if original & 0x3b000000 == 0x39000000 {
                            let size = original >> 30;
                            if original & (1 << 26) != 0 && original & (1 << 23) != 0 {
                                4
                            } else {
                                size
                            }
                        } else {
                            return Err(format!("无法识别通知页内地址指令 {original:#x}").into());
                        };
                        if relocation.has_implicit_addend() {
                            addend += i64::from(original >> 10 & 4095) << scale;
                        }
                        let value = target.wrapping_add_signed(addend) & 4095;
                        if value & ((1 << scale) - 1) != 0 {
                            return Err("通知页内地址未对齐".into());
                        }
                        (original & !(4095 << 10)) | ((value >> scale) as u32) << 10
                    }
                    _ => return Err(format!("无法识别 ARM64 通知重定位类型 {r_type}").into()),
                }
            } else {
                if !r_pcrel || !matches!(r_type,1..=4|6..=8) {
                    return Err(format!("无法识别 x64 通知重定位类型 {r_type}").into());
                }
                if !local && relocation.has_implicit_addend() {
                    addend += i64::from(original as i32);
                }
                i32::try_from(target as i64 + addend - at as i64)? as u32
            };
            writes.push((old, patched));
        }
        for (old, value) in writes {
            let part = parts
                .iter_mut()
                .find(|p| p.source.as_ref().is_some_and(|r| r.contains(&old)))
                .ok_or("找不到通知重定位的写入位置")?;
            let at = (old - part.source.as_ref().unwrap().start) as usize;
            part.bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
        }
        for (old, value) in opcodes {
            let part = parts
                .iter_mut()
                .find(|p| p.source.as_ref().is_some_and(|r| r.contains(&old)))
                .ok_or("找不到通知操作码的写入位置")?;
            part.bytes[(old - part.source.as_ref().unwrap().start) as usize] = value;
        }
        Ok(())
    }
}
