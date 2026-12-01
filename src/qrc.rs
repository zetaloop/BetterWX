use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    fs,
    io::ErrorKind,
    ops::Range,
    path::Path,
};

use iced_x86::{Code, Register};
use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::Prepared,
    image::{Image, References, Symbols, arm64},
    install,
    progress::Progress,
    store::{self, Store},
};

pub type Tables = BTreeMap<usize, (u64, usize, usize)>;
type Resources = BTreeMap<String, Range<usize>>;

pub fn names(image: &Image<'_>, root: &str, progress: &Progress) -> Result<Vec<u64>> {
    let encoded: Vec<_> = root.encode_utf16().flat_map(u16::to_be_bytes).collect();
    let value: Vec<_> = u16::try_from(encoded.len() / 2)?
        .to_be_bytes()
        .into_iter()
        .chain(hash(&encoded).to_be_bytes())
        .chain(encoded)
        .collect();
    let sections = image.sections()?;
    let mut names = BTreeSet::new();
    for header in image.find(&format!("Qt 资源名称 {root}"), &value, progress)? {
        let Some((base, data, offset)) = sections.iter().find_map(|(base, data)| {
            let offset = usize::try_from(header.checked_sub(*base)?).ok()?;
            (offset + value.len() <= data.len()).then_some((*base, *data, offset))
        }) else {
            continue;
        };
        let mut pending = vec![offset];
        while let Some(end) = pending.pop() {
            progress.check()?;
            if !names.insert(base + end as u64) {
                continue;
            }
            let first = end.saturating_sub(usize::from(u16::MAX) * 2 + 6);
            let first = first + (end - first) % 2;
            for start in (first..end.saturating_sub(6)).step_by(2) {
                let length = u16::from_be_bytes(data[start..start + 2].try_into()?) as usize;
                if length == 0 || start + 6 + length * 2 != end {
                    continue;
                }
                if hash(&data[start + 6..end])
                    == u32::from_be_bytes(data[start + 2..start + 6].try_into()?)
                {
                    pending.push(start);
                }
            }
        }
    }
    Ok(names.into_iter().collect())
}

fn hash(data: &[u8]) -> u32 {
    data.as_chunks::<2>().0.iter().fold(0u32, |hash, pair| {
        let hash = (hash << 4).wrapping_add(u32::from(u16::from_be_bytes(*pair)));
        (hash ^ ((hash & 0xf000_0000) >> 23)) & 0x0fff_ffff
    })
}

pub struct Scan {
    names: Vec<u64>,
    pub tables: Tables,
}

impl Scan {
    pub fn new(names: Vec<u64>) -> Self {
        Self {
            names,
            tables: Tables::new(),
        }
    }

    pub fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        progress: &Progress,
    ) -> Result<()> {
        let mut register = |version, tree, names, data| -> Result<()> {
            if !self.names.contains(&names) {
                return Ok(());
            }
            self.tables.entry(image.offset(tree)?).or_insert((
                version,
                image.offset(names)?,
                image.offset(data)?,
            ));
            Ok(())
        };
        progress.check()?;
        match image.architecture() {
            Architecture::X86_64 => {
                let params = match image.format() {
                    BinaryFormat::MachO => {
                        [Register::EDI, Register::RSI, Register::RDX, Register::RCX]
                    }
                    _ => [Register::ECX, Register::RDX, Register::R8, Register::R9],
                };
                let mut arguments = BTreeMap::new();
                for instruction in image.instructions(function)? {
                    match instruction.code() {
                        Code::Lea_r64_m if instruction.is_ip_rel_memory_operand() => {
                            arguments.insert(
                                instruction.op0_register(),
                                instruction.ip_rel_memory_address(),
                            );
                        }
                        Code::Mov_r32_imm32 => {
                            arguments.insert(
                                instruction.op0_register(),
                                u64::from(instruction.immediate32()),
                            );
                        }
                        Code::Call_rel32_64 => {
                            if let [Some(version), Some(tree), Some(names), Some(data)] =
                                params.map(|r| arguments.get(&r).copied())
                            {
                                register(version, tree, names, data)?;
                            }
                            arguments.clear();
                        }
                        _ => {}
                    }
                }
            }
            Architecture::Aarch64 => {
                let body = arm64::instructions(image, function)?;
                for (i, op) in body.iter().enumerate() {
                    if op.branch().kind == exarmo_aarch64::BranchKind::DirectCall
                        && let Some(version) = arm64::value(&body, i, 0)
                        && let [Ok(tree), Ok(names), Ok(data)] =
                            [1, 2, 3].map(|p| image.literal(function, op.address, p))
                    {
                        register(version, tree, names, data)?;
                    }
                }
            }
            _ => return Err("无法读取该架构的 Qt 资源注册参数".into()),
        }
        Ok(())
    }
}

fn walk<'a>(
    paths: &BTreeSet<String>,
    tree: u64,
    names: u64,
    data: u64,
    bytes: impl Fn(u64, usize) -> Result<&'a [u8]>,
    mut record: impl FnMut(&str, u64, usize) -> Result<()>,
    progress: &Progress,
) -> Result<()> {
    let mut pending = vec![(0u32, String::new())];
    let mut visited = BTreeSet::new();
    while let Some((index, parent)) = pending.pop() {
        progress.check()?;
        if !visited.insert(index) {
            return Err("Qt 资源目录存在重复节点".into());
        }
        let node = bytes(tree + u64::from(index) * 22, 22)?;
        let offset = u32::from_be_bytes(node[..4].try_into()?);
        let flags = u16::from_be_bytes(node[4..6].try_into()?);
        let path = if index == 0 {
            parent
        } else {
            let name = names + u64::from(offset);
            let length = u16::from_be_bytes(bytes(name, 2)?.try_into()?) as usize;
            let encoded: Vec<_> = bytes(name + 6, length * 2)?
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| u16::from_be_bytes(*pair))
                .collect();
            format!("{parent}/{}", String::from_utf16(&encoded)?)
        };
        if flags & 2 != 0 {
            let count = u32::from_be_bytes(node[6..10].try_into()?);
            let first = u32::from_be_bytes(node[10..14].try_into()?);
            let end = first.checked_add(count).ok_or("Qt 资源索引溢出")?;
            bytes(tree + u64::from(first) * 22, count as usize * 22)?;
            pending.extend((first..end).map(|child| (child, path.clone())));
        } else if paths.contains(&path) {
            if flags != 0 {
                return Err(format!("资源 {path} 使用了压缩数据").into());
            }
            let offset = u32::from_be_bytes(node[10..14].try_into()?);
            let address = data + u64::from(offset);
            let size = u32::from_be_bytes(bytes(address, 4)?.try_into()?) as usize;
            bytes(address + 4, size)?;
            record(&path, address + 4, size)?;
        }
    }
    Ok(())
}

fn archive(bytes: &[u8], paths: &BTreeSet<String>, progress: &Progress) -> Result<Resources> {
    let header = bytes.get(..24).ok_or("Qt 资源包头不完整")?;
    if &header[..4] != b"qres" || u32::from_be_bytes(header[4..8].try_into()?) != 3 {
        return Err("无法识别 Qt 资源包格式".into());
    }
    let table = |start| -> Result<usize> {
        let offset = u32::from_be_bytes(header[start..start + 4].try_into()?) as usize;
        if !(header.len()..bytes.len()).contains(&offset) {
            return Err("Qt 资源表超出文件范围".into());
        }
        Ok(offset)
    };
    resources(
        bytes,
        paths,
        &Tables::from([(table(8)?, (3, table(16)?, table(12)?))]),
        progress,
    )
}

fn resources(
    bytes: &[u8],
    paths: &BTreeSet<String>,
    tables: &Tables,
    progress: &Progress,
) -> Result<Resources> {
    let slice = |address: u64, size: usize| -> Result<&[u8]> {
        bytes
            .get(usize::try_from(address)?..)
            .and_then(|tail| tail.get(..size))
            .ok_or_else(|| "Qt 资源超出文件范围".into())
    };
    let mut found = Resources::new();
    for (&tree, &(version, names, data)) in tables {
        if version != 3 {
            return Err("无法识别 Qt 资源目录格式".into());
        }
        walk(
            paths,
            tree as u64,
            names as u64,
            data as u64,
            slice,
            |path, address, size| {
                let start = usize::try_from(address)?;
                let range = start..start + size;
                if found
                    .insert(path.to_owned(), range.clone())
                    .is_some_and(|old| old != range)
                {
                    return Err(format!("资源 {path} 存在不同副本").into());
                }
                progress.record(
                    "定位资源",
                    &format!("{path}；offset {start:#x}；{size} 字节"),
                );
                Ok(())
            },
            progress,
        )?;
    }
    Ok(found)
}

pub struct Source<'a> {
    pub target: &'a Path,
    original: Option<&'a [u8]>,
    tables: Tables,
    references: BTreeMap<usize, References>,
}

impl<'a> Source<'a> {
    pub fn new(target: &'a Path) -> Self {
        Self {
            target,
            original: None,
            tables: Tables::new(),
            references: BTreeMap::new(),
        }
    }

    pub fn loaded(store: &'a Store, prepared: &[Prepared]) -> Self {
        Self {
            target: &store.target,
            original: Some(&store.files[&store.target].original),
            tables: prepared
                .iter()
                .filter_map(|patch| patch.resources.get(&store.target))
                .flat_map(|tables| tables.iter().map(|(&tree, &fields)| (tree, fields)))
                .collect(),
            references: BTreeMap::new(),
        }
    }

    pub fn read(
        &mut self,
        mut paths: BTreeSet<String>,
        progress: &Progress,
    ) -> Result<BTreeMap<String, Vec<u8>>> {
        let mut files = BTreeMap::new();
        if paths.is_empty() {
            return Ok(files);
        }
        let mut extract =
            |paths: &mut BTreeSet<String>, bytes: &[u8], ranges: &Resources| -> Result<()> {
                for (path, range) in ranges {
                    if paths.remove(path) {
                        let data = bytes.get(range.clone()).ok_or("Qt 资源超出文件范围")?;
                        files.insert(path.clone(), data.to_vec());
                    }
                }
                Ok(())
            };
        if let Some(bytes) = self.original {
            let ranges = resources(bytes, &paths, &self.tables, progress)?;
            extract(&mut paths, bytes, &ranges)?;
        }
        if cfg!(target_os = "macos") && !paths.is_empty() {
            match fs::read(self.target.with_file_name("wechat.rcc")) {
                Ok(bytes) => {
                    let ranges = archive(&bytes, &paths, progress)?;
                    extract(&mut paths, &bytes, &ranges)?;
                }
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(e) => return Err(e.into()),
            }
        }
        if paths.is_empty() {
            return Ok(files);
        }
        let module;
        let bytes = match self.original {
            Some(bytes) => bytes,
            None => {
                let backup = install::backup(self.target, self.target)?;
                module = store::read(
                    if backup.try_exists()? {
                        &backup
                    } else {
                        self.target
                    },
                    progress,
                )?;
                &module
            }
        };
        let name = self
            .target
            .file_name()
            .unwrap_or_default()
            .to_string_lossy();
        for (index, image) in Image::parse(bytes)?.iter().enumerate().rev() {
            let mut symbols = Symbols::new();
            for path in &paths {
                let (root, _) = path
                    .trim_start_matches('/')
                    .split_once('/')
                    .ok_or("Qt 资源缺少目录")?;
                if !symbols.contains_key(root) {
                    symbols.insert(root.to_owned(), names(image, root, progress)?);
                }
            }
            let names: Vec<_> = symbols.values().flatten().copied().collect();
            if names.is_empty() {
                continue;
            }
            let references = match self.references.entry(index) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    entry.insert(image.references(&name, symbols, progress, |_, _, _| Ok(()))?)
                }
            };
            let functions: BTreeMap<_, _> = names
                .iter()
                .filter_map(|address| references.get(*address))
                .flatten()
                .map(|function| (function.start, function))
                .collect();
            let mut scan = Scan::new(names);
            for function in functions.into_values() {
                scan.visit(image, function, progress)?;
            }
            let ranges = resources(bytes, &paths, &scan.tables, progress)?;
            extract(&mut paths, bytes, &ranges)?;
            if paths.is_empty() {
                break;
            }
        }
        if let Some(path) = paths.first() {
            return Err(format!("找不到 Qt 资源 {path}").into());
        }
        Ok(files)
    }
}
