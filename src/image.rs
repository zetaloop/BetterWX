use std::{
    borrow::Cow,
    cell::{OnceCell, RefCell},
    collections::{BTreeMap, BTreeSet, hash_map::Entry},
    ffi::CStr,
    num::NonZero,
    ops::Range,
    sync::Arc,
};

use iced_x86::{
    BlockEncoder, BlockEncoderOptions, Code, Decoder, DecoderOptions, FastFormatter, Instruction,
    InstructionBlock, Mnemonic, OpKind, Register,
};
use object::endian::LittleEndian as LE;
use object::read::macho::{FatArch, MachOFatFile32, MachOFatFile64, Section};
use object::read::pe::Import;
use object::read::{ExportTarget, NameOrOrdinal, Object, ObjectSection, ObjectSegment};
use object::{Architecture, FileKind, SectionKind, macho, pe};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::{
    Result,
    data::Data,
    feature::Edit,
    progress::Progress,
    xlog::{self, Records},
};

pub mod arm64;
mod constants;
mod flow;
pub mod objc;
mod scan;
pub mod strings;
mod x64;

pub type Symbols = BTreeMap<String, Vec<u64>>;

pub struct Query<'a, T = Vec<u8>> {
    pub name: &'a str,
    pub bytes: T,
    pub section: Option<u64>,
}

struct CompactUnwind {
    offset: usize,
    encoding: u32,
    compressed: Option<(u32, Vec<u32>)>,
}

impl CompactUnwind {
    fn edit(&self, encoding: u32) -> Result<Edit> {
        let value = if let Some((entry, encodings)) = &self.compressed {
            let index = encodings
                .iter()
                .position(|value| *value == encoding)
                .ok_or("找不到对应的函数展开编码")?;
            (entry & 0x00ff_ffff) | (u32::from(u8::try_from(index)?) << 24)
        } else {
            encoding
        };
        Ok(Edit {
            range: self.offset..self.offset + 4,
            bytes: value.to_le_bytes().to_vec(),
        })
    }
}

pub struct ExceptionState {
    pub instruction: u64,
    pub offset: usize,
    pub state: i32,
}

pub struct ExceptionSite {
    pub range: Range<u64>,
    pub landing: u64,
    pub action: u64,
    pub record: Range<usize>,
}

impl ExceptionSite {
    pub fn table(
        function: u64,
        records: Range<usize>,
        sites: impl IntoIterator<Item = (Range<u64>, u64, u64)>,
    ) -> Result<Edit> {
        let mut values = Vec::new();
        for (r, pad, action) in sites {
            if !r.is_empty() {
                values.extend([
                    r.start - function,
                    r.end - r.start,
                    if pad == 0 { 0 } else { pad - function },
                    action,
                ]);
            }
        }
        let mut widths = values
            .iter()
            .map(|v| ((64 - v.leading_zeros()).max(1) as usize).div_ceil(7))
            .collect::<Vec<_>>();
        let mut left = records
            .len()
            .checked_sub(widths.iter().sum())
            .ok_or("异常调用表的空间不足")?;
        // Keep the action table at its original address without overflowing a ULEB128 field.
        while left != 0 {
            let before = left;
            for n in &mut widths {
                if *n < 10 {
                    *n += 1;
                    left -= 1;
                    if left == 0 {
                        break;
                    }
                }
            }
            if left == before {
                return Err("异常调用表无法原位编码".into());
            }
        }
        let mut bytes = Vec::with_capacity(records.len());
        for (mut v, n) in values.into_iter().zip(widths) {
            for i in 0..n {
                bytes.push((v as u8 & 127) | if i + 1 < n { 128 } else { 0 });
                v >>= 7;
            }
        }
        Ok(Edit {
            range: records,
            bytes,
        })
    }
    pub fn edit(&self, function: u64, range: Range<u64>, landing: u64) -> Result<Edit> {
        let mut bytes = Vec::new();
        for mut value in [
            range.start - function,
            range.end - range.start,
            if landing == 0 { 0 } else { landing - function },
            self.action,
        ] {
            loop {
                let byte = value as u8 & 0x7f;
                value >>= 7;
                bytes.push(byte | if value == 0 { 0 } else { 0x80 });
                if value == 0 {
                    break;
                }
            }
        }
        if bytes.len() > self.record.len() {
            return Err("异常调用记录的空间不足".into());
        }
        // Preserve the positions of the action and type tables following these records.
        for _ in bytes.len()..self.record.len() {
            *bytes.last_mut().expect("call-site entry") |= 0x80;
            bytes.push(0);
        }
        Ok(Edit {
            range: self.record.clone(),
            bytes,
        })
    }
}

pub fn assembly(bytes: &[u8], address: u64) -> String {
    format(Decoder::with_ip(64, bytes, address, DecoderOptions::NONE))
}

pub fn calls(body: &[Instruction]) -> impl DoubleEndedIterator<Item = (usize, u64)> + '_ {
    body.iter().enumerate().filter_map(|(index, instruction)| {
        (instruction.code() == Code::Call_rel32_64)
            .then_some((index, instruction.near_branch_target()))
    })
}

pub fn argument(body: &[Instruction], index: usize, register: Register) -> Result<Instruction> {
    body[..index]
        .iter()
        .rev()
        .take_while(|instruction| instruction.mnemonic() != Mnemonic::Call)
        .find(|instruction| {
            instruction.op0_kind() == OpKind::Register
                && instruction.op0_register().full_register() == register.full_register()
        })
        .copied()
        .ok_or_else(|| format!("找不到参数寄存器 {register:?}").into())
}

pub fn literal(body: &[Instruction], index: usize, register: Register) -> Result<u64> {
    let argument = argument(body, index, register)?;
    if argument.mnemonic() != Mnemonic::Lea || !argument.is_ip_rel_memory_operand() {
        return Err("参数不是静态地址".into());
    }
    Ok(argument.ip_rel_memory_address())
}

fn format(instructions: impl IntoIterator<Item = Instruction>) -> String {
    let mut formatter = FastFormatter::new();
    instructions
        .into_iter()
        .map(|instruction| {
            let mut text = String::new();
            formatter.format(&instruction, &mut text);
            text
        })
        .collect::<Vec<_>>()
        .chunk_by(|left, right| left == right)
        .map(|run| {
            if run.len() == 1 {
                run[0].clone()
            } else {
                format!("{} × {}", run[0], run.len())
            }
        })
        .collect::<Vec<_>>()
        .join("; ")
}

pub struct References {
    names: FxHashMap<u64, Vec<String>>,
    named: BTreeMap<String, BTreeMap<u64, Range<u64>>>,
    functions: Arc<[Range<u64>]>,
    targets: FxHashMap<u64, Callers>,
    entries: Vec<Reference>,
    count: usize,
    data: Vec<(Query<'static>, Vec<u64>)>,
}

enum Callers {
    One(u32),
    Many { first: u32, last: NonZero<u32> },
}

#[derive(Clone, Copy)]
struct Reference {
    function: u32,
    next: Option<NonZero<u32>>,
}

impl References {
    pub fn matches(&self, section: Option<u64>, bytes: &[u8]) -> Result<&[u64]> {
        self.data
            .iter()
            .find(|(query, _)| query.section == section && query.bytes == bytes)
            .map(|(_, hits)| hits.as_slice())
            .ok_or_else(|| "找不到已登记的数据查询".into())
    }

    pub fn resolve(
        &mut self,
        image: &Image<'_>,
        queries: Vec<Query<'static>>,
        progress: &Progress,
    ) -> Result<()> {
        let hits = image.search(&queries, "查找数据引用", progress)?;
        self.data = queries.into_iter().zip(hits).collect();
        Ok(())
    }

    pub fn addresses(&self, name: &str) -> impl Iterator<Item = u64> {
        self.names.iter().filter_map(move |(address, names)| {
            names.iter().any(|value| value == name).then_some(*address)
        })
    }

    pub fn get(&self, address: u64) -> Option<impl Iterator<Item = &Range<u64>>> {
        self.targets.get(&address).map(|callers| {
            let first = match callers {
                Callers::One(function) => Reference {
                    function: *function,
                    next: None,
                },
                Callers::Many { first, .. } => self.entries[*first as usize],
            };
            std::iter::successors(Some(first), |entry| {
                entry.next.map(|next| self.entries[next.get() as usize - 1])
            })
            .map(|entry| &self.functions[entry.function as usize])
        })
    }

    fn bind(&mut self, name: &str, address: u64) -> Vec<Range<u64>> {
        let names = self.names.entry(address).or_default();
        if names.iter().any(|value| value == name) {
            return Vec::new();
        }
        names.push(name.to_owned());
        let mut callers: Vec<_> = self.get(address).into_iter().flatten().cloned().collect();
        let found = self.named.entry(name.to_owned()).or_default();
        callers.retain(|function| found.insert(function.start, function.clone()).is_none());
        callers
    }

    fn insert(&mut self, address: u64, function: usize, changed: &mut BTreeSet<String>) -> bool {
        let function = u32::try_from(function).expect("function index overflow");
        match self.targets.entry(address) {
            Entry::Occupied(mut entry) => {
                let (first, previous) = match *entry.get() {
                    Callers::One(previous) => {
                        if previous == function {
                            return false;
                        }
                        let first =
                            u32::try_from(self.entries.len()).expect("reference index overflow");
                        self.entries.push(Reference {
                            function: previous,
                            next: None,
                        });
                        (first, first)
                    }
                    Callers::Many { first, last } => {
                        let previous = last.get() - 1;
                        if self.entries[previous as usize].function == function {
                            return false;
                        }
                        (first, previous)
                    }
                };
                let index = u32::try_from(self.entries.len()).expect("reference index overflow");
                let last = NonZero::new(index + 1).expect("reference index overflow");
                self.entries[previous as usize].next = Some(last);
                self.entries.push(Reference {
                    function,
                    next: None,
                });
                entry.insert(Callers::Many { first, last });
            }
            Entry::Vacant(entry) => {
                entry.insert(Callers::One(function));
            }
        }
        self.count += 1;
        let function = &self.functions[function as usize];
        let mut discovered = false;
        for name in self.names.get(&address).into_iter().flatten() {
            if self
                .named
                .get_mut(name)
                .expect("registered symbol")
                .insert(function.start, function.clone())
                .is_none()
            {
                changed.insert(name.clone());
                discovered = true;
            }
        }
        discovered
    }
}

pub fn functions<'a>(
    name: &str,
    symbols: &Symbols,
    references: &'a References,
) -> Cow<'a, BTreeMap<u64, Range<u64>>> {
    if let Some(found) = references.named.get(name) {
        return Cow::Borrowed(found);
    }
    Cow::Owned(
        symbols[name]
            .iter()
            .filter_map(|address| references.get(*address))
            .flatten()
            .map(|function| (function.start, function.clone()))
            .collect(),
    )
}

pub fn locate<'a>(
    found: &mut BTreeMap<&'a str, Range<u64>>,
    name: &'a str,
    function: &Range<u64>,
    image: &Image<'_>,
    progress: &Progress,
) -> Result<bool> {
    match found.entry(name) {
        std::collections::btree_map::Entry::Occupied(entry) => {
            if entry.get() != function {
                return Err(format!("无法唯一定位{name}").into());
            }
            Ok(false)
        }
        std::collections::btree_map::Entry::Vacant(entry) => {
            entry.insert(function.clone());
            progress.activity("定位函数").finish(format!(
                "{}；RVA 0x{:08X}",
                name.trim_end_matches('\0'),
                function.start - image.base(),
            ));
            Ok(true)
        }
    }
}

struct UnwindDirectory<'a> {
    entries: &'a [[u8; 12]],
    shared: Vec<u32>,
}

#[derive(Clone, Copy)]
struct Memory<'a, 'data> {
    file: &'a object::File<'data>,
    readonly: &'a [(u64, &'data [u8])],
}

impl<'data> Memory<'_, 'data> {
    fn data(&self, address: u64, size: usize) -> Result<&'data [u8]> {
        for section in self.file.sections() {
            if let Some(offset) = address.checked_sub(section.address()) {
                let data = section.data()?;
                if let Some(end) = (offset as usize).checked_add(size)
                    && let Some(bytes) = data.get(offset as usize..end)
                {
                    return Ok(bytes);
                }
            }
        }
        Err(format!("地址 {address:#x} 的数据不在文件中").into())
    }

    fn constant(&self, address: u64, size: usize) -> Option<&'data [u8]> {
        let index = self
            .readonly
            .partition_point(|(base, _)| *base <= address)
            .checked_sub(1)?;
        let (base, data) = self.readonly.get(index)?;
        let offset = usize::try_from(address - base).ok()?;
        data.get(offset..offset.checked_add(size)?)
    }
}

pub struct Image<'a> {
    file: object::File<'a>,
    range: Range<usize>,
    base: u64,
    end: u64,
    readonly: Vec<(u64, &'a [u8])>,
    functions: OnceCell<std::result::Result<Arc<[Range<u64>]>, String>>,
    unwind: OnceCell<std::result::Result<UnwindDirectory<'a>, String>>,
    pointers: OnceCell<std::result::Result<BTreeMap<u64, u64>, String>>,
    pub logs: OnceCell<std::result::Result<Records, String>>,
    queries: RefCell<BTreeSet<String>>,
}

impl<'a> Image<'a> {
    pub fn ranges(data: impl object::read::ReadRef<'a>) -> Result<Vec<(u64, u64)>> {
        let ranges: Vec<_> = match FileKind::parse(data)? {
            FileKind::MachOFat32 => MachOFatFile32::parse(data)?
                .arches()
                .iter()
                .map(FatArch::file_range)
                .collect(),
            FileKind::MachOFat64 => MachOFatFile64::parse(data)?
                .arches()
                .iter()
                .map(FatArch::file_range)
                .collect(),
            _ => vec![(0, data.len().map_err(|()| "无法读取文件长度")?)],
        };
        if ranges.is_empty() {
            return Err("文件没有可分析的映像".into());
        }
        Ok(ranges)
    }

    pub fn parse(data: &'a [u8]) -> Result<Vec<Self>> {
        Self::ranges(data)?
            .into_iter()
            .map(|(offset, size)| {
                let start = usize::try_from(offset)?;
                let end = start
                    .checked_add(usize::try_from(size)?)
                    .ok_or("映像范围溢出")?;
                let range = start..end;
                let bytes = data.get(range.clone()).ok_or("映像范围超出文件")?;
                let file = object::File::parse(bytes)?;
                let (base, end) = match &file {
                    object::File::Pe64(file) => {
                        let base = file.relative_address_base();
                        let size =
                            u64::from(file.nt_headers().optional_header.size_of_image.get(LE));
                        (base, base.checked_add(size).ok_or("映像地址溢出")?)
                    }
                    object::File::MachO64(file) => {
                        let base = file
                            .segments()
                            .find(|segment| segment.name() == Ok(Some("__TEXT")))
                            .ok_or("找不到 Mach-O 代码段")?
                            .address();
                        let end = file
                            .segments()
                            .try_fold(base, |end, segment| -> Result<_> {
                                Ok(end.max(
                                    segment
                                        .address()
                                        .checked_add(segment.size())
                                        .ok_or("映像地址溢出")?,
                                ))
                            })?;
                        (base, end)
                    }
                    _ => return Err("需要 64 位 PE 或 Mach-O 文件".into()),
                };
                let mut readonly = file
                    .sections()
                    .filter(|section| {
                        matches!(
                            section.kind(),
                            SectionKind::ReadOnlyData
                                | SectionKind::ReadOnlyString
                                | SectionKind::Text
                        )
                    })
                    .map(|section| Ok((section.address(), section.data()?)))
                    .collect::<Result<Vec<_>>>()?;
                readonly.retain(|(_, bytes)| !bytes.is_empty());
                readonly.sort_by_key(|(address, _)| *address);
                Ok(Self {
                    file,
                    range,
                    base,
                    end,
                    readonly,
                    functions: OnceCell::new(),
                    unwind: OnceCell::new(),
                    pointers: OnceCell::new(),
                    logs: OnceCell::new(),
                    queries: RefCell::default(),
                })
            })
            .collect()
    }

    pub fn architecture(&self) -> Architecture {
        self.file.architecture()
    }

    pub fn format(&self) -> object::BinaryFormat {
        self.file.format()
    }

    pub fn calls(&self, function: &Range<u64>) -> Result<Vec<(u64, u64)>> {
        match self.architecture() {
            Architecture::X86_64 => {
                let body = self.instructions(function)?;
                Ok(calls(&body)
                    .map(|(index, target)| (body[index].ip(), target))
                    .collect())
            }
            Architecture::Aarch64 => {
                use exarmo_aarch64::{BranchKind, Operand};

                let bytes = self.data(function.start, (function.end - function.start) as usize)?;
                Ok(bytes
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .enumerate()
                    .filter_map(|(index, bytes)| {
                        let instruction =
                            exarmo_aarch64::decode_word(u32::from_le_bytes(*bytes)).ok()?;
                        if instruction.branch().kind != BranchKind::DirectCall {
                            return None;
                        }
                        let address = function.start + index as u64 * 4;
                        instruction
                            .operands()
                            .iter()
                            .find_map(|operand| match operand {
                                Operand::Label { offset, pc } => {
                                    Some((address, pc.target(address, *offset, 64)))
                                }
                                _ => None,
                            })
                    })
                    .collect())
            }
            _ => Err("无法分析该架构的调用".into()),
        }
    }

    pub fn literal(&self, function: &Range<u64>, site: u64, parameter: usize) -> Result<u64> {
        match self.architecture() {
            Architecture::X86_64 => {
                let registers: &[Register] = if self.format() == object::BinaryFormat::MachO {
                    &[
                        Register::RDI,
                        Register::RSI,
                        Register::RDX,
                        Register::RCX,
                        Register::R8,
                        Register::R9,
                    ]
                } else {
                    &[Register::RCX, Register::RDX, Register::R8, Register::R9]
                };
                let register = *registers.get(parameter).ok_or("参数未通过寄存器传入")?;
                let body = self.instructions(function)?;
                let index = body
                    .iter()
                    .position(|instruction| instruction.ip() == site)
                    .ok_or("找不到参数的调用指令")?;
                literal(&body, index, register)
            }
            Architecture::Aarch64 => arm64::literal(self, function, site, parameter),
            _ => Err("无法分析该架构的参数".into()),
        }
    }

    pub fn addresses(&self, function: &Range<u64>) -> Result<BTreeSet<u64>> {
        let mut addresses = BTreeSet::new();
        scan::Decoder::default().function(
            self.memory(),
            function,
            &BTreeSet::new(),
            |_, _, target, data| {
                if data {
                    addresses.insert(target);
                }
                Ok(())
            },
        )?;
        Ok(addresses)
    }

    pub fn chained_pointers(&self) -> Result<Option<&BTreeMap<u64, u64>>> {
        if let object::File::MachO64(file) = &self.file {
            let mut commands = file.macho_load_commands()?;
            while let Some(command) = commands.next()? {
                if command.cmd() == macho::LC_DYLD_CHAINED_FIXUPS {
                    return self.pointers().map(Some);
                }
            }
        }
        Ok(None)
    }

    pub fn pointers(&self) -> Result<&BTreeMap<u64, u64>> {
        self.pointers
            .get_or_init(|| self.read_pointers().map_err(|error| error.to_string()))
            .as_ref()
            .map_err(|error| error.clone().into())
    }

    fn read_pointers(&self) -> Result<BTreeMap<u64, u64>> {
        let mut pointers = BTreeMap::new();
        let object::File::MachO64(file) = &self.file else {
            return Ok(pointers);
        };
        let endian = file.endian();
        let segments: Vec<_> = file.segments().collect();
        let mut commands = file.macho_load_commands()?;
        while let Some(command) = commands.next()? {
            if let Some(info) = command.dyld_info()? {
                use object::Endian;
                for rebase in info.rebases(endian, file.data(), 8)? {
                    let rebase = rebase?;
                    if rebase.kind != macho::REBASE_TYPE_POINTER {
                        continue;
                    }
                    let segment = segments
                        .get(usize::from(rebase.segment_index))
                        .ok_or("找不到重定位指针数据段")?;
                    let slot = segment
                        .address()
                        .checked_add(rebase.segment_offset)
                        .ok_or("指针地址溢出")?;
                    let bytes = segment.data_range(slot, 8)?.ok_or("重定位指针超出数据段")?;
                    pointers.insert(slot, endian.read_u64(bytes.try_into()?));
                }
                continue;
            }
            if command.cmd() != macho::LC_DYLD_CHAINED_FIXUPS {
                continue;
            }
            let command = command.data::<macho::LinkeditDataCommand<object::Endianness>>()?;
            let fixups = command.chained_fixups(endian, file.data())?;
            for chain in fixups.segments(endian)? {
                let chain = chain?;
                let segment = segments
                    .get(chain.index() as usize)
                    .ok_or("找不到链式指针数据段")?;
                for fixup in chain.fixups(endian, self.base(), segment.data()?) {
                    let (offset, fixup) = fixup?;
                    if let object::read::macho::Fixup::Rebase(fixup) = fixup {
                        pointers.insert(
                            segment
                                .address()
                                .checked_add(offset)
                                .ok_or("指针地址溢出")?,
                            self.base()
                                .checked_add(fixup.target_offset)
                                .ok_or("指针目标溢出")?,
                        );
                    }
                }
            }
        }
        Ok(pointers)
    }

    pub fn contains(&self, offset: usize) -> bool {
        self.range.contains(&offset)
    }

    pub fn assembly(&self, bytes: &[u8], address: u64) -> String {
        match self.architecture() {
            Architecture::Aarch64 => arm64::assembly(bytes, address),
            _ => assembly(bytes, address),
        }
    }

    pub fn base(&self) -> u64 {
        self.base
    }

    pub fn end(&self) -> u64 {
        self.end
    }

    pub fn bindings(&self) -> Result<Symbols> {
        let mut found = Symbols::new();
        let object::File::MachO64(file) = &self.file else {
            return Ok(found);
        };
        let endian = file.endian();
        let segments: Vec<_> = file.segments().collect();
        let mut commands = file.macho_load_commands()?;
        while let Some(command) = commands.next()? {
            if let Some(info) = command.dyld_info()? {
                for stream in [
                    info.binds(endian, file.data(), 8)?,
                    info.weak_binds(endian, file.data(), 8)?,
                    info.lazy_binds(endian, file.data(), 8)?,
                ] {
                    for bind in stream {
                        let bind = bind?;
                        if bind.kind != macho::BIND_TYPE_POINTER || bind.addend != 0 {
                            continue;
                        }
                        let segment = segments
                            .get(usize::from(bind.segment_index))
                            .ok_or("找不到符号绑定数据段")?;
                        if bind
                            .segment_offset
                            .checked_add(8)
                            .is_none_or(|end| end > segment.size())
                        {
                            return Err("符号绑定超出数据段".into());
                        }
                        let address = segment
                            .address()
                            .checked_add(bind.segment_offset)
                            .ok_or("符号绑定地址溢出")?;
                        found
                            .entry(std::str::from_utf8(bind.symbol)?.to_owned())
                            .or_default()
                            .push(address);
                    }
                }
            } else if command.cmd() == macho::LC_DYLD_CHAINED_FIXUPS {
                let command = command.data::<macho::LinkeditDataCommand<object::Endianness>>()?;
                let fixups = command.chained_fixups(endian, file.data())?;
                let symbols = fixups
                    .imports(endian)?
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                for chain in fixups.segments(endian)? {
                    let chain = chain?;
                    let segment = segments
                        .get(chain.index() as usize)
                        .ok_or("找不到链式绑定数据段")?;
                    for fixup in chain.fixups(endian, self.base(), segment.data()?) {
                        let (offset, fixup) = fixup?;
                        let object::read::macho::Fixup::Bind(bind) = fixup else {
                            continue;
                        };
                        let symbol = symbols
                            .get(bind.ordinal as usize)
                            .ok_or("找不到链式绑定符号")?;
                        if symbol.addend.checked_add(i64::from(bind.addend)) != Some(0) {
                            continue;
                        }
                        let address = segment
                            .address()
                            .checked_add(offset)
                            .ok_or("符号绑定地址溢出")?;
                        found
                            .entry(std::str::from_utf8(symbol.name)?.to_owned())
                            .or_default()
                            .push(address);
                    }
                }
            }
        }
        for addresses in found.values_mut() {
            addresses.sort_unstable();
            addresses.dedup();
        }
        Ok(found)
    }

    pub fn imports(&self) -> Result<Symbols> {
        match &self.file {
            object::File::MachO64(file) => {
                let mut found = Symbols::new();
                let endian = file.endian();
                let symbols = file.macho_symbol_table();
                let mut commands = file.macho_load_commands()?;
                while let Some(command) = commands.next()? {
                    let Some(table) = command.dysymtab()? else {
                        continue;
                    };
                    let indirect = table.indirect_symbols(endian, file.data())?;
                    for section in file.sections() {
                        let raw = section.macho_section();
                        let size = match raw.symbol_stub_size(endian) {
                            0 => 8,
                            size => size,
                        };
                        for (index, symbol) in
                            raw.indirect_symbols(endian, indirect)?.iter().enumerate()
                        {
                            let Some(symbol) = symbol.get(endian).index() else {
                                continue;
                            };
                            let symbol = symbols.symbol(object::SymbolIndex(symbol as usize))?;
                            let name = symbols.symbol_name(endian, symbol)?;
                            found
                                .entry(std::str::from_utf8(name)?.to_owned())
                                .or_default()
                                .push(section.address() + index as u64 * u64::from(size));
                        }
                    }
                }
                Ok(found)
            }
            object::File::Pe64(file) => self.pe_imports(file),
            _ => unreachable!(),
        }
    }

    fn pe_imports(&self, file: &object::read::pe::PeFile64<'a>) -> Result<Symbols> {
        let mut found = Symbols::new();
        if let Some(table) = file.import_table()? {
            let mut descriptors = table.descriptors()?;
            while let Some(descriptor) = descriptors.next()? {
                let lookup = descriptor.original_first_thunk.get(LE);
                let mut address = self.base() + u64::from(descriptor.first_thunk.get(LE));
                let mut thunks = table.thunks(if lookup == 0 {
                    descriptor.first_thunk.get(LE)
                } else {
                    lookup
                })?;
                while let Some(thunk) = thunks.next::<pe::ImageNtHeaders64>()? {
                    if let Import::Name(_, name) = table.import::<pe::ImageNtHeaders64>(thunk)? {
                        found
                            .entry(std::str::from_utf8(name)?.to_owned())
                            .or_default()
                            .push(address);
                    }
                    address += 8;
                }
            }
        }
        if let Some(table) = file.delay_load_import_table()? {
            let mut descriptors = table.descriptors()?;
            while let Some(descriptor) = descriptors.next()? {
                if descriptor.attributes.get(LE) & pe::IMAGE_DELAYLOAD_RVA_BASED == 0 {
                    return Err("延迟导入表使用了无法识别的地址格式".into());
                }
                let mut address =
                    self.base() + u64::from(descriptor.import_address_table_rva.get(LE));
                let mut thunks = table.thunks(descriptor.import_name_table_rva.get(LE))?;
                while let Some(thunk) = thunks.next::<pe::ImageNtHeaders64>()? {
                    if let Import::Name(_, name) = table.import::<pe::ImageNtHeaders64>(thunk)? {
                        found
                            .entry(std::str::from_utf8(name)?.to_owned())
                            .or_default()
                            .push(address);
                    }
                    address += 8;
                }
            }
        }
        Ok(found)
    }

    pub fn section(&self, name: &str) -> Result<(u64, &'a [u8])> {
        let section = self
            .file
            .section_by_name(name)
            .ok_or_else(|| format!("找不到映像节 {name}"))?;
        Ok((section.address(), section.data()?))
    }

    pub fn writable_data(&self) -> Result<(u64, &'a [u8])> {
        let object::File::Pe64(file) = &self.file else {
            return Err("需要 PE 数据节".into());
        };
        let section = file.section_by_name(".data").ok_or("找不到 PE 数据节")?;
        let flags = section.pe_section().characteristics.get(LE);
        if flags
            & (pe::IMAGE_SCN_MEM_WRITE | pe::IMAGE_SCN_MEM_SHARED | pe::IMAGE_SCN_MEM_DISCARDABLE)
            != pe::IMAGE_SCN_MEM_WRITE
        {
            return Err("数据节不能保存进程状态".into());
        }
        Ok((section.address(), section.data()?))
    }

    pub fn sections(&self) -> Result<Vec<(u64, &'a [u8])>> {
        self.file
            .sections()
            .map(|section| Ok((section.address(), section.data()?)))
            .collect()
    }

    pub fn data(&self, address: u64, size: usize) -> Result<&'a [u8]> {
        self.memory().data(address, size)
    }

    fn memory(&self) -> Memory<'_, 'a> {
        Memory {
            file: &self.file,
            readonly: &self.readonly,
        }
    }

    pub fn query(&self, names: &[&str]) {
        self.queries
            .borrow_mut()
            .extend(names.iter().map(|name| (*name).to_owned()));
    }

    pub fn offset(&self, address: u64) -> Result<usize> {
        for section in self.file.sections() {
            if let Some(offset) = address.checked_sub(section.address())
                && let Some((start, size)) = section.file_range()
                && offset < size
            {
                return Ok(self.range.start + (start + offset) as usize);
            }
        }
        Err(format!("地址 {address:#x} 没有对应的文件位置").into())
    }

    pub fn address(&self, offset: usize) -> Result<u64> {
        let position = offset
            .checked_sub(self.range.start)
            .ok_or("文件位置不在映像中")?;
        self.file
            .sections()
            .find_map(|section| {
                let (start, size) = section.file_range()?;
                let offset = (position as u64).checked_sub(start)?;
                (offset < size).then_some(section.address() + offset)
            })
            .ok_or_else(|| format!("文件位置 {offset:#x} 没有对应的地址").into())
    }

    pub fn difference(&self, range: &Range<usize>, before: &Data, after: &Data) -> Result<String> {
        let address = self.address(range.start).ok();
        let mut start = address;
        let mut values = Vec::new();
        for data in [before, after] {
            if let Some(address) = address
                && let Some(function) = self.function(address)?
                && address + range.len() as u64 <= function.end
            {
                let offset = self.offset(function.start)?;
                let end = offset + (function.end - function.start) as usize;
                let bytes = data
                    .get(offset.min(data.len())..end.min(data.len()))
                    .expect("function content range");
                if self.architecture() == Architecture::Aarch64 {
                    let first = (address - function.start) as usize / 4 * 4;
                    let end = ((address - function.start) as usize + range.len())
                        .next_multiple_of(4)
                        .min(bytes.len());
                    start = Some(function.start + first as u64);
                    values.push(self.assembly(
                        &bytes[first.min(bytes.len())..end],
                        function.start + first as u64,
                    ));
                    continue;
                }
                let mut instructions =
                    Decoder::with_ip(64, &bytes, function.start, DecoderOptions::NONE)
                        .into_iter()
                        .take_while(|instruction| instruction.ip() < address + range.len() as u64)
                        .filter(|instruction| instruction.next_ip() > address)
                        .peekable();
                if let Some(instruction) = instructions.peek() {
                    start = start.map(|address| address.min(instruction.ip()));
                }
                values.push(format(instructions));
            } else {
                values.push(format!(
                    "{:02X?}",
                    data.get(range.start.min(data.len())..range.end.min(data.len()))
                        .expect("content range")
                ));
            }
        }
        let location = start.map_or_else(
            || format!("offset 0x{:08X}", range.start),
            |address| format!("RVA 0x{:08X}", address - self.base()),
        );
        Ok(format!("{location}；{} → {}", values[0], values[1]))
    }

    pub fn instructions(&self, function: &Range<u64>) -> Result<Vec<Instruction>> {
        if self.architecture() != Architecture::X86_64 {
            return Err("该分析需要 x64 指令".into());
        }
        let bytes = self.data(function.start, (function.end - function.start) as usize)?;
        Ok(
            Decoder::with_ip(64, bytes, function.start, DecoderOptions::NONE)
                .into_iter()
                .collect(),
        )
    }

    pub fn unwind_info(&self, address: u64) -> Result<u64> {
        let entries = self.unwind()?.entries;
        let index = entries
            .binary_search_by_key(&address, |entry| {
                self.base()
                    + u64::from(u32::from_le_bytes(
                        entry[..4].try_into().expect("function RVA"),
                    ))
            })
            .map_err(|_| "找不到函数展开记录")?;
        Ok(self.base() + u64::from(u32::from_le_bytes(entries[index][8..].try_into()?)))
    }

    pub fn prologue(&self, function: &Range<u64>) -> Result<usize> {
        match (self.architecture(), self.format()) {
            (Architecture::X86_64, object::BinaryFormat::Pe) => {
                let header = self.data(self.unwind_info(function.start)?, 4)?;
                Ok(usize::from(header[1]))
            }
            (Architecture::X86_64, object::BinaryFormat::MachO) => {
                let encoding = self.compact_unwind(function.start)?.encoding;
                let mode = encoding & 0x0f00_0000;
                if !matches!(mode, 0x0100_0000 | 0x0200_0000 | 0x0300_0000) {
                    return Err(format!("无法重排展开编码 {encoding:#010x}").into());
                }
                let body = self.instructions(function)?;
                let mut size: usize = body
                    .iter()
                    .take_while(|instruction| match instruction.mnemonic() {
                        Mnemonic::Push | Mnemonic::Nop | Mnemonic::Endbr64 => true,
                        Mnemonic::Mov => {
                            instruction.op0_register() == Register::RBP
                                && instruction.op1_register() == Register::RSP
                        }
                        Mnemonic::Sub | Mnemonic::And => {
                            instruction.op0_register() == Register::RSP
                        }
                        _ => false,
                    })
                    .map(|instruction| instruction.len())
                    .sum();
                if mode == 0x0300_0000 {
                    size = size.max(((encoding >> 16) & 0xff) as usize + 4);
                }
                Ok(size)
            }
            _ => Err("无法读取该映像的函数序言".into()),
        }
    }

    pub fn return_value(&self, function: &Range<u64>, value: Option<u32>) -> Result<Vec<Edit>> {
        let unwind = match (self.architecture(), self.format()) {
            (Architecture::X86_64, object::BinaryFormat::Pe) => 1_u32,
            (Architecture::X86_64, object::BinaryFormat::MachO) => 0x0100_0000,
            (Architecture::Aarch64, object::BinaryFormat::MachO) => 0x0200_0000,
            _ => return Err("无法生成该映像的函数返回指令".into()),
        };
        let bytes = match self.architecture() {
            Architecture::X86_64 => {
                use iced_x86::code_asm::{CodeAssembler, eax, rbp, rsp};
                let mut code = CodeAssembler::new(64)?;
                let frame = self.format() == object::BinaryFormat::MachO;
                if frame {
                    code.push(rbp)?;
                    code.mov(rbp, rsp)?;
                }
                match value {
                    Some(0) => code.xor(eax, eax)?,
                    Some(value) => code.mov(eax, value)?,
                    None => {}
                }
                if frame {
                    code.pop(rbp)?;
                }
                code.ret()?;
                code.assemble(function.start)?
            }
            Architecture::Aarch64 => {
                use dynasmrt::{DynasmApi, VecAssembler, aarch64::Aarch64Relocation, dynasm};
                let mut code =
                    VecAssembler::<Aarch64Relocation>::new(usize::try_from(function.start)?);
                if let Some(value) = value {
                    dynasm!(code; .arch aarch64; mov w0, value);
                }
                dynasm!(code; .arch aarch64; ret);
                code.finalize()?
            }
            _ => unreachable!(),
        };
        self.replace_function(function, bytes, &unwind.to_le_bytes())
    }

    pub fn replace_function(
        &self,
        function: &Range<u64>,
        bytes: Vec<u8>,
        unwind: &[u8],
    ) -> Result<Vec<Edit>> {
        let size = usize::try_from(function.end - function.start)?;
        if bytes.len() > size {
            return Err(format!(
                "RVA {:#x} 的指令空间不足：需要 {} 字节，可用 {size} 字节",
                function.start - self.base(),
                bytes.len(),
            )
            .into());
        }
        let offset = self.offset(function.start)?;
        let mut edits = vec![Edit {
            range: offset..offset + bytes.len(),
            bytes,
        }];
        if self.format() == object::BinaryFormat::MachO {
            edits.push(
                self.compact_unwind(function.start)?
                    .edit(u32::from_le_bytes(unwind.try_into()?))?,
            );
            return Ok(edits);
        }
        let address = self.unwind_info(function.start)?;
        if self.data(address, unwind.len())? != unwind {
            let header = self.data(address, 4)?;
            let size = (4 + usize::from(header[2]) * 2).next_multiple_of(4);
            let rva = u32::try_from(address - self.base())?;
            if self.unwind()?.shared.binary_search(&rva).is_ok() || unwind.len() > size {
                return Err("原函数的展开信息无法原位改写".into());
            }
            let offset = self.offset(address)?;
            let mut bytes = unwind.to_vec();
            bytes.resize(size, 0);
            edits.push(Edit {
                range: offset..offset + size,
                bytes,
            });
        }
        Ok(edits)
    }

    fn compact_unwind(&self, address: u64) -> Result<CompactUnwind> {
        use object::{U16, U32, read::ReadRef};

        let section = self
            .file
            .section_by_name("__unwind_info")
            .ok_or("找不到函数展开表")?;
        let data = section.data()?;
        let header = data
            .read_at::<[U32<LE>; 7]>(0)
            .map_err(|()| "无法读取函数展开表")?;
        if header[0].get(LE) != 1 {
            return Err("无法识别函数展开表".into());
        }
        let common = data
            .read_slice_at::<U32<LE>>(u64::from(header[1].get(LE)), header[2].get(LE) as usize)
            .map_err(|()| "无法读取共享展开编码")?;
        let indexes = data
            .read_slice_at::<[U32<LE>; 3]>(u64::from(header[5].get(LE)), header[6].get(LE) as usize)
            .map_err(|()| "无法读取展开索引")?;
        let rva = u32::try_from(address - self.base())?;
        let index = indexes
            .partition_point(|entry| entry[0].get(LE) <= rva)
            .checked_sub(1)
            .ok_or("找不到函数展开索引")?;
        let page = u64::from(indexes[index][1].get(LE));
        let kind = data
            .read_at::<U32<LE>>(page)
            .map_err(|()| "无法读取展开页")?
            .get(LE);
        let header = data
            .read_at::<[U16<LE>; 2]>(page + 4)
            .map_err(|()| "无法读取展开页索引")?;
        let start = page + u64::from(header[0].get(LE));
        let count = usize::from(header[1].get(LE));
        let (position, encoding, compressed) = match kind {
            2 => {
                let entries = data
                    .read_slice_at::<[U32<LE>; 2]>(start, count)
                    .map_err(|()| "无法读取函数展开记录")?;
                let index = entries
                    .iter()
                    .position(|entry| entry[0].get(LE) == rva)
                    .ok_or("找不到函数展开记录")?;
                (
                    start + index as u64 * 8 + 4,
                    entries[index][1].get(LE),
                    None,
                )
            }
            3 => {
                let entries = data
                    .read_slice_at::<U32<LE>>(start, count)
                    .map_err(|()| "无法读取函数展开记录")?;
                let base = indexes[index][0].get(LE);
                let index = entries
                    .iter()
                    .position(|entry| {
                        u64::from(base) + u64::from(entry.get(LE) & 0x00ff_ffff) == u64::from(rva)
                    })
                    .ok_or("找不到函数展开记录")?;
                let header = data
                    .read_at::<[U16<LE>; 2]>(page + 8)
                    .map_err(|()| "无法读取展开编码索引")?;
                let local = data
                    .read_slice_at::<U32<LE>>(
                        page + u64::from(header[0].get(LE)),
                        usize::from(header[1].get(LE)),
                    )
                    .map_err(|()| "无法读取展开编码")?;
                let encodings: Vec<_> = common
                    .iter()
                    .chain(local)
                    .map(|value| value.get(LE))
                    .collect();
                let entry = entries[index].get(LE);
                let encoding = *encodings
                    .get((entry >> 24) as usize)
                    .ok_or("函数展开编码索引无效")?;
                (start + index as u64 * 4, encoding, Some((entry, encodings)))
            }
            _ => return Err("无法识别函数展开页".into()),
        };
        let offset = self.offset(section.address() + position)?;
        Ok(CompactUnwind {
            offset,
            encoding,
            compressed,
        })
    }

    pub fn exception_sites(&self, address: u64) -> Result<Vec<ExceptionSite>> {
        use object::{
            U32,
            read::{Bytes, ReadRef},
        };

        let section = self
            .file
            .section_by_name("__unwind_info")
            .ok_or("找不到函数展开表")?;
        let data = section.data()?;
        let header = data
            .read_at::<[U32<LE>; 7]>(0)
            .map_err(|()| "无法读取函数展开表")?;
        let indexes = data
            .read_slice_at::<[U32<LE>; 3]>(u64::from(header[5].get(LE)), header[6].get(LE) as usize)
            .map_err(|()| "无法读取展开索引")?;
        let rva = u32::try_from(address - self.base())?;
        let pair = indexes
            .windows(2)
            .find(|pair| pair[0][0].get(LE) <= rva && rva < pair[1][0].get(LE))
            .ok_or("找不到函数展开索引")?;
        let start = pair[0][2].get(LE);
        let size = pair[1][2]
            .get(LE)
            .checked_sub(start)
            .ok_or("异常索引范围无效")?;
        let entries = data
            .read_slice_at::<[U32<LE>; 2]>(u64::from(start), size as usize / 8)
            .map_err(|()| "无法读取异常索引")?;
        let Some(entry) = entries.iter().find(|entry| entry[0].get(LE) == rva) else {
            return Ok(Vec::new());
        };
        let table = self.base() + u64::from(entry[1].get(LE));
        let data = self
            .sections()?
            .into_iter()
            .find_map(|(address, data)| {
                let offset = usize::try_from(table.checked_sub(address)?).ok()?;
                data.get(offset..).filter(|data| !data.is_empty())
            })
            .ok_or("找不到异常表数据")?;
        let mut bytes = Bytes(data);
        if *bytes.read::<u8>().map_err(|()| "无法读取异常表起点编码")? != 0xff {
            return Err("无法识别异常表起点编码".into());
        }
        if *bytes.read::<u8>().map_err(|()| "无法读取异常类型编码")? != 0xff {
            bytes
                .read_uleb128()
                .map_err(|()| "无法读取异常类型表位置")?;
        }
        if *bytes.read::<u8>().map_err(|()| "无法读取异常调用编码")? != 1 {
            return Err("无法识别异常调用编码".into());
        }
        let size = usize::try_from(
            bytes
                .read_uleb128()
                .map_err(|()| "无法读取异常调用表长度")?,
        )?;
        let offset = self.offset(table)? + data.len() - bytes.len();
        let mut bytes = bytes
            .read_bytes(size)
            .map_err(|()| "异常调用表超出数据范围")?;
        let mut sites = Vec::new();
        while !bytes.is_empty() {
            let start = offset + size - bytes.len();
            let mut fields = [0; 4];
            for field in &mut fields {
                *field = bytes.read_uleb128().map_err(|()| "无法读取异常调用记录")?;
            }
            let begin = address.checked_add(fields[0]).ok_or("异常调用地址溢出")?;
            let end = begin.checked_add(fields[1]).ok_or("异常调用范围溢出")?;
            let landing = if fields[2] == 0 {
                0
            } else {
                address.checked_add(fields[2]).ok_or("异常清理地址溢出")?
            };
            sites.push(ExceptionSite {
                range: begin..end,
                landing,
                action: fields[3],
                record: start..offset + size - bytes.len(),
            });
        }
        Ok(sites)
    }

    fn exception_info(&self, address: u64) -> Result<Option<&'a [u8]>> {
        let unwind = self.unwind_info(address)?;
        let header = self.data(unwind, 4)?;
        let flags = header[0] >> 3;
        if flags & 4 != 0 {
            return Err("函数使用了链式展开信息".into());
        }
        if flags & 3 == 0 {
            return Ok(None);
        }
        let offset = (4 + usize::from(header[2]) * 2).next_multiple_of(4);
        let info = self.base()
            + u64::from(u32::from_le_bytes(
                self.data(unwind + offset as u64 + 4, 4)?.try_into()?,
            ));
        let header = self.data(info, 40)?;
        if u32::from_le_bytes(header[..4].try_into()?) & 0x1fff_ffff != 0x1993_0522 {
            return Err("无法识别函数的 C++ 异常状态信息".into());
        }
        Ok(Some(header))
    }

    pub fn exception_actions(&self, address: u64) -> Result<impl Iterator<Item = (i32, u32)> + 'a> {
        let mut entries: &[[u8; 8]] = &[];
        if let Some(info) = self.exception_info(address)? {
            let count = u32::from_le_bytes(info[4..8].try_into()?) as usize;
            if count != 0 {
                let table = self.base() + u64::from(u32::from_le_bytes(info[8..12].try_into()?));
                entries = self
                    .data(table, count.checked_mul(8).ok_or("清理表长度溢出")?)?
                    .as_chunks()
                    .0;
            }
        }
        Ok(entries.iter().map(|entry| {
            (
                i32::from_le_bytes(entry[..4].try_into().expect("unwind state")),
                u32::from_le_bytes(entry[4..].try_into().expect("cleanup RVA")),
            )
        }))
    }

    pub fn exception_states(&self, address: u64) -> Result<Vec<ExceptionState>> {
        let Some(header) = self.exception_info(address)? else {
            return Ok(Vec::new());
        };
        let count = u32::from_le_bytes(header[20..24].try_into()?) as usize;
        if count == 0 {
            return Ok(Vec::new());
        }
        let table = self.base() + u64::from(u32::from_le_bytes(header[24..28].try_into()?));
        let offset = self.offset(table)?;
        self.data(table, count.checked_mul(8).ok_or("异常状态表长度溢出")?)?
            .as_chunks::<8>()
            .0
            .iter()
            .enumerate()
            .map(|(index, entry)| {
                Ok(ExceptionState {
                    instruction: self.base()
                        + u64::from(u32::from_le_bytes(entry[..4].try_into()?)),
                    offset: offset + index * 8,
                    state: i32::from_le_bytes(entry[4..].try_into()?),
                })
            })
            .collect()
    }

    pub fn reencode(
        &self,
        function: &Range<u64>,
        instructions: &[Instruction],
    ) -> Result<Vec<Edit>> {
        let result = BlockEncoder::encode(
            64,
            InstructionBlock::new(instructions, function.start),
            BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS,
        )?;
        let bytes = result.code_buffer;
        let length = usize::try_from(function.end - function.start)?;
        if bytes.len() > length {
            return Err(format!(
                "RVA {:#x} 的指令空间不足：需要 {} 字节，可用 {length} 字节",
                function.start - self.base(),
                bytes.len(),
            )
            .into());
        }
        let prologue = self.prologue(function)?;
        if bytes.get(..prologue) != Some(self.data(function.start, prologue)?) {
            return Err("重排后的函数序言与展开信息不符".into());
        }
        let mut locations = BTreeMap::new();
        for (instruction, offset) in instructions.iter().zip(result.new_instruction_offsets) {
            if offset == u32::MAX {
                return Err("指令展开后无法对应原异常状态".into());
            }
            if locations
                .insert(instruction.ip(), function.start + u64::from(offset))
                .is_some()
            {
                return Err("待重排指令的位置重复".into());
            }
        }
        locations.insert(function.end, function.start + bytes.len() as u64);
        let offset = self.offset(function.start)?;
        let mut edits = vec![Edit {
            range: offset..offset + bytes.len(),
            bytes,
        }];
        match self.format() {
            object::BinaryFormat::Pe => {
                for state in self.exception_states(function.start)? {
                    if !function.contains(&state.instruction) && state.instruction != function.end {
                        continue;
                    }
                    let address = *locations
                        .get(&state.instruction)
                        .ok_or("找不到异常状态对应的指令")?;
                    if address != state.instruction {
                        edits.push(Edit {
                            range: state.offset..state.offset + 4,
                            bytes: u32::try_from(address - self.base())?.to_le_bytes().to_vec(),
                        });
                    }
                }
            }
            object::BinaryFormat::MachO => {
                for site in self.exception_sites(function.start)? {
                    let start = *locations
                        .get(&site.range.start)
                        .ok_or("找不到异常调用范围起点")?;
                    let end = *locations
                        .get(&site.range.end)
                        .ok_or("找不到异常调用范围终点")?;
                    let landing = if site.landing == 0 {
                        0
                    } else {
                        *locations.get(&site.landing).ok_or("找不到异常清理入口")?
                    };
                    if (start..end) != site.range || landing != site.landing {
                        edits.push(site.edit(function.start, start..end, landing)?);
                    }
                }
            }
            _ => return Err("无法重排该映像的异常信息".into()),
        }
        Ok(edits)
    }

    pub fn find(&self, name: &str, value: &[u8], progress: &Progress) -> Result<Vec<u64>> {
        Ok(self
            .find_many([(name, value)], progress)?
            .remove(name)
            .expect("search result"))
    }

    pub fn find_many<'b, T: AsRef<[u8]>>(
        &self,
        values: impl IntoIterator<Item = (&'b str, T)>,
        progress: &Progress,
    ) -> Result<Symbols> {
        let queries: Vec<_> = values
            .into_iter()
            .map(|(name, bytes)| Query {
                name,
                bytes,
                section: None,
            })
            .collect();
        let hits = self.search(&queries, "查找字符串", progress)?;
        Ok(queries
            .into_iter()
            .zip(hits)
            .map(|(q, hits)| (q.name.to_owned(), hits))
            .collect())
    }

    fn search<T: AsRef<[u8]>>(
        &self,
        values: &[Query<'_, T>],
        title: &str,
        progress: &Progress,
    ) -> Result<Vec<Vec<u64>>> {
        let Some(first) = values.first() else {
            return Ok(Vec::new());
        };
        enum Finder {
            Packed(aho_corasick::packed::Searcher),
            Automaton(aho_corasick::AhoCorasick),
        }
        let mut batches = BTreeMap::new();
        for scope in values.iter().map(|q| q.section).collect::<BTreeSet<_>>() {
            let indices: Vec<_> = (0..values.len())
                .filter(|&i| values[i].section.is_none() || values[i].section == scope)
                .collect();
            let patterns = || indices.iter().map(|&i| values[i].bytes.as_ref());
            let overlap = patterns()
                .map(<[u8]>::len)
                .max()
                .unwrap_or_default()
                .saturating_sub(1);
            // Pattern-based filtering suits binary data with frequent NULs.
            let packed = (indices.len() > 1)
                .then(|| aho_corasick::packed::Searcher::new(patterns()))
                .flatten();
            let finder = match packed {
                Some(finder) => Finder::Packed(finder),
                None => Finder::Automaton(
                    aho_corasick::AhoCorasick::builder()
                        .match_kind(aho_corasick::MatchKind::LeftmostFirst)
                        .build(patterns())?,
                ),
            };
            batches.insert(scope, (indices, overlap, finder));
        }
        let step = progress.activity(title);
        let target = first.name.trim_end_matches('\0');
        step.detail(target.to_owned());
        let mut current = 0;
        let mut addresses = vec![Vec::new(); values.len()];
        let mut next = vec![0; values.len()];
        for (address, data) in self.sections()? {
            let Some((indices, overlap, finder)) =
                batches.get(&Some(address)).or_else(|| batches.get(&None))
            else {
                continue;
            };
            if !indices.contains(&current) {
                current = indices[0];
            }
            next.fill(0);
            for start in (0..=data.len()).step_by(1024 * 1024) {
                progress.check()?;
                let end = (start + 1024 * 1024).min(data.len());
                let limit = end.saturating_add(*overlap).min(data.len());
                if step.sample() {
                    step.detail(format!(
                        "{}；{} 处匹配\n搜索 RVA {:#x}",
                        values[current].name.trim_end_matches('\0'),
                        addresses[current].len(),
                        address + start as u64 - self.base()
                    ));
                }
                let found = addresses.iter().map(Vec::len).collect::<Vec<_>>();
                let mut cursor = start;
                while cursor <= limit {
                    let found = match finder {
                        Finder::Packed(finder) => finder.find(&data[cursor..limit]),
                        Finder::Automaton(finder) => finder.find(&data[cursor..limit]),
                    };
                    let Some(found) = found else {
                        break;
                    };
                    let offset = cursor + found.start();
                    if offset >= end && end != data.len() {
                        break;
                    }
                    for &index in indices {
                        let value = values[index].bytes.as_ref();
                        if offset < next[index] || !data[offset..limit].starts_with(value) {
                            continue;
                        }
                        addresses[index].push(address + offset as u64);
                        next[index] = offset + value.len().max(1);
                        current = index;
                    }
                    cursor = offset + 1;
                }
                for &index in indices {
                    for found in &addresses[index][found[index]..] {
                        step.record(format!(
                            "{} → RVA {:#x}",
                            values[index].name.trim_end_matches('\0'),
                            found - self.base()
                        ));
                    }
                }
            }
        }
        let count = addresses.iter().map(Vec::len).sum::<usize>();
        let summary = if values.len() > 1 {
            format!("{} 个目标；{count} 处匹配", values.len())
        } else if count == 0 {
            format!("{target}：未找到")
        } else {
            format!("{target}：{count} 处匹配")
        };
        for (query, hits) in values.iter().zip(&addresses) {
            if values.len() > 1 && hits.len() != 1 {
                let target = query.name.trim_end_matches('\0');
                step.record(if hits.is_empty() {
                    format!("{target}：未找到")
                } else {
                    format!("{target}：{} 处匹配", hits.len())
                });
            }
        }
        step.finish(summary);
        Ok(addresses)
    }

    pub fn references(
        &self,
        name: &str,
        symbols: Symbols,
        progress: &Progress,
        mut visit: impl FnMut(&References, &Range<u64>, &BTreeSet<String>) -> Result<()>,
    ) -> Result<References> {
        let mut exports = BTreeMap::new();
        for export in self.file.exports()? {
            let export = export?;
            if let (NameOrOrdinal::Name(name), ExportTarget::Address { address }) =
                (export.name(), export.target())
            {
                exports.insert(address, String::from_utf8_lossy(name).into_owned());
            }
        }
        let mut references = References {
            names: FxHashMap::default(),
            named: BTreeMap::new(),
            functions: self.functions()?,
            targets: FxHashMap::default(),
            entries: Vec::new(),
            count: 0,
            data: Vec::new(),
        };
        for (name, addresses) in symbols {
            references.named.entry(name.clone()).or_default();
            for address in addresses {
                references.bind(&name, address);
            }
        }
        let queries = self.queries.borrow().clone();
        let matcher = xlog::Matcher::new(&queries);
        let mut seen = FxHashSet::default();
        let mut sections = self.sections()?;
        sections.retain(|(_, bytes)| !bytes.is_empty());
        sections.sort_by_key(|(address, _)| *address);
        let step = progress.start("分析代码引用", references.functions.len() as u64, "函数");
        step.detail(name);
        let functions = references.functions.clone();
        let mut index = 0;
        let mut changed = BTreeSet::new();
        let mut resolved = Symbols::new();
        scan::run(
            self.memory(),
            &functions,
            &queries,
            progress,
            &step,
            |event| {
                let function = &functions[index];
                let found = match event {
                    scan::Event::Reference(address, length, target, data) => {
                        let discovered = references.insert(target, index, &mut changed);
                        if data && !queries.is_empty() && seen.insert(target) {
                            for (name, addresses) in matcher.resolve(&sections, target) {
                                resolved.entry(name).or_default().extend(addresses);
                            }
                        }
                        if step.sample() || discovered {
                            let symbol = references
                                .names
                                .get(&target)
                                .and_then(|names| names.first());
                            let bytes = self.data(address, length)?;
                            let label = exports.get(&function.start).or(symbol);
                            let mut detail = name.to_owned();
                            if let Some(symbol) = label {
                                detail.push_str(&format!("；{}", symbol.trim_end_matches('\0')));
                            }
                            detail.push_str(&format!(
                                "；RVA 0x{:08X}；{} → {}",
                                address - self.base(),
                                bytes
                                    .iter()
                                    .map(|byte| format!("{byte:02X}"))
                                    .collect::<Vec<_>>()
                                    .join(" "),
                                self.assembly(bytes, address),
                            ));
                            if let Some(symbol) = symbol.or_else(|| exports.get(&target)) {
                                if Some(symbol) != label {
                                    detail
                                        .push_str(&format!("；{}", symbol.trim_end_matches('\0')));
                                }
                            } else if let Some(value) = self.string(target) {
                                detail.push_str(&format!("；{value:?}"));
                            }
                            step.detail(detail);
                        }
                        return Ok(());
                    }
                    scan::Event::End(found) => found,
                };
                for (value, addresses) in found {
                    let name = String::from_utf8(value)?;
                    resolved.entry(name).or_default().extend(addresses);
                }
                let mut pending = BTreeMap::new();
                if !changed.is_empty() {
                    pending.insert(
                        function.start,
                        (function.clone(), std::mem::take(&mut changed)),
                    );
                }
                for (name, addresses) in std::mem::take(&mut resolved) {
                    for address in addresses {
                        for caller in references.bind(&name, address) {
                            pending
                                .entry(caller.start)
                                .or_insert_with(|| (caller, BTreeSet::new()))
                                .1
                                .insert(name.clone());
                        }
                    }
                }
                index += 1;
                step.set(index as u64);
                for (function, changed) in pending.into_values() {
                    progress.check()?;
                    visit(&references, &function, &changed)?;
                }
                Ok(())
            },
        )?;
        step.finish(format!(
            "{name}；{} 函数；{} 目标；{} 引用",
            references.functions.len(),
            references.targets.len(),
            references.count,
        ));
        Ok(references)
    }

    fn string(&self, address: u64) -> Option<&str> {
        for section in self.file.sections() {
            let Some(offset) = address.checked_sub(section.address()) else {
                continue;
            };
            let Some(data) = section.data().ok()?.get(offset as usize..) else {
                continue;
            };
            let text = CStr::from_bytes_until_nul(data).ok()?.to_str().ok()?;
            if text.chars().count() > 1 && text.chars().all(|character| !character.is_control()) {
                return Some(text);
            }
        }
        None
    }

    fn unwind(&self) -> Result<&UnwindDirectory<'a>> {
        self.unwind
            .get_or_init(|| self.read_unwind().map_err(|error| error.to_string()))
            .as_ref()
            .map_err(|error| error.clone().into())
    }

    fn read_unwind(&self) -> Result<UnwindDirectory<'a>> {
        let object::File::Pe64(file) = &self.file else {
            return Err("该映像不使用 PE 异常展开目录".into());
        };
        if self.architecture() != Architecture::X86_64 {
            return Err("无法读取该架构的 PE 异常展开目录".into());
        }
        let directory = file
            .data_directory(pe::IMAGE_DIRECTORY_ENTRY_EXCEPTION)
            .ok_or("找不到异常展开目录")?;
        let entries = self
            .data(
                self.base() + u64::from(directory.virtual_address.get(LE)),
                directory.size.get(LE) as usize,
            )?
            .as_chunks::<12>()
            .0;
        let mut increasing = Vec::with_capacity(entries.len());
        let mut other = FxHashMap::default();
        for entry in entries {
            let rva = u32::from_le_bytes(entry[8..].try_into().expect("unwind RVA"));
            if increasing.last().is_none_or(|&last| last < rva) {
                increasing.push(rva);
            } else {
                other
                    .entry(rva)
                    .and_modify(|many| *many = true)
                    .or_insert(false);
            }
        }
        // Each address occurs at most once in the increasing sequence.
        let mut shared: Vec<_> = other
            .into_iter()
            .filter_map(|(rva, many)| {
                (many || increasing.binary_search(&rva).is_ok()).then_some(rva)
            })
            .collect();
        shared.sort_unstable();
        Ok(UnwindDirectory { entries, shared })
    }

    pub fn function(&self, address: u64) -> Result<Option<Range<u64>>> {
        let functions = self.functions()?;
        let index = functions.partition_point(|function| function.start <= address);
        Ok(index
            .checked_sub(1)
            .and_then(|index| functions.get(index))
            .filter(|function| function.contains(&address))
            .cloned())
    }

    fn functions(&self) -> Result<Arc<[Range<u64>]>> {
        self.functions
            .get_or_init(|| {
                self.read_functions()
                    .map(Arc::from)
                    .map_err(|error| error.to_string())
            })
            .as_ref()
            .cloned()
            .map_err(|error| error.clone().into())
    }

    fn read_functions(&self) -> Result<Vec<Range<u64>>> {
        if let object::File::MachO64(file) = &self.file {
            let mut commands = file.macho_load_commands()?;
            while let Some(command) = commands.next()? {
                if command.cmd() != macho::LC_FUNCTION_STARTS {
                    continue;
                }
                let command = command.data::<macho::LinkeditDataCommand<object::Endianness>>()?;
                let starts = command
                    .function_starts(file.endian(), file.data(), self.base())?
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                let sections = file
                    .sections()
                    .filter(|section| section.kind() == SectionKind::Text)
                    .map(|section| {
                        Ok(section.address()
                            ..section
                                .address()
                                .checked_add(section.size())
                                .ok_or("代码节地址溢出")?)
                    })
                    .collect::<Result<Vec<_>>>()?;
                return starts
                    .iter()
                    .enumerate()
                    .map(|(index, &start)| {
                        let section = sections
                            .iter()
                            .find(|section| section.contains(&start))
                            .ok_or("函数起点不在代码节中")?;
                        let end = starts.get(index + 1).copied().unwrap_or(section.end);
                        Ok(start..end.min(section.end))
                    })
                    .collect();
            }
            return Err("找不到 Mach-O 函数起点表".into());
        }
        let mut functions = Vec::new();
        for entry in self.unwind()?.entries {
            let start = u32::from_le_bytes(entry[..4].try_into()?) as u64;
            let end = u32::from_le_bytes(entry[4..8].try_into()?) as u64;
            if start < end {
                functions.push(self.base() + start..self.base() + end);
            }
        }
        Ok(functions)
    }
}
