use std::{mem::offset_of, ops::Range, sync::Arc};

use object::read::{
    ReadRef,
    macho::{FatArch, MachHeader, MachOFatFile32, MachOFatFile64, Segment},
};
use object::{Endianness, FileKind, macho};

use crate::{Result, data::Data};

type Header = macho::MachHeader64<Endianness>;
type Segment64 = macho::SegmentCommand64<Endianness>;

pub struct Layout {
    len: usize,
    slices: Vec<Slice>,
}

struct Slice {
    cpu: (macho::CpuType, macho::CpuSubtype),
    range: Range<usize>,
    header: usize,
    end: usize,
    commands: Vec<Command>,
}

struct Command {
    kind: macho::LoadCommandType,
    range: Range<usize>,
    linkedit: bool,
}

impl Layout {
    pub fn read<'a>(data: impl ReadRef<'a>) -> Result<Self> {
        let len = data.len().map_err(|()| "无法读取文件长度")?;
        let entries: Vec<_> = match FileKind::parse(data)? {
            FileKind::MachOFat32 => MachOFatFile32::parse(data)?
                .arches()
                .iter()
                .map(|arch| {
                    let (offset, size) = arch.file_range();
                    (offset, size, Some((arch.cputype(), arch.cpusubtype())))
                })
                .collect(),
            FileKind::MachOFat64 => MachOFatFile64::parse(data)?
                .arches()
                .iter()
                .map(|arch| {
                    let (offset, size) = arch.file_range();
                    (offset, size, Some((arch.cputype(), arch.cpusubtype())))
                })
                .collect(),
            FileKind::MachO64 => vec![(0, len, None)],
            _ => return Err("需要 Mach-O 文件".into()),
        };
        let mut slices = Vec::new();
        for (offset, size, cpu) in entries {
            let end = offset
                .checked_add(size)
                .filter(|end| *end <= len)
                .ok_or("映像范围超出文件")?;
            let header = Header::parse(data, offset)?;
            let endian = header.endian()?;
            let header_end = size_of::<Header>() + header.sizeofcmds(endian) as usize;
            if header_end as u64 > size {
                return Err("加载命令超出映像范围".into());
            }
            let mut slice = Slice {
                cpu: cpu.unwrap_or((header.cputype(endian), header.cpusubtype(endian))),
                range: usize::try_from(offset)?..usize::try_from(end)?,
                header: header_end,
                end: usize::try_from(size)?,
                commands: Vec::new(),
            };
            let mut commands = header.load_commands(endian, data, offset)?;
            while let Some(command) = commands.next()? {
                let start = usize::try_from(command.offset())?;
                let mut linkedit = false;
                if command.cmd() == macho::LC_CODE_SIGNATURE {
                    let signature = command.data::<macho::LinkeditDataCommand<Endianness>>()?;
                    let start = signature.dataoff.get(endian) as usize;
                    let end = start
                        .checked_add(signature.datasize.get(endian) as usize)
                        .ok_or("签名范围溢出")?;
                    if start < slice.header || end > slice.range.len() {
                        return Err("签名范围超出映像".into());
                    }
                    slice.end = slice.end.min(start);
                } else if let Some((segment, _)) = command.segment_64()? {
                    linkedit = segment.name() == b"__LINKEDIT";
                }
                slice.commands.push(Command {
                    kind: command.cmd(),
                    range: start..start + command.cmdsize() as usize,
                    linkedit,
                });
            }
            slices.push(slice);
        }
        if slices.is_empty() {
            return Err("文件没有可分析的映像".into());
        }
        slices.sort_by_key(|slice| slice.range.start);
        Ok(Self {
            len: usize::try_from(len)?,
            slices,
        })
    }

    pub fn map(&self, original: &Self, range: Range<usize>) -> Option<Range<usize>> {
        let source = self
            .slices
            .iter()
            .find(|slice| range.start >= slice.range.start && range.end <= slice.range.end)?;
        let target = original
            .slices
            .iter()
            .find(|slice| slice.cpu == source.cpu)?;
        let start = range.start - source.range.start;
        let end = range.end - source.range.start;
        (end <= target.range.len()).then_some(target.range.start + start..target.range.start + end)
    }

    pub fn project(
        &self,
        original_layout: &Self,
        current: &Data,
        original: &Arc<Vec<u8>>,
    ) -> Result<Data> {
        if current.len() != self.len || self.slices.len() != original_layout.slices.len() {
            return Err("文件长度或架构映像数量发生变化".into());
        }
        let mut output = Data::default();
        let mut position = 0;
        for expected in &original_layout.slices {
            let actual = self
                .slices
                .iter()
                .find(|slice| slice.cpu == expected.cpu)
                .ok_or("找不到对应的架构映像")?;
            if expected.range.start < position || actual.end != expected.end {
                return Err("签名以外的映像布局发生变化".into());
            }
            output.push(original.clone(), position..expected.range.start);
            let mut header = current
                .get(actual.range.start..actual.range.start + size_of::<Header>())
                .ok_or("文件头超出映像范围")?
                .into_owned();
            let counts = offset_of!(Header, ncmds)..offset_of!(Header, flags);
            header[counts.clone()].copy_from_slice(
                &original[expected.range.start + counts.start..expected.range.start + counts.end],
            );
            output.push(Arc::new(header), 0..size_of::<Header>());
            let mut commands = actual
                .commands
                .iter()
                .filter(|command| command.kind != macho::LC_CODE_SIGNATURE);
            for command in &expected.commands {
                let target = expected.range.start + command.range.start
                    ..expected.range.start + command.range.end;
                if command.kind == macho::LC_CODE_SIGNATURE {
                    output.push(original.clone(), target);
                    continue;
                }
                let source = commands.next().ok_or("加载命令数量发生变化")?;
                if source.kind != command.kind || source.range.len() != command.range.len() {
                    return Err("加载命令结构发生变化".into());
                }
                let range =
                    actual.range.start + source.range.start..actual.range.start + source.range.end;
                if command.linkedit && source.linkedit {
                    let mut bytes = current
                        .get(range)
                        .ok_or("加载命令超出映像范围")?
                        .into_owned();
                    for offset in [
                        offset_of!(Segment64, vmsize),
                        offset_of!(Segment64, filesize),
                    ] {
                        bytes[offset..offset + 8].copy_from_slice(
                            &original[target.start + offset..target.start + offset + 8],
                        );
                    }
                    output.push(Arc::new(bytes), 0..target.len());
                } else {
                    output.append(current, range);
                }
            }
            if commands.next().is_some() {
                return Err("加载命令数量发生变化".into());
            }
            let header_end = expected.header.max(actual.header);
            output.push(
                original.clone(),
                expected.range.start + expected.header..expected.range.start + header_end,
            );
            output.append(
                current,
                actual.range.start + header_end..actual.range.start + actual.end,
            );
            output.push(
                original.clone(),
                expected.range.start + expected.end..expected.range.end,
            );
            position = expected.range.end;
        }
        output.push(original.clone(), position..original.len());
        Ok(output)
    }
}
