use std::{collections::BTreeMap, ops::Range};

use iced_x86::{Code, Encoder, Register};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions, locate},
    progress::Progress,
    xlog,
};

const SET: &str = "kernel::fileutil::SetFileReadOnly";
const PREPARE: &str = "kernel::fileutil::PrepareWriteableFile";

pub const FEATURE: Feature = Feature {
    id: "writable",
    name: "不要只读保存",
    description: "不要以只读方式保存文件",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let [set, prepare] = xlog::names(image, [SET, PREPARE]);
    if image.format() == object::BinaryFormat::MachO {
        xlog::methods(image, &[set, prepare], progress)
    } else {
        xlog::find(image, &[set, prepare], progress)
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: BTreeMap::new(),
    })
}

impl Analysis for Scan {
    fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Edit>> {
        let [set, _] = xlog::names(image, [SET, PREPARE]);
        if !functions(set, &self.symbols, references).contains_key(&function.start)
            || !locate(&mut self.found, SET, function, image, progress)?
        {
            return Ok(Vec::new());
        }
        let macos = image.format() == object::BinaryFormat::MachO;
        let mut patches = Vec::new();
        match image.architecture() {
            object::Architecture::X86_64 => {
                for original in image
                    .instructions(function)?
                    .into_iter()
                    .filter(|instruction| {
                        if macos {
                            instruction.code() == Code::Mov_r32_imm32
                                && instruction.op0_register() == Register::EDX
                                && matches!(instruction.immediate32(), 0o444 | 0o555)
                        } else {
                            instruction.code() == Code::Or_rm32_imm8
                                && instruction.immediate8() == 1
                        }
                    })
                {
                    let mut mask = original;
                    if macos {
                        mask.set_immediate32(mask.immediate32() | 0o200);
                    } else {
                        mask.set_code(Code::And_rm32_imm8);
                        mask.set_immediate8(!mask.immediate8());
                    }
                    let mut encoder = Encoder::new(64);
                    encoder.encode(&mask, original.ip())?;
                    let bytes = encoder.take_buffer();
                    if bytes.len() != original.len() {
                        return Err("无法原位替换只读属性设置".into());
                    }
                    patches.push((original.ip(), bytes));
                }
            }
            object::Architecture::Aarch64 if macos => {
                use dynasmrt::{DynasmApi, VecAssembler, aarch64::Aarch64Relocation, dynasm};
                use exarmo_aarch64::Instruction;
                let body = image.data(function.start, (function.end - function.start) as usize)?;
                for (index, bytes) in body.as_chunks::<4>().0.iter().enumerate() {
                    let Ok(Instruction::MovMovz32Movewide { Wd, imm }) =
                        exarmo_aarch64::decode_word(u32::from_le_bytes(*bytes))
                    else {
                        continue;
                    };
                    if Wd.num() != 2 || !matches!(imm, 0o444 | 0o555) {
                        continue;
                    }
                    let address = function.start + index as u64 * 4;
                    let mut code =
                        VecAssembler::<Aarch64Relocation>::new(usize::try_from(address)?);
                    dynasm!(code; .arch aarch64; mov w2, imm | 0o200);
                    patches.push((address, code.finalize()?));
                }
            }
            _ => return Err("无法分析该架构的文件权限".into()),
        }
        if patches.len() != if macos { 2 } else { 1 } {
            return Err("无法唯一定位只读属性设置".into());
        }
        let step = progress.activity("准备文件属性补丁");
        let mut details = Vec::new();
        let mut edits = Vec::new();
        for (address, bytes) in patches {
            details.push(format!(
                "RVA 0x{:08X}；{} → {}",
                address - image.base(),
                image.assembly(image.data(address, bytes.len())?, address),
                image.assembly(&bytes, address),
            ));
            let offset = image.offset(address)?;
            edits.push(Edit {
                range: offset..offset + bytes.len(),
                bytes,
            });
        }
        step.finish(details.join("\n"));
        Ok(edits)
    }

    fn finish(
        self: Box<Self>,
        _image: &Image<'_>,
        _references: &References,
        _progress: &Progress,
    ) -> Result<Vec<Mode>> {
        if !self.found.contains_key(SET) {
            return Err("无法唯一定位文件只读设置函数".into());
        }
        Ok(vec![Mode::enabled(Vec::new())])
    }
}
