use std::{collections::BTreeMap, ops::Range};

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
                use crate::image::x64::decoder;
                use niceasm::x86::{Code, Instruction, Register};
                for mut op in decoder(image, function)?.records().flatten() {
                    let inst = op.instruction();
                    match (macos, inst.code(), inst.immediate(1)) {
                        (true, Code::MOV_GPR32_IMM32, Some(mode @ (0o444 | 0o555)))
                            if inst.register(0) == Some(Register::EDX) =>
                        {
                            op.edit(|inst| inst.set_operand(1, (mode | 0o200).into()))?;
                        }
                        (false, Code::OR_RM32_IMMB, Some(1)) => {
                            let dst = inst.operand(0).ok_or("找不到文件属性掩码")?;
                            op.edit(|inst| {
                                *inst =
                                    Instruction::new(Code::AND_RM32_IMMB, &[dst, (!1u32).into()])?;
                                Ok(())
                            })?;
                        }
                        _ => continue,
                    }
                    patches.push((op.ip(), op.bytes().to_vec()));
                }
            }
            object::Architecture::Aarch64 if macos => {
                use crate::image::arm64::{Op, decoder};
                use niceasm::aarch64::Register;
                for mut op in decoder(image, function)?.records().flatten() {
                    let Some((Register::W2, mode @ (0o444 | 0o555))) = op.movz() else {
                        continue;
                    };
                    op.edit(|inst| inst.set_operand(1, (mode | 0o200).into()))?;
                    patches.push((op.ip(), op.word().to_le_bytes().to_vec()));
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
