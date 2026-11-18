use std::{collections::BTreeMap, ops::Range};

use iced_x86::{Code, Instruction, OpKind, Register, code_asm::CodeAssembler};

use crate::{
    Result,
    feature::{Analysis, Edit, Mode, Target},
    image::{Image, References, Symbols, assembly, functions, locate},
    progress::Progress,
    xlog,
};

const CHECK: &str = "kernel::multiprocess::IsMultiProcessSupported";
const LIMIT: &str = "kernel::multiprocess::CheckMultiProcessOverLimit";

pub const TARGET: Target = Target {
    file: None,
    find,
    scan,
};

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    if image.format() == object::BinaryFormat::MachO {
        return Ok(Symbols::new());
    }
    xlog::find(image, &[CHECK, LIMIT], progress)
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
        if self.symbols.is_empty() {
            return Ok(Vec::new());
        }
        if !functions(CHECK, &self.symbols, references).contains_key(&function.start)
            || !locate(&mut self.found, CHECK, function, image, progress)?
        {
            return Ok(Vec::new());
        }
        let body = image.instructions(function)?;
        let copies = body
            .iter()
            .filter(|instruction| {
                matches!(instruction.code(), Code::Mov_r32_rm32 | Code::Mov_rm32_r32)
                    && instruction.op0_kind() == OpKind::Register
                    && instruction.op1_kind() == OpKind::Register
                    && instruction.op1_register() == Register::EAX
                    && body.iter().any(|result| {
                        matches!(result.code(), Code::Mov_r32_rm32 | Code::Mov_rm32_r32)
                            && result.op0_register() == Register::EAX
                            && result.op1_kind() == OpKind::Register
                            && result.op1_register() == instruction.op0_register()
                    })
            })
            .collect::<Vec<_>>();
        let [copy] = copies[..] else {
            return Err("无法唯一定位原生多进程判断结果".into());
        };
        let step = progress.activity("准备补丁");
        let mut code = CodeAssembler::new(64)?;
        code.add_instruction(Instruction::with2(
            Code::Xor_rm32_r32,
            copy.op0_register(),
            copy.op0_register(),
        )?)?;
        let bytes = code.assemble(copy.ip())?;
        if bytes.len() != copy.len() {
            return Err("无法原位替换原生多进程判断结果".into());
        }
        let offset = image.offset(copy.ip())?;
        step.finish(format!(
            "RVA 0x{:08X}；{} → {}",
            copy.ip() - image.base(),
            assembly(image.data(copy.ip(), copy.len())?, copy.ip()),
            assembly(&bytes, copy.ip()),
        ));
        Ok(vec![Edit {
            range: offset..offset + bytes.len(),
            bytes,
        }])
    }

    fn finish(
        self: Box<Self>,
        _image: &Image<'_>,
        _references: &References,
        _progress: &Progress,
    ) -> Result<Vec<Mode>> {
        if self.symbols.is_empty() {
            return Ok(Vec::new());
        }
        if !self.found.contains_key(CHECK) {
            return Err("无法唯一定位原生多进程判断".into());
        }
        Ok(vec![Mode::enabled(Vec::new())])
    }
}
