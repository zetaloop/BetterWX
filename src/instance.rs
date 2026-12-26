use std::{collections::BTreeMap, ops::Range};

use niceasm::x86::{Bitness::Bits64, Mnemonic, Register, assemble};

use crate::{
    Result,
    feature::{Analysis, Edit, Mode, Target},
    image::{Image, References, Symbols, assembly, functions, locate, x64},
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
        let body: Vec<_> = x64::decoder(image, function)?.records().flatten().collect();
        let copies = body
            .iter()
            .filter_map(|op| {
                let inst = op.instruction();
                let dest = inst.register(0)?;
                (inst.mnemonic() == Mnemonic::MOV
                    && inst.register(1) == Some(Register::EAX)
                    && body.iter().any(|result| {
                        let inst = result.instruction();
                        inst.mnemonic() == Mnemonic::MOV
                            && inst.register(0) == Some(Register::EAX)
                            && inst.register(1) == Some(dest)
                    }))
                .then_some((op, dest))
            })
            .collect::<Vec<_>>();
        let [(copy, dest)] = copies[..] else {
            return Err("无法唯一定位原生多进程判断结果".into());
        };
        let step = progress.activity("准备补丁");
        let code = assemble(Bits64, Mnemonic::XOR, &[dest.into(); 2], copy.ip())?;
        let bytes = code.bytes().to_vec();
        if bytes.len() != copy.bytes().len() {
            return Err("无法原位替换原生多进程判断结果".into());
        }
        let offset = image.offset(copy.ip())?;
        step.finish(format!(
            "RVA 0x{:08X}；{} → {}",
            copy.ip() - image.base(),
            assembly(copy.bytes(), copy.ip()),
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
