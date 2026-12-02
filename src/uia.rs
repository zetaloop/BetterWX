use std::{collections::BTreeSet, ops::Range};

use iced_x86::{Code, Decoder, DecoderOptions, Register};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, assembly},
    progress::Progress,
};

const KEY: &str = "accessibility_enable_scheme\0";

pub const FEATURE: Feature = Feature {
    id: "uia",
    name: "无障碍读取控件",
    description: "启用无障碍屏幕阅读器读取控件",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    if image.format() == object::BinaryFormat::MachO {
        let mut symbols = crate::xlog::methods(
            image,
            &["UpdateAccessibleEnable", "accessible_util.cc"],
            progress,
        )?;
        symbols.remove("accessible_util.cc");
        return Ok(symbols);
    }
    let keys = image.find(KEY, KEY.as_bytes(), progress)?;
    if keys.is_empty() {
        return Err("找不到无障碍配置键".into());
    }
    Ok(Symbols::from([(KEY.to_owned(), keys)]))
}

struct Scan {
    calls: BTreeSet<u64>,
    setters: BTreeSet<(u64, u64)>,
    emitted: bool,
}

fn scan(_symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        calls: BTreeSet::new(),
        setters: BTreeSet::new(),
        emitted: false,
    })
}

fn setter(image: &Image<'_>, target: u64) -> Result<Option<u64>> {
    if image.architecture() == object::Architecture::Aarch64 {
        use crate::image::arm64::instructions;
        use exarmo_aarch64::{Mnemonic, Operand};
        let ops = instructions(image, &(target..target + 12))?;
        let [page, store, ret] = ops.as_slice() else {
            return Ok(None);
        };
        if page.mnemonic() == Mnemonic::Adrp
            && store.mnemonic() == Mnemonic::Strb
            && store.register(0).is_some_and(|r| r.num() == 0)
            && ret.word == 0xd65f03c0
            && let Some(mem) = store.memory()
            && page.register(0).is_some_and(|r| r.num() == mem.base)
            && let Some(Operand::Label { offset, pc }) = page.instruction.operands().get(1)
        {
            return Ok(pc
                .target(page.address, *offset, 64)
                .checked_add_signed(mem.offset));
        }
        return Ok(None);
    }
    let bytes = image.data(target, 16)?;
    let mut decoder = Decoder::with_ip(64, bytes, target, DecoderOptions::NONE);
    let mut store = decoder.decode();
    let mac = image.format() == object::BinaryFormat::MachO;
    let framed = mac && store.code() == Code::Push_r64 && store.op0_register() == Register::RBP;
    if framed {
        let frame = decoder.decode();
        if frame.op0_register() != Register::RBP
            || frame.op1_register() != Register::RSP
            || frame.mnemonic() != iced_x86::Mnemonic::Mov
        {
            return Ok(None);
        }
        store = decoder.decode();
    }
    if framed {
        let pop = decoder.decode();
        if pop.code() != Code::Pop_r64 || pop.op0_register() != Register::RBP {
            return Ok(None);
        }
    }
    Ok((store.code() == Code::Mov_rm8_r8
        && store.op1_register() == if mac { Register::DIL } else { Register::CL }
        && store.is_ip_rel_memory_operand()
        && decoder.decode().code() == Code::Retnq)
        .then(|| store.ip_rel_memory_address()))
}
impl Analysis for Scan {
    fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        _references: &References,
        progress: &Progress,
    ) -> Result<Vec<Edit>> {
        let targets = if image.architecture() == object::Architecture::X86_64 {
            image
                .instructions(function)?
                .into_iter()
                .filter(|i| {
                    matches!(
                        i.code(),
                        Code::Call_rel32_64 | Code::Jmp_rel32_64 | Code::Jmp_rel8_64
                    )
                })
                .map(|i| i.near_branch_target())
                .collect()
        } else {
            image
                .calls(function)?
                .into_iter()
                .map(|(_, target)| target)
                .collect::<Vec<_>>()
        };
        for target in targets {
            if !self.calls.insert(target) {
                continue;
            }
            progress.check()?;
            if let Some(flag) = setter(image, target)? {
                self.setters.insert((target, flag));
            }
        }
        if self.setters.len() > 1 {
            return Err("无法唯一定位无障碍开关写入函数".into());
        }
        let Some(&(address, flag)) = self.setters.first() else {
            return Ok(Vec::new());
        };
        if self.emitted {
            return Ok(Vec::new());
        }
        if image.data(flag, 1)? != [1] {
            return Err("无障碍开关的初始值与预期不同".into());
        }
        let step = progress.activity("准备补丁");
        let offset = image.offset(address)?;
        let bytes = if image.architecture() == object::Architecture::Aarch64 {
            step.finish(format!("RVA 0x{:08X}；ret", address - image.base()));
            0xd65f03c0u32.to_le_bytes().to_vec()
        } else {
            let instruction =
                Decoder::with_ip(64, image.data(address, 16)?, address, DecoderOptions::NONE)
                    .decode();
            step.finish(format!(
                "RVA 0x{:08X}；{:02X} → C3；{} → ret",
                address - image.base(),
                image.data(address, 1)?[0],
                assembly(image.data(address, instruction.len())?, address)
            ));
            vec![0xc3]
        };
        self.emitted = true;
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
        if !self.emitted {
            return Err("无法唯一定位无障碍开关写入函数".into());
        }
        Ok(vec![Mode::enabled(Vec::new())])
    }
}
