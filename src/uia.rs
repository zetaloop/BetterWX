use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use iced_x86::{Code, Decoder, DecoderOptions, Register};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, assembly},
    progress::Progress,
};

const KEY: &str = "accessibility_mode_show_scheme\0";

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

#[derive(Default)]
struct Scan {
    settings: BTreeSet<u64>,
    functions: BTreeMap<u64, Range<u64>>,
}

fn scan(_symbols: Symbols) -> Box<dyn Analysis> {
    Box::<Scan>::default()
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
        _progress: &Progress,
    ) -> Result<Vec<Edit>> {
        if image.format() == object::BinaryFormat::Pe {
            // The settings page and the control tree share the accessibility preferences.
            for op in image.instructions(function)? {
                if op.code() == Code::Movzx_r32_rm8 && op.is_ip_rel_memory_operand() {
                    self.settings.insert(op.ip_rel_memory_address());
                }
            }
        } else {
            self.functions.insert(function.start, function.clone());
        }
        Ok(Vec::new())
    }

    fn finish(
        mut self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        for key in self.settings {
            for function in references.get(key).into_iter().flatten() {
                self.functions.insert(function.start, function.clone());
            }
        }
        let mut targets = BTreeSet::new();
        for function in self.functions.values() {
            progress.check()?;
            if image.architecture() == object::Architecture::X86_64 {
                targets.extend(
                    image
                        .instructions(function)?
                        .into_iter()
                        .filter(|i| i.is_call_near() || i.is_jmp_short_or_near())
                        .map(|i| i.near_branch_target()),
                );
            } else {
                targets.extend(image.calls(function)?.into_iter().map(|(_, target)| target));
            }
        }
        let mut found = None;
        for target in targets {
            if let Some(flag) = setter(image, target)?
                && found.replace((target, flag)).is_some()
            {
                return Err("无法唯一定位无障碍开关写入函数".into());
            }
        }
        let (address, flag) = found.ok_or("找不到无障碍开关写入函数")?;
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
        Ok(vec![Mode::enabled(vec![Edit {
            range: offset..offset + bytes.len(),
            bytes,
        }])])
    }
}
