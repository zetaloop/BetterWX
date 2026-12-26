use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::x86::{Bitness::Bits64, Code, Decoder, Mnemonic, Register};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, assembly, x64},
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
        use crate::image::arm64::{Op, instructions};
        use niceasm::aarch64::{Mnemonic, Register};
        let ops = instructions(image, &(target..target + 12))?;
        let [page, store, ret] = ops.as_slice() else {
            return Ok(None);
        };
        if page.mnemonic() == Mnemonic::ADRP
            && store.mnemonic() == Mnemonic::STRB
            && store.register(0) == Some(Register::W0)
            && ret.word() == 0xd65f03c0
            && let Some(mem) = store.memory()
            && page.reg(0) == Some(mem.base)
            && let Some(address) = page.label()
        {
            return Ok(address.checked_add_signed(mem.offset));
        }
        return Ok(None);
    }
    let mut decoder = Decoder::new(Bits64, image.data(target, 16)?, target);
    let mac = image.format() == object::BinaryFormat::MachO;
    let Ok(first) = decoder.decode() else {
        return Ok(None);
    };
    let store =
        if mac && first.code() == Code::PUSH_GPR64_50 && first.register(0) == Some(Register::RBP) {
            let (Ok(frame), Ok(store), Ok(pop)) =
                (decoder.decode(), decoder.decode(), decoder.decode())
            else {
                return Ok(None);
            };
            if frame.mnemonic() != Mnemonic::MOV
                || frame.register(0) != Some(Register::RBP)
                || frame.register(1) != Some(Register::RSP)
                || pop.code() != Code::POP_GPR64_58
                || pop.register(0) != Some(Register::RBP)
            {
                return Ok(None);
            }
            store
        } else {
            first
        };
    if store.code() == Code::MOV_RM8_GPR8
        && store.register(1) == Some(if mac { Register::DIL } else { Register::CL })
        && decoder
            .decode()
            .is_ok_and(|ret| ret.code() == Code::RET_NEAR_64)
    {
        return Ok(store.ip_relative_memory_address());
    }
    Ok(None)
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
            for op in x64::decoder(image, function)?.flatten() {
                if op.code() == Code::MOVZX_GPR32_RM8
                    && let Some(addr) = op.ip_relative_memory_address()
                {
                    self.settings.insert(addr);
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
                    x64::decoder(image, function)?
                        .flatten()
                        .filter(|i| matches!(i.mnemonic(), Mnemonic::CALL | Mnemonic::JMP))
                        .filter_map(|i| i.near_branch_target()),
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
                Decoder::new(Bits64, image.data(address, 16)?, address).decode_record()?;
            step.finish(format!(
                "RVA 0x{:08X}；{:02X} → C3；{} → ret",
                address - image.base(),
                image.data(address, 1)?[0],
                assembly(instruction.bytes(), address)
            ));
            vec![0xc3]
        };
        Ok(vec![Mode::enabled(vec![Edit {
            range: offset..offset + bytes.len(),
            bytes,
        }])])
    }
}
