use std::{collections::BTreeMap, ops::Range};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions, locate},
    progress::Progress,
    xlog,
};

const SET: &str = "kernel::service::MultiTabService::SetIfUseSysBrowser";
const WRITE: &str = "kernel::foundation::LoginConfigKV::AddOrUpdate";
const READ: &str = "kernel::foundation::LoginConfigKV::GetBoolValueByKey";

pub const FEATURE: Feature = Feature {
    id: "browser",
    name: "使用系统浏览器",
    description: "使用系统默认浏览器打开网页",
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
    calls: Vec<(u64, u64)>,
    keys: BTreeMap<u64, u64>,
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let names = xlog::names(image, [SET, WRITE, READ]);
    if image.format() == object::BinaryFormat::MachO {
        xlog::methods(image, &names, progress)
    } else {
        xlog::find(image, &names, progress)
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: BTreeMap::new(),
        calls: Vec::new(),
        keys: BTreeMap::new(),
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
        let [set, write] = xlog::names(image, [SET, WRITE]);
        if functions(set, &self.symbols, references).contains_key(&function.start)
            && locate(&mut self.found, SET, function, image, progress)?
        {
            self.calls = image.calls(function)?;
        }
        if let Some(setter) = self.found.get(SET) {
            let writers = functions(write, &self.symbols, references);
            for &(site, target) in &self.calls {
                if writers.contains_key(&target)
                    && let std::collections::btree_map::Entry::Vacant(entry) = self.keys.entry(site)
                {
                    let key = image.literal(setter, site, 1)?;
                    entry.insert(key);
                    progress.activity("定位浏览器配置").finish(format!(
                        "RVA 0x{:08X}；配置键 → 0x{:08X}",
                        site - image.base(),
                        key - image.base(),
                    ));
                }
            }
        }
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let [read] = xlog::names(image, [READ]);
        if !self.found.contains_key(SET) {
            return Err("无法唯一定位系统浏览器设置函数".into());
        }
        let keys: Vec<_> = self.keys.into_values().collect();
        let [key] = keys[..] else {
            return Err("无法唯一定位系统浏览器配置键".into());
        };
        let readers = functions(read, &self.symbols, references);
        let mut getters = BTreeMap::new();
        for function in references.get(key).into_iter().flatten() {
            if image.calls(function)?.into_iter().any(|(site, target)| {
                readers.contains_key(&target) && image.literal(function, site, 1).ok() == Some(key)
            }) {
                getters.insert(function.start, function.clone());
            }
        }
        let [getter]: [_; 1] = getters
            .into_values()
            .collect::<Vec<_>>()
            .try_into()
            .map_err(|_| "无法唯一定位系统浏览器偏好读取函数")?;
        let step = progress.activity("准备浏览器补丁");
        let (address, bytes) = match image.architecture() {
            object::Architecture::X86_64 => {
                use crate::image::x64::decoder;
                use niceasm::x86::{Bitness::Bits64, Code, Mnemonic, Register, assemble};
                let values: Vec<_> = decoder(image, &getter)?
                    .records()
                    .flatten()
                    .filter(|op| {
                        op.instruction().code() == Code::MOVZX_GPR32_RM8
                            && op.instruction().register(0) == Some(Register::EAX)
                    })
                    .map(|op| (op.ip(), op.bytes().len()))
                    .collect();
                let [(address, size)] = values[..] else {
                    return Err("无法唯一定位系统浏览器偏好返回值".into());
                };
                let code = assemble(
                    Bits64,
                    Mnemonic::MOV,
                    &[Register::EAX.into(), 1u32.into()],
                    address,
                )?;
                let mut bytes = code.bytes().to_vec();
                if bytes.len() > size {
                    return Err("返回值指令空间不足".into());
                }
                bytes.resize(size, 0x90);
                (address, bytes)
            }
            object::Architecture::Aarch64 => {
                use crate::image::arm64::{Op, decoder};
                use niceasm::aarch64::{Mnemonic, Register, assemble};
                let values: Vec<_> = decoder(image, &getter)?
                    .records()
                    .flatten()
                    .filter(|op| {
                        op.mnemonic() == Mnemonic::LDRB && op.register(0) == Some(Register::W0)
                    })
                    .map(|op| op.ip())
                    .collect();
                let [address] = values[..] else {
                    return Err("无法唯一定位系统浏览器偏好返回值".into());
                };
                let word = assemble(Mnemonic::MOV, &[Register::W0.into(), 1u32.into()], address)?;
                (address, word.to_le_bytes().to_vec())
            }
            _ => return Err("无法分析该架构的浏览器设置".into()),
        };
        let offset = image.offset(address)?;
        step.finish(format!(
            "系统浏览器偏好；RVA 0x{:08X}；{} → {}",
            address - image.base(),
            image.assembly(image.data(address, bytes.len())?, address),
            image.assembly(&bytes, address),
        ));
        Ok(vec![Mode::enabled(vec![Edit {
            range: offset..offset + bytes.len(),
            bytes,
        }])])
    }
}
