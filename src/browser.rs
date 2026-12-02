use std::{collections::BTreeMap, ops::Range};

use iced_x86::{
    Code, Register,
    code_asm::{CodeAssembler, eax},
};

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
                let values = image
                    .instructions(&getter)?
                    .into_iter()
                    .filter(|instruction| {
                        instruction.code() == Code::Movzx_r32_rm8
                            && instruction.op0_register() == Register::EAX
                    })
                    .collect::<Vec<_>>();
                let [value] = values[..] else {
                    return Err("无法唯一定位系统浏览器偏好返回值".into());
                };
                let mut code = CodeAssembler::new(64)?;
                code.mov(eax, 1)?;
                let mut bytes = code.assemble(value.ip())?;
                if bytes.len() > value.len() {
                    return Err("返回值指令空间不足".into());
                }
                bytes.resize(value.len(), 0x90);
                (value.ip(), bytes)
            }
            object::Architecture::Aarch64 => {
                use dynasmrt::{VecAssembler, aarch64::Aarch64Relocation, dynasm};
                use exarmo_aarch64::{Mnemonic, Operand, Reg};
                let body = image.data(getter.start, (getter.end - getter.start) as usize)?;
                let values: Vec<_> = body
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .enumerate()
                    .filter_map(|(index, bytes)| {
                        let instruction =
                            exarmo_aarch64::decode_word(u32::from_le_bytes(*bytes)).ok()?;
                        if instruction.mnemonic() != Mnemonic::Ldrb {
                            return None;
                        }
                        let operands = instruction.operands();
                        let Some(Operand::Reg(operand)) = operands.first() else {
                            return None;
                        };
                        matches!(operand.reg, Reg::W(register) if register.num() == 0)
                            .then_some(getter.start + index as u64 * 4)
                    })
                    .collect();
                let [address] = values[..] else {
                    return Err("无法唯一定位系统浏览器偏好返回值".into());
                };
                let mut code = VecAssembler::<Aarch64Relocation>::new(usize::try_from(address)?);
                dynasm!(code; .arch aarch64; mov w0, 1);
                (address, code.finalize()?)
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
