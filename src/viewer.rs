use std::ops::Range;

use niceasm::{aarch64, x86};
use object::Architecture;

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions},
    progress::Progress,
};

const KEYS: [&str; 2] = [
    "clicfg_xwechat_preview_flowlayer_x",
    "clicfg_preview_flow_web",
];

pub const FEATURE: Feature = Feature {
    id: "image-window",
    name: "弹窗打开图片",
    description: "点击图片直接打开独立查看器",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Scan {
    symbols: Symbols,
    found: Option<u64>,
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let symbols = image.find_many(
        KEYS.map(|key| (key, format!("{key}\0").into_bytes())),
        progress,
    )?;
    let missing: Vec<_> = KEYS
        .into_iter()
        .filter(|key| symbols[*key].is_empty())
        .collect();
    image.query(&missing);
    Ok(symbols)
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: None,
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
        if !KEYS
            .iter()
            .all(|key| functions(key, &self.symbols, references).contains_key(&function.start))
        {
            return Ok(Vec::new());
        }
        if let Some(previous) = self.found {
            return if previous == function.start {
                Ok(Vec::new())
            } else {
                Err("无法唯一定位媒体预览层选择".into())
            };
        }
        let body = image.data(function.start, (function.end - function.start) as usize)?;
        let (address, bytes) = match image.architecture() {
            Architecture::X86_64 => x64(body, function.start)?,
            Architecture::Aarch64 => arm64(body, function.start)?,
            _ => return Err("无法分析该架构的图片查看器".into()),
        };
        let offset = image.offset(address)?;
        progress.activity("准备图片查看器").finish(format!(
            "RVA 0x{:08X}；{} → {}",
            address - image.base(),
            image.assembly(image.data(address, bytes.len())?, address),
            image.assembly(&bytes, address),
        ));
        self.found = Some(function.start);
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
        self.found.ok_or("找不到媒体预览层选择")?;
        Ok(vec![Mode::enabled(Vec::new())])
    }
}

fn unique<T>(mut matches: impl Iterator<Item = T>) -> Result<T> {
    match (matches.next(), matches.next()) {
        (Some(result), None) => Ok(result),
        _ => Err("无法唯一定位图片预览层的类型判断".into()),
    }
}

// The layer accepts both images (0) and stickers (3); a declined item opens in the native viewer.
fn x64(bytes: &[u8], start: u64) -> Result<(u64, Vec<u8>)> {
    use x86::{Bitness::Bits64, Code, Decoder, Instruction, Mnemonic, Operand, encode};

    let body: Vec<_> = Decoder::new(Bits64, bytes, start).records().collect();
    let matches = body.array_windows().filter_map(|part| {
        let [Ok(other), Ok(accept), Ok(image), Ok(reject)] = part else {
            return None;
        };
        let (other, accept, image) = (
            other.instruction(),
            accept.instruction(),
            image.instruction(),
        );
        let kind = other.register(0)?;
        let next = reject.ip() + reject.bytes().len() as u64;
        let target = reject.instruction().near_branch_target()?;
        (other.code() == Code::CMP_RM32_IMMB
            && other.operand(1) == Some(Operand::Immediate(3))
            && accept.mnemonic() == Mnemonic::JZ
            && accept.near_branch_target() == Some(next)
            && image.code() == Code::TEST_RM32_GPR32
            && image.operands().eq([Operand::Register(kind); 2])
            && reject.instruction().code() == Code::JNZ_RELBRB
            && target > next)
            .then_some((reject.ip(), target))
    });
    let (address, target) = unique(matches)?;
    let jump = Instruction::new(Code::JMP_RELBRB, &[Operand::Branch(target)])?;
    Ok((address, encode(Bits64, &jump, address)?.bytes().to_vec()))
}

fn arm64(bytes: &[u8], start: u64) -> Result<(u64, Vec<u8>)> {
    use aarch64::{Condition, Decoder, Mnemonic, Operand, RegisterClass, assemble};

    let body = Decoder::new(bytes, start)
        .records()
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let matches = body.array_windows().filter_map(|[other, image, reject]| {
        let other = other.instruction().preferred();
        let Operand::Register(kind) = other.operand(0)? else {
            return None;
        };
        if other.mnemonic() != Mnemonic::CMP
            || other.operand(1) != Some(Operand::Immediate(3))
            || kind.register.class() != RegisterClass::W
            || kind.register.number() == 31
        {
            return None;
        }
        let next = reject.ip() + 4;
        let target = reject.instruction().branch_target().filter(|&t| t > next)?;
        let test = image.instruction();
        let branch = reject.instruction();
        if test.mnemonic() == Mnemonic::B
            && test.condition() == Some(Condition::Eq)
            && test.branch_target() == Some(next)
            && branch.mnemonic() == Mnemonic::CBNZ
            && branch.operand(0) == Some(kind.into())
        {
            return Some((reject.ip(), Some(target)));
        }
        (test.mnemonic() == Mnemonic::CCMP
            && test.operand(0) == Some(kind.into())
            && test.operand(1) == Some(Operand::Immediate(0))
            && test.operand(2) == Some(Operand::Immediate(4))
            && test.condition() == Some(Condition::Ne)
            && branch.mnemonic() == Mnemonic::B
            && branch.condition() == Some(Condition::Ne))
        .then_some((image.ip(), None))
    });
    let (address, target) = unique(matches)?;
    let word = match target {
        Some(target) => assemble(Mnemonic::B, &[Operand::Address(target)], address)?,
        None => assemble(Mnemonic::NOP, &[], address)?,
    };
    Ok((address, word.to_le_bytes().to_vec()))
}
