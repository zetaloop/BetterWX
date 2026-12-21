use std::ops::Range;

use exarmo_aarch64::{Cond, Mnemonic as Arm, Operand, Reg};
use iced_x86::{Code, Instruction, Mnemonic, OpKind};
use object::Architecture;

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, arm64, functions},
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
        let (address, bytes) = match image.architecture() {
            Architecture::X86_64 => x64(&image.instructions(function)?),
            Architecture::Aarch64 => arm(&arm64::instructions(image, function)?),
            _ => return Err("无法分析该架构的图片查看器".into()),
        }
        .ok_or("无法唯一定位图片预览层的类型判断")?;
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

// The layer accepts both images (0) and stickers (3); a declined item opens in the native viewer.
fn x64(body: &[Instruction]) -> Option<(u64, Vec<u8>)> {
    let mut matches = body.windows(4).filter_map(|part| {
        let [other, accept, image, reject] = part else {
            return None;
        };
        let kind = other.op0_register();
        (other.code() == Code::Cmp_rm32_imm8
            && other.op0_kind() == OpKind::Register
            && other.immediate8() == 3
            && accept.mnemonic() == Mnemonic::Je
            && accept.near_branch_target() == reject.next_ip()
            && image.code() == Code::Test_rm32_r32
            && image.op0_register() == kind
            && image.op1_register() == kind
            && reject.code() == Code::Jne_rel8_64
            && reject.near_branch_target() > reject.next_ip())
        .then(|| {
            (
                reject.ip(),
                vec![
                    0xeb,
                    reject.near_branch_target().wrapping_sub(reject.next_ip()) as u8,
                ],
            )
        })
    });
    let result = matches.next()?;
    matches.next().is_none().then_some(result)
}

fn arm(body: &[arm64::Op]) -> Option<(u64, Vec<u8>)> {
    let word_register = |op: &arm64::Op| match op.register(0)? {
        reg @ (Reg::W(_) | Reg::WSp(_)) if reg.num() < 31 => Some(reg.num()),
        _ => None,
    };
    let mut matches = body.windows(3).filter_map(|part| {
        let [other, image, reject] = part else {
            return None;
        };
        let kind = word_register(other)?;
        if other.mnemonic() != Arm::Cmp
            || !matches!(
                other.instruction.operands().get(1),
                Some(Operand::Imm { value: 3, .. })
            )
        {
            return None;
        }
        let target = reject.branch().target.filter(|&t| t > reject.address + 4)?;
        if image.mnemonic() == Arm::B
            && image.condition() == Some(Cond::Eq)
            && image.branch().target == Some(reject.address + 4)
            && reject.mnemonic() == Arm::Cbnz
            && word_register(reject) == Some(kind)
        {
            let jump = 0x1400_0000 | ((target - reject.address) / 4) as u32;
            return Some((reject.address, jump.to_le_bytes().to_vec()));
        }
        (image.mnemonic() == Arm::Ccmp
            && word_register(image) == Some(kind)
            && matches!(
                image.instruction.operands().get(1),
                Some(Operand::Imm { value: 0, .. })
            )
            && image.word & 15 == 4
            && image.condition() == Some(Cond::Ne)
            && reject.mnemonic() == Arm::B
            && reject.condition() == Some(Cond::Ne))
        .then(|| (image.address, 0xd503201fu32.to_le_bytes().to_vec()))
    });
    let result = matches.next()?;
    matches.next().is_none().then_some(result)
}
