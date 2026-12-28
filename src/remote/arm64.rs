use crate::image::arm64::Op;
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::{
    aarch64,
    aarch64::{Block, Condition, FlowKind, Mnemonic},
};

use crate::{
    Result,
    feature::Edit,
    image::{Image, References, Symbols, arm64, functions, objc},
    progress::Progress,
};

pub fn window(
    image: &Image<'_>,
    symbols: &Symbols,
    references: &References,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let mut edits = Vec::new();
    let (base, stubs) = image.section("__stubs")?;
    let send = objc::import(
        symbols,
        &(base..base + stubs.len() as u64),
        super::SEND,
        true,
    )?;
    for function in functions(super::SHARING, symbols, references).values() {
        progress.check()?;
        let body = arm64::instructions(image, function)?;
        for (index, op) in body.iter().enumerate() {
            if !objc::arm_selector(image, &body, index, send)
                .is_some_and(|selector| symbols[super::SHARING].contains(&selector))
            {
                continue;
            }
            let offset = image.offset(op.ip())?;
            edits.push(Edit {
                range: offset..offset + 4,
                bytes: 0xd503201fu32.to_le_bytes().to_vec(),
            });
        }
    }
    if edits.is_empty() {
        return Err("找不到窗口共享调用".into());
    }
    Ok(edits)
}

pub fn capture(image: &Image<'_>, candidates: &BTreeMap<u64, Range<u64>>) -> Result<Vec<Edit>> {
    let mut found = Vec::new();
    for function in candidates.values() {
        let body = arm64::instructions(image, function)?;
        for ops in body.windows(8) {
            let [
                present,
                merge,
                screen,
                screen_merge,
                audio,
                audio_merge,
                next,
                jump,
            ] = ops
            else {
                unreachable!()
            };
            if present.mnemonic() == Mnemonic::LDRB
                && present.memory().is_some_and(|m| m.offset == 0x28)
                && merge.mnemonic() == Mnemonic::ORR
                && screen.mnemonic() == Mnemonic::LDRB
                && screen.memory() == present.memory().map(|m| m.add(1))
                && audio.mnemonic() == Mnemonic::LDRB
                && audio.memory() == present.memory().map(|m| m.add(2))
                && screen_merge.mnemonic() == Mnemonic::ORR
                && audio_merge.mnemonic() == Mnemonic::ORR
                && next.mnemonic() == Mnemonic::LDR
                && jump.mnemonic() == Mnemonic::CBNZ
                && jump.label() == Some(present.ip())
            {
                let registers = [screen_merge.register(0), audio_merge.register(0)];
                let mut edits = Vec::new();
                for register in registers {
                    let register = register.ok_or("缺少捕获状态寄存器")?;
                    let mut writes = 0;
                    for op in &body {
                        if op.register(0) == Some(register)
                            && matches!(op.mnemonic(), Mnemonic::UBFX | Mnemonic::ORR)
                        {
                            let mut code = Block::new();
                            aarch64!(code; mov {register}, #0;);
                            edits.push(arm64::patch(image, op.ip()..op.ip() + 4, code)?);
                            writes += 1;
                        }
                    }
                    if writes != 2 {
                        return Err("捕获状态汇总的来源不符合预期".into());
                    }
                }
                found.push(edits);
            }
        }
    }
    let [edits] = &found[..] else {
        return Err("无法唯一定位捕获结果汇总".into());
    };
    Ok(edits.clone())
}

pub fn detect(
    image: &Image<'_>,
    function: &Range<u64>,
    targets: &[u64],
    name: &str,
) -> Result<Vec<Edit>> {
    let body = arm64::instructions(image, function)?;
    let mut fields = BTreeSet::new();
    let mut outputs = BTreeSet::new();
    for (index, op) in body.iter().enumerate() {
        if op.instruction().flow().kind != FlowKind::DirectCall
            || !op
                .instruction()
                .branch_target()
                .is_some_and(|target| targets.contains(&target))
        {
            continue;
        }
        let Some(value) = arm64::value(&body, index, 1) else {
            continue;
        };
        fields.insert(value);
        if value == 19
            && let Ok(index) = arm64::argument(&body, index, 2)
            && matches!(body[index].mnemonic(), Mnemonic::LDR | Mnemonic::LDUR)
            && let Some(slot) = body[index].memory()
        {
            outputs.insert(slot);
        }
    }
    if name == super::EVENT {
        if fields != BTreeSet::from([41, 87]) {
            return Ok(Vec::new());
        }
        let offset = image.offset(function.start)?;
        return Ok(vec![Edit {
            range: offset..offset + 4,
            bytes: 0xd65f03c0u32.to_le_bytes().to_vec(),
        }]);
    }
    let mut found = BTreeMap::new();
    for (index, pair) in body.windows(2).enumerate() {
        let [pointer, count] = pair else {
            unreachable!()
        };
        if !matches!(pointer.mnemonic(), Mnemonic::LDR | Mnemonic::LDUR)
            || !pointer.memory().is_some_and(|slot| outputs.contains(&slot))
            || !matches!(count.mnemonic(), Mnemonic::LDR | Mnemonic::LDUR)
            || !count.memory().is_some_and(|slot| {
                slot.offset == 16 && pointer.register(0).is_some_and(|r| r.number() == slot.base)
            })
        {
            continue;
        }
        let mut registers = BTreeSet::from([count.reg(0).ok_or("缺少计数寄存器")?]);
        let mut memory = BTreeSet::new();
        let mut compared = false;
        for &op in &body[index + 2..] {
            if op.instruction().flow().kind != FlowKind::Next {
                break;
            }
            match op.mnemonic() {
                Mnemonic::CMP => {
                    compared = op
                        .register(0)
                        .is_some_and(|r| registers.contains(&r.number()))
                }
                Mnemonic::CSEL if compared && op.condition() == Some(Condition::Gt) => {
                    let unchanged = op.reg(2).ok_or("缺少计数未变时的目标寄存器")?;
                    let word = (op.word() & !(31 << 5)) | (u32::from(unchanged) << 5);
                    let offset = image.offset(op.ip())?;
                    found.insert(
                        op.ip(),
                        Edit {
                            range: offset..offset + 4,
                            bytes: word.to_le_bytes().to_vec(),
                        },
                    );
                    break;
                }
                Mnemonic::LDR | Mnemonic::LDUR | Mnemonic::MOV | Mnemonic::MOVK => {
                    let known = if op.mnemonic() == Mnemonic::MOV {
                        op.register(1)
                            .is_some_and(|r| registers.contains(&r.number()))
                    } else {
                        op.memory().is_some_and(|slot| memory.contains(&slot))
                    };
                    if let Some(reg) = op.register(0) {
                        registers.remove(&reg.number());
                        if known {
                            registers.insert(reg.number());
                        }
                    }
                }
                Mnemonic::STR | Mnemonic::STUR | Mnemonic::STP => {
                    let Some(slot) = op.memory() else {
                        break;
                    };
                    for i in 0..if op.mnemonic() == Mnemonic::STP { 2 } else { 1 } {
                        let slot = slot.add(i as i64 * 8);
                        memory.remove(&slot);
                        if op
                            .register(i)
                            .is_some_and(|r| registers.contains(&r.number()))
                        {
                            memory.insert(slot);
                        }
                    }
                }
                _ => break,
            }
        }
    }
    Ok(found.into_values().collect())
}
