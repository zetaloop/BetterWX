use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use exarmo_aarch64::{BranchKind, Cond, Mnemonic};

use crate::{
    Result,
    feature::Edit,
    image::{Image, arm64},
};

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
        if op.branch().kind != BranchKind::DirectCall
            || !op
                .branch()
                .target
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
            && matches!(body[index].mnemonic(), Mnemonic::Ldr | Mnemonic::Ldur)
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
        if !matches!(pointer.mnemonic(), Mnemonic::Ldr | Mnemonic::Ldur)
            || !pointer.memory().is_some_and(|slot| outputs.contains(&slot))
            || !matches!(count.mnemonic(), Mnemonic::Ldr | Mnemonic::Ldur)
            || !count.memory().is_some_and(|slot| {
                slot.offset == 16 && pointer.register(0).is_some_and(|r| r.num() == slot.base)
            })
        {
            continue;
        }
        let mut registers = BTreeSet::from([count.register(0).ok_or("缺少计数寄存器")?.num()]);
        let mut memory = BTreeSet::new();
        let mut compared = false;
        for &op in &body[index + 2..] {
            if op.branch().kind != BranchKind::None {
                break;
            }
            match op.mnemonic() {
                Mnemonic::Cmp => {
                    compared = op.register(0).is_some_and(|r| registers.contains(&r.num()))
                }
                Mnemonic::Csel if compared && op.condition() == Some(Cond::Gt) => {
                    let unchanged = op.register(2).ok_or("缺少计数未变时的目标寄存器")?.num();
                    let word = (op.word & !(31 << 5)) | (u32::from(unchanged) << 5);
                    let offset = image.offset(op.address)?;
                    found.insert(
                        op.address,
                        Edit {
                            range: offset..offset + 4,
                            bytes: word.to_le_bytes().to_vec(),
                        },
                    );
                    break;
                }
                Mnemonic::Ldr | Mnemonic::Ldur | Mnemonic::Mov | Mnemonic::Movk => {
                    let known = if op.mnemonic() == Mnemonic::Mov {
                        op.register(1).is_some_and(|r| registers.contains(&r.num()))
                    } else {
                        op.memory().is_some_and(|slot| memory.contains(&slot))
                    };
                    if let Some(reg) = op.register(0) {
                        registers.remove(&reg.num());
                        if known {
                            registers.insert(reg.num());
                        }
                    }
                }
                Mnemonic::Str | Mnemonic::Stur | Mnemonic::Stp => {
                    let Some(slot) = op.memory() else {
                        break;
                    };
                    for i in 0..if op.mnemonic() == Mnemonic::Stp { 2 } else { 1 } {
                        let slot = slot.add(i as i64 * 8);
                        memory.remove(&slot);
                        if op.register(i).is_some_and(|r| registers.contains(&r.num())) {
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
