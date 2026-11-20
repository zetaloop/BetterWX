use std::{collections::BTreeSet, ops::Range};

use super::{Functions, SERVER_BUSY};
use crate::{Result, feature::Edit, image::Image};

fn arm_body(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<exarmo_aarch64::Instruction>> {
    image
        .data(function.start, (function.end - function.start) as usize)?
        .as_chunks::<4>()
        .0
        .iter()
        .map(|bytes| exarmo_aarch64::decode_word(u32::from_le_bytes(*bytes)).map_err(Into::into))
        .collect()
}

fn register(
    instruction: &exarmo_aarch64::Instruction,
    index: usize,
) -> Option<exarmo_aarch64::Reg> {
    match instruction.operands().get(index) {
        Some(exarmo_aarch64::Operand::Reg(operand)) => Some(operand.reg),
        _ => None,
    }
}

fn memory(instruction: &exarmo_aarch64::Instruction) -> Option<(exarmo_aarch64::Reg, i64)> {
    use exarmo_aarch64::{Offset, Operand, Writeback};
    instruction
        .operands()
        .iter()
        .find_map(|operand| match operand {
            Operand::Mem(memory) if memory.writeback == Writeback::None => match memory.offset {
                Offset::Imm {
                    value,
                    mul_vl: false,
                } => Some((memory.base, value)),
                Offset::None => Some((memory.base, 0)),
                _ => None,
            },
            _ => None,
        })
}

fn label(instruction: &exarmo_aarch64::Instruction, address: u64) -> Option<u64> {
    instruction
        .operands()
        .iter()
        .find_map(|operand| match operand {
            exarmo_aarch64::Operand::Label { offset, pc } => Some(pc.target(address, *offset, 64)),
            _ => None,
        })
}

pub fn prepare(image: &Image<'_>, found: &Functions) -> Result<Vec<Edit>> {
    use dynasmrt::{DynasmApi, DynasmLabelApi, VecAssembler, aarch64::Aarch64Relocation, dynasm};
    use exarmo_aarch64::{BranchKind, Instruction as Arm, Mnemonic, Reg, Shift_Lsl0_Lsl12};

    let back = arm_body(image, &found.back)?;
    let mut drops = Vec::new();
    for (index, part) in back.windows(3).enumerate() {
        if let Arm::Add64AddsubImm {
            Xd,
            Xn,
            imm,
            shift: Shift_Lsl0_Lsl12::Lsl0,
        } = part[0]
            && Xd.num() == 0
            && !matches!(Xn.num(), 29 | 31)
            && part[1].branch().kind == BranchKind::DirectCall
            && part[2].mnemonic() == Mnemonic::Strb
            && matches!(register(&part[2], 0), Some(Reg::W(reg)) if reg.is_zr())
            && let Some((base, offset)) = memory(&part[2])
            && base.num() == Xn.num()
            && offset > i64::from(imm)
        {
            drops.push((
                offset,
                offset - i64::from(imm),
                label(&part[1], found.back.start + (index as u64 + 1) * 4)
                    .ok_or("找不到账号信息析构函数")?,
            ));
        }
    }
    let [(cached, present, drop)] = drops[..] else {
        return Err("无法定位账号信息对象".into());
    };
    let initialized = arm_body(image, &found.init)?;
    #[derive(Clone, Copy)]
    enum Initial {
        Address(u64),
        Value(u32),
    }
    let mut states = Vec::new();
    for (index, part) in initialized.windows(3).enumerate() {
        let Arm::MovMovz32Movewide { Wd, imm } = part[1] else {
            continue;
        };
        if part[0].mnemonic() != Mnemonic::Stur
            || part[2].mnemonic() != Mnemonic::Str
            || register(&part[2], 0) != Some(Reg::W(Wd))
        {
            continue;
        }
        let (Some((object, state)), Some((other, last))) = (memory(&part[0]), memory(&part[2]))
        else {
            continue;
        };
        if object.num() != other.num() || matches!(object.num(), 29 | 31) || last != state + 8 {
            continue;
        }
        let initial = match (&initialized[..index], register(&part[0], 0)) {
            ([.., Arm::MovMovz32Movewide { Wd, imm }], Some(Reg::X(source)))
                if Wd.num() == source.num() && !source.is_zr() =>
            {
                Initial::Value(*imm)
            }
            ([.., page, load], Some(source @ Reg::D(_)))
                if page.mnemonic() == Mnemonic::Adrp
                    && load.mnemonic() == Mnemonic::Ldr
                    && register(load, 0) == Some(source) =>
            {
                let Some((base, offset)) = memory(load) else {
                    continue;
                };
                if register(page, 0).is_none_or(|reg| reg.num() != base.num()) {
                    continue;
                }
                let pc = found.init.start + (index - 2) as u64 * 4;
                Initial::Address(
                    label(page, pc)
                        .ok_or("找不到账号登录状态常量")?
                        .wrapping_add_signed(offset),
                )
            }
            _ => continue,
        };
        states.push((state, initial, last, imm));
    }
    let [(state, initial, last, value)] = states[..] else {
        return Err("无法定位账号登录状态".into());
    };
    let body = arm_body(image, &found.callback)?;
    let captures: BTreeSet<_> = body
        .iter()
        .filter(|instruction| {
            instruction.mnemonic() == Mnemonic::Ldr
                && matches!(register(instruction, 0), Some(Reg::X(reg)) if reg.num() == 0)
        })
        .filter_map(memory)
        .filter(|(base, _)| !matches!(base.num(), 29 | 31))
        .map(|(_, offset)| offset)
        .collect();
    let [capture] = captures.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法定位登录回调的界面对象".into());
    };
    let request = arm_body(image, &found.request)?;
    let calls = image.calls(&found.request)?;
    let clears: Vec<_> = calls
        .windows(2)
        .filter(|part| part[1].1 == found.clear && part[1].0 == part[0].0 + 4)
        .collect();
    let [clear] = clears[..] else {
        return Err("无法定位登录信息清理调用".into());
    };
    let root = clear[0].1;
    let comparisons: Vec<_> = request
        .iter()
        .enumerate()
        .filter(|(_, instruction)| {
            matches!(
                instruction,
                Arm::CmnAdds32sAddsubImm {
                    imm: 2017,
                    shift: Shift_Lsl0_Lsl12::Lsl0,
                    ..
                }
            )
        })
        .collect();
    let [(index, comparison)] = comparisons[..] else {
        return Err("无法定位登录信息失效判定".into());
    };
    let error = register(comparison, 0).ok_or("找不到登录请求错误码寄存器")?;
    let source = request[..index]
        .iter()
        .rev()
        .find_map(|instruction| {
            if !matches!(
                instruction.mnemonic(),
                Mnemonic::Ldr | Mnemonic::Ldur | Mnemonic::Ldp
            ) {
                return None;
            }
            let (base, offset) = memory(instruction)?;
            let matches = |reg: Reg| {
                matches!(reg, Reg::W(_) | Reg::X(_) | Reg::WX(_)) && reg.num() == error.num()
            };
            if register(instruction, 0).is_some_and(matches) {
                Some((base, offset - 4))
            } else if instruction.mnemonic() == Mnemonic::Ldp
                && register(instruction, 1).is_some_and(matches)
            {
                match register(instruction, 1) {
                    Some(Reg::W(_)) => Some((base, offset)),
                    Some(Reg::X(_)) => Some((base, offset + 4)),
                    _ => None,
                }
            } else {
                None
            }
        })
        .ok_or("无法定位登录请求错误码")?;
    let start = found.request.start + index as u64 * 4;
    let saved = u32::try_from(present + 1)?.next_multiple_of(16);
    let frame = saved + 16;
    let mut code = VecAssembler::<Aarch64Relocation>::new(usize::try_from(found.callback.start)?);
    dynasm!(code; .arch aarch64
        ; stp x29, x30, [sp, -16]!; mov x29, sp; sub sp, sp, frame
        ; ldr x9, [x0, capture as u32]; str x9, [sp, saved]
        ; ldrb w8, [x1]; tbnz w8, 0, >success
        ; ldrb w8, [x9, cached as u32]; cmp w8, 1; b.ne >back
        ; bl extern root as usize
        ; mov x8, sp; mov w1, 0; bl extern found.get as usize
        ; ldrb w8, [sp, present as u32]; cmp w8, 1; b.ne >back
        ; mov x0, sp; bl extern drop as usize
        ; ldr x0, [sp, saved]
    );
    match initial {
        Initial::Address(pointer) => dynasm!(code; .arch aarch64
            ; adrp x9, extern (pointer & !0xfff) as usize
            ; ldr x9, [x9, (pointer & 0xfff) as u32]
        ),
        Initial::Value(value) => dynasm!(code; .arch aarch64; mov w9, value),
    }
    dynasm!(code; .arch aarch64
        ; stur x9, [x0, state as i32]
        ; mov w9, value; str w9, [x0, last as u32]
        ; mov sp, x29; ldp x29, x30, [sp], 16; b extern found.notify as usize
        ; back:
        ; ldr x0, [sp, saved]; mov sp, x29; ldp x29, x30, [sp], 16; b extern found.back.start as usize
        ; success:
        ; ldr x0, [sp, saved]; mov sp, x29; ldp x29, x30, [sp], 16; b extern found.delay as usize
    );
    let helper = found.callback.start + code.offset().0 as u64;
    dynasm!(code; .arch aarch64
        ; stp x29, x30, [sp, -16]!; mov x29, sp
        ; ldr w8, [x0]; cbnz w8, >finish
        ; ldr w8, [x0, 4]; cmn w8, -SERVER_BUSY as u32; b.eq >finish
        ; bl extern root as usize; bl extern found.clear as usize
        ; finish:
        ; ldp x29, x30, [sp], 16; ret
    );
    let mut edits = image.replace_function(
        &found.callback,
        code.finalize()?,
        &0x0400_0000_u32.to_le_bytes(),
    )?;
    let mut code = VecAssembler::<Aarch64Relocation>::new(usize::try_from(start)?);
    let (base, offset) = source;
    #[allow(clippy::useless_conversion)]
    {
        if offset < 0 {
            dynasm!(code; .arch aarch64; sub x0, XSP(base.num()), -offset as u32);
        } else {
            dynasm!(code; .arch aarch64; add x0, XSP(base.num()), offset as u32);
        }
    }
    let size = usize::try_from(clear[1].0 - start)?;
    if code.offset().0 > size {
        return Err("登录结果判定的指令空间不足".into());
    }
    while code.offset().0 < size {
        dynasm!(code; .arch aarch64; nop);
    }
    dynasm!(code; .arch aarch64; bl extern helper as usize);
    let bytes = code.finalize()?;
    let offset = image.offset(start)?;
    edits.push(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    });
    Ok(edits)
}
