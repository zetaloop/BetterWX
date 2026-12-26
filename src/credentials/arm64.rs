use std::collections::BTreeSet;

use niceasm::aarch64;
use niceasm::aarch64::{Block, Code, Mnemonic, Operand, Register, RegisterClass};

use super::{Functions, SERVER_BUSY};
use crate::{
    Result,
    feature::Edit,
    image::{
        Image,
        arm64::{self, Op, instructions},
    },
};

pub fn prepare(image: &Image<'_>, found: &Functions) -> Result<Vec<Edit>> {
    let back = instructions(image, &found.back)?;
    let mut drops = Vec::new();
    for [add, call, store] in back.array_windows() {
        if add.mnemonic() == Mnemonic::ADD
            && add.register(0) == Some(Register::X0)
            && let Some(object) = add.adjustment()
            && !matches!(object.base, 29 | 31)
            && let Some(drop) = call.call_target()
            && store.mnemonic() == Mnemonic::STRB
            && store.register(0) == Some(Register::WZR)
            && let Some(flag) = store.memory()
            && flag.base == object.base
            && flag.offset > object.offset
        {
            drops.push((flag.offset, flag.offset - object.offset, drop));
        }
    }
    let [(cached, present, drop)] = drops[..] else {
        return Err("无法定位账号信息对象".into());
    };
    let initialized = instructions(image, &found.init)?;
    #[derive(Clone, Copy)]
    enum Initial {
        Address(u64),
        Value(u32),
    }
    let mut states = Vec::new();
    for (index, [first, assign, last]) in initialized.array_windows().enumerate() {
        let Some((dest, imm)) = assign.movz() else {
            continue;
        };
        if first.mnemonic() != Mnemonic::STUR
            || last.mnemonic() != Mnemonic::STR
            || last.register(0) != Some(dest)
        {
            continue;
        }
        let (Some(state), Some(other), Some(source)) =
            (first.memory(), last.memory(), first.register(0))
        else {
            continue;
        };
        if matches!(state.base, 29 | 31) || other != state.add(8) {
            continue;
        }
        let initial = match (&initialized[..index], source.class()) {
            ([.., set], RegisterClass::X)
                if source != Register::XZR
                    && let Some((reg, value)) = set.movz()
                    && reg.root() == Some(source) =>
            {
                Initial::Value(value)
            }
            ([.., page, load], RegisterClass::D)
                if page.mnemonic() == Mnemonic::ADRP
                    && load.mnemonic() == Mnemonic::LDR
                    && load.register(0) == Some(source)
                    && let Some(slot) = load.memory()
                    && page.reg(0) == Some(slot.base) =>
            {
                Initial::Address(
                    page.label()
                        .ok_or("找不到账号登录状态常量")?
                        .wrapping_add_signed(slot.offset),
                )
            }
            _ => continue,
        };
        states.push((state.offset, initial, other.offset, imm));
    }
    let [(state, initial, last, value)] = states[..] else {
        return Err("无法定位账号登录状态".into());
    };
    let body = instructions(image, &found.callback)?;
    let captures: BTreeSet<_> = body
        .iter()
        .filter(|op| op.mnemonic() == Mnemonic::LDR && op.register(0) == Some(Register::X0))
        .filter_map(Op::memory)
        .filter(|slot| !matches!(slot.base, 29 | 31))
        .map(|slot| slot.offset)
        .collect();
    let [capture] = captures.into_iter().collect::<Vec<_>>()[..] else {
        return Err("无法定位登录回调的界面对象".into());
    };
    let request = instructions(image, &found.request)?;
    let clears: Vec<_> = request
        .array_windows()
        .filter_map(|[get, clear]| {
            (clear.call_target() == Some(found.clear)).then_some((get.call_target()?, clear.ip()))
        })
        .collect();
    let [(root, clear)] = clears[..] else {
        return Err("无法定位登录信息清理调用".into());
    };
    let comparisons: Vec<_> = request
        .iter()
        .enumerate()
        .filter(|(_, op)| {
            op.instruction().code() == Code::ADDS_32S_ADDSUB_IMM
                && op.mnemonic() == Mnemonic::CMN
                && op.instruction().preferred().operand(1) == Some(Operand::Immediate(2017))
        })
        .collect();
    let [(index, comparison)] = comparisons[..] else {
        return Err("无法定位登录信息失效判定".into());
    };
    let error = comparison.register(0).ok_or("找不到登录请求错误码寄存器")?;
    let source = request[..index]
        .iter()
        .rev()
        .find_map(|op| {
            if !matches!(
                op.mnemonic(),
                Mnemonic::LDR | Mnemonic::LDUR | Mnemonic::LDP
            ) {
                return None;
            }
            let slot = op.memory()?;
            if op.register(0)?.root() == error.root() {
                return Some(slot.add(-4));
            }
            if op.mnemonic() == Mnemonic::LDP
                && let Some(second) = op.register(1)
                && second.root() == error.root()
            {
                return Some(if second.class() == RegisterClass::X {
                    slot.add(4)
                } else {
                    slot
                });
            }
            None
        })
        .ok_or("无法定位登录请求错误码")?;
    let start = comparison.ip();
    let saved = u32::try_from(present + 1)?.next_multiple_of(16);
    let frame = saved + 16;
    let mut code = Block::new();
    let success = code.label();
    let back = code.label();
    aarch64!(code;
        stp x29, x30, [sp, -16]!;
        mov x29, sp;
        sub sp, sp, #{frame};
        ldr x9, [x0, #{capture}];
        str x9, [sp, #{saved}];
        ldrb w8, [x1];
        tbnz w8, #0, @{success};
        ldrb w8, [x9, #{cached}];
        cmp w8, #1;
        b.ne @{back};
        bl @{root};
        mov x8, sp;
        mov w1, #0;
        bl @{found.get};
        ldrb w8, [sp, #{present}];
        cmp w8, #1;
        b.ne @{back};
        mov x0, sp;
        bl @{drop};
        ldr x0, [sp, #{saved}];
    );
    match initial {
        Initial::Address(pointer) => {
            aarch64!(code; adrp x9, @{pointer}; ldr x9, [x9, :lo12:@{pointer}];)
        }
        Initial::Value(value) => aarch64!(code; mov w9, #{value};),
    }
    aarch64!(code;
        stur x9, [x0, #{state}];
        mov w9, #{value};
        str w9, [x0, #{last}];
        mov sp, x29;
        ldp x29, x30, [sp], #16;
        b @{found.notify};
        @{back}: ldr x0, [sp, #{saved}];
        mov sp, x29;
        ldp x29, x30, [sp], #16;
        b @{found.back.start};
        @{success}: ldr x0, [sp, #{saved}];
        mov sp, x29;
        ldp x29, x30, [sp], #16;
        b @{found.delay};
    );
    let helper = code.here();
    aarch64!(code;
        stp x29, x30, [sp, -16]!;
        mov x29, sp;
        ldr w8, [x0];
        cbnz w8, @finish;
        ldr w8, [x0, #4];
        cmn w8, #{-SERVER_BUSY};
        b.eq @finish;
        bl @{root};
        bl @{found.clear};
        @finish: ldp x29, x30, [sp], #16;
        ret;
    );
    let (bytes, layout) = code.encode(found.callback.start)?;
    let helper = layout.label_ip(helper).ok_or("找不到登录结果判定入口")?;
    let mut edits =
        image.replace_function(&found.callback, bytes, &0x0400_0000_u32.to_le_bytes())?;
    let mut code = Block::new();
    source.address(&mut code, Register::X0)?;
    let mut edit = arm64::patch(image, start..clear, code)?;
    let call = arm64::call_patch(image, clear, helper)?;
    edit.range.end = call.range.end;
    edit.bytes.extend(call.bytes);
    edits.push(edit);
    Ok(edits)
}
