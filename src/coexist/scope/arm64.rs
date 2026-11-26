use super::*;
use crate::image::arm64::{Assembler, instructions};
use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use exarmo_aarch64::{BranchKind, Mnemonic};

pub(super) fn original(image: &Image<'_>, f: &Range<u64>, atexit: u64) -> Result<Program> {
    let b = instructions(image, f)?;
    let start = b
        .iter()
        .position(|op| matches!(op.mnemonic(), Mnemonic::Adr | Mnemonic::Adrp))
        .ok_or("找不到文件初始化开始位置")?;
    let end = b
        .iter()
        .position(|op| op.mnemonic() == Mnemonic::Ldp)
        .ok_or("找不到文件初始化的栈恢复")?;
    let last = b
        .iter()
        .position(|op| op.mnemonic() == Mnemonic::B)
        .ok_or("找不到文件初始化尾调用")?;
    if b[last].branch().target != Some(atexit)
        || last <= end
        || !b[end..last].iter().all(|op| op.mnemonic() == Mnemonic::Ldp)
        || !(19..=22).all(|r| {
            b[..start].iter().any(|op| {
                op.mnemonic() == Mnemonic::Stp
                    && (0..2).any(|i| op.register(i).is_some_and(|v| v.num() == r))
            }) && b[end..last]
                .iter()
                .any(|op| (0..2).any(|i| op.register(i).is_some_and(|v| v.num() == r)))
        })
    {
        return Err("文件初始化的寄存器保存和恢复不匹配".into());
    }
    if !b[start..end].iter().all(|op| {
        matches!(
            op.mnemonic(),
            Mnemonic::Adr
                | Mnemonic::Adrp
                | Mnemonic::Mov
                | Mnemonic::Add
                | Mnemonic::Bl
                | Mnemonic::Nop
        )
    }) {
        return Err("文件对象初始化包含额外操作".into());
    }
    let calls = b[..=last]
        .iter()
        .filter(|op| op.branch().kind == BranchKind::DirectCall || op.address == b[last].address)
        .map(|op| {
            (
                op.branch().target.unwrap(),
                [0, 1, 2].map(|p| image.literal(f, op.address, p).ok()),
            )
        })
        .collect::<Vec<_>>();
    let mut epilogue = image
        .data(b[end].address, (b[last].address - b[end].address) as usize)?
        .to_vec();
    epilogue.extend(0xd65f03c0u32.to_le_bytes());
    Ok(Program {
        prologue: image.data(f.start, start * 4)?.to_vec(),
        epilogue,
        objects: objects(&calls, atexit, image.base())?,
    })
}

pub(super) fn scope(
    k: &Keys,
    api: &Api,
    start: u64,
    [needle, tail, table, base]: [u64; 4],
) -> Result<Vec<u8>> {
    let delta = i32::try_from(k.locked as i64 - (k.first + 8 * k.count as u64) as i64)?;
    let mut c = Assembler::new(start as usize);
    dynasm!(c; .arch aarch64
        ; ldr x19,[x1]; cbz x19,>native; mov x20,x19
        ; search:; mov x0,x20; adrp x1,extern (needle&!4095) as usize; add x1,x1,(needle&4095) as u32
        ; bl extern api.find as usize; cbz x0,>native; add x20,x0,(ENTRY.len()-1) as u32
        ; sub x2,x0,1; mov x8,x2
        ; back:; cmp x8,x19; b.ls >found; ldurb w9,[x8,-1]; cmp w9,47; b.eq >found; sub x8,x8,1; b <back
        ; found:; subs x2,x2,x8; b.eq <search
        ; ldurb w22,[x0,-1]; sub w9,w22,65; cmp w9,25; b.hi <search
        ; mov x1,x20; add x21,x1,x2; mov x0,x8
        ; bl extern api.prefix as usize; cbnz w0,<search
        ; mov x0,x21; adrp x1,extern (tail&!4095) as usize; add x1,x1,(tail&4095) as u32; bl extern api.equal as usize; cbnz w0,<search
        ; adrp x19,extern (k.first&!4095) as usize; add x19,x19,(k.first&4095) as u32
        ; mov w20,k.count as u32
        ; key:; ldr x0,[x19]; bl extern api.dup as usize; cbnz x0,>allocated; bl extern api.abort as usize
        ; allocated:; strb w22,[x0]; str x0,[x19],8; subs w20,w20,1; b.ne <key
        ; adrp x8,extern (k.object&!4095) as usize; ldr x8,[x8,(k.object&4095) as u32]; strb w22,[x8]; stur x8,[x19,delta]
        ; native:; adrp x19,extern (table&!4095) as usize; add x19,x19,(table&4095) as u32; adrp x22,extern base as usize; b >group
        ; obj:; ldr w20,[x19],4; cbz w20,>group; add x20,x22,x20
        ; ldr w8,[x21]; add x8,x22,x8; mov x0,x20; blr x8
        ; ldr w8,[x21,4]; add x0,x22,x8; mov x1,x20; mov x2,x22; bl extern api.atexit as usize; b <obj
        ; group:; mov x21,x19; ldr w8,[x19],8; cbnz w8,<obj
    );
    Ok(c.finalize()?)
}
