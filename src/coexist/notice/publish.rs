use super::*;
use crate::image::{ExceptionSite, argument, arm64};

const DICT: &str = "dictionaryWithObjects:forKeys:count:";
const SET: &str = "setUserInfo:";

pub(super) struct Fields {
    pub area: Range<u64>,
    pub construct: u64,
    pub code: Vec<u8>,
}

pub(super) fn prepare(
    image: &Image<'_>,
    f: &Range<u64>,
    origin: &Origin,
    imports: &Symbols,
    slot: u64,
) -> Result<Vec<Edit>> {
    let arm = image.architecture() == object::Architecture::Aarch64;
    let chains = image.chained_pointers()?;
    let dict = objc::selectors(image, chains, DICT)?;
    let set = objc::selectors(image, chains, SET)?;
    let (s, st) = image.section("__stubs")?;
    let release = objc::import(imports, &(s..s + st.len() as u64), "_objc_release", arm)?;
    let (id, saved, mut edits) = identifier::prepare(image, f, origin, imports, slot)?;
    let fields = if arm {
        arm_fields(image, f, origin, &dict, &set, release)?
    } else {
        x64_fields(image, f, origin, &dict, &set, release, saved)?
    };
    let rows = image.exception_sites(f.start)?;
    let mut parts = Vec::new();
    let mut last = f.start;
    for Fields {
        area,
        construct,
        mut code,
    } in [id, fields]
    {
        if area.start < last {
            return Err("通知编号和字典构造区间重叠".into());
        }
        let room = usize::try_from(area.end - area.start)?;
        if code.len() > room {
            return Err(format!("通知构造需要 {} 字节，可用 {room}", code.len()).into());
        }
        if arm {
            while code.len() < room {
                code.extend(0xd503201fu32.to_le_bytes());
            }
        } else {
            code.resize(room, 0x90);
        }
        let offset = image.offset(area.start)?;
        edits.push(Edit {
            range: offset..offset + room,
            bytes: code,
        });
        for row in &rows {
            let range = row.range.start.max(last)..row.range.end.min(area.start);
            if !range.is_empty() {
                parts.push((range, row.landing, row.action));
            }
        }
        let state = rows
            .iter()
            .find(|v| v.range.contains(&construct) && v.landing != 0)
            .ok_or("找不到通知构造的异常清理")?;
        last = area.end;
        parts.push((area, state.landing, state.action));
    }
    for row in &rows {
        if row.range.end > last {
            parts.push((
                row.range.start.max(last)..row.range.end,
                row.landing,
                row.action,
            ));
        }
    }
    edits.push(ExceptionSite::table(
        f.start,
        rows[0].record.start..rows.last().unwrap().record.end,
        parts,
    )?);
    Ok(edits)
}

fn x64_fields(
    image: &Image<'_>,
    f: &Range<u64>,
    o: &Origin,
    dict: &[u64],
    set: &[u64],
    release: u64,
    saved: i64,
) -> Result<Fields> {
    use iced_x86::{Code, Instruction, Mnemonic, Register::*, code_asm::*};
    let body = image.instructions(f)?;
    let call = |sel: &[u64]| {
        unique(
            body.iter().enumerate().filter_map(|(i, q)| {
                (q.mnemonic() == Mnemonic::Call
                    && q.is_ip_rel_memory_operand()
                    && q.ip_rel_memory_address() == o.send
                    && argument(&body, i, RSI).is_ok_and(|a| {
                        a.is_ip_rel_memory_operand() && sel.contains(&a.ip_rel_memory_address())
                    }))
                .then_some(i)
            }),
            "通知字典方法调用",
        )
    };
    let d = call(dict)?;
    let s = call(set)?;
    let start = body[..d]
        .iter()
        .rposition(|q| q.is_ip_rel_memory_operand() && q.ip_rel_memory_address() == o.keys[0])
        .ok_or("找不到通知会话名")?;
    let args = body.get(start..d).ok_or("通知字典构造位置不匹配")?;
    let bad = "通知字典的键值参数不匹配";
    let [_, _, chat, _, idkey, _, idval, ..] = args else {
        return Err(bad.into());
    };
    if idkey.ip_rel_memory_address() != o.keys[1]
        || chat.mnemonic() != Mnemonic::Mov
        || chat.op0_register() != RAX
        || chat.memory_base() != RBP
        || idval.op1_register() != R12
        || argument(&body, d, R8)?.immediate32() != 2
        || argument(&body, s, RDI)?.op1_register() != RBX
    {
        return Err(bad.into());
    }
    let class = argument(&body, d, RDI)?;
    let ctor = argument(&body, d, RSI)?;
    let setter = argument(&body, s, RSI)?;
    let tail = body.get(s + 1..).ok_or(bad)?;
    let drop = tail
        .iter()
        .position(|q| q.mnemonic() == Mnemonic::Call)
        .ok_or(bad)?;
    let reload = tail[..drop]
        .iter()
        .find(|q| q.is_ip_rel_memory_operand() && q.ip_rel_memory_address() == release);
    if !(tail[drop].is_ip_rel_memory_operand() && tail[drop].ip_rel_memory_address() == release
        || reload.is_some_and(|q| q.op0_register() == tail[drop].op0_register()))
    {
        return Err("通知字典没有在写入后释放".into());
    }
    let area = body[start].ip()..tail[drop].next_ip();
    if body.iter().any(|q| {
        !area.contains(&q.ip())
            && (q.is_jcc_short_or_near() || q.is_jmp_short_or_near())
            && (area.start + 1..area.end).contains(&q.near_branch_target())
    }) {
        return Err("通知字典中存在额外入口".into());
    }
    let rip = super::super::relative;
    let mut c = CodeAssembler::new(64)?;
    // The outgoing stack block is initialized after setUserInfo:. Reuse its space for the two temporary arrays.
    c.add(rsp, 48)?;
    c.push(rax)?;
    c.push(qword_ptr(rbp + saved))?;
    c.push(qword_ptr(rbp + chat.memory_displacement64() as i64))?;
    c.add_instruction(Instruction::with2(Code::Lea_r64_m, RCX, rip(o.metadata))?)?;
    c.push(rcx)?;
    c.add_instruction(Instruction::with2(Code::Lea_r64_m, RSI, rip(o.keys[0]))?)?;
    c.mov(rdi, qword_ptr(rsi + 8))?;
    c.push(rdi)?;
    c.push(qword_ptr(rsi))?;
    c.call(o.get)?;
    c.mov(qword_ptr(rsp + 40), rax)?;
    c.cmp(rax, 1)?;
    c.sbb(eax, eax)?;
    c.lea(r8d, ptr(rax + 3))?;
    c.lea(rdx, ptr(rsp + 24))?;
    c.mov(rcx, rsp)?;
    c.add_instruction(class)?;
    c.add_instruction(ctor)?;
    c.add_instruction(body[d])?;
    c.xchg(rdx, rax)?;
    c.mov(rdi, rbx)?;
    c.add_instruction(setter)?;
    c.add_instruction(body[s])?;
    if let Some(q) = reload {
        c.add_instruction(*q)?;
    }
    Ok(Fields {
        code: c.assemble(area.start)?,
        area,
        construct: body[d].ip(),
    })
}

fn arm_fields(
    image: &Image<'_>,
    f: &Range<u64>,
    o: &Origin,
    dict: &[u64],
    set: &[u64],
    release: u64,
) -> Result<Fields> {
    use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
    use exarmo_aarch64::Mnemonic;
    let b = arm64::instructions(image, f)?;
    let site = |sel: &[u64]| {
        unique(
            (0..b.len()).filter(|&i| {
                b[i].mnemonic() == Mnemonic::Bl
                    && objc::arm_selector(image, &b, i, o.send).is_some_and(|p| sel.contains(&p))
            }),
            "通知字典方法调用",
        )
    };
    let d = site(dict)?;
    let s = site(set)?;
    let bad = "通知字典的寄存器来源不匹配";
    let call = b[d].branch().target.ok_or(bad)?;
    let setter = b[s].branch().target.ok_or(bad)?;
    let start = b[..d]
        .iter()
        .rposition(|q| q.mnemonic() == Mnemonic::Bl)
        .ok_or(bad)?
        + 1;
    let pair = b
        .get(start..d)
        .ok_or(bad)?
        .windows(2)
        .position(|w| w.iter().all(|q| q.mnemonic() == Mnemonic::Stp))
        .ok_or(bad)?
        + start;
    let regs = |i: usize| [0, 1].map(|n| b[i].register(n).map(|r| r.num()));
    if regs(pair + 1) != [Some(21), Some(22)]
        || regs(pair) != [Some(8), Some(9)]
        || objc::arm_pointer(&b[..pair], 8) != Some(o.keys[0])
        || objc::arm_pointer(&b[..pair], 9) != Some(o.keys[1])
        || arm64::value(&b, d, 4) != Some(2)
        || b[arm64::argument(&b, s, 0)?]
            .register(1)
            .is_none_or(|r| r.num() != 24)
        || b.get(s + 2).and_then(|q| q.branch().target) != Some(release)
    {
        return Err(bad.into());
    }
    let area = b[start].address..b[s + 2].address + 4;
    if b.iter().any(|q| {
        !area.contains(&q.address)
            && q.branch()
                .target
                .is_some_and(|t| (area.start + 1..area.end).contains(&t))
    }) {
        return Err("通知字典中存在额外入口".into());
    }
    let mut c = arm64::Assembler::new(area.start as usize);
    let keys = o.keys[0];
    let meta = o.metadata;
    dynasm!(c;.arch aarch64
        ; adrp x1,extern (keys&!4095) as usize;add x1,x1,(keys&4095) as u32;ldp x8,x0,[x1];stp x8,x0,[sp]
        ; bl extern o.get as usize
        ; adrp x8,extern (meta&!4095) as usize;add x8,x8,(meta&4095) as u32
        ; stp x8,x21,[sp,16];stp x23,x0,[sp,32]
        ; cmp x0,0;mov w4,2;cinc w4,w4,ne
        ; add x2,sp,24;mov x3,sp
    );
    if call == o.send {
        let class = objc::arm_pointer(&b[..d], 0).ok_or(bad)?;
        let selector = objc::arm_pointer(&b[..d], 1).ok_or(bad)?;
        dynasm!(c;.arch aarch64;adrp x8,extern (class&!4095) as usize;ldr x0,[x8,(class&4095) as u32]
            ;adrp x8,extern (selector&!4095) as usize;ldr x1,[x8,(selector&4095) as u32]);
    }
    dynasm!(c;.arch aarch64;bl extern call as usize;mov x2,x0;mov x0,x24);
    if setter == o.send {
        let selector = objc::arm_pointer(&b[..s], 1).ok_or(bad)?;
        dynasm!(c;.arch aarch64;adrp x8,extern (selector&!4095) as usize;ldr x1,[x8,(selector&4095) as u32]);
    }
    dynasm!(c;.arch aarch64;bl extern setter as usize);
    Ok(Fields {
        area,
        construct: b[d].address,
        code: c.finalize()?,
    })
}
