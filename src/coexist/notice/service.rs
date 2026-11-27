use super::*;
use crate::image::{ExceptionSite, arm64};

const CENTER: &str = "currentNotificationCenter";
const DELEGATE: &str = "setDelegate:";
const AUTHORIZE: &str = "requestAuthorizationWithOptions:completionHandler:";

struct Init {
    area: Range<u64>,
    bytes: Vec<u8>,
    states: Vec<(u64, u64)>,
}

pub(super) fn prepare(image: &Image<'_>, origin: &Origin, imports: &Symbols) -> Result<Vec<Edit>> {
    let chains = image.chained_pointers()?;
    let root = objc::method(image, chains, c"MMNotificationService", c"init")?;
    let key = image.pointers()?[&origin.keys[0]];
    let (start, s) = image.section("__stubs")?;
    let stubs = start..start + s.len() as u64;
    let arm = image.architecture() == object::Architecture::Aarch64;
    let release = objc::import(imports, &stubs, "_objc_release", arm)?;
    let owned = objc::import(imports, &stubs, "_objc_retainAutoreleasedReturnValue", true)?;
    let Init {
        area,
        mut bytes,
        states,
    } = if arm {
        arm_init(
            image,
            &root,
            origin,
            key,
            release,
            owned,
            objc::import(imports, &stubs, "_objc_retain", true)?,
        )?
    } else {
        x64_init(image, &root, origin, key, release, owned)?
    };
    let room = usize::try_from(area.end - area.start)?;
    if bytes.len() > room {
        return Err(format!("通知服务初始化需要 {} 字节，可用 {room}", bytes.len()).into());
    }
    if arm {
        while bytes.len() < room {
            bytes.extend(0xd503201fu32.to_le_bytes());
        }
    } else {
        bytes.resize(room, 0x90);
    }
    let rows = image.exception_sites(root.start)?;
    if rows.iter().any(|r| area.contains(&r.landing)) {
        return Err("通知初始化包含异常清理入口".into());
    }
    let mut parts: Vec<(Range<u64>, u64, u64)> = Vec::new();
    let mut add = |r: Range<u64>, l: u64, a: u64| {
        if !r.is_empty() {
            if let Some((p, pl, pa)) = parts.last_mut()
                && p.end == r.start
                && *pl == l
                && *pa == a
            {
                p.end = r.end;
            } else {
                parts.push((r, l, a));
            }
        }
    };
    for row in &rows {
        add(
            row.range.start..row.range.end.min(area.start),
            row.landing,
            row.action,
        );
    }
    for (i, &(pc, site)) in states.iter().enumerate() {
        let row = rows
            .iter()
            .find(|r| r.range.contains(&site))
            .ok_or("找不到通知服务的调用清理状态")?;
        add(
            pc..states.get(i + 1).map_or(area.end, |s| s.0),
            row.landing,
            row.action,
        );
    }
    for row in &rows {
        add(
            row.range.start.max(area.end)..row.range.end,
            row.landing,
            row.action,
        );
    }
    let start = image.offset(area.start)?;
    Ok(vec![
        Edit {
            range: start..start + room,
            bytes,
        },
        ExceptionSite::table(
            root.start,
            rows[0].record.start..rows.last().unwrap().record.end,
            parts,
        )?,
    ])
}

fn x64_init(
    image: &Image<'_>,
    root: &Range<u64>,
    o: &Origin,
    key: u64,
    release: u64,
    owned: u64,
) -> Result<Init> {
    use iced_x86::{Code, Instruction, Mnemonic, Register::*, code_asm::*};
    let b = image.instructions(root)?;
    let bad = "通知中心的登记流程不匹配";
    let selectors = |n| objc::selectors(image, image.chained_pointers()?, n);
    let pos = |s: &[u64]| {
        unique(
            b.iter().enumerate().filter_map(|(i, q)| {
                (q.is_ip_rel_memory_operand() && s.contains(&q.ip_rel_memory_address()))
                    .then_some(i)
            }),
            "通知服务方法",
        )
    };
    let d = pos(&selectors(DELEGATE)?)?;
    let a = pos(&selectors(AUTHORIZE)?)?;
    let sites: Vec<_> = b[..a]
        .iter()
        .enumerate()
        .filter_map(|(i, q)| {
            (q.mnemonic() == Mnemonic::Call
                && q.is_ip_rel_memory_operand()
                && q.ip_rel_memory_address() == o.send)
                .then_some(i)
        })
        .collect();
    let [first, delegate, second] = sites[..] else {
        return Err(bad.into());
    };
    let authorization = b[a..]
        .iter()
        .position(|q| q.mnemonic() == Mnemonic::Call)
        .ok_or(bad)?
        + a;
    if !(first < d && d < delegate && delegate < second && second < a)
        || b[authorization].ip_rel_memory_address() != o.send
    {
        return Err(bad.into());
    }
    let center = selectors(CENTER)?;
    let class = crate::image::argument(&b, first, RDI)?;
    let sel = crate::image::argument(&b, first, RSI)?.op1_register();
    if !class.is_ip_rel_memory_operand()
        || crate::image::argument(&b, second, RDI)?.ip_rel_memory_address()
            != class.ip_rel_memory_address()
        || sel != R12
        || crate::image::argument(&b, second, RSI)?.op1_register() != sel
        || !b[..first].iter().any(|q| {
            q.op0_register() == sel
                && q.is_ip_rel_memory_operand()
                && center.contains(&q.ip_rel_memory_address())
        })
    {
        return Err(bad.into());
    }
    for cp in [first, second] {
        if b[cp + 2].near_branch_target() != owned
            || b[cp + 3].op0_register() != R14
            || b[cp + 3].op1_register() != RAX
        {
            return Err(bad.into());
        }
    }
    for cp in [delegate, authorization] {
        if b[cp + 1].op0_register() != RDI
            || b[cp + 1].op1_register() != R14
            || !b[cp + 2].is_ip_rel_memory_operand()
            || b[cp + 2].ip_rel_memory_address() != release
        {
            return Err(bad.into());
        }
    }
    let area = b[first].next_ip()..b[authorization + 2].next_ip();
    if b.iter().any(|q| {
        !area.contains(&q.ip())
            && (q.is_jcc_short_or_near() || q.is_jmp_short_or_near())
            && (area.start + 1..area.end).contains(&q.near_branch_target())
    }) {
        return Err(bad.into());
    }
    let rip = super::super::relative;
    let mut c = CodeAssembler::new(64)?;
    let mut ready = c.create_label();
    c.mov(r14, rax)?;
    c.add_instruction(Instruction::with2(Code::Lea_r64_m, RDX, rip(key))?)?;
    c.xor(edi, edi)?;
    c.call(o.identifier.start)?;
    c.xchg(rdi, rax)?;
    c.add_instruction(Instruction::with2(Code::Lea_r64_m, RAX, rip(key))?)?;
    let mut swap = Instruction::with2(Code::Cmpxchg_rm64_r64, rip(o.keys[0]), RDI)?;
    swap.set_has_lock_prefix(true);
    c.add_instruction(swap)?;
    c.je(ready)?;
    c.add_instruction(Instruction::with1(Code::Call_rm64, rip(release))?)?;
    c.set_label(&mut ready)?;
    for &i in &[delegate, authorization] {
        let from = if i == delegate { first + 4 } else { second + 4 };
        for q in &b[from..=i] {
            if q.mnemonic() == Mnemonic::Mov && q.op0_register() == RDI && q.op1_register() == RAX {
                c.mov(rdi, r14)?;
            } else {
                c.add_instruction(*q)?;
            }
        }
    }
    Ok(Init {
        states: vec![(area.start, b[first].ip())],
        bytes: c.assemble(area.start)?,
        area,
    })
}

fn arm_init(
    image: &Image<'_>,
    root: &Range<u64>,
    o: &Origin,
    key: u64,
    release: u64,
    owned: u64,
    retain: u64,
) -> Result<Init> {
    use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
    use exarmo_aarch64::{Mnemonic, Operand};
    let b = arm64::instructions(image, root)?;
    let bad = "通知中心的登记寄存器不匹配";
    let sites = |s| -> Result<Vec<usize>> {
        let slots = objc::selectors(image, image.chained_pointers()?, s)?;
        Ok((0..b.len())
            .filter(|&i| {
                objc::arm_selector(image, &b, i, o.send)
                    .or_else(|| {
                        if b[i].branch().target != Some(o.send) {
                            return None;
                        }
                        let pass = arm64::argument(&b, i, 1).ok()?;
                        let r = b[pass].register(1)?.num();
                        if b[pass].mnemonic() != Mnemonic::Mov || !(19..29).contains(&r) {
                            return None;
                        }
                        let def = b[..pass].iter().rposition(|q| q.writes(r))?;
                        if b[def + 1..pass]
                            .iter()
                            .any(|q| q.branch().target.is_some() && q.mnemonic() != Mnemonic::Bl)
                        {
                            return None;
                        }
                        objc::arm_pointer(&b[..=def], r)
                    })
                    .is_some_and(|p| slots.contains(&p))
            })
            .collect())
    };
    let cs = sites(CENTER)?;
    let [first, second, ..] = cs[..] else {
        return Err(bad.into());
    };
    let d = unique(sites(DELEGATE)?.into_iter(), DELEGATE)?;
    let a = unique(sites(AUTHORIZE)?.into_iter(), AUTHORIZE)?;
    let arr = unique(
        sites("arrayWithObjects:count:")?.into_iter(),
        "通知操作数组",
    )?;
    if !(first < d && d < second && second < a && a < arr)
        || b[first].branch().target != b[second].branch().target
        || b[d + 1].word != 0xaa1503e0
        || b[a + 1].word != 0xaa1503e0
        || [d + 2, a + 2]
            .iter()
            .any(|&i| b[i].branch().target != Some(release))
        || [first + 2, second + 2, arr + 2]
            .iter()
            .any(|&i| b[i].branch().target != Some(owned))
        || [first + 3, second + 3]
            .iter()
            .any(|&i| b[i].word != 0xaa0003f5)
    {
        return Err(bad.into());
    }
    let area = b[first].address + 4..b[arr + 2].address + 4;
    if b.iter().any(|q| {
        !area.contains(&q.address)
            && q.branch()
                .target
                .is_some_and(|t| (area.start + 1..area.end).contains(&t))
    }) {
        return Err(bad.into());
    }
    let mut c = arm64::Assembler::new(area.start as usize);
    let var = o.keys[0];
    let mut states = vec![(area.start, b[first].address)];
    dynasm!(c;.arch aarch64;mov x21,x0;adrp x24,extern (key&!4095) as usize;add x24,x24,(key&4095) as u32
        ;mov x2,x24;mov x0,xzr;bl extern o.identifier.start as usize
        ;adrp x8,extern (var&!4095) as usize;add x8,x8,(var&4095) as u32;mov x9,x24
        ;casal x9,x0,[x8];cmp x9,x24;b.eq >ready;bl extern release as usize
        ;ready:;mov x0,x21);
    let emit = |c: &mut arm64::Assembler, q: arm64::Op| -> Result<()> {
        if q.mnemonic() == Mnemonic::Bl {
            let t = q.branch().target.ok_or(bad)?;
            dynasm!(c;.arch aarch64;bl extern t as usize);
        } else if let Some(p) = q.instruction.operands().iter().find_map(|v| match v {
            Operand::Label { offset, pc } => Some(pc.target(q.address, *offset, 64)),
            _ => None,
        }) {
            let r = q.register(0).ok_or(bad)?.num();
            #[allow(clippy::useless_conversion)]
            match q.mnemonic() {
                Mnemonic::Adrp => dynasm!(c;.arch aarch64;adrp X(r),extern p as usize),
                Mnemonic::Adr => dynasm!(c;.arch aarch64;adr X(r),extern p as usize),
                _ => return Err(bad.into()),
            }
        } else {
            c.push_u32(q.word);
        }
        Ok(())
    };
    for &q in &b[first + 4..=d] {
        emit(&mut c, q)?;
    }
    dynasm!(c;.arch aarch64;mov x0,x21);
    for &q in &b[second + 4..=a] {
        emit(&mut c, q)?;
    }
    for i in a + 3..=arr + 2 {
        let q = b[i];
        if q.word == 0xaa1d03fd && b[i + 1].branch().target == Some(owned) {
            continue;
        }
        if q.branch().target == Some(owned) {
            dynasm!(c;.arch aarch64;bl extern retain as usize);
        } else {
            if q.mnemonic() == Mnemonic::Bl {
                states.push((area.start + c.offset().0 as u64, q.address));
            }
            emit(&mut c, q)?;
        }
    }
    Ok(Init {
        area,
        bytes: c.finalize()?,
        states,
    })
}
