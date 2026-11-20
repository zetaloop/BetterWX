use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use exarmo_aarch64::{
    BranchKind, Cond, DynRegZr, Instruction, Mnemonic, ModifierKind, Offset, Operand, Reg,
    Shift_Lsl0_Lsl12,
};

use super::{
    ADD, Message, PREFIX, REFRESH, REVOKE, SESSION, SORT, SUMMARY, TIME, UNREAD, VIEW, unique,
};
use crate::{
    Result,
    feature::Edit,
    image::{
        Image, References, Symbols,
        arm64::{Assembler, Op, Slot, argument, instructions, patch, pointer, value},
        functions,
    },
    progress::{Progress, Step},
};

pub fn prepare(
    image: &Image<'_>,
    found: &BTreeMap<&str, Range<u64>>,
    symbols: &Symbols,
    references: &References,
    deletion: u64,
    insert: u64,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let step = progress.activity("定位消息处理");
    let root = instructions(image, &found[REVOKE])?;
    let deletes: Vec<_> = root
        .iter()
        .enumerate()
        .filter(|(_, op)| {
            op.branch().kind == BranchKind::DirectCall && op.branch().target == Some(deletion)
        })
        .map(|(index, _)| index)
        .collect();
    let mut originals = BTreeSet::new();
    let mut managers = BTreeSet::new();
    let mut ordinary = Vec::new();
    for &index in &deletes {
        managers.insert(
            root[argument(&root, index, 0)?]
                .memory()
                .ok_or("找不到撤回消息管理器位置")?,
        );
        originals.insert(pointer(&root, index, 1)?);
        if value(&root, index, 2) == Some(0) {
            ordinary.push(index);
        }
    }
    unique(managers.into_iter().collect(), "撤回消息管理器位置")?;
    let original = unique(originals.into_iter().collect(), "撤回原消息位置")?;
    let ordinary = unique(ordinary, "普通消息删除分支")?;
    let (added, tip, result) = root
        .iter()
        .enumerate()
        .skip(ordinary + 1)
        .find_map(|(index, op)| {
            if op.branch().kind != BranchKind::DirectCall {
                return None;
            }
            Some((
                index,
                pointer(&root, index, 1).ok()?,
                pointer(&root, index, 8).ok()?,
            ))
        })
        .ok_or("找不到撤回提示入库调用")?;
    let success = (added + 1..root.len())
        .find(|&index| {
            root[index].mnemonic() == Mnemonic::Cbz
                && root[index - 1].mnemonic() == Mnemonic::Ldr
                && matches!(root[index - 1].register(0), Some(Reg::W(_)))
                && root[index - 1].register(0) == root[index].register(0)
                && root[index - 1]
                    .memory()
                    .is_some_and(|slot| slot.base == tip.base && slot.offset >= tip.offset)
        })
        .ok_or("找不到提示入库结果判断")?;
    let local = root[success - 1]
        .memory()
        .ok_or("找不到提示本地编号")?
        .offset
        - tip.offset;
    let unread = instructions(image, &found[UNREAD])?;
    let session = unique(
        unread
            .iter()
            .enumerate()
            .filter(|(_, op)| {
                op.branch().kind == BranchKind::DirectCall
                    && op.branch().target == Some(found[SESSION].start)
            })
            .map(|(index, _)| index)
            .collect(),
        "撤回会话更新调用",
    )?;
    let server = unread[argument(&unread, session, 2)?]
        .memory()
        .ok_or("找不到消息服务端编号")?
        .offset;
    let message = Message { local, server };
    let own = sender(image, &found[SORT])?;
    step.finish(format!(
        "{REVOKE}；RVA 0x{:08X}\n发送者判定；RVA 0x{:08X}",
        found[REVOKE].start - image.base(),
        own - image.base()
    ));

    let step = progress.activity("准备消息保留");
    let added_target = root[added].branch().target.ok_or("找不到提示入库目标")?;
    let added_function = image.function(added_target)?.ok_or("找不到提示入库函数")?;
    let mut bridges = BTreeSet::new();
    for (_, target) in image.calls(&added_function)? {
        let Some(function) = image.function(target)? else {
            continue;
        };
        if instructions(image, &function)?.iter().any(|op| {
            op.branch().target == Some(found[ADD].start)
                && matches!(
                    op.branch().kind,
                    BranchKind::Direct | BranchKind::DirectCall
                )
        }) {
            bridges.insert(target);
        }
    }
    let bridge = unique(bridges.into_iter().collect(), "原生调用包装函数")?;
    if !references
        .get(bridge)
        .ok_or("找不到入库包装函数的引用")?
        .eq([&added_function])
    {
        return Err("入库包装函数还有其他引用".into());
    }
    let first_call = root
        .iter()
        .position(|op| op.branch().kind == BranchKind::DirectCall)
        .ok_or("撤回函数缺少调用")?;
    let output = unique(
        root[..first_call]
            .iter()
            .filter_map(|op| match op.instruction {
                Instruction::MovOrr64LogShift { Xd, Xm } if Xm.num() == 8 => Some(Xd.num()),
                _ => None,
            })
            .collect(),
        "撤回输出寄存器",
    )?;
    let (flag, cleanup) = unique(
        (success..root.len() - 1)
            .filter_map(|index| {
                let op = root[index];
                let slot = op.memory()?;
                (op.mnemonic() == Mnemonic::Strb
                    && slot.base == output
                    && pointer(&root, index + 2, 0).is_ok_and(|slot| slot == tip)
                    && root[index + 1]
                        .register(0)
                        .is_some_and(|reg| reg.num() == 0))
                .then_some((slot.offset, root[index + 1].address))
            })
            .collect(),
        "撤回提示结果清理",
    )?;
    let start = root[success]
        .branch()
        .target
        .ok_or("找不到提示入库失败分支")?;
    let end = root
        .iter()
        .find(|op| {
            op.address > start
                && op.branch().kind == BranchKind::Direct
                && !op.branch().conditional
                && op.branch().target.is_some_and(|target| target < start)
        })
        .ok_or("找不到提示入库失败处理结束位置")?
        .address
        + 4;
    let prefix = end - (PREFIX.len() as u64).next_multiple_of(4);
    let mut code = Assembler::new(start as usize);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; strb wzr, [XSP(output), flag as u32]; b extern cleanup as usize);
    }
    let mut edits = Vec::new();
    if tip.base != 31 {
        return Err("撤回提示对象未使用栈指针寻址".into());
    }
    let origin = |i: usize, dest: u64| -> Result<Edit> {
        let a = root[i].address;
        let mut br = Assembler::new(a as usize);
        dynasm!(br; .arch aarch64; b extern dest as usize);
        patch(image, a..a + 4, br)
    };
    let mut actions = Vec::new();
    for &i in &deletes {
        let dispatch = start + code.offset().0 as u64;
        let resume = root[i].address as usize + 4;
        {
            let args = [
                argument(&root, i, 0)?,
                argument(&root, i, 1)?,
                argument(&root, i, 2)?,
            ];
            if args[0] + 3 != i || args[1] != args[0] + 1 || args[2] != args[1] + 1 {
                return Err("无法识别撤回删除参数顺序".into());
            }
            let a = root[args[0]].address;
            let mut test = Assembler::new(a as usize);
            original.address(&mut test, 0);
            dynasm!(test; .arch aarch64; bl extern own as usize; tbz w0,0,extern resume; b extern dispatch as usize);
            edits.push(patch(image, a..resume as u64, test)?);
            for op in &root[args[0]..i] {
                code.push_u32(op.word);
            }
            let addr = start + code.offset().0 as u64;
            actions.push((addr..addr + 4, root[i].address));
            dynasm!(code; .arch aarch64; bl extern deletion as usize; b extern resume);
        }
    }

    let serializers = functions(TIME.trim_end_matches('\0'), symbols, references);
    let serializer = unique(
        root.iter()
            .filter(|op| op.branch().kind == BranchKind::DirectCall)
            .filter_map(|op| op.branch().target)
            .filter(|target| serializers.contains_key(target))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "撤回提示序列化函数",
    )?;
    let serialized = root
        .iter()
        .rposition(|op| {
            op.branch().kind == BranchKind::DirectCall && op.branch().target == Some(serializer)
        })
        .ok_or("找不到提示序列化调用")?;
    let jump = (serialized + 1..ordinary)
        .find(|&index| {
            root[index].branch().kind == BranchKind::Direct
                && !root[index].branch().conditional
                && root[index].branch().target.is_some_and(|target| {
                    target > root[serialized].address && target < root[ordinary].address
                })
        })
        .ok_or("找不到图片组信息汇合位置")?;
    let continuation = root[jump]
        .branch()
        .target
        .ok_or("找不到图片组信息延续位置")?;
    let nil = root
        .iter()
        .position(|op| {
            op.address + 4 == continuation
                && op.mnemonic() == Mnemonic::Stp
                && [op.register(0), op.register(1)]
                    .iter()
                    .all(|reg| matches!(reg, Some(Reg::X(reg)) if reg.is_zr()))
        })
        .ok_or("找不到空图片组信息位置")?;
    let guard = unique(
        root.iter()
            .enumerate()
            .filter(|(_, op)| {
                op.mnemonic() == Mnemonic::Cbz && op.branch().target == Some(root[nil].address)
            })
            .map(|(index, _)| index)
            .collect(),
        "图片组信息继承条件",
    )?;
    let group = root[guard - 1];
    if group.mnemonic() != Mnemonic::Ldr
        || group.register(0) != root[guard].register(0)
        || root[guard - 2].branch().kind != BranchKind::DirectCall
    {
        return Err("无法识别图片组信息读取".into());
    }
    let flag = unread[argument(&unread, session, 5)?];
    let mut replacement = Assembler::new(flag.address as usize);
    dynasm!(replacement; .arch aarch64; mov w5, 1);
    edits.push(patch(image, flag.address..flag.address + 4, replacement)?);
    edits.extend(summary(
        image,
        &found[SUMMARY],
        &message,
        found[UNREAD].start,
        found[REFRESH].start,
    )?);

    let caller = instructions(image, &added_function)?;
    let pos = unique(
        caller
            .iter()
            .enumerate()
            .filter_map(|(i, o)| {
                (o.branch().target == Some(bridge) && o.branch().kind == BranchKind::DirectCall)
                    .then_some(i)
            })
            .collect(),
        "撤回入库调用",
    )?;
    for (original, new) in [(1, 2), (2, 1)] {
        let op = caller[argument(&caller, pos, original)?];
        if op.mnemonic() != Mnemonic::Mov || op.register(0).map(|r| r.num()) != Some(original) {
            return Err("入库参数不是寄存器传递".into());
        }
        let mut write = Assembler::new(op.address as usize);
        write.push_u32((op.word & !31) | new);
        edits.push(patch(image, op.address..op.address + 4, write)?);
    }
    let mut replacement = Assembler::new(bridge as usize);
    dynasm!(replacement; .arch aarch64; ldr w3,[x1,local as u32]; cmp w3,0; cset w3,eq; mov w4,1; b extern found[ADD].start as usize);
    edits.push(patch(
        image,
        image.function(bridge)?.ok_or("找不到入库包装函数范围")?,
        replacement,
    )?);
    step.finish(format!("发送者判定：W0 ≠ 0 → call 0x{:08X}；W0 = 0 → 保留原消息\n提示字段：localId [+{local:#x}] → 0；svrId [+{server:#x}] += 1\n{ADD}：新增记录参数 = (localId == 0)\n{UNREAD}：保留未读计数参数 → 1\n{SUMMARY}：call {REFRESH}", deletion - image.base()));

    let step = progress.activity("准备撤回提示文案");
    let source = root[argument(&root, serialized, 0)?]
        .memory()
        .ok_or("找不到撤回提示序列化来源")?;
    if pointer(&root, serialized, 8)? != result {
        return Err("无法识别提示序列化的临时结果位置".into());
    }
    let parser = parser(image, &root[..serialized], tip)?;
    let serialized_body = instructions(image, &serializers[&serializer])?;
    let field = unique(
        serialized_body
            .iter()
            .filter_map(|op| {
                let Instruction::Add64AddsubImm {
                    Xd,
                    Xn,
                    imm,
                    shift: Shift_Lsl0_Lsl12::Lsl0,
                } = op.instruction
                else {
                    return None;
                };
                (Xd.num() == 1
                    && !matches!(Xn.num(), 29 | 31)
                    && serialized_body.iter().any(|load| {
                        load.mnemonic() == Mnemonic::Ldrsb
                            && load.memory()
                                == Some(Slot {
                                    base: Xn.num(),
                                    offset: i64::from(imm) + 23,
                                })
                    }))
                .then_some(u32::from(imm))
            })
            .collect(),
        "撤回提示文字字段",
    )?;
    let gate = start + code.offset().0 as u64;
    edits.push(origin(guard - 1, gate)?);
    code.push_u32(root[nil].word);
    original.address(&mut code, 0);
    let group_call = start + code.offset().0 as u64;
    dynasm!(code; .arch aarch64; bl extern own as usize; tbz w0,0,>peer);
    code.push_u32(group.word);
    dynasm!(code; .arch aarch64; b extern root[guard].address as usize; peer:);
    dynasm!(code; .arch aarch64
        ; str wzr,[sp,(tip.offset+local) as u32]
        ; ldr x8,[sp,(tip.offset+server) as u32]; add x8,x8,1; str x8,[sp,(tip.offset+server) as u32]
    );
    source.load(&mut code, 0);
    dynasm!(code; .arch aarch64
        ; add x0,x0,field; mov x1,0; adr x2,extern prefix as usize; mov x3,PREFIX.len() as u64; bl extern insert as usize
        ; b extern root[argument(&root,serialized,0)?.min(argument(&root,serialized,8)?)].address as usize
    );
    let parsed = start + code.offset().0 as u64;
    edits.push(origin(jump, parsed)?);
    dynasm!(code; .arch aarch64; ldr w8,[sp,(tip.offset+local) as u32]; cbnz w8, extern continuation as usize);
    tip.address(&mut code, 0);
    dynasm!(code; .arch aarch64; bl extern parser as usize; b extern continuation as usize);
    if start + code.offset().0 as u64 > prefix {
        return Err(format!(
            "撤回处理需要 {} 字节，可用 {} 字节",
            code.offset().0,
            prefix - start
        )
        .into());
    }
    let used = code.offset().0;
    while start + (code.offset().0 as u64) < prefix {
        dynasm!(code; .arch aarch64; nop);
    }
    for &byte in PREFIX.as_bytes() {
        code.push(byte);
    }
    while start + (code.offset().0 as u64) < end {
        code.push(0);
    }
    let bytes = code.finalize()?;
    let offset = image.offset(start)?;
    edits.push(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    });

    actions.push((
        group_call..start + used as u64 - 4,
        root[serialized].address,
    ));
    edits.extend(super::cleanups(
        image,
        found[REVOKE].start,
        start..end,
        actions,
    )?);
    step.finish(format!(
        "RVA 0x{:08X}；{used}/{} 字节；{PREFIX}",
        start - image.base(),
        end - start
    ));
    let step = progress.activity("准备消息显示");
    edits.extend(view(image, &found[VIEW], references, &step)?);
    step.finish(format!(
        "{VIEW}；RVA 0x{:08X}；sortSeq 相等 → 比较 localId",
        found[VIEW].start - image.base()
    ));
    Ok(edits)
}

fn sender(image: &Image<'_>, function: &Range<u64>) -> Result<u64> {
    let mut found = BTreeSet::new();
    for (_, entry) in image.calls(function)? {
        let mut pending = vec![entry];
        let mut seen = BTreeSet::new();
        while let Some(address) = pending.pop() {
            if !seen.insert(address) {
                continue;
            }
            let Some(function) = image.function(address)? else {
                continue;
            };
            let code = instructions(image, &function)?;
            if code.iter().enumerate().any(|(index, op)| {
                op.mnemonic() == Mnemonic::Cmp
                    && op.register(0).is_some_and(|register| {
                        argument(&code, index, register.num()).is_ok_and(|index| {
                            code[index].mnemonic() == Mnemonic::Ldr
                                && matches!(code[index].register(0), Some(Reg::W(_)))
                                && code[index].memory().is_some_and(|slot| slot.base == 0)
                        })
                    })
                    && op
                        .register(1)
                        .and_then(|register| value(&code, index, register.num()))
                        == Some(10000)
                    && code
                        .get(index + 1)
                        .is_some_and(|op| op.condition() == Some(Cond::Eq))
            }) {
                found.insert(entry);
            }
            if !code
                .iter()
                .any(|op| op.branch().kind == BranchKind::DirectCall)
            {
                pending.extend(
                    code.iter()
                        .filter(|op| {
                            op.branch().kind == BranchKind::Direct && !op.branch().conditional
                        })
                        .filter_map(|op| op.branch().target)
                        .filter(|target| !function.contains(target)),
                );
            }
        }
    }
    unique(found.into_iter().collect(), "原生发送者判定")
}

fn parser(image: &Image<'_>, code: &[Op], tip: Slot) -> Result<u64> {
    let mut found = BTreeSet::new();
    for (index, op) in code.iter().enumerate() {
        if op.branch().kind != BranchKind::DirectCall
            || !pointer(code, index, 0).is_ok_and(|slot| slot == tip)
        {
            continue;
        }
        let target = op.branch().target.ok_or("找不到消息方法调用目标")?;
        let Some(function) = image.function(target)? else {
            continue;
        };
        let body = instructions(image, &function)?;
        if body
            .iter()
            .filter(|op| op.branch().kind == BranchKind::DirectCall)
            .count()
            == 1
            && body
                .iter()
                .any(|op| op.branch().kind == BranchKind::Indirect)
        {
            found.insert(target);
        }
    }
    unique(found.into_iter().collect(), "原生消息内容解析函数")
}

fn receiver(body: &[Op], parameter: u8) -> Result<u8> {
    let first = body
        .iter()
        .position(|op| op.branch().kind == BranchKind::DirectCall)
        .ok_or("函数缺少调用")?;
    unique(
        body[..first]
            .iter()
            .filter_map(|op| match op.instruction {
                Instruction::MovOrr64LogShift { Xd, Xm } if Xm.num() == parameter => Some(Xd.num()),
                _ => None,
            })
            .collect(),
        "原生对象寄存器",
    )
}

fn summary(
    image: &Image<'_>,
    function: &Range<u64>,
    message: &Message,
    update: u64,
    refresh: u64,
) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let compare = unique(
        body.windows(4)
            .filter(|part| {
                part[0].mnemonic() == Mnemonic::Ldr
                    && part[1].mnemonic() == Mnemonic::Ldr
                    && matches!(part[0].register(0), Some(Reg::W(_)))
                    && part[1]
                        .memory()
                        .is_some_and(|slot| slot.offset == message.local)
                    && part[2].mnemonic() == Mnemonic::Cmp
                    && part[2].register(0) == part[0].register(0)
                    && part[2].register(1) == part[1].register(0)
                    && part[3].condition() == Some(Cond::Hi)
            })
            .collect(),
        "撤回摘要的消息编号比较",
    )?;
    let notify = unique(
        body.iter()
            .enumerate()
            .filter(|(_, op)| {
                op.branch().kind == BranchKind::DirectCall && op.branch().target == Some(update)
            })
            .map(|(index, _)| index)
            .collect(),
        "撤回摘要的会话更新调用",
    )?;
    let session = pointer(&body, notify, 1)?;
    let receiver = receiver(&body, 0)?;
    let incoming = compare[1].memory().ok_or("找不到撤回消息对象")?.base;
    let continuation = unique(
        body.iter()
            .filter(|op| {
                op.address > body[notify].address
                    && op.mnemonic() == Mnemonic::Ldr
                    && op
                        .register(0)
                        .is_some_and(|register| register.num() == receiver)
                    && op.memory()
                        == Some(Slot {
                            base: incoming,
                            offset: message.server,
                        })
            })
            .collect(),
        "撤回群信息更新入口",
    )?;
    let end = compare[3].branch().target.ok_or("找不到摘要处理延续位置")?;
    let call = body
        .iter()
        .rfind(|op| op.address < end && op.branch().kind == BranchKind::DirectCall)
        .ok_or("找不到摘要内容处理调用")?;
    let sites = image.exception_sites(function.start)?;
    let site = sites
        .iter()
        .find(|site| site.range.contains(&call.address) && site.landing != 0)
        .ok_or("找不到摘要对象的异常清理状态")?;
    let start = end - 24;
    let mut code = Assembler::new(start as usize);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; mov x0, X(receiver));
    }
    code.push_u32(continuation.word);
    session.add(24).store(&mut code, receiver);
    session.address(&mut code, 1);
    let call = start + code.offset().0 as u64;
    if !site.range.contains(&call) || !site.range.contains(&(call + 3)) {
        return Err("摘要刷新调用超出异常清理范围".into());
    }
    dynasm!(code; .arch aarch64; bl extern refresh as usize; b extern (continuation.address + 4) as usize);
    let mut edits = vec![patch(image, start..end, code)?];
    let mut code = Assembler::new(compare[0].address as usize);
    dynasm!(code; .arch aarch64; b extern end as usize);
    edits.push(patch(
        image,
        compare[0].address..compare[3].address + 4,
        code,
    )?);
    let mut code = Assembler::new(continuation.address as usize);
    dynasm!(code; .arch aarch64; b extern start as usize);
    edits.push(patch(
        image,
        continuation.address..continuation.address + 4,
        code,
    )?);
    Ok(edits)
}

struct Comparison {
    call: usize,
    load: usize,
    equal: usize,
    second: usize,
    order: usize,
}

fn comparisons(body: &[Op]) -> Vec<Comparison> {
    let mut found = Vec::new();
    for (index, part) in body.windows(5).enumerate() {
        if part[0].branch().kind != BranchKind::DirectCall
            || part[1].mnemonic() != Mnemonic::Ldr
            || part[2].mnemonic() != Mnemonic::Ldr
            || !matches!(part[1].register(0), Some(Reg::X(_)))
            || !part[1].memory().is_some_and(|slot| slot.base == 0)
            || part[1].memory().map(|slot| slot.offset) != part[2].memory().map(|slot| slot.offset)
            || part[3].mnemonic() != Mnemonic::Cmp
            || part[3].register(0) != part[1].register(0)
            || part[3].register(1) != part[2].register(0)
            || part[4].branch().kind != BranchKind::Direct
            || !matches!(part[4].condition(), Some(Cond::Eq | Cond::Ne))
        {
            continue;
        }
        let second = (index + 5..body.len()).find(|&other| {
            body[other].branch().kind == BranchKind::DirectCall
                && body[other].branch().target == part[0].branch().target
        });
        let Some(second) = second else {
            continue;
        };
        let Some(order) = (second + 1..body.len())
            .find(|&other| matches!(body[other].condition(), Some(Cond::Ls | Cond::Hi)))
        else {
            continue;
        };
        if order < second + 4
            || body[order - 3].memory() != part[1].memory()
            || body[order - 2].memory() != part[2].memory()
        {
            continue;
        }
        found.push(Comparison {
            call: index,
            load: index + 1,
            equal: index + 4,
            second,
            order,
        });
    }
    found
}

fn view(
    image: &Image<'_>,
    function: &Range<u64>,
    references: &References,
    step: &Step,
) -> Result<Vec<Edit>> {
    let body = instructions(image, function)?;
    let comparisons = comparisons(&body);
    let first = comparisons.first().ok_or("找不到撤回提示的排序比较")?;
    let incoming = body[first.load + 1]
        .memory()
        .ok_or("找不到界面撤回消息")?
        .base;
    let local = unique(
        body.windows(3)
            .filter(|part| {
                part[0].mnemonic() == Mnemonic::Ldr
                    && matches!(part[0].register(0), Some(Reg::W(_)))
                    && part[0].memory().is_some_and(|slot| slot.base == 0)
                    && part[1].mnemonic() == Mnemonic::Ldr
                    && matches!(part[1].register(0), Some(Reg::W(_)))
                    && part[1].memory().is_some_and(|slot| slot.base == incoming)
                    && part[0].memory().map(|slot| slot.offset)
                        == part[1].memory().map(|slot| slot.offset)
                    && part[2].mnemonic() == Mnemonic::Cmp
                    && part[2].register(0) == part[0].register(0)
                    && part[2].register(1) == part[1].register(0)
            })
            .filter_map(|part| part[0].memory().map(|slot| slot.offset))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "界面消息本地编号",
    )?;
    let cast = body[..first.call]
        .iter()
        .rposition(|op| op.branch().kind == BranchKind::DirectCall)
        .ok_or("找不到视图项类型转换")?;

    let transferred = argument(&body, cast, 2)?;
    let r = body[transferred]
        .register(1)
        .ok_or("找不到消息视图类型寄存器")?
        .num();
    let def = argument(&body, transferred, r)?;
    let view_type = image.literal(
        &(body[def.checked_sub(1).ok_or("找不到消息视图类型页地址")?].address..function.end),
        body[def + 1].address,
        usize::from(r),
    )?;
    let wide = image.imports()?.remove("_wmemchr").unwrap_or_default();
    let mut accessors = BTreeSet::new();
    for candidate in references.get(view_type).ok_or("找不到消息视图类型引用")? {
        let code = instructions(image, candidate)?;
        let tests = code
            .iter()
            .enumerate()
            .filter(|(_, o)| o.branch().target.is_some_and(|a| wide.contains(&a)))
            .collect::<Vec<_>>();
        if tests.len() == 2 && tests.iter().all(|(i, _)| value(&code, *i, 2) == Some(4)) {
            accessors.insert(candidate.start);
        }
        let masks: Vec<_> = code
            .windows(3)
            .enumerate()
            .filter(|&(_index, part)| {
                part[0].mnemonic() == Mnemonic::Lsl
                    && part[1].mnemonic() == Mnemonic::And
                    && part[2].mnemonic() == Mnemonic::Ccmp
                    && part[1].register(1) == part[0].register(0)
            })
            .map(|(index, part)| {
                part[1]
                    .register(2)
                    .and_then(|register| value(&code, index + 1, register.num()))
            })
            .collect();
        if let [Some(first), Some(last)] = masks[..]
            && first == last
            && code.iter().any(|op| {
                op.branch().kind == BranchKind::DirectCall
                    && op.branch().target == body[cast].branch().target
            })
        {
            accessors.insert(candidate.start);
        }
    }
    let accessor = unique(accessors.into_iter().collect(), "图片组消息访问函数")?;
    let receiver = receiver(&body, 0)?;
    let sites = image.exception_sites(function.start)?;
    let mut edits = Vec::new();
    for comparison in comparisons {
        let cast = body[..comparison.call]
            .iter()
            .rposition(|op| op.branch().kind == BranchKind::DirectCall)
            .ok_or("找不到视图项类型转换")?;
        let start = argument(&body, cast, 0)?;
        let object = body[cast + 1..comparison.call]
            .iter()
            .find(|op| {
                op.mnemonic() == Mnemonic::Str
                    && op.register(0).is_some_and(|register| register.num() == 0)
            })
            .and_then(|op| op.memory())
            .ok_or("找不到消息视图共享对象")?;
        let copied = body[cast + 1..comparison.call]
            .iter()
            .find(|op| {
                op.mnemonic() == Mnemonic::Stp
                    && op.register(0).is_some_and(|register| register.num() == 0)
                    && op.register(1).is_some_and(|register| register.num() != 31)
            })
            .ok_or("找不到消息视图共享对象副本")?;
        let copy = copied.memory().ok_or("找不到消息视图共享对象副本位置")?;
        let increment = body[cast + 1..comparison.call]
            .iter()
            .find(|op| op.address > copied.address && op.mnemonic() == Mnemonic::Ldadd)
            .ok_or("找不到消息视图引用计数")?;
        let counter = increment.memory().ok_or("找不到消息视图引用计数地址")?.base;
        let absent = body[cast + 1..comparison.call]
            .iter()
            .find(|op| {
                op.mnemonic() == Mnemonic::Cbz
                    && op.register(0).is_some_and(|register| register.num() == 0)
            })
            .and_then(|op| op.branch().target)
            .ok_or("找不到空视图项分支")?;
        let reason = body.iter().find(|op| {
            op.address >= absent
                && op.address < body[comparison.call].address
                && op.register(0).is_some_and(|register| {
                    value(
                        &body,
                        (op.address - function.start) as usize / 4 + 1,
                        register.num(),
                    ) == Some(4)
                })
                && op.mnemonic() == Mnemonic::Mov
        });
        let exit = body
            .iter()
            .filter(|op| op.address >= absent && op.address < body[comparison.call].address)
            .find(|op| {
                op.branch().kind == BranchKind::Direct
                    && !op.branch().conditional
                    && op
                        .branch()
                        .target
                        .is_some_and(|target| target > body[comparison.call].address)
            })
            .and_then(|op| op.branch().target)
            .ok_or("找不到空视图项清理位置")?;
        let island = sites
            .iter()
            .filter(|site| site.landing == 0)
            .find_map(|site| {
                let address = site.range.start.max(body[comparison.second].address + 4);
                (address + 8 <= body[comparison.order].address + 4 && address + 4 <= site.range.end)
                    .then_some(address)
            })
            .ok_or("找不到视图访问的异常展开位置")?;
        let begin = body[start].address;
        let getter = body[comparison.call].address;
        let mut code = Assembler::new(begin as usize);
        object.address(&mut code, 8);
        #[allow(clippy::useless_conversion)]
        {
            dynasm!(code; .arch aarch64; mov x0, X(receiver));
        }
        let operands = body[start].instruction.operands();
        let memory = operands
            .iter()
            .find_map(|operand| {
                if let Operand::Mem(memory) = operand {
                    Some(memory)
                } else {
                    None
                }
            })
            .ok_or("找不到待比较的视图项")?;
        match memory.offset {
            Offset::Reg {
                reg: Reg::X(index) | Reg::WX(DynRegZr::X(index)),
                modifier,
            } if modifier.is_none_or(|modifier| modifier.kind == ModifierKind::Lsl) => {
                let shift = modifier.and_then(|modifier| modifier.amount).unwrap_or(0);
                #[allow(clippy::useless_conversion)]
                {
                    dynasm!(code; .arch aarch64; add x1, X(memory.base.num()), X(index.num()), LSL shift);
                }
            }
            Offset::Imm {
                value,
                mul_vl: false,
            } => Slot {
                base: memory.base.num(),
                offset: value,
            }
            .address(&mut code, 1),
            _ => return Err("无法识别视图项的索引寻址".into()),
        }
        dynasm!(code; .arch aarch64; mov w2, 0; b extern island as usize);
        let resume = begin + code.offset().0 as u64;
        object.address(&mut code, 9);
        dynasm!(code; .arch aarch64; ldp x0, x8, [x9]);
        copy.address(&mut code, 9);
        #[allow(clippy::useless_conversion)]
        {
            dynasm!(code; .arch aarch64; stp x0,x8,[x9]);
            if reason.is_none() {
                dynasm!(code;.arch aarch64; cbz x0,extern exit as usize);
            } else {
                dynasm!(code;.arch aarch64; cbz x0,>absent);
            }
            dynasm!(code; .arch aarch64; cbz x8, extern getter as usize; add XSP(counter), x8, 8);
        }
        code.push_u32(increment.word);
        dynasm!(code; .arch aarch64; b extern getter as usize; absent:);
        if let Some(reason) = reason {
            code.push_u32(reason.word);
            dynasm!(code; .arch aarch64; b extern exit as usize);
        }
        let compare = begin + code.offset().0 as u64;
        let eq = body[comparison.equal];
        let equal = if eq.condition() == Some(Cond::Eq) {
            eq.branch().target.ok_or("找不到排序相等分支")?
        } else {
            eq.address + 4
        };
        #[allow(clippy::useless_conversion)]
        {
            dynasm!(code; .arch aarch64; b.ne >ordered
                ; ldr w8, [x0, local as u32]; ldr w9, [XSP(incoming), local as u32]
                ; cmp w8, w9; b.eq extern equal as usize; ordered:
            );
        }
        let order = body[comparison.order];
        let target = order.branch().target.ok_or("找不到消息排序跳转目标")?;
        match order.condition() {
            Some(Cond::Ls) => dynasm!(code; .arch aarch64; b.ls extern target as usize),
            Some(Cond::Hi) => dynasm!(code; .arch aarch64; b.hi extern target as usize),
            _ => return Err("无法识别消息排序条件".into()),
        }
        dynasm!(code; .arch aarch64; b extern (order.address + 4) as usize);
        edits.push(patch(image, begin..getter, code)?);
        let mut code = Assembler::new(body[comparison.equal].address as usize);
        dynasm!(code; .arch aarch64; b extern compare as usize);
        edits.push(patch(
            image,
            body[comparison.equal].address..body[comparison.equal].address + 4,
            code,
        )?);
        let mut code = Assembler::new(island as usize);
        dynasm!(code; .arch aarch64; bl extern accessor as usize; b extern resume as usize);
        edits.push(patch(image, island..island + 8, code)?);
    }
    step.record(format!(
        "视图访问：call 0x{:08X} → call 0x{:08X}",
        body[cast]
            .branch()
            .target
            .ok_or("找不到视图项类型转换目标")?
            - image.base(),
        accessor - image.base()
    ));
    Ok(edits)
}
