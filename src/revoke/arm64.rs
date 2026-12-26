use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use dynasmrt::{DynasmApi, DynasmLabelApi, dynasm};
use niceasm::aarch64::{
    Code, Condition, FlowKind, Mnemonic, ModifierKind, Offset, Operand, Record, Register,
    RegisterClass,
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
        .filter(|(_, op)| op.call_target() == Some(deletion))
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
            op.call_target()?;
            Some((
                index,
                pointer(&root, index, 1).ok()?,
                pointer(&root, index, 8).ok()?,
            ))
        })
        .ok_or("找不到撤回提示入库调用")?;
    let success = (added + 1..root.len())
        .find(|&index| {
            root[index].mnemonic() == Mnemonic::CBZ
                && root[index - 1].mnemonic() == Mnemonic::LDR
                && root[index - 1]
                    .register(0)
                    .is_some_and(|r| r.class() == RegisterClass::W)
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
            .filter(|(_, op)| op.call_target() == Some(found[SESSION].start))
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
    let added_target = root[added]
        .instruction()
        .branch_target()
        .ok_or("找不到提示入库目标")?;
    let added_function = image.function(added_target)?.ok_or("找不到提示入库函数")?;
    let mut bridges = BTreeSet::new();
    for (_, target) in image.calls(&added_function)? {
        let Some(function) = image.function(target)? else {
            continue;
        };
        if instructions(image, &function)?
            .iter()
            .any(|op| op.instruction().branch_target() == Some(found[ADD].start))
        {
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
        .position(|op| op.call_target().is_some())
        .ok_or("撤回函数缺少调用")?;
    let output = unique(
        root[..first_call]
            .iter()
            .filter_map(|op| {
                (op.mnemonic() == Mnemonic::MOV
                    && op.instruction().code() == Code::ORR_64_LOG_SHIFT
                    && op.reg(1) == Some(8))
                .then_some(op.reg(0)?)
            })
            .collect(),
        "撤回输出寄存器",
    )?;
    let (flag, cleanup) = unique(
        (success..root.len() - 1)
            .filter_map(|index| {
                let op = root[index];
                let slot = op.memory()?;
                (op.mnemonic() == Mnemonic::STRB
                    && slot.base == output
                    && pointer(&root, index + 2, 0).is_ok_and(|slot| slot == tip)
                    && root[index + 1].reg(0) == Some(0))
                .then_some((slot.offset, root[index + 1].ip()))
            })
            .collect(),
        "撤回提示结果清理",
    )?;
    let start = root[success]
        .instruction()
        .branch_target()
        .ok_or("找不到提示入库失败分支")?;
    let end = root
        .iter()
        .find(|op| {
            op.ip() > start
                && op.instruction().flow().kind == FlowKind::DirectJump
                && !op.instruction().flow().conditional
                && op
                    .instruction()
                    .branch_target()
                    .is_some_and(|target| target < start)
        })
        .ok_or("找不到提示入库失败处理结束位置")?
        .ip()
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
        let a = root[i].ip();
        let mut br = Assembler::new(a as usize);
        dynasm!(br; .arch aarch64; b extern dest as usize);
        patch(image, a..a + 4, br)
    };
    let mut actions = Vec::new();
    for &i in &deletes {
        let dispatch = start + code.offset().0 as u64;
        let resume = root[i].ip() as usize + 4;
        {
            let args = [
                argument(&root, i, 0)?,
                argument(&root, i, 1)?,
                argument(&root, i, 2)?,
            ];
            if args[0] + 3 != i || args[1] != args[0] + 1 || args[2] != args[1] + 1 {
                return Err("无法识别撤回删除参数顺序".into());
            }
            let a = root[args[0]].ip();
            let mut test = Assembler::new(a as usize);
            original.address(&mut test, 0);
            dynasm!(test; .arch aarch64; bl extern own as usize; tbz w0,0,extern resume; b extern dispatch as usize);
            edits.push(patch(image, a..resume as u64, test)?);
            for op in &root[args[0]..i] {
                code.push_u32(op.word());
            }
            let addr = start + code.offset().0 as u64;
            actions.push((addr..addr + 4, root[i].ip()));
            dynasm!(code; .arch aarch64; bl extern deletion as usize; b extern resume);
        }
    }

    let serializers = functions(TIME.trim_end_matches('\0'), symbols, references);
    let serializer = unique(
        root.iter()
            .filter_map(Op::call_target)
            .filter(|target| serializers.contains_key(target))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        "撤回提示序列化函数",
    )?;
    let serialized = root
        .iter()
        .rposition(|op| op.call_target() == Some(serializer))
        .ok_or("找不到提示序列化调用")?;
    let jump = (serialized + 1..ordinary)
        .find(|&index| {
            root[index].instruction().flow().kind == FlowKind::DirectJump
                && !root[index].instruction().flow().conditional
                && root[index]
                    .instruction()
                    .branch_target()
                    .is_some_and(|target| {
                        target > root[serialized].ip() && target < root[ordinary].ip()
                    })
        })
        .ok_or("找不到图片组信息汇合位置")?;
    let continuation = root[jump]
        .instruction()
        .branch_target()
        .ok_or("找不到图片组信息延续位置")?;
    let nil = root
        .iter()
        .position(|op| {
            op.ip() + 4 == continuation
                && op.mnemonic() == Mnemonic::STP
                && [op.register(0), op.register(1)]
                    .iter()
                    .all(|reg| *reg == Some(Register::XZR))
        })
        .ok_or("找不到空图片组信息位置")?;
    let guard = unique(
        root.iter()
            .enumerate()
            .filter(|(_, op)| {
                op.mnemonic() == Mnemonic::CBZ
                    && op.instruction().branch_target() == Some(root[nil].ip())
            })
            .map(|(index, _)| index)
            .collect(),
        "图片组信息继承条件",
    )?;
    let group = root[guard - 1];
    if group.mnemonic() != Mnemonic::LDR
        || group.register(0) != root[guard].register(0)
        || root[guard - 2].call_target().is_none()
    {
        return Err("无法识别图片组信息读取".into());
    }
    let flag = unread[argument(&unread, session, 5)?];
    let mut replacement = Assembler::new(flag.ip() as usize);
    dynasm!(replacement; .arch aarch64; mov w5, 1);
    edits.push(patch(image, flag.ip()..flag.ip() + 4, replacement)?);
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
            .filter_map(|(i, o)| (o.call_target() == Some(bridge)).then_some(i))
            .collect(),
        "撤回入库调用",
    )?;
    for (original, new) in [(1, 2), (2, 1)] {
        let op = caller[argument(&caller, pos, original)?];
        if op.mnemonic() != Mnemonic::MOV || op.reg(0) != Some(original) {
            return Err("入库参数不是寄存器传递".into());
        }
        let mut write = Assembler::new(op.ip() as usize);
        write.push_u32((op.word() & !31) | new);
        edits.push(patch(image, op.ip()..op.ip() + 4, write)?);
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
                let slot = op.adjustment()?;
                (op.mnemonic() == Mnemonic::ADD
                    && op.register(0) == Some(Register::X1)
                    && !matches!(slot.base, 29 | 31)
                    && serialized_body.iter().any(|load| {
                        load.mnemonic() == Mnemonic::LDRSB && load.memory() == Some(slot.add(23))
                    }))
                .then_some(u32::try_from(slot.offset).ok()?)
            })
            .collect(),
        "撤回提示文字字段",
    )?;
    let gate = start + code.offset().0 as u64;
    edits.push(origin(guard - 1, gate)?);
    code.push_u32(root[nil].word());
    original.address(&mut code, 0);
    let group_call = start + code.offset().0 as u64;
    dynasm!(code; .arch aarch64; bl extern own as usize; tbz w0,0,>peer);
    code.push_u32(group.word());
    dynasm!(code; .arch aarch64; b extern root[guard].ip() as usize; peer:);
    dynasm!(code; .arch aarch64
        ; str wzr,[sp,(tip.offset+local) as u32]
        ; ldr x8,[sp,(tip.offset+server) as u32]; add x8,x8,1; str x8,[sp,(tip.offset+server) as u32]
    );
    source.load(&mut code, 0);
    dynasm!(code; .arch aarch64
        ; add x0,x0,field; mov x1,0; adr x2,extern prefix as usize; mov x3,PREFIX.len() as u64; bl extern insert as usize
        ; b extern root[argument(&root,serialized,0)?.min(argument(&root,serialized,8)?)].ip() as usize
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

    actions.push((group_call..start + used as u64 - 4, root[serialized].ip()));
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
                op.mnemonic() == Mnemonic::CMP
                    && op.register(0).is_some_and(|register| {
                        argument(&code, index, register.number()).is_ok_and(|index| {
                            code[index].mnemonic() == Mnemonic::LDR
                                && code[index]
                                    .register(0)
                                    .is_some_and(|r| r.class() == RegisterClass::W)
                                && code[index].memory().is_some_and(|slot| slot.base == 0)
                        })
                    })
                    && op
                        .register(1)
                        .and_then(|register| value(&code, index, register.number()))
                        == Some(10000)
                    && code
                        .get(index + 1)
                        .is_some_and(|op| op.condition() == Some(Condition::Eq))
            }) {
                found.insert(entry);
            }
            if !code.iter().any(|op| op.call_target().is_some()) {
                pending.extend(
                    code.iter()
                        .filter(|op| {
                            op.instruction().flow().kind == FlowKind::DirectJump
                                && !op.instruction().flow().conditional
                        })
                        .filter_map(|op| op.instruction().branch_target())
                        .filter(|target| !function.contains(target)),
                );
            }
        }
    }
    unique(found.into_iter().collect(), "原生发送者判定")
}

fn parser(image: &Image<'_>, code: &[Record], tip: Slot) -> Result<u64> {
    let mut found = BTreeSet::new();
    for (index, op) in code.iter().enumerate() {
        let Some(target) = op.call_target() else {
            continue;
        };
        if !pointer(code, index, 0).is_ok_and(|slot| slot == tip) {
            continue;
        }
        let Some(function) = image.function(target)? else {
            continue;
        };
        let body = instructions(image, &function)?;
        if body.iter().filter(|op| op.call_target().is_some()).count() == 1
            && body
                .iter()
                .any(|op| op.instruction().flow().kind == FlowKind::IndirectJump)
        {
            found.insert(target);
        }
    }
    unique(found.into_iter().collect(), "原生消息内容解析函数")
}

fn receiver(body: &[Record], parameter: u8) -> Result<u8> {
    let first = body
        .iter()
        .position(|op| op.call_target().is_some())
        .ok_or("函数缺少调用")?;
    unique(
        body[..first]
            .iter()
            .filter_map(|op| {
                (op.mnemonic() == Mnemonic::MOV
                    && op.instruction().code() == Code::ORR_64_LOG_SHIFT
                    && op.reg(1) == Some(parameter))
                .then_some(op.reg(0)?)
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
                part[0].mnemonic() == Mnemonic::LDR
                    && part[1].mnemonic() == Mnemonic::LDR
                    && part[0]
                        .register(0)
                        .is_some_and(|r| r.class() == RegisterClass::W)
                    && part[1]
                        .memory()
                        .is_some_and(|slot| slot.offset == message.local)
                    && part[2].mnemonic() == Mnemonic::CMP
                    && part[2].register(0) == part[0].register(0)
                    && part[2].register(1) == part[1].register(0)
                    && part[3].condition() == Some(Condition::Hi)
            })
            .collect(),
        "撤回摘要的消息编号比较",
    )?;
    let notify = unique(
        body.iter()
            .enumerate()
            .filter(|(_, op)| op.call_target() == Some(update))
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
                op.ip() > body[notify].ip()
                    && op.mnemonic() == Mnemonic::LDR
                    && op.reg(0) == Some(receiver)
                    && op.memory()
                        == Some(Slot {
                            base: incoming,
                            offset: message.server,
                        })
            })
            .collect(),
        "撤回群信息更新入口",
    )?;
    let end = compare[3]
        .instruction()
        .branch_target()
        .ok_or("找不到摘要处理延续位置")?;
    let call = body
        .iter()
        .rfind(|op| op.ip() < end && op.call_target().is_some())
        .ok_or("找不到摘要内容处理调用")?;
    let sites = image.exception_sites(function.start)?;
    let site = sites
        .iter()
        .find(|site| site.range.contains(&call.ip()) && site.landing != 0)
        .ok_or("找不到摘要对象的异常清理状态")?;
    let start = end - 24;
    let mut code = Assembler::new(start as usize);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(code; .arch aarch64; mov x0, X(receiver));
    }
    code.push_u32(continuation.word());
    session.add(24).store(&mut code, receiver);
    session.address(&mut code, 1);
    let call = start + code.offset().0 as u64;
    if !site.range.contains(&call) || !site.range.contains(&(call + 3)) {
        return Err("摘要刷新调用超出异常清理范围".into());
    }
    dynasm!(code; .arch aarch64; bl extern refresh as usize; b extern (continuation.ip() + 4) as usize);
    let mut edits = vec![patch(image, start..end, code)?];
    let mut code = Assembler::new(compare[0].ip() as usize);
    dynasm!(code; .arch aarch64; b extern end as usize);
    edits.push(patch(image, compare[0].ip()..compare[3].ip() + 4, code)?);
    let mut code = Assembler::new(continuation.ip() as usize);
    dynasm!(code; .arch aarch64; b extern start as usize);
    edits.push(patch(
        image,
        continuation.ip()..continuation.ip() + 4,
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

fn comparisons(body: &[Record]) -> Vec<Comparison> {
    let mut found = Vec::new();
    for (index, part) in body.windows(5).enumerate() {
        if part[0].call_target().is_none()
            || part[1].mnemonic() != Mnemonic::LDR
            || part[2].mnemonic() != Mnemonic::LDR
            || !part[1]
                .register(0)
                .is_some_and(|r| r.class() == RegisterClass::X)
            || !part[1].memory().is_some_and(|slot| slot.base == 0)
            || part[1].memory().map(|slot| slot.offset) != part[2].memory().map(|slot| slot.offset)
            || part[3].mnemonic() != Mnemonic::CMP
            || part[3].register(0) != part[1].register(0)
            || part[3].register(1) != part[2].register(0)
            || part[4].instruction().flow().kind != FlowKind::DirectJump
            || !matches!(part[4].condition(), Some(Condition::Eq | Condition::Ne))
        {
            continue;
        }
        let second = (index + 5..body.len())
            .find(|&other| body[other].call_target() == part[0].instruction().branch_target());
        let Some(second) = second else {
            continue;
        };
        let Some(order) = (second + 1..body.len())
            .find(|&other| matches!(body[other].condition(), Some(Condition::Ls | Condition::Hi)))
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
                part[0].mnemonic() == Mnemonic::LDR
                    && part[0]
                        .register(0)
                        .is_some_and(|r| r.class() == RegisterClass::W)
                    && part[0].memory().is_some_and(|slot| slot.base == 0)
                    && part[1].mnemonic() == Mnemonic::LDR
                    && part[1]
                        .register(0)
                        .is_some_and(|r| r.class() == RegisterClass::W)
                    && part[1].memory().is_some_and(|slot| slot.base == incoming)
                    && part[0].memory().map(|slot| slot.offset)
                        == part[1].memory().map(|slot| slot.offset)
                    && part[2].mnemonic() == Mnemonic::CMP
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
        .rposition(|op| op.call_target().is_some())
        .ok_or("找不到视图项类型转换")?;

    let transferred = argument(&body, cast, 2)?;
    let r = body[transferred].reg(1).ok_or("找不到消息视图类型寄存器")?;
    let def = argument(&body, transferred, r)?;
    let view_type = image.literal(
        &(body[def.checked_sub(1).ok_or("找不到消息视图类型页地址")?].ip()..function.end),
        body[def + 1].ip(),
        usize::from(r),
    )?;
    let wide = image.imports()?.remove("_wmemchr").unwrap_or_default();
    let mut accessors = BTreeSet::new();
    for candidate in references.get(view_type).ok_or("找不到消息视图类型引用")? {
        let code = instructions(image, candidate)?;
        let tests = code
            .iter()
            .enumerate()
            .filter(|(_, o)| {
                o.instruction()
                    .branch_target()
                    .is_some_and(|a| wide.contains(&a))
            })
            .collect::<Vec<_>>();
        if tests.len() == 2 && tests.iter().all(|(i, _)| value(&code, *i, 2) == Some(4)) {
            accessors.insert(candidate.start);
        }
        let masks: Vec<_> = code
            .windows(3)
            .enumerate()
            .filter(|&(_index, part)| {
                part[0].mnemonic() == Mnemonic::LSL
                    && part[1].mnemonic() == Mnemonic::AND
                    && part[2].mnemonic() == Mnemonic::CCMP
                    && part[1].register(1) == part[0].register(0)
            })
            .map(|(index, part)| {
                part[1]
                    .register(2)
                    .and_then(|register| value(&code, index + 1, register.number()))
            })
            .collect();
        if let [Some(first), Some(last)] = masks[..]
            && first == last
            && code
                .iter()
                .any(|op| op.call_target() == body[cast].instruction().branch_target())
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
            .rposition(|op| op.call_target().is_some())
            .ok_or("找不到视图项类型转换")?;
        let start = argument(&body, cast, 0)?;
        let object = body[cast + 1..comparison.call]
            .iter()
            .find(|op| op.mnemonic() == Mnemonic::STR && op.reg(0) == Some(0))
            .and_then(|op| op.memory())
            .ok_or("找不到消息视图共享对象")?;
        let copied = body[cast + 1..comparison.call]
            .iter()
            .find(|op| {
                op.mnemonic() == Mnemonic::STP
                    && op.reg(0) == Some(0)
                    && op
                        .register(1)
                        .is_some_and(|register| register.number() != 31)
            })
            .ok_or("找不到消息视图共享对象副本")?;
        let copy = copied.memory().ok_or("找不到消息视图共享对象副本位置")?;
        let increment = body[cast + 1..comparison.call]
            .iter()
            .find(|op| op.ip() > copied.ip() && op.mnemonic() == Mnemonic::LDADD)
            .ok_or("找不到消息视图引用计数")?;
        let counter = increment.memory().ok_or("找不到消息视图引用计数地址")?.base;
        let absent = body[cast + 1..comparison.call]
            .iter()
            .find(|op| op.mnemonic() == Mnemonic::CBZ && op.reg(0) == Some(0))
            .and_then(|op| op.instruction().branch_target())
            .ok_or("找不到空视图项分支")?;
        let reason = body.iter().find(|op| {
            op.ip() >= absent
                && op.ip() < body[comparison.call].ip()
                && op.register(0).is_some_and(|register| {
                    value(
                        &body,
                        (op.ip() - function.start) as usize / 4 + 1,
                        register.number(),
                    ) == Some(4)
                })
                && op.mnemonic() == Mnemonic::MOV
        });
        let exit = body
            .iter()
            .filter(|op| op.ip() >= absent && op.ip() < body[comparison.call].ip())
            .find(|op| {
                op.instruction().flow().kind == FlowKind::DirectJump
                    && !op.instruction().flow().conditional
                    && op
                        .instruction()
                        .branch_target()
                        .is_some_and(|target| target > body[comparison.call].ip())
            })
            .and_then(|op| op.instruction().branch_target())
            .ok_or("找不到空视图项清理位置")?;
        let island = sites
            .iter()
            .filter(|site| site.landing == 0)
            .find_map(|site| {
                let address = site.range.start.max(body[comparison.second].ip() + 4);
                (address + 8 <= body[comparison.order].ip() + 4 && address + 4 <= site.range.end)
                    .then_some(address)
            })
            .ok_or("找不到视图访问的异常展开位置")?;
        let begin = body[start].ip();
        let getter = body[comparison.call].ip();
        let mut code = Assembler::new(begin as usize);
        object.address(&mut code, 8);
        #[allow(clippy::useless_conversion)]
        {
            dynasm!(code; .arch aarch64; mov x0, X(receiver));
        }
        let memory = body[start]
            .instruction()
            .operands()
            .find_map(|operand| match operand {
                Operand::Memory(m) => Some(m),
                _ => None,
            })
            .ok_or("找不到待比较的视图项")?;
        let base = memory.base.register.number();
        match memory.offset {
            Offset::Register(index)
                if index.register.class() == RegisterClass::X
                    && index.modifier().is_none_or(|m| m.kind == ModifierKind::Lsl) =>
            {
                let shift = index.modifier().map_or(0, |m| u32::from(m.amount));
                #[allow(clippy::useless_conversion)]
                {
                    dynasm!(code; .arch aarch64; add x1,X(base),X(index.register.number()),LSL shift);
                }
            }
            Offset::Immediate(value) => Slot {
                base,
                offset: value.signed(),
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
        code.push_u32(increment.word());
        dynasm!(code; .arch aarch64; b extern getter as usize; absent:);
        if let Some(reason) = reason {
            code.push_u32(reason.word());
            dynasm!(code; .arch aarch64; b extern exit as usize);
        }
        let compare = begin + code.offset().0 as u64;
        let eq = body[comparison.equal];
        let equal = if eq.condition() == Some(Condition::Eq) {
            eq.instruction()
                .branch_target()
                .ok_or("找不到排序相等分支")?
        } else {
            eq.ip() + 4
        };
        #[allow(clippy::useless_conversion)]
        {
            dynasm!(code; .arch aarch64; b.ne >ordered
                ; ldr w8, [x0, local as u32]; ldr w9, [XSP(incoming), local as u32]
                ; cmp w8, w9; b.eq extern equal as usize; ordered:
            );
        }
        let order = body[comparison.order];
        let target = order
            .instruction()
            .branch_target()
            .ok_or("找不到消息排序跳转目标")?;
        match order.condition() {
            Some(Condition::Ls) => dynasm!(code; .arch aarch64; b.ls extern target as usize),
            Some(Condition::Hi) => dynasm!(code; .arch aarch64; b.hi extern target as usize),
            _ => return Err("无法识别消息排序条件".into()),
        }
        dynasm!(code; .arch aarch64; b extern (order.ip() + 4) as usize);
        edits.push(patch(image, begin..getter, code)?);
        let mut code = Assembler::new(body[comparison.equal].ip() as usize);
        dynasm!(code; .arch aarch64; b extern compare as usize);
        edits.push(patch(
            image,
            body[comparison.equal].ip()..body[comparison.equal].ip() + 4,
            code,
        )?);
        let mut code = Assembler::new(island as usize);
        dynasm!(code; .arch aarch64; bl extern accessor as usize; b extern resume as usize);
        edits.push(patch(image, island..island + 8, code)?);
    }
    step.record(format!(
        "视图访问：call 0x{:08X} → call 0x{:08X}",
        body[cast]
            .instruction()
            .branch_target()
            .ok_or("找不到视图项类型转换目标")?
            - image.base(),
        accessor - image.base()
    ));
    Ok(edits)
}
