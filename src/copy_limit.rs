use std::{collections::BTreeSet, ops::Range};

use niceasm::{aarch64, x86};
use object::{Architecture, BinaryFormat};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, Query, References, Symbols, arm64, functions, x64},
    progress::Progress,
    xlog,
};

pub const FEATURE: Feature = Feature {
    id: "no-copy-limit",
    name: "复制数量不限",
    description: "可以选中并复制超过 100 条消息",
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan: |symbols| Box::new(Scan(symbols)),
    }],
};

const SELECT: &str = "virtual mmui::BaseMessageSelectViewModel::OnItemSelected";
const COPY: &str = "mmui::MessageView::CopySelectedMessages";
const RANGE: &str = "RangeSelectBarHelper";
const MODEL: &str = "base_message_select_viewmodel.cc";
const FILTER: &str = "message_filter_util.cc";

struct Scan(Symbols);

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    xlog::methods(
        image,
        &xlog::names(image, [SELECT, COPY, RANGE, MODEL, FILTER]),
        progress,
    )
}

fn unique<T>(mut items: impl Iterator<Item = T>, name: &str) -> Result<T> {
    match (items.next(), items.next()) {
        (Some(item), None) => Ok(item),
        _ => Err(format!("无法唯一定位{name}").into()),
    }
}

impl Analysis for Scan {
    fn queries(&self, image: &Image<'_>, refs: &References) -> Vec<Query<'static>> {
        if image.format() != BinaryFormat::Pe {
            return Vec::new();
        }
        functions(SELECT, &self.0, refs)
            .keys()
            .map(|address| Query {
                name: "消息选择回调",
                bytes: address.to_le_bytes().to_vec(),
                section: None,
            })
            .collect()
    }

    fn visit(
        &mut self,
        _: &Image<'_>,
        _: &Range<u64>,
        _: &References,
        _: &Progress,
    ) -> Result<Vec<Edit>> {
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        refs: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let step = progress.activity("准备复制条数补丁");
        let [select, copy] = xlog::names(image, [SELECT, COPY]);
        let methods = |name| functions(name, &self.0, refs);
        let model = methods(MODEL);
        let selected = unique(
            methods(select)
                .keys()
                .copied()
                .filter(|k| model.contains_key(k)),
            "消息选择回调",
        )?;
        // The selection predicate precedes OnItemSelected in each message list's vtable.
        let predicates: BTreeSet<_> = if image.format() == BinaryFormat::MachO {
            let ptrs = image.pointers()?;
            ptrs.iter()
                .filter(|&(_, &f)| f == selected)
                .filter_map(|(&p, _)| ptrs.get(&(p - 8)).copied())
                .collect()
        } else {
            refs.matches(None, &selected.to_le_bytes())?
                .iter()
                .filter(|&&p| p % 8 == 0)
                .filter_map(|p| {
                    Some(u64::from_le_bytes(
                        image.data(p - 8, 8).ok()?.try_into().ok()?,
                    ))
                })
                .collect()
        };
        let check = unique(predicates.into_iter(), "单条勾选条件")?;
        let check = image.function(check)?.ok_or("找不到单条勾选函数")?;
        let copy = unique(methods(copy).values().cloned(), "复制所选消息")?;
        let filters = methods(FILTER);
        let mut calls = Vec::new();
        let targets: BTreeSet<_> = image
            .calls(&copy)?
            .into_iter()
            .map(|(_, target)| target)
            .collect();
        for (&filter, range) in filters.iter() {
            for caller in refs
                .get(filter)
                .into_iter()
                .flatten()
                .filter(|r| targets.contains(&r.start))
            {
                for (site, target) in image.calls(caller)? {
                    if target == filter {
                        calls.push((site, range));
                    }
                }
            }
        }
        let (site, filter) = unique(calls.into_iter(), "多选复制的消息筛选")?;
        let ranges = methods(RANGE);
        let edits = match image.architecture() {
            Architecture::X86_64 => x86_edits(image, &check, ranges.values(), site, filter)?,
            Architecture::Aarch64 => arm_edits(image, &check, ranges.values(), site, filter)?,
            _ => return Err("无法分析该架构的消息多选".into()),
        };
        step.finish(format!("{} 处修改", edits.len()));
        Ok(vec![Mode::enabled(edits)])
    }
}

const LIMIT: u64 = 100;
const VECTOR_LIMIT: u64 = LIMIT * 16 + 1;
// Copy shares merge-forward's mode. Consume the high bit before passing that mode on.
const COPY_MODE: u32 = 1 << 31 | 1;

fn edit(image: &Image<'_>, address: u64, bytes: Vec<u8>) -> Result<Edit> {
    let start = image.offset(address)?;
    Ok(Edit {
        range: start..start + bytes.len(),
        bytes,
    })
}

fn x86_edits<'a>(
    image: &Image<'_>,
    check: &Range<u64>,
    ranges: impl Iterator<Item = &'a Range<u64>>,
    site: u64,
    filter: &Range<u64>,
) -> Result<Vec<Edit>> {
    use x64::Op;
    use x86::{Bitness::Bits64, Block, Code, Mnemonic as M, Register as R};
    let mac = image.format() == BinaryFormat::MachO;
    let body = x64::instructions(image, check)?;
    let single = unique(
        body.array_windows()
            .filter_map(|[count, allow, cmp, branch]| {
                (count.instruction().code() == Code::CALL_NEAR_RM64
                    && allow.instruction().immediate(1) == Some(1)
                    && cmp.instruction().mnemonic() == M::CMP
                    && cmp.instruction().register(0) == Some(R::EAX)
                    && cmp.instruction().immediate(1) == Some(LIMIT)
                    && branch.instruction().code() == Code::JL_RELBRD)
                    .then_some(branch.ip())
            }),
        "单条勾选上限",
    )?;
    let mut limits = Vec::new();
    for range in ranges {
        let body = x64::instructions(image, range)?;
        for (i, op) in body.iter().enumerate() {
            if op.instruction().code() == Code::MOV_RM32_IMM32
                && op.instruction().immediate(1) == Some(LIMIT)
                && let Some(field) = op.memory()
                && field.base != R::RBP
                && field.base != R::RSP
                && body[i + 1..].iter().any(|load| {
                    load.instruction().register(0) == Some(if mac { R::ESI } else { R::EDX })
                        && load
                            .memory()
                            .is_some_and(|m| m.displacement == field.displacement && m.size == 4)
                })
            {
                limits.push(op.clone());
            }
        }
    }
    let limit = unique(limits.into_iter(), "范围选择上限")?;
    let arg = if mac { R::EDX } else { R::R8D };
    let scope = image.function(site)?.ok_or("找不到复制调用")?;
    let body = x64::instructions(image, &scope)?;
    let index = body
        .binary_search_by_key(&site, |op| op.ip())
        .map_err(|_| "找不到消息筛选调用")?;
    let mode = x64::argument(&body, index, arg)?;
    if mode.instruction().code() != Code::MOV_GPR32_IMM32
        || mode.instruction().immediate(1) != Some(1)
    {
        return Err("无法识别复制筛选模式".into());
    }
    let body = x64::instructions(image, filter)?;
    let (i, [branch, load, sub, cmp, ok, status, exit, size]) = unique(
        body.array_windows()
            .enumerate()
            .filter(|(_, [_, _, _, cmp, _, _, _, _])| {
                cmp.instruction().mnemonic() == M::CMP
                    && cmp.instruction().immediate(1) == Some(VECTOR_LIMIT)
            }),
        "消息列表长度判断",
    )?;
    let begin = i
        .checked_sub(if mac { 2 } else { 3 })
        .ok_or("缺少筛选类型判断")?;
    let test = &body[begin];
    let saved = test.memory().ok_or("找不到消息筛选类型")?.base;
    let selector = x64::dword(saved)?;
    let result = status.memory().ok_or("找不到筛选错误码")?;
    if test.instruction().mnemonic() != M::LEA
        || test
            .memory()
            .is_none_or(|m| m.displacement != -1 || m.index != R::INVALID)
        || !body[..begin].iter().any(|op| {
            op.instruction().mnemonic() == M::MOV
                && op.instruction().register(0) == Some(selector)
                && op.instruction().register(1) == Some(arg)
        })
        || body[begin + 1].instruction().mnemonic() != M::CMP
        || body[begin + 1].instruction().immediate(1) != Some(1)
        || (!mac && body[begin + 2].instruction().mnemonic() != M::MOV)
        || branch.instruction().mnemonic() != M::JNBE
        || load.instruction().mnemonic() != M::MOV
        || sub.instruction().mnemonic() != M::SUB
        || load.instruction().register(0) != cmp.instruction().register(0)
        || sub.instruction().register(0) != cmp.instruction().register(0)
        || !load
            .memory()
            .zip(sub.memory())
            .is_some_and(|(last, first)| {
                last.base == first.base && last.displacement == first.displacement + 8
            })
        || ok.instruction().mnemonic() != M::JB
        || ok.instruction().near_branch_target() != Some(size.ip())
        || status.instruction().code() != Code::MOV_RM32_IMM32
        || status.instruction().immediate(1) != Some(2)
        || exit.instruction().mnemonic() != M::JMP
        || size.instruction().immediate(1) != Some(1 << 30)
    {
        return Err("无法识别消息数量和大小判断".into());
    }
    let skip = branch
        .instruction()
        .near_branch_target()
        .ok_or("缺少筛选分支")?;
    let failed = exit
        .instruction()
        .near_branch_target()
        .ok_or("缺少筛选返回")?;
    let mut code = Block::new(Bits64);
    let mut start = test.ip();
    x86!(code; btr {selector}, 31;);
    if mac {
        if let Some(spill) = body[..begin].last()
            && spill.instruction().mnemonic() == M::MOV
            && spill.instruction().register(1) == Some(saved)
        {
            start = spill.ip();
            code.push(spill);
        }
    } else {
        code.push(&body[begin + 2]);
    }
    x86!(code; jb @{size.ip()}; test {selector}, {selector}; jz @{skip};);
    code.push(load).push(sub).push(cmp);
    // The result object was zero-initialized before the count check.
    x86!(code; jb @{size.ip()}; mov {result.with_size(1)}, 2; jmp @{failed};);
    let (bytes, _) = code.encode(start)?;
    if start + bytes.len() as u64 > size.ip() {
        return Err("消息筛选判断的指令空间不足".into());
    }
    Ok(vec![
        edit(image, single, vec![0x90, 0xe9])?,
        edit(image, limit.end() - 4, i32::MAX.to_le_bytes().to_vec())?,
        edit(image, mode.end() - 1, vec![(COPY_MODE >> 24) as u8])?,
        edit(image, start, bytes)?,
    ])
}

fn arm_edits<'a>(
    image: &Image<'_>,
    check: &Range<u64>,
    ranges: impl Iterator<Item = &'a Range<u64>>,
    site: u64,
    filter: &Range<u64>,
) -> Result<Vec<Edit>> {
    use aarch64::{Block, Condition, Mnemonic as M, Operand, Register as R};
    use arm64::Op;
    let body = arm64::instructions(image, check)?;
    let (single, target) = unique(
        body.array_windows().filter_map(|[call, cmp, branch]| {
            (call.mnemonic() == M::BLR
                && cmp.mnemonic() == M::CMP
                && cmp.reg(0) == Some(0)
                && cmp.instruction().preferred().operand(1) == Some(Operand::Immediate(LIMIT))
                && branch.condition() == Some(Condition::Lt))
            .then_some((branch.ip(), branch.label()?))
        }),
        "单条勾选上限",
    )?;
    let mut limits = Vec::new();
    for range in ranges {
        let body = arm64::instructions(image, range)?;
        for (i, [op, store]) in body.array_windows().enumerate() {
            if let Some((reg, n)) = op.movz()
                && u64::from(n) == LIMIT
                && store.mnemonic() == M::STR
                && store.register(0) == Some(reg)
                && let Some(field) = store.memory()
                && body[i + 2..].iter().any(|o| {
                    o.mnemonic() == M::LDR
                        && o.register(0) == Some(R::W1)
                        && o.memory() == Some(field)
                })
            {
                limits.push((op.ip(), reg));
            }
        }
    }
    let (limit, reg) = unique(limits.into_iter(), "范围选择上限")?;
    let mode = arm64::instructions(image, &(site - 4..site))?[0];
    if mode.movz() != Some((R::W1, 1)) {
        return Err("无法识别复制筛选模式".into());
    }
    let body = arm64::instructions(image, filter)?;
    let [
        sub,
        test,
        skip,
        save,
        load,
        diff,
        cmp,
        ok,
        error,
        exit,
        _,
        size,
    ] = unique(
        body.array_windows()
            .filter(|[_, _, _, _, _, _, cmp, _, _, _, _, _]| {
                cmp.mnemonic() == M::CMP
                    && cmp.instruction().preferred().operand(1)
                        == Some(Operand::Immediate(VECTOR_LIMIT))
            }),
        "消息列表长度判断",
    )?;
    if sub.mnemonic() != M::SUB
        || sub.reg(1) != Some(21)
        || test.mnemonic() != M::CMP
        || skip.condition() != Some(Condition::Hi)
        || save.mnemonic() != M::MOV
        || load.mnemonic() != M::LDP
        || diff.mnemonic() != M::SUB
        || diff.reg(0) != cmp.reg(0)
        || ok.condition() != Some(Condition::Cc)
        || error.movz() != Some((R::W8, 2))
        || exit.mnemonic() != M::B
        || size.movz() != Some((R::W1, 1 << 30))
    {
        return Err("无法识别消息数量和大小判断".into());
    }
    let mut code = Block::new();
    aarch64!(code; cbz w21, @{skip.label().ok_or("缺少筛选分支")?};);
    code.push(*save).push(*load).push(*diff).push(*cmp);
    aarch64!(code;
        ccmp w21, #0, #8, hs;
        and w21, w21, #0x7fffffff;
        b.mi @{ok.label().ok_or("缺少大小判断")?};
    );
    let word = |ip, op| arm64::patch(image, ip..ip + 4, op);
    let mut choose = Block::new();
    aarch64!(choose; b @{target};);
    let mut range = Block::new();
    aarch64!(range; mov {reg}, #0x7fffffff;);
    let mut copy = Block::new();
    aarch64!(copy; mov w1, #{COPY_MODE};);
    Ok(vec![
        word(single, choose)?,
        word(limit, range)?,
        word(mode.ip(), copy)?,
        arm64::patch(image, sub.ip()..error.ip(), code)?,
    ])
}
