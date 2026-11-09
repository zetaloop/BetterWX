use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use dynasmrt::{DynasmApi, DynasmLabelApi, VecAssembler, aarch64::Aarch64Relocation, dynasm};
use exarmo_aarch64::{
    Branch, BranchKind, Cond, DynRegZr, Instruction, Mnemonic, ModifierKind, Offset, Operand, Reg,
    Shift_Lsl0_Lsl12, Writeback,
};

use super::{
    ADD, Message, PREFIX, REFRESH, REVOKE, SESSION, SORT, SUMMARY, TIME, UNREAD, VIEW, unique,
};
use crate::{
    Result,
    feature::Edit,
    image::{Image, References, Symbols, functions},
    progress::{Progress, Step},
};

type Assembler = VecAssembler<Aarch64Relocation>;

#[derive(Clone, Copy)]
struct Op {
    address: u64,
    word: u32,
    instruction: Instruction,
}

impl Op {
    fn mnemonic(self) -> Mnemonic {
        self.instruction.mnemonic()
    }

    fn register(self, index: usize) -> Option<Reg> {
        match self.instruction.operands().get(index) {
            Some(Operand::Reg(operand)) => Some(operand.reg),
            _ => None,
        }
    }

    fn branch(self) -> Branch {
        self.instruction.at(self.address).branch()
    }

    fn condition(self) -> Option<Cond> {
        self.instruction.operands().iter().find_map(|operand| {
            if let Operand::Cond(condition) = operand {
                Some(*condition)
            } else {
                None
            }
        })
    }

    fn memory(self) -> Option<Slot> {
        self.instruction.operands().iter().find_map(|operand| {
            let Operand::Mem(memory) = operand else {
                return None;
            };
            if memory.writeback != Writeback::None {
                return None;
            }
            let offset = match memory.offset {
                Offset::None => 0,
                Offset::Imm {
                    value,
                    mul_vl: false,
                } => value,
                _ => return None,
            };
            Some(Slot {
                base: memory.base.num(),
                offset,
            })
        })
    }

    fn writes(self, register: u8) -> bool {
        let branch = self.branch();
        if matches!(
            branch.kind,
            BranchKind::DirectCall | BranchKind::IndirectCall
        ) {
            return register < 19 || register == 30;
        }
        if branch.kind != BranchKind::None
            || matches!(
                self.mnemonic(),
                Mnemonic::Cmp
                    | Mnemonic::Cmn
                    | Mnemonic::Tst
                    | Mnemonic::Ccmp
                    | Mnemonic::Ccmn
                    | Mnemonic::Str
                    | Mnemonic::Strb
                    | Mnemonic::Strh
                    | Mnemonic::Stur
                    | Mnemonic::Sturb
                    | Mnemonic::Sturh
                    | Mnemonic::Stp
                    | Mnemonic::Stnp
                    | Mnemonic::Stlr
                    | Mnemonic::Stlrb
                    | Mnemonic::Stlrh
            )
        {
            return false;
        }
        let matches = |operand| {
            matches!(
                operand,
                Some(Reg::W(_) | Reg::X(_) | Reg::WX(_) | Reg::WSp(_) | Reg::XSp(_) | Reg::WXSp(_))
            ) && operand.is_some_and(|operand| operand.num() == register)
        };
        matches(self.register(0)) || self.mnemonic() == Mnemonic::Ldp && matches(self.register(1))
    }
}

fn instructions(image: &Image<'_>, function: &Range<u64>) -> Result<Vec<Op>> {
    image
        .data(function.start, (function.end - function.start) as usize)?
        .as_chunks::<4>()
        .0
        .iter()
        .enumerate()
        .map(|(index, bytes)| {
            let word = u32::from_le_bytes(*bytes);
            Ok(Op {
                address: function.start + index as u64 * 4,
                word,
                instruction: exarmo_aarch64::decode_word(word)?,
            })
        })
        .collect()
}

fn argument(body: &[Op], index: usize, register: u8) -> Result<usize> {
    let index = (0..index)
        .rev()
        .find(|&index| body[index].writes(register))
        .ok_or_else(|| format!("找不到参数寄存器 X{register}"))?;
    if body[index].branch().kind != BranchKind::None {
        return Err(format!("参数寄存器 X{register} 来自另一调用").into());
    }
    Ok(index)
}

fn value(body: &[Op], index: usize, register: u8) -> Option<u64> {
    let index = argument(body, index, register).ok()?;
    let instruction = body[index];
    let operands = instruction.instruction.operands();
    match (instruction.mnemonic(), operands.get(1)) {
        (Mnemonic::Mov, Some(Operand::Imm { value, modifier })) => {
            Some((*value as u64) << modifier.and_then(|modifier| modifier.amount).unwrap_or(0))
        }
        (Mnemonic::Mov, Some(Operand::Reg(operand))) => match operand.reg {
            Reg::W(reg) if reg.is_zr() => Some(0),
            Reg::X(reg) if reg.is_zr() => Some(0),
            _ => value(body, index, operand.reg.num()),
        },
        (
            Mnemonic::Movk,
            Some(Operand::Imm {
                value: immediate,
                modifier,
            }),
        ) => {
            let shift = modifier.and_then(|modifier| modifier.amount).unwrap_or(0);
            Some(
                (value(body, index, register)? & !(0xffff << shift))
                    | ((*immediate as u64) << shift),
            )
        }
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Slot {
    base: u8,
    offset: i64,
}

impl Slot {
    fn add(self, offset: i64) -> Self {
        Self {
            offset: self.offset + offset,
            ..self
        }
    }

    #[allow(clippy::useless_conversion)]
    fn address(self, code: &mut Assembler, destination: u8) {
        if self.offset < 0 {
            dynasm!(code; .arch aarch64; sub XSP(destination), XSP(self.base), -self.offset as u32);
        } else {
            dynasm!(code; .arch aarch64; add XSP(destination), XSP(self.base), self.offset as u32);
        }
    }

    #[allow(clippy::useless_conversion)]
    fn load(self, code: &mut Assembler, destination: u8) {
        if self.offset < 0 {
            dynasm!(code; .arch aarch64; ldur X(destination), [XSP(self.base), self.offset as i32]);
        } else {
            dynasm!(code; .arch aarch64; ldr X(destination), [XSP(self.base), self.offset as u32]);
        }
    }

    #[allow(clippy::useless_conversion)]
    fn store(self, code: &mut Assembler, source: u8) {
        if self.offset < 0 {
            dynasm!(code; .arch aarch64; stur X(source), [XSP(self.base), self.offset as i32]);
        } else {
            dynasm!(code; .arch aarch64; str X(source), [XSP(self.base), self.offset as u32]);
        }
    }
}

fn pointer(body: &[Op], index: usize, register: u8) -> Result<Slot> {
    if matches!(register, 29 | 31) {
        return Ok(Slot {
            base: register,
            offset: 0,
        });
    }
    let index = argument(body, index, register)?;
    match body[index].instruction {
        Instruction::Add64AddsubImm { Xn, imm, shift, .. }
        | Instruction::Sub64AddsubImm { Xn, imm, shift, .. } => {
            let offset = i64::from(imm)
                << match shift {
                    Shift_Lsl0_Lsl12::Lsl0 => 0,
                    Shift_Lsl0_Lsl12::Lsl12 => 12,
                };
            Ok(
                pointer(body, index, Xn.num())?.add(if body[index].mnemonic() == Mnemonic::Sub {
                    -offset
                } else {
                    offset
                }),
            )
        }
        Instruction::MovAdd64AddsubImm { Xn, .. } => pointer(body, index, Xn.num()),
        Instruction::MovOrr64LogShift { Xm, .. } => pointer(body, index, Xm.num()),
        _ => Err("参数不是栈内对象".into()),
    }
}

fn patch(image: &Image<'_>, range: Range<u64>, mut code: Assembler) -> Result<Edit> {
    let size = usize::try_from(range.end - range.start)?;
    if code.offset().0 > size {
        return Err(format!(
            "RVA {:#x} 的指令空间不足：需要 {} 字节，可用 {size} 字节",
            range.start - image.base(),
            code.offset().0
        )
        .into());
    }
    while code.offset().0 < size {
        dynasm!(code; .arch aarch64; nop);
    }
    let offset = image.offset(range.start)?;
    Ok(Edit {
        range: offset..offset + size,
        bytes: code.finalize()?,
    })
}

fn call_patch(image: &Image<'_>, address: u64, target: u64) -> Result<Edit> {
    let mut code = Assembler::new(address as usize);
    dynasm!(code; .arch aarch64; bl extern target as usize);
    patch(image, address..address + 4, code)
}

struct Frame {
    enter: Vec<u32>,
    leave: Vec<u32>,
    stack: u32,
}

impl Frame {
    fn read(body: &[Op]) -> Result<Self> {
        let (index, offset) = body
            .iter()
            .enumerate()
            .find_map(|(index, op)| match op.instruction {
                Instruction::Add64AddsubImm {
                    Xd,
                    Xn,
                    imm,
                    shift: Shift_Lsl0_Lsl12::Lsl0,
                } if Xd.num() == 29 && Xn.num() == 31 => Some((index, u32::from(imm))),
                _ => None,
            })
            .ok_or("无法识别消息处理的栈帧")?;
        let Instruction::Sub64AddsubImm {
            Xd,
            Xn,
            imm,
            shift: Shift_Lsl0_Lsl12::Lsl0,
        } = body[index + 1].instruction
        else {
            return Err("无法识别消息处理的栈空间".into());
        };
        if Xd.num() != 31
            || Xn.num() != 31
            || ![19, 27, 28].iter().all(|&register| {
                body[..index]
                    .iter()
                    .filter(|op| op.mnemonic() == Mnemonic::Stp)
                    .any(|op| {
                        [op.register(0), op.register(1)]
                            .iter()
                            .any(|value| value.is_some_and(|value| value.num() == register))
                    })
            })
        {
            return Err("无法识别消息处理的寄存器保存位置".into());
        }
        let end = body
            .iter()
            .position(|op| op.branch().kind == BranchKind::Return)
            .ok_or("找不到消息处理的返回位置")?;
        let start = (0..end)
            .rev()
            .take_while(|&index| body[index].mnemonic() == Mnemonic::Ldp)
            .last()
            .ok_or("找不到消息处理的寄存器恢复位置")?;
        Ok(Self {
            enter: body[..=index].iter().map(|op| op.word).collect(),
            leave: body[start..end].iter().map(|op| op.word).collect(),
            stack: offset + u32::from(imm),
        })
    }

    fn enter(&self, code: &mut Assembler) {
        for &word in &self.enter {
            code.push_u32(word);
        }
        dynasm!(code; .arch aarch64; ldr x28, [x29]; sub x27, x28, self.stack);
    }

    fn leave(&self, code: &mut Assembler) {
        for &word in &self.leave {
            code.push_u32(word);
        }
    }

    fn parent(&self, slot: Slot) -> Result<Slot> {
        Ok(Slot {
            base: match slot.base {
                29 => 28,
                31 => 27,
                _ => return Err("消息对象不在原栈帧中".into()),
            },
            ..slot
        })
    }

    fn lift(&self, code: &mut Assembler, body: &[Op], range: Range<usize>) -> Result<()> {
        let mut aliases = BTreeMap::new();
        for index in range.clone() {
            if let Some(memory) = body[index].memory()
                && !matches!(memory.base, 29 | 31)
                && let Ok(slot) = pointer(body, index, memory.base)
            {
                aliases.insert(memory.base, slot);
            }
        }
        for (register, slot) in aliases {
            if matches!(register, 27 | 28) {
                return Err("消息内容的地址与辅助栈帧寄存器重叠".into());
            }
            self.parent(slot)?.address(code, register);
        }
        let span = body[range.start].address..body[range.end - 1].address + 4;
        for op in &body[range] {
            let branch = op.branch();
            if branch.kind == BranchKind::DirectCall {
                dynasm!(code; .arch aarch64; bl extern branch.target.ok_or("找不到消息内容调用目标")? as usize);
                continue;
            }
            if let Some(target) = branch.target
                && !span.contains(&target)
            {
                return Err("消息内容移动包含外部跳转".into());
            }
            let mut word = op.word;
            if let Some(memory) = op.memory()
                && matches!(memory.base, 29 | 31)
            {
                word = word & !(31 << 5) | u32::from(self.parent(memory)?.base) << 5;
            } else {
                match op.instruction {
                    Instruction::Add64AddsubImm { Xn, .. }
                    | Instruction::Sub64AddsubImm { Xn, .. }
                    | Instruction::MovAdd64AddsubImm { Xn, .. }
                        if matches!(Xn.num(), 29 | 31) =>
                    {
                        let base = self
                            .parent(Slot {
                                base: Xn.num(),
                                offset: 0,
                            })?
                            .base;
                        word = word & !(31 << 5) | u32::from(base) << 5;
                    }
                    _ => {}
                }
            }
            code.push_u32(word);
        }
        Ok(())
    }
}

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
    let frame = Frame::read(&root)?;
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
    let manager = unique(managers.into_iter().collect(), "撤回消息管理器位置")?;
    let original = unique(originals.into_iter().collect(), "撤回原消息位置")?;
    let ordinary = unique(ordinary, "普通消息删除分支")?;
    let (added, tip, result, storage) = root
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
                root[argument(&root, index, 0).ok()?].memory()?,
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
    let keep = start + code.offset().0 as u64;
    frame.enter(&mut code);
    dynasm!(code; .arch aarch64; mov w19, w2);
    frame.parent(original)?.address(&mut code, 0);
    dynasm!(code; .arch aarch64; bl extern own as usize; tbz w0, 0, >preserve);
    frame.parent(manager)?.load(&mut code, 0);
    frame.parent(original)?.address(&mut code, 1);
    dynasm!(code; .arch aarch64; mov w2, w19; bl extern deletion as usize; b >done; preserve:; cbnz w19, >done);
    frame.parent(tip)?.address(&mut code, 0);
    dynasm!(code; .arch aarch64
        ; str wzr, [x0, local as u32]; ldr x8, [x0, server as u32]
        ; add x8, x8, 1; str x8, [x0, server as u32]; done:
    );
    frame.leave(&mut code);
    dynasm!(code; .arch aarch64; ret);
    let mut edits = Vec::new();
    for &index in &deletes {
        edits.push(call_patch(image, root[index].address, keep)?);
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
    let group_slot = group.memory().ok_or("找不到图片组信息位置")?;
    let assignment = root[guard - 2]
        .branch()
        .target
        .ok_or("找不到消息字符串赋值函数")?;
    let group_helper = start + code.offset().0 as u64;
    frame.enter(&mut code);
    dynasm!(code; .arch aarch64; bl extern assignment as usize);
    frame.parent(group_slot)?.load(&mut code, 0);
    dynasm!(code; .arch aarch64; cbz x0, >done);
    frame.parent(original)?.address(&mut code, 0);
    dynasm!(code; .arch aarch64; bl extern own as usize; tbz w0, 0, >absent);
    frame.parent(group_slot)?.load(&mut code, 0);
    dynasm!(code; .arch aarch64; b >done; absent:; mov x0, 0; done:);
    frame.leave(&mut code);
    dynasm!(code; .arch aarch64; ret);
    edits.push(call_patch(image, root[guard - 2].address, group_helper)?);
    let destination = group.register(0).ok_or("找不到图片组信息寄存器")?.num();
    let mut replacement = Assembler::new(group.address as usize);
    #[allow(clippy::useless_conversion)]
    {
        dynasm!(replacement; .arch aarch64; mov X(destination), x0);
    }
    edits.push(patch(image, group.address..group.address + 4, replacement)?);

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

    let storage_helper = start + code.offset().0 as u64;
    frame.enter(&mut code);
    dynasm!(code; .arch aarch64
        ; mov x9, x1; mov x1, x2; mov x2, x9
        ; ldr w3, [x1, local as u32]; cmp w3, 0; cset w3, eq; mov w4, 1
    );
    frame.leave(&mut code);
    dynasm!(code; .arch aarch64; b extern found[ADD].start as usize);
    let mut replacement = Assembler::new(bridge as usize);
    dynasm!(replacement; .arch aarch64; b extern storage_helper as usize);
    edits.push(patch(image, bridge..bridge + 4, replacement)?);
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
    let notice = start + code.offset().0 as u64;
    frame.enter(&mut code);
    frame.parent(tip)?.address(&mut code, 19);
    dynasm!(code; .arch aarch64; ldr w8, [x19, local as u32]; cbnz w8, >add);
    frame.parent(source)?.load(&mut code, 0);
    dynasm!(code; .arch aarch64
        ; add x0, x0, field; mov x1, 0; adr x2, extern prefix as usize
        ; mov x3, PREFIX.len() as u64; bl extern insert as usize
    );
    frame.parent(source)?.load(&mut code, 0);
    frame.parent(result)?.address(&mut code, 8);
    dynasm!(code; .arch aarch64; bl extern serializer as usize);
    frame.lift(&mut code, &root, serialized + 1..jump)?;
    dynasm!(code; .arch aarch64; mov x0, x19; bl extern parser as usize; add:);
    frame.parent(storage)?.load(&mut code, 0);
    frame.parent(result)?.address(&mut code, 8);
    dynasm!(code; .arch aarch64; mov x1, x19; bl extern added_target as usize);
    frame.leave(&mut code);
    dynasm!(code; .arch aarch64; ret);
    if start + code.offset().0 as u64 > prefix {
        return Err("撤回辅助函数的指令空间不足".into());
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
    edits.push(call_patch(image, root[added].address, notice)?);
    let sites = image.exception_sites(found[REVOKE].start)?;
    for (index, site) in sites.iter().enumerate() {
        if site.range.start < start || site.range.end > end || site.landing == 0 {
            continue;
        }
        let end = sites
            .get(index + 1)
            .map_or(end, |next| next.range.start.min(end));
        edits.push(site.clear(found[REVOKE].start, end)?);
    }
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
            || part[4].condition() != Some(Cond::Ne)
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
    let view_type = image.literal(function, body[cast].address, 2)?;
    let mut accessors = BTreeSet::new();
    for candidate in references.get(view_type).ok_or("找不到消息视图类型引用")? {
        let code = instructions(image, candidate)?;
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
        let reason = body
            .iter()
            .find(|op| {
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
            })
            .ok_or("找不到空视图项处理状态")?;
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
            dynasm!(code; .arch aarch64; stp x0, x8, [x9]; cbz x0, >absent; cbz x8, extern getter as usize
                ; add XSP(counter), x8, 8);
        }
        code.push_u32(increment.word);
        dynasm!(code; .arch aarch64; b extern getter as usize; absent:);
        code.push_u32(reason.word);
        dynasm!(code; .arch aarch64; b extern exit as usize);
        let compare = begin + code.offset().0 as u64;
        let equal = body[comparison.equal].address + 4;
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
