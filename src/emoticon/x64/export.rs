use super::*;
use crate::image::ExceptionSite;
use iced_x86::code_asm::{CodeLabel, ax, r14b, r15b, r15d, rsp};

pub(super) fn worker(image: &Image<'_>, native: &Native, refs: &References) -> Result<Vec<Edit>> {
    let f = &native.worker;
    let body = image.instructions(f)?;
    let shared = tail::shared(image, native, refs)?;
    let name = call(&body, native.filename.start)?;
    let ext = call(&body, native.extension)?;
    let dest = stack_argument(&body, name, Register::RDI)?;
    let suffix = stack_argument(&body, name, Register::RDX)?;
    let key = stack_argument(&body, ext, Register::RDX)?;
    let (start, init) = body
        .iter()
        .enumerate()
        .skip(name + 1)
        .find(|(_, i)| i.code() == Code::Mov_r64_imm64 && i.immediate64() == (8u64 << 32 | 7))
        .ok_or("找不到原生格式集合")?;
    let (copy, copy_target) = calls(&body)
        .find(|(i, _)| {
            *i > start && {
                let from = calls(&body[..*i]).next_back().map_or(start, |(j, _)| j + 1);
                body[from..*i].iter().any(|op| {
                    op.code() == Code::Mov_rm32_imm32
                        && op.memory_base() == Register::RSP
                        && op.memory_displacement64() == 0
                        && op.immediate32() == 92
                })
            }
        })
        .ok_or("找不到原生复制调用")?;
    let buf = stack_argument(&body, copy, Register::R9)?;
    let insert = calls(&body[start..copy])
        .next()
        .ok_or("找不到原生格式集合插入")?
        .1;
    let set_end = body[start..copy]
        .iter()
        .position(|op| {
            op.code() == Code::Mov_rm32_imm32
                && op.memory_base() == Register::RSP
                && op.immediate32() == 92
        })
        .ok_or("找不到复制参数")?
        + start;
    let src = argument(&body, copy, Register::RDI)?.op1_register();
    let ok = body[copy + 1..]
        .iter()
        .position(|i| {
            i.mnemonic() == Mnemonic::Test
                && i.op0_kind() == OpKind::Register
                && i.op0_register().size() == 1
        })
        .ok_or("找不到复制结果")?
        + copy
        + 1;
    let path_done = position(&body, body[ok + 1].near_branch_target())?;
    let post = ok + 2;
    let post_call = calls(&body[post..path_done])
        .next()
        .ok_or("找不到复制结果处理")?
        .1;
    let (assign, assign_target) = calls(&body[post..path_done])
        .next_back()
        .ok_or("找不到复制路径交付")?;
    let arg = argument(&body, post + assign, Register::RDI)?;
    let result_reg = (arg.op1_kind() == OpKind::Register).then(|| arg.op1_register());
    let pd = call(&body[path_done..epilogue(&body)?], native.path_destroy)? + path_done;
    let suffix_done = pd + 1;
    let ctrl = body[suffix_done..]
        .iter()
        .position(|i| {
            i.mnemonic() == Mnemonic::Test
                && i.op0_kind() == OpKind::Register
                && i.op0_register().size() == 8
        })
        .ok_or("找不到结果引用计数检查")?
        + suffix_done;
    let control = body[ctrl].op0_register();
    let check = call(&body, native.image_check)?;
    let zero = body[..check]
        .iter()
        .position(|i| {
            i.mnemonic() == Mnemonic::Movups
                && i.memory_base() == Register::RDI
                && i.op0_kind() == OpKind::Memory
                && i.op1_register() == Register::XMM0
        })
        .ok_or("找不到复制结果交接")?;
    let capture = body[zero].memory_displacement64();
    let load = body[..zero]
        .iter()
        .position(|i| {
            matches!(i.mnemonic(), Mnemonic::Mov | Mnemonic::Movups)
                && i.op1_kind() == OpKind::Memory
                && i.memory_base() == Register::RDI
                && i.memory_displacement64() == capture
        })
        .ok_or("找不到复制结果来源")?;
    let owner = body[load + 1].memory_displacement64() as i64;
    if body[load + 1].memory_base() != Register::RBP
        || body[load + 1].op1_register() != body[load].op0_register()
    {
        return Err("无法识别复制结果栈位置".into());
    }
    let message = unique(
        body[..zero]
            .iter()
            .filter(|i| i.mnemonic() == Mnemonic::Lea && i.memory_base() == Register::RDI)
            .map(|i| i.memory_displacement64() as i64)
            .collect(),
        "任务消息位置",
    )?;
    let source = unique(
        body[check..name]
            .iter()
            .filter(|i| {
                i.mnemonic() == Mnemonic::Add
                    && i.op0_register() == src
                    && i.op1_kind() == OpKind::Immediate8to64
            })
            .map(Instruction::immediate8to64)
            .collect(),
        "源路径位置",
    )?;
    let head = body[zero..check]
        .iter()
        .position(|i| {
            i.code() == Code::Mov_rm64_imm32
                && i.memory_base() == Register::RBP
                && i.memory_displacement64() as i64 == suffix + 16
                && i.immediate32to64() == 0
        })
        .ok_or("找不到复制后缀初始化")?
        + zero
        + 1;
    let ep = epilogue(&body)?;
    let ret = body[ep..]
        .iter()
        .position(|i| i.mnemonic() == Mnemonic::Ret)
        .ok_or("找不到复制任务返回")?
        + ep;
    let guard = body[..ret]
        .iter()
        .rposition(|i| i.code() == Code::Mov_r64_rm64 && i.is_ip_rel_memory_operand())
        .ok_or("找不到栈检查")?;
    let fail_branch = body[guard..ret]
        .iter()
        .find(|i| i.mnemonic() == Mnemonic::Jne)
        .ok_or("找不到栈检查分支")?;
    let fail = body[position(&body, fail_branch.near_branch_target())?].near_branch_target();
    let imports = image.imports()?;
    let (base, sec) = image.section("__stubs")?;
    let resume = unique(
        imports
            .get("__Unwind_Resume")
            .into_iter()
            .flatten()
            .copied()
            .filter(|p| (base..base + sec.len() as u64).contains(p))
            .collect(),
        "异常继续展开",
    )?;
    let mut c = CodeAssembler::new(64)?;
    let mut original = c.create_label();
    let mut sticker = c.create_label();
    let mut input = c.create_label();
    let mut decrypt = c.create_label();
    let mut release = c.create_label();
    let mut filename = c.create_label();
    let mut sniff = c.create_label();
    let mut gif = c.create_label();
    let mut mapped = c.create_label();
    let mut invalid = c.create_label();
    let mut dropped = c.create_label();
    let mut ordinary = c.create_label();
    let mut copied = c.create_label();
    let mut drop_path = c.create_label();
    let mut drop_suffix = c.create_label();
    let mut guard_fail = c.create_label();
    let mut hk = c.create_label();
    let mut ht = c.create_label();
    let mut hn = c.create_label();
    let mut hb = c.create_label();
    let mut hp = c.create_label();
    let mut hs = c.create_label();
    let mut hset = c.create_label();
    let mut ct = c.create_label();
    let mut cp = c.create_label();
    let mut cs = c.create_label();
    let mut table = c.create_label();
    for (j, i) in body[..head].iter().enumerate() {
        if j < load
            && matches!(i.mnemonic(), Mnemonic::Mov | Mnemonic::Lea)
            && matches!(
                i.op0_register(),
                Register::RBX | Register::R12 | Register::R13 | Register::R14 | Register::R15
            )
        {
            continue;
        }
        c.add_instruction(*i)?;
    }
    c.movups(ptr(rbp + buf), xmm0)?;
    c.lea(rbx, ptr(rdi + source))?;
    c.lea(r14, ptr(rdi + message))?;
    c.mov(r15d, -1)?;
    c.cmp(dword_ptr(r14 + 8), 47)?;
    c.je(sticker)?;
    c.cmp(dword_ptr(r14 + 8), 49)?;
    c.jne(original)?;
    c.cmp(dword_ptr(r14 + 12), 8)?;
    c.je(sticker)?;
    c.set_label(&mut original)?;
    c.mov(rdi, r14)?;
    c.call(native.image_check)?;
    c.test(al, al)?;
    c.je(filename)?;
    c.lea(rdi, ptr(rbp + dest))?;
    c.mov(rsi, rbx)?;
    c.call(native.utf8)?;
    c.jmp(input)?;
    c.set_label(&mut sticker)?;
    c.xor(r15d, r15d)?;
    c.lea(rdi, ptr(rbp + dest))?;
    c.mov(rsi, r14)?;
    c.call(native.md5)?;
    c.set_label(&mut input)?;
    c.test(r15d, r15d)?;
    c.jns(decrypt)?;
    c.lea(rdi, ptr(rbp + suffix))?;
    c.lea(rsi, ptr(rbp + dest))?;
    let mut jpg = c.create_label();
    c.lea(rdx, ptr(jpg))?;
    c.call(native.extension)?;
    c.jmp(release)?;
    c.set_label(&mut decrypt)?;
    c.movzx(eax, byte_ptr(rbp + dest))?;
    c.shr(eax, 1)?;
    c.cmovb(rax, qword_ptr(rbp + dest + 8))?;
    c.test(rax, rax)?;
    c.je(release)?;
    c.lea(rdi, ptr(rbp + key))?;
    c.call(native.key)?;
    c.lea(rdi, ptr(rbp + buf))?;
    c.lea(rsi, ptr(rbp + dest))?;
    c.lea(rdx, ptr(rbp + key))?;
    c.xor(ecx, ecx)?;
    c.call(native.read)?;
    c.lea(rdi, ptr(rbp + key))?;
    c.call(native.string_destroy)?;
    c.set_label(&mut release)?;
    c.lea(rdi, ptr(rbp + dest))?;
    c.call(native.string_destroy)?;
    c.test(r15d, r15d)?;
    c.js(filename)?;
    c.mov(r12, qword_ptr(rbp + buf))?;
    c.test(r12, r12)?;
    c.je(invalid)?;
    c.movzx(ebx, byte_ptr(r12))?;
    c.shr(ebx, 1)?;
    c.cmovb(rbx, qword_ptr(r12 + 8))?;
    c.lea(rdi, ptr(r12 + 1))?;
    c.cmovb(rdi, qword_ptr(r12 + 16))?;
    c.cmp(rbx, 12)?;
    c.jb(invalid)?;
    c.call(native.format)?;
    c.cmp(eax, 8)?;
    c.ja(sniff)?;
    c.test(eax, eax)?;
    c.jne(mapped)?;
    c.set_label(&mut sniff)?;
    c.lea(rax, ptr(r12 + 1))?;
    c.test(byte_ptr(r12), 1)?;
    c.cmovne(rax, qword_ptr(r12 + 16))?;
    c.cmp(dword_ptr(rax), 0x38464947)?;
    c.jne(invalid)?;
    c.movzx(eax, word_ptr(rax + 4))?;
    c.cmp(ax, 0x6137)?;
    c.je(gif)?;
    c.cmp(ax, 0x6139)?;
    c.jne(invalid)?;
    c.set_label(&mut gif)?;
    c.xor(eax, eax)?;
    c.set_label(&mut mapped)?;
    c.cmp(eax, 7)?;
    c.sete(r15b)?;
    c.lea(rdx, ptr(table))?;
    c.mov(rax, qword_ptr(rdx + rax * 8))?;
    c.mov(qword_ptr(rbp + suffix), rax)?;
    c.jmp(filename)?;
    c.set_label(&mut invalid)?;
    c.lea(rdi, ptr(rbp + buf))?;
    c.call(native.shared_destroy)?;
    c.jmp(drop_suffix)?;
    c.set_label(&mut filename)?;
    c.lea(rdi, ptr(rbp + dest))?;
    c.mov(rsi, r14)?;
    c.lea(rdx, ptr(rbp + suffix))?;
    c.call(native.filename.start)?;
    c.test(r15d, r15d)?;
    c.js(ordinary)?;
    c.lea(rdi, ptr(rbp + dest))?;
    c.mov(rsi, r12)?;
    c.mov(edx, 1)?;
    c.call(native.write)?;
    c.cdqe()?;
    c.cmp(rax, rbx)?;
    c.sete(r14b)?;
    c.jne(dropped)?;
    c.test(r15d, r15d)?;
    c.je(dropped)?;
    c.lea(rdi, ptr(rbp + dest))?;
    c.mov(rsi, rdi)?;
    c.mov(edx, 92)?;
    c.mov(ecx, r15d)?;
    c.call(native.image_copy)?;
    c.mov(r14b, al)?;
    c.set_label(&mut dropped)?;
    c.lea(rdi, ptr(rbp + buf))?;
    c.call(native.shared_destroy)?;
    if let Some(map) = &shared {
        let next = |ip| map.get(&ip).copied().ok_or("找不到共用复制分支");
        let reload = |c: &mut CodeAssembler| -> Result<()> {
            if let Some(r) = result_reg {
                c.add_instruction(Instruction::with2(
                    Code::Mov_r64_rm64,
                    r,
                    iced_x86::MemoryOperand::with_base_displ(Register::RBP, owner),
                )?)?;
            }
            if !body[suffix_done..ctrl].iter().any(|i| {
                i.op0_register() == control
                    && i.memory_base() == Register::RBP
                    && i.memory_displacement64() as i64 == owner + 8
            }) {
                c.add_instruction(Instruction::with2(
                    Code::Mov_r64_rm64,
                    control,
                    iced_x86::MemoryOperand::with_base_displ(Register::RBP, owner + 8),
                )?)?;
            }
            Ok(())
        };
        c.test(r14b, r14b)?;
        reload(&mut c)?;
        c.jne(next(body[post].ip())?)?;
        c.jmp(next(body[path_done].ip())?)?;
        c.set_label(&mut ordinary)?;
        if src != Register::RBX {
            c.add_instruction(Instruction::with2(Code::Mov_rm64_r64, src, Register::RBX)?)?;
        }
        reload(&mut c)?;
        c.jmp(next(init.ip())?)?;
        c.set_label(&mut drop_suffix)?;
        reload(&mut c)?;
        c.jmp(next(body[suffix_done].ip())?)?;
    } else {
        c.mov(bl, r14b)?;
        c.jmp(copied)?;
        c.set_label(&mut ordinary)?;
        for i in &body[start..set_end] {
            c.add_instruction(*i)?;
        }
        c.mov(dword_ptr(rsp), 92)?;
        c.lea(rdi, ptr(r14 + (source - message)))?;
        c.lea(rsi, ptr(rbp + dest))?;
        c.mov(edx, 7)?;
        c.mov(ecx, 1)?;
        c.mov(r8d, ecx)?;
        c.lea(r9, ptr(rbp + buf))?;
        c.call(copy_target)?;
        c.mov(ebx, eax)?;
        c.lea(rdi, ptr(rbp + buf))?;
        c.call(native.set_destroy)?;
        c.set_label(&mut copied)?;
        c.test(bl, bl)?;
        c.je(drop_path)?;
        c.lea(rdi, ptr(rbp + dest))?;
        c.call(post_call)?;
        c.test(al, al)?;
        c.je(drop_path)?;
        c.mov(rdi, qword_ptr(rbp + owner))?;
        c.lea(rsi, ptr(rbp + dest))?;
        c.call(assign_target)?;
        c.set_label(&mut drop_path)?;
        c.lea(rdi, ptr(rbp + dest))?;
        c.call(native.path_destroy)?;
        c.set_label(&mut drop_suffix)?;
        c.lea(rdi, ptr(rbp + suffix))?;
        c.call(native.string_destroy)?;
        c.lea(rdi, ptr(rbp + owner))?;
        c.call(native.shared_destroy)?;
        for i in &body[guard..=ret] {
            if i.ip() == fail_branch.ip() {
                c.jne(guard_fail)?;
            } else {
                c.add_instruction(*i)?;
            }
        }
        c.set_label(&mut guard_fail)?;
        c.call(fail)?;
    }
    c.set_label(&mut hk)?;
    c.mov(rbx, rax)?;
    c.lea(rdi, ptr(rbp + key))?;
    c.call(native.string_destroy)?;
    c.jmp(ct)?;
    c.set_label(&mut ht)?;
    c.mov(rbx, rax)?;
    c.set_label(&mut ct)?;
    c.lea(rdi, ptr(rbp + dest))?;
    c.call(native.string_destroy)?;
    c.jmp(cs)?;
    c.set_label(&mut hn)?;
    c.mov(rbx, rax)?;
    c.lea(rdi, ptr(rbp + buf))?;
    c.call(native.shared_destroy)?;
    c.jmp(cs)?;
    if shared.is_none() {
        c.set_label(&mut hset)?;
        c.mov(rbx, rax)?;
        c.lea(rdi, ptr(rbp + buf))?;
        c.call(native.set_destroy)?;
        c.jmp(cp)?;
    }
    c.set_label(&mut hb)?;
    c.mov(rbx, rax)?;
    c.lea(rdi, ptr(rbp + buf))?;
    c.call(native.shared_destroy)?;
    c.jmp(cp)?;
    c.set_label(&mut hp)?;
    c.mov(rbx, rax)?;
    c.set_label(&mut cp)?;
    c.lea(rdi, ptr(rbp + dest))?;
    c.call(native.path_destroy)?;
    c.jmp(cs)?;
    c.set_label(&mut hs)?;
    c.mov(rbx, rax)?;
    c.set_label(&mut cs)?;
    c.lea(rdi, ptr(rbp + suffix))?;
    c.call(native.string_destroy)?;
    c.lea(rdi, ptr(rbp + owner))?;
    c.call(native.shared_destroy)?;
    c.mov(rdi, rbx)?;
    c.call(resume)?;
    c.set_label(&mut table)?;
    for (i, ext) in [
        ".gif", ".jpg", ".png", ".tiff", ".bmp", ".heic", ".heif", ".gif", ".webp",
    ]
    .iter()
    .enumerate()
    {
        if i == 1 {
            c.set_label(&mut jpg)?;
        }
        let mut bytes = [0; 8];
        bytes[0] = ext.len() as u8 * 2;
        bytes[1..=ext.len()].copy_from_slice(ext.as_bytes());
        c.db(&bytes)?;
    }
    let result = c.assemble_options(
        f.start,
        iced_x86::BlockEncoderOptions::RETURN_NEW_INSTRUCTION_OFFSETS,
    )?;
    let data = &result.inner.code_buffer;
    if data.len() as u64 > f.end - f.start {
        return Err(format!(
            "复制工作函数需要 {} 字节，可用 {} 字节",
            data.len(),
            f.end - f.start
        )
        .into());
    }
    let func = image.offset(f.start)?;
    let mut edits = vec![Edit {
        range: func..func + data.len(),
        bytes: data.clone(),
    }];
    let mut groups: Vec<(Range<u64>, u64)> = Vec::new();
    let states: [(u64, Option<CodeLabel>); 15] = [
        (native.image_check, Some(hs)),
        (native.utf8, Some(hs)),
        (native.md5, Some(hs)),
        (native.extension, Some(ht)),
        (native.key, Some(ht)),
        (native.read, Some(hk)),
        (native.format, Some(hn)),
        (native.filename.start, Some(hn)),
        (native.write, Some(hb)),
        (native.image_copy, Some(hb)),
        (copy_target, Some(hset)),
        (insert, Some(hset)),
        (post_call, Some(hp)),
        (assign_target, Some(hp)),
        (resume, None),
    ];
    for i in Decoder::with_ip(
        64,
        &data[..(result.label_ip(&table)? - f.start) as usize],
        f.start,
        DecoderOptions::NONE,
    ) {
        if i.mnemonic() != Mnemonic::Call {
            continue;
        }
        let Some((_, l)) = states.iter().find(|(t, _)| *t == i.near_branch_target()) else {
            continue;
        };
        let landing = l
            .as_ref()
            .map(|label| result.label_ip(label))
            .transpose()?
            .unwrap_or(0);
        if let Some((range, prev)) = groups.last_mut()
            && *prev == landing
        {
            range.end = i.next_ip();
        } else {
            groups.push((i.ip()..i.next_ip(), landing));
        }
    }
    let sites = image.exception_sites(f.start)?;
    let start = sites.first().ok_or("复制任务缺少异常记录")?.record.start;
    let end = sites.last().unwrap().record.end;
    edits.push(ExceptionSite::table(
        f.start,
        start..end,
        groups.into_iter().map(|(r, pad)| (r, pad, 0)),
    )?);
    Ok(edits)
}
