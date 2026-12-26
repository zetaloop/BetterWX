use super::*;
use crate::image::ExceptionSite;

pub(super) fn worker(image: &Image<'_>, native: &Native, refs: &References) -> Result<Vec<Edit>> {
    let f = &native.worker;
    let body = x64::instructions(image, f)?;

    let name = call(&body, native.filename.start)?;
    let ext = call(&body, native.extension)?;
    let dest = stack_argument(&body, name, R::RDI)?;
    let suffix = stack_argument(&body, name, R::RDX)?;
    let key = stack_argument(&body, ext, R::RDX)?;
    let start = tail::start(&body)
        .filter(|&i| i > name)
        .ok_or("找不到原生格式集合")?;
    let init = &body[start];
    let (copy, copy_target) = unique(
        calls(&body)
            .filter(|(i, _)| {
                if *i <= start {
                    return false;
                }
                let from = calls(&body[..*i]).next_back().map_or(start, |(j, _)| j + 1);
                body[from..*i].iter().any(|op| {
                    op.instruction().code() == Code::MOV_RM32_IMM32
                        && op
                            .memory()
                            .is_some_and(|m| m.base == R::RSP && m.displacement == 0)
                        && op.instruction().immediate(1) == Some(92)
                })
            })
            .collect(),
        "原生复制调用",
    )?;
    let shared = tail::shared(image, native, refs, &body, start, copy_target)?;
    let buf = stack_argument(&body, copy, R::R9)?;
    let insert = calls(&body[start..copy])
        .next()
        .ok_or("找不到原生格式集合插入")?
        .1;
    let set_end = body[start..copy]
        .iter()
        .position(|op| {
            op.instruction().code() == Code::MOV_RM32_IMM32
                && op.memory().map(|m| m.base) == Some(R::RSP)
                && op.instruction().immediate(1) == Some(92)
        })
        .ok_or("找不到复制参数")?
        + start;
    let src = argument(&body, copy, R::RDI)?
        .instruction()
        .register(1)
        .ok_or("找不到源路径寄存器")?;
    let ok = body[copy + 1..]
        .iter()
        .position(|i| {
            i.instruction().mnemonic() == Mnemonic::TEST
                && i.instruction()
                    .register(0)
                    .is_some_and(|r| r.bit_size(Bits64) == Some(8))
        })
        .ok_or("找不到复制结果")?
        + copy
        + 1;
    let path_done = position(&body, branch_target(&body[ok + 1])?)?;
    let post = ok + 2;
    let post_call = calls(&body[post..path_done])
        .next()
        .ok_or("找不到复制结果处理")?
        .1;
    let (assign, assign_target) = calls(&body[post..path_done])
        .next_back()
        .ok_or("找不到复制路径交付")?;
    let arg = argument(&body, post + assign, R::RDI)?;
    let result_reg = arg.instruction().register(1);
    let pd = call(&body[path_done..epilogue(&body)?], native.path_destroy)? + path_done;
    let suffix_done = pd + 1;
    let ctrl = body[suffix_done..]
        .iter()
        .position(|i| {
            i.instruction().mnemonic() == Mnemonic::TEST
                && i.instruction()
                    .register(0)
                    .is_some_and(|r| r.bit_size(Bits64) == Some(64))
        })
        .ok_or("找不到结果引用计数检查")?
        + suffix_done;
    let control = body[ctrl]
        .instruction()
        .register(0)
        .ok_or("找不到结果引用计数寄存器")?;
    let check = call(&body, native.image_check)?;
    let zero = body[..check]
        .iter()
        .position(|i| {
            i.instruction().mnemonic() == Mnemonic::MOVUPS
                && i.memory().map(|m| m.base) == Some(R::RDI)
                && i.instruction().memory_operand_index() == Some(0)
                && i.instruction().register(1) == Some(R::XMM0)
        })
        .ok_or("找不到复制结果交接")?;
    let capture = body[zero].memory().map(|m| m.displacement);
    let load = body[..zero]
        .iter()
        .position(|i| {
            matches!(i.instruction().mnemonic(), Mnemonic::MOV | Mnemonic::MOVUPS)
                && i.instruction().memory_operand_index() == Some(1)
                && i.memory().map(|m| m.base) == Some(R::RDI)
                && i.memory().map(|m| m.displacement) == capture
        })
        .ok_or("找不到复制结果来源")?;
    let owner = stack(&body[load + 1]).ok_or("找不到复制结果栈位置")?;
    if body[load + 1].instruction().register(1) != body[load].instruction().register(0) {
        return Err("无法识别复制结果栈位置".into());
    }
    let message = unique(
        body[..zero]
            .iter()
            .filter(|i| {
                i.instruction().mnemonic() == Mnemonic::LEA
                    && i.memory().map(|m| m.base) == Some(R::RDI)
            })
            .filter_map(|i| i.memory().map(|m| m.displacement))
            .collect(),
        "任务消息位置",
    )?;
    let source = unique(
        body[check..name]
            .iter()
            .filter(|i| {
                i.instruction().mnemonic() == Mnemonic::ADD
                    && i.instruction().register(0) == Some(src)
            })
            .filter_map(|op| Some(op.instruction().immediate(1)? as i64))
            .collect(),
        "源路径位置",
    )?;
    let head = body[zero..check]
        .iter()
        .position(|i| {
            i.instruction().code() == Code::MOV_RM64_IMM32
                && i.memory().map(|m| m.base) == Some(R::RBP)
                && i.memory().map(|m| m.displacement) == Some(suffix + 16)
                && i.instruction().immediate(1) == Some(0)
        })
        .ok_or("找不到复制后缀初始化")?
        + zero
        + 1;
    let ep = epilogue(&body)?;
    let ret = body[ep..]
        .iter()
        .position(|i| i.instruction().mnemonic() == Mnemonic::RET)
        .ok_or("找不到复制任务返回")?
        + ep;
    let guard = body[..ret]
        .iter()
        .rposition(|i| {
            i.instruction().code() == Code::MOV_GPR64_RM64
                && i.instruction().ip_relative_memory_address().is_some()
        })
        .ok_or("找不到栈检查")?;
    let fail_branch = body[guard..ret]
        .iter()
        .find(|i| i.instruction().mnemonic() == Mnemonic::JNZ)
        .ok_or("找不到栈检查分支")?;
    let fail = branch_target(&body[position(&body, branch_target(fail_branch)?)?])?;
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

    let mut c = Block::new(Bits64);
    let ordinary = c.label();
    let drop_suffix = c.label();
    let hk = c.label();
    let ht = c.label();
    let hn = c.label();
    let hb = c.label();
    let hp = c.label();
    let hs = c.label();
    let hset = c.label();
    let cs = c.label();
    let cp = c.label();
    let table = c.label();
    let jpg = c.label();
    let mut ranges = Vec::new();
    for (j, op) in body[..head].iter().enumerate() {
        let i = op.instruction();
        if j < load
            && matches!(i.mnemonic(), Mnemonic::MOV | Mnemonic::LEA)
            && matches!(
                i.register(0),
                Some(R::RBX | R::R12 | R::R13 | R::R14 | R::R15)
            )
        {
            continue;
        }
        c.push(op);
    }
    let image_label = c.label();
    let after_image_label = c.label();
    let temp_label = c.label();
    let after_temp_label = c.label();
    let read_label = c.label();
    let after_read_label = c.label();
    let format_label = c.label();
    let after_format_label = c.label();
    let write_label = c.label();
    let after_write_label = c.label();
    x86!(c;
        movups [rbp + {buf}], xmm0;
        lea rbx, [rdi + {source}];
        lea r14, [rdi + {message}];
        mov r15d, -1;
        cmp dword [r14 + 8], 47;
        jz @sticker;
        cmp dword [r14 + 8], 49;
        jnz @original;
        cmp dword [r14 + 12], 8;
        jz @sticker;
        @original: mov rdi, r14;
        @{image_label}: call @{native.image_check};
        test al, al;
        jz @filename;
        lea rdi, [rbp + {dest}];
        mov rsi, rbx;
        call @{native.utf8};
        jmp @input;
        @sticker: xor r15d, r15d;
        lea rdi, [rbp + {dest}];
        mov rsi, r14;
        call @{native.md5};
        @{after_image_label}:;
        @input: test r15d, r15d;
        jns @decrypt;
        lea rdi, [rbp + {suffix}];
        lea rsi, [rbp + {dest}];
        lea rdx, [rip + @{jpg}];
        @{temp_label}: call @{native.extension};
        jmp @release;
        @decrypt: movzx eax, byte [rbp + {dest}];
        shr eax, 1;
        cmovb rax, qword [rbp + {dest + 8}];
        test rax, rax;
        jz @release;
        lea rdi, [rbp + {key}];
        call @{native.key};
        @{after_temp_label}:;
        lea rdi, [rbp + {buf}];
        lea rsi, [rbp + {dest}];
        lea rdx, [rbp + {key}];
        xor ecx, ecx;
        @{read_label}: call @{native.read};
        @{after_read_label}:;
        lea rdi, [rbp + {key}];
        call @{native.string_destroy};
        @release: lea rdi, [rbp + {dest}];
        call @{native.string_destroy};
        test r15d, r15d;
        js @filename;
        mov r12, [rbp + {buf}];
        test r12, r12;
        jz @invalid;
        movzx ebx, byte [r12];
        shr ebx, 1;
        cmovb rbx, qword [r12 + 8];
        lea rdi, [r12 + 1];
        cmovb rdi, qword [r12 + 16];
        cmp rbx, 12;
        jb @invalid;
        mov rsi, rbx;
        @{format_label}: call @{native.format};
        cmp eax, 8;
        jnbe @sniff;
        test eax, eax;
        jnz @mapped;
        @sniff: lea rax, [r12 + 1];
        test byte [r12], 1;
        cmovnz rax, qword [r12 + 16];
        cmp dword [rax], 0x38464947;
        jnz @invalid;
        movzx eax, word [rax + 4];
        cmp ax, 0x6137;
        jz @gif;
        cmp ax, 0x6139;
        jnz @invalid;
        @gif: xor eax, eax;
        @mapped: cmp eax, 7;
        setz r15b;
        lea rdx, [rip + @{table}];
        mov rax, [rdx + rax*8];
        mov [rbp + {suffix}], rax;
        jmp @filename;
        @invalid: lea rdi, [rbp + {buf}];
        call @{native.shared_destroy};
        jmp @{drop_suffix};
        @filename: lea rdi, [rbp + {dest}];
        mov rsi, r14;
        lea rdx, [rbp + {suffix}];
        call @{native.filename.start};
        @{after_format_label}:;
        test r15d, r15d;
        js @{ordinary};
        lea rdi, [rbp + {dest}];
        mov rsi, r12;
        mov edx, 1;
        @{write_label}: call @{native.write};
        cdqe;
        cmp rax, rbx;
        setz r14b;
        jnz @dropped;
        test r15d, r15d;
        jz @dropped;
        lea rdi, [rbp + {dest}];
        mov rsi, rdi;
        mov edx, 92;
        mov ecx, r15d;
        call @{native.image_copy};
        @{after_write_label}:;
        mov r14b, al;
        @dropped: lea rdi, [rbp + {buf}];
        call @{native.shared_destroy};
    );
    ranges.extend([
        (image_label..after_image_label, Some(hs)),
        (temp_label..after_temp_label, Some(ht)),
        (read_label..after_read_label, Some(hk)),
        (format_label..after_format_label, Some(hn)),
        (write_label..after_write_label, Some(hb)),
    ]);
    if let Some(map) = &shared {
        let next = |ip| map.get(&ip).copied().ok_or("找不到共用复制分支");
        let reload = |c: &mut Block| {
            if let Some(reg) = result_reg {
                x86!(c; mov {reg}, [rbp + {owner}];);
            }
            if !body[suffix_done..ctrl].iter().any(|op| {
                op.instruction().register(0) == Some(control) && stack(op) == Some(owner + 8)
            }) {
                x86!(c; mov {control}, [rbp + {owner + 8}];);
            }
        };
        x86!(c; test r14b, r14b;);
        reload(&mut c);
        x86!(c; jnz @{next(body[post].ip())?}; jmp @{next(body[path_done].ip())?};);
        c.place(ordinary);
        if src != R::RBX {
            x86!(c; mov {src}, rbx;);
        }
        reload(&mut c);
        c.jmp(next(init.ip())?).place(drop_suffix);
        reload(&mut c);
        c.jmp(next(body[suffix_done].ip())?);
    } else {
        let copied = c.label();
        let drop_path = c.label();
        x86!(c; mov bl, r14b; jmp @{copied};);
        c.place(ordinary);
        let mut set = None;
        for op in &body[start..set_end] {
            if set.is_none() && op.call_target() == Some(insert) {
                set = Some(c.here());
            }
            c.push(op);
        }
        x86!(c;
            mov dword [rsp], 92;
            lea rdi, [r14 + {source - message}];
            lea rsi, [rbp + {dest}];
            mov edx, 7;
            mov ecx, 1;
            mov r8d, ecx;
            lea r9, [rbp + {buf}];
            call @{copy_target};
        );
        ranges.push((set.ok_or("找不到原生格式集合插入")?..c.here(), Some(hset)));
        x86!(c;
            mov ebx, eax;
            lea rdi, [rbp + {buf}];
            call @{native.set_destroy};
            @{copied}: test bl, bl;
            jz @{drop_path};
            lea rdi, [rbp + {dest}];
        );
        let post = c.here();
        x86!(c;
            call @{post_call};
            test al, al;
            jz @{drop_path};
            mov rdi, [rbp + {owner}];
            lea rsi, [rbp + {dest}];
            call @{assign_target};
        );
        ranges.push((post..c.here(), Some(hp)));
        x86!(c;
            @{drop_path}: lea rdi, [rbp + {dest}];
            call @{native.path_destroy};
            @{drop_suffix}: lea rdi, [rbp + {suffix}];
            call @{native.string_destroy};
            lea rdi, [rbp + {owner}];
            call @{native.shared_destroy};
        );
        let guard_fail = c.label();
        for op in &body[guard..=ret] {
            if op.ip() == fail_branch.ip() {
                c.branch(Mnemonic::JNZ, guard_fail);
            } else {
                c.push(op);
            }
        }
        c.place(guard_fail).call(fail);
    }
    x86!(c;
        @{hk}: mov rbx, rax;
        lea rdi, [rbp + {key}];
        call @{native.string_destroy};
        jmp @ct;
        @{ht}: mov rbx, rax;
        @ct: lea rdi, [rbp + {dest}];
        call @{native.string_destroy};
        jmp @{cs};
        @{hn}: mov rbx, rax;
        lea rdi, [rbp + {buf}];
        call @{native.shared_destroy};
        jmp @{cs};
    );
    if shared.is_none() {
        x86!(c;
            @{hset}: mov rbx, rax;
            lea rdi, [rbp + {buf}];
            call @{native.set_destroy};
            jmp @{cp};
        );
    }
    x86!(c;
        @{hb}: mov rbx, rax;
        lea rdi, [rbp + {buf}];
        call @{native.shared_destroy};
        jmp @{cp};
        @{hp}: mov rbx, rax;
        @{cp}: lea rdi, [rbp + {dest}];
        call @{native.path_destroy};
        jmp @{cs};
        @{hs}: mov rbx, rax;
        @{cs}: lea rdi, [rbp + {suffix}];
        call @{native.string_destroy};
        lea rdi, [rbp + {owner}];
        call @{native.shared_destroy};
        mov rdi, rbx;
    );
    let unwind = c.here();
    c.call(resume);
    ranges.push((unwind..c.here(), None));
    c.place(table);
    for (i, ext) in [
        ".gif", ".jpg", ".png", ".tiff", ".bmp", ".heic", ".heif", ".gif", ".webp",
    ]
    .iter()
    .enumerate()
    {
        if i == 1 {
            c.place(jpg);
        }
        let mut bytes = [0; 8];
        bytes[0] = ext.len() as u8 * 2;
        bytes[1..=ext.len()].copy_from_slice(ext.as_bytes());
        c.bytes(&bytes);
    }
    let (data, layout) = c.encode(f.start)?;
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
        bytes: data,
    }];
    let address = |label| layout.label_ip(label).ok_or("找不到复制任务清理位置");
    let groups = ranges
        .into_iter()
        .map(|(range, landing)| {
            Ok((
                address(range.start)?..address(range.end)?,
                landing.map(address).transpose()?.unwrap_or(0),
                0,
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    let sites = image.exception_sites(f.start)?;
    let start = sites.first().ok_or("复制任务缺少异常记录")?.record.start;
    let end = sites.last().unwrap().record.end;
    edits.push(ExceptionSite::table(f.start, start..end, groups)?);
    Ok(edits)
}
