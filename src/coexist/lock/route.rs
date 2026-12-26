use std::ops::Range;

use super::Lock;
use crate::{
    Result,
    feature::Edit,
    image::{ExceptionSite, Image, References, Symbols, objc},
};

pub(super) struct Dispatch<'a> {
    lock: &'a Lock,
    marker: u64,
    errno: u64,
    getpid: u64,
}

impl Lock {
    pub fn dispatch(
        &self,
        image: &Image<'_>,
        root: &Range<u64>,
        acquire: u64,
        refs: &References,
        imports: &Symbols,
        marker: u64,
    ) -> Result<(Range<u64>, Vec<Edit>)> {
        let calls = image.calls(root)?;
        let mut sites = calls.iter().filter(|(_, target)| *target == acquire);
        let Some(&(site, _)) = sites.next() else {
            return Err("找不到启动时的实例锁调用".into());
        };
        if sites.next().is_some() || refs.get(acquire).into_iter().flatten().any(|f| f != root) {
            return Err("实例锁还有其他调用位置".into());
        }
        let (base, stubs) = image.section("__stubs")?;
        let dispatch = Dispatch {
            lock: self,
            marker,
            getpid: objc::import(imports, &(base..base + stubs.len() as u64), "_getpid", true)?,
            errno: objc::import(
                imports,
                &(base..base + stubs.len() as u64),
                "___error",
                true,
            )?,
        };
        let (range, bytes, nop) = match image.architecture() {
            object::Architecture::Aarch64 => dispatch.arm64(image, root, site)?,
            object::Architecture::X86_64 => dispatch.x64(image, root, site)?,
            _ => return Err("无法生成该架构的实例分派".into()),
        };
        if bytes.len() as u64 > range.end - range.start {
            return Err("实例锁归属查询超过原生启动判断的长度".into());
        }
        let spare = range.start + bytes.len() as u64..range.end;
        let offset = image.offset(range.start)?;
        let close = image.offset(self.close_site)?;
        let mut edits = vec![
            Edit {
                range: offset..offset + bytes.len(),
                bytes,
            },
            Edit {
                range: close..close + nop.len(),
                bytes: nop,
            },
        ];
        // The former bundle enumeration owned objects; the replacement only borrows the command.
        let sites = image.exception_sites(root.start)?;
        if let (Some(first), Some(last)) = (sites.first(), sites.last()) {
            let bounds = std::iter::once(root.start)
                .chain(sites.iter().skip(1).map(|s| s.range.start))
                .chain([root.end])
                .collect::<Vec<_>>();
            edits.push(ExceptionSite::table(
                root.start,
                first.record.start..last.record.end,
                bounds.windows(2).map(|w| (w[0]..w[1], 0, 0)),
            )?);
        }
        Ok((spare, edits))
    }
}

impl Dispatch<'_> {
    fn handoff(&self, image: &Image<'_>, entry: u64) -> Result<(u64, u64)> {
        let wrapper = image
            .function(entry)?
            .filter(|f| f.start == entry)
            .ok_or("找不到启动转发函数")?;
        let calls = image.calls(&wrapper)?;
        let mut matches = Vec::new();
        for &(_, to) in &calls {
            if let Some(f) = image.function(to)?.filter(|f| f.start == to)
                && image.calls(&f)?.iter().any(|&(_, t)| t == self.getpid)
            {
                matches.push(to);
            }
        }
        let [post] = matches[..] else {
            return Err("无法唯一定位启动通知发送函数".into());
        };
        let initialize = calls
            .first()
            .filter(|(_, t)| *t != post)
            .ok_or("找不到启动通知服务初始化")?
            .1;
        Ok((initialize, post))
    }
    fn x64(
        &self,
        image: &Image<'_>,
        root: &Range<u64>,
        site: u64,
    ) -> Result<(Range<u64>, Vec<u8>, Vec<u8>)> {
        use crate::image::x64::{Op, instructions};
        use niceasm::{
            x86,
            x86::{Bitness::Bits64, Block, Mnemonic, Record, Register as R},
        };
        let body = instructions(image, root)?;
        let i = body
            .iter()
            .position(|i| i.ip() == site)
            .ok_or("找不到实例锁返回位置")?
            + 1;
        let test = &body[i];
        let branch = body[i + 1].instruction();
        if test.instruction().mnemonic() != Mnemonic::TEST
            || !test.instruction().operands().eq([R::AL.into(); 2])
            || branch.mnemonic() != Mnemonic::JZ
        {
            return Err("无法识别实例锁的成功与转发分支".into());
        }
        let to = branch.near_branch_target().ok_or("找不到启动参数转发")?;
        let forward = body
            .binary_search_by_key(&to, Record::ip)
            .map_err(|_| "找不到启动参数转发")?;
        let [get, receiver, payload, send, result, exit] = body
            .get(forward..)
            .and_then(|b| b.first_chunk::<6>())
            .ok_or("找不到启动参数处理")?;
        let get = get.call_target().ok_or("找不到启动参数读取调用")?;
        let send = send.call_target().ok_or("找不到启动参数转发调用")?;
        let is = |op: &Record, mnemonic, dst: R, src: R| {
            op.instruction().mnemonic() == mnemonic
                && op.instruction().operands().eq([dst.into(), src.into()])
        };
        if !is(receiver, Mnemonic::MOV, R::RDI, R::RAX)
            || !is(payload, Mnemonic::MOV, R::RSI, R::RBX)
            || !is(result, Mnemonic::XOR, R::R14D, R::R14D)
            || exit.instruction().mnemonic() != Mnemonic::JMP
            || !body[..i].iter().any(|op| {
                op.instruction().mnemonic() == Mnemonic::PUSH
                    && op.instruction().register(0) == Some(R::R15)
            })
        {
            return Err("无法识别启动参数转发与返回值".into());
        }
        let end = exit
            .instruction()
            .near_branch_target()
            .filter(|a| (exit.ip()..root.end).contains(a))
            .ok_or("找不到启动分派收尾")?;
        let fd = self
            .lock
            .file
            .checked_add_signed(self.lock.descriptor)
            .ok_or("文件描述符地址无效")?;
        let (initialize, post) = self.handoff(image, send)?;
        let mut c = Block::new(Bits64);
        x86!(c;
            test al, al;
            jnz @accepted;
            mov rax, [rip + @{self.marker}];
            movzx r15d, byte [rax];
            @retry: mov edi, [rip + @{fd}];
            test edi, edi;
            js @fail;
            mov qword [rsp], r15;
            mov qword [rsp + 8], 1;
            mov dword [rsp + 16], 0;
            mov dword [rsp + 20], 3;
            mov rdx, rsp;
            mov esi, 7;
            xor eax, eax;
            call @{self.lock.fcntl};
            test eax, eax;
            jz @check;
            call @{self.errno};
            cmp dword [rax], 4;
            jz @retry;
            @fail: xor r14d, r14d;
            jmp @close;
            @check: cmp qword [rsp], r15;
            jnz @fail;
            cmp qword [rsp + 8], 1;
            jnz @fail;
            cmp dword [rsp + 20], 3;
            jnz @fail;
            mov r14d, dword [rsp + 16];
            @close: lea rdi, [rip + @{self.lock.file}];
            call @{self.lock.close};
            test r14d, r14d;
            jle @rejected;
            call @{get};
            mov rdi, rax;
            call @{initialize};
            mov rsi, rbx;
            mov edi, r14d;
            call @{post};
            @rejected: xor r14d, r14d;
            jmp @{end};
            @accepted: mov r14d, 1;
            jmp @{end};
        );
        Ok((test.ip()..end, c.encode(test.ip())?.0, vec![0x90; 5]))
    }

    fn arm64(
        &self,
        image: &Image<'_>,
        root: &Range<u64>,
        site: u64,
    ) -> Result<(Range<u64>, Vec<u8>, Vec<u8>)> {
        use crate::image::arm64::{Op, instructions, value};
        use niceasm::{
            aarch64,
            aarch64::{Block, Mnemonic, Operand},
        };
        let body = instructions(image, root)?;
        let i = ((site - root.start) / 4 + 1) as usize;
        let test = body[i];
        if test.mnemonic() != Mnemonic::TBZ
            || test.reg(0) != Some(0)
            || test.instruction().operand(1) != Some(Operand::Immediate(0))
        {
            return Err("无法识别实例锁的成功与转发分支".into());
        }
        let to = test
            .instruction()
            .branch_target()
            .ok_or("找不到启动参数转发")?;
        let f = ((to - root.start) / 4) as usize;
        let [get, payload, send, result, exit] = body
            .get(f..)
            .and_then(|s| s.first_chunk::<5>())
            .ok_or("找不到启动参数处理")?;
        let get = get.call_target().ok_or("找不到启动参数读取调用")?;
        let send = send.call_target().ok_or("找不到启动参数转发调用")?;
        if payload.mnemonic() != Mnemonic::MOV
            || payload.reg(0) != Some(1)
            || payload.reg(1) != Some(19)
            || result.reg(0) != Some(20)
            || value(&body, f + 4, 20) != Some(0)
            || exit.mnemonic() != Mnemonic::B
            || !body[..i].iter().any(|op| {
                op.mnemonic() == Mnemonic::STP && op.reg(0) == Some(22) && op.reg(1) == Some(21)
            })
        {
            return Err("无法识别启动参数转发与返回值".into());
        }
        let end = exit
            .instruction()
            .branch_target()
            .filter(|a| (exit.ip()..root.end).contains(a))
            .ok_or("找不到启动分派收尾")?;
        let address = test.ip();
        let mut c = Block::new();
        let file = self.lock.file;
        let marker = self.marker;
        let field = u32::try_from(self.lock.descriptor)?;
        let (initialize, post) = self.handoff(image, send)?;
        aarch64!(c;
            tbnz w0, #0, @accepted;
            adrp x21, @{file};
            add x21, x21, :lo12:@{file};
            adrp x8, @{marker};
            ldr x8, [x8, :lo12:@{marker}];
            ldrb w22, [x8];
            @retry: ldr w0, [x21, #{field}];
            tbnz w0, #31, @fail;
            mov w9, #1;
            stp x22, x9, [sp, #8];
            mov w9, #3;
            stp wzr, w9, [sp, #24];
            add x8, sp, #8;
            str x8, [sp];
            mov w1, #7;
            bl @{self.lock.fcntl};
            cbz w0, @check;
            bl @{self.errno};
            ldr w8, [x0];
            cmp w8, #4;
            b.eq @retry;
            @fail: mov w20, #0;
            b @close;
            @check: ldp x8, x9, [sp, #8];
            ldp w20, w10, [sp, #24];
            cmp x8, x22;
            ccmp x9, #1, #0, eq;
            ccmp w10, #3, #0, eq;
            csel w20, w20, wzr, eq;
            @close: mov x0, x21;
            bl @{self.lock.close};
            cmp w20, #0;
            b.le @rejected;
            bl @{get};
            bl @{initialize};
            mov x1, x19;
            mov w0, w20;
            bl @{post};
            @rejected: mov w20, #0;
            b @{end};
            @accepted: mov w20, #1;
            b @{end};
        );
        Ok((
            address..end,
            c.encode(address)?.0,
            0xd503201fu32.to_le_bytes().to_vec(),
        ))
    }
}
