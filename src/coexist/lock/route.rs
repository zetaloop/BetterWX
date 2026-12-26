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
        use iced_x86::{Code, Instruction, Mnemonic, Register, code_asm::*};
        let body = image.instructions(root)?;
        let i = body
            .iter()
            .position(|i| i.ip() == site)
            .ok_or("找不到实例锁返回位置")?
            + 1;
        let test = body[i];
        let branch = body[i + 1];
        if test.code() != Code::Test_rm8_r8
            || test.op0_register() != Register::AL
            || test.op1_register() != Register::AL
            || branch.mnemonic() != Mnemonic::Je
        {
            return Err("无法识别实例锁的成功与转发分支".into());
        }
        let forward = body
            .binary_search_by_key(&branch.near_branch_target(), Instruction::ip)
            .map_err(|_| "找不到启动参数转发")?;
        let [get, receiver, payload, send, result, exit] = body
            .get(forward..)
            .and_then(|b| b.first_chunk::<6>())
            .ok_or("找不到启动参数处理")?;
        if get.code() != Code::Call_rel32_64
            || receiver.mnemonic() != Mnemonic::Mov
            || receiver.op0_register() != Register::RDI
            || receiver.op1_register() != Register::RAX
            || payload.mnemonic() != Mnemonic::Mov
            || payload.op0_register() != Register::RSI
            || payload.op1_register() != Register::RBX
            || send.code() != Code::Call_rel32_64
            || result.mnemonic() != Mnemonic::Xor
            || result.op0_register() != Register::R14D
            || result.op1_register() != Register::R14D
            || exit.mnemonic() != Mnemonic::Jmp
            || !body[..i]
                .iter()
                .any(|ins| ins.code() == Code::Push_r64 && ins.op0_register() == Register::R15)
        {
            return Err("无法识别启动参数转发与返回值".into());
        }
        let end = exit.near_branch_target();
        if !(exit.ip()..root.end).contains(&end) {
            return Err("找不到启动分派收尾".into());
        }
        let fd = self
            .lock
            .file
            .checked_add_signed(self.lock.descriptor)
            .ok_or("文件描述符地址无效")?;
        let mem =
            |addr| iced_x86::MemoryOperand::with_base_displ_size(Register::RIP, addr as i64, 4);
        let mut c = CodeAssembler::new(64)?;
        let (mut retry, mut check, mut fail, mut close, mut rejected, mut accepted) = (
            c.create_label(),
            c.create_label(),
            c.create_label(),
            c.create_label(),
            c.create_label(),
            c.create_label(),
        );
        c.test(al, al)?;
        c.jnz(accepted)?;
        c.add_instruction(Instruction::with2(
            Code::Mov_r64_rm64,
            Register::RAX,
            mem(self.marker),
        )?)?;
        c.movzx(r15d, byte_ptr(rax))?;
        c.set_label(&mut retry)?;
        c.add_instruction(Instruction::with2(
            Code::Mov_r32_rm32,
            Register::EDI,
            mem(fd),
        )?)?;
        c.test(edi, edi)?;
        c.js(fail)?;
        c.mov(qword_ptr(rsp), r15)?;
        c.mov(qword_ptr(rsp + 8), 1)?;
        c.mov(dword_ptr(rsp + 16), 0)?;
        c.mov(dword_ptr(rsp + 20), 3)?;
        c.mov(rdx, rsp)?;
        c.mov(esi, 7)?;
        c.xor(eax, eax)?;
        c.call(self.lock.fcntl)?;
        c.test(eax, eax)?;
        c.jz(check)?;
        c.call(self.errno)?;
        c.cmp(dword_ptr(rax), 4)?;
        c.je(retry)?;
        c.set_label(&mut fail)?;
        c.xor(r14d, r14d)?;
        c.jmp(close)?;
        c.set_label(&mut check)?;
        c.cmp(qword_ptr(rsp), r15)?;
        c.jne(fail)?;
        c.cmp(qword_ptr(rsp + 8), 1)?;
        c.jne(fail)?;
        c.cmp(dword_ptr(rsp + 20), 3)?;
        c.jne(fail)?;
        c.mov(r14d, dword_ptr(rsp + 16))?;
        c.set_label(&mut close)?;
        c.add_instruction(Instruction::with2(
            Code::Lea_r64_m,
            Register::RDI,
            mem(self.lock.file),
        )?)?;
        c.call(self.lock.close)?;
        c.test(r14d, r14d)?;
        c.jle(rejected)?;
        let (initialize, post) = self.handoff(image, send.near_branch_target())?;
        c.call(get.near_branch_target())?;
        c.mov(rdi, rax)?;
        c.call(initialize)?;
        c.mov(rsi, rbx)?;
        c.mov(edi, r14d)?;
        c.call(post)?;
        c.set_label(&mut rejected)?;
        c.xor(r14d, r14d)?;
        c.jmp(end)?;
        c.set_label(&mut accepted)?;
        c.mov(r14d, 1)?;
        c.jmp(end)?;
        Ok((test.ip()..end, c.assemble(test.ip())?, vec![0x90; 5]))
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
