use std::{collections::BTreeMap, ops::Range};

use niceasm::aarch64;
use niceasm::aarch64::{Mnemonic as Arm, Record};
use niceasm::{
    x86,
    x86::{Mnemonic, Register as R},
};
use object::Architecture;

use super::{PREFIX, SOUNDS};
use crate::{
    Result,
    feature::Edit,
    image::{
        ExceptionSite, Image, References, Symbols,
        arm64::{self, Op},
        functions,
        x64::{self, Op as _},
    },
    progress::{Progress, Step},
};

pub(super) fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    image.find_many(
        SOUNDS[1..]
            .iter()
            .map(|s| (s.file, format!("{PREFIX}{}\0", s.file).into_bytes())),
        progress,
    )
}

fn single<T>(items: impl IntoIterator<Item = T>, name: &str) -> Result<T> {
    let mut items = items.into_iter();
    match (items.next(), items.next()) {
        (Some(value), None) => Ok(value),
        _ => Err(format!("无法唯一定位{name}").into()),
    }
}

struct Api {
    home: u64,
    destructor: u64,
    compare: u64,
    append: u64,
    delete: u64,
    resume: u64,
}

impl Api {
    fn read(image: &Image<'_>, refs: &References) -> Result<Self> {
        let imports = image.imports()?;
        let (base, data) = image.section("__stubs")?;
        let stubs = base..base + data.len() as u64;
        let stub = |name: &str| {
            single(
                imports
                    .get(name)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|a| stubs.contains(a)),
                name,
            )
        };
        let home_call = stub("_NSHomeDirectory")?;
        let delete = stub("__ZdlPvm")?;
        let mut paths = Vec::new();
        for caller in refs.get(home_call).into_iter().flatten() {
            let calls = image.calls(caller)?;
            if calls.first().map(|(_, t)| *t) != Some(home_call) {
                continue;
            }
            let mut uses = BTreeMap::new();
            for (_, address) in calls {
                *uses.entry(address).or_insert(0) += 1;
            }
            for (address, n) in uses {
                if n < 2 {
                    continue;
                }
                let Some(f) = image.function(address)?.filter(|f| f.start == address) else {
                    continue;
                };
                let drop = match image.architecture() {
                    Architecture::X86_64 => {
                        let b = x64::instructions(image, &f)?;
                        b.iter().any(|op| flag(op, R::RDI, 0))
                            && b.iter().any(|op| {
                                let inst = op.instruction();
                                matches!(inst.mnemonic(), Mnemonic::JMP | Mnemonic::CALL)
                                    && inst.near_branch_target() == Some(delete)
                            })
                    }
                    Architecture::Aarch64 => {
                        let b = arm64::instructions(image, &f)?;
                        b.first().is_some_and(|i| {
                            i.mnemonic() == Arm::LDRSB
                                && i.memory()
                                    == Some(arm64::Slot {
                                        base: 0,
                                        offset: 23,
                                    })
                        }) && b
                            .iter()
                            .any(|i| i.instruction().branch_target() == Some(delete))
                    }
                    _ => false,
                };
                if drop {
                    paths.push((caller.start, address));
                }
            }
        }
        let (home, destructor) = single(paths, "声音主目录及路径析构函数")?;
        Ok(Self {
            home,
            destructor,
            delete,
            compare: stub(
                "__ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7compareEPKc",
            )?,
            append: stub(
                "__ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKc",
            )?,
            resume: stub("__Unwind_Resume")?,
        })
    }
}

struct Player {
    function: Range<u64>,
    sites: Vec<ExceptionSite>,
    reader: u64,
}

impl Player {
    fn locate(image: &Image<'_>, symbols: &Symbols, refs: &References) -> Result<Self> {
        let close = functions("lock_closing.wav", symbols, refs);
        let open = functions("lock_opening.wav", symbols, refs);
        let lock = single(
            close.values().filter(|f| open.contains_key(&f.start)),
            "锁定与解锁声音入口",
        )?;
        let mut targets = BTreeMap::new();
        for (_, target) in image.calls(lock)? {
            *targets.entry(target).or_insert(0) += 1;
        }
        let mut players = Vec::new();
        for (target, n) in targets {
            if n < 2 {
                continue;
            }
            let Some(f) = image.function(target)?.filter(|f| f.start == target) else {
                continue;
            };
            let sites = image.exception_sites(f.start)?;
            let [init, owner, ..] = sites.as_slice() else {
                continue;
            };
            if init.range.end > owner.range.start
                || init.landing == 0
                || owner.landing == 0
                || init.landing == owner.landing
            {
                continue;
            }
            let calls = image.calls(&f)?;
            let inside = |range: &Range<u64>| {
                calls
                    .iter()
                    .filter(|(ip, _)| range.contains(ip))
                    .map(|(_, to)| *to)
                    .collect::<Vec<_>>()
            };
            if inside(&init.range).len() != 1 {
                continue;
            }
            let [reader] = inside(&owner.range)[..] else {
                continue;
            };
            let Some(service) = image.function(reader)?.filter(|f| f.start == reader) else {
                continue;
            };
            let delegates = match image.architecture() {
                Architecture::X86_64 => x64::decoder(image,&service)?.flatten().any(|inst|{
                    inst.code()==x86::Code::CALL_NEAR_RM64 && matches!(inst.operand(0),Some(x86::Operand::Memory(m)) if m.displacement==16)
                }),
                Architecture::Aarch64 => {
                    let b = arm64::instructions(image, &service)?;
                    b.iter().any(|i| i.mnemonic() == Arm::BLR)
                        && b.iter().any(|i| {
                            i.mnemonic() == Arm::LDR && i.memory().is_some_and(|s| s.offset == 16)
                        })
                }
                _ => false,
            };
            if delegates {
                players.push(Self {
                    function: f,
                    sites,
                    reader,
                });
            }
        }
        single(players, "WAV 数据读取函数")
    }

    // Both strings have the same destructor; their common landing pad ends in _Unwind_Resume.
    fn names(
        &self,
        image: &Image<'_>,
        area: Range<u64>,
        mut code: Vec<u8>,
        names: &[u64],
    ) -> Result<(Edit, u64)> {
        let start = area.start;
        if self
            .sites
            .iter()
            .any(|s| start < s.landing && s.landing < area.end)
        {
            return Err("声音清理区包含其他异常入口".into());
        }
        let table = (start + code.len() as u64).next_multiple_of(4);
        code.resize((table - start) as usize, 0);
        for &name in names {
            let next = start + code.len() as u64 + 4;
            let delta = i32::try_from(i128::from(name) - i128::from(next))?;
            code.extend(delta.to_le_bytes());
        }
        code.extend(0i32.to_le_bytes());
        Ok((edit(image, area, code)?, table))
    }

    fn ownership(&self, begin: u64, owned: u64, end: u64) -> Result<[Edit; 2]> {
        let f = self.function.start;
        if self.sites.get(2).is_some_and(|s| end > s.range.start) {
            return Err("声音临时路径与其他异常范围重叠".into());
        }
        Ok([
            self.sites[0].edit(f, begin..owned, self.sites[0].landing)?,
            self.sites[1].edit(f, owned..end, self.sites[1].landing)?,
        ])
    }
}

fn edit(image: &Image<'_>, area: Range<u64>, bytes: Vec<u8>) -> Result<Edit> {
    if bytes.len() as u64 > area.end - area.start {
        return Err(format!(
            "声音路径需要 {} 字节，可用 {} 字节",
            bytes.len(),
            area.end - area.start
        )
        .into());
    }
    let offset = image.offset(area.start)?;
    Ok(Edit {
        range: offset..offset + bytes.len(),
        bytes,
    })
}

pub(super) fn prepare(
    image: &Image<'_>,
    symbols: &Symbols,
    refs: &References,
    step: &Step,
) -> Result<Vec<Edit>> {
    let player = Player::locate(image, symbols, refs)?;
    let api = Api::read(image, refs)?;
    let (base, bytes) = image.section("__cstring")?;
    let strings = base..base + bytes.len() as u64;
    let names = SOUNDS[1..]
        .iter()
        .map(|s| {
            symbols[s.file]
                .iter()
                .copied()
                .find(|a| strings.contains(a))
                .ok_or_else(|| format!("找不到{}的播放路径", s.name).into())
        })
        .collect::<Result<Vec<_>>>()?;
    let edits = match image.architecture() {
        Architecture::X86_64 => x64(image, &player, &api, &names)?,
        Architecture::Aarch64 => arm(image, &player, &api, &names)?,
        _ => return Err("无法分析该架构的 WAV 读取流程".into()),
    };
    step.record(format!(
        "LoadResDataToPCM；{} 个音效；RVA 0x{:08X}",
        names.len(),
        player.function.start - image.base()
    ));
    Ok(edits)
}

fn flag(op: &x86::Record, reg: R, disp: i64) -> bool {
    let inst = op.instruction();
    inst.mnemonic() == Mnemonic::TEST
        && inst.immediate(1) == Some(1)
        && op
            .memory()
            .is_some_and(|m| m.size == 1 && m.base == reg && m.displacement == disp)
}

fn x64(image: &Image<'_>, player: &Player, api: &Api, names: &[u64]) -> Result<Vec<Edit>> {
    use x86::{Bitness::Bits64, Block};
    let b = x64::instructions(image, &player.function)?;
    let calls = |to| b.iter().filter(move |op| op.call_target() == Some(to));
    let read = single(
        calls(player.reader).filter(|i| player.sites[1].range.contains(&i.ip())),
        "声音文件读取调用",
    )?;
    let ix = b.partition_point(|op| op.ip() < read.ip());
    let slot = |reg| -> Result<i64> {
        let op = x64::argument(&b, ix, reg)?;
        if op.instruction().mnemonic() == Mnemonic::LEA
            && let Some(mem) = op.memory()
            && mem.base == R::RBP
            && mem.index == R::INVALID
        {
            return Ok(mem.displacement);
        }
        Err("无法识别声音读取参数".into())
    };
    let path = slot(R::RDI)?;
    let data = slot(R::RSI)?;
    let start = b[..ix]
        .iter()
        .rfind(|op| flag(op, R::RSI, 0))
        .ok_or("找不到输入路径复制")?
        .ip();
    let limit = b[ix + 1..]
        .iter()
        .find(|op| {
            op.instruction().mnemonic() == Mnemonic::TEST
                && op.instruction().operands().eq([R::R15B.into(); 2])
        })
        .ok_or("找不到 WAV 读取结果判断")?
        .ip();
    let prologue = &b[..b.partition_point(|i| i.ip() < start)];
    if ![R::R14, R::R15, R::RBX].into_iter().all(|r| {
        prologue.iter().any(|op| {
            op.instruction().mnemonic() == Mnemonic::PUSH && op.instruction().register(0) == Some(r)
        })
    }) || ![(R::R14, R::RSI), (R::RBX, R::RDI)]
        .into_iter()
        .all(|(to, from)| {
            prologue.iter().any(|op| {
                op.instruction().mnemonic() == Mnemonic::MOV
                    && op.instruction().operands().eq([to.into(), from.into()])
            })
        })
        || !b[ix + 1..]
            .iter()
            .take_while(|op| op.ip() < limit)
            .any(|op| flag(op, R::RBP, path))
    {
        return Err("无法识别声音路径的寄存器和清理对象".into());
    }
    let resumes = calls(api.resume).collect::<Vec<_>>();
    let [.., first, last] = resumes.as_slice() else {
        return Err("找不到声音清理出口".into());
    };
    let tail = b
        .iter()
        .rev()
        .find(|i| i.ip() < first.ip() && flag(i, R::RBX, 0))
        .ok_or("找不到声音输出清理")?
        .ip()..last.end();
    let body =
        &b[b.partition_point(|i| i.ip() < tail.start)..b.partition_point(|i| i.ip() < tail.end)];
    if !body.iter().any(|i| flag(i, R::RBP, data))
        || x64::calls(body)
            .map(|(_, t)| t)
            .ne([api.resume, api.delete, api.delete, api.resume])
        || b.iter().any(|i| {
            !tail.contains(&i.ip())
                && i.instruction().flow().is_jump()
                && i.instruction()
                    .near_branch_target()
                    .is_some_and(|t| (tail.start + 1..tail.end).contains(&t))
        })
    {
        return Err("无法识别 WAV 文件和输出的共同清理流程".into());
    }
    let mut c = Block::new(Bits64);
    x86!(c;
        mov rdi, rbx;
        call @{api.destructor};
        lea rdi, [rbp + {data}];
        call @{api.destructor};
        mov rdi, r14;
        call @{api.resume};
    );
    let (bytes, _) = c.encode(tail.start)?;
    let (cleanup, table) = player.names(image, tail, bytes, names)?;
    let mut c = Block::new(Bits64);
    let owned = c.label();
    let end = c.label();
    x86!(c;
        lea r15, [rip + @{table}];
        @next: movsxd rcx, dword [r15];
        add r15, 4;
        jrcxz @raw;
        lea rsi, [r15 + rcx*1];
        mov rdi, r14;
        call @{api.compare};
        test eax, eax;
        jnz @next;
        lea rdi, [rbp + {path}];
        call @{api.home};
        @{owned}: mov rdi, rax;
        movsxd rsi, dword [r15 - 4];
        lea rsi, [r15 + rsi*1 + 1];
        call @{api.append};
        mov rdi, rax;
        jmp @load;
        @raw: mov [rbp + {path}], rcx;
        mov rdi, r14;
        @load: lea rsi, [rbp + {data}];
        call @{player.reader};
        @{end}: mov r15d, eax;
        lea rdi, [rbp + {path}];
        call @{api.destructor};
    );
    let (mut code, layout) = c.encode(start)?;
    let address = |label| layout.label_ip(label).ok_or("找不到声音路径的调用范围");
    let [pre, owned] = player.ownership(start, address(owned)?, address(end)?)?;
    if code.len() < (limit - start) as usize {
        code.resize((limit - start) as usize, 0x90);
    }
    Ok(vec![edit(image, start..limit, code)?, cleanup, pre, owned])
}

fn arm(image: &Image<'_>, player: &Player, api: &Api, names: &[u64]) -> Result<Vec<Edit>> {
    use arm64::Slot;
    use niceasm::aarch64::{Block, Register};
    let b = arm64::instructions(image, &player.function)?;
    let ix = single(
        b.iter()
            .enumerate()
            .filter(|(_, op)| {
                op.call_target() == Some(player.reader) && player.sites[1].range.contains(&op.ip())
            })
            .map(|(i, _)| i),
        "声音文件读取调用",
    )?;
    let path = arm64::pointer(&b, ix, 0)?;
    let data = arm64::pointer(&b, ix, 1)?;
    let flag = |op: &Record, object: Slot| {
        op.mnemonic() == Arm::LDRSB && op.memory() == Some(object.add(23))
    };
    let start = b[..ix]
        .iter()
        .rfind(|i| flag(i, Slot { base: 0, offset: 0 }))
        .ok_or("找不到输入路径复制")?
        .ip();
    let prologue = &b[..b.partition_point(|i| i.ip() < start)];
    if ![(20, 0), (19, 8)].iter().all(|&(d, s)| {
        prologue
            .iter()
            .any(|i| i.mnemonic() == Arm::MOV && i.reg(0) == Some(d) && i.reg(1) == Some(s))
    }) || !prologue
        .iter()
        .any(|i| i.mnemonic() == Arm::STP && i.reg(0) == Some(24) && i.reg(1) == Some(23))
        || arm64::pointer(&b, ix, 21)? != path
    {
        return Err("无法识别声音路径的寄存器和清理对象".into());
    }
    let [test, branch, status, cont, ..] = &b[ix + 1..] else {
        return Err("找不到声音读取结果判断".into());
    };
    if !flag(test, path)
        || branch.mnemonic() != Arm::TBNZ
        || status.mnemonic() != Arm::TBZ
        || status.reg(0) != Some(0)
    {
        return Err("无法识别 WAV 读取与清理分支".into());
    }
    let raw = branch
        .instruction()
        .branch_target()
        .ok_or("找不到声音路径析构")?;
    let failure = status
        .instruction()
        .branch_target()
        .ok_or("找不到声音读取失败处理")?;
    let success = cont.ip();
    if !(start < success && success <= raw && raw < failure) {
        return Err("声音读取分支顺序无效".into());
    }
    let resumes = b
        .iter()
        .filter(|i| i.call_target() == Some(api.resume))
        .collect::<Vec<_>>();
    let [.., first, last] = resumes.as_slice() else {
        return Err("找不到声音清理出口".into());
    };
    let out = Slot {
        base: 19,
        offset: 0,
    };
    let tail = b
        .iter()
        .rev()
        .find(|i| i.ip() < first.ip() && flag(i, out))
        .ok_or("找不到声音输出清理")?
        .ip()..last.ip() + 4;
    let body =
        &b[b.partition_point(|i| i.ip() < tail.start)..b.partition_point(|i| i.ip() < tail.end)];
    if !body.iter().any(|i| flag(i, data))
        || body
            .iter()
            .filter_map(Op::call_target)
            .ne([api.resume, api.delete, api.delete, api.resume])
        || b.iter().any(|i| {
            !tail.contains(&i.ip())
                && i.instruction()
                    .branch_target()
                    .is_some_and(|t| (tail.start + 1..tail.end).contains(&t))
        })
    {
        return Err("无法识别 WAV 文件和输出的共同清理流程".into());
    }
    let mut c = Block::new();
    aarch64!(c; mov x0, x19; bl @{api.destructor};);
    data.address(&mut c, Register::X0)?;
    aarch64!(c;
        bl @{api.destructor};
        mov x0, x20;
        bl @{api.resume};
    );
    let (bytes, _) = c.encode(tail.start)?;
    let (cleanup, table) = player.names(image, tail, bytes, names)?;
    let mut c = Block::new();
    aarch64!(c;
        adr x23, @{table};
        @entry: ldrsw x24, [x23], #4;
        cbz x24, @{raw};
        add x24, x23, x24;
        mov x0, x20;
        mov x1, x24;
        bl @{api.compare};
        cbnz w0, @entry;
        mov x8, x21;
        bl @{api.home};
    );
    let owned = c.here();
    aarch64!(c;
        mov x0, x21;
        add x1, x24, #1;
        bl @{api.append};
    );
    let load = c.here();
    data.address(&mut c, Register::X1)?;
    aarch64!(c; bl @{player.reader};);
    let end = c.here();
    let mut cold = Block::new();
    aarch64!(cold;
        stp xzr, xzr, [x21];
        str xzr, [x21, #16];
        mov x0, x20;
        b @{(0, load)};
    );
    let drop = cold.here();
    aarch64!(cold;
        mov w22, w0;
        mov x0, x21;
        bl @{api.destructor};
        tbnz w22, #0, @{success};
    );
    aarch64!(c; b @{(1, drop)};);
    let [(bytes, layout), (tail, _)] = aarch64::encode_blocks(&[(&c, start), (&cold, raw)])?
        .try_into()
        .expect("two audio blocks");
    let address = |label| layout.label_ip(label).ok_or("找不到声音读取位置");
    let [pre, owner] = player.ownership(start, address(owned)?, address(end)?)?;
    Ok(vec![
        arm64::padded(image, start..success, bytes)?,
        arm64::padded(image, raw..failure, tail)?,
        cleanup,
        pre,
        owner,
    ])
}
