use super::{KEYS, address, ipc, lock, notice, scope};
use crate::{
    Result,
    feature::Edit,
    image::{Image, References, Symbols, arm64, functions, locate},
    progress::Progress,
};
use iced_x86::{Mnemonic, OpKind, Register};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

const START: &str = "TryPreventMultiInstance";
const FILE: &str = "LockProcessExclusiveFile";
const LOCK: &str = "LockWechat";
const UNLOCK: &str = "UnlockWechat";
const MANAGER: &str = "lock_manager.cc";

pub(super) const METHODS: [&str; 8] = [
    START,
    FILE,
    LOCK,
    UNLOCK,
    MANAGER,
    notice::LOGIN,
    notice::LOGOUT,
    notice::APPLICATION,
];
pub(super) const FUNCTIONS: &[&str] = &[START, LOCK, UNLOCK];

pub(super) fn matches(name: &str, address: u64, symbols: &Symbols, refs: &References) -> bool {
    name == START || functions(MANAGER, symbols, refs).contains_key(&address)
}

pub(super) fn acquisition(
    image: &Image<'_>,
    symbols: &Symbols,
    refs: &References,
    found: &mut BTreeMap<&'static str, Range<u64>>,
    function: &Range<u64>,
    progress: &Progress,
) -> Result<()> {
    if let Some(root) = found.get(START) {
        let locks = functions(FILE, symbols, refs);
        if function == root || locks.contains_key(&function.start) {
            for (_, target) in image.calls(root)? {
                if let Some(f) = locks.get(&target) {
                    locate(found, FILE, f, image, progress)?;
                }
            }
        }
    }
    Ok(())
}

fn initializers(image: &Image<'_>) -> Result<BTreeMap<u64, usize>> {
    let addrs: Vec<_> = if let Ok((_, section)) = image.section("__init_offsets") {
        section
            .as_chunks::<4>()
            .0
            .iter()
            .map(|v| image.base() + u64::from(u32::from_le_bytes(*v)))
            .collect()
    } else {
        let (a, section) = image.section("__mod_init_func")?;
        let ptr = image.pointers()?;
        (0..section.len())
            .step_by(8)
            .map(|i| {
                ptr.get(&(a + i as u64))
                    .copied()
                    .ok_or("无法读取动态库初始化函数")
            })
            .collect::<std::result::Result<Vec<_>, _>>()?
    };
    Ok(addrs.into_iter().enumerate().map(|(i, a)| (a, i)).collect())
}

fn initial<'a>(
    inits: &BTreeMap<u64, usize>,
    refs: &'a References,
    address: u64,
) -> Result<(usize, &'a Range<u64>)> {
    let mut rows = refs
        .get(address)
        .into_iter()
        .flatten()
        .filter_map(|f| Some((*inits.get(&f.start)?, f)));
    match (rows.next(), rows.next()) {
        (Some(row), None) => Ok(row),
        _ => Err("无法唯一定位对象的静态初始化".into()),
    }
}

fn setting(image: &Image<'_>, f: &Range<u64>, value: u64) -> Result<BTreeSet<(u64, u64)>> {
    let mut found = BTreeSet::new();
    if image.architecture() == object::Architecture::X86_64 {
        let body = image.instructions(f)?;
        for (i, target) in crate::image::calls(&body) {
            let Ok(flag) = crate::image::argument(&body, i, Register::RDX) else {
                continue;
            };
            let boolean = match flag.mnemonic() {
                Mnemonic::Mov if flag.op1_kind() == OpKind::Immediate32 => {
                    u64::from(flag.immediate32())
                }
                Mnemonic::Xor if flag.op0_register() == flag.op1_register() => 0,
                _ => continue,
            };
            if boolean == value
                && let Ok(key) = crate::image::literal(&body, i, Register::RSI)
            {
                found.insert((target, key));
            }
        }
    } else {
        let body = arm64::instructions(image, f)?;
        for (i, op) in body.iter().enumerate() {
            if op.mnemonic() == exarmo_aarch64::Mnemonic::Bl
                && arm64::value(&body, i, 2) == Some(value)
                && let Some(t) = op.branch().target
                && let Ok(key) = image.literal(f, op.address, 1)
            {
                found.insert((t, key));
            }
        }
    }
    Ok(found)
}

pub(super) fn prepare(
    image: &Image<'_>,
    symbols: &Symbols,
    found: &BTreeMap<&str, Range<u64>>,
    refs: &References,
    progress: &Progress,
) -> Result<Vec<Edit>> {
    let func = |n| found.get(n).ok_or_else(|| format!("找不到{n}"));
    let root = func(START)?;
    let acquire = func(FILE)?;
    let inits = initializers(image)?;
    let step = progress.activity("准备共存数据");
    let locked = setting(image, func(LOCK)?, 1)?;
    let unlocked = setting(image, func(UNLOCK)?, 0)?;
    let mut common = locked
        .intersection(&unlocked)
        .filter_map(|&(_, obj)| initial(&inits, refs, obj).ok().map(|(i, _)| (obj, i)));
    let object = common
        .next()
        .filter(|_| common.next().is_none())
        .ok_or("无法唯一定位锁定状态配置对象")?;
    let names = KEYS
        .iter()
        .map(|&s| Ok((s, address(symbols, s)?)))
        .collect::<Result<Vec<_>>>()?;
    let keys = scope::Keys::new(image, &names, object.0)?;
    let api = image.imports()?;
    let lock = lock::prepare(image, acquire, refs, &api, keys.first)?;
    let (order, initialize) = initial(&inits, refs, lock.file)?;
    if order <= object.1 {
        return Err("账号配置初始化早于锁定状态构造".into());
    }
    let (spare, route) = lock.dispatch(image, root, acquire.start, refs, &api, keys.first)?;
    let channel = spare.end.checked_sub(24).ok_or("启动通道缺少名称空间")? & !7;
    let mut edits = keys.initialize(image, initialize, spare.start..channel, &api)?;
    step.finish(format!("RVA 0x{:08X}", initialize.start - image.base()));
    let step = progress.activity("准备实例间唤起");
    edits.extend(lock.edits);
    edits.extend(route);
    edits.extend(ipc::prepare(image, refs, root, &api, keys.first, channel)?);
    step.finish(format!("{START}；RVA 0x{:08X}", root.start - image.base()));
    edits.extend(notice::prepare(image, refs, symbols, &api, keys.first)?);
    Ok(edits)
}
