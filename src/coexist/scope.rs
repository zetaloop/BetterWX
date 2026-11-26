use crate::{
    Result,
    feature::Edit,
    image::{Image, Symbols, objc},
};
use std::{collections::BTreeMap, ops::Range};

mod arm64;
mod x64;

const ENTRY: &[u8] = b".app/Contents/MacOS/../../../\0";
const PUBLIC: &[u8] = b".app/Contents/MacOS/WeChat\0";

#[derive(Clone, Copy)]
struct Object {
    instance: u64,
    construct: u64,
    destroy: u64,
}

struct Program {
    prologue: Vec<u8>,
    epilogue: Vec<u8>,
    objects: Vec<Object>,
}

struct Api {
    atexit: u64,
    find: u64,
    prefix: u64,
    equal: u64,
    dup: u64,
    abort: u64,
}

pub struct Keys {
    pub(super) first: u64,
    count: usize,
    locked: u64,
    object: u64,
}

impl Keys {
    pub fn new(image: &Image<'_>, names: &[(&str, u64)], object: u64) -> Result<Self> {
        let (data, bytes) = image.section("__data")?;
        let pointers = image.pointers()?;
        let mut slots = BTreeMap::new();
        for &(name, addr) in names {
            let matches = pointers
                .range(data..data + bytes.len() as u64)
                .filter_map(|(&p, &v)| (v == addr).then_some(p))
                .collect::<Vec<_>>();
            let [slot] = matches[..] else {
                return Err(format!("无法唯一定位 {name} 的可写指针").into());
            };
            slots.insert(name, slot);
        }
        let locked = slots
            .remove("mmkv_key_logout_locked_flag")
            .ok_or("缺少锁定状态配置键")?;
        let first = *slots
            .get("mmkv_key_user_name")
            .ok_or("缺少账号名称配置键")?;
        let mut others = slots.into_values().collect::<Vec<_>>();
        others.sort_unstable();
        if !others
            .iter()
            .copied()
            .eq((0..others.len()).map(|n| first + 8 * n as u64))
        {
            return Err("账号配置键没有连续的指针范围".into());
        }
        Ok(Keys {
            first,
            count: others.len(),
            locked,
            object,
        })
    }

    pub fn initialize(
        &self,
        image: &Image<'_>,
        func: &Range<u64>,
        room: Range<u64>,
        imports: &Symbols,
    ) -> Result<Vec<Edit>> {
        let (s, stubs) = image.section("__stubs")?;
        let stub = |n| objc::import(imports, &(s..s + stubs.len() as u64), n, true);
        let api = Api {
            atexit: stub("___cxa_atexit")?,
            find: stub("_strstr")?,
            prefix: stub("_strncmp")?,
            equal: stub("_strcmp")?,
            dup: stub("_strdup")?,
            abort: stub("_abort")?,
        };
        let arm = image.architecture() == object::Architecture::Aarch64;
        let program = if arm {
            arm64::original(image, func, api.atexit)?
        } else {
            x64::original(image, func, api.atexit)?
        };
        if !image.exception_sites(func.start)?.is_empty() {
            return Err("文件对象初始化需要独立的异常清理".into());
        }
        let table = room.start.next_multiple_of(4);
        let mut data = Vec::new();
        for g in program
            .objects
            .chunk_by(|a, b| a.construct == b.construct && a.destroy == b.destroy)
        {
            let first = g[0];
            for v in [first.construct, first.destroy]
                .into_iter()
                .chain(g.iter().map(|o| o.instance))
            {
                let rva =
                    u32::try_from(v.checked_sub(image.base()).ok_or("初始化地址不在映像内")?)?;
                if rva == 0 {
                    return Err("文件对象或初始化函数地址为空".into());
                }
                data.extend(rva.to_le_bytes());
            }
            data.extend([0; 4]);
        }
        data.extend([0; 4]);
        let marker = table + data.len() as u64;
        data.extend(ENTRY);
        let tail = table + data.len() as u64;
        data.extend(PUBLIC);
        if table + data.len() as u64 > room.end {
            return Err("启动分派没有足够的初始化常量空间".into());
        }
        let start = func.start + program.prologue.len() as u64;
        let mut code = program.prologue;
        code.extend(if arm {
            arm64::scope(self, &api, start, [marker, tail, table, image.base()])?
        } else {
            x64::scope(self, &api, start, [marker, tail, table, image.base()])?
        });
        code.extend(program.epilogue);
        if code.len() as u64 > func.end - func.start {
            return Err(format!(
                "入口配置初始化需要 {} 字节，可用 {}",
                code.len(),
                func.end - func.start
            )
            .into());
        }
        let c = image.offset(func.start)?;
        let t = image.offset(table)?;
        Ok(vec![
            Edit {
                range: c..c + code.len(),
                bytes: code,
            },
            Edit {
                range: t..t + data.len(),
                bytes: data,
            },
        ])
    }
}

type Call = (u64, [Option<u64>; 3]);

fn objects(calls: &[Call], atexit: u64, base: u64) -> Result<Vec<Object>> {
    let (pairs, rest) = calls.as_chunks::<2>();
    if pairs.is_empty() || !rest.is_empty() {
        return Err("文件对象构造和析构登记不成对".into());
    }
    pairs
        .iter()
        .map(|&[(ctor, [p, _, _]), (reg, [drop, obj, dso])]| {
            let (Some(instance), Some(destroy)) = (p, drop) else {
                return Err("找不到文件对象或析构函数".into());
            };
            if reg != atexit || obj != p || dso != Some(base) {
                return Err("文件对象的析构登记不匹配".into());
            }
            Ok(Object {
                instance,
                construct: ctor,
                destroy,
            })
        })
        .collect()
}
