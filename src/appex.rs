use std::ops::Range;

use iced_x86::code_asm::{CodeAssembler, eax, rbp, rsp};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions},
    progress::Progress,
    xlog,
};

const INIT: &str = "kernel::service::XWebService::Init";
const LAUNCH: &str = "kernel::service::XWebService::LaunchXWeb";
const FILE: &str = "xweb_service.cc";

pub const FEATURE: Feature = Feature {
    id: "no-appex",
    name: "关闭内置浏览器",
    description: "禁用 WeChatAppEx，将不再能够浏览内置网页和小程序等",
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Scan {
    symbols: Symbols,
}

fn names(image: &Image<'_>) -> [&'static str; 2] {
    let names = [INIT, LAUNCH];
    if image.format() == object::BinaryFormat::MachO {
        names.map(|name| name.rsplit("::").next().expect("function name"))
    } else {
        names
    }
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let [init, launch] = names(image);
    if image.format() == object::BinaryFormat::MachO {
        xlog::literals(image, &[launch, FILE], progress)
    } else {
        xlog::find(image, &[init, launch], progress)
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan { symbols })
}

impl Analysis for Scan {
    fn visit(
        &mut self,
        _image: &Image<'_>,
        _function: &Range<u64>,
        _references: &References,
        _progress: &Progress,
    ) -> Result<Vec<Edit>> {
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let [_, launch] = names(image);
        let macos = image.format() == object::BinaryFormat::MachO;
        let sources = macos.then(|| functions(FILE, &self.symbols, references));
        let found = functions(launch, &self.symbols, references)
            .values()
            .filter(|function| {
                sources
                    .as_ref()
                    .is_none_or(|sources| sources.contains_key(&function.start))
            })
            .cloned()
            .collect::<Vec<_>>();
        let [function] = &found[..] else {
            return Err("无法唯一定位扩展组件启动函数".into());
        };
        let step = progress.activity("准备扩展组件补丁");
        // Init returns 3 when XWeb startup is deferred.
        let (bytes, unwind) = match image.architecture() {
            object::Architecture::X86_64 => {
                let mut code = CodeAssembler::new(64)?;
                if macos {
                    code.push(rbp)?;
                    code.mov(rbp, rsp)?;
                }
                code.mov(eax, 3)?;
                if macos {
                    code.pop(rbp)?;
                }
                code.ret()?;
                let unwind = if macos {
                    0x0100_0000_u32.to_le_bytes()
                } else {
                    [1, 0, 0, 0]
                };
                (code.assemble(function.start)?, unwind)
            }
            object::Architecture::Aarch64 => {
                use dynasmrt::{VecAssembler, aarch64::Aarch64Relocation, dynasm};
                let mut code =
                    VecAssembler::<Aarch64Relocation>::new(usize::try_from(function.start)?);
                dynasm!(code; .arch aarch64; mov w0, 3; ret);
                (code.finalize()?, 0x0200_0000_u32.to_le_bytes())
            }
            _ => return Err("无法分析该架构的扩展组件".into()),
        };
        let edits = image.replace_function(function, bytes, &unwind)?;
        step.finish(format!(
            "{LAUNCH}；RVA 0x{:08X}；返回 3",
            function.start - image.base(),
        ));
        Ok(vec![Mode::enabled(edits)])
    }
}
