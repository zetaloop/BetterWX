use std::ops::Range;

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

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let [init, launch] = xlog::names(image, [INIT, LAUNCH]);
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
        let [_, launch] = xlog::names(image, [INIT, LAUNCH]);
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
        let edits = image.return_value(function, Some(3))?;
        step.finish(format!(
            "{LAUNCH}；RVA 0x{:08X}；返回 3",
            function.start - image.base(),
        ));
        Ok(vec![Mode::enabled(edits)])
    }
}
