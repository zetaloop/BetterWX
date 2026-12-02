use std::{collections::BTreeMap, ops::Range};

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions, locate},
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
    modes: &[Mode::enabled(())],
    targets: &[Target {
        file: None,
        find,
        scan,
    }],
};

struct Scan {
    symbols: Symbols,
    found: BTreeMap<&'static str, Range<u64>>,
}

fn find(image: &Image<'_>, progress: &Progress) -> Result<Symbols> {
    let [init, launch] = xlog::names(image, [INIT, LAUNCH]);
    if image.format() == object::BinaryFormat::MachO {
        xlog::methods(image, &[launch, FILE], progress)
    } else {
        xlog::find(image, &[init, launch], progress)
    }
}

fn scan(symbols: Symbols) -> Box<dyn Analysis> {
    Box::new(Scan {
        symbols,
        found: BTreeMap::new(),
    })
}

impl Analysis for Scan {
    fn visit(
        &mut self,
        image: &Image<'_>,
        function: &Range<u64>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Edit>> {
        let [_, launch] = xlog::names(image, [INIT, LAUNCH]);
        let macos = image.format() == object::BinaryFormat::MachO;
        if !functions(launch, &self.symbols, references).contains_key(&function.start)
            || (macos && !functions(FILE, &self.symbols, references).contains_key(&function.start))
            || !locate(&mut self.found, LAUNCH, function, image, progress)?
        {
            return Ok(Vec::new());
        }
        let step = progress.activity("准备扩展组件补丁");
        // Init returns 3 when XWeb startup is deferred.
        let edits = image.return_value(function, Some(3))?;
        step.finish(format!(
            "{LAUNCH}；RVA 0x{:08X}；返回 3",
            function.start - image.base(),
        ));
        Ok(edits)
    }

    fn finish(
        self: Box<Self>,
        _image: &Image<'_>,
        _references: &References,
        _progress: &Progress,
    ) -> Result<Vec<Mode>> {
        if !self.found.contains_key(LAUNCH) {
            return Err("无法唯一定位扩展组件启动函数".into());
        }
        Ok(vec![Mode::enabled(Vec::new())])
    }
}
