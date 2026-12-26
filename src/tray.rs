use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use niceasm::x86::Mnemonic;

use crate::{
    Result,
    feature::{Analysis, Edit, Feature, Mode, Target},
    image::{Image, References, Symbols, functions, locate, x64},
    progress::Progress,
    xlog,
};

const CHANGE: &str = "ChangeIconFlashVisible";
const STOP: &str = "mmui::MessageNotificationUIService::StopFlashAndRecoverIcon";

pub const FEATURE: Feature = Feature {
    id: "tray-flash",
    name: "关闭托盘闪烁",
    description: "有新消息时不闪烁托盘图标",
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
    xlog::find(image, &[CHANGE, STOP], progress)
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
        for name in [CHANGE, STOP] {
            if functions(name, &self.symbols, references).contains_key(&function.start) {
                locate(&mut self.found, name, function, image, progress)?;
            }
        }
        Ok(Vec::new())
    }

    fn finish(
        self: Box<Self>,
        image: &Image<'_>,
        references: &References,
        progress: &Progress,
    ) -> Result<Vec<Mode>> {
        let change = self
            .found
            .get(CHANGE)
            .ok_or_else(|| format!("无法唯一定位{CHANGE}"))?;
        let stop = self
            .found
            .get(STOP)
            .ok_or_else(|| format!("无法唯一定位{STOP}"))?;
        let callers = references
            .get(stop.start)
            .into_iter()
            .flatten()
            .map(|function| function.start)
            .collect::<BTreeSet<_>>();
        let found = references
            .get(change.start)
            .into_iter()
            .flatten()
            .filter(|function| callers.contains(&function.start))
            .collect::<Vec<_>>();
        let [function] = &found[..] else {
            return Err("无法唯一定位托盘闪动回调".into());
        };
        let jumps = x64::decoder(image, function)?
            .records()
            .flatten()
            .filter_map(|op| {
                let inst = op.instruction();
                (inst.mnemonic() == Mnemonic::JMP
                    && inst.near_branch_target() == Some(change.start))
                .then_some(op.ip())
            })
            .collect::<Vec<_>>();
        let [jump] = jumps[..] else {
            return Err("无法唯一定位图标显隐调用".into());
        };
        let step = progress.activity("准备托盘补丁");
        let offset = image.offset(jump)?;
        step.finish(format!(
            "{CHANGE}；RVA 0x{:08X}；{:02X} → C3",
            jump - image.base(),
            image.data(jump, 1)?[0],
        ));
        Ok(vec![Mode::enabled(vec![Edit {
            range: offset..offset + 1,
            bytes: vec![0xc3],
        }])])
    }
}
