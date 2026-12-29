mod appex;
mod browser;
mod coexist;
mod copy_limit;
mod copy_quotes;
mod credentials;
mod data;
mod dialog;
mod emoticon;
mod feature;
mod icon;
mod image;
mod inherit;
mod install;
mod instance;
mod login;
mod macho;
mod notify;
#[cfg(windows)]
mod probe;
#[cfg(windows)]
mod process;
mod progress;
mod qrc;
mod remote;
mod resources;
mod revoke;
mod sound;
mod store;
mod time;
mod timestamps;
mod tray;
mod tui;
mod uia;
mod updates;
mod viewer;
mod writable;
mod xlog;

use std::{collections::BTreeMap, env, error::Error, path::PathBuf, process::ExitCode};

use progress::Progress;
use store::Store;

type Result<T> = std::result::Result<T, Box<dyn Error + Send + Sync>>;

const HELP: &str = "\
BetterWX

用法：
  betterwx
  betterwx status [文件]
  betterwx update [文件]
  betterwx enable <功能[=模式]>... [文件]
  betterwx enable <功能> --mode <模式> [文件]
  betterwx disable <功能>... [文件]
  betterwx coexist <create|remove> <字母> [文件]
  betterwx sound import <提示音> <音频文件> [文件]
  betterwx sound restore <提示音> [文件]
  betterwx icon import <图片文件> [文件]
  betterwx icon restore [文件]
  betterwx restore [文件]

无参数启动时进入交互界面。
文件可指定微信应用包、主程序或模块。
省略路径时，读取微信安装目录中的最新版本。
restore：还原已备份的原版文件。
--force：确认以当前文件作为备份和补丁基准。";

fn run() -> Result<()> {
    let mut arguments = env::args_os().skip(1);
    let mut parameters = Vec::new();
    let mut force = false;
    let mut mode = None;
    let mut help = false;
    let mut version = false;
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--force") => force = true,
            Some("--mode") => mode = Some(arguments.next().ok_or("需要指定模式")?),
            Some("-h" | "--help") => help = true,
            Some("--version") => version = true,
            Some("--") => {
                parameters.extend(arguments);
                break;
            }
            _ => {
                if let Some(value) = argument
                    .to_str()
                    .and_then(|value| value.strip_prefix("--mode="))
                {
                    mode = Some(value.into());
                } else {
                    parameters.push(argument);
                }
            }
        }
    }
    if help {
        println!("{HELP}");
        for feature in feature::FEATURES {
            if feature.modes.len() > 1 {
                let modes = feature
                    .modes
                    .iter()
                    .map(|mode| format!("{} {}", mode.id, mode.name))
                    .collect::<Vec<_>>()
                    .join("、");
                println!("{}模式：{modes}。", feature.name);
            }
        }
        println!();
        for feature in feature::FEATURES {
            println!("{}：{}", feature.id, feature.name);
        }
        println!("\n提示音类型：");
        for sound in sound::SOUNDS {
            println!("{}：{}", sound.id, sound.name);
        }
        return Ok(());
    }
    if version {
        println!("BetterWX {}", env!("CARGO_PKG_VERSION"));
        return Ok(());
    }
    let mut arguments = parameters.iter();
    let Some(command) = arguments.next() else {
        if force || mode.is_some() {
            return Err("需要指定命令".into());
        }
        return tui::run();
    };
    let command = command.to_str().ok_or("命令必须为文字")?;
    if command != "enable" && mode.is_some() {
        return Err("此命令不接受 --mode".into());
    }
    let mut entry = None;
    let mut remove = false;
    enum Resource {
        Sound(&'static sound::Sound),
        Icon,
    }
    let mut resource = None;
    let mut features = Vec::new();
    match command {
        "enable" | "disable" => {
            while let Some(argument) = arguments.as_slice().first() {
                let last = !features.is_empty() && arguments.len() == 1;
                let Some(text) = argument.to_str() else {
                    if last {
                        break;
                    }
                    return Err("功能名称必须为文字".into());
                };
                let (id, selected) = text
                    .split_once('=')
                    .map_or((text, None), |(id, mode)| (id, Some(mode)));
                let feature = match feature::find(id) {
                    Err(_) if last => break,
                    result => result?,
                };
                if command == "disable" && selected.is_some() {
                    return Err("关闭功能时不能指定模式".into());
                }
                features.push((feature, selected));
                arguments.next();
            }
            if features.is_empty() {
                return Err("需要指定功能名称".into());
            }
            if let Some(mode) = &mode {
                let [(_, selected)] = features.as_mut_slice() else {
                    return Err("同时开启多个功能时，用「功能=模式」分别指定模式".into());
                };
                if selected.is_some() {
                    return Err("重复指定模式".into());
                }
                *selected = Some(mode.to_str().ok_or("模式名称必须为文字")?);
            }
        }
        "coexist" => {
            let operation = arguments.next().ok_or("需要指定 create 或 remove")?;
            remove = match operation.to_str().ok_or("操作名称必须为文字")? {
                "create" => false,
                "remove" => true,
                operation => return Err(format!("未知共存操作：{operation}").into()),
            };
            let name = arguments.next().ok_or("需要指定入口字母")?;
            entry = Some(coexist::letter(name.to_str().ok_or("入口名称必须为文字")?)?);
            features.push((feature::find(coexist::FEATURE.id)?, None));
        }
        "sound" | "icon" => {
            let operation = arguments.next().ok_or("需要指定 import 或 restore")?;
            let (kind, label, missing) = if command == "sound" {
                let name = arguments.next().ok_or("需要指定提示音类型")?;
                (
                    Resource::Sound(sound::get(name.to_str().ok_or("提示音类型必须为文字")?)?),
                    "提示音",
                    "需要指定音频文件",
                )
            } else {
                (Resource::Icon, "图标", "需要指定图片文件")
            };
            let file = match operation.to_str().ok_or("操作名称必须为文字")? {
                "import" => Some(PathBuf::from(arguments.next().ok_or(missing)?)),
                "restore" => None,
                operation => return Err(format!("未知{label}操作：{operation}").into()),
            };
            resource = Some((kind, file));
        }
        "status" | "update" | "restore" => {}
        _ => return Err(format!("未知命令：{command}").into()),
    };
    let path = arguments.next().map(PathBuf::from);
    if arguments.next().is_some() {
        return Err("参数数量过多".into());
    }
    let path = install::resolve(match path {
        Some(path) => path,
        None => install::scan()?
            .into_iter()
            .next()
            .ok_or("安装目录中找不到微信版本")?,
    })?;
    let progress = Progress::default();
    if let Some((kind, file)) = resource {
        let target = path.canonicalize()?;
        if !target.metadata()?.is_file() {
            return Err(format!("目标不是文件：{}", store::display(&target)).into());
        }
        println!("目标：{}", store::display(&target));
        let message = if file.is_some() {
            "已替换"
        } else {
            "已恢复"
        };
        let name = match kind {
            Resource::Sound(sound) => {
                match file {
                    Some(file) => sound.import(&target, &file, &progress)?,
                    None => sound.restore(&mut qrc::Source::new(&target), &progress)?,
                }
                sound.name
            }
            Resource::Icon => {
                match file {
                    Some(file) => icon::import(&target, &file, &progress)?,
                    None => icon::restore(&mut qrc::Source::new(&target), &progress)?,
                }
                "托盘图标"
            }
        };
        println!("{name}：{message}");
        return Ok(());
    }
    if remove {
        let entry = coexist::entry(&path.canonicalize()?, entry.ok_or("缺少入口字母")?)?;
        coexist::remove(&entry, &progress)?;
        println!("已删除入口：{}", store::display(&entry));
        return Ok(());
    }
    let mut store = Store::open(&path, &progress)?;
    let mut prepared = Vec::new();
    if command != "restore" {
        prepared = feature::scan(&mut store, &progress)?;
        feature::inspect(&mut store, &prepared, &progress)?;
    } else {
        store.load_backups(&feature::targets(&store.target)?, &progress)?;
    }
    println!("目标：{}", store::display(&store.target));
    let inherited = if matches!(command, "status" | "update") {
        inherit::find(&store, &prepared, &progress)?
    } else {
        None
    };
    if force {
        for file in store.files.values_mut() {
            file.confirmed = true;
        }
    }
    match command {
        "status" => {
            for issue in store
                .files
                .values()
                .filter_map(|file| file.source_issue.as_ref())
            {
                println!("{issue}");
            }
            for patch in &prepared {
                let status = if let Some(error) = patch.error(&store) {
                    format!("不可用：{error}")
                } else {
                    let state = patch.state(&store);
                    patch.status(state, patch.outdated(&store, state)?)
                };
                println!("{}：{status}", patch.feature.name);
            }
            let updates = feature::updates(&store, &prepared, inherited.as_ref())?;
            if !updates.is_empty() {
                println!("更新补丁：");
                for detail in updates {
                    println!("  {detail}");
                }
            }
        }
        "enable" | "disable" | "coexist" => {
            let create = if let Some(letter) = entry {
                let path = coexist::entry(&store.target, letter)?;
                let exists = coexist::exists(&path)?;
                Some((path, exists))
            } else {
                None
            };
            let mut changes = BTreeMap::new();
            let mut patches = Vec::new();
            for (feature, selection) in features {
                if selection.is_none() && changes.contains_key(feature.id) {
                    continue;
                }
                let patch = prepared
                    .iter()
                    .find(|patch| patch.feature.id == feature.id)
                    .ok_or("找不到功能分析结果")?;
                let mode = match selection {
                    Some(mode) => {
                        let choices = patch.edits.as_ref().map_err(|error| error.clone())?;
                        let Some(index) = choices.iter().position(|choice| choice.id == mode)
                        else {
                            let ids = choices.iter().map(|choice| choice.id).collect::<Vec<_>>();
                            return Err(
                                format!("未知模式：{mode}；可选：{}", ids.join("、")).into()
                            );
                        };
                        Some(index)
                    }
                    None if command == "disable" => None,
                    None => match patch.state(&store) {
                        feature::State::Enabled(mode) => Some(mode),
                        _ => Some(0),
                    },
                };
                if changes.insert(feature.id, mode).is_none() {
                    patches.push(patch);
                }
            }
            feature::Change::Features(changes)
                .prepare(&store, &prepared, &progress)?
                .apply(&mut store, &prepared, &progress)?;
            if let Some((path, exists)) = create {
                if !exists {
                    coexist::create(&store.target, &path, &progress)?;
                }
                println!("入口：{}", store::display(&coexist::launch_path(&path)));
            } else {
                for patch in patches {
                    println!(
                        "{}：{}",
                        patch.feature.name,
                        patch.label(patch.state(&store))
                    );
                }
            }
        }
        "update" => {
            let changed = feature::Change::Update(inherited.as_ref())
                .prepare(&store, &prepared, &progress)?
                .apply(&mut store, &prepared, &progress)?;
            println!(
                "{}",
                if changed {
                    "已更新补丁"
                } else {
                    "无需更新补丁"
                }
            );
        }
        "restore" => {
            let changed = feature::Change::Restore
                .prepare(&store, &prepared, &progress)?
                .apply(&mut store, &prepared, &progress)?;
            println!(
                "{}",
                if changed {
                    "已恢复原版"
                } else {
                    "已是原版"
                }
            );
        }
        _ => unreachable!(),
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
