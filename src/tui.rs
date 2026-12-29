use std::{
    collections::{BTreeMap, VecDeque},
    io::{IsTerminal, Stdout, Write, stdout},
    path::{Path, PathBuf},
    sync::mpsc::{self, RecvTimeoutError},
    thread,
    time::{Duration, Instant},
};

use crossterm::{
    cursor::{Hide, MoveTo, Show},
    event::{self, Event, KeyCode, KeyEventKind, KeyModifiers},
    execute, queue,
    style::{Attribute, Print, SetAttribute, StyledContent, Stylize, style},
    terminal::{
        self, BeginSynchronizedUpdate, Clear, ClearType, EndSynchronizedUpdate,
        EnterAlternateScreen, LeaveAlternateScreen,
    },
};
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

use crate::{
    Result, feature,
    feature::{Change, Plan, State},
    inherit, install,
    progress::{FRAME, Progress, Step},
    store::{self, Store},
};

type Line = StyledContent<String>;

struct Item {
    marker: &'static str,
    label: Line,
    value: String,
    detail: String,
    toggle: Option<Toggle>,
}

struct Toggle {
    id: &'static str,
    modes: usize,
    state: State,
    outdated: bool,
}

impl Toggle {
    fn press(&self, changes: &mut BTreeMap<&'static str, Option<usize>>) {
        let queued = changes.get(self.id);
        let state = queued.map_or(self.state, |mode| {
            mode.map_or(State::Disabled, State::Enabled)
        });
        let next = match state {
            State::Enabled(index) if queued.is_none() && self.outdated => Some(index),
            State::Enabled(index) => (index + 1 < self.modes).then_some(index + 1),
            _ => Some(0),
        };
        if !self.outdated && self.state == next.map_or(State::Disabled, State::Enabled) {
            changes.remove(self.id);
        } else {
            changes.insert(self.id, next);
        }
    }
}

impl Item {
    fn action(label: StyledContent<&str>) -> Self {
        Self {
            marker: ">",
            label: label.style().apply((*label.content()).to_owned()),
            value: String::new(),
            detail: String::new(),
            toggle: None,
        }
    }

    fn feature(
        patch: &feature::Prepared,
        store: &Store,
        label: &str,
        pending: Option<&Plan<'_>>,
    ) -> Result<Self> {
        let error = patch.error(store);
        let state = patch.state(store);
        let outdated = error.is_none() && patch.outdated(store, state)?;
        let toggle = Toggle {
            id: patch.feature.id,
            modes: patch.edits.as_ref().map_or(0, Vec::len),
            state,
            outdated,
        };
        let label = label.to_owned();
        Ok(Self {
            marker: if state.enabled() { "■" } else { "□" },
            label: if error.is_some() {
                label.red()
            } else if outdated || pending.is_some() {
                label.dark_green()
            } else {
                style(label)
            },
            value: if error.is_some() {
                "不可用".to_owned()
            } else if let Some(plan) = pending {
                occupied_feature(patch, state, plan)
            } else {
                patch.status(state, outdated)
            },
            toggle: (error.is_none() && pending.is_none()).then_some(toggle),
            detail: error.unwrap_or_else(|| patch.feature.description.to_owned()),
        })
    }
}

fn navigate(key: KeyCode, len: usize, selected: &mut usize) -> Option<bool> {
    match key {
        KeyCode::Up => *selected = (*selected + len - 1) % len,
        KeyCode::Down => *selected = (*selected + 1) % len,
        KeyCode::Home | KeyCode::PageUp => *selected = 0,
        KeyCode::End | KeyCode::PageDown => *selected = len - 1,
        KeyCode::Enter | KeyCode::Right | KeyCode::Char(' ') => return Some(true),
        KeyCode::Esc | KeyCode::Left => return Some(false),
        _ => {}
    }
    None
}

fn toggles(items: &[Item], selected: &mut usize, keys: &mut VecDeque<KeyCode>) -> Change<'static> {
    let mut changes = BTreeMap::new();
    let mut cursor = *selected;
    let mut remaining = keys.iter();
    let mut consumed = 0;
    while let Some(toggle) = &items[cursor].toggle {
        toggle.press(&mut changes);
        *selected = cursor;
        consumed = keys.len() - remaining.len();
        if remaining.find_map(|&key| navigate(key, items.len(), &mut cursor)) != Some(true) {
            break;
        }
    }
    keys.drain(..consumed);
    Change::Features(changes)
}

struct Screen {
    output: Stdout,
    rows: u16,
    alternate: bool,
    exiting: bool,
    keys: VecDeque<KeyCode>,
    #[cfg(windows)]
    pressed: std::collections::HashSet<KeyCode>,
}

impl Screen {
    fn open() -> Result<Self> {
        let mut screen = Self {
            output: stdout(),
            rows: 0,
            alternate: true,
            exiting: false,
            keys: VecDeque::new(),
            #[cfg(windows)]
            pressed: Default::default(),
        };
        terminal::enable_raw_mode()?;
        execute!(
            screen.output,
            Clear(ClearType::All),
            Clear(ClearType::Purge),
            MoveTo(0, 0),
            EnterAlternateScreen,
            Hide,
        )?;
        Ok(screen)
    }

    fn draw(
        &mut self,
        title: &str,
        lines: Vec<Line>,
        selected: Option<(usize, usize)>,
    ) -> Result<()> {
        let (width, height) = terminal::size()?;
        queue!(
            self.output,
            BeginSynchronizedUpdate,
            MoveTo(0, 0),
            SetAttribute(Attribute::Bold),
            Print(clip(
                &format!("==== BetterWX [{title}] ===="),
                width as usize
            )),
            SetAttribute(Attribute::Reset),
            Clear(ClearType::UntilNewLine),
            MoveTo(0, 1),
            Clear(ClearType::UntilNewLine),
        )?;
        for (index, line) in lines
            .iter()
            .take(height.saturating_sub(2) as usize)
            .enumerate()
        {
            queue!(self.output, MoveTo(0, index as u16 + 2))?;
            let text = clip(line.content(), width as usize);
            if let Some((_, count)) = selected.filter(|(row, _)| *row == index) {
                let end = text
                    .char_indices()
                    .nth(count)
                    .map_or(text.len(), |(index, _)| index);
                let mut appearance = *line.style();
                appearance.attributes.set(Attribute::Reverse);
                queue!(
                    self.output,
                    Print(appearance.apply(&text[..end])),
                    Print(line.style().apply(&text[end..]))
                )?;
            } else {
                queue!(self.output, Print(line.style().apply(text)))?;
            }
            queue!(
                self.output,
                SetAttribute(Attribute::Reset),
                Clear(ClearType::UntilNewLine),
            )?;
        }
        let end = (lines.len() + 2).min(height as usize);
        if end < height as usize {
            queue!(
                self.output,
                MoveTo(0, end as u16),
                Clear(ClearType::FromCursorDown)
            )?;
        }
        queue!(self.output, EndSynchronizedUpdate)?;
        self.output.flush()?;
        self.rows = end as u16;
        Ok(())
    }

    fn key(&mut self) -> Result<Option<KeyCode>> {
        match self.keys.pop_front() {
            Some(key) => Ok(Some(key)),
            None => self.read_key(),
        }
    }

    fn read_key(&mut self) -> Result<Option<KeyCode>> {
        let Event::Key(key) = event::read()? else {
            return Ok(None);
        };
        #[cfg(windows)]
        if matches!(
            key.code,
            KeyCode::Enter | KeyCode::Right | KeyCode::Char(' ')
        ) {
            if key.kind == KeyEventKind::Release {
                self.pressed.remove(&key.code);
            } else if !self.pressed.insert(key.code) {
                return Ok(None);
            }
        }
        if key.kind == KeyEventKind::Release {
            return Ok(None);
        }
        if key.modifiers.contains(KeyModifiers::CONTROL) && key.code == KeyCode::Char('c') {
            self.exiting = true;
            return Ok(Some(KeyCode::Esc));
        }
        Ok(Some(key.code))
    }

    fn select(
        &mut self,
        title: &str,
        heading: &str,
        items: &[Item],
        selected: &mut usize,
        notice: &str,
        help: &str,
    ) -> Result<bool> {
        let label_width = items
            .iter()
            .map(|item| item.label.content().width())
            .max()
            .unwrap_or_default();
        loop {
            let (width, height) = terminal::size()?;
            let mut footer = Vec::new();
            let item = &items[*selected];
            let detail = &item.detail;
            if !detail.is_empty() {
                footer.push(style(String::new()));
                footer.extend(wrap(detail, width as usize).into_iter().map(style));
            }
            if !notice.is_empty() && notice != detail {
                footer.push(style(String::new()));
                footer.extend(
                    wrap(notice, width as usize)
                        .into_iter()
                        .map(|line| line.red()),
                );
            }
            footer.push(style(String::new()));
            footer.extend(help.lines().map(|line| line.to_owned().bold()));
            let mut lines = Vec::new();
            if !heading.is_empty() {
                lines.push(style(heading.to_owned()));
                lines.push(style(String::new()));
            }
            let offset = lines.len();
            let visible = (height as usize)
                .saturating_sub(footer.len() + offset + 2)
                .max(1);
            let start = selected.saturating_sub(visible - 1);
            lines.extend(items.iter().enumerate().skip(start).take(visible).map(
                |(index, item)| {
                    item.label.style().apply(format!(
                        "  {} {}{}    {}",
                        item.marker,
                        item.label.content(),
                        " ".repeat(label_width - item.label.content().width()),
                        if index == *selected { &item.value } else { "" },
                    ))
                },
            ));
            lines.extend(footer);
            self.draw(
                title,
                lines,
                Some((
                    offset + *selected - start,
                    item.label.content().chars().count() + label_width
                        - item.label.content().width()
                        + 7,
                )),
            )?;
            let Some(key) = self.key()? else {
                continue;
            };
            if let Some(accept) = navigate(key, items.len(), selected) {
                if accept && items[*selected].toggle.is_some() {
                    while event::poll(Duration::ZERO)? {
                        if let Some(key) = self.read_key()? {
                            self.keys.push_back(key);
                        }
                    }
                }
                return Ok(accept);
            }
        }
    }

    fn work<T: Send>(
        &mut self,
        title: &str,
        detail: &str,
        operation: impl FnOnce(&Progress) -> Result<T> + Send,
    ) -> Result<Option<T>> {
        let progress = Progress::default();
        let (sender, receiver) = mpsc::sync_channel(1);
        thread::scope(|scope| {
            let worker_progress = progress.clone();
            scope.spawn(move || {
                let _ = sender.send(operation(&worker_progress));
            });
            let mut cancelled = false;
            let started = Instant::now();
            let mut deadline = started;
            loop {
                let (width, height) = terminal::size()?;
                let steps = progress.steps();
                let mut lines: Vec<Line> = wrap(detail, width as usize)
                    .into_iter()
                    .map(style)
                    .collect();
                lines.push(style(String::new()));
                let records = progress.records();
                let mut current = Vec::new();
                if let Some((step, text)) = steps.iter().rev().find_map(|step| {
                    let text = step.text();
                    (!text.finished).then_some((step, text))
                }) {
                    let name = step.group.as_deref().unwrap_or(&step.name);
                    step.request();
                    let mut detail = text.detail.lines();
                    let heading = if step.total != 0 {
                        format!(
                            "{name}：{}/{} {}；",
                            step.completed(),
                            step.total,
                            step.unit
                        )
                    } else {
                        format!("{name}：")
                    };
                    let size = (width as usize).saturating_sub(heading.width());
                    current.push(style(clip(
                        &format!("{heading}{}", bar(step, size, started.elapsed())),
                        width as usize,
                    )));
                    if step.total == 0
                        && let Some(line) = detail.next()
                    {
                        current.push(style(clip(&format!("  {line}"), width as usize)));
                    }
                    current.push(style(clip(
                        &format!("  {}", detail.collect::<Vec<_>>().join("；")),
                        width as usize,
                    )));
                }
                let available = (height as usize).saturating_sub(lines.len() + current.len() + 4);
                let logs = records.iter().flat_map(|record| {
                    let name = record.group.as_deref().unwrap_or(&record.name);
                    record.detail.lines().flat_map(move |line| {
                        wrap(&format!("{name}：{line}"), width as usize)
                            .into_iter()
                            .map(style)
                    })
                });
                let logs: Vec<_> = logs.rev().take(available).collect();
                lines.extend(logs.into_iter().rev());
                lines.extend(current);
                lines.push(style(String::new()));
                lines.push(
                    (if cancelled {
                        "正在取消…".to_owned()
                    } else {
                        "Esc 取消".to_owned()
                    })
                    .bold(),
                );
                self.draw(title, lines, None)?;
                if event::poll(Duration::ZERO)?
                    && let Some(key) = self.read_key()?
                {
                    if key == KeyCode::Esc {
                        cancelled = true;
                        progress.cancel();
                    } else {
                        self.keys.push_back(key);
                    }
                }
                deadline += FRAME;
                match receiver.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
                    Ok(result) => {
                        return if cancelled {
                            Ok(None)
                        } else {
                            result.map(Some)
                        };
                    }
                    Err(RecvTimeoutError::Timeout) => {}
                    Err(RecvTimeoutError::Disconnected) => return Err("处理线程已中断".into()),
                }
                if deadline < Instant::now() {
                    deadline = Instant::now();
                }
            }
        })
    }

    fn sources(&mut self, store: &mut Store, targets: &[PathBuf]) -> Result<bool> {
        for target in targets {
            let Some(file) = store.files.get_mut(target) else {
                continue;
            };
            if file.confirmed || file.source_issue.is_none() {
                continue;
            }
            let items = [
                Item::action(style("无视风险继续操作")),
                Item::action(style("返回")),
            ];
            let notice = format!(
                "{} 似乎被修改过。\n\n如果以当前文件为基准进行修补，可能导致部分功能异常，推荐重新安装再来修补。",
                store::display(target),
            );
            let mut selected = 0;
            if !self.select(
                "基准存在改动",
                "",
                &items,
                &mut selected,
                &notice,
                "方向键 选择\n回车键 确定\nEsc 返回",
            )? || selected == 1
            {
                return Ok(false);
            }
            file.confirmed = true;
        }
        Ok(true)
    }

    fn change<'a>(
        &mut self,
        store: &mut Store,
        prepared: &'a [feature::Prepared],
        change: Change<'a>,
        pending: Option<Plan<'a>>,
    ) -> Result<(Option<Plan<'a>>, String)> {
        let detail = format!(" -- {}", version(&store.target)?);
        let retry = pending.is_some();
        let plan = match pending {
            Some(plan) => plan,
            None => match self.work("准备文件内容", &detail, |progress| {
                change.prepare(store, prepared, progress)
            }) {
                Ok(Some(plan)) => plan,
                Ok(None) => return Ok((None, String::new())),
                Err(error) => return Ok((None, error.to_string())),
            },
        };
        if !self.sources(store, &plan.targets)? {
            return Ok((None, String::new()));
        }
        let occupied = match store.write_error(&plan.targets) {
            Some(store::WriteError::Occupied) => true,
            Some(store::WriteError::Failed(error)) => return Ok((None, error)),
            None => false,
        };
        if occupied && !retry {
            return Ok((Some(plan), String::new()));
        }
        let notice = match self.work("写入", &detail, |progress| {
            apply(store, prepared, plan, occupied, progress)
        }) {
            Ok(_) => String::new(),
            Err(error) => error.to_string(),
        };
        Ok((None, notice))
    }

    fn about(&mut self) -> Result<()> {
        self.draw("关于", Vec::new(), None)?;
        execute!(self.output, MoveTo(0, 2))?;
        let body = format!(
            "\x1b[1m   BetterWX v{}\n\x1b[0m   By zetaloop\n\n[",
            env!("CARGO_PKG_VERSION")
        );
        let mut bytes = Vec::new();
        for (index, byte) in body.bytes().chain(Some(0)).enumerate() {
            bytes.push(byte);
            if let Ok(text) = std::str::from_utf8(&bytes) {
                self.output
                    .write_all(if text == "\n" { b"\r\n" } else { &bytes })?;
                self.output.flush()?;
                bytes.clear();
            }
            sleep(index as u32 % 2);
        }
        let repository = "github.com/zetaloop/BetterWX";
        for (index, byte) in repository.bytes().chain(Some(0)).enumerate() {
            let frame = format!(
                "\x1b[34;1m\x1b[4m\x1b]8;;https://{repository}\x1b\\{}\x1b]8;;\x1b\\\x1b[0m]\x1b[1D",
                char::from(byte)
            );
            self.output.write_all(frame.as_bytes())?;
            self.output.flush()?;
            sleep(index as u32 % 2);
        }
        execute!(
            self.output,
            Print("]\r\n\r\n"),
            Print("  > 返回   ".reverse())
        )?;
        self.rows = 8;
        while self.key()?.is_none() {}
        Ok(())
    }

    fn finish(&mut self) -> Result<()> {
        let heading = "==== BetterWX [退出] ====";
        execute!(
            self.output,
            MoveTo(0, 0),
            Print(heading.bold()),
            Clear(ClearType::UntilNewLine)
        )?;
        let start = Instant::now();
        for row in (2..self.rows).rev() {
            let remaining = f64::from(row - 2) / f64::from(self.rows - 2);
            let deadline = start + Duration::from_millis(350).mul_f64(1.0 - remaining.sqrt());
            sleep(
                deadline
                    .saturating_duration_since(Instant::now())
                    .as_millis() as u32,
            );
            execute!(self.output, MoveTo(0, row), Clear(ClearType::CurrentLine))?;
        }
        let banner = format!("  BetterWX v{}  ", env!("CARGO_PKG_VERSION"));
        execute!(self.output, MoveTo(1, 2), SetAttribute(Attribute::Reverse))?;
        let mut written = 0;
        for tick in 0..39 {
            let visible = (tick + 1) * banner.len() / 39;
            self.output
                .write_all(&banner.as_bytes()[written..visible])?;
            self.output.flush()?;
            written = visible;
            sleep(tick as u32 % 2);
        }
        sleep(250);
        execute!(
            self.output,
            SetAttribute(Attribute::Reset),
            BeginSynchronizedUpdate,
            LeaveAlternateScreen,
        )?;
        self.alternate = false;
        execute!(
            self.output,
            Print(heading.bold()),
            Print("\r\n\r\n "),
            Print(banner.reverse()),
            Print("\r\n"),
            EndSynchronizedUpdate,
        )?;
        Ok(())
    }
}

fn sleep(milliseconds: u32) {
    #[cfg(windows)]
    unsafe {
        windows_sys::Win32::System::Threading::Sleep(milliseconds)
    };
    #[cfg(not(windows))]
    thread::sleep(Duration::from_millis(milliseconds as u64));
}

impl Drop for Screen {
    fn drop(&mut self) {
        let _ = execute!(
            self.output,
            EndSynchronizedUpdate,
            SetAttribute(Attribute::Reset),
            Show,
        );
        if self.alternate {
            let _ = execute!(self.output, LeaveAlternateScreen);
        }
        let _ = terminal::disable_raw_mode();
    }
}

fn clip(text: &str, width: usize) -> String {
    if text.width() <= width {
        return text.to_owned();
    }
    let mut length = 0;
    let mut result = String::new();
    for character in text.chars() {
        length += character.width().unwrap_or(0);
        if length >= width {
            break;
        }
        result.push(character);
    }
    if width != 0 {
        result.push('…');
    }
    result
}

fn wrap(text: &str, width: usize) -> Vec<String> {
    let mut lines = Vec::new();
    let mut line = String::new();
    let mut length = 0;
    for character in text.chars() {
        let size = character.width().unwrap_or(0);
        if character == '\n' || (!line.is_empty() && length + size > width) {
            lines.push(std::mem::take(&mut line));
            length = 0;
        }
        if character != '\n' {
            line.push(character);
            length += size;
        }
    }
    if !line.is_empty() {
        lines.push(line);
    }
    lines
}

fn bar(step: &Step, width: usize, elapsed: Duration) -> String {
    if step.total == 0 {
        let mut cells = vec![' '; width];
        cells[..width.div_ceil(4)].fill('█');
        if !cells.is_empty() {
            cells.rotate_right((elapsed.as_millis() / 50) as usize % width);
        }
        return cells.into_iter().collect();
    }
    let fraction = step.completed() as f64 / step.total as f64;
    let cells = width.saturating_sub(8);
    let units = (fraction * cells as f64 * 8.0) as usize;
    let whole = units / 8;
    let partial = units % 8;
    let mut result = "█".repeat(whole);
    if partial != 0 {
        result.push([' ', '▏', '▎', '▍', '▌', '▋', '▊', '▉'][partial]);
    }
    result.push_str(&" ".repeat(cells.saturating_sub(whole + usize::from(partial != 0))));
    format!("{result} {:5.1}%", fraction * 100.0)
}

pub fn version(path: &Path) -> Result<String> {
    if cfg!(target_os = "macos") {
        return install::version(path);
    }
    Ok(path
        .parent()
        .unwrap_or(path)
        .file_name()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned())
}

fn occupied(action: &str) -> String {
    format!("再按一下可以结束进程以继续{action}")
}

fn occupied_feature(patch: &feature::Prepared, state: State, plan: &Plan<'_>) -> String {
    let Change::Features(changes) = &plan.change else {
        unreachable!()
    };
    let Some(&mode) = changes.get(patch.feature.id).filter(|_| changes.len() == 1) else {
        return occupied("写入");
    };
    match mode {
        None => occupied("关闭"),
        Some(i) if state == State::Enabled(i) => occupied("更新"),
        Some(i) if patch.feature.modes.len() > 1 => {
            occupied(&format!("切换为{}", patch.label(State::Enabled(i))))
        }
        Some(_) => occupied("开启"),
    }
}

fn apply(
    store: &mut Store,
    prepared: &[feature::Prepared],
    plan: Plan<'_>,
    terminate: bool,
    progress: &Progress,
) -> Result<()> {
    #[cfg(not(windows))]
    let _ = terminate;
    #[cfg(windows)]
    if terminate {
        let step = progress.activity("查询占用进程");
        step.detail(
            plan.targets
                .iter()
                .map(|path| store::display(path))
                .collect::<Vec<_>>()
                .join("\n"),
        );
        let processes = crate::process::using(&plan.targets)?;
        step.finish(
            processes
                .iter()
                .map(|process| process.description())
                .collect::<Vec<_>>()
                .join("、"),
        );
        for process in processes {
            progress.check()?;
            process.terminate(progress)?;
        }
    }
    plan.apply(store, prepared, progress).map(|_| ())
}

fn coexist(
    screen: &mut Screen,
    store: &mut Store,
    prepared: &[feature::Prepared],
    patch: &feature::Prepared,
) -> Result<()> {
    let detail = format!(" -- {}", version(&store.target)?);
    let mut selected = 0;
    let mut pending = None;
    let mut notice = String::new();
    loop {
        let state = patch.state(store);
        let enabled = state.enabled();
        let support = Item::feature(patch, store, "共存支持", pending.as_ref())?;
        let mut items = vec![support];
        if enabled {
            for letter in (b'A'..=b'Z').map(char::from) {
                let path = crate::coexist::entry(&store.target, letter)?;
                let state = crate::coexist::exists(&path);
                let exists = state.as_ref().is_ok_and(|exists| *exists);
                items.push(Item {
                    marker: if exists { "■" } else { "□" },
                    label: if state.is_err() {
                        letter.to_string().red()
                    } else {
                        style(letter.to_string())
                    },
                    value: if state.is_err() {
                        "不可用".to_owned()
                    } else if exists {
                        "已创建".to_owned()
                    } else {
                        "未创建".to_owned()
                    },
                    detail: state.err().map_or_else(
                        || store::display(&crate::coexist::launch_path(&path)),
                        |error| error.to_string(),
                    ),
                    toggle: None,
                });
            }
        }
        items.push(Item::action(style("返回")));
        if !screen.select(
            "共存",
            &detail,
            &items,
            &mut selected,
            &notice,
            "方向键 选择\n回车键 切换\nEsc 返回",
        )? || selected == items.len() - 1
        {
            return Ok(());
        }
        if selected == 0 {
            if let Some(error) = patch.error(store) {
                notice = error;
                continue;
            }
            let change = toggles(&items, &mut selected, &mut screen.keys);
            (pending, notice) = screen.change(store, prepared, change, pending.take())?;
            if screen.exiting {
                return Ok(());
            }
            continue;
        }
        pending = None;
        let letter = char::from(b'A' + selected as u8 - 1);
        let path = crate::coexist::entry(&store.target, letter)?;
        let exists = match crate::coexist::exists(&path) {
            Ok(exists) => exists,
            Err(error) => {
                notice = error.to_string();
                continue;
            }
        };
        let result = screen.work(
            if exists {
                "删除共存入口"
            } else {
                "创建共存入口"
            },
            &detail,
            |progress| {
                if exists {
                    crate::coexist::remove(&path, progress)
                } else {
                    crate::coexist::create(&store.target, &path, progress)
                }
            },
        );
        notice = match result {
            Ok(_) => String::new(),
            Err(error) => error.to_string(),
        };
        if screen.exiting {
            return Ok(());
        }
    }
}

fn sound(
    screen: &mut Screen,
    store: &Store,
    patch: &feature::Prepared,
    sound: &crate::sound::Sound,
) -> Result<()> {
    let path = sound.path(&store.target)?;
    let detail = format!(" -- {}", version(&store.target)?);
    let mut selected = 0;
    let mut notice = String::new();
    loop {
        let description = format!("{}\n重启微信后生效", store::display(&path));
        let mut replace = Item::action(style("更换提示音"));
        replace.detail = description.clone();
        let mut restore = Item::action(style("恢复默认"));
        restore.detail = description;
        let items = [replace, restore, Item::action(style("返回"))];
        if !screen.select(
            sound.name,
            &detail,
            &items,
            &mut selected,
            &notice,
            "方向键 选择\n回车键 确定\nEsc 返回",
        )? || selected == items.len() - 1
        {
            return Ok(());
        }
        let file = if selected == 0 {
            match crate::sound::pick(sound) {
                Ok(Some(path)) => Some(path),
                Ok(None) => continue,
                Err(error) => {
                    notice = error.to_string();
                    continue;
                }
            }
        } else {
            None
        };
        notice = match screen.work(sound.name, &detail, |progress| match selected {
            0 => sound.import(
                &store.target,
                file.as_deref().ok_or("缺少音频文件")?,
                progress,
            ),
            1 => sound.restore(
                &mut crate::qrc::Source::loaded(store, std::slice::from_ref(patch)),
                progress,
            ),
            _ => unreachable!(),
        }) {
            Ok(_) => String::new(),
            Err(error) => error.to_string(),
        };
        if screen.exiting {
            return Ok(());
        }
    }
}

fn sounds(
    screen: &mut Screen,
    store: &mut Store,
    prepared: &[feature::Prepared],
    patch: &feature::Prepared,
) -> Result<()> {
    let detail = format!(" -- {}", version(&store.target)?);
    let mut selected = 0;
    let mut pending = None;
    let mut notice = String::new();
    loop {
        let mut support = Item::feature(patch, store, "外置提示音支持", pending.as_ref())?;
        if patch.error(store).is_none() {
            support.detail = "启用后可以编辑外置提示音".to_owned();
        }
        let mut items = vec![support];
        if patch.state(store).enabled() {
            for sound in crate::sound::SOUNDS {
                let mut item = Item::action(style(sound.name));
                item.detail = store::display(&sound.path(&store.target)?);
                items.push(item);
            }
        }
        items.push(Item::action(style("返回")));
        if !screen.select(
            "提示音",
            &detail,
            &items,
            &mut selected,
            &notice,
            "方向键 选择\n回车键 确定\nEsc 返回",
        )? || selected == items.len() - 1
        {
            return Ok(());
        }
        if selected != 0 {
            pending = None;
            notice = match sound(screen, store, patch, &crate::sound::SOUNDS[selected - 1]) {
                Ok(()) => String::new(),
                Err(error) => error.to_string(),
            };
            if screen.exiting {
                return Ok(());
            }
            continue;
        }
        if let Some(error) = patch.error(store) {
            notice = error;
            continue;
        }
        let change = toggles(&items, &mut selected, &mut screen.keys);
        (pending, notice) = screen.change(store, prepared, change, pending.take())?;
        if screen.exiting {
            return Ok(());
        }
    }
}

fn icon(
    screen: &mut Screen,
    store: &mut Store,
    prepared: &[feature::Prepared],
    patch: &feature::Prepared,
) -> Result<()> {
    let detail = format!(" -- {}", version(&store.target)?);
    let patches: Vec<_> = prepared
        .iter()
        .find(|item| item.feature.id == crate::tray::FEATURE.id)
        .into_iter()
        .chain([patch])
        .collect();
    let mut selected = 0;
    let mut pending: Option<(usize, Plan<'_>)> = None;
    let mut notice = String::new();
    loop {
        let mut items: Vec<_> = patches
            .iter()
            .enumerate()
            .map(|(index, patch)| {
                let label = if patch.feature.id == crate::icon::FEATURE.id {
                    "外置图标支持"
                } else {
                    patch.feature.name
                };
                Item::feature(
                    patch,
                    store,
                    label,
                    pending
                        .as_ref()
                        .filter(|(item, _)| *item == index)
                        .map(|(_, plan)| plan),
                )
            })
            .collect::<Result<_>>()?;
        if patch.state(store).enabled() {
            let path = crate::icon::location(store)?;
            for label in ["更换图标", "恢复默认"] {
                let mut item = Item::action(style(label));
                item.detail = format!("{}\n重启微信后生效", store::display(&path));
                items.push(item);
            }
        }
        items.push(Item::action(style("返回")));
        if !screen.select(
            "托盘图标",
            &detail,
            &items,
            &mut selected,
            &notice,
            "方向键 选择\n回车键 确定\nEsc 返回",
        )? || selected == items.len() - 1
        {
            return Ok(());
        }
        if let Some(patch) = patches.get(selected) {
            if let Some(error) = patch.error(store) {
                notice = error;
                continue;
            }
            let plan = pending
                .take()
                .filter(|(index, _)| *index == selected)
                .map(|(_, plan)| plan);
            let change = toggles(&items, &mut selected, &mut screen.keys);
            let (retry, message) = screen.change(store, prepared, change, plan)?;
            pending = retry.map(|plan| (selected, plan));
            notice = message;
            if screen.exiting {
                return Ok(());
            }
            continue;
        }
        pending = None;
        let file = if selected == patches.len() {
            match crate::icon::pick() {
                Ok(Some(path)) => Some(path),
                Ok(None) => continue,
                Err(error) => {
                    notice = error.to_string();
                    continue;
                }
            }
        } else {
            None
        };
        notice = match screen.work(patch.feature.name, &detail, |progress| match selected {
            index if index == patches.len() => crate::icon::import(
                &store.target,
                file.as_deref().ok_or("缺少图片文件")?,
                progress,
            ),
            index if index == patches.len() + 1 => crate::icon::restore(
                &mut crate::qrc::Source::loaded(store, std::slice::from_ref(patch)),
                progress,
            ),
            _ => unreachable!(),
        }) {
            Ok(_) => String::new(),
            Err(error) => error.to_string(),
        };
        if screen.exiting {
            return Ok(());
        }
    }
}

fn configure(screen: &mut Screen, path: &Path) -> Result<()> {
    let detail = format!(" -- {}", version(path)?);
    let Some((mut store, prepared, inherited)) = screen.work("分析", &detail, |progress| {
        let mut store = Store::open(path, progress)?;
        let prepared = feature::scan(&mut store, progress)?;
        feature::inspect(&mut store, &prepared, progress)?;
        let inherited = inherit::find(&store, &prepared, progress)?;
        Ok((store, prepared, inherited))
    })?
    else {
        return Ok(());
    };
    let menu: Vec<_> = prepared
        .iter()
        .filter(|patch| patch.feature.id != crate::tray::FEATURE.id)
        .collect();
    let mut selected: usize = 0;
    let mut notice = store
        .files
        .values()
        .filter_map(|file| file.source_issue.as_deref())
        .collect::<Vec<_>>()
        .join("\n");
    let mut inherited = inherited.as_ref();
    let mut pending: Option<(usize, Plan<'_>)> = None;
    let mut outdated = false;
    loop {
        if inherited.is_some() && store.files[&store.target].backed_up()? {
            inherited = None;
        }
        let updates = feature::updates(&store, &prepared, inherited)?;
        if outdated && updates.is_empty() {
            selected = selected.saturating_sub(1);
        }
        outdated = !updates.is_empty();
        let offset = usize::from(outdated);
        let mut items: Vec<Item> = menu
            .iter()
            .enumerate()
            .map(|(index, patch)| {
                if let Some((_, name)) = [
                    (crate::coexist::FEATURE.id, "共存"),
                    (crate::sound::FEATURE.id, "提示音"),
                    (crate::icon::FEATURE.id, "托盘图标"),
                ]
                .into_iter()
                .find(|(id, _)| *id == patch.feature.id)
                {
                    let mut item = Item::action(style(name));
                    item.detail = patch.feature.description.to_owned();
                    return Ok(item);
                }
                Item::feature(
                    patch,
                    &store,
                    patch.feature.name,
                    pending
                        .as_ref()
                        .filter(|(item, _)| *item == index)
                        .map(|(_, plan)| plan),
                )
            })
            .collect::<Result<_>>()?;
        if outdated {
            let mut update = Item::action("更新补丁".dark_green());
            update.detail = updates.join("\n");
            if pending
                .as_ref()
                .is_some_and(|(item, _)| *item == menu.len() + 1)
            {
                update.value = occupied("更新");
            }
            items.insert(0, update);
        }
        let mut restore = Item::action(style("恢复原版"));
        restore.detail = "还原已备份的原版文件".to_owned();
        if pending
            .as_ref()
            .is_some_and(|(item, _)| *item == menu.len())
        {
            restore.label = restore.label.dark_green();
            restore.value = occupied("恢复");
        } else if store.changed().is_empty() {
            restore.value = if store.files.values().any(|file| file.source_issue.is_some()) {
                "缺少原版备份"
            } else {
                "已是原版"
            }
            .to_owned();
        }
        items.extend([restore, Item::action(style("返回"))]);
        if !screen.select(
            "功能",
            &detail,
            &items,
            &mut selected,
            &notice,
            "方向键 选择\n回车键 切换\nEsc 返回",
        )? {
            return Ok(());
        };
        let index = |row: usize| row.checked_sub(offset).unwrap_or(menu.len() + 1);
        let current = index(selected);
        let change = if outdated && selected == 0 {
            Change::Update(inherited)
        } else if let Some(patch) = menu.get(current) {
            if [
                crate::coexist::FEATURE.id,
                crate::sound::FEATURE.id,
                crate::icon::FEATURE.id,
            ]
            .contains(&patch.feature.id)
            {
                pending = None;
                let result = if patch.feature.id == crate::coexist::FEATURE.id {
                    coexist(screen, &mut store, &prepared, patch)
                } else if patch.feature.id == crate::sound::FEATURE.id {
                    sounds(screen, &mut store, &prepared, patch)
                } else {
                    icon(screen, &mut store, &prepared, patch)
                };
                notice = match result {
                    Ok(()) => String::new(),
                    Err(error) => error.to_string(),
                };
                if screen.exiting {
                    return Ok(());
                }
                continue;
            }
            if let Some(error) = patch.error(&store) {
                notice = error;
                continue;
            }
            toggles(&items, &mut selected, &mut screen.keys)
        } else if current == menu.len() {
            Change::Restore
        } else {
            return Ok(());
        };
        let plan = pending
            .take()
            .filter(|(item, _)| *item == current)
            .map(|(_, plan)| plan);
        let (retry, message) = screen.change(&mut store, &prepared, change, plan)?;
        pending = retry.map(|plan| (index(selected), plan));
        notice = message;
        if screen.exiting {
            return Ok(());
        }
    }
}

pub fn run() -> Result<()> {
    if !std::io::stdin().is_terminal() || !stdout().is_terminal() {
        return Err("交互界面需要终端；命令行用法见 --help".into());
    }
    let mut screen = Screen::open()?;
    let mut notice = String::new();
    let mut versions = match install::scan() {
        Ok(versions) => versions,
        Err(error) => {
            notice = error.to_string();
            Vec::new()
        }
    };
    let mut selected = 0;
    while !screen.exiting {
        let mut items: Vec<Item> = versions
            .iter()
            .map(|file| {
                Ok(Item {
                    marker: ">",
                    label: style(version(file)?),
                    value: String::new(),
                    detail: store::display(file),
                    toggle: None,
                })
            })
            .collect::<Result<_>>()?;
        items.extend([
            Item::action(style("手动选择")),
            Item::action(style("刷新列表")),
            Item::action(style("关于")),
            Item::action("退出".red()),
        ]);
        if !screen.select(
            "选择版本",
            "",
            &items,
            &mut selected,
            &notice,
            "方向键 选择\n回车键 确定\nEsc 退出",
        )? {
            break;
        }
        if selected == versions.len() + 1 {
            match install::scan() {
                Ok(found) => {
                    versions = found;
                    notice.clear();
                }
                Err(error) => notice = error.to_string(),
            }
            selected = 0;
            continue;
        }
        if selected == versions.len() + 2 {
            screen.about()?;
            continue;
        }
        if selected == versions.len() + 3 {
            break;
        }
        let path = if let Some(path) = versions.get(selected) {
            path.clone()
        } else {
            match install::pick() {
                Ok(Some(path)) => {
                    if !versions.contains(&path) {
                        versions.push(path.clone());
                        selected = versions.len() - 1;
                    }
                    path
                }
                Ok(None) => continue,
                Err(error) => {
                    notice = error.to_string();
                    continue;
                }
            }
        };
        notice = match configure(&mut screen, &path) {
            Ok(()) => String::new(),
            Err(error) => error.to_string(),
        };
    }
    screen.finish()
}
