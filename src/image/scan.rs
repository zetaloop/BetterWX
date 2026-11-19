use std::{collections::BTreeSet, ops::Range, sync::mpsc, thread};

use object::{Architecture, Object};

use super::{Memory, arm64, constants::Literals, x64};
use crate::{
    Result,
    progress::{Progress, Step},
};

const GROUP: usize = 16;
const BATCH: usize = 1024;

pub(super) enum Event {
    Reference(u64, usize, u64, bool),
    End(Literals),
}

#[derive(Default)]
pub(super) struct Decoder {
    x64: x64::Analysis,
    arm64: arm64::Analysis,
}

impl Decoder {
    pub(super) fn function(
        &mut self,
        memory: Memory<'_, '_>,
        function: &Range<u64>,
        queries: &BTreeSet<String>,
        mut record: impl FnMut(u64, usize, u64, bool) -> Result<()>,
    ) -> Result<Literals> {
        match memory.file.architecture() {
            Architecture::X86_64 => x64::analyze(memory, function, queries, &mut self.x64, record),
            Architecture::Aarch64 => arm64::analyze(
                memory,
                function,
                queries,
                &mut self.arm64,
                |address, target, data| record(address, 4, target, data),
            ),
            _ => Err("无法分析该架构的代码引用".into()),
        }
    }

    fn scan(
        &mut self,
        memory: Memory<'_, '_>,
        functions: &[Range<u64>],
        queries: &BTreeSet<String>,
        progress: &Progress,
        mut emit: impl FnMut(Event) -> Result<()>,
    ) -> Result<()> {
        for function in functions {
            progress.check()?;
            let literals = self.function(
                memory,
                function,
                queries,
                |address, length, target, data| {
                    emit(Event::Reference(address, length, target, data))
                },
            )?;
            emit(Event::End(literals))?;
        }
        Ok(())
    }
}

fn workers(cpus: usize, groups: usize) -> usize {
    // One publisher serves every decoder. Grow the compute budget sublinearly.
    (cpus - 1).min(2 * cpus.ilog2() as usize).min(groups)
}

#[cfg(windows)]
fn parallelism() -> Result<usize> {
    use std::io::Error;
    use windows_sys::Win32::System::Threading::{
        GetActiveProcessorCount, GetActiveProcessorGroupCount, GetCurrentProcess,
        GetProcessAffinityMask, GetProcessGroupAffinity,
    };

    let process = unsafe { GetCurrentProcess() };
    let (mut allowed, mut active) = (0, 0);
    if unsafe { GetProcessAffinityMask(process, &mut allowed, &mut active) } == 0 {
        return Err(Error::last_os_error().into());
    }
    let mut count = unsafe { GetActiveProcessorGroupCount() };
    if count == 0 {
        return Err(Error::last_os_error().into());
    }
    if allowed != 0 && (count == 1 || allowed != active) {
        return Ok(allowed.count_ones() as usize);
    }
    // A full primary-group mask need not cover all groups available to the process.
    let mut groups = vec![0; usize::from(count)];
    if unsafe { GetProcessGroupAffinity(process, &mut count, groups.as_mut_ptr()) } == 0 {
        return Err(Error::last_os_error().into());
    }
    let mut cpus = 0;
    for &group in &groups[..usize::from(count)] {
        let active = unsafe { GetActiveProcessorCount(group) };
        if active == 0 {
            return Err(Error::last_os_error().into());
        }
        cpus += active as usize;
    }
    std::num::NonZero::new(cpus)
        .map(std::num::NonZero::get)
        .ok_or_else(|| "未取得进程可用的逻辑处理器".into())
}

#[cfg(not(windows))]
fn parallelism() -> Result<usize> {
    Ok(thread::available_parallelism()?.get())
}

pub(super) fn run(
    memory: Memory<'_, '_>,
    functions: &[Range<u64>],
    queries: &BTreeSet<String>,
    progress: &Progress,
    step: &Step,
    mut publish: impl FnMut(Event) -> Result<()>,
) -> Result<()> {
    let groups = functions.chunks(GROUP);
    let count = workers(parallelism()?, groups.len());
    if count < 2 {
        return Decoder::default().scan(memory, functions, queries, progress, publish);
    }
    thread::scope(|scope| {
        let mut receivers = Vec::with_capacity(count);
        for worker in 0..count {
            let (sender, receiver) = mpsc::sync_channel(1);
            receivers.push(receiver);
            let assigned = groups.clone().enumerate().skip(worker).step_by(count);
            thread::Builder::new().spawn_scoped(scope, move || {
                let mut decoder = Decoder::default();
                for (index, functions) in assigned {
                    let mut batch = Vec::new();
                    let result = decoder.scan(memory, functions, queries, progress, |event| {
                        batch.push(event);
                        if batch.len() >= BATCH
                            || (step.requested() && step.completed() as usize / GROUP == index)
                        {
                            progress.check()?;
                            sender.send(Ok(std::mem::take(&mut batch)))?;
                        }
                        Ok(())
                    });
                    // A failing function can follow successful functions in the same batch.
                    if !batch.is_empty() && sender.send(Ok(batch)).is_err() {
                        return;
                    }
                    if let Err(error) = result {
                        let _ = sender.send(Err(error));
                        return;
                    }
                }
            })?;
        }
        for (index, group) in groups.enumerate() {
            let receiver = &receivers[index % count];
            let mut remaining = group.len();
            while remaining != 0 {
                progress.check()?;
                for event in receiver.recv()?? {
                    let end = matches!(event, Event::End(_));
                    publish(event)?;
                    if end {
                        remaining -= 1;
                        progress.check()?;
                    }
                }
            }
        }
        Ok(())
    })
}
