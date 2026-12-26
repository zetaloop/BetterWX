use super::*;
use crate::image::{arm64, x64};

pub(super) fn dictionary(image: &Image<'_>, post: &Range<u64>, send: u64) -> Result<Range<u64>> {
    let selector = objc::selectors(
        image,
        image.chained_pointers()?,
        "dictionaryWithObjects:forKeys:count:",
    )?;
    if image.architecture() == object::Architecture::Aarch64 {
        let body = arm64::instructions(image, post)?;
        return unique(
            body.iter().enumerate().filter_map(|(i, op)| {
                (objc::arm_selector(image, &body, i, send).is_some_and(|s| selector.contains(&s))
                    && arm64::value(&body, i, 4) == Some(2))
                .then_some(op.ip()..op.ip() + 4)
            }),
            "通知字典构造",
        );
    }
    use niceasm::x86::{Code, Register};
    let body = x64::instructions(image, post)?;
    unique(
        body.iter().enumerate().filter_map(|(i, op)| {
            (op.instruction().code() == Code::CALL_NEAR_RM64
                && op.instruction().ip_relative_memory_address() == Some(send)
                && x64::argument(&body, i, Register::RSI).is_ok_and(|s| {
                    s.instruction()
                        .ip_relative_memory_address()
                        .is_some_and(|p| selector.contains(&p))
                })
                && x64::argument(&body, i, Register::R8).is_ok_and(|n| {
                    n.instruction().code() == Code::MOV_GPR32_IMM32
                        && n.instruction().immediate(1) == Some(2)
                }))
            .then_some(op.ip()..op.ip() + op.bytes().len() as u64)
        }),
        "通知字典构造",
    )
}
