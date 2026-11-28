use super::*;
use crate::image::{argument, arm64};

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
                .then_some(op.address..op.address + 4)
            }),
            "通知字典构造",
        );
    }
    use iced_x86::{Code, Register};
    let body = image.instructions(post)?;
    unique(
        body.iter().enumerate().filter_map(|(i, op)| {
            (op.code() == Code::Call_rm64
                && op.is_ip_rel_memory_operand()
                && op.ip_rel_memory_address() == send
                && argument(&body, i, Register::RSI).is_ok_and(|s| {
                    s.is_ip_rel_memory_operand() && selector.contains(&s.ip_rel_memory_address())
                })
                && argument(&body, i, Register::R8)
                    .is_ok_and(|n| n.code() == Code::Mov_r32_imm32 && n.immediate32() == 2))
            .then_some(op.ip()..op.next_ip())
        }),
        "通知字典构造",
    )
}
