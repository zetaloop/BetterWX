use std::{collections::VecDeque, num::NonZero, ops::Range};

pub struct Block {
    pub instructions: Range<u32>,
    pub reads: u32,
    pub writes: u32,
    next: [Option<NonZero<u32>>; 2],
    input: Option<Input>,
}

struct Exit {
    end: u32,
    target: Option<usize>,
    following: bool,
}

struct Input {
    start: u32,
    source: u32,
    known: u32,
    processed: Option<u32>,
}

#[derive(Default)]
pub struct Flow<T> {
    leaders: Vec<u64>,
    ranks: Vec<usize>,
    exits: Vec<Exit>,
    pub blocks: Vec<Block>,
    values: Vec<T>,
    pending: VecDeque<u32>,
    remaining: usize,
}

impl<T: Copy + Eq> Flow<T> {
    pub fn clear(&mut self) {
        self.leaders.clear();
        self.ranks.clear();
        self.exits.clear();
        self.blocks.clear();
        self.values.clear();
        self.pending.clear();
        self.remaining = 0;
    }

    #[inline(always)]
    pub fn branch(&mut self, end: usize, target: Option<usize>, following: bool) {
        self.exits.push(Exit {
            end: u32::try_from(end).expect("instruction index overflow"),
            target,
            following,
        });
    }

    pub fn finish(&mut self, instructions: usize, resolve: impl Fn(usize) -> Option<usize>) {
        let instructions =
            u32::try_from(instructions).expect("instruction index overflow") as usize;
        self.leaders.resize(instructions / 64 + 1, 0);
        self.leaders[0] = 1;
        self.leaders[instructions / 64] |= 1 << (instructions % 64);
        for exit in &mut self.exits {
            self.leaders[exit.end as usize / 64] |= 1 << (exit.end % 64);
            exit.target = exit.target.and_then(&resolve);
            if let Some(target) = exit.target {
                self.leaders[target / 64] |= 1 << (target % 64);
            }
        }
        let mut rank = 0;
        for &word in &self.leaders {
            self.ranks.push(rank);
            rank += word.count_ones() as usize;
        }
        let mut exits = self.exits.iter().peekable();
        let mut start = 0;
        for (index, &word) in self.leaders.iter().enumerate() {
            // Each leader after instruction zero also ends the preceding block.
            let mut ends = word & !u64::from(index == 0);
            while ends != 0 {
                let end = (index * 64 + ends.trailing_zeros() as usize) as u32;
                ends &= ends - 1;
                let mut following = (end as usize != instructions)
                    .then(|| NonZero::new(self.blocks.len() as u32 + 2).expect("block index"));
                let target = exits.next_if(|exit| exit.end == end).and_then(|exit| {
                    if !exit.following {
                        following = None;
                    }
                    exit.target.map(|target| {
                        let word = target / 64;
                        let below = (1_u64 << (target % 64)) - 1;
                        let block =
                            self.ranks[word] + (self.leaders[word] & below).count_ones() as usize;
                        NonZero::new(block as u32 + 1).expect("block index")
                    })
                });
                self.blocks.push(Block {
                    instructions: start..end,
                    reads: 0,
                    writes: 0,
                    next: [target, following],
                    input: None,
                });
                start = end;
            }
        }
    }

    #[inline(always)]
    pub fn next(&mut self) -> Option<usize> {
        loop {
            let block = if let Some(block) = self.pending.pop_front() {
                block as usize
            } else {
                while self.remaining < self.blocks.len()
                    && self.blocks[self.remaining].input.is_some()
                {
                    self.remaining += 1;
                }
                if self.remaining == self.blocks.len() {
                    return None;
                }
                let block = self.remaining;
                self.remaining += 1;
                self.blocks[block].input = Some(Input {
                    start: 0,
                    source: 0,
                    known: 0,
                    processed: None,
                });
                block
            };
            let input = self.blocks[block].input.as_mut().expect("block input");
            let previous = input.processed.replace(input.known);
            let known = input.known;
            if previous == Some(input.known) {
                continue;
            }
            if let Some(previous) = previous {
                let lost = previous & !known;
                if lost & self.blocks[block].reads == 0 {
                    let lost = lost & !self.blocks[block].writes;
                    for next in self.blocks[block].next {
                        let Some(next) = next else { continue };
                        let next = next.get() - 1;
                        let input = self.blocks[next as usize]
                            .input
                            .as_mut()
                            .expect("successor input");
                        if input.known & lost != 0 {
                            input.known &= !lost;
                            self.pending.push_back(next);
                        }
                    }
                    continue;
                }
            }
            return Some(block);
        }
    }

    #[inline(always)]
    pub fn load(&self, block: usize, values: &mut [T]) -> u32 {
        let input = self.blocks[block].input.as_ref().expect("block input");
        let mut remaining = input.known;
        while remaining != 0 {
            let index = remaining.trailing_zeros();
            remaining &= remaining - 1;
            let position = (input.source & ((1 << index) - 1)).count_ones() as usize;
            values[index as usize] = self.values[input.start as usize + position];
        }
        input.known
    }

    #[inline(always)]
    pub fn submit(&mut self, block: usize, values: &[T], known: u32) {
        let mut snapshot = None;
        for next in self.blocks[block].next {
            let Some(next) = next else { continue };
            let next = next.get() - 1;
            let Some(input) = &mut self.blocks[next as usize].input else {
                let start = *snapshot.get_or_insert_with(|| {
                    let start = u32::try_from(self.values.len()).expect("value index overflow");
                    let mut remaining = known;
                    while remaining != 0 {
                        let index = remaining.trailing_zeros() as usize;
                        remaining &= remaining - 1;
                        self.values.push(values[index]);
                    }
                    start
                });
                self.blocks[next as usize].input = Some(Input {
                    start,
                    source: known,
                    known,
                    processed: None,
                });
                self.pending.push_back(next);
                continue;
            };
            let mut common = input.known & known;
            let mut remaining = common;
            while remaining != 0 {
                let index = remaining.trailing_zeros();
                remaining &= remaining - 1;
                let position = (input.source & ((1 << index) - 1)).count_ones() as usize;
                if self.values[input.start as usize + position] != values[index as usize] {
                    common &= !(1 << index);
                }
            }
            if common != input.known {
                input.known = common;
                self.pending.push_back(next);
            }
        }
    }
}
