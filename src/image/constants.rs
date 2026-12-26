use std::collections::{BTreeMap, BTreeSet};

pub type Literals = BTreeMap<Vec<u8>, Vec<u64>>;

pub struct Constants<'a> {
    bytes: BTreeMap<u64, u8>,
    literals: Literals,
    queries: &'a BTreeSet<String>,
}

impl<'a> Constants<'a> {
    pub fn new(queries: &'a BTreeSet<String>) -> Self {
        Self {
            bytes: BTreeMap::new(),
            literals: Literals::new(),
            queries,
        }
    }

    pub fn store(&mut self, address: u64, bytes: impl IntoIterator<Item = Option<u8>>) {
        if self.queries.is_empty() {
            return;
        }
        for (index, byte) in bytes.into_iter().enumerate() {
            let address = address.wrapping_add(index as u64);
            if let Some(byte) = byte {
                self.bytes.insert(address, byte);
            } else {
                self.bytes.remove(&address);
            }
        }
    }

    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    pub fn invalidate(&mut self, address: u64, size: usize) {
        if size == 0 {
            self.clear();
        } else {
            self.bytes
                .retain(|position, _| position.wrapping_sub(address) >= size as u64);
        }
    }

    pub fn flush(&mut self) {
        if self.bytes.is_empty() {
            return;
        }
        let mut text = Vec::new();
        let mut previous = None;
        for (address, byte) in std::mem::take(&mut self.bytes) {
            if previous != address.checked_sub(1) {
                text.clear();
            }
            match byte {
                0 => {
                    if std::str::from_utf8(&text).is_ok_and(|text| self.queries.contains(text)) {
                        let start = address - text.len() as u64;
                        self.literals
                            .entry(std::mem::take(&mut text))
                            .or_default()
                            .push(start);
                    }
                    text.clear();
                }
                byte => text.push(byte),
            }
            previous = Some(address);
        }
    }

    pub fn finish(mut self) -> Literals {
        self.flush();
        self.literals
    }
}
