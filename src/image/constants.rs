use std::collections::BTreeMap;

pub type Literals = BTreeMap<Vec<u8>, Vec<u64>>;

#[derive(Default)]
pub struct Constants {
    bytes: BTreeMap<u64, Option<u8>>,
    literals: Literals,
}

impl Constants {
    pub fn store(&mut self, address: u64, bytes: &[Option<u8>]) {
        self.bytes.extend(
            bytes
                .iter()
                .enumerate()
                .map(|(index, byte)| (address + index as u64, *byte)),
        );
    }

    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    pub fn flush(&mut self) {
        let mut text = Vec::new();
        let mut previous = None;
        for (address, byte) in std::mem::take(&mut self.bytes) {
            if previous != address.checked_sub(1) {
                text.clear();
            }
            match byte {
                Some(0) => {
                    if !text.is_empty() {
                        let start = address - text.len() as u64;
                        self.literals
                            .entry(std::mem::take(&mut text))
                            .or_default()
                            .push(start);
                    }
                }
                Some(byte) => text.push(byte),
                None => text.clear(),
            }
            previous = Some(address);
        }
    }

    pub fn finish(mut self) -> Literals {
        self.flush();
        self.literals
    }
}
