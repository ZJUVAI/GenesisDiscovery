//! One-probe certificates on finite images of integer boxes.
pub mod cover;
pub mod gap;
mod separation;
use crate::EvidenceLevel;
use num_bigint::BigUint as Z;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub length: usize,
    pub width: u8,
    pub exponent: u32,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Proof {
    Probe(Vec<u8>),
    Cover(Vec<cover::Tie>),
    Separated { modulus: u8 },
    Collision(Vec<u8>, Vec<u8>),
}
fn image(v: &[u8], e: u32) -> [Z; 3] {
    [0, 1, e].map(|k| {
        v.iter()
            .enumerate()
            .map(|(i, &t)| Z::from(i).pow(k) * u32::from(t))
            .sum()
    })
}
fn norm(p: &[Z; 3]) -> Z {
    p.iter().map(|x| x * x).sum()
}
impl Goal {
    pub fn valid(self) -> bool {
        (1..=64).contains(&self.length)
            && (1..=8).contains(&self.width)
            && (1..=12).contains(&self.exponent)
    }
    pub fn replay(self, proof: &Proof) -> Option<EvidenceLevel> {
        if !self.valid() {
            return None;
        }
        let valid = |v: &[u8]| v.len() == self.length && v.iter().all(|&x| x <= self.width);
        match proof {
            Proof::Separated { modulus } => {
                separation::check(self, *modulus).then_some(EvidenceLevel::Proved)
            }
            Proof::Cover(rows) => {
                cover::check(self.length, self.exponent, rows).then_some(EvidenceLevel::Disproved)
            }
            Proof::Probe(p) => {
                let radix = usize::from(self.width) + 1;
                let size = radix.checked_pow(self.length as u32)?;
                if !valid(p) || size > 262144 {
                    return None;
                }
                // Here length <= 18. Each coordinate magnitude is below
                // 18 * 8 * 17^12. Three squared differences fit in i128.
                let mut seen = BTreeMap::new();
                for mut key in 0..size {
                    let mut point = [0i128; 3];
                    for (i, &t) in p.iter().enumerate() {
                        let a = (key % radix) as i128 - i128::from(t);
                        key /= radix;
                        point[0] += a;
                        point[1] += a * i as i128;
                        point[2] += a * (i as i128).pow(self.exponent);
                    }
                    let score = point.iter().map(|x| x * x).sum::<i128>();
                    if seen.insert(score, point).is_some_and(|q| q != point) {
                        return None;
                    }
                }
                Some(EvidenceLevel::Proved)
            }
            Proof::Collision(a, b) => {
                if self.width < 2 || !valid(a) || !valid(b) {
                    return None;
                }
                let u = image(a, self.exponent);
                let v = image(b, self.exponent);
                if u == v || norm(&u) != norm(&v) {
                    return None;
                }
                // The origin fails. Complementing all entries gives a tie
                // at the full corner. At any interior entry, +1 and -1
                // give opposite differences. At mixed corners complement
                // if needed to make entry zero empty. Decrease a full
                // entry and compare with the same move plus two at zero.
                // Only the mass changes, from -1 to 1. These cases cover
                // all probes because the first column is (1,0,0).
                Some(EvidenceLevel::Disproved)
            }
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn corner_scope() {
        let g = Goal {
            length: 2,
            width: 4,
            exponent: 2,
        };
        let p = Proof::Collision(vec![4, 1], vec![0, 3]);
        assert_eq!(g.replay(&p), Some(EvidenceLevel::Disproved));
        assert_eq!(g.replay(&Proof::Probe(vec![0, 0])), None);
        assert_eq!(Goal { width: 1, ..g }.replay(&p), None);
        assert_eq!(
            Goal { width: 3, ..g }.replay(&Proof::Probe(vec![0, 0])),
            Some(EvidenceLevel::Proved)
        );
        assert_eq!(g.replay(&Proof::Collision(vec![0, 0], vec![0, 0])), None);
    }
}
