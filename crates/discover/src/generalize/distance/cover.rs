//! Extend only binary probes with no collision on the current prefix.
use super::{Goal, Proof, trial};

pub(super) fn search(g: Goal) -> Option<Proof> {
    let mut parents = vec![vec![]];
    let mut ties = vec![];
    let mut work = 0;
    for length in 1..=g.length.min(18) {
        let mut next = vec![];
        for v in parents {
            for bit in 0..=1 {
                work += 1 << length;
                if work > 4_000_000 || ties.len() >= 4096 {
                    return None;
                }
                let mut p = v.clone();
                p.push(bit);
                match trial(Goal { length, ..g }, p.clone())? {
                    Proof::Collision(a, b) => ties.push((p, a, b)),
                    Proof::Probe(_) if length == g.length => return Some(Proof::Probe(p)),
                    Proof::Probe(_) => next.push(p),
                    _ => return None,
                }
            }
        }
        if next.is_empty() {
            return Some(Proof::Cover(ties));
        }
        parents = next;
    }
    None
}
