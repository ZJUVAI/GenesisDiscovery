//! A prefix of a probe can already have two indistinguishable answers.
use super::image;
use num_bigint::BigUint as Z;
use std::collections::BTreeSet;

pub type Tie = (Vec<u8>, Vec<u8>, Vec<u8>);

pub(super) fn check(n: usize, e: u32, rows: &[Tie]) -> bool {
    if rows.len() > 4096 {
        return false;
    }
    let mut spans = BTreeSet::new();
    for (p, a, b) in rows {
        let m = p.len();
        if m == 0
            || m > n
            || a.len() != m
            || b.len() != m
            || p.iter().chain(a).chain(b).any(|&x| x > 1)
        {
            return false;
        }
        let center = image(p, e);
        let left = image(a, e);
        let right = image(b, e);
        let score = |v: &[Z; 3]| {
            v.iter()
                .zip(&center)
                .map(|(x, y)| {
                    if x > y {
                        (x - y).pow(2)
                    } else {
                        (y - x).pow(2)
                    }
                })
                .sum::<Z>()
        };
        if left == right || score(&left) != score(&right) {
            return false;
        }
        // Copy the remaining entries of the probe to both inputs.
        // Higher widths contain a translated binary box around every probe.
        let code = p.iter().fold(0u128, |v, &bit| 2 * v + u128::from(bit));
        let size = 1u128 << (n - m);
        if !spans.insert((code * size, (code + 1) * size)) {
            return false;
        }
    }
    let mut end = 0;
    for (a, b) in spans {
        if a != end {
            return false;
        }
        end = b;
    }
    end == 1u128 << n
}
