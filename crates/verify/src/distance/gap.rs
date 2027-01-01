//! Exclude a given first-moment gap with equal higher moments at width three.
use std::collections::BTreeSet;

// Write each pair as positive and negative parts plus a common vector.
// Only the common part is free. Its effect on the squared norm is linear.
fn impossible(d: &[i64], gap: i64) -> bool {
    let mut s = 0;
    let mut t = 0;
    let mut y = 0;
    for (i, &v) in d.iter().enumerate() {
        s += v.max(0);
        t += (-v).max(0);
        y += i as i64 * v.max(0);
    }
    if s <= t {
        return true;
    }
    let need = gap * (2 * y + gap) - (s * s - t * t);
    let mut lo = 0;
    let mut hi = 0;
    for (i, v) in d.iter().enumerate() {
        let a = (3 - v.abs()) * 2 * (s - t - gap * i as i64);
        lo += a.min(0);
        hi += a.max(0);
    }
    if need < lo || need > hi {
        return true;
    }
    let mut possible = BTreeSet::from([0]);
    for (i, v) in d.iter().enumerate() {
        let mut next = BTreeSet::new();
        for w in 0..=3 - v.abs() {
            let diff = 2 * w * (s - t - gap * i as i64);
            next.extend(possible.iter().map(|p| p + diff));
        }
        possible = next;
    }
    !possible.contains(&need)
}

struct Bounds {
    powers: Vec<i64>,
    envelope: Vec<Vec<i64>>,
    max: Vec<i64>,
    gap: i64,
    visited: u64,
    leaves: u64,
}
impl Bounds {
    fn exclude(&mut self, d: &mut [i64], i: usize, y: i64, z: i64) -> bool {
        self.visited += 1;
        if self.visited > 200_000_000 {
            return false;
        }
        // The remaining coordinates are 0 through i.
        if z.abs() > self.max[i] || y.abs() > 3 * (i * (i + 1) / 2) as i64 {
            return true;
        }
        if !self.envelope.is_empty() {
            let row = &self.envelope[i];
            let mid = (row.len() / 2) as i64;
            if z > row[(mid + y) as usize] || -z > row[(mid - y) as usize] {
                return true;
            }
        }
        if i == 0 {
            self.leaves += 1;
            return (-3..=3).all(|v| {
                d[0] = v;
                impossible(d, self.gap)
            });
        }
        for v in -3..=3 {
            if !self.envelope.is_empty() && (z - v * self.powers[i]).abs() > self.max[i - 1] {
                continue;
            }
            d[i] = v;
            if !self.exclude(d, i - 1, y - v * i as i64, z - v * self.powers[i]) {
                return false;
            }
        }
        true
    }
}
pub fn check((n, e, gap): (usize, u32, i64), tight: bool) -> Option<(u64, u64)> {
    if !(2..=if tight { 24 } else { 20 }).contains(&n)
        || !(2..=10).contains(&e)
        || !(1..=12).contains(&gap)
    {
        return None;
    }
    let powers: Vec<_> = (0..n).map(|i| (i as i64).pow(e)).collect();
    let max = powers
        .iter()
        .scan(0, |sum, p| {
            *sum += 3 * p;
            Some(*sum)
        })
        .collect();
    // For each remaining first moment y and slope m,
    // z - m*y <= 3 sum_j |j^e - m*j|. Intersect these bounds.
    let mut envelope = vec![];
    if tight {
        for i in 0..n {
            let limit = 3 * (i * (i + 1) / 2) as i64;
            let mut row = vec![i64::MAX; (2 * limit + 1) as usize];
            for k in 0..=i {
                let slope = (k as i64).pow(e - 1);
                let intercept = 3 * powers[..=i]
                    .iter()
                    .enumerate()
                    .map(|(j, v)| (v - slope * j as i64).abs())
                    .sum::<i64>();
                for (y, bound) in (-limit..=limit).zip(&mut row) {
                    *bound = (*bound).min(intercept + slope * y);
                }
            }
            envelope.push(row);
        }
    }
    let mut bounds = Bounds {
        envelope,
        powers,
        max,
        gap,
        visited: 0,
        leaves: 0,
    };
    bounds
        .exclude(&mut vec![0; n], n - 1, -gap, 0)
        .then_some((bounds.visited, bounds.leaves))
}
