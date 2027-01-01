//! Test whether a perfect matching suffices for a deletion set.
use super::simplex::nodes;
use serde::Serialize;
use verify::relative::simplex::{Basis, Probe};

#[derive(Default, Serialize)]
pub struct Report {
    pub subsets: u64,
    pub weighted: u64,
    pub matched: u64,
    pub matched_weight: u64,
    pub bases: u64,
    pub basis_weight: u64,
    pub example: Option<(Vec<Vec<u8>>, u64, u64)>,
}

// Count even and odd permutations separately. Choose the most constrained
// row first. This may exchange the two counts but preserves their equality.
fn count(rows: &[u32], used: u32) -> (u64, u64) {
    let Some((first, rest)) = rows.split_first() else {
        return (1, 0);
    };
    let mut left = first & !used;
    let mut total = (0, 0);
    while left > 0 {
        let bit = left.isolate_lowest_one();
        left ^= bit;
        let (mut a, mut b) = count(rest, used | bit);
        if (used & !(bit - 1)).count_ones() % 2 == 1 {
            std::mem::swap(&mut a, &mut b);
        }
        total.0 += a;
        total.1 += b;
    }
    total
}

pub fn compare([r, d]: [u8; 2]) -> Option<Report> {
    if !matches!((r, d), (1..=6, 1) | (2, 2)) {
        return None;
    }
    let mut lower = nodes(r, 2 * d - 1);
    lower.sort();
    let mut high = nodes(r, 2 * d);
    high.sort();
    let edges: Vec<_> = high
        .iter()
        .map(|x| {
            let mut mask = 0u32;
            if let Ok(j) = lower.binary_search(x) {
                mask |= 1 << j;
            }
            for i in 0..r.into() {
                if x[i] > 0 {
                    let mut y = x.clone();
                    y[i] -= 1;
                    mask |= 1 << lower.binary_search(&y).ok()?;
                }
            }
            Some(mask)
        })
        .collect::<Option<_>>()?;
    let mut result = Report::default();
    // The constant endpoint cannot be deleted. Enumerate the other
    // retained monomials in order of increasing bit mask.
    let mut bits = (1u32 << (lower.len() - 1)) - 1;
    while bits < 1 << (high.len() - 1) {
        let mask = bits * 2 + 1;
        let mut rows = vec![];
        let mut omit = vec![];
        let mut weight = 1;
        for (j, x) in high.iter().enumerate() {
            if mask & (1 << j) != 0 {
                rows.push(edges[j]);
            } else {
                omit.push(x.clone());
                weight *= x.iter().filter(|&&n| n > 0).count() as u64;
            }
        }
        rows.sort_by_key(|m| m.count_ones());
        let (even, odd) = count(&rows, 0);
        result.subsets += 1;
        result.weighted += weight;
        if even + odd > 0 {
            result.matched += 1;
            result.matched_weight += weight;
            if even != odd {
                result.bases += 1;
                result.basis_weight += weight;
            } else if result.example.is_none() {
                result.example = Some((omit.clone(), even, odd));
            }
        }
        if r <= 3 {
            let mut probes = Vec::<Probe>::new();
            for x in &lower {
                for i in 0..r.into() {
                    let mut y = x.clone();
                    y[i] += 1;
                    if !omit.contains(&y) || y[..i].iter().any(|&v| v != 0) {
                        probes.push((i, x.clone()));
                    }
                }
            }
            if (Basis { probes }).check(&[r, d]).is_some() != (even != odd) {
                return None;
            }
        }
        let lo = bits.isolate_lowest_one();
        let carry = bits + lo;
        bits = carry | (((bits ^ carry) >> 2) / lo);
    }
    Some(result)
}
