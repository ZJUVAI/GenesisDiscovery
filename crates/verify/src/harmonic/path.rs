//! Count the words in a path split for zeta(w). See tools/v9/WZ.md.
use std::collections::BTreeMap;

fn shuffle(a: &[usize], b: &[usize], prefix: usize, words: &mut [i32]) {
    if a.is_empty() && b.is_empty() {
        words[prefix] += 1;
        return;
    }
    if let Some((v, tail)) = a.split_first() {
        shuffle(tail, b, 2 * prefix + v, words);
    }
    if let Some((v, tail)) = b.split_first() {
        shuffle(a, tail, 2 * prefix + v, words);
    }
}

/// Each column represents the signed sum with j distinct inner indices.
/// Expand its first w-j-1 letters as (0+1) and keep the last j+1 ones.
pub fn check(coefficients: &[i32], weight: &u8) -> Option<()> {
    let w = usize::from(*weight);
    if !(2..=16).contains(&w) || coefficients.len() != w - 1 {
        return None;
    }
    let mut input = vec![0; w];
    input[w - 1] = 1;
    let mut words = vec![0; 1 << w];
    for i in 0..=w {
        let a = input[..i].iter().rev().map(|v| 1 - v).collect::<Vec<_>>();
        shuffle(&a, &input[i..], 0, &mut words);
    }
    for (mask, count) in words.into_iter().enumerate() {
        let mut value = 0i64;
        for (j, &c) in coefficients.iter().enumerate() {
            if mask.trailing_ones() as usize > j {
                value += if j % 2 == 0 {
                    i64::from(c)
                } else {
                    -i64::from(c)
                };
            }
        }
        if value != i64::from(count) {
            return None;
        }
    }
    Some(())
}

/// Newton's identity expands the elementary symmetric sum E_d in H_p.
/// The output is d! E_d. The caller limits the degree to five.
pub(super) fn elementary(d: u8) -> BTreeMap<Vec<u8>, i128> {
    if d == 0 {
        return BTreeMap::from([(vec![], 1)]);
    }
    let mut out = BTreeMap::new();
    let mut factor = 1i128;
    for p in 1..=d {
        for (mut h, c) in elementary(d - p) {
            h.push(p);
            h.sort_unstable();
            *out.entry(h).or_default() += factor * c;
        }
        factor *= -i128::from(d - p);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn all_weights_and_damaged_coefficients() {
        for w in 2..=16 {
            let mut v = (0..w - 1)
                .map(|j| if j % 2 == 0 { 1 } else { -1 })
                .collect::<Vec<_>>();
            v[usize::from(w - 2)] *= 2;
            assert!(check(&v, &w).is_some());
            v[0] += 1;
            assert!(check(&v, &w).is_none());
        }
        assert!(check(&[], &255).is_none());
        assert!(check(&[1, -1, 1, -1], &5).is_none());
    }
}
