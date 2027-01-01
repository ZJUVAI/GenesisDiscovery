//! Check every cubic combination by its minimum weight in reduced row form.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};
type Mon = [usize; 3];
type Row = BTreeMap<(usize, Mon), Q>;
fn check(high: &[usize]) -> (usize, usize, usize, [usize; 4]) {
    let mut groups: BTreeMap<[usize; 6], Vec<Row>> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for a in (0usize..64).filter(|i| i.count_ones() % 2 == 1) {
        for b in (0..a).filter(|i| i.count_ones() % 2 == 1 && (a ^ i).count_ones() >= 4) {
            let mut signs = BTreeMap::new();
            let mut sign = 1i64;
            for bit in [1, 2, 4, 8, 16, 32] {
                if (a ^ b) & bit != 0 {
                    let mut pair = [a ^ bit, b ^ bit];
                    pair.sort_unstable();
                    signs.insert(pair, sign);
                    sign = -sign;
                }
            }
            let first = signs.values().next().copied().unwrap_or(1);
            for s in signs.values_mut() {
                *s *= first;
            }
            if !seen.insert(signs.clone()) {
                continue;
            }
            for i in (0usize..64).filter(|k| k.count_ones() % 2 == 0) {
                let deg = std::array::from_fn(|j| ((a >> j) & 1) + ((b >> j) & 1) + ((i >> j) & 1));
                let mut row = Row::new();
                for (&[p, q], &s) in &signs {
                    let mut term = [i, p, q];
                    term.sort_unstable();
                    let wt = term.iter().filter(|k| high.contains(k)).count();
                    row.insert((wt, term), Q::from_integer(s.into()));
                }
                groups.entry(deg).or_default().push(row);
            }
        }
    }
    let mut ranks = [0; 4];
    let mut failures = 0;
    for rows in groups.values_mut() {
        let mut start = 0;
        while start < rows.len() {
            let Some((idx, pivot)) = rows[start..]
                .iter()
                .enumerate()
                .filter_map(|(i, r)| r.first_key_value().map(|(&c, _)| (i, c)))
                .min_by_key(|x| x.1)
            else {
                break;
            };
            rows.swap(start, start + idx);
            let d = rows[start][&pivot].clone();
            for x in rows[start].values_mut() {
                *x /= &d;
            }
            let base = rows[start].clone();
            for (j, r) in rows.iter_mut().enumerate() {
                if start == j {
                    continue;
                }
                if let Some(k) = r.get(&pivot).cloned() {
                    for (&m, c) in &base {
                        let v = r.entry(m).or_default();
                        *v -= &k * c;
                        if v.is_zero() {
                            r.remove(&m);
                        }
                    }
                }
            }
            start += 1;
        }
        for row in &rows[..start] {
            if let Some((&(w, _), c)) = row.first_key_value() {
                assert!(c.is_one());
                ranks[w] += 1;
                if row.keys().filter(|m| m.0 == w).count() == 1 {
                    failures += 1;
                }
            }
        }
    }
    (seen.len(), groups.len(), failures, ranks)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let d1 = check(&[3, 12, 48, 15, 60, 51, 63]);
    let d2 = check(&[9, 6, 10, 48, 60, 51, 63]);
    println!("{d1:?} {d2:?}");
    if d1.0 != 76 || d2.0 != 76 || d1.2 != 0 || d2.2 == 0 {
        return Err("cubic check".into());
    }
    Ok(())
}
