//! Necessary conditions only. A surviving quotient still needs a proof.
use super::{Q, q};
use num_bigint::BigInt;
use num_traits::Signed;
use std::collections::BTreeMap;

type Counts = BTreeMap<Q, i32>;
type Slopes = [i32; 3];

fn change(counts: &mut Counts, x: Q, delta: i32) {
    let offset = &x - x.floor();
    let v = counts.entry(offset.clone()).or_default();
    *v += delta;
    if *v == 0 {
        counts.remove(&offset);
    }
}

fn product_counts(powers: [i8; 4]) -> Counts {
    let mut counts = Counts::new();
    for (p, d) in powers.into_iter().zip([2, 3, 4, 6]) {
        for j in 1..d {
            if j == 1 || j == d - 1 {
                change(&mut counts, q(j) / q(d), i32::from(p));
                change(&mut counts, q(0), -i32::from(p));
            }
        }
    }
    counts
}

// A signed length l contributes sign(l) at |l| equally spaced
// offsets. If any residual count is nonzero, at least one group of
// its sign must cover it. That point fixes the entire group.
fn match_groups(counts: &Counts, groups: &[i32]) -> bool {
    recover(counts, groups).is_some()
}
type Placement = Vec<(i32, Q)>;
fn recover(counts: &Counts, groups: &[i32]) -> Option<Placement> {
    if groups.is_empty() {
        return counts.is_empty().then(Vec::new);
    }
    let (x, sign) = match counts.first_key_value() {
        Some((x, v)) => (x.clone(), v.signum()),
        // A component with no fixed point can be translated to zero.
        None => (q(0), groups[0].signum()),
    };
    if counts.values().map(|v| v.abs()).sum::<i32>() > groups.iter().map(|v| v.abs()).sum::<i32>() {
        return None;
    }
    for (j, &g) in groups.iter().enumerate() {
        if g.signum() != sign || groups[..j].contains(&g) {
            continue;
        }
        let mut next = counts.clone();
        for i in 0..g.abs() {
            change(&mut next, &x + q(i.into()) / q(g.abs().into()), -sign);
        }
        let mut left = groups.to_vec();
        left.remove(j);
        if let Some(mut proof) = recover(&next, &left) {
            proof.push((g, x));
            return Some(proof);
        }
    }
    None
}

#[derive(serde::Serialize, Debug, PartialEq)]
pub struct Screen {
    rate: Vec<Slopes>,
    offsets: Vec<Slopes>,
}

pub fn screen(tasks: &[([i8; 4], Q)]) -> Vec<Screen> {
    let mut rates: BTreeMap<Q, Vec<Slopes>> = BTreeMap::new();
    for (_, rate) in tasks {
        rates.entry(rate.clone()).or_default();
    }
    let powers: Vec<_> = (0..=48u32).map(|n| BigInt::from(n).pow(n)).collect();
    let pow = |n: i32| &powers[n.unsigned_abs() as usize];
    for a in 1..=48 {
        for c in 0..a {
            for d in c..a {
                let b = c + d - a;
                let mut top = pow(c) * pow(d);
                let mut bottom = pow(a).clone();
                if b < 0 {
                    top *= pow(b);
                    if b % 2 != 0 {
                        top = -top;
                    }
                } else {
                    bottom *= pow(b);
                }
                if let Some(v) = rates.get_mut(&Q::new(top, bottom)) {
                    v.push([a, c, d]);
                }
            }
        }
    }
    tasks
        .iter()
        .map(|(powers, z)| {
            let rate = rates[z].clone();
            let counts = product_counts(*powers);
            let offsets = rate
                .iter()
                .copied()
                .filter(|&[a, c, d]| {
                    let groups: Vec<_> = [c, d, -a, a - c - d]
                        .into_iter()
                        .filter(|&x| x != 0)
                        .collect();
                    match_groups(&counts, &groups)
                })
                .collect();
            Screen { rate, offsets }
        })
        .collect()
}

#[derive(serde::Serialize)]
pub struct Extended {
    excluded_by: Option<(i64, i32)>,
    rate_count: usize,
    placements: Vec<Placement>,
}

// Every nonzero integer slope h contributes h*v_p(h), divisible
// by p. A single failure excludes any number of such groups.
fn obstruction(rate: &Q) -> Option<(i64, i32)> {
    if rate == &q(0) {
        return None;
    }
    for p in [2i64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] {
        let valuation = |value: &BigInt| {
            let mut v = value.clone();
            let mut e = 0i32;
            while &v % p == BigInt::from(0) {
                v /= p;
                e += 1;
            }
            e
        };
        let delta = valuation(rate.numer()) - valuation(rate.denom());
        if i64::from(delta) % p != 0 {
            return Some((p, delta));
        }
    }
    None
}

pub fn extend(powers: [i8; 4], rate: &Q) -> Extended {
    let mut report = Extended {
        excluded_by: obstruction(rate),
        rate_count: 0,
        placements: vec![],
    };
    if report.excluded_by.is_some() {
        return report;
    }
    let counts = product_counts(powers);
    for total in 1..=12i32 {
        let mut triples = Vec::new();
        for a in 0..=total / 3 {
            for b in a..=(total - a) / 2 {
                let slopes = [a, b, total - a - b];
                let scale = slopes
                    .iter()
                    .map(|&x| i64::from(x).pow(x as u32))
                    .product::<i64>();
                triples.push((slopes, scale));
            }
        }
        for (top, x) in &triples {
            for (bottom, y) in &triples {
                if rate.abs() != Q::new((*x).into(), (*y).into()) {
                    continue;
                }
                report.rate_count += 1;
                let groups: Vec<_> = top
                    .iter()
                    .copied()
                    .chain(bottom.iter().map(|x| -x))
                    .filter(|&x| x != 0)
                    .collect();
                if let Some(proof) = recover(&counts, &groups) {
                    report.placements.push(proof);
                }
            }
        }
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn extended_controls() {
        assert_eq!(obstruction(&(q(1) / q(9))), Some((3, -2)));
        assert_eq!(obstruction(&(-q(16) / q(27))), None);
        let r = extend([-2, 0, 0, 0], &(q(1) / q(4)));
        assert_eq!(r.rate_count, 13);
        assert!(!r.placements.is_empty());
        let r = extend([-1, -1, 1, 0], &(q(16) / q(27)));
        assert_eq!(r.rate_count, 9);
        assert!(!r.placements.is_empty());
    }
    #[test]
    fn repeated_and_cancelled_offsets() {
        let r = screen(&[
            ([0, 0, 0, -1], q(16) / q(27)),
            ([-1, -1, 1, 0], q(16) / q(27)),
            ([2, 0, -1, 0], q(1) / q(4)),
            ([-2, 0, 0, 0], q(1) / q(4)),
        ]);
        assert_eq!(r[0].offsets, [[3, 2, 2]]);
        assert_eq!(r[1].rate, r[0].rate);
        assert!(r[1].offsets.is_empty());
        assert_eq!(r[2].offsets, [[2, 1, 1]]);
        assert!(r[3].offsets.is_empty());
        assert!(match_groups(&Counts::new(), &[2, -1, -1]));
        assert!(!match_groups(&Counts::new(), &[3, -1, -2]));
    }
}
