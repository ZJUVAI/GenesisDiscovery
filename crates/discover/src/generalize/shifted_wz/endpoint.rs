//! Infer the score and its direction from exact samples.
use super::{Q, basis, q};
use num_traits::{Signed, Zero};
use verify::shifted_wz::endpoint::{Parent, Rule};

fn sample(parent: &Parent, n: i64, y: i64) -> Q {
    let a = y + 2 * n - 1;
    let (p, d, m, r): (&[Q], _, _, _) = match parent {
        Parent::Moving(p) => (&p.numerator, &p.denominator, y, a * (a + 1)),
        Parent::Cubic(p) => (&p.numerator, &p.denominator, 1, a * a),
    };
    let value: Q = p.iter().zip(basis(n, y)).map(|(v, b)| v * q(b)).sum();
    q(m) * value - q(r) * (&d[0] + q(n) * &d[1])
}

fn fit<const L: usize>(f: impl Fn(i64, i64) -> Q) -> Option<[Q; L]> {
    let mut rows = vec![];
    for i in 1..=4 {
        for j in 1..=5 - i {
            let mut row: Vec<_> = basis(i, j).into_iter().take(L).map(q).collect();
            row.push(-f(i, j));
            rows.push(row);
        }
    }
    let space = algebra::rational_nullspace_basis(rows, L + 1)?;
    let [v] = space.as_slice() else { return None };
    if v[L].is_zero() {
        return None;
    }
    Some(std::array::from_fn(|i| &v[i] / &v[L]))
}

pub fn learn(p: &Parent) -> Option<Rule> {
    let rule = Rule {
        score: fit(|n, y| sample(p, n, y))?,
        drop: fit(|u, v| sample(p, u + 1, v + 1) - sample(p, u + 2, v))?,
    };
    rule.check(p)?;
    Some(rule)
}

pub fn choose(rule: &Rule, x: &Q, b: u32) -> (u32, u32) {
    let (mut lo, mut hi, mut queries) = (0, b, 0);
    while lo < hi {
        let n = hi - (hi - lo) / 2;
        queries += 1;
        if rule
            .value(i64::from(n), &(x + q(i64::from(b - n))))
            .is_positive()
        {
            lo = n;
        } else {
            hi = n - 1;
        }
    }
    (lo, queries)
}

/// Recover the signed change after dividing the score by a positive polynomial.
fn contribution(rule: &Rule, along_n: bool, k: usize) -> Option<Vec<Q>> {
    let mut rows = vec![];
    for u in 0..=4i64 {
        for y in 1..=5 - u {
            let a = u + i64::from(along_n);
            let b = y + i64::from(!along_n);
            let diff = rule.value(u + 1, &q(y)) * q(basis(a, b)[k])
                - rule.value(a + 1, &q(b)) * q(basis(u, y)[k]);
            let mut row = vec![];
            for d in 0..=4 {
                for j in 0..=d {
                    row.push(q(u.pow(d - j) * y.pow(j)));
                }
            }
            row.push(if along_n { -diff } else { diff });
            rows.push(row);
        }
    }
    let space = algebra::rational_nullspace_basis(rows, 16)?;
    let [v] = space.as_slice() else { return None };
    if v[15].is_zero() {
        return None;
    }
    Some(v[..15].iter().map(|a| a / &v[15]).collect())
}

fn divisor(rule: &Rule, along_n: bool) -> Option<[u8; 6]> {
    let columns: Vec<_> = (0..6)
        .map(|k| contribution(rule, along_n, k))
        .collect::<Option<_>>()?;
    for code in 1..4096u32 {
        let v: [u8; 6] = std::array::from_fn(|k| ((code >> (2 * k)) & 3) as u8);
        if v[0] + v[2] + v[5] == 0 {
            continue;
        }
        let mut strict = false;
        let ok = (0..15).all(|i| {
            let a: Q = v
                .iter()
                .zip(&columns)
                .filter(|(w, _)| **w != 0)
                .map(|(w, c)| q((*w).into()) * &c[i])
                .sum();
            if matches!(i, 0 | 2 | 5 | 9 | 14) && a.is_positive() {
                strict = true;
            }
            !a.is_negative()
        });
        if ok && strict {
            return Some(v);
        }
    }
    None
}

pub fn policy(parent: &Parent, rule: &Rule) -> Option<verify::shifted_wz::endpoint::Policy> {
    let witness = verify::shifted_wz::endpoint::Policy {
        along_n: divisor(rule, true)?,
        along_y: divisor(rule, false)?,
    };
    witness.check(parent, rule)?;
    Some(witness)
}
