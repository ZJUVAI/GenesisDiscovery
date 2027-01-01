//! Recover a proposed simple factor by removing shared factors first.
use super::{TraceRule, coordinates, represented, simple_part, trace_polynomial};
use num_bigint::BigInt as Z;
use num_traits::{One, ToPrimitive, Zero};
use verify::modular_series::{Curve, simple::SimpleGoal};

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecoveryInput {
    signature: u8,
    curve: Curve,
    rule: Option<TraceRule>,
    #[serde(default)]
    integer: bool,
    // Earlier degree and coefficients of its trace equation.
    library: Vec<(u8, Vec<i64>)>,
}

#[derive(serde::Serialize)]
pub struct Recovery {
    pub removed: Vec<u8>,
    pub attempts: usize,
    pub remaining: usize,
    pub goal: SimpleGoal,
}

// Divide by T^n - sum c_i T^i. A proposed root never enters
// the reduced problem unless the entire remainder is zero.
fn divide(p: &[Z], c: &[i64]) -> Option<Vec<Z>> {
    let n = c.len();
    if n == 0 || n >= p.len() {
        return None;
    }
    let mut q = p.to_vec();
    for j in (n..q.len()).rev() {
        let v = q[j].clone();
        for (k, x) in c.iter().enumerate() {
            q[j - n + k] += &v * *x;
        }
    }
    q[..n].iter().all(Zero::is_zero).then(|| q.split_off(n))
}

fn propose<const N: usize>(curve: &Curve, h: u8, coefficients: Vec<i64>) -> Option<SimpleGoal> {
    let c: [i64; N] = coefficients.as_slice().try_into().ok()?;
    let [offset, square] = coordinates(curve, h, c)?;
    Some(SimpleGoal {
        signature: h,
        coefficients,
        offset: offset.to_vec(),
        square: square.to_vec(),
    })
}

pub fn recover(input: RecoveryInput) -> Option<Recovery> {
    let RecoveryInput {
        signature: h,
        curve,
        rule,
        integer,
        library,
    } = input;
    let d = curve.degree;
    if !(2..=4).contains(&h)
        || !(2..=31).contains(&d)
        || curve.coeffs.len() != d as usize
        || library.len() > 32
    {
        return None;
    }
    let mut p = trace_polynomial(&curve.coeffs)?;
    let mut removed = vec![];
    let mut attempts = 0;
    for (e, c) in library {
        if !(2..d).contains(&e) || !(1..=6).contains(&c.len()) {
            return None;
        }
        if let Some(ref model) = rule {
            let [u, v] = model.powers;
            let k = model.scales[(h - 2) as usize];
            if u > 4 || v > 4 || !(1..=8).contains(&k) || model.multiplicity != 2 {
                return None;
            }
            if !represented(e.into(), d.into(), u, v, k) {
                continue;
            }
        }
        attempts += 1;
        let reduced = divide(&p, &c).and_then(|q| divide(&q, &c));
        if let Some(q) = reduced {
            removed.push(e);
            p = q;
        } else if rule.is_some() {
            return None;
        }
    }
    // T=2 and -2 are boundary values. Neither is a series endpoint.
    for t in [-2, 2] {
        while let Some(q) = divide(&p, &[t]) {
            p = q;
        }
    }
    let remaining = p.len() - 1;
    let mut f = if integer {
        simple_integer(&p)?
    } else {
        simple_part(&p)?
    };
    if !f.pop()?.is_one() {
        return None;
    }
    let c = f
        .iter()
        .map(|v| (-v).to_i64())
        .collect::<Option<Vec<_>>>()?;
    let goal = match c.len() {
        1 => propose::<1>(&curve, h, c),
        2 => propose::<2>(&curve, h, c),
        3 => propose::<3>(&curve, h, c),
        4 => propose::<4>(&curve, h, c),
        5 => propose::<5>(&curve, h, c),
        6 => propose::<6>(&curve, h, c),
        _ => None,
    }?;
    Some(Recovery {
        attempts,
        removed,
        remaining,
        goal,
    })
}
// Keep integer coefficients during Euclid's algorithm. Scaling a
// remainder by a nonzero rational does not change the monic gcd.
fn primitive(p: &mut Vec<Z>) {
    use num_integer::Integer;
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
    if let Some(last) = p.last() {
        let mut content = p.iter().fold(Z::zero(), |g, v| g.gcd(v));
        if last < &Z::zero() {
            content = -content;
        }
        if !content.is_one() {
            for v in p {
                *v /= &content;
            }
        }
    }
}

fn simple_integer(p: &[Z]) -> Option<Vec<Z>> {
    if !p.last()?.is_one() {
        return None;
    }
    let mut a = p.to_vec();
    let mut b = p
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, v)| v * i)
        .collect::<Vec<_>>();
    primitive(&mut b);
    while let Some(lead) = b.last() {
        while a.len() >= b.len() {
            let shift = a.len() - b.len();
            let top = a.last()?.clone();
            for v in &mut a {
                *v *= lead;
            }
            for (v, w) in a[shift..].iter_mut().zip(&b) {
                *v -= &top * w;
            }
            while a.last().is_some_and(Zero::is_zero) {
                a.pop();
            }
        }
        primitive(&mut a);
        std::mem::swap(&mut a, &mut b);
    }
    if !a.pop()?.is_one() {
        return None;
    }
    let n = a.len();
    let mut q = p.to_vec();
    for _ in 0..2 {
        if q.len() <= n {
            return None;
        }
        for j in (n..q.len()).rev() {
            let lead = q[j].clone();
            for (v, c) in q[j - n..j].iter_mut().zip(&a) {
                *v -= &lead * c;
            }
        }
        if q[..n].iter().any(|x| !x.is_zero()) {
            return None;
        }
        q.drain(..n);
    }
    Some(q)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn integer_recovery_matches_field_arithmetic() {
        for i in -4..=4 {
            for j in -3..=3 {
                let mut p = vec![Z::one()];
                for x in [i, i, j, -j, 1] {
                    p.push(Z::zero());
                    for k in (1..p.len()).rev() {
                        p[k] = &p[k - 1] - &p[k] * x;
                    }
                    p[0] *= -x;
                }
                assert_eq!(simple_integer(&p), simple_part(&p));
            }
        }
        assert!(divide(&[1, 2, 1].map(Z::from), &[1]).is_none());
    }
}
