//! Fit a recurrence from the powers of a verified quadratic endpoint.
use super::Q;
use num_integer::Integer;
use num_traits::{One, Zero};
use verify::series_product::{
    central,
    trace::{Goal, Proof},
};

pub(super) fn step([a, b]: &[Q; 2], [x, y]: &[Q; 2], d: &Q) -> [Q; 2] {
    [a * x + b * y * d, a * y + b * x]
}

fn trace([x, y]: &[Q; 2], d: &Q) -> Option<Q> {
    let norm = x * x - d * y * y;
    if norm.is_zero() {
        return None;
    }
    let [re, _] = step(&[x.clone(), y.clone()], &[x.clone(), y.clone()], d);
    Some(Q::from_integer(2.into()) * re / norm)
}

pub fn endpoints(t: &Q) -> Goal {
    let half = Q::new(1.into(), 2.into());
    (
        Q::one() + t * t,
        [[half.clone(), half], [t.clone(), Q::one()]],
    )
}

pub fn learn(g: &central::Goal, w: &central::Proof) -> Option<[Q; 2]> {
    w.check(g)?;
    let (d, bases) = endpoints(&w.t);
    let mut rows = Vec::new();
    for base in bases {
        let mut x = [Q::one(), Q::zero()];
        let mut v = Vec::new();
        for _ in 0..=5 {
            v.push(trace(&x, &d)?);
            x = step(&x, &base, &d);
        }
        for i in 1..5 {
            rows.push(vec![&v[1] * &v[i], v[i - 1].clone(), -v[i + 1].clone()]);
        }
    }
    let solution = algebra::rational_nullspace_basis(rows, 3)?;
    let [v] = solution.as_slice() else {
        return None;
    };
    if v[2].is_zero() {
        return None;
    }
    Some([&v[0] / &v[2], &v[1] / &v[2]])
}

pub fn exclude(g: &Goal, rule: &[Q; 2]) -> Option<Proof> {
    let (d, bases) = g;
    let traces = [trace(&bases[0], d)?, trace(&bases[1], d)?];
    for side in 0..2 {
        let mut factor = traces[side].denom().clone();
        let other = traces[1 - side].denom();
        while !factor.is_one() {
            let gcd = factor.gcd(other);
            if gcd.is_one() {
                let proof = Proof {
                    traces,
                    side,
                    factor,
                    rule: rule.clone(),
                };
                proof.check(g)?;
                return Some(proof);
            }
            factor /= gcd;
        }
    }
    None
}

use num_traits::Signed;
use verify::series_product::trace::Decision;

// Both trace denominators are > 1. The reduced exponents are bounded
// by the opposite denominator's bit length, by any shared prime valuation.
pub(super) fn common_denominator([x, y]: &[Q; 2]) -> Option<[u16; 2]> {
    let (a, b) = (x.denom(), y.denom());
    if a.is_one() || b.is_one() {
        return None;
    }
    let (mut u, mut v) = (a.clone(), b.clone());
    let (mut m, mut n) = (1u16, 1u16);
    while u != v {
        if u < v {
            u *= a;
            m += 1;
        } else {
            v *= b;
            n += 1;
        }
        if u64::from(m) > b.bits() || u64::from(n) > a.bits() {
            return None;
        }
    }
    Some([m, n])
}

fn units(traces: &[Q; 2]) -> Option<[u16; 2]> {
    let abs = traces.each_ref().map(|v| v.numer().abs());
    let mut value = abs.clone();
    let mut prev = [2.into(), 2.into()];
    let mut p = [1u16; 2];
    while value[0] != value[1] {
        let i = usize::from(value[0] > value[1]);
        if u64::from(p[i]) >= abs[1 - i].bits() {
            return None;
        }
        let next = &abs[i] * &value[i] - &prev[i];
        prev[i] = std::mem::replace(&mut value[i], next);
        p[i] += 1;
    }
    Some(p)
}

pub fn decide(g: &Goal, rule: &[Q; 2]) -> Option<Decision> {
    let (d, bases) = g;
    if !d.is_positive()
        || !bases
            .iter()
            .flatten()
            .chain([d])
            .all(|q| q.numer().bits().max(q.denom().bits()) <= 512)
    {
        return None;
    }
    let dir = bases.each_ref().map(|[a, b]| (a * b).signum());
    let w = if dir[0] != dir[1] {
        Decision::Direction
    } else if dir[0].is_zero() {
        Decision::Match([2, 2])
    } else if let Some(w) = exclude(g, rule) {
        Decision::Factor(w)
    } else {
        let traces = [trace(&bases[0], d)?, trace(&bases[1], d)?];
        if traces
            .iter()
            .any(|t| t.numer().bits().max(t.denom().bits()) > 512)
        {
            return None;
        }
        let integral = traces.iter().all(|t| t.is_integer());
        let p = if integral {
            units(&traces)
        } else {
            common_denominator(&traces)
        };
        if let Some([m, n]) = p {
            let neg = |i: usize, p: u16| traces[i].is_negative() && p % 2 == 1;
            let k = if neg(0, m) == neg(1, n) { 1 } else { 2 };
            let candidate = Decision::Match([m * k, n * k]);
            if candidate.check(g).is_some() {
                return Some(candidate);
            }
            Decision::Forced {
                rule: rule.clone(),
                traces,
                powers: [m, n],
            }
        } else {
            Decision::Incompatible {
                rule: rule.clone(),
                traces,
            }
        }
    };
    w.check(g)?;
    Some(w)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::series_product::central::reverse;
    fn q(n: i64) -> Q {
        Q::from_integer(n.into())
    }

    #[test]
    fn check_power_decisions() -> crate::Result<()> {
        let rule = [q(1), q(-1)];
        let g = (q(2), [[q(1), q(1)], [q(1), q(-1)]]);
        assert!(matches!(decide(&g, &rule), Some(Decision::Direction)));
        let h = (q(2), [[q(3), q(1)], [q(5), q(4)]]);
        // Equal absolute norms do not imply equivalent powers.
        assert!(matches!(decide(&h, &rule), Some(Decision::Forced { .. })));
        let xy = [q(3), q(1)];
        let mut big = [q(1), q(0)];
        for _ in 0..37 {
            big = step(&big, &xy, &q(2));
        }
        let g = (q(2), [xy, big]);
        assert!(matches!(decide(&g, &rule), Some(Decision::Match([37, 1]))));
        assert!(Decision::Match([36, 1]).check(&g).is_none());
        let w = Decision::Forced {
            rule: rule.clone(),
            traces: [
                trace(&g.1[0], &g.0).ok_or("trace")?,
                trace(&g.1[1], &g.0).ok_or("trace")?,
            ],
            powers: [37, 1],
        };
        assert!(w.check(&g).is_none());
        let units = (q(2), [[q(1), q(1)], [q(3), q(2)]]);
        assert!(matches!(
            decide(&units, &rule),
            Some(Decision::Match([2, 1]))
        ));
        let edge = (q(2), [[q(7), q(0)], [q(0), q(2)]]);
        assert!(matches!(decide(&edge, &rule), Some(Decision::Match(_))));
        for invalid in [
            (q(4), units.1.clone()),
            (q(2), [[q(0), q(0)], [q(2), q(1)]]),
        ] {
            assert!(decide(&invalid, &rule).is_none());
            assert!(Decision::Match([1, 1]).check(&invalid).is_none());
        }
        Ok(())
    }

    #[test]
    fn learn_from_a_verified_result() -> crate::Result<()> {
        let (goal, mut w) = reverse(&(q(1) / q(2)), 3).ok_or("missing seed")?;
        let rule = learn(&goal, &w).ok_or("missing rule")?;
        w.degree += 1;
        assert!(learn(&goal, &w).is_none());
        let g = endpoints(&(q(2) / q(3)));
        let p = exclude(&g, &rule).ok_or("no exclusion")?;
        let mut bad = p.clone();
        bad.rule[1] += q(1);
        assert!(bad.check(&g).is_none());
        bad = p.clone();
        bad.traces[0] += q(1);
        assert!(bad.check(&g).is_none());
        bad = p;
        bad.factor = 1.into();
        assert!(bad.check(&g).is_none());
        assert!(exclude(&endpoints(&(q(3) / q(4))), &rule).is_none());
        assert!(exclude(&endpoints(&(q(1) / q(2))), &rule).is_none());
        // A rational multiple of a square always survives.
        for i in 2..=12 {
            let base = [q(i), q(1)];
            let second = step(&base, &base, &q(2)).map(|x| x * q(3));
            assert!(exclude(&(q(2), [base, second]), &rule).is_none());
        }
        Ok(())
    }
}
