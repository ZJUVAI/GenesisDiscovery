//! Rank beta moment kernels by the rational roots of their term ratios.
//! In U/V = constant * J(m+1)/J(m) * H(m+1)/H(m), each rational
//! root of H contributes two opposite orders in the same class modulo 1.
//! The observed root scan is bounded. It may prioritize, never reject.
use super::series::{Shape, shapes};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};
use verify::{UniPoly as P, series::Series};

type Profile = BTreeMap<Q, i32>;

fn kernel([a, b, d]: Shape) -> Profile {
    let mut profile = Profile::new();
    for (count, shift, sign) in [(a, 1, 1), (b, d, 1), (a + b, d + 1, -1)] {
        for j in 0..count {
            let alpha = Q::new(((j * d + shift) % (count * d)).into(), (count * d).into());
            *profile.entry(alpha).or_default() += sign;
        }
    }
    profile.retain(|_, v| *v != 0);
    profile
}

// Clear denominators once to avoid a rational gcd at every Horner step.
fn integer_coefficients(p: &P) -> Vec<BigInt> {
    let common: BigInt = p.coeffs.iter().map(Q::denom).product();
    p.coeffs
        .iter()
        .map(|v| v.numer() * (&common / v.denom()))
        .collect()
}
fn root(coefficients: &[BigInt], x: &Q) -> bool {
    let mut pow = BigInt::from(1);
    let mut value = BigInt::zero();
    for c in coefficients.iter().rev() {
        value = value * x.numer() + c * &pow;
        pow *= x.denom();
    }
    value.is_zero()
}
// Divide out each copy of the linear factor.
pub(super) fn multiplicity(p: &P, x: &Q) -> i32 {
    if p.is_zero() || !p.eval(x).is_zero() {
        return 0;
    }
    let mut poly = p.coeffs.clone();
    let mut order = 0;
    while poly.len() > 1 {
        let mut lead = poly.pop().unwrap_or_default();
        for cell in poly.iter_mut().rev() {
            let next = &*cell + &lead * x;
            *cell = lead;
            lead = next;
        }
        if !lead.is_zero() {
            break;
        }
        order += 1;
    }
    order
}

pub fn distances(s: &Series) -> BTreeMap<Shape, i32> {
    let candidates = shapes()
        .into_iter()
        .map(|shape| (shape, kernel(shape)))
        .collect::<Vec<_>>();
    let classes: BTreeSet<_> = candidates.iter().flat_map(|(_, p)| p.keys()).collect();
    let mut observed = Profile::new();
    let coefficients = s.step.each_ref().map(integer_coefficients);
    for alpha in classes {
        let mut order = 0;
        for shift in -2..=2 {
            let x = Q::from_integer(shift.into()) - alpha;
            for (i, poly) in coefficients.iter().enumerate() {
                if root(poly, &x) {
                    order += if i == 0 { 1 } else { -1 } * multiplicity(&s.step[i], &x);
                }
            }
        }
        if order != 0 {
            observed.insert(alpha.clone(), order);
        }
    }
    candidates
        .into_iter()
        .map(|(shape, mut p)| {
            for (x, n) in &observed {
                *p.entry(x.clone()).or_default() -= n
            }
            (shape, p.values().map(|n| n.abs()).sum())
        })
        .collect()
}

/// Compare term sequences by exact cross multiplication. Equal sums with
/// different term sequences can still pass through different classes.
pub fn same_terms(a: &Series, b: &Series) -> bool {
    if a.kind != b.kind
        || a.first != b.first
        || a.target != b.target
        || ![a, b]
            .iter()
            .all(|s| s.step[0].degree() <= 16 && verify::series::regular(&s.step[1]))
    {
        return false;
    }
    let [u, v] = &a.step;
    let [p, q] = &b.step;
    let degree = (u.degree() + q.degree()).max(p.degree() + v.degree());
    (0..=degree as i64).all(|m| u.eval_i64(m) * q.eval_i64(m) == p.eval_i64(m) * v.eval_i64(m))
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::One;
    #[test]
    fn repeated_roots_and_translation() {
        let p = P::from_i64(&[1, 2, 1]);
        assert_eq!(multiplicity(&p, &-Q::one()), 2);
        assert_eq!(multiplicity(&p, &Q::zero()), 0);
        let mut s = Series {
            kind: Default::default(),
            first: Q::one(),
            target: Q::one(),
            step: [P::from_i64(&[1, 2]), P::from_i64(&[3, 2])],
        };
        let d = distances(&s);
        assert_eq!(d[&[1, 0, 2]], 0);
        s.step[0] = s.step[0]
            .mul(&P::from_i64(&[4, 3]))
            .unwrap_or_else(|_| P::zero());
        s.step[1] = s.step[1]
            .mul(&P::from_i64(&[1, 3]))
            .unwrap_or_else(|_| P::zero());
        assert_eq!(d, distances(&s));
    }
}

#[cfg(test)]
mod equivalence_tests {
    use super::*;
    use verify::series::TargetKind;
    #[test]
    fn common_factors_must_be_regular() {
        let s = Series {
            kind: TargetKind::Log,
            first: Q::from_integer(1.into()),
            target: Q::from_integer(2.into()),
            step: [P::from_i64(&[1, 1]), P::from_i64(&[4, 2])],
        };
        let mut t = s.clone();
        t.step = [P::from_i64(&[2, 3, 1]), P::from_i64(&[8, 8, 2])];
        assert!(same_terms(&s, &t));
        t.step = [P::from_i64(&[-1, 0, 1]), P::from_i64(&[-4, 2, 2])];
        assert!(!same_terms(&s, &t));
        t.step = s.step.clone();
        t.first = Q::from_integer(2.into());
        assert!(!same_terms(&s, &t));
    }
}
