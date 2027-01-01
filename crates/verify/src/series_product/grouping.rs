//! Exclude equivalence by consecutive grouping and a rational boundary.
//! The input consists of two formal product laws with rational weights.
use super::{Decomposition, P, Q, small, valid};
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

pub type Pair = [Decomposition; 2];
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Exclusion {
    Orders,
    Rate,
    Opposite(u8),
    UnrelatedRates,
    ForcedRates([u16; 2]),
}

// Signed orders modulo integer shifts, in twelfths.
pub(super) fn orders(p: &Decomposition) -> Option<[i16; 12]> {
    if !small(&p.rate)
        || p.rate.is_zero()
        || p.rate.abs() >= Q::one()
        || !p.weight.iter().all(valid)
        || p.powers.iter().any(|a| a.unsigned_abs() > 8)
    {
        return None;
    }
    let mut v = [0i16; 12];
    for (i, &m) in [6, 4, 3, 2].iter().zip(&p.powers) {
        v[*i] = i16::from(m);
        v[12 - *i] = i16::from(m);
    }
    v[0] = -v.iter().sum::<i16>();
    Some(v)
}

pub(super) fn order(p: &P, r: i8) -> usize {
    let x = Q::new(r.into(), 12.into());
    let mut a = p.coeffs.clone();
    let mut n = 0;
    while a.len() > 1 {
        let mut v = a.last().cloned().unwrap_or_default();
        a.pop();
        for c in a.iter_mut().rev() {
            let t = &v * &x + &*c;
            *c = v;
            v = t;
        }
        if !v.is_zero() {
            break;
        }
        n += 1;
    }
    n
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Exclusion {
    pub fn check(&self, [left, right]: &Pair) -> Option<()> {
        let a = orders(left)?;
        let b = orders(right)?;
        let count = |v: [i16; 12]| v.into_iter().filter(|&x| x != 0).count();
        let (m, n) = (count(a), count(b));
        if m == 0 && n == 0 {
            let (a, b) = (left.rate.denom(), right.rate.denom());
            // Rates are nonzero with absolute value below one. Any
            // common power must give equal reduced denominators.
            return match self {
                Self::UnrelatedRates => {
                    super::trace::incompatible(a.clone(), b.clone()).then_some(())
                }
                Self::ForcedRates([u, v]) if (1..=512).contains(u) && (1..=512).contains(v) => {
                    let (u, v) = (u32::from(*u), u32::from(*v));
                    (a.pow(u) == b.pow(v)
                        && left.rate.numer().abs().pow(u) != right.rate.numer().abs().pow(v))
                    .then_some(())
                }
                _ => None,
            };
        }
        if m == 0 || n == 0 {
            return (m != n && matches!(self, Self::Orders)).then_some(());
        }
        // Repeating the order vector d times divides its offsets by d.
        // Matching supports forces the stride ratio n:m.
        let g = gcd(m, n);
        let (u, v) = (n / g, m / g);
        let mut x = vec![0i16; 12 * u * v];
        for i in 0..12 * u {
            x[i * v] = a[i % 12];
        }
        for i in 0..12 * v {
            x[i * u] -= b[i % 12];
        }
        if x.iter().any(|&e| e != 0) {
            return matches!(self, Self::Orders).then_some(());
        }
        let z = left.rate.pow(u as i32);
        let y = right.rate.pow(v as i32);
        if z.abs() != y.abs() {
            return matches!(self, Self::Rate).then_some(());
        }
        let Self::Opposite(r) = self else {
            return None;
        };
        // The left weight must have a pole that no rational primitive
        // can cancel. Its whole denominator must split in [0,1).
        if u != 1 || z != -y || *r >= 12 {
            return None;
        }
        let [num, den] = &left.weight;
        if (0..12).map(|i| order(den, i)).sum::<usize>() != den.degree() {
            return None;
        }
        let e = a[(12 - usize::from(*r)) % 12].max(0) as usize;
        (order(den, *r as i8) > order(num, *r as i8) + e).then_some(())
    }
}
