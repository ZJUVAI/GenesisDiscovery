//! Exact enclosure for all sufficiently deep convergents of an integer PCF.
//! This check does not identify the limit with a named constant.
use super::{Pcf, UniPoly};
use expr::Interval;
use num_bigint::BigInt as I;
use num_rational::BigRational as R;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TailBound {
    /// Lower bound on sign * Q_n / Q_(n-1).
    pub lower: UniPoly,
    pub sign: i8,
    pub start: u32,
    pub depth: u32,
    /// Strict upper bound for the ratio of successive absolute differences.
    pub rho: R,
}

fn small(x: &R) -> bool {
    x.numer().bits() <= 64 && x.denom().bits() <= 64 && x.denom().is_positive()
}

pub fn enclose(p: &Pcf, c: &TailBound) -> Option<Interval> {
    if !matches!(c.sign, -1 | 1)
        || !(2..=512).contains(&c.start)
        || !(c.start..=4096).contains(&c.depth)
        || !small(&c.rho)
        || !c.rho.is_positive()
        || c.rho >= R::one()
        || c.lower.coeffs.len() > 5
        || !c.lower.coeffs.iter().all(small)
        || p.a.coeffs.len() > 7
        || p.b.coeffs.len() > 4
        || !p
            .a
            .coeffs
            .iter()
            .chain(&p.b.coeffs)
            .chain([&p.b0])
            .chain(p.a1.iter())
            .chain(p.b1.iter())
            .all(|x| small(x) && x.is_integer())
    {
        return None;
    }
    let k = i64::from(c.start);
    let l = &c.lower;
    let prev = l.shift(-1).ok()?;
    let residual = p.b.scale(&R::from_integer(c.sign.into())).sub(l);
    // r_n = sign*b_n + a_n/r_(n-1). Handle both signs of a_n.
    if !l.is_positive_from(k)
        || !residual.is_positive_from(k + 1)
        || !residual.mul(&prev).ok()?.add(&p.a).is_positive_from(k + 1)
    {
        return None;
    }
    let bound = l.mul(&prev).ok()?.scale(&c.rho);
    if !bound.add(&p.a).is_positive_from(k + 1) || !bound.sub(&p.a).is_positive_from(k + 1) {
        return None;
    }
    let mut x = p.b0.to_integer();
    let (mut y, mut u, mut v) = (I::one(), I::one(), I::zero());
    for n in 1..=c.depth as usize {
        let (a, b) = (p.eval_a(n).to_integer(), p.eval_b(n).to_integer());
        (u, x) = (x.clone(), &x * &b + u * &a);
        (v, y) = (y.clone(), &y * b + v * a);
        if y.is_zero() {
            return None;
        }
        if n == k as usize && R::new(&y * c.sign, v.clone()) < l.eval_i64(k) {
            return None;
        }
    }
    // |Delta_(n+1)/Delta_n| <= rho follows from the continuant determinant.
    // The geometric tail is at most |Delta_n| rho / (1-rho).
    let scale = I::from(10).pow(520);
    let center = &x * &scale / &y;
    let gap = (&x * &v - &y * &u).abs();
    let radius =
        gap * &scale * c.rho.numer() / ((&y * &v).abs() * (c.rho.denom() - c.rho.numer())) + 2;
    Interval::new(
        R::new(&center - &radius, scale.clone()),
        R::new(center + radius, scale),
    )
    .ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_sign_induction_and_geometric_ratio() {
        let mut p = Pcf {
            b0: R::one(),
            a1: None,
            b1: None,
            a: UniPoly::one(),
            b: UniPoly::from_i64(&[2]),
        };
        let mut c = TailBound {
            lower: UniPoly::constant(R::new(3.into(), 2.into())),
            sign: 1,
            start: 2,
            depth: 32,
            rho: R::new(1.into(), 2.into()),
        };
        let Some(i) = enclose(&p, &c) else {
            panic!("valid bound rejected")
        };
        let two = R::from_integer(2.into());
        assert!(i.lo() * i.lo() < two && i.hi() * i.hi() > two);
        c.sign = -1;
        assert!(enclose(&p, &c).is_none());
        c.sign = 1;
        c.rho = R::new(1.into(), 4.into());
        assert!(enclose(&p, &c).is_none());
        c.rho = R::one();
        assert!(enclose(&p, &c).is_none());
        c.rho = R::new(1.into(), 2.into());
        p.b1 = Some(R::zero());
        assert!(enclose(&p, &c).is_none());
        p.b1 = None;
        p.a = UniPoly::from_i64(&[-1]);
        assert!(enclose(&p, &c).is_none());
        c.depth = 4097;
        assert!(enclose(&p, &c).is_none());
    }
}
