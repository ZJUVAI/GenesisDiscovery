//! A real root of a rational polynomial isolated by an open rational interval.
//! Coefficients are in ascending order. Operations return None on budget exhaustion.
use crate::Interval;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;

/// Compare closed terms. Overlap alone cannot establish equality.
pub fn compare_constants(a: &crate::Expr, b: &crate::Expr) -> Option<Ordering> {
    if let (Ok(x), Ok(y)) = (
        a.eval_rational(&Default::default()),
        b.eval_rational(&Default::default()),
    ) {
        return Some(x.cmp(&y));
    }
    if let (Ok(x), Ok(y)) = (
        a.eval_interval(&Default::default(), 128),
        b.eval_interval(&Default::default(), 128),
    ) {
        if x.hi() < y.lo() {
            return Some(Ordering::Less);
        }
        if x.lo() > y.hi() {
            return Some(Ordering::Greater);
        }
        if a == b || (x.lo() == x.hi() && x == y) {
            return Some(Ordering::Equal);
        }
    }
    Algebraic::from_constant_expr(a)?.compare(&Algebraic::from_constant_expr(b)?)
}

type P = Vec<Q>;
const MAX: usize = 24;
fn trim(p: &mut P) {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
}
fn eval(p: &P, x: &Q) -> Q {
    p.iter().rev().fold(Q::zero(), |s, c| s * x + c)
}
fn bounded(p: &P) -> bool {
    p.iter()
        .all(|q| q.numer().bits() <= 4096 && q.denom().bits() <= 4096)
}
fn sturm(mut p: P) -> Option<Vec<P>> {
    trim(&mut p);
    if p.len() < 2 || p.len() > MAX + 1 || !bounded(&p) {
        return None;
    }
    let d = p
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| c * Q::from_integer(i.into()))
        .collect();
    let mut chain = vec![p, d];
    loop {
        let mut r = chain[chain.len() - 2].clone();
        let b = chain.last()?;
        while r.len() >= b.len() {
            let k = r.len() - b.len();
            let q = r.last()? / b.last()?;
            for (i, c) in b.iter().enumerate() {
                r[i + k] -= &q * c
            }
            trim(&mut r);
            if !bounded(&r) {
                return None;
            }
        }
        if r.is_empty() {
            return Some(chain);
        }
        let s = -r.last()?.abs();
        chain.push(r.into_iter().map(|x| x / &s).collect());
    }
}
fn changes(chain: &[P], x: &Q) -> usize {
    let mut prev = None;
    let mut n = 0;
    for p in chain {
        let c = eval(p, x);
        if c.is_zero() {
            continue;
        }
        let sign = c.is_positive();
        if prev.is_some_and(|s| s != sign) {
            n += 1
        }
        prev = Some(sign);
    }
    n
}
#[derive(Clone, Debug)]
pub struct Algebraic {
    chain: Vec<P>,
    interval: Interval,
}
impl Algebraic {
    pub fn isolate(coefficients: Vec<Q>, lo: Q, hi: Q) -> Option<Self> {
        let chain = sturm(coefficients)?;
        Self::from_chain(chain, lo, hi)
    }
    fn from_chain(chain: Vec<P>, lo: Q, hi: Q) -> Option<Self> {
        if lo >= hi
            || eval(&chain[0], &lo).is_zero()
            || eval(&chain[0], &hi).is_zero()
            || changes(&chain, &lo) != changes(&chain, &hi) + 1
        {
            return None;
        }
        Some(Self {
            chain,
            interval: Interval::new(lo, hi).ok()?,
        })
    }
    pub fn rational(q: Q) -> Option<Self> {
        Self::isolate(vec![-&q, Q::one()], &q - Q::one(), q + Q::one())
    }
    pub fn interval(&self) -> &Interval {
        &self.interval
    }
    pub fn polynomial(&self) -> &[Q] {
        &self.chain[0]
    }
    pub fn refine(&mut self) -> Option<()> {
        let (a, b) = (self.interval.lo(), self.interval.hi());
        let m = (a + b) / Q::from_integer(2.into());
        self.interval = if eval(&self.chain[0], &m).is_zero() {
            Interval::point(m)
        } else if changes(&self.chain, a) > changes(&self.chain, &m) {
            Interval::new(a.clone(), m).ok()?
        } else {
            Interval::new(m, b.clone()).ok()?
        };
        Some(())
    }
    pub fn sign(&self) -> Option<Ordering> {
        if self.interval.lo().is_positive() {
            return Some(Ordering::Greater);
        }
        if self.interval.hi().is_negative() {
            return Some(Ordering::Less);
        }
        let z = Q::zero();
        if eval(&self.chain[0], &z).is_zero() {
            return Some(Ordering::Equal);
        }
        Some(
            if changes(&self.chain, self.interval.lo()) > changes(&self.chain, &z) {
                Ordering::Less
            } else {
                Ordering::Greater
            },
        )
    }
    pub fn neg(&self) -> Option<Self> {
        let p = self
            .polynomial()
            .iter()
            .enumerate()
            .map(|(i, c)| if i % 2 == 0 { c.clone() } else { -c })
            .collect();
        Self::locate(p, self.clone(), None, |a, _| Some(a.neg()))
    }
    pub fn reciprocal(&self) -> Option<Self> {
        if self.sign()? == Ordering::Equal {
            return None;
        }
        Self::locate(
            self.polynomial().iter().rev().cloned().collect(),
            self.clone(),
            None,
            |a, _| Interval::point(Q::one()).div(a).ok(),
        )
    }
    pub fn root(&self, k: usize) -> Option<Self> {
        if !(2..=MAX).contains(&k) || self.sign()? == Ordering::Less {
            return None;
        }
        if self.sign()? == Ordering::Equal {
            return Self::rational(Q::zero());
        }
        let n = (self.polynomial().len() - 1) * k;
        if n > MAX {
            return None;
        }
        let mut p = vec![Q::zero(); n + 1];
        for (i, c) in self.polynomial().iter().enumerate() {
            p[i * k] = c.clone()
        }
        Self::locate(p, self.clone(), None, |a, _| a.nth_root(k as u32, 128).ok())
    }
    pub fn add(&self, b: &Self) -> Option<Self> {
        self.combine(b, false)
    }
    pub fn sub(&self, b: &Self) -> Option<Self> {
        self.add(&b.neg()?)
    }
    pub fn mul(&self, b: &Self) -> Option<Self> {
        self.combine(b, true)
    }
    pub fn div(&self, b: &Self) -> Option<Self> {
        self.mul(&b.reciprocal()?)
    }
    pub fn compare(&self, b: &Self) -> Option<Ordering> {
        if self.interval.hi() < b.interval.lo() {
            return Some(Ordering::Less);
        }
        if self.interval.lo() > b.interval.hi() {
            return Some(Ordering::Greater);
        }
        self.sub(b)?.sign()
    }
    fn locate(
        p: P,
        mut a: Self,
        mut b: Option<Self>,
        op: impl Fn(&Interval, Option<&Interval>) -> Option<Interval>,
    ) -> Option<Self> {
        let chain = sturm(p)?;
        for i in 0..160 {
            if let Some(t) = op(&a.interval, b.as_ref().map(Self::interval)) {
                let pad = Q::new(1.into(), num_bigint::BigInt::one() << (i + 2));
                if let Some(x) = Self::from_chain(chain.clone(), t.lo() - &pad, t.hi() + pad) {
                    return Some(x);
                }
            }
            a.refine()?;
            if let Some(b) = &mut b {
                b.refine()?
            }
        }
        None
    }
    // Find a linear dependence of 1,z,... in Q[x,y]/(p(x),q(y)).
    // This produces an annihilating polynomial without assuming irreducibility.
    fn combine(&self, b: &Self, product: bool) -> Option<Self> {
        let (p, q) = (self.polynomial(), b.polynomial());
        let (m, n) = (p.len() - 1, q.len() - 1);
        let d = m * n;
        if d > MAX {
            return None;
        }
        let mut pivots: Vec<Option<(P, P)>> = vec![None; d];
        let mut power = vec![Q::zero(); d];
        power[0] = Q::one();
        for k in 0..=d {
            let mut v = power.clone();
            let mut c = vec![Q::zero(); d + 1];
            c[k] = Q::one();
            for j in 0..d {
                if v[j].is_zero() {
                    continue;
                }
                let f = v[j].clone();
                if let Some((row, rep)) = &pivots[j] {
                    for (x, y) in v.iter_mut().zip(row) {
                        *x -= &f * y
                    }
                    for (x, y) in c.iter_mut().zip(rep) {
                        *x -= &f * y
                    }
                } else {
                    pivots[j] = Some((
                        v.iter().map(|x| x / &f).collect(),
                        c.iter().map(|x| x / &f).collect(),
                    ));
                    break;
                }
                if !bounded(&v) || !bounded(&c) {
                    return None;
                }
            }
            if v.iter().all(Zero::is_zero) {
                return Self::locate(c, self.clone(), Some(b.clone()), |x, y| {
                    Some(if product { x.mul(y?) } else { x.add(y?) })
                });
            }
            let x = shift(&power, p, n, n);
            power = if product {
                shift(&x, q, 1, m)
            } else {
                x.into_iter()
                    .zip(shift(&power, q, 1, m))
                    .map(|(a, b)| a + b)
                    .collect()
            };
            if !bounded(&power) {
                return None;
            }
        }
        None
    }

    /// Evaluate a closed constant algebraic expression into an exact `Algebraic` number.
    /// Returns `None` on free variables, division by zero, negative radicands, or budget exhaustion.
    pub fn from_constant_expr(e: &crate::Expr) -> Option<Self> {
        use crate::Expr;
        use num_traits::ToPrimitive;
        match e {
            Expr::Num(q) => Self::rational(q.clone()),
            Expr::Var(_) => None,
            Expr::Neg(a) => Self::from_constant_expr(a)?.neg(),
            Expr::Add(a, b) => Self::from_constant_expr(a)?.add(&Self::from_constant_expr(b)?),
            Expr::Sub(a, b) => Self::from_constant_expr(a)?.sub(&Self::from_constant_expr(b)?),
            Expr::Mul(a, b) => Self::from_constant_expr(a)?.mul(&Self::from_constant_expr(b)?),
            Expr::Div(a, b) => Self::from_constant_expr(a)?.div(&Self::from_constant_expr(b)?),
            Expr::Call(name, args) => match (name.as_str(), args.as_slice()) {
                ("sqrt", [x]) => Self::from_constant_expr(x)?.root(2),
                ("square", [x]) => {
                    let a = Self::from_constant_expr(x)?;
                    a.mul(&a)
                }
                ("root", [x, Expr::Num(k)]) if k.is_integer() => {
                    let deg = k.to_integer().to_usize()?;
                    if !(2..=8).contains(&deg) {
                        return None;
                    }
                    Self::from_constant_expr(x)?.root(deg)
                }
                _ => None,
            },
            Expr::Pow(base, exp) => {
                let Expr::Num(r) = exp.as_ref() else {
                    return None;
                };
                let num = r.numer().to_i32()?;
                let den = r.denom().to_usize()?;
                if den == 0 || den > 8 || num.unsigned_abs() > 8 {
                    return None;
                }
                let b = Self::from_constant_expr(base)?;
                let rooted = if den == 1 { b } else { b.root(den)? };
                if num == 0 {
                    // Reject 0^0.
                    if rooted.sign()? == Ordering::Equal {
                        return None;
                    }
                    return Self::rational(Q::one());
                }
                let mut acc = Self::rational(Q::one())?;
                for _ in 0..num.unsigned_abs() {
                    acc = acc.mul(&rooted)?;
                }
                if num < 0 { acc.reciprocal() } else { Some(acc) }
            }
        }
    }
}
fn shift(v: &P, p: &[Q], stride: usize, groups: usize) -> P {
    let mut out = vec![Q::zero(); v.len()];
    let n = p.len() - 1;
    for g in 0..groups {
        let start = if stride == 1 { g * n } else { g };
        let t = &v[start + (n - 1) * stride] / &p[n];
        for (i, coeff) in p.iter().take(n).enumerate() {
            let j = start + i * stride;
            out[j] = -&t * coeff;
            if i > 0 {
                out[j] += &v[j - stride]
            }
        }
    }
    out
}
/// Count distinct roots. The endpoints must be outside the zero set.
pub struct Sturm(Vec<P>);
impl Sturm {
    pub fn new(p: Vec<Q>) -> Option<Self> {
        sturm(p).map(Self)
    }
    pub fn count(&self, a: &Q, b: &Q) -> Option<usize> {
        if a >= b
            || !bounded(&vec![a.clone(), b.clone()])
            || eval(&self.0[0], a).is_zero()
            || eval(&self.0[0], b).is_zero()
        {
            return None;
        }
        changes(&self.0, a).checked_sub(changes(&self.0, b))
    }
    pub fn radius(&self) -> Q {
        let p = &self.0[0];
        let lead = p[p.len() - 1].abs();
        Q::one() + p.iter().map(|x| x.abs() / &lead).max().unwrap_or_default()
    }
    pub fn total(&self) -> Option<usize> {
        let r = self.radius();
        self.count(&(-&r), &r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn q(n: i64) -> Q {
        Q::from_integer(n.into())
    }
    #[test]
    fn real_arithmetic() -> OptionResult {
        let test = || -> Option<()> {
            let a = Algebraic::rational(q(2))?.root(2)?;
            let b = Algebraic::rational(q(3))?.root(2)?;
            assert_eq!(a.compare(&b)?, Ordering::Less);
            assert_eq!(
                a.add(&b)?
                    .mul(&b.sub(&a)?)?
                    .compare(&Algebraic::rational(q(1))?)?,
                Ordering::Equal
            );
            assert_eq!(
                a.div(&a)?.compare(&Algebraic::rational(q(1))?)?,
                Ordering::Equal
            );
            assert!(a.sub(&a)?.reciprocal().is_none());
            let c = Algebraic::isolate(vec![q(-1), q(-1), q(0), q(1)], q(1), q(2))?;
            assert_eq!(
                c.mul(&c)?
                    .compare(&c.reciprocal()?.add(&Algebraic::rational(q(1))?)?)?,
                Ordering::Equal
            );
            Some(())
        };
        test().ok_or("arithmetic failed")
    }
    type OptionResult = Result<(), &'static str>;
    #[test]
    fn isolation_and_repeated_roots() -> OptionResult {
        assert!(Algebraic::isolate(vec![q(-1), q(0), q(1)], q(-2), q(2)).is_none());
        assert!(Algebraic::isolate(vec![q(-1), q(1)], q(1), q(2)).is_none());
        let mut x = Algebraic::isolate(vec![q(1), q(-2), q(1)], q(0), q(2)).ok_or("root")?;
        x.refine().ok_or("refine")?;
        assert_eq!(x.interval().lo(), &q(1));
        assert!(x.neg().ok_or("neg")?.root(2).is_none());
        Ok(())
    }
}
