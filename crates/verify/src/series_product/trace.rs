//! Exclude a rational quotient of positive powers of two quadratic numbers.
//! The argument uses traces of powers and exact reduced denominators.
use super::{Q, small};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

pub type Goal = (Q, [[Q; 2]; 2]);

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub rule: [Q; 2],
    pub traces: [Q; 2],
    pub factor: BigInt,
    pub side: usize,
}

fn validate((d, bases): &Goal, traces: &[Q; 2], rule: &[Q; 2]) -> Option<()> {
    if !small(d) || !d.is_positive() || !bases.iter().flatten().chain(traces).chain(rule).all(small)
    {
        return None;
    }
    let root = Q::new(d.numer().sqrt(), d.denom().sqrt());
    if root.pow(2) == *d {
        return None;
    }
    // T_n=x^n+x^(-n). In T_1*T_n the outer coefficients are
    // one and the inner ones cancel with the second fitted term.
    let [a, b] = rule;
    if !a.is_one() || !(a + b).is_zero() {
        return None;
    }
    for ([u, v], trace) in bases.iter().zip(traces) {
        let r = u.pow(2);
        let s = d * v.pow(2);
        if r == s || trace * (&r - &s) != Q::from_integer(2.into()) * (r + s) {
            return None;
        }
    }
    Some(())
}

impl Proof {
    pub fn check(&self, goal: &Goal) -> Option<()> {
        if self.side >= 2 || self.factor <= BigInt::one() || self.factor.bits() > 512 {
            return None;
        }
        validate(goal, &self.traces, &self.rule)?;
        // A monic integral polynomial of degree n applied to a reduced
        // p/q has denominator q^n. A coprime factor precludes equality.
        let lhs = self.traces[self.side].denom();
        let rhs = self.traces[1 - self.side].denom();
        if !(lhs % &self.factor).is_zero()
            || Q::new(self.factor.clone(), rhs.clone()).numer() != &self.factor
        {
            return None;
        }
        Some(())
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Decision {
    Match([u16; 2]),
    Direction,
    Factor(Proof),
    Incompatible {
        rule: [Q; 2],
        traces: [Q; 2],
    },
    Forced {
        rule: [Q; 2],
        traces: [Q; 2],
        powers: [u16; 2],
    },
}

// Work up to rational scale in the integral basis 1, sqrt(num(d)*den(d)).
fn power(d: &Q, [a, b]: &[Q; 2], mut n: u16) -> Option<[BigInt; 2]> {
    if !(1..=1024).contains(&n) {
        return None;
    }
    let rad = d.numer() * d.denom();
    let mul = |[x, y]: &[BigInt; 2], [s, t]: &[BigInt; 2]| [x * s + y * t * &rad, x * t + y * s];
    let mut base = [a.numer() * b.denom() * d.denom(), b.numer() * a.denom()];
    let mut out = [BigInt::one(), BigInt::zero()];
    while n != 0 {
        if n % 2 == 1 {
            out = mul(&out, &base);
        }
        n /= 2;
        if n != 0 {
            base = mul(&base, &base);
        }
    }
    Some(out)
}

fn proportional((d, [x, y]): &Goal, [m, n]: [u16; 2]) -> Option<bool> {
    let [a, b] = power(d, x, m)?;
    let [c, e] = power(d, y, n)?;
    Some(a * e == b * c)
}

// For A>B>1, A^m=B^n forces n>m and B divides A. Replace A
// by A/B and n by n-m. The bit length decreases on each division.
pub(super) fn incompatible(mut a: BigInt, mut b: BigInt) -> bool {
    while a != b {
        if a < b {
            std::mem::swap(&mut a, &mut b);
        }
        if b.is_one() || (&a % &b) != BigInt::zero() {
            return true;
        }
        a /= &b;
    }
    false
}

impl Decision {
    pub fn check(&self, g: &Goal) -> Option<()> {
        let (d, bases) = g;
        if !small(d)
            || !d.is_positive()
            || !bases.iter().flatten().all(small)
            || bases.iter().any(|[a, b]| a.is_zero() && b.is_zero())
        {
            return None;
        }
        let root = Q::new(d.numer().sqrt(), d.denom().sqrt());
        if root.pow(2) == *d {
            return None;
        }
        match self {
            Self::Match(p) => proportional(g, *p)?.then_some(()),
            Self::Direction => {
                // The sign of |X|²-|X'|² is the sign of a*b.
                let [x, y] = bases.each_ref().map(|[a, b]| a.signum() * b.signum());
                (x != y).then_some(())
            }
            Self::Factor(w) => w.check(g),
            Self::Incompatible { rule, traces } => {
                validate(g, traces, rule)?;
                incompatible(traces[0].denom().clone(), traces[1].denom().clone()).then_some(())
            }
            Self::Forced {
                rule,
                traces,
                powers: [m, n],
            } => {
                validate(g, traces, rule)?;
                let [a, b] = traces.each_ref().map(|x| x.denom());
                if a.is_one()
                    || b.is_one()
                    || !(1..=512).contains(m)
                    || !(1..=512).contains(n)
                    || a.pow(u32::from(*m)) != b.pow(u32::from(*n))
                {
                    return None;
                }
                // The ratio m:n is forced. Even powers remove any sign ambiguity.
                (!proportional(g, [2 * m, 2 * n])?).then_some(())
            }
        }
    }
}
