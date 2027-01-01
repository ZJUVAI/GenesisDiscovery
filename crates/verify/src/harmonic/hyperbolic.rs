//! Real dilogarithm identities at rational arguments. See tools/v9/HARMONIC.md.
use super::{Q, Sum, q, small};
use num_traits::{ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Term {
    PiSquared,
    LogProduct(u32, u32),
    Dilog(Q),
}
pub type Row = BTreeMap<Term, Q>;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Rule {
    Reflection(Q),
    Landen(Q),
    Duplicate(Q),
}

pub(super) fn argument(x: &Q) -> bool {
    small(x) && x > &q(0) && x < &q(1) && x.denom() <= &64.into()
}

// Factor positive rational logarithm arguments into prime logarithms.
pub(super) fn logs(x: Q) -> Option<Vec<(u32, i64)>> {
    let mut out = vec![];
    for (v, sign) in [(x.numer(), 1), (x.denom(), -1)] {
        let mut k = v.to_u32()?;
        if !(1..=128).contains(&k) {
            return None;
        }
        let limit = k;
        for p in 2..=limit {
            let mut count = 0;
            while k % p == 0 {
                k /= p;
                count += sign;
            }
            if count != 0 {
                out.push((p, count));
            }
        }
    }
    Some(out)
}

fn product(row: &mut Row, x: Q, y: Q, c: Q) -> Option<()> {
    let right = logs(y)?;
    for (p, i) in logs(x)? {
        for &(r, j) in &right {
            *row.entry(Term::LogProduct(p.min(r), p.max(r))).or_default() += q(i * j) * &c;
        }
    }
    Some(())
}

impl Rule {
    pub fn terms(&self) -> Option<Row> {
        let mut row = Row::new();
        let x = match self {
            Self::Reflection(x) | Self::Landen(x) | Self::Duplicate(x) => x,
        };
        if !argument(x) {
            return None;
        }
        row.insert(Term::Dilog(x.clone()), q(1));
        let y = q(1) - x;
        match self {
            Self::Reflection(_) => {
                *row.entry(Term::Dilog(y.clone())).or_default() += q(1);
                row.insert(Term::PiSquared, -q(1) / q(6));
                product(&mut row, x.clone(), y, q(1))?;
            }
            Self::Landen(_) => {
                if x > &y {
                    return None;
                }
                row.insert(Term::Dilog(-x / &y), q(1));
                product(&mut row, y.clone(), y, q(1) / q(2))?;
            }
            Self::Duplicate(_) => {
                row.insert(Term::Dilog(-x), q(1));
                row.insert(Term::Dilog(x * x), -q(1) / q(2));
            }
        }
        Some(row)
    }
}

/// Expand the left side minus the target. Zero multiples are useful
/// to discovery when constructing a basis. Proof::check excludes them.
pub fn terms(s: &Sum, u: &Q) -> Option<Row> {
    if !argument(u)
        || !s.inverse
        || s.power != 1
        || s.target != "pi2"
        || !s.weights[3].is_zero()
        || s.z <= -q(1)
        || q(4) * u * &s.z != -(q(1) - u).pow(2)
    {
        return None;
    }
    let a = &s.weights[2] / q(2);
    let b = &s.weights[1] + &a;
    let c = &s.weights[0] + &b;
    let r = (q(1) - u) / (q(1) + u);
    let mut row = Row::new();
    row.insert(Term::PiSquared, -&r * (q(3) * &a + &b) / q(6) - &s.multiple);
    row.insert(Term::Dilog(u.clone()), q(2) * &r * &a);
    row.insert(Term::Dilog(-u), -q(2) * &r * (&a + &b));
    product(&mut row, u.clone(), u.clone(), (&r * &b - c) / q(2))?;
    product(&mut row, u.clone(), q(1) - u, q(2) * &r * &a)?;
    product(&mut row, u.clone(), q(1) + u, -q(2) * r * (a + b))?;
    Some(row)
}

pub(super) fn check(s: &Sum, u: &Q, steps: &[(Rule, Q)]) -> Option<()> {
    if steps.len() > 48 {
        return None;
    }
    let mut row = terms(s, u)?;
    for (rule, scale) in steps {
        if !small(scale) || scale.is_zero() {
            return None;
        }
        for (term, v) in rule.terms()? {
            *row.entry(term).or_default() -= v * scale;
        }
    }
    row.values().all(Zero::is_zero).then_some(())
}
