//! Exact identities for a periodic tail in a formal logarithmic derivative.
//! The goal gives coefficients of G'/G, with G(0)=1.
use crate::UniPoly as P;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goal {
    pub prefix: Vec<Q>,
    pub period: Vec<Q>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ode {
    pub numerator: P,
    pub denominator: P,
}

impl Ode {
    pub fn check(&self, g: &Goal) -> Option<()> {
        let a = &self.numerator.coeffs;
        let b = &self.denominator.coeffs;
        if g.prefix.len() > 12
            || g.period.is_empty()
            || g.period.len() > 12
            || a.len() > 13
            || b.len() > 13
            || !b.first()?.is_one()
            || a.last().is_some_and(Zero::is_zero)
            || b.last()?.is_zero()
            || a.iter()
                .chain(b)
                .chain(&g.prefix)
                .chain(&g.period)
                .any(|c| c.numer().bits().max(c.denom().bits()) > 256)
        {
            return None;
        }
        // Beyond both finite prefixes, convolution with a polynomial is
        // periodic. Compare all transient coefficients and one full period.
        let start = a.len().max(g.prefix.len() + b.len() - 1);
        let term = |k: usize| {
            g.prefix
                .get(k)
                .unwrap_or_else(|| &g.period[(k - g.prefix.len()) % g.period.len()])
        };
        for k in 0..start + g.period.len() {
            let sum: Q = b
                .iter()
                .take(k + 1)
                .enumerate()
                .map(|(j, v)| v * term(k - j))
                .sum();
            if a.get(k).cloned().unwrap_or_default() != sum {
                return None;
            }
        }
        Some(())
    }
}

use num_bigint::BigInt as Z;

// Check n! [x^n] G(T(x)), where T = x exp(T). The target is
// the finite coefficient sum from formal series reversion.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Counts {
    pub law: Ode,
    pub values: Vec<Z>,
    pub pole: Q,
}

impl Counts {
    pub fn check(&self, (g, indices): &(Goal, Vec<usize>)) -> Option<()> {
        self.law.check(g)?;
        let p = &self.law.numerator;
        let q = &self.law.denominator;
        let max = *indices.iter().max()?;
        if max > 4096
            || indices.len() > 16
            || self.values.len() != indices.len()
            || !q.eval_i64(1).is_zero()
            || p.eval_i64(1).is_zero()
            || self.pole.numer().bits().max(self.pole.denom().bits()) > 512
        {
            return None;
        }
        let deriv: Q = q
            .coeffs
            .iter()
            .enumerate()
            .map(|(k, v)| v * Z::from(k))
            .sum();
        if deriv.is_zero() || &self.pole * deriv != -p.eval_i64(1) {
            return None;
        }
        let double = |a: &P| {
            a.coeffs
                .iter()
                .map(|v| {
                    let c = v * Z::from(2);
                    (c.is_integer() && c.numer().bits() <= 16).then(|| c.to_integer())
                })
                .collect::<Option<Vec<Z>>>()
        };
        let a = double(p)?;
        let b = double(q)?;
        // First compute the derivatives of G at zero, independent of n.
        let mut terms = vec![Z::one()];
        for k in 0..max {
            let mut x = Z::zero();
            let mut factor = Z::one();
            for j in 0..=k.min(p.degree().max(q.degree())) {
                if let Some(v) = a.get(j) {
                    x += &terms[k - j] * (&factor * v);
                }
                if j > 0
                    && let Some(v) = b.get(j)
                {
                    x -= &terms[k - j + 1] * (&factor * v);
                }
                factor *= k - j;
            }
            if x.bit(0) {
                return None;
            }
            terms.push(x / 2);
        }
        for (&n, answer) in indices.iter().zip(&self.values) {
            if n == 0 {
                if !answer.is_one() {
                    return None;
                }
                continue;
            }
            // Sum binom(n-1,k-1) n^(n-k) G^(k)(0) by Horner's rule.
            let mut value = Z::zero();
            let mut choose = Z::one();
            for (k, c) in terms.iter().enumerate().take(n + 1).skip(1) {
                value = value * n + &choose * c;
                choose = choose * (n - k) / k;
            }
            if value != *answer {
                return None;
            }
        }
        Some(())
    }
}
