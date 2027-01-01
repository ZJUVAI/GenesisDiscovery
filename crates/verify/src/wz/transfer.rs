//! Check mixed Taylor coefficients of a shifted WZ pair by univariate restriction.
//! See tools/v9/PAIR_TRANSFER.md for convergence and the boundary calculation.
use super::{Kernel, Pair, Q, q, small};
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const LIMIT: u8 = 8;
type Row = BTreeMap<Vec<u8>, Q>;

/// Tags 2p-1 and 2p denote H_p(m) and H_p(2m). The remaining
/// weight is the power of 1/m. Columns follow increasing powers of t.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Column {
    pub terms: Vec<(Vec<u8>, Q)>,
    pub multiple: Q,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Expansion {
    pub degree: u8,
    pub order: u8,
    pub alternating: bool,
    pub columns: Vec<Column>,
}

fn add(row: &mut Row, key: &[u8], tag: u8, val: Q) {
    if val.is_zero() {
        return;
    }
    let mut key = key.to_vec();
    if tag != 0 {
        key.push(tag);
        key.sort_unstable();
    }
    *row.entry(key).or_default() += val;
}

impl Pair {
    /// Set h=x and t=l² x². The shifted quadratic splits into
    /// linear factors with slopes 1+l and 1-l.
    fn line(&self, degree: u8, l: i64) -> Option<(Q, Row)> {
        let d = usize::from(degree);
        let (factorial, base, scale, eta, poly) = match self.kernel {
            Kernel::Factorial { n, k, linear } => {
                let [a, b, c, e] = self.coefficients.as_slice() else {
                    return None;
                };
                let s = q(i64::from(n)) / q(2);
                (
                    true,
                    if linear { 2 } else { 3 },
                    1,
                    k < 0,
                    [a * &s, -b * &s, (c + e * q(l * l)) * s],
                )
            }
            Kernel::Product { scale } => {
                let [a, b] = self.coefficients.as_slice() else {
                    return None;
                };
                (false, 2, i64::from(scale), false, [a.clone(), -b, q(0)])
            }
        };
        let mut left = vec![q(1)];
        let mut rows = vec![Row::from([(vec![], q(1))])];
        for i in 1..=d {
            let mut next = Row::new();
            let mut value = q(0);
            for j in 1..=i {
                let p = j as u32;
                let roots = (1 + l).pow(p) + (1 - l).pow(p);
                value += q(roots + base - 2) * &left[i - j];
                let correction = if j.is_multiple_of(2) {
                    2 * (scale * l * l).pow(p / 2)
                } else {
                    0
                };
                let (constant, single, double) = if factorial {
                    (roots + correction, -correction, 1)
                } else {
                    (correction, roots - correction, 0)
                };
                for (key, c) in &rows[i - j] {
                    add(&mut next, key, 0, q(constant) * c);
                    add(&mut next, key, 2 * j as u8 - 1, q(single) * c);
                    add(&mut next, key, 2 * j as u8, q(double) * c);
                }
            }
            for c in next.values_mut() {
                *c /= q(i as i64);
            }
            rows.push(next);
            left.push(value / q(i as i64));
        }
        let mut out = Row::new();
        for (scalar, row) in poly.iter().zip(rows.iter().rev()) {
            for (key, v) in row {
                add(&mut out, key, 0, scalar * v);
            }
        }
        let mut multiple = left.pop()?;
        if eta {
            multiple *= q(1) - q(1) / q(2).pow(i32::from(degree) + base as i32 - 1);
        }
        out.retain(|_, x| !x.is_zero());
        Some((multiple, out))
    }

    pub fn check_expansion(&self, g: &Expansion) -> Option<()> {
        if g.degree > LIMIT
            || self.multiplier != q(1)
            || g.columns.len() != usize::from(g.degree / 2) + 1
        {
            return None;
        }
        self.identity()?;
        let (base, negative) = match self.kernel {
            Kernel::Factorial { n, linear, .. } => (3 - u8::from(linear), n < 0),
            Kernel::Product { .. } => (2, false),
        };
        if g.order != base + g.degree || g.alternating != negative {
            return None;
        }
        for col in &g.columns {
            if col.terms.is_empty()
                || col.terms.len() > 512
                || !small(&col.multiple)
                || col.multiple.is_zero()
                || col.terms.windows(2).any(|w| w[0].0 >= w[1].0)
            {
                return None;
            }
            for (key, c) in &col.terms {
                if !small(c)
                    || c.is_zero()
                    || key.len() > usize::from(g.degree)
                    || !key.is_sorted()
                    || key.iter().any(|&a| a == 0 || a > 2 * g.degree)
                    || key.iter().map(|a| a.div_ceil(2)).sum::<u8>() > g.degree
                {
                    return None;
                }
            }
        }
        // Each side has degree at most floor(degree/2) in l².
        for l in 0..=i64::from(g.degree / 2) {
            let (expected, mut row) = self.line(g.degree, l)?;
            let mut actual = q(0);
            let mut scale = q(1);
            for col in &g.columns {
                actual += &scale * &col.multiple;
                for (key, c) in &col.terms {
                    add(&mut row, key, 0, -c * &scale);
                }
                scale *= q(l * l);
            }
            if actual != expected || row.values().any(|x| !x.is_zero()) {
                return None;
            }
        }
        Some(())
    }
}

/// A substitution h=a*x, t=b*x² in the two product boundaries.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Specialization {
    pub pair: Pair,
    pub a: Q,
    pub b: Q,
}

impl Specialization {
    pub fn check(&self, goal: &crate::harmonic::generator::Family) -> Option<()> {
        let Kernel::Product { scale } = self.pair.kernel else {
            return None;
        };
        if self.pair.multiplier != q(1) || !small(&self.a) || !small(&self.b) {
            return None;
        }
        self.pair.identity()?;
        let [c, d] = self.pair.coefficients.as_slice() else {
            return None;
        };
        // Compare polynomials of degree at most two at three points.
        // u=x/i. Cancel the denominator only for i<m.
        for u in [q(-1), q(0), q(1)] {
            let den = (q(1) - &self.a * &u).pow(2) - &self.b * &u * &u;
            let num = q(1) - q(scale.into()) * &self.b * &u * &u;
            if den != q(1) - &u
                || num != &den * (q(1) + q(goal.slope.into()) * &u)
                || c - d * &self.a * &u != q(goal.constant.into()) + q(goal.linear.into()) * u
            {
                return None;
            }
        }
        Some(())
    }
}

/// Each term includes a complete expansion and the selected column index.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Combination {
    pub parts: Vec<(Pair, Expansion, u8, Q)>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Target {
    pub order: u8,
    pub alternating: bool,
    pub terms: Vec<(Vec<u8>, Q)>,
}

impl Combination {
    /// The target sum is normalized to one copy of zeta(order).
    pub fn check(&self, target: &Target) -> Option<()> {
        if self.parts.is_empty() || self.parts.len() > 16 || target.terms.is_empty() {
            return None;
        }
        let mut total = q(0);
        let mut row = Row::new();
        for (pair, g, i, c) in &self.parts {
            if !small(c)
                || c.is_zero()
                || target.order != g.order
                || target.alternating != g.alternating
            {
                return None;
            }
            pair.check_expansion(g)?;
            let col = g.columns.get(usize::from(*i))?;
            total += c * &col.multiple;
            for (key, value) in &col.terms {
                add(&mut row, key, 0, c * value);
            }
        }
        row.retain(|_, c| !c.is_zero());
        (total == q(1) && row.into_iter().eq(target.terms.iter().cloned())).then_some(())
    }
}
