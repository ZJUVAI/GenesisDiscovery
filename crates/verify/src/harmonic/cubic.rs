//! Symbolic replay of homogeneous harmonic corrections. See tools/v9/WZ.md.
use super::{Q, Sum, q};
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Atom order*i+p-1 denotes the order-p harmonic sum at n,k,u-1,v-1.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Term {
    pub atoms: Vec<u8>,
    /// Exponent of v/u. Zero selects the first member of the pair.
    pub pole: u8,
    pub coefficient: i32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Witness {
    pub denominator: i32,
    pub terms: Vec<Term>,
    /// Coefficient of zeta(order+2) in the first boundary, before division.
    pub split: i32,
}

// Factors m, k+1, u, u+1, v, v+1. Keep harmonic atoms formal.
type Powers = [i8; 6];
type Key = (Vec<u8>, Powers);
type Expression = BTreeMap<Key, i128>;
const M: usize = 0;
const K: usize = 1;
const U: usize = 2;
const V: usize = 4;

impl Term {
    fn degree(&self, order: u8) -> Option<i8> {
        if self.atoms.len() > usize::from(order)
            || self.atoms.iter().any(|&a| a >= 4 * order)
            || self.pole > order + 1
            || self.coefficient == 0
        {
            return None;
        }
        let d = order as i8 - self.atoms.iter().map(|a| (a % order + 1) as i8).sum::<i8>();
        (d >= i8::from(self.pole > 0) && self.pole as i8 <= d + 1).then_some(d)
    }

    fn shifted(&self, shift: usize, d: i8, order: u8) -> Expression {
        let step = usize::from(shift != 0);
        let mut p = [0; 6];
        p[V + step] = self.pole as i8 - d;
        p[U + usize::from(shift == 2)] = -(self.pole as i8);
        let mut out = Expression::from([((vec![], p), i128::from(self.coefficient))]);
        for &atom in &self.atoms {
            let increments: &[usize] = match (shift, atom / order) {
                (1, 0) => &[M],
                (2, 1) => &[K],
                (1, 2) => &[U, U + 1],
                (2, 2) => &[U],
                (1 | 2, 3) => &[V],
                _ => &[],
            };
            let mut next = Expression::new();
            for ((mut h, p), c) in out {
                for &index in increments {
                    let mut t = p;
                    t[index] -= (atom % order + 1) as i8;
                    *next.entry((h.clone(), t)).or_default() += c;
                }
                h.push(atom);
                *next.entry((h, p)).or_default() += c;
            }
            out = next;
        }
        out
    }

    fn residual(&self, out: &mut Expression, d: i8, order: u8) {
        // Twice (N Y_down - Y - K (R Y + Q)_across + R Y + Q).
        for step in 0..3 {
            if step == 1 && self.pole != 0 {
                continue;
            }
            for ((mut h, mut p), c) in self.shifted(step, d, order) {
                h.sort_unstable();
                if step == 1 {
                    p[M] += 2;
                    p[V] += 1;
                    p[U] -= 1;
                    p[U + 1] -= 1;
                    p[V + 1] -= 1;
                    *out.entry((h, p)).or_default() += 2 * c;
                    continue;
                }
                if step == 2 {
                    p[K] += 1;
                    p[V] += 1;
                    p[U] -= 1;
                    p[V + 1] -= 1;
                }
                if self.pole == 0 {
                    *out.entry((h.clone(), p)).or_default() += if step == 0 { -c } else { c };
                    p[M] += 1;
                    p[U + usize::from(step == 2)] -= 1;
                    *out.entry((h, p)).or_default() += c;
                } else {
                    *out.entry((h, p)).or_default() += 2 * c;
                }
            }
        }
    }

    // On either axis all rational factors become powers of one index.
    // Homogeneity fixes its exponent. Scale by order! or by 2^(order+1) to clear denominators.
    fn boundary(&self, order: u8, left: bool, out: &mut BTreeMap<Vec<u8>, i128>) {
        if left && self.pole != 0 {
            return;
        }
        let scale = if left {
            (1..=i128::from(order)).product()
        } else if self.pole == 0 {
            3i128 << order
        } else {
            1i128 << (order + 2 - self.pole)
        };
        let mut terms = BTreeMap::from([(vec![], scale * i128::from(self.coefficient))]);
        for &a in &self.atoms {
            let (i, p) = (a / order, a % order + 1);
            if (left && i == 0) || (!left && i == 1) {
                return;
            }
            let mut next = BTreeMap::new();
            for (mut h, c) in terms {
                if left && i == 2 {
                    *next.entry(h.clone()).or_default() += c;
                }
                if !left {
                    *next.entry(h.clone()).or_default() -= if i == 2 { c / (1 << p) } else { c };
                }
                h.push(if !left && i == 2 { p + order } else { p });
                *next.entry(h).or_default() += c;
            }
            terms = next;
        }
        for (mut h, c) in terms {
            h.sort_unstable();
            *out.entry(h).or_default() += c;
        }
    }
}

// Clear all denominators. Expand the linear factors in the variables m,k.
// At most 1024 terms, 243 shifts per step and 32 linear factors per product.
// Each factor has coefficient norm at most 4. The sum fits in i128.
fn zero(expr: Expression) -> Option<()> {
    let mut den = [0; 6];
    for (_, p) in expr.keys() {
        for i in 0..6 {
            den[i] = den[i].max(-p[i]);
        }
    }
    // Sorted harmonic monomials are independent. Reuse the same two
    // triangles for every group. Descending degree permits in-place shifts.
    let mut total = [[0i128; 33]; 33];
    let mut poly = [[0i128; 33]; 33];
    let mut current = vec![];
    for ((h, p), c) in expr {
        if c == 0 {
            continue;
        }
        if h != current {
            if total.iter().flatten().any(|&x| x != 0) {
                return None;
            }
            current = h;
        }
        let powers: [i8; 6] = std::array::from_fn(|i| den[i] + p[i]);
        if powers.iter().sum::<i8>() > 32 {
            return None;
        }
        let mut degree = 0;
        poly[0][0] = c;
        for (power, [a, b, d]) in powers.into_iter().zip([
            [1, 0, 0],
            [0, 1, 1],
            [2, 1, 0],
            [2, 1, 1],
            [1, 1, 0],
            [1, 1, 1],
        ]) {
            for _ in 0..power {
                for i in (0..=degree).rev() {
                    for j in (0..=degree - i).rev() {
                        let v = poly[i][j];
                        if v != 0 {
                            poly[i + 1][j] += a * v;
                            poly[i][j + 1] += b * v;
                            poly[i][j] = d * v;
                        }
                    }
                }
                degree += 1;
            }
        }
        for i in 0..=degree {
            for j in 0..=degree - i {
                total[i][j] += poly[i][j];
                poly[i][j] = 0;
            }
        }
    }
    total.iter().flatten().all(Zero::is_zero).then_some(())
}

#[cfg(test)]
fn sparse_reference(expr: Expression) -> Option<()> {
    let mut den = [0; 6];
    for (_, p) in expr.keys() {
        for i in 0..6 {
            den[i] = den[i].max(-p[i]);
        }
    }
    let mut total = BTreeMap::new();
    for ((h, p), c) in expr {
        if c == 0 {
            continue;
        }
        let powers: [i8; 6] = std::array::from_fn(|i| den[i] + p[i]);
        if powers.iter().sum::<i8>() > 32 {
            return None;
        }
        let mut poly = BTreeMap::from([((0u8, 0u8), c)]);
        for (power, [a, b, d]) in powers.into_iter().zip([
            [1, 0, 0],
            [0, 1, 1],
            [2, 1, 0],
            [2, 1, 1],
            [1, 1, 0],
            [1, 1, 1],
        ]) {
            for _ in 0..power {
                let mut next = BTreeMap::new();
                for ((i, j), v) in poly {
                    if a != 0 {
                        *next.entry((i + 1, j)).or_default() += a * v;
                    }
                    if b != 0 {
                        *next.entry((i, j + 1)).or_default() += b * v;
                    }
                    if d != 0 {
                        *next.entry((i, j)).or_default() += d * v;
                    }
                }
                poly = next;
            }
        }
        for (powers, v) in poly {
            *total.entry((h.clone(), powers)).or_insert(0i128) += v;
        }
    }
    total.values().all(Zero::is_zero).then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn dense_agrees_with_sparse_at_each_degree() {
        for degree in 0..=30 {
            // u=m+v and v+1=m+(k+1), multiplied by a common polynomial.
            let mut expr = Expression::new();
            for (h, diffs) in [(vec![], [U, M, V]), (vec![0, 3], [V + 1, M, K])] {
                for (i, f) in diffs.into_iter().enumerate() {
                    let mut p = [0; 6];
                    p[U + 1] = degree;
                    p[f] += 1;
                    expr.insert((h.clone(), p), if i == 0 { 1 } else { -1 });
                }
            }
            assert_eq!(zero(expr.clone()), Some(()));
            assert_eq!(zero(expr.clone()), sparse_reference(expr.clone()));
            expr.insert((vec![1], [0; 6]), 1);
            assert_eq!(zero(expr.clone()), sparse_reference(expr));
        }
    }
}

/// The series has denominator binom(2m,m)*m^(2+order-weight).
/// Tags 1..order refer to H_p(m), the next order tags to H_p(2m).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Identity {
    pub order: u8,
    pub weights: Vec<(Vec<u8>, Q)>,
    pub multiple: Q,
}

impl Witness {
    pub fn replay(&self, goal: &Identity) -> Option<()> {
        (self.identity(goal.order)? == *goal).then_some(())
    }

    pub fn identity(&self, order: u8) -> Option<Identity> {
        if !(1..=5).contains(&order) || self.denominator <= 0 || self.terms.len() > 1024 {
            return None;
        }
        let mut expr = Expression::new();
        let mut left = BTreeMap::new();
        let mut right = BTreeMap::new();
        for term in &self.terms {
            let d = term.degree(order)?;
            term.boundary(order, true, &mut left);
            term.boundary(order, false, &mut right);
            term.residual(&mut expr, d, order);
        }
        let den = i64::from(self.denominator);
        let path = (0..=order)
            .map(|j| (if j % 2 == 0 { 1 } else { -1 }) * if j == order { 2 } else { 1 })
            .collect::<Vec<i32>>();
        super::path::check(&path, &(order + 2))?;
        let factorial = (1..=i64::from(order)).product::<i64>();
        for d in 1..=order {
            let scale = i128::from(factorial) / (1..=i128::from(d)).product::<i128>();
            for (h, v) in super::path::elementary(d) {
                *left.entry(h).or_default() -=
                    i128::from(self.split) * i128::from(path[d as usize]) * scale * v;
            }
        }
        let constant = i64::try_from(left.remove(&vec![]).unwrap_or_default()).ok()?;
        if left.values().any(|&c| c != 0) {
            return None;
        }
        let unit = 1i64 << (order + 1);
        let multiple = (q(constant) * q(unit - 1) / q(unit * factorial)
            + q(i64::from(self.split)) / q(unit))
            / q(den);
        let weights = right
            .into_iter()
            .filter(|(_, v)| *v != 0)
            .map(|(h, v)| Some((h, q(i64::try_from(v).ok()?) / q(unit * den))))
            .collect::<Option<Vec<_>>>()?;
        if weights.is_empty() || multiple.is_zero() {
            return None;
        }
        zero(expr)?;
        Some(Identity {
            order,
            weights,
            multiple,
        })
    }

    pub(super) fn check(&self, s: &Sum) -> Option<()> {
        if !s.inverse
            || s.power != 4
            || s.z != q(1) / q(4)
            || s.target != "zeta5"
            || !s.weights[3].is_zero()
            || self.terms.len() > 128
        {
            return None;
        }
        let weights = [vec![], vec![1], vec![4]]
            .into_iter()
            .zip(s.weights.iter().cloned())
            .filter(|(_, x)| !x.is_zero())
            .collect();
        self.replay(&Identity {
            order: 3,
            weights,
            multiple: s.multiple.clone(),
        })
    }
}
