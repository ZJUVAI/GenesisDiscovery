//! Infer a polynomial from its value at (1,1) and projective pairs
//! (f(p,q), f(p+1,q+1)). Neither zero requires division.
pub mod composition;
pub mod grid;
pub mod interpolate;
pub mod matching;
pub mod simplex;
use algebra::rational_nullspace_basis;
use num_rational::BigRational as Q;
use num_traits::Zero;

fn basis(x: u8, y: u8) -> Vec<Q> {
    (0..=5)
        .flat_map(|d| {
            (0..=d).map(move |i| {
                Q::from_integer((u64::from(x).pow(i) * u64::from(y).pow(d - i)).into())
            })
        })
        .collect()
}

pub struct Fit {
    anchor: Q,
    rows: Vec<Vec<Q>>,
    next: usize,
}
impl Fit {
    pub fn new(anchor: Q) -> Option<Self> {
        if anchor.is_zero() {
            return None;
        }
        Some(Self {
            anchor,
            rows: vec![],
            next: 1,
        })
    }
    /// Prefer the first pair whose two evaluations are independent
    /// on the surviving coefficient space. If no such pair remains,
    /// keep the original order and let the next observation decide.
    pub fn select(&self, points: &[[u8; 2]]) -> Option<[u8; 2]> {
        let fallback = points.first().copied()?;
        if self.next > 5 {
            return Some(fallback);
        }
        let n = (self.next + 1) * (self.next + 2) / 2;
        let rows = self.rows.iter().map(|r| r[..n].to_vec()).collect();
        let space = rational_nullspace_basis(rows, n)?;
        for &[x, y] in points {
            if x >= 6 || y >= 6 {
                return None;
            }
            let a = basis(x + 1, y + 1);
            let b = basis(x + 2, y + 2);
            let dot = |v: &[Q], p: &[Q]| v.iter().zip(p).map(|(t, u)| t * u).sum::<Q>();
            let mut first: Option<(Q, Q)> = None;
            for v in &space {
                let (u, w) = (dot(v, &a), dot(v, &b));
                if let Some((l, r)) = &first {
                    if l * &w != r * &u {
                        return Some([x, y]);
                    }
                } else if !u.is_zero() || !w.is_zero() {
                    first = Some((u, w));
                }
            }
        }
        Some(fallback)
    }
    pub fn observe(&mut self, [x, y]: [u8; 2], [a, b]: [Q; 2]) -> Option<Vec<Vec<Q>>> {
        if x >= 6 || y >= 6 || self.rows.len() >= 36 {
            return None;
        }
        let before = basis(x + 1, y + 1);
        let after = basis(x + 2, y + 2);
        self.rows.push(
            before
                .into_iter()
                .zip(after)
                .map(|(u, v)| &a * v - &b * u)
                .collect(),
        );
        let mut out = Vec::new();
        while self.next <= 5 {
            let n = (self.next + 1) * (self.next + 2) / 2;
            if self.rows.len() + 1 < n {
                break;
            }
            let mat = self.rows.iter().map(|r| r[..n].to_vec()).collect();
            let space = rational_nullspace_basis(mat, n)?;
            if space.len() > 1 {
                break;
            }
            self.next += 1;
            if let [v] = space.as_slice() {
                let sum = v.iter().sum::<Q>();
                if !sum.is_zero() {
                    out.push(v.iter().map(|c| c * &self.anchor / &sum).collect());
                }
            }
        }
        Some(out)
    }
}

use verify::relative::{Goal, Point, Twin};

pub fn twin(seed: &[Q], c: Q) -> Option<Twin> {
    let degree = match seed.len() {
        1 => 0,
        3 => 1,
        6 => 2,
        10 => 3,
        _ => return None,
    };
    let mut coeffs = vec![Q::zero(); (degree + 3) * (degree + 4) / 2];
    for d in 0..=degree {
        for i in 0..=d {
            let k = d * (d + 1) / 2 + i;
            let j = (d + 2) * (d + 3) / 2 + i;
            coeffs[k] += &seed[k];
            let a = &seed[k] * &c;
            coeffs[j] += &a;
            coeffs[j + 1] -= &a + &a;
            coeffs[j + 2] += a;
        }
    }
    let proof = Twin {
        coeffs,
        multiplier: c,
    };
    proof.check(seed)?;
    Some(proof)
}

/// Work directly in the space of polynomials compatible with the
/// measurements. Eliminate one basis vector for each new constraint.
pub struct Design {
    space: Vec<Vec<Q>>,
    goal: Goal,
}

fn dots(space: &[Vec<Q>], x: u8, y: u8) -> Vec<Q> {
    let b = basis(x, y);
    space
        .iter()
        .map(|v| v.iter().zip(&b).map(|(a, b)| a * b).sum())
        .collect()
}

impl Design {
    pub fn new(degree: u8, anchor: Q) -> Option<Self> {
        if !(1..=5).contains(&degree) || anchor.is_zero() {
            return None;
        }
        let n = usize::from((degree + 1) * (degree + 2) / 2);
        let space = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| Q::from_integer(u8::from(i == j).into()))
                    .collect()
            })
            .collect();
        Some(Self {
            space,
            goal: Goal {
                degree,
                anchor,
                samples: vec![],
            },
        })
    }
    pub fn choose(&self, diagonal_only: bool) -> Option<Point> {
        let n = 2 * self.goal.degree;
        let points = [1, 0]
            .into_iter()
            .take(if diagonal_only { 1 } else { 2 })
            .flat_map(|s| (1..=n).flat_map(move |x| (1..=n).map(move |y| [x, y, s])));
        self.choose_in(points)
    }
    /// A dependent pair stays dependent on every smaller solution space.
    /// Pass the same mutable iterator after each successful update.
    pub fn choose_in(&self, mut points: impl Iterator<Item = Point>) -> Option<Point> {
        if self.space.len() <= 1 {
            return None;
        }
        let n = 2 * self.goal.degree;
        points.find(|&[x, y, s]| {
            if !(1..=n).contains(&x) || !(1..=n).contains(&y) || s > 1 {
                return false;
            }
            let a = dots(&self.space, x, y);
            let Some(i) = a.iter().position(|v| !v.is_zero()) else {
                return false;
            };
            let b = dots(&self.space, x + 1, y + s);
            a.iter().zip(&b).any(|(u, v)| u * &b[i] != v * &a[i])
        })
    }
    fn eliminate(&mut self, values: Vec<Q>) -> Option<()> {
        let k = values.iter().position(|v| !v.is_zero())?;
        let v = self.space.remove(k);
        for (i, row) in self.space.iter_mut().enumerate() {
            let c = &values[i + usize::from(i >= k)] / &values[k];
            if !c.is_zero() {
                for (t, w) in row.iter_mut().zip(&v) {
                    *t -= &c * w;
                }
            }
        }
        (!self.space.is_empty()).then_some(())
    }
    pub fn update(&mut self, point: Point, values: [Q; 2]) -> Option<()> {
        let [x, y, s] = point;
        let n = 2 * self.goal.degree;
        if !(1..=n).contains(&x) || !(1..=n).contains(&y) || s > 1 {
            return None;
        }
        let a = dots(&self.space, x, y);
        let [u, v] = &values;
        if u.is_zero() && v.is_zero() {
            self.eliminate(a)?;
            self.eliminate(dots(&self.space, x + 1, y + s))?;
        } else {
            let b = dots(&self.space, x + 1, y + s);
            self.eliminate(a.iter().zip(b).map(|(x, y)| v * x - u * y).collect())?;
        }
        self.goal.samples.push((point, values));
        Some(())
    }
    pub fn answer(&self) -> Option<Vec<Q>> {
        let [v] = self.space.as_slice() else {
            return None;
        };
        let denom = v.iter().sum::<Q>();
        if denom.is_zero() {
            return None;
        }
        let c: Vec<_> = v.iter().map(|x| x * &self.goal.anchor / &denom).collect();
        verify::relative::unique(&c, &self.goal)?;
        Some(c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::sampling::Order;
    fn q(x: i64) -> Q {
        Q::from_integer(x.into())
    }
    #[test]
    fn distinguish_scale_and_invariants() -> crate::Result<()> {
        assert!(Fit::new(q(0)).is_none());
        let mut fit = Fit::new(q(-1)).ok_or("no anchor")?;
        let mut hits = vec![];
        let mut invariant = Fit::new(q(1)).ok_or("no anchor")?;
        for pt in Order::Lines.points() {
            let a = i64::from(pt[0]) + 2 * i64::from(pt[1]) - 1;
            hits.extend(fit.observe(pt, [q(a), q(a + 3)]).ok_or("missing row")?);
            // All polynomials of q-p alone have the same diagonal ratios.
            assert!(
                invariant
                    .observe(pt, [q(1), q(1)])
                    .ok_or("missing row")?
                    .is_empty()
            );
            if !hits.is_empty() {
                break;
            }
        }
        assert_eq!(hits, vec![vec![q(-4), q(2), q(1)]]);
        Ok(())
    }

    #[test]
    fn separate_invariant_multiplier() -> crate::Result<()> {
        let seed = [q(1), q(1), q(1)];
        let w = super::twin(&seed, q(2)).ok_or("missing twin")?;
        let f = |x: i64, y: i64| q((1 + x + y) * (1 + 2 * (x - y).pow(2)));
        let mut d = super::Design::new(3, f(1, 1)).ok_or("missing design")?;
        while let Some([x, y, s]) = d.choose(true) {
            let (i, j) = (i64::from(x), i64::from(y));
            d.update([x, y, s], [f(i, j), f(i + 1, j + 1)])
                .ok_or("bad diagonal")?;
        }
        assert!(d.answer().is_none());
        while let Some([x, y, s]) = d.choose(false) {
            let (i, j) = (i64::from(x), i64::from(y));
            d.update([x, y, s], [f(i, j), f(i + 1, j + i64::from(s))])
                .ok_or("bad probe")?;
        }
        assert_eq!(d.answer(), Some(w.coeffs));
        let mut linear = super::Design::new(1, q(1)).ok_or("bad degree")?;
        linear.update([1, 2, 1], [q(0), q(0)]).ok_or("zero pair")?;
        assert_eq!(linear.answer(), Some(vec![q(1), q(-1), q(1)]));
        Ok(())
    }
}
