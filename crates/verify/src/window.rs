//! A finite rank test for polynomial transitions. See tools/v9/products/WINDOW.md.
use crate::{observation_tree::System, observations::rank};
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Window {
    pub width: usize,
    pub start: usize,
    pub rank: usize,
    pub count: usize,
}

type Matrix = Vec<Vec<Z>>;

fn backward(m: &[Matrix], r: usize) -> Vec<Z> {
    let mut x = vec![Z::zero(); r];
    x[0] = Z::one();
    for a in m.iter().rev() {
        x = (0..r)
            .map(|j| x.iter().zip(a).map(|(u, row)| u * &row[j]).sum())
            .collect();
    }
    x
}

fn rows(m: &[Matrix], r: usize) -> Vec<Vec<Z>> {
    (0..=m.len()).map(|i| backward(&m[..i], r)).collect()
}

impl Window {
    /// count determines all future outputs. Only rank == dimension recovers
    /// the initial state. A singular transition can separate these claims.
    pub fn check(&self, s: &System) -> Option<()> {
        let r = s.transition.len();
        let k = self.width;
        if !s.parameters.is_empty() || !(1..=r).contains(&k) {
            return None;
        }
        s.matrices(r)?;
        let a = s
            .transition
            .iter()
            .map(|row| {
                row.iter()
                    .map(|x| s.poly(x, true))
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Vec<_>>>()?;
        let d = a.iter().flatten().map(|p| p.degree() as usize).max()?;
        let bound = |h: usize| d * h * (h - 1) / 2;
        if self.start > bound(k) || !(1..=self.start + k).contains(&self.count) {
            return None;
        }
        let m = (0..bound(r) + r - 1)
            .map(|n| {
                let env = [("n".to_string(), Q::from_integer(n.into()))].into();
                a.iter()
                    .map(|row| {
                        row.iter()
                            .map(|p| {
                                let v = p.eval_rational(&env)?;
                                v.is_integer().then(|| v.to_integer())
                            })
                            .collect::<Option<Vec<_>>>()
                    })
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Vec<_>>>()?;
        if rank(rows(&m[self.start..self.start + k - 1], r)) != k {
            return None;
        }
        // The (k+1)-row minors have degree <= bound(k+1).
        // Vanishing on this grid proves dependence over Q(n).
        // Shifting the relation and multiplying by the transition
        // keeps every later row in the same rational span. The enlarged
        // minors are thus zero polynomials, even at singular indices.
        if k < r && (0..=bound(k + 1)).any(|n| rank(rows(&m[n..n + k], r)) > k) {
            return None;
        }
        let prefix = rows(&m[..self.start + k - 1], r);
        if rank(prefix.clone()) != self.rank
            || rank(prefix[..self.count].to_vec()) != self.rank
            || rank(prefix[..self.count - 1].to_vec()) >= self.rank
        {
            return None;
        }
        Some(())
    }
}

/// Integer coefficient lists in ascending powers of the time index.
pub type Schedule = Vec<Vec<Vec<Z>>>;

/// Finite lower and upper witnesses for the minimum recovery time.
/// The hidden column defeats all shorter prefixes. The selected rows
/// determine the initial column. No assumption about a degree bound
/// on the recovery time enters this test.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Recovery {
    pub count: usize,
    pub hidden: Vec<Z>,
    pub basis: Vec<usize>,
}
impl Recovery {
    pub fn check(&self, s: &Schedule) -> Option<()> {
        let r = s.len();
        if !(2..=5).contains(&r)
            || !(r..=128).contains(&self.count)
            || s.iter().any(|row| {
                row.len() != r
                    || row.iter().any(|p| {
                        p.len() > 17
                            || p.last().is_some_and(Zero::is_zero)
                            || p.iter().any(|c| c.bits() > 1024)
                    })
            })
            || self.hidden.len() != r
            || self.hidden.iter().all(Zero::is_zero)
            || self.hidden.iter().any(|c| c.bits() > 1024)
            || self.basis.len() != r
            || self.basis.last() != Some(&(self.count - 1))
            || self.basis.windows(2).any(|v| v[0] >= v[1])
        {
            return None;
        }
        let mut x = self.hidden.clone();
        let mut matrices = Vec::new();
        for n in 0..self.count - 1 {
            if !x[0].is_zero() {
                return None;
            }
            let m: Matrix = s
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|p| p.iter().rev().fold(Z::zero(), |v, c| v * n + c))
                        .collect()
                })
                .collect();
            x = m
                .iter()
                .map(|row| row.iter().zip(&x).map(|(a, b)| a * b).sum())
                .collect();
            matrices.push(m);
        }
        if x[0].is_zero() {
            return None;
        }
        let selected = self
            .basis
            .iter()
            .map(|&i| backward(&matrices[..i], r))
            .collect();
        (rank(selected) == r).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recovery_needs_both_witnesses() {
        // Output 0,0,1 for the second coordinate column.
        let mut s = vec![
            vec![vec![Z::one()], vec![Z::zero(), Z::one()]],
            vec![vec![], vec![Z::one()]],
        ];
        let mut w = Recovery {
            count: 3,
            hidden: vec![Z::zero(), Z::one()],
            basis: vec![0, 2],
        };
        assert_eq!(w.check(&s), Some(()));
        w.hidden[0] = Z::one();
        assert_eq!(w.check(&s), None);
        w.hidden[0] = Z::zero();
        w.basis = vec![usize::MAX, 2];
        assert_eq!(w.check(&s), None);
        w.basis = vec![1, 2];
        s[0][0].clear();
        // The claimed hidden vector still works. The two selected rows
        // now miss the initial first coordinate.
        assert_eq!(w.check(&s), None);
        w.basis = vec![0, 2];
        assert_eq!(w.check(&s), Some(()));
        s[0][1][1] = Z::one() << 1024;
        assert_eq!(w.check(&s), None);
    }
}
