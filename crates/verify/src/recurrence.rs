//! Formal identities for the first component of an affine state recurrence.
//! No division by a leading coefficient or assumption of invertibility.
use num_bigint::BigInt;
use num_traits::Zero;
use serde::{Deserialize, Serialize};

/// M(n) entries are [constant, linear coefficient]. X(n+1)=M(n) X(n).
pub type Matrix = Vec<Vec<[i64; 2]>>;

/// Sum_j coefficients[j](n) X_0(n+j) = 0, in ascending powers of n.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Identity {
    pub coefficients: Vec<Vec<BigInt>>,
}

pub fn valid(m: &Matrix) -> bool {
    (2..=5).contains(&m.len())
        && m.iter().all(|row| {
            row.len() == m.len() && row.iter().flatten().all(|v| v.unsigned_abs() <= 1_000_000)
        })
}

impl Identity {
    pub fn check(&self, m: &Matrix) -> Option<()> {
        let a = &self.coefficients;
        if !valid(m)
            || !(2..=m.len() + 1).contains(&a.len())
            || a.last()?.is_empty()
            || a.iter().any(|p| {
                p.len() > 17
                    || p.last().is_some_and(Zero::is_zero)
                    || p.iter().any(|v| v.bits() > 1024)
            })
        {
            return None;
        }
        // The j-step transition has polynomial degree at most j.
        // Check every basis column at degree+1 different indices.
        let degree = a
            .iter()
            .enumerate()
            .filter(|(_, p)| !p.is_empty())
            .map(|(j, p)| j + p.len() - 1)
            .max()?;
        for n in 0..=degree {
            let mut row = vec![BigInt::zero(); m.len()];
            // Backward accumulation computes a_0 e + (a_1 e + ...) M(n).
            for (j, p) in a.iter().enumerate().rev() {
                if j + 1 < a.len() {
                    row = (0..m.len())
                        .map(|col| {
                            m.iter()
                                .zip(&row)
                                .map(|(r, v)| {
                                    let [b, c] = r[col];
                                    v * (b + c * (n + j) as i64)
                                })
                                .sum()
                        })
                        .collect();
                }
                row[0] += p.iter().rev().fold(BigInt::zero(), |acc, c| acc * n + c);
            }
            if row.iter().any(|v| !v.is_zero()) {
                return None;
            }
        }
        Some(())
    }

    /// Divide only at a point for which the leading coefficient is nonzero.
    pub fn next(&self, m: &Matrix, n: u32, values: &[BigInt]) -> Option<BigInt> {
        self.check(m)?;
        let (lead, lower) = self.coefficients.split_last()?;
        if lower.len() != values.len() || values.iter().any(|x| x.bits() > 4096) {
            return None;
        }
        let at = |p: &Vec<BigInt>| p.iter().rev().fold(BigInt::zero(), |a, b| a * n + b);
        let den = at(lead);
        if den.is_zero() {
            return None;
        }
        let top: BigInt = lower.iter().zip(values).map(|(p, v)| -at(p) * v).sum();
        if !(&top % &den).is_zero() {
            return None;
        }
        Some(top / den)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reject_singular_prediction_and_initial_state_only_fit() {
        let m = vec![vec![[0, 0], [0, 1]], vec![[1, 0], [0, 0]]];
        let mut w = Identity {
            coefficients: vec![
                vec![(-1).into(), (-1).into()],
                vec![],
                vec![BigInt::from(1)],
            ],
        };
        assert!(w.check(&m).is_some());
        // Multiply by n. The identity survives but prediction at zero fails.
        w.coefficients[0].insert(0, 0.into());
        w.coefficients[2].insert(0, 0.into());
        assert!(w.check(&m).is_some());
        assert!(w.next(&m, 0, &[1.into(), 2.into()]).is_none());
        assert_eq!(w.next(&m, 1, &[3.into(), 0.into()]), Some(6.into()));
        w.coefficients[1] = vec![BigInt::from(1)];
        assert!(w.check(&m).is_none());
        w.coefficients = vec![vec![], vec![]];
        assert!(w.check(&m).is_none());
    }
}
