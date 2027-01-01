//! Polynomial state recurrences over a free scalar x.
//! The domain includes singular specializations. No pivot is inverted.
pub mod profile;
use crate::recurrence::{Identity, Matrix, valid};
use num_bigint::BigInt;
use num_traits::Zero;
use serde::{Deserialize, Serialize};

/// X(n+1)=(constant(n)+x linear(n)) X(n).
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Pencil {
    pub constant: Matrix,
    pub linear: Matrix,
}
impl Pencil {
    pub fn valid(&self) -> bool {
        self.constant.len() == self.linear.len()
            && [&self.constant, &self.linear].iter().all(|m| {
                valid(m)
                    && m.iter()
                        .flatten()
                        .flatten()
                        .all(|v| v.unsigned_abs() <= 10000)
            })
    }
    pub fn specialize(&self, x: i64) -> Option<Matrix> {
        if !self.valid() || x.unsigned_abs() > 64 {
            return None;
        }
        Some(
            self.constant
                .iter()
                .zip(&self.linear)
                .map(|(a, b)| {
                    a.iter()
                        .zip(b)
                        .map(|(u, v)| [u[0] + x * v[0], u[1] + x * v[1]])
                        .collect()
                })
                .collect(),
        )
    }
}

/// Outer index is the shift. Inner indices are the powers of n then x.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Law {
    pub coefficients: Vec<Vec<Vec<BigInt>>>,
}
impl Law {
    fn degree(&self, system: &Pencil) -> Option<usize> {
        let a = &self.coefficients;
        if !system.valid()
            || !(2..=system.constant.len() + 1).contains(&a.len())
            || a.last()?.is_empty()
            || a.iter().any(|row| {
                row.len() > 17
                    || row.last().is_some_and(Vec::is_empty)
                    || row.iter().any(|v| {
                        v.len() > 17
                            || v.last().is_some_and(Zero::is_zero)
                            || v.iter().any(|c| c.bits() > 512)
                    })
            })
        {
            return None;
        }
        a.iter().flatten().map(Vec::len).max()?.checked_sub(1)
    }
    fn at(&self, x: i64) -> Identity {
        let coefficients = self
            .coefficients
            .iter()
            .map(|row| {
                let mut values: Vec<BigInt> = row
                    .iter()
                    .map(|v| v.iter().rev().fold(BigInt::zero(), |a, c| a * x + c))
                    .collect();
                while values.last().is_some_and(Zero::is_zero) {
                    values.pop();
                }
                values
            })
            .collect();
        Identity { coefficients }
    }
    pub fn check(&self, system: &Pencil) -> Option<()> {
        let d = self.degree(system)?;
        let order = self.coefficients.len() - 1;
        // A residual has degree <= d+order in x. At most d distinct x
        // can annul the entire leading polynomial in n. Skip them.
        let mut good = 0;
        for x in 0..=(2 * d + order) as i64 {
            let w = self.at(x);
            if w.coefficients.last()?.is_empty() {
                continue;
            }
            w.check(&system.specialize(x)?)?;
            good += 1;
            if good > d + order {
                return Some(());
            }
        }
        None
    }
    pub fn instance(&self, system: &Pencil, x: i64) -> Option<Identity> {
        self.check(system)?;
        let m = system.specialize(x)?;
        let w = self.at(x);
        w.check(&m).map(|()| w)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn singular_specialization_cannot_supply_a_prediction() {
        let sys = Pencil {
            constant: vec![vec![[0, 0]; 2]; 2],
            linear: vec![vec![[1, 0], [0, 0]], vec![[0, 0], [1, 0]]],
        };
        // x(Y(n+1)-x Y(n))=0.
        let mut law = Law {
            coefficients: vec![
                vec![vec![0.into(), 0.into(), (-1).into()]],
                vec![vec![0.into(), 1.into()]],
            ],
        };
        assert!(law.check(&sys).is_some());
        assert!(law.instance(&sys, 0).is_none());
        assert!(law.instance(&sys, -3).is_some());
        law.coefficients[0][0][1] = 1.into();
        assert!(law.check(&sys).is_none());
    }
}

/// Two trajectories starting at the stated index agree on the first
/// 'length' observations and disagree on the next, for every parameter.
/// The witness is the initial difference from the zero trajectory.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Ambiguity {
    pub difference: Vec<Vec<BigInt>>,
    pub separation: BigInt,
}
impl Ambiguity {
    pub fn check(&self, system: &Pencil, start: u32, length: usize) -> Option<()> {
        if !system.valid()
            || self.difference.len() != system.constant.len()
            || length > 12
            || self.separation.is_zero()
            || self.separation.bits() > 512
            || self.difference.iter().any(|p| {
                p.len() > 17
                    || p.last().is_some_and(Zero::is_zero)
                    || p.iter().any(|a| a.bits() > 512)
            })
        {
            return None;
        }
        // Each transition increases the parameter degree by at most one.
        let degree = self.difference.iter().map(Vec::len).max()?.checked_sub(1)? + length;
        for x in 0..=degree as i64 {
            let m = system.specialize(x)?;
            let mut v: Vec<_> = self
                .difference
                .iter()
                .map(|p| p.iter().rev().fold(BigInt::zero(), |a, c| a * x + c))
                .collect();
            for i in 0..length {
                if !v[0].is_zero() {
                    return None;
                }
                let n = i64::from(start) + i as i64;
                v = m
                    .iter()
                    .map(|row| {
                        row.iter()
                            .zip(&v)
                            .map(|([a, b], t)| t * (*a + *b * n))
                            .sum()
                    })
                    .collect();
            }
            if v[0] != self.separation {
                return None;
            }
        }
        Some(())
    }
}

/// The first 'count' observations determine the entire sequence for
/// each fixed parameter. One fewer observation does not suffice.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Minimum {
    pub count: usize,
    pub upper: Law,
    pub lower: Ambiguity,
    /// Each missing starting observation as a polynomial combination
    /// of the supplied prefix. The rows depend on x.
    #[serde(default)]
    pub startup: Vec<Vec<Vec<BigInt>>>,
}
impl Minimum {
    pub fn check(&self, system: &Pencil) -> Option<()> {
        use crate::UniPoly;
        use num_rational::BigRational;
        if !(1..=13).contains(&self.count) {
            return None;
        }
        self.upper.check(system)?;
        let k = self.upper.coefficients.len() - 1;
        let start = self.count.saturating_sub(k);
        if self.startup.len() != k.saturating_sub(self.count) {
            return None;
        }
        for (i, weights) in self.startup.iter().enumerate() {
            let j = self.count + i;
            if weights.len() != self.count
                || weights.iter().any(|p| {
                    p.len() > 13
                        || p.last().is_some_and(Zero::is_zero)
                        || p.iter().any(|a| a.bits() > 512)
                })
            {
                return None;
            }
            // Observation t has degree at most t in x.
            let degree =
                j.max(self.count - 1 + weights.iter().map(Vec::len).max()?.saturating_sub(1));
            for x in 0..=degree as i64 {
                let m = system.specialize(x)?;
                let mut row = vec![BigInt::zero(); m.len()];
                row[0] = 1.into();
                for t in (0..j).rev() {
                    row = (0..m.len())
                        .map(|col| {
                            m.iter()
                                .zip(&row)
                                .map(|(r, v)| {
                                    let [a, b] = r[col];
                                    v * (a + b * t as i64)
                                })
                                .sum()
                        })
                        .collect();
                    if let Some(p) = weights.get(t) {
                        row[0] -= p.iter().rev().fold(BigInt::zero(), |v, c| v * x + c);
                    }
                }
                if row.iter().any(|v| !v.is_zero()) {
                    return None;
                }
            }
        }
        let lead = self.upper.coefficients.last()?;
        // A parameter-independent leading polynomial of fixed sign
        // after the shift licenses every successive prediction.
        if lead.iter().any(|v| v.len() > 1) {
            return None;
        }
        let p = UniPoly::from_coeffs(
            lead.iter()
                .map(|v| BigRational::from_integer(v.first().cloned().unwrap_or_default()))
                .collect(),
        );
        if !p.is_nonzero_from(start as i64) {
            return None;
        }
        self.lower.check(system, 0, self.count - 1)
    }
}
