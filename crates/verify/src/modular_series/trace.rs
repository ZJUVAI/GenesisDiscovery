//! Finite coefficient identities and exact factor multiplicities only.
//! This module does not accept claims about infinite sums.
use super::{Curve, Z};
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TraceGoal {
    pub signature: u8,
    pub degree: u8,
    /// Monic factors in ascending order with their exact multiplicities.
    pub factors: Vec<(Vec<Z>, u8)>,
}

// For U = product ((1-q^(Nj))/(1-q^j))^r use q U'/U.
// This computes X^i directly, without multiplying truncated powers.
fn powers(level: usize, k: u32, d: usize, limit: usize) -> Option<Vec<Vec<Z>>> {
    let mut log = vec![0usize; limit + 1];
    for j in 1..=limit {
        if !j.is_multiple_of(level) {
            for m in (j..=limit).step_by(j) {
                log[m] += j;
            }
        }
    }
    let r = 24 / (level - 1);
    let mut powers = vec![];
    for i in 1..=d + 1 {
        let mut v = vec![Z::zero(); limit + 1];
        v[i] = Z::from(k).pow(i as u32);
        for n in i + 1..=limit {
            let total = (1..=n - i).map(|j| &v[n - j] * log[j]).sum::<Z>() * (i * r);
            if !(&total % (n - i)).is_zero() {
                return None;
            }
            v[n] = total / (n - i);
        }
        powers.push(v);
    }
    Some(powers)
}

fn divides_exactly(mut p: Vec<Z>, f: &[Z], multiplicity: u8) -> bool {
    if !(2..=9).contains(&f.len())
        || f.last() != Some(&Z::one())
        || f.iter().any(|x| x.bits() > 128)
        || multiplicity > 64
    {
        return false;
    }
    let n = f.len() - 1;
    for i in 0..=multiplicity {
        if p.len() <= n {
            return i == multiplicity;
        }
        for j in (n..p.len()).rev() {
            let v = p[j].clone();
            for (k, a) in f[..n].iter().enumerate() {
                p[j - n + k] -= &v * a;
            }
        }
        if p[..n].iter().any(|x| !x.is_zero()) {
            return i == multiplicity;
        }
        p.drain(..n);
    }
    false
}

impl Curve {
    pub fn check_trace(&self, g: &TraceGoal) -> Option<()> {
        let d = self.degree as usize;
        if self.degree != g.degree
            || !(2..=31).contains(&d)
            || self.coeffs.len() != d
            || self
                .coeffs
                .iter()
                .any(|r| r.len() != d || r.iter().any(|x| x.bits() > 512))
            || !self.traces.is_empty()
            || !(1..=32).contains(&g.factors.len())
        {
            return None;
        }
        let m = d + 1;
        let mut diag = vec![Z::zero(); 2 * m + 1];
        diag[0] = Z::one();
        diag[2 * m] = Z::one();
        for (i, row) in self.coeffs.iter().enumerate() {
            for (j, c) in row.iter().enumerate() {
                if c != &self.coeffs[j][i] {
                    return None;
                }
                diag[m + i - j] += c;
            }
        }
        if !g
            .factors
            .iter()
            .all(|(f, n)| divides_exactly(diag.clone(), f, *n))
        {
            return None;
        }

        self.check_coefficients(g.signature)
    }

    // Callers validate the curve shape and bounds before this step.
    pub(super) fn check_coefficients(&self, signature: u8) -> Option<()> {
        let (level, k) = match signature {
            2 => (4, 16),
            3 => (3, 27),
            4 => (2, 64),
            _ => return None,
        };
        let d = self.degree as usize;
        let m = d + 1;
        // Evaluate P(X(q),X(q^d)) through the last pivot and extra terms.
        let limit = m * m + 7;
        let xs = powers(level, k, d, limit)?;
        let mut residual = xs[d].clone();
        for j in 1..=limit / d {
            residual[j * d] += &xs[d][j];
        }
        for col in 0..d {
            let mut row = vec![Z::zero(); limit + 1 - d * (col + 1)];
            for (i, cs) in self.coeffs.iter().enumerate() {
                for (v, x) in row.iter_mut().zip(&xs[i]) {
                    *v += x * &cs[col];
                }
            }
            for j in col + 1..=limit / d {
                let c = &xs[col][j];
                for (v, x) in residual[j * d..].iter_mut().zip(&row) {
                    *v += x * c;
                }
            }
        }
        residual.iter().all(Zero::is_zero).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn checks_exact_multiplicity() {
        let p = [1, -2, 1].map(Z::from);
        let f = [-1, 1].map(Z::from);
        for n in 0..=3 {
            assert_eq!(divides_exactly(p.to_vec(), &f, n), n == 2);
        }
        assert!(!divides_exactly(p.to_vec(), &[], 0));
        assert!(!divides_exactly(p.to_vec(), &[Z::one()], 0));
    }
}
