//! Polynomial transition on raw moments of a binomial power.
//! n^(a-1-j) M_j(n) = sum_t (P_jt(n) + z Q_jt(n)) M_t(n-1).
use super::*;

/// Matrix entries hold two polynomials in the binomial basis at n-1.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Transition {
    pub rows: Vec<Vec<[Vec<Z>; 2]>>,
}

impl Transition {
    pub fn check(&self, a: usize) -> Option<()> {
        if !(1..=8).contains(&a)
            || self.rows.len() != a
            || self.rows.iter().any(|r| {
                r.len() != a
                    || r.iter()
                        .flatten()
                        .any(|v| v.len() != a || v.iter().any(|c| c.bits() > 512))
            })
        {
            return None;
        }
        // Compare the coefficient of z^k after multiplying by n^a and
        // cancelling C(n,k)^a. Both residual degrees are at most 2a-1.
        for n in 1..=2 * a {
            for (j, row) in self.rows.iter().enumerate() {
                let values: Vec<_> = row
                    .iter()
                    .map(|[p, q]| (eval(p, n - 1), eval(q, n - 1)))
                    .collect();
                for k in 0..2 * a {
                    let x = Z::from(k);
                    let y = &x - 1i32;
                    let s = values.iter().rev().fold(Z::zero(), |v, (p, _)| v * &x + p);
                    let t = values.iter().rev().fold(Z::zero(), |v, (_, q)| v * &y + q);
                    if Z::from(n).pow((2 * a - 1 - j) as u32) * x.pow(j as u32)
                        != (Z::from(n) - &x).pow(a as u32) * s + x.pow(a as u32) * t
                    {
                        return None;
                    }
                }
            }
        }
        Some(())
    }
}
