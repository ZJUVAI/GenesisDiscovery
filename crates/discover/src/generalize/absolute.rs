//! Infer an absolute affine loss from signed choices at independent rows.
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use serde::Serialize;

#[derive(Serialize, Clone, Copy, Debug)]
pub enum Feature {
    Linear,
    Square,
    Reciprocal,
}

impl Feature {
    fn row(self, v: &[i16], uniform: bool) -> Option<Vec<Q>> {
        let mut out = vec![Q::one()];
        if uniform {
            out.push(Q::zero());
        }
        for &n in v {
            let x = Q::from_integer(n.into());
            let z = match self {
                Self::Linear => x,
                Self::Square => &x * &x,
                Self::Reciprocal => {
                    if n == 0 {
                        return None;
                    } else {
                        x.recip()
                    }
                }
            };
            if uniform {
                out[1] += z;
            } else {
                out.push(z);
            }
        }
        Some(out)
    }
}

#[derive(Serialize, Debug)]
pub struct Proposal {
    pub feature: Feature,
    pub uniform: bool,
    pub coefficients: Vec<Q>,
    pub index: usize,
}

fn dot(x: &[Q], v: &[Q]) -> Q {
    x.iter().zip(v).map(|(a, b)| a * b).sum()
}

fn fit(mut rows: Vec<Vec<Q>>, scores: &[u32]) -> Option<Vec<Q>> {
    let n = rows.first()?.len();
    if n > 8 || rows.len() < n + 3 || scores.len() != rows.len() {
        return None;
    }
    // Keep an independent set of observations. Invert its matrix while
    // carrying one column per unknown sign. Validate on every observation.
    let mut residual = scores.to_vec();
    for v in &mut rows {
        v.resize(2 * n, Q::zero());
    }
    let mut basis = vec![];
    for j in 0..n {
        let pivot = (j..rows.len()).find(|&i| !rows[i][j].is_zero())?;
        rows.swap(j, pivot);
        residual.swap(j, pivot);
        rows[j][n + j] = Q::from_integer(residual[j].into());
        let scale = rows[j][j].clone();
        for c in &mut rows[j] {
            *c /= &scale;
        }
        let p = rows[j].clone();
        for (i, v) in rows.iter_mut().enumerate() {
            if i != j {
                let factor = v[j].clone();
                for (c, b) in v.iter_mut().zip(&p) {
                    *c -= &factor * b;
                }
            }
        }
    }
    for mask in 0..(1usize << (n - 1)) {
        let signs: Vec<_> = (0..n)
            .map(|k| {
                if mask & (1 << k) == 0 {
                    Q::one()
                } else {
                    -Q::one()
                }
            })
            .collect();
        if rows[n..]
            .iter()
            .enumerate()
            .all(|(i, v)| dot(&v[n..], &signs).abs() == Q::from_integer(residual[n + i].into()))
        {
            let c: Vec<Q> = rows[..n].iter().map(|v| dot(&v[n..], &signs)).collect();
            if !basis.is_empty() {
                return None;
            }
            basis = c;
        }
    }
    (!basis.is_empty()).then_some(basis)
}

pub fn propose(pool: &[Vec<i16>], observed: &[(usize, u32)]) -> Option<Proposal> {
    use Feature::*;
    let n = pool.first()?.len();
    if !(1..=32).contains(&n)
        || pool.len() > 8192
        || observed.len() > 96
        || pool.iter().any(|v| v.len() != n)
    {
        return None;
    }
    let mut seen = std::collections::BTreeSet::new();
    if observed
        .iter()
        .any(|&(i, v)| i >= pool.len() || v == 0 || !seen.insert(i))
    {
        return None;
    }
    let scores: Vec<_> = observed.iter().map(|&(_, v)| v).collect();
    for uniform in [true, false] {
        if !uniform && n > 7 {
            continue;
        }
        for feature in [Linear, Square, Reciprocal] {
            if matches!(feature, Reciprocal) && pool.iter().any(|v| v.contains(&0)) {
                continue;
            }
            let rows = observed
                .iter()
                .map(|&(i, _)| feature.row(&pool[i], uniform))
                .collect::<Option<Vec<_>>>()?;
            if let Some(coefficients) = fit(rows, &scores) {
                for (index, x) in pool.iter().enumerate() {
                    if !seen.contains(&index)
                        && dot(&feature.row(x, uniform)?, &coefficients).is_zero()
                    {
                        return Some(Proposal {
                            feature,
                            uniform,
                            coefficients,
                            index,
                        });
                    }
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn mixed_signs_and_pivots() -> crate::Result<()> {
        let pool = vec![
            vec![1, 2],
            vec![1, 3],
            vec![1, 4],
            vec![2, 2],
            vec![3, 3],
            vec![5, 2],
            vec![4, 4],
            vec![4, 2],
        ];
        let log: Vec<_> = pool[..7]
            .iter()
            .enumerate()
            .map(|(i, x)| {
                (
                    i,
                    (i32::from(x[0]).pow(2) - 3 * i32::from(x[1]).pow(2) - 4).unsigned_abs(),
                )
            })
            .collect();
        let p = propose(&pool, &log).ok_or("no proposal")?;
        assert!(matches!(p.feature, Feature::Square));
        assert_eq!(p.index, 7);
        assert!(propose(&pool, &log[..3]).is_none());
        let mut bad = log;
        bad[3].1 += 1;
        assert!(propose(&pool, &bad).is_none());
        Ok(())
    }
}
