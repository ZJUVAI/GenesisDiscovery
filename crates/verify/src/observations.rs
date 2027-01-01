//! Exact minimum observation counts with a finite set of exceptional parameters.
use crate::state_law::Pencil;
use num_bigint::BigInt as Z;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Serialize, Deserialize, Clone)]
pub struct Profile {
    pub count: usize,
    pub rows: Vec<usize>,
    pub columns: Vec<usize>,
    pub scale: Z,
    /// Repeated integer roots of the selected minor.
    pub roots: Vec<i64>,
    pub exceptions: BTreeMap<i64, usize>,
}

type Rows = Vec<Vec<Z>>;

// A nonzero pivot times a row minus a multiple of the pivot row preserves rank.
pub(crate) fn rank(mut a: Rows) -> usize {
    let mut k = 0;
    for j in 0..a.first().map_or(0, Vec::len) {
        let Some(i) = (k..a.len()).find(|&i| !a[i][j].is_zero()) else {
            continue;
        };
        a.swap(i, k);
        for i in k + 1..a.len() {
            if a[i][j].is_zero() {
                continue;
            }
            for col in j + 1..a[i].len() {
                a[i][col] = &a[k][j] * &a[i][col] - &a[i][j] * &a[k][col];
            }
            a[i][j] = Z::zero();
        }
        k += 1;
    }
    k
}

fn det(a: &Rows, rows: &[usize], cols: &[usize]) -> Z {
    let Some((&i, rest)) = rows.split_first() else {
        return Z::one();
    };
    let mut value = Z::zero();
    for (pos, &j) in cols.iter().enumerate() {
        let mut minor = cols.to_vec();
        minor.remove(pos);
        let term = &a[i][j] * det(a, rest, &minor);
        if pos % 2 == 0 {
            value += term;
        } else {
            value -= term;
        }
    }
    value
}

// Compute the first count observation rows and the whole state at count.
// Work backward from each requested coordinate.
fn observations(s: &Pencil, x: i64, count: usize) -> Option<Rows> {
    let m = s.specialize(x)?;
    let mut out = vec![];
    for i in 0..count + m.len() {
        let mut r = vec![Z::zero(); m.len()];
        r[i.saturating_sub(count)] = Z::one();
        for n in (0..i.min(count)).rev() {
            r = (0..m.len())
                .map(|j| {
                    r.iter()
                        .zip(&m)
                        .map(|(v, row)| {
                            let [a, b] = row[j];
                            v * (a + b * n as i64)
                        })
                        .sum()
                })
                .collect();
        }
        out.push(r);
    }
    Some(out)
}

impl Profile {
    pub fn check(&self, s: &Pencil) -> Option<()> {
        let k = self.count;
        let dim = s.constant.len();
        let p = self.rows.len();
        let indices =
            |v: &[usize], n: usize| v.iter().all(|&i| i < n) && v.windows(2).all(|w| w[0] < w[1]);
        if !s.valid()
            || !(1..=8).contains(&k)
            || !(1..=dim).contains(&p)
            || self.columns.len() != p
            || !indices(&self.rows, k)
            || !indices(&self.columns, dim)
            || self.scale.is_zero()
            || self.scale.bits() > 512
            || self.roots.len() > k * p
            || self
                .roots
                .iter()
                .any(|x| x.unsigned_abs() > 64 || !self.exceptions.contains_key(x))
        {
            return None;
        }
        // Every row has degree at most k. A minor of order h has
        // degree <= h*k. Zero on the grid implies a zero polynomial.
        for x in 0..=(k * dim) as i64 {
            let a = observations(s, x, k)?;
            if det(&a, &self.rows, &self.columns)
                != self
                    .roots
                    .iter()
                    .fold(self.scale.clone(), |acc, t| acc * (x - t))
                || rank(a[..k - 1].to_vec()) >= p
                || rank(a) > p
            {
                return None;
            }
        }
        // Outside the roots the pivot forces rank p. Therefore the last
        // observation adds information and the prefix determines the state.
        for (&x, &h) in &self.exceptions {
            if !self.roots.contains(&x) || !(1..=8).contains(&h) {
                return None;
            }
            let a = observations(s, x, h)?;
            let r = rank(a[..h].to_vec());
            if rank(a[..h - 1].to_vec()) >= r || rank(a) != r {
                return None;
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exceptions_require_a_separate_rank_proof() {
        // y0=u; y1=u+xv; y2=(u+xv)+(x+1)v.
        let system = Pencil {
            constant: vec![vec![[1, 0], [0, 1]], vec![[0, 0], [1, 0]]],
            linear: vec![vec![[0, 0], [1, 0]], vec![[0, 0], [0, 0]]],
        };
        let mut w = Profile {
            count: 2,
            rows: vec![0, 1],
            columns: vec![0, 1],
            scale: Z::one(),
            roots: vec![0],
            exceptions: [(0, 3)].into(),
        };
        assert!(w.check(&system).is_some());
        w.exceptions.insert(0, 2);
        assert!(w.check(&system).is_none());
        w.exceptions.clear();
        assert!(w.check(&system).is_none());
        w.roots.clear();
        assert!(w.check(&system).is_none());
    }

    #[test]
    fn observing_a_later_state_does_not_imply_minimality() {
        let s = Pencil {
            constant: vec![vec![[1, 0], [0, 0]], vec![[0, 0], [0, 0]]],
            linear: vec![vec![[0, 0]; 2]; 2],
        };
        let mut w = Profile {
            count: 1,
            rows: vec![0],
            columns: vec![0],
            scale: Z::one(),
            roots: vec![],
            exceptions: BTreeMap::new(),
        };
        assert!(w.check(&s).is_some());
        w.count = 2;
        assert!(w.check(&s).is_none());
    }
}
