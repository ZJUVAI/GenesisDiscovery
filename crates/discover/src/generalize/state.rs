//! Eliminate hidden components of an affine state recurrence by signed minors.
use num_bigint::BigInt as Z;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use verify::recurrence::{Identity, Matrix, valid};

#[derive(Deserialize, Clone, Copy)]
#[serde(rename_all = "lowercase")]
pub enum Policy {
    Fixed,
    Static,
    Reuse,
}
#[derive(Deserialize)]
pub struct Task {
    pub matrix: Matrix,
    pub policy: Policy,
    pub parent: Option<(Matrix, Identity)>,
}
#[derive(Serialize)]
pub struct Outcome {
    pub attempted: Vec<usize>,
    pub proof: Option<Identity>,
}

// Fraction-free elimination. Row swaps retain the sign of each minor.
pub(super) fn det(mut m: Vec<Vec<Z>>) -> Z {
    let mut scale = Z::one();
    let mut sign = 1;
    let size = m.len();
    for k in 0..size - 1 {
        let Some(i) = (k..size).find(|&i| !m[i][k].is_zero()) else {
            return Z::zero();
        };
        if k != i {
            m.swap(i, k);
            sign = -sign;
        }
        for i in k + 1..size {
            for j in k + 1..size {
                m[i][j] = (&m[i][j] * &m[k][k] - &m[i][k] * &m[k][j]) / &scale;
            }
        }
        scale = m[k][k].clone();
    }
    &m[size - 1][size - 1] * sign
}

pub(super) fn observations(m: &Matrix, n: usize) -> Vec<Vec<Z>> {
    let mut state: Vec<Vec<Z>> = (0..m.len())
        .map(|i| (0..m.len()).map(|j| Z::from(i == j)).collect())
        .collect();
    let mut rows = vec![state[0].clone()];
    for j in 0..m.len() {
        state = m
            .iter()
            .map(|r| {
                (0..m.len())
                    .map(|col| {
                        r.iter()
                            .zip(&state)
                            .map(|([b, c], v)| &v[col] * (*b + *c * (n + j) as i64))
                            .sum()
                    })
                    .collect()
            })
            .collect();
        rows.push(state[0].clone());
    }
    rows
}

pub(super) fn minors(rows: &[Vec<Z>], cols: &[usize]) -> Vec<Z> {
    (0..=cols.len())
        .map(|skip| {
            let matrix = rows[..=cols.len()]
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != skip)
                .map(|(_, row)| cols.iter().map(|&j| row[j].clone()).collect())
                .collect();
            if skip % 2 == 0 {
                det(matrix)
            } else {
                -det(matrix)
            }
        })
        .collect()
}

// The k-th forward difference of an integer polynomial is divisible by k!.
pub(super) fn interpolate(mut values: Vec<Z>) -> Option<Vec<Z>> {
    let mut result = vec![Z::zero(); values.len()];
    let mut basis = vec![Z::one()];
    let mut factorial = Z::one();
    for k in 0..values.len() {
        if !(&values[0] % &factorial).is_zero() {
            return None;
        }
        let factor = &values[0] / &factorial;
        for (a, b) in result.iter_mut().zip(&basis) {
            *a += b * &factor;
        }
        for i in 1..values.len() - k {
            values[i - 1] = &values[i] - &values[i - 1];
        }
        basis.push(Z::zero());
        for i in (1..basis.len()).rev() {
            basis[i] = &basis[i - 1] - &basis[i] * k;
        }
        basis[0] *= -(k as i64);
        factorial *= k + 1;
    }
    while result.last().is_some_and(Zero::is_zero) {
        result.pop();
    }
    Some(result)
}

fn recover(samples: &[Vec<Vec<Z>>], cols: &[usize]) -> Option<Identity> {
    let table: Vec<_> = samples.iter().map(|rows| minors(rows, cols)).collect();
    if table.iter().all(|row| row[cols.len()].is_zero()) {
        return None;
    }
    let coefficients = (0..=cols.len())
        .map(|i| interpolate(table.iter().map(|r| r[i].clone()).collect()))
        .collect::<Option<_>>()?;
    Some(Identity { coefficients })
}

pub fn search(task: Task) -> Option<Outcome> {
    let m = &task.matrix;
    if !valid(m) {
        return None;
    }
    let r = m.len();
    let full = r * (r + 1) / 2;
    let active = (0..r)
        .filter(|&j| m.iter().any(|row| row[j][1] != 0))
        .count();
    // Every j-step entry has degree <= j. A column with constant
    // coefficients in the rightmost factor saves one degree.
    let bound = if active == 0 { 0 } else { full - (r - active) };
    let mut order = match task.policy {
        Policy::Fixed => vec![full],
        Policy::Static => vec![bound],
        Policy::Reuse => {
            let (previous, proof) = task.parent?;
            proof.check(&previous)?;
            if previous.len() != r || proof.coefficients.len() != r + 1 {
                return None;
            }
            // Use adjacent degree drops of a prior elimination as a hint.
            // Clip each contribution to the number of active columns.
            let sizes: Vec<_> = proof.coefficients.iter().map(Vec::len).collect();
            let estimate = (1..=r)
                .map(|j| active.min(sizes[0].saturating_sub(sizes[j])))
                .sum::<usize>();
            vec![estimate.min(bound), bound]
        }
    };
    order.dedup();
    let mut outcome = Outcome {
        attempted: vec![],
        proof: None,
    };
    let mut samples = vec![];
    let cols: Vec<_> = (0..r).collect();
    for degree in order {
        outcome.attempted.push(degree);
        samples.extend((samples.len()..=degree).map(|n| observations(m, n)));
        if let Some(proof) = recover(&samples, &cols).filter(|p| p.check(m).is_some()) {
            outcome.proof = Some(proof);
            return Some(outcome);
        }
    }
    // A rank defect can give an identity of lower order. Check all
    // columns in replay, even when only a subset supplies the minors.
    for k in 1..r {
        let cap = k * (k + 1) / 2;
        samples.extend((samples.len()..=cap).map(|n| observations(m, n)));
        for mask in 1usize..(1 << r) {
            if mask.count_ones() as usize != k || mask & 1 == 0 {
                continue;
            }
            let subset: Vec<_> = (0..r).filter(|j| mask & (1 << j) != 0).collect();
            if let Some(p) = recover(&samples[..=cap], &subset).filter(|w| w.check(m).is_some()) {
                outcome.proof = Some(p);
                return Some(outcome);
            }
        }
    }
    Some(outcome)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rank_defect_and_corrupt_parent() {
        let matrix = vec![vec![[2, 1], [0, 0]], vec![[0, 1], [1, 1]]];
        let task = Task {
            matrix: matrix.clone(),
            policy: Policy::Static,
            parent: None,
        };
        let Some(w) = search(task).and_then(|v| v.proof) else {
            panic!("missing proof")
        };
        assert_eq!(w.coefficients.len(), 2);
        assert!(w.check(&matrix).is_some());
        let bad = Task {
            matrix: matrix.clone(),
            policy: Policy::Reuse,
            parent: Some((
                matrix,
                Identity {
                    coefficients: vec![],
                },
            )),
        };
        assert!(search(bad).is_none());
    }
}
