//! Eliminate a polynomial observation of a hidden system.
//! Reuse only the transition products. The observed row may vary freely.
pub mod profile;
use super::{Law, Pencil, Poly, Z, entry, multiply, pack};
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use verify::recurrence::Matrix;

type Product = Vec<Vec<Poly>>;

fn add(dst: &mut Poly, p: Poly, negative: bool) {
    for (m, c) in p {
        if !c.is_zero() {
            let v = dst.entry(m).or_default();
            if negative {
                *v -= c;
            } else {
                *v += c;
            }
        }
    }
}

fn row_product(row: &[Poly], matrix: &Product) -> Vec<Poly> {
    let mut out = vec![Poly::new(); row.len()];
    for (factor, source) in row.iter().zip(matrix) {
        for (v, component) in out.iter_mut().zip(source) {
            add(v, multiply(factor, component), false);
        }
    }
    out
}

// Products map the initial vector to states at successive times.
fn transitions(p: &Pencil) -> Vec<Product> {
    let d = p.constant.len();
    let mut out = vec![];
    let mut state: Product = (0..d)
        .map(|i| {
            (0..d)
                .map(|j| {
                    if i == j {
                        Poly::from([((0, 0), Z::one())])
                    } else {
                        Poly::new()
                    }
                })
                .collect()
        })
        .collect();
    out.push(state.clone());
    for step in 0..d {
        let mut next = vec![];
        for i in 0..d {
            let row: Vec<_> = (0..d).map(|j| super::element(p, i, j, step)).collect();
            next.push(row_product(&row, &state));
        }
        state = next;
        out.push(state.clone());
    }
    out
}

// One expansion over row subsets yields all signed maximal minors.
fn eliminate(rows: &Product) -> Vec<Poly> {
    let count = rows.len();
    let mut table = vec![Poly::new(); 1 << count];
    table[0].insert((0, 0), Z::one());
    for mask in 1usize..(1 << count) - 1 {
        let col = mask.count_ones() as usize - 1;
        let mut sum = Poly::new();
        for (i, row) in rows.iter().enumerate() {
            if mask & (1 << i) != 0 {
                let negative = (mask >> (i + 1)).count_ones() % 2 != 0;
                add(
                    &mut sum,
                    multiply(&table[mask ^ (1 << i)], &row[col]),
                    negative,
                );
            }
        }
        sum.retain(|_, v| !v.is_zero());
        table[mask] = sum;
    }
    (0..count)
        .map(|i| {
            let mut p = std::mem::take(&mut table[((1 << count) - 1) ^ (1 << i)]);
            if i % 2 != 0 {
                for c in p.values_mut() {
                    *c = -&*c;
                }
            }
            p
        })
        .collect()
}

#[derive(Deserialize, Clone, Copy, PartialEq, Eq)]
pub enum Policy {
    Direct,
    Hidden,
    Share,
}
#[derive(Serialize)]
pub struct Report {
    pub builds: usize,
    pub laws: Vec<Option<Law>>,
}
#[derive(Default)]
struct Store {
    builds: usize,
    saved: HashMap<(Matrix, Matrix), Vec<Product>>,
}

impl Store {
    fn solve(&mut self, p: &Pencil, mode: Policy) -> Option<Law> {
        if !p.valid() {
            return None;
        }
        let d = p.constant.len();
        let coefficients = if mode == Policy::Direct {
            self.builds += 1;
            let rows = transitions(p).into_iter().map(|m| m[0].clone()).collect();
            eliminate(&rows)
        } else {
            if [&p.constant, &p.linear]
                .iter()
                .any(|m| m[1..].iter().any(|r| r[0] != [0, 0]))
            {
                return None;
            }
            let hidden = |m: &Matrix| m[1..].iter().map(|r| r[1..].to_vec()).collect();
            let base = Pencil {
                constant: hidden(&p.constant),
                linear: hidden(&p.linear),
            };
            let key = (base.constant.clone(), base.linear.clone());
            let fresh;
            let matrices = if mode == Policy::Share {
                self.saved.entry(key).or_insert_with(|| {
                    self.builds += 1;
                    transitions(&base)
                })
            } else {
                self.builds += 1;
                fresh = transitions(&base);
                &fresh
            };
            let rows = matrices
                .iter()
                .enumerate()
                .map(|(i, m)| {
                    let observed: Vec<_> = (1..d).map(|j| entry(p, j, i)).collect();
                    row_product(&observed, m)
                })
                .collect();
            let mut coeffs = vec![Poly::new(); d + 1];
            for (j, c) in eliminate(&rows).into_iter().enumerate() {
                add(&mut coeffs[j], multiply(&c, &entry(p, 0, j)), false);
                add(&mut coeffs[j + 1], c, true);
            }
            coeffs
        };
        let law = pack(coefficients)?;
        law.check(p)?;
        Some(law)
    }
}

pub fn run(mode: Policy, inputs: &[Pencil]) -> Report {
    let mut store = Store::default();
    let laws = inputs.iter().map(|p| store.solve(p, mode)).collect();
    Report {
        builds: store.builds,
        laws,
    }
}

/// The first k observations are independent at one integer point.
/// A nonzero minor at that point is a nonzero polynomial.
#[derive(Serialize)]
pub struct Shortest {
    law: Law,
    columns: Vec<usize>,
    n: usize,
    x: usize,
    determinant: Z,
}

pub fn shortest(p: &Pencil) -> Option<Shortest> {
    if !p.valid() {
        return None;
    }
    let d = p.constant.len();
    let rows: Product = transitions(p).into_iter().map(|m| m[0].clone()).collect();
    for k in 1..=d {
        for mask in 1usize..1 << d {
            if mask.count_ones() as usize != k || mask & 1 == 0 {
                continue;
            }
            let columns: Vec<_> = (0..d).filter(|j| mask & (1 << j) != 0).collect();
            let projected = rows[..=k]
                .iter()
                .map(|row| columns.iter().map(|&j| row[j].clone()).collect())
                .collect();
            let coeffs = eliminate(&projected);
            let last = &coeffs[k];
            if last.is_empty() {
                continue;
            }
            let law = pack(coeffs.clone())?;
            // One invertible projection fixes the only possible relation.
            // Replay on every column decides if that relation works.
            if law.check(p).is_none() {
                break;
            }
            let bound = k * (k - 1) / 2;
            for n in 0..=bound {
                for x in 0..=bound {
                    let mut determinant: Z = last
                        .iter()
                        .map(|(&(i, j), v)| v * Z::from(n).pow(i as u32) * Z::from(x).pow(j as u32))
                        .sum();
                    if !determinant.is_zero() {
                        if k % 2 != 0 {
                            determinant = -determinant;
                        }
                        return Some(Shortest {
                            law,
                            columns,
                            n,
                            x,
                            determinant,
                        });
                    }
                }
            }
            return None;
        }
    }
    None
}

// A valid recurrence need not be minimal. Check independence on the
// original system without assuming a particular coefficient normalization.
pub fn strengthen((p, law): &(Pencil, Law)) -> Option<Shortest> {
    use super::state;
    law.check(p)?;
    let k = law.coefficients.len() - 1;
    let d = p.constant.len();
    let bound = k * (k - 1) / 2;
    for x in 0..=bound {
        let matrix = p.specialize(x as i64)?;
        for n in 0..=bound {
            let rows = state::observations(&matrix, n);
            for mask in 1usize..1 << d {
                if mask.count_ones() as usize != k || mask & 1 == 0 {
                    continue;
                }
                let columns: Vec<_> = (0..d).filter(|j| mask & (1 << j) != 0).collect();
                let minor = rows[..k]
                    .iter()
                    .map(|r| columns.iter().map(|&j| r[j].clone()).collect())
                    .collect();
                let determinant = state::det(minor);
                if !determinant.is_zero() {
                    return Some(Shortest {
                        law: law.clone(),
                        columns,
                        n,
                        x,
                        determinant,
                    });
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
    fn reject_nonminimal_valid_law() -> crate::Result<()> {
        let p = Pencil {
            constant: vec![vec![[1, 0], [0, 0]], vec![[0, 0], [2, 0]]],
            linear: vec![vec![[0, 0]; 2]; 2],
        };
        let w = Law {
            coefficients: vec![vec![vec![(-1).into()]], vec![], vec![vec![1.into()]]],
        };
        w.check(&p).ok_or("expected valid relation")?;
        assert!(strengthen(&(p.clone(), w)).is_none());
        let proof = shortest(&p).ok_or("no shorter law")?;
        assert_eq!(proof.columns, [0]);
        assert!(strengthen(&(p, proof.law)).is_some());
        Ok(())
    }

    #[test]
    fn avoid_singular_sample_and_skip_invisible_column() -> crate::Result<()> {
        let p = Pencil {
            constant: vec![vec![[0, 0]; 3]; 3],
            linear: vec![
                vec![[0, 0], [0, 0], [0, 1]],
                vec![[0, 0]; 3],
                vec![[0, 0]; 3],
            ],
        };
        let proof = shortest(&p).ok_or("missing order proof")?;
        assert_eq!(proof.columns, [0, 2]);
        assert_eq!((proof.n, proof.x), (1, 1));
        assert_eq!(proof.determinant, Z::one());
        let other = strengthen(&(p, proof.law)).ok_or("missing lower bound")?;
        assert_eq!(other.columns, [0, 2]);
        Ok(())
    }
}
