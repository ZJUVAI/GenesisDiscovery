//! Transport an observed law through a weighted first-order equation.
//! Fit on a downward closed set of points as an independent search control.
mod mixing;
pub mod observation;
pub mod recover;
use super::{state, state_law};
use num_bigint::BigInt as Z;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use verify::state_law::{Law, Pencil};

type Poly = BTreeMap<(usize, usize), Z>;

#[derive(Deserialize, Clone, Copy)]
pub enum Mode {
    Full,
    Predict,
    Compose,
    Adaptive,
}
#[derive(Deserialize)]
pub struct Request {
    pub mode: Mode,
    pub parents: Vec<(Pencil, Law)>,
    pub tasks: Vec<(Pencil, Option<usize>)>,
}
#[derive(Serialize)]
pub struct Answer {
    pub widths: Vec<usize>,
    pub law: Law,
}

fn multiply(a: &Poly, b: &Poly) -> Poly {
    let mut p = Poly::new();
    for (&(i, j), v) in a {
        for (&(k, l), w) in b {
            *p.entry((i + k, j + l)).or_default() += v * w;
        }
    }

    p
}

fn entry(s: &Pencil, col: usize, shift: usize) -> Poly {
    element(s, 0, col, shift)
}
fn element(s: &Pencil, row: usize, col: usize, shift: usize) -> Poly {
    let mut p = Poly::new();
    for (j, m) in [&s.constant, &s.linear].into_iter().enumerate() {
        let [a, b] = m[row][col];
        if a != 0 || b != 0 {
            p.insert((0, j), Z::from(a) + Z::from(b) * shift);
        }
        if b != 0 {
            p.insert((1, j), Z::from(b));
        }
    }
    p
}

fn pack(polys: Vec<Poly>) -> Option<Law> {
    let mut coefficients = vec![];
    for p in polys {
        let mut rows = Vec::<Vec<Z>>::new();
        for ((i, j), v) in p {
            if v.is_zero() {
                continue;
            }
            if i > 16 || j > 16 {
                return None;
            }
            rows.resize_with(i + 1, Vec::new);
            rows[i].resize(j + 1, Z::zero());
            rows[i][j] = v;
        }
        coefficients.push(rows);
    }
    Some(Law { coefficients })
}

fn compatible(s: &Pencil, p: &Pencil) -> bool {
    s.constant.len() == p.constant.len() + 1
        && [&s.constant, &s.linear]
            .into_iter()
            .zip([&p.constant, &p.linear])
            .all(|(m, base)| {
                m[0][2..].iter().all(|v| *v == [0, 0])
                    && m[1..]
                        .iter()
                        .zip(base)
                        .all(|(r, b)| r[0] == [0, 0] && &r[1..] == b)
            })
}

// Predict a downward closed set from exponents alone. Shifts in n
// only introduce lower powers. No child responses are needed here.
fn predict(s: &Pencil, parent: &Law) -> Option<Vec<usize>> {
    let mut widths = vec![0usize; 17];
    for a in &parent.coefficients {
        for (i, row) in a.iter().enumerate() {
            widths[i] = widths[i].max(row.len());
        }
    }
    for col in (1..parent.coefficients.len()).map(|_| 1).chain([0]) {
        let mut factors = entry(s, col, 0);
        if col == 0 {
            factors.insert((0, 0), Z::one());
        }
        if factors.is_empty() {
            return None;
        }
        let mut next = vec![0usize; 17];
        for (i, &w) in widths.iter().enumerate().filter(|(_, w)| **w > 0) {
            for &(n, x) in factors.keys() {
                if w + x > 17 {
                    return None;
                }
                let count = next.get_mut(i + n)?;
                *count = (*count).max(w + x);
            }
        }
        widths = next;
    }
    for i in (1..widths.len()).rev() {
        widths[i - 1] = widths[i - 1].max(widths[i]);
    }
    widths.retain(|&w| w > 0);
    Some(widths)
}

// Multiply the parent equation by all b factors. For term j, replace
// b_j u_j with y_(j+1) - a_j y_j. This also works at zeros of b.
fn transport(s: &Pencil, parent: &Law) -> Option<Law> {
    let size = parent.coefficients.len();
    let b: Vec<_> = (0..size).map(|i| entry(s, 1, i)).collect();
    if b[0].is_empty() {
        return None;
    }
    let mut out = vec![Poly::new(); size + 1];

    for (i, a) in parent.coefficients.iter().enumerate() {
        let mut p = Poly::new();
        for (n, row) in a.iter().enumerate() {
            for (x, v) in row.iter().enumerate() {
                if !v.is_zero() {
                    p.insert((n, x), v.clone());
                }
            }
        }
        for (j, f) in b.iter().enumerate() {
            if i != j {
                p = multiply(&p, f);
            }
        }
        for (idx, poly) in [(i, multiply(&p, &entry(s, 0, i))), (i + 1, p)] {
            for ((n, x), v) in poly {
                if n > 16 || x > 16 {
                    return None;
                }
                let c = out[idx].entry((n, x)).or_default();
                if idx == i {
                    *c += v;
                } else {
                    *c -= v;
                }
            }
        }
    }
    pack(out)
}

// Form Newton coefficients in n first. The number of available x
// samples can decrease with n. Interpolate each resulting row in x.
fn fit(s: &Pencil, widths: &[usize]) -> Option<Law> {
    let d = s.constant.len();
    let cols: Vec<_> = (0..d).collect();
    let mut table = Vec::new();
    for (n, &width) in widths.iter().enumerate() {
        let mut row = vec![];
        for x in 0..width {
            row.push(state::minors(
                &state::observations(&s.specialize(x as i64)?, n),
                &cols,
            ));
        }
        table.push(row);
    }
    for step in 1..widths.len() {
        for n in (step..widths.len()).rev() {
            let (prior, rest) = table.split_at_mut(n);
            for (row, prev) in rest[0].iter_mut().zip(&prior[n - 1]) {
                for (v, w) in row.iter_mut().zip(prev) {
                    *v -= w;
                    if !(&*v % step).is_zero() {
                        return None;
                    }
                    *v /= step;
                }
            }
        }
    }
    let mut polys = vec![Poly::new(); d + 1];
    let mut basis = vec![Z::one()];
    for (n, row) in table.iter().enumerate() {
        for (k, p) in polys.iter_mut().enumerate() {
            let xs = state::interpolate(row.iter().map(|v| v[k].clone()).collect())?;
            for (j, c) in xs.into_iter().enumerate() {
                for (i, v) in basis.iter().enumerate() {
                    *p.entry((i, j)).or_default() += &c * v;
                }
            }
        }
        basis.push(Z::zero());
        for i in (1..basis.len()).rev() {
            basis[i] = &basis[i - 1] - &basis[i] * n;
        }
        basis[0] *= -(n as i64);
    }
    pack(polys)
}

impl Request {
    pub fn run(&self) -> Option<Vec<Option<Answer>>> {
        for (p, w) in &self.parents {
            w.check(p)?;
        }
        Some(
            self.tasks
                .iter()
                .map(|(s, index)| {
                    if !s.valid() {
                        return None;
                    }
                    let d = s.constant.len();
                    let (widths, computed) = match self.mode {
                        Mode::Full => {
                            let k = 1 + d * (d + 1) / 2;
                            (vec![k; k], None)
                        }
                        Mode::Adaptive => (vec![], state_law::fit(s)?.proof),
                        Mode::Predict | Mode::Compose => {
                            let (p, w) = self.parents.get((*index)?)?;
                            if !compatible(s, p) {
                                return None;
                            }
                            if matches!(self.mode, Mode::Predict) {
                                (predict(s, w)?, None)
                            } else {
                                (vec![], Some(transport(s, w)?))
                            }
                        }
                    };
                    let law = match computed {
                        Some(w) => w,
                        None if !widths.is_empty() => fit(s, &widths)?,
                        None => return None,
                    };
                    law.check(s)?;
                    Some(Answer { widths, law })
                })
                .collect(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use observation::Policy;

    fn mixed() -> Pencil {
        Pencil {
            constant: vec![
                vec![[1, 1], [-1, 1], [1, 1]],
                vec![[0, 0], [2, 1], [1, 0]],
                vec![[0, 0], [1, 0], [0, 1]],
            ],
            linear: vec![
                vec![[0, 0], [0, 0], [1, 0]],
                vec![[0, 0], [0, 1], [1, 0]],
                vec![[0, 0], [1, 0], [0, 0]],
            ],
        }
    }

    #[test]
    fn changing_direction_requires_more_than_a_fixed_basis() {
        let p = mixed();
        assert!(mixing::reduce(&p).is_none());
        let law = fit(&p, &[7; 7]);
        assert!(law.is_some());
        for mode in [Policy::Direct, Policy::Hidden, Policy::Share] {
            let r = observation::run(mode, &[p.clone(), p.clone()]);
            assert_eq!(r.laws, [law.clone(), law.clone()]);
            assert_eq!(r.builds, if mode == Policy::Share { 1 } else { 2 });
        }
    }

    #[test]
    fn reject_feedback_and_unobservable_systems() {
        let mut p = mixed();
        p.constant[1][0] = [1, 0];
        assert!(observation::run(Policy::Hidden, &[p.clone()]).laws[0].is_none());
        assert!(observation::run(Policy::Direct, &[p.clone()]).laws[0].is_some());
        for m in [&mut p.constant, &mut p.linear] {
            m[0][1..].fill([0, 0]);
        }
        assert!(observation::run(Policy::Direct, &[p]).laws[0].is_none());
    }

    #[test]
    fn basis_respects_limits_and_orientation() -> crate::Result<()> {
        let mut p = mixed();
        p.constant[0][1] = [2, -2];
        p.constant[0][2] = [3, -3];
        p.linear[0][2] = [0, 0];
        let ([[a, b], [c, d]], q) = mixing::reduce(&p).ok_or("missing basis")?;
        assert_eq!(a * d - b * c, 1);
        assert_eq!(q.constant[0][2], [0, 0]);
        assert_eq!(fit(&p, &[7; 7]), fit(&q, &[7; 7]));
        p.constant[0][1] = [9999, 0];
        p.constant[0][2] = [10000, 0];
        assert!(mixing::reduce(&p).is_none());
        Ok(())
    }

    #[test]
    fn zero_weights_and_nonrectangular_grid() -> crate::Result<()> {
        let mut p = mixed();
        p.constant[0][2] = [0, 0];
        p.linear[0][2] = [0, 0];
        p.linear[0][1] = [1, 0];
        let sub = |m: &verify::recurrence::Matrix| m[1..].iter().map(|r| r[1..].to_vec()).collect();
        let base = Pencil {
            constant: sub(&p.constant),
            linear: sub(&p.linear),
        };
        let law = fit(&base, &[4; 4]).ok_or("no parent")?;
        law.check(&base).ok_or("bad parent")?;
        let widths = predict(&p, &law).ok_or("no prediction")?;
        assert!(widths.windows(2).any(|r| r[0] > r[1]));
        let direct = transport(&p, &law).ok_or("no transport")?;
        direct.check(&p).ok_or("bad child")?;
        assert_eq!(fit(&p, &widths), Some(direct.clone()));
        assert_eq!(fit(&p, &[7; 7]), Some(direct));
        Ok(())
    }
}
