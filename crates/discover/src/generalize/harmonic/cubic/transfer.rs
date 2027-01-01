//! Learn order limits from one checked harmonic pair. No catalog access.
use super::{Proof, Sum, Term, Witness, inv, md, pow, witness};
use serde::{Deserialize, Serialize};
use verify::harmonic::cubic::Identity;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Job {
    pub order: u8,
    pub parent: Option<(Sum, Proof)>,
    pub policy: Policy,
}
#[derive(Clone, Copy, Deserialize)]
pub enum Policy {
    Full,
    Strict,
    Extend,
}

#[derive(Serialize)]
pub struct Report {
    pub terms: usize,
    pub rank: usize,
    pub limits: [[u8; 4]; 3],
    pub outputs: Vec<Outcome>,
}

#[derive(Serialize)]
pub enum Outcome {
    Inconsistent,
    Reconstruction,
    Rejected,
    Accepted(Identity, Witness),
}

fn counts(term: &Term, d: u8) -> [u8; 4] {
    let mut row = [0; 4];
    for &a in &term.atoms {
        row[(a / d) as usize] += 1 + a % d;
    }
    row
}

fn limits(job: &Job) -> Option<[[u8; 4]; 3]> {
    let d = job.order;
    if !(1..=5).contains(&d) {
        return None;
    }
    if matches!(job.policy, Policy::Full) {
        return Some([[d; 4]; 3]);
    }
    let (s, p) = job.parent.as_ref()?;
    p.check(s)?;
    let Proof::Cubic(parent) = p else {
        return None;
    };
    let mut caps = [[0; 4]; 3];
    for t in &parent.terms {
        for (cap, w) in caps[t.pole as usize].iter_mut().zip(counts(t, 3)) {
            *cap = (*cap).max(w);
        }
    }
    if matches!(job.policy, Policy::Extend) {
        for (i, row) in caps.iter_mut().enumerate() {
            for c in row {
                if *c == 3 - u8::from(i != 0) {
                    *c = d;
                }
            }
        }
    }
    Some(caps)
}

pub(super) fn basis(d: u8, limits: &[[u8; 4]; 3]) -> Vec<Term> {
    fn emit(out: &mut Vec<Term>, atoms: &mut Vec<u8>, left: u8, d: u8, limits: &[[u8; 4]; 3]) {
        for pole in 0..=if left == 0 { 0 } else { 2 } {
            let t = Term {
                atoms: atoms.clone(),
                pole,
                coefficient: 0,
            };
            if counts(&t, d)
                .iter()
                .zip(limits[pole as usize])
                .all(|(&n, cap)| n <= cap)
            {
                out.push(t);
            }
        }
        for atom in atoms.last().copied().unwrap_or(0)..4 * d {
            let w = atom % d + 1;
            if w <= left {
                atoms.push(atom);
                emit(out, atoms, left - w, d, limits);
                atoms.pop();
            }
        }
    }
    let mut out = vec![];
    emit(&mut out, &mut vec![], d, d, limits);
    out
}

fn eval(terms: &[Term], d: usize, h: &[[i64; 5]], m: usize, k: usize) -> (Vec<i64>, Vec<i64>) {
    let v = m + k;
    let u = m + v;
    let r = md((m + u) as i64 * inv(2 * u as i64));
    let rate = md(v as i64 * inv(u as i64));
    let pole = [0, rate, md(rate * rate)];
    let mut divisor = [1; 6];
    let iv = inv(v as i64);
    for j in 1..=d {
        divisor[j] = md(divisor[j - 1] * iv);
    }
    let sums = [h[m - 1], h[k], h[u - 1], h[v - 1]];
    terms
        .iter()
        .map(|term| {
            let mut t = 1;
            let mut rem = d;
            for &a in &term.atoms {
                let a = usize::from(a);
                t = md(t * sums[a / d][a % d]);
                rem -= 1 + a % d;
            }
            t = md(t * divisor[rem]);
            if term.pole == 0 {
                (t, md(t * r))
            } else {
                (0, md(t * pole[term.pole as usize]))
            }
        })
        .unzip()
}

// Fit the two boundary columns together. The first is the alternating
// series. The second uses the split path for the same order.
fn samples(terms: &[Term], order: u8) -> Vec<Vec<i64>> {
    let d = usize::from(order);
    let side = (terms.len() + 32).isqrt() + 4;
    let mut h = vec![[0; 5]; 3 * side + 40];
    for i in 1..h.len() {
        let t = inv(i as i64);
        for j in 0..d {
            h[i][j] = md(h[i - 1][j] + pow(t, j as i64 + 1));
        }
    }
    let mut matrix = vec![];
    for m in 1..=side {
        for k in 0..side {
            let u = (2 * m + k) as i64;
            let v = (m + k) as i64;
            let n = md((m * m) as i64 * v * inv(u * (u + 1) * (v + 1)));
            let a = md(-((k + 1) as i64) * v * inv(u * (v + 1)));
            let (y, g) = eval(terms, d, &h, m, k);
            let down = eval(terms, d, &h, m + 1, k).0;
            let across = eval(terms, d, &h, m, k + 1).1;
            let mut row = (0..terms.len())
                .map(|i| md(n * down[i] - y[i] - a * across[i] + g[i]))
                .collect::<Vec<_>>();
            row.extend([0, 0]);
            matrix.push(row);
        }
    }
    let mut elementary = [0; 6];
    elementary[0] = 1;
    for m in 1..=24 {
        let t = inv(m as i64);
        let mut row = eval(terms, d, &h, 1, m - 1).0;
        let mut split = 0;
        for (j, &e) in elementary[..=d].iter().enumerate() {
            let c = if j % 2 == 0 { 1 } else { -1 } * (1 + i64::from(j == d));
            split = md(split + c * e * pow(t, (d - j) as i64));
        }
        row.extend([pow(t, d as i64), split]);
        matrix.push(row);
        for j in (1..=d).rev() {
            elementary[j] = md(elementary[j] + t * elementary[j - 1]);
        }
    }
    matrix
}

pub fn run(job: &Job) -> Option<Report> {
    let limits = limits(job)?;
    let terms = basis(job.order, &limits);
    let n = terms.len();
    let (rows, pivots) = super::eliminate(samples(&terms, job.order), n);
    let rank = pivots.len();
    let mut outputs = vec![];
    for col in 0..2 {
        if rows[rank..].iter().any(|r| r[n + col] != 0) {
            outputs.push(Outcome::Inconsistent);
            continue;
        }
        let mut v = vec![0; n + 1];
        for (i, &p) in pivots.iter().enumerate() {
            v[p] = rows[i][n + col];
        }
        v[n] = col as i64;
        let result = match witness(&terms, &v) {
            Some(Proof::Cubic(w)) => match w.identity(job.order) {
                Some(goal) => Outcome::Accepted(goal, w),
                None => Outcome::Rejected,
            },
            _ => Outcome::Reconstruction,
        };
        outputs.push(result);
    }
    Some(Report {
        terms: n,
        rank,
        limits,
        outputs,
    })
}

#[cfg(test)]
mod tests {
    use super::super::{generator, shift};
    use super::*;
    use crate::generalize::harmonic::q;
    use verify::wz::{Goal, Kernel, Proof as Wz};

    fn fit(order: u8) -> crate::Result<[(Identity, Witness); 2]> {
        let r = run(&Job {
            order,
            parent: None,
            policy: Policy::Full,
        })
        .ok_or("fit")?;
        let mut pairs = vec![];
        for o in r.outputs {
            let Outcome::Accepted(g, w) = o else {
                return Err("miss".into());
            };
            pairs.push((g, w));
        }
        pairs.try_into().map_err(|_| "wrong size".into())
    }

    #[test]
    fn extrapolate_from_two_orders() -> crate::Result<()> {
        let [_, one] = fit(1)?;
        let [_, two] = fit(2)?;
        let mut parents = [one, two];
        let (g, law) = generator::learn(&parents).ok_or("infer")?;
        let [_, third] = fit(3)?;
        assert_eq!(generator::predict(&law, 3).ok_or("expand")?.0, third.0);
        let mut bad = law.clone();
        bad.slopes[0] += 1;
        let mut wrong = g.clone();
        wrong.slope += 1;
        assert!(bad.check(&wrong).is_none());
        parents[0].1.split += 1;
        assert!(generator::learn(&parents).is_none());
        assert!(generator::predict(&law, 0).is_none());
        Ok(())
    }

    #[test]
    fn shift_uses_a_valid_parent() -> crate::Result<()> {
        let pair = crate::generalize::wz::fit(Kernel::Factorial {
            n: 1,
            k: -1,
            linear: true,
        })
        .ok_or("parent")?;
        let goal = Goal {
            order: 2,
            alternating: false,
            weights: [q(3) / q(2), q(0)],
            multiple: q(1) / q(12),
        };
        let mut parent = (goal, Wz { pairs: vec![pair] });
        let hits = shift::generate(&parent, &[1, 2]).ok_or("shift")?;
        assert_eq!(hits.len(), 3);
        assert_eq!(hits[0].2, fit(1)?[0].0);
        assert_eq!(hits[2].2, fit(2)?[0].0);
        let mut damaged = hits[1].3.clone();
        damaged.terms[0].pole = 255;
        assert!(damaged.replay(&hits[1].2).is_none());
        assert!(hits[1].3.replay(&hits[2].2).is_none());
        assert!(shift::generate(&parent, &[2, 2]).is_none());
        parent.1.pairs[0].coefficients[3] += q(1);
        assert!(shift::generate(&parent, &[2]).is_none());
        Ok(())
    }
}
