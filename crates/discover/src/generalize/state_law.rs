//! Lift independently checked state identities to a parameter law.
//! Previous certificates determine the next interpolation residual.
use super::state::{Policy, Task, search};
use num_bigint::BigInt as Z;
use num_traits::{One, Zero};
use serde::Serialize;
use verify::{
    recurrence::Identity,
    state_law::{Law, Pencil},
};

#[derive(Serialize)]
pub struct Fit {
    pub samples: Vec<Identity>,
    pub attempts: Vec<Option<Law>>,
    pub proof: Option<Law>,
}

// Add a Newton term that vanishes at each previous integer parameter.
fn update(polynomial: &mut Vec<Z>, x: usize, value: &Z, basis: &[Z]) -> Option<()> {
    let at = |p: &[Z]| p.iter().rev().fold(Z::zero(), |a, b| a * x + b);
    let delta = value - at(polynomial);
    let denom = at(basis);
    if denom.is_zero() || !(&delta % &denom).is_zero() {
        return None;
    }
    let c = delta / denom;
    polynomial.resize(basis.len(), Z::zero());
    for (v, b) in polynomial.iter_mut().zip(basis) {
        *v += b * &c;
    }
    while polynomial.last().is_some_and(Zero::is_zero) {
        polynomial.pop();
    }
    Some(())
}

pub fn fit(system: &Pencil) -> Option<Fit> {
    if !system.valid() {
        return None;
    }
    let r = system.constant.len();
    let limit = r * (r + 1) / 2;
    let mut law = Law {
        coefficients: vec![vec![]; r + 1],
    };
    let mut out = Fit {
        samples: vec![],
        attempts: vec![],
        proof: None,
    };
    let mut basis = vec![Z::one()];
    for x in 0..=limit {
        let matrix = system.specialize(x as i64)?;
        let proof = search(Task {
            matrix: matrix.clone(),
            policy: Policy::Static,
            parent: None,
        })?
        .proof?;
        proof.check(&matrix)?;
        // A lower-order relation makes all maximal minors vanish.
        // This is only a search hint. Replay checks the entire output.
        for (j, row) in law.coefficients.iter_mut().enumerate() {
            let terms = if proof.coefficients.len() == r + 1 {
                proof.coefficients[j].as_slice()
            } else {
                &[]
            };
            row.resize_with(terms.len().max(row.len()), Vec::new);
            for (k, p) in row.iter_mut().enumerate() {
                update(p, x, terms.get(k).unwrap_or(&Z::zero()), &basis)?;
            }
            while row.last().is_some_and(Vec::is_empty) {
                row.pop();
            }
        }
        out.samples.push(proof);
        if law.coefficients[r].is_empty() {
            out.attempts.push(None);
        } else {
            out.attempts.push(Some(law.clone()));
            if law.check(system).is_some() {
                let reduced = remove_content(&law)
                    .filter(|w| w.check(system).is_some())
                    .unwrap_or(law);
                *out.attempts.last_mut()? = Some(reduced.clone());
                out.proof = Some(reduced);
                break;
            }
        }
        basis.push(Z::zero());
        for i in (1..basis.len()).rev() {
            basis[i] = &basis[i - 1] - &basis[i] * x;
        }
        basis[0] *= -(x as i64);
    }
    Some(out)
}

// Compute the content in n across every shift and every power of x.
fn remove_content(law: &Law) -> Option<Law> {
    use expr::{Monomial, Poly, PolyLimits};
    use num_rational::BigRational;
    let limit = PolyLimits::default();
    let mut common = Poly::zero();
    let mut terms = vec![];
    for (j, row) in law.coefficients.iter().enumerate() {
        let columns = row.iter().map(Vec::len).max().unwrap_or(0);
        for k in 0..columns {
            let p = Poly::from_terms(
                row.iter()
                    .enumerate()
                    .filter_map(|(i, v)| {
                        let c = v.get(k)?;
                        if c.is_zero() {
                            return None;
                        }
                        let m = if i == 0 {
                            Monomial::one()
                        } else {
                            Monomial::from_powers([("n".into(), i as u32)].into())
                        };
                        Some((m, BigRational::from_integer(c.clone())))
                    })
                    .collect(),
            );
            if p.is_zero() {
                continue;
            }
            common = algebra::univariate_gcd(&common, &p, limit)?;
            if common.degree() == 0 {
                return None;
            }
            terms.push((j, k, p));
        }
    }
    let mut coefficients: Vec<Vec<Vec<Z>>> = vec![vec![]; law.coefficients.len()];
    for (j, k, p) in terms {
        let (q, r) = algebra::divide(&p, &common, limit)?;
        if !r.is_zero() {
            return None;
        }
        let row = &mut coefficients[j];
        for (m, c) in q.terms() {
            if !c.is_integer() {
                return None;
            }
            let i = m.degree() as usize;
            row.resize_with(row.len().max(i + 1), Vec::new);
            let v = &mut row[i];
            v.resize(v.len().max(k + 1), Z::zero());
            v[k] = c.to_integer();
        }
    }
    Some(Law { coefficients })
}

/// For S(n+1) = S(n) + X_0(n), replace each X_0 by a first difference.
/// Verify both the source identity and the result on the augmented state.
pub fn prefix(system: &Pencil, law: &Law) -> Option<(Pencil, Law)> {
    use verify::recurrence::Matrix;
    law.check(system)?;
    let extend = |m: &Matrix, one: i64| {
        let mut row = vec![[0, 0]; m.len() + 1];
        row[0] = [one, 0];
        row[1] = [one, 0];
        let mut out = vec![row];
        for r in m {
            let mut v = vec![[0, 0]];
            v.extend_from_slice(r);
            out.push(v);
        }
        out
    };
    let target = Pencil {
        constant: extend(&system.constant, 1),
        linear: extend(&system.linear, 0),
    };
    let mut coefficients: Vec<Vec<Vec<Z>>> = vec![vec![]; law.coefficients.len() + 1];
    for (j, row) in law.coefficients.iter().enumerate() {
        for (shift, sign) in [(j, -1), (j + 1, 1)] {
            let dst = &mut coefficients[shift];
            dst.resize_with(dst.len().max(row.len()), Vec::new);
            for (v, p) in dst.iter_mut().zip(row) {
                v.resize(v.len().max(p.len()), Z::zero());
                for (a, b) in v.iter_mut().zip(p) {
                    *a += b * sign;
                }
                while v.last().is_some_and(Zero::is_zero) {
                    v.pop();
                }
            }
            while dst.last().is_some_and(Vec::is_empty) {
                dst.pop();
            }
        }
    }
    let proof = Law { coefficients };
    proof.check(&target)?;
    Some((target, proof))
}

/// Find a polynomial vector in the kernel of the observation rows that
/// changes the following observation. Fix the separation at one while
/// solving over rationals, then clear all denominators together.
pub fn ambiguity(
    system: &Pencil,
    start: u32,
    length: usize,
) -> Option<verify::state_law::Ambiguity> {
    use num_rational::BigRational as Q;
    use num_traits::Signed;
    use verify::state_law::Ambiguity;
    if !system.valid() || length > 12 {
        return None;
    }
    let r = system.constant.len();
    for degree in 0..=4 {
        let unknowns = r * (degree + 1);
        let mut constraints = vec![];
        for x in 0..=(length + degree) as i64 {
            let m = system.specialize(x)?;
            let mut transition: Vec<Vec<Z>> = (0..r)
                .map(|i| (0..r).map(|j| Z::from(i == j)).collect())
                .collect();
            for step in 0..=length {
                let mut row = vec![];
                for coefficient in &transition[0] {
                    let mut c = coefficient.clone();
                    for _ in 0..=degree {
                        row.push(Q::from_integer(c.clone()));
                        c *= x;
                    }
                }
                row.push(if step == length { -Q::one() } else { Q::zero() });
                constraints.push(row);
                if step == length {
                    break;
                }
                let n = i64::from(start) + step as i64;
                transition = m
                    .iter()
                    .map(|source| {
                        (0..r)
                            .map(|j| {
                                source
                                    .iter()
                                    .zip(&transition)
                                    .map(|([a, b], t)| &t[j] * (*a + *b * n))
                                    .sum()
                            })
                            .collect()
                    })
                    .collect();
            }
        }
        let basis = algebra::rational_nullspace_basis(constraints, unknowns + 1)?;
        let Some(v) = basis.iter().find(|v| !v[unknowns].is_zero()) else {
            continue;
        };
        let values: Vec<_> = v[..unknowns].iter().map(|q| q / &v[unknowns]).collect();
        let mut separation = Z::one();
        for q in &values {
            let (mut a, mut b) = (separation.clone(), q.denom().clone());
            while !b.is_zero() {
                (a, b) = (b.clone(), a % b);
            }
            separation = separation / a.abs() * q.denom();
        }
        let difference = values
            .chunks(degree + 1)
            .map(|p| {
                let mut row: Vec<_> = p
                    .iter()
                    .map(|v| v.numer() * (&separation / v.denom()))
                    .collect();
                while row.last().is_some_and(Zero::is_zero) {
                    row.pop();
                }
                row
            })
            .collect();
        let proof = Ambiguity {
            difference,
            separation,
        };
        if proof.check(system, start, length).is_some() {
            return Some(proof);
        }
    }
    None
}

/// Search for matching lower and upper bounds. A missing counterexample
/// supplies no proof of uniqueness.
pub fn minimum(system: &Pencil, law: &Law) -> Option<verify::state_law::Minimum> {
    law.check(system)?;
    let order = law.coefficients.len() - 1;
    // For a fixed parameter the state dimension limits the number of
    // successive independent observations, but their indices can have gaps.
    let lead = law.coefficients.last()?;
    if lead.iter().any(|p| p.len() > 1) {
        return None;
    }
    for count in 1usize..=13 {
        let at = |n: usize| {
            lead.iter().rev().fold(Z::zero(), |acc, v| {
                acc * n + v.first().cloned().unwrap_or_default()
            })
        };
        if at(count.saturating_sub(order)).is_zero() {
            continue;
        }
        if count > order && !at(count - order - 1).is_zero() {
            continue;
        }
        if let Some(lower) = ambiguity(system, 0, count - 1) {
            let Some(startup) = (count..order)
                .map(|j| initial_row(system, count, j))
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            let answer = verify::state_law::Minimum {
                startup,
                count,
                upper: law.clone(),
                lower,
            };
            if answer.check(system).is_some() {
                return Some(answer);
            }
        }
    }
    None
}

/// Fit observation j from the first count observations. Solve for
/// polynomial coefficients jointly across all initial basis columns.
fn initial_row(system: &Pencil, count: usize, j: usize) -> Option<Vec<Vec<Z>>> {
    use num_rational::BigRational as Q;
    let r = system.constant.len();
    for d in 0..=2 * j {
        let width = count * (d + 1);
        let mut mat = vec![];
        for x in 0..=(j + d) as i64 {
            let m = system.specialize(x)?;
            for i in 0..r {
                let mut state: Vec<_> = (0..r).map(|k| Z::from(i == k)).collect();
                let mut row = vec![];
                for t in 0..j {
                    if t < count {
                        let mut power = state[0].clone();
                        for _ in 0..=d {
                            row.push(Q::from_integer(power.clone()));
                            power *= x;
                        }
                    }
                    state = m
                        .iter()
                        .map(|v| {
                            v.iter()
                                .zip(&state)
                                .map(|([a, b], c)| c * (*a + *b * t as i64))
                                .sum()
                        })
                        .collect();
                }
                row.push(Q::from_integer(-&state[0]));
                mat.push(row);
            }
        }
        let basis = algebra::rational_nullspace_basis(mat, width + 1)?;
        for v in basis.into_iter().filter(|v| !v[width].is_zero()) {
            let values: Vec<_> = v[..width].iter().map(|a| a / &v[width]).collect();
            if values.iter().all(Q::is_integer) {
                return Some(
                    values
                        .chunks(d + 1)
                        .map(|p| {
                            let mut row: Vec<_> = p.iter().map(Q::to_integer).collect();
                            while row.last().is_some_and(Zero::is_zero) {
                                row.pop();
                            }
                            row
                        })
                        .collect(),
                );
            }
        }
    }
    None
}
