//! Recover both linear weights and a telescoping multiplier from term ratios.
pub mod origin;
use num_rational::BigRational as Q;
use num_traits::Zero;
use verify::inverse_pi::{Goal, Kernel, Proof};
fn q(i: i64) -> Q {
    Q::from_integer(i.into())
}
pub fn infer(kernel: Kernel) -> Option<(Goal, Proof)> {
    match kernel {
        Kernel::ShiftedThird => {
            let x = discover_third()?
                .into_iter()
                .find(|x| &x.rate * q(16) == q(-9) && &x.normalization * q(4) == q(1))?;
            let goal = Goal {
                kernel,
                weights: x.weights,
                multiple: (q(4) + q(2) * &x.proof.shift + x.proof.extra.get(1)?) / q(18),
            };
            x.proof.check(&goal)?;
            return Some((goal, x.proof));
        }
        Kernel::PositiveCube => return periodic(kernel, 4, 16, 1),
        Kernel::AlternatingCube => return periodic(kernel, -8, 32, 2),
        _ => {}
    }
    let (den, divisor) = match kernel {
        Kernel::Third => (2, 2),
        Kernel::Quarter => (9, 3),
        _ => return None,
    };
    let hit = discover_limit(kernel)?
        .into_iter()
        .find(|x| &x.rate * q(den) == q(1) && x.normalization == q(1))?;
    let goal = Goal {
        kernel,
        weights: hit.weights,
        multiple: &hit.proof.shift / q(divisor),
    };
    hit.proof.check(&goal)?;
    Some((goal, hit.proof))
}

fn limit_equations(kernel: Kernel) -> Option<Vec<Vec<Q>>> {
    let mut rows = vec![];
    for n in 0..5i64 {
        for k in 0..5i64 {
            let (u, v, den) = match kernel {
                Kernel::Third => {
                    let shared = q(2 * n + 2 * k + 1) / q(2 * (1 + n + k));
                    (
                        &shared * q(3 * n + 1) * q(3 * n + 2) / q(9 * (1 + n) * (1 + n + 2 * k)),
                        shared * q(4 * (3 * k + 1) * (3 * k + 2))
                            / q(9 * (1 + n + 2 * k) * (2 + n + 2 * k)),
                        1,
                    )
                }
                Kernel::Quarter => {
                    let shared =
                        q(4 * n + 6 * k + 1) * q(4 * n + 6 * k + 3) / q((1 + n + k).pow(2));
                    (
                        &shared * q(2 * n + 1) / q(32 * (1 + n)),
                        shared * q(4 * n + 6 * k + 5) / q(108 * (1 + 2 * k)),
                        0,
                    )
                }
                _ => return None,
            };
            let here = q(n) / q(1 + 2 * k + den * n);
            let next = -u * q(n + 1) / q(1 + 2 * k + den * (n + 1));
            rows.push(vec![
                -q(1),
                -q(n),
                -q(k),
                v.clone(),
                &v * q(n),
                v * q(k + 1),
                here.clone(),
                &here * q(n),
                here * q(k),
                next.clone(),
                &next * q(n + 1),
                next * q(k),
            ]);
        }
    }
    Some(rows)
}

pub fn discover_limit(kernel: Kernel) -> Option<Vec<Candidate>> {
    let basis = paired(limit_equations(kernel)?, 3, 3)?;
    Some(
        rates(&basis, 3, 3)?
            .into_iter()
            .filter_map(|r| recover(&basis, r, 3, 3))
            .collect(),
    )
}

pub fn search(goal: &Goal) -> Option<Proof> {
    let (_, mut p) = infer(goal.kernel)?;
    let scale = &goal.weights[0];
    if scale.is_zero() {
        return None;
    }
    p.shift *= scale;
    for t in p.flux.iter_mut().chain(&mut p.extra) {
        *t *= scale;
    }
    p.check(goal)?;
    Some(p)
}
// Build the ratios from the separate rising factorials. Fit the
// coefficients of R and the quadratic part of S in the same system.
fn equations() -> Vec<Vec<Q>> {
    let mut rows = vec![];
    for n in 0..5i64 {
        for k in 0..5i64 {
            let u = q(2 * n + 1 - 2 * k) / q(2 * (n + 1)) * q(2 * n + 1 + 2 * k)
                / q(2 * (n + k + 1))
                * q(2 * n + 1 + 6 * k)
                / q(2 * (n + 2 * k + 1));
            let mut v = q(3 * (6 * k + 1) * (6 * k + 5)) / q(4 * (k + 1).pow(2));
            v *= q(2 * k + 1 + 2 * n) / q(2 * k + 1 - 2 * n);
            for j in [1, 3, 5] {
                v *= q(6 * k + 2 * n + j) / q(6 * k + j);
            }
            v *= q(k + 1) / q(n + k + 1);
            for j in [1, 2] {
                v *= q(2 * k + j) / q(n + 2 * k + j);
            }
            // Split coefficients into R, alpha R, P and z P. The two
            // unknown scales occur only in the proportionality tests.
            let mut row = vec![-q(1), -q(n), -q(k), v.clone(), &v * q(n), &v * q(k + 1)];
            let term = |m| q(m) / q((2 * k + 1 - 2 * m) * (m + 2 * k + 1));
            let basis = |m| [1, m, k, m * m, m * k, k * k];
            row.extend(basis(n).map(|x| term(n) * q(x)));
            row.extend(basis(n + 1).map(|x| -&u * term(n + 1) * q(x)));
            rows.push(row);
        }
    }
    rows
}

// Any relation on R holds on alpha R as well. This reduces the
// dimension before we impose the nonlinear proportionality conditions.
#[cfg(test)]
fn reduce(mut rows: Vec<Vec<Q>>) -> Option<Vec<Vec<Q>>> {
    let basis = algebra::rational_nullspace_basis(rows.clone(), 18)?;
    let projection = basis.iter().map(|x| x[..3].to_vec()).collect();
    for r in algebra::rational_nullspace_basis(projection, 3)? {
        let mut constraint = vec![q(0); 18];
        constraint[3..6].clone_from_slice(&r);
        rows.push(constraint);
    }
    algebra::rational_nullspace_basis(rows, 18)
}

// Use the same paired blocks for a second product with a rational weight.
fn third_equations() -> Vec<Vec<Q>> {
    let mut rows = vec![];
    for n in 0..7i64 {
        for k in 0..7i64 {
            let u = q(2 * n + 1 - 2 * k) / q(2 * n + 1) * q(2 * n + 1 + 6 * k) / q(2 * (n + 1))
                * q(3 * n + 3 * k + 1)
                / q(3 * (n + k + 1))
                * q(3 * n + 3 * k + 2)
                / q(3 * (n + 3 * k + 1));
            // The free normalization here is the multiplier of D(1/6,k).
            let mut v = q((6 * k + 1) * (6 * k + 5)) / q(36 * (k + 1).pow(2));
            v *= q(2 * k + 1) / q(2 * k + 1 - 2 * n);
            for j in [1, 3, 5] {
                v *= q(6 * k + 2 * n + j) / q(6 * k + j);
            }
            for j in [1, 2] {
                v *= q(3 * k + 3 * n + j) / q(3 * k + j);
            }
            v *= q(k + 1) / q(n + k + 1);
            for j in [1, 2, 3] {
                v *= q(3 * k + j) / q(n + 3 * k + j);
            }
            let weight = |j| {
                [
                    q(1),
                    q(n),
                    q(j) / q(2 * n + 1),
                    q(n * j) / q(2 * n + 1),
                    q(j * j) / q(2 * n + 1),
                ]
            };
            let mut row = weight(k).map(|x| -x).to_vec();
            row.extend(weight(k + 1).map(|x| &v * x));
            for (m, scale) in [(n, q(1)), (n + 1, -u)] {
                let term =
                    scale * q(m) / q((2 * k + 1 - 2 * m) * (m + 3 * k + 1) * (m + 3 * k + 2));
                for degree in 0..=3 {
                    for j in 0..=degree {
                        row.push(&term * q(m.pow(degree - j) * k.pow(j)));
                    }
                }
            }
            rows.push(row);
        }
    }
    rows
}

// A relation in either coefficient block must also hold in its
// nonzero scalar multiple. Work in coordinates of the initial basis.
fn paired(rows: Vec<Vec<Q>>, r: usize, p: usize) -> Option<Vec<Vec<Q>>> {
    let width = 2 * (r + p);
    let basis = algebra::rational_nullspace_basis(rows, width)?;
    let mut constraints = vec![];
    for (a, b, len) in [
        (0, r, r),
        (r, 0, r),
        (2 * r, 2 * r + p, p),
        (2 * r + p, 2 * r, p),
    ] {
        let projection = basis.iter().map(|x| x[a..a + len].to_vec()).collect();
        for rel in algebra::rational_nullspace_basis(projection, len)? {
            constraints.push(
                basis
                    .iter()
                    .map(|x| {
                        x[b..b + len]
                            .iter()
                            .zip(&rel)
                            .map(|(v, w)| v * w)
                            .sum::<Q>()
                    })
                    .collect(),
            );
        }
    }
    let null = algebra::rational_nullspace_basis(constraints, basis.len())?;
    Some(
        null.iter()
            .map(|v| {
                (0..width)
                    .map(|j| basis.iter().zip(v).map(|(x, c)| &x[j] * c).sum())
                    .collect()
            })
            .collect(),
    )
}

// With two free coordinates a two by two determinant gives a quadratic.
fn rates(basis: &[Vec<Q>], r: usize, p: usize) -> Option<Vec<Q>> {
    use verify::UniPoly as P;
    if let [x] = basis {
        return (0..p)
            .find(|&i| !x[2 * r + i].is_zero())
            .map(|i| vec![&x[2 * r + p + i] / &x[2 * r + i]]);
    }
    if basis.len() != 2 {
        return None;
    }
    let entry = |i: usize, j: usize| {
        P::from_coeffs(vec![
            basis[j][2 * r + p + i].clone(),
            -basis[j][2 * r + i].clone(),
        ])
    };
    for i in 0..p {
        for j in i + 1..p {
            let det = entry(i, 0)
                .mul(&entry(j, 1))
                .ok()?
                .sub(&entry(i, 1).mul(&entry(j, 0)).ok()?);
            let [c, b, a] = det.coeffs.as_slice() else {
                continue;
            };
            let disc = b * b - q(4) * a * c;
            if disc < q(0) {
                return None;
            }
            let root = Q::new(disc.numer().sqrt(), disc.denom().sqrt());
            if root.pow(2) != disc {
                return None;
            }
            return Some(vec![(-b - &root) / (q(2) * a), (-b + root) / (q(2) * a)]);
        }
    }
    None
}
#[derive(serde::Serialize)]
pub struct Candidate {
    pub rate: Q,
    pub normalization: Q,
    pub weights: [Q; 2],
    pub proof: Proof,
}
fn recover(basis: &[Vec<Q>], rate: Q, r: usize, p: usize) -> Option<Candidate> {
    if rate.is_zero() || rate <= q(-1) || rate >= q(1) {
        return None;
    }
    let constraints = (0..p)
        .map(|i| {
            basis
                .iter()
                .map(|x| &x[2 * r + p + i] - &rate * &x[2 * r + i])
                .collect()
        })
        .collect();
    let null = algebra::rational_nullspace_basis(constraints, basis.len())?;
    let [coeffs] = null.as_slice() else {
        return None;
    };
    let value = |i: usize| basis.iter().zip(coeffs).map(|(x, c)| &x[i] * c).sum::<Q>();
    let anchor = value(0);
    if anchor.is_zero() {
        return None;
    }
    let get = |i| value(i) / &anchor;
    let normalization = get(r);
    if normalization <= q(0) || !(0..r).all(|j| get(r + j) == &normalization * get(j)) {
        return None;
    }
    Some(Candidate {
        rate,
        normalization,
        weights: [get(0), get(1)],
        proof: Proof {
            shift: get(2),
            flux: (2 * r..2 * r + p).map(get).collect(),
            extra: (3..r).map(get).collect(),
        },
    })
}

pub fn discover_rates() -> Option<Vec<Candidate>> {
    let basis = paired(equations(), 3, 6)?;
    rates(&basis, 3, 6)?
        .into_iter()
        .map(|r| recover(&basis, r, 3, 6))
        .collect()
}

pub fn discover_third() -> Option<Vec<Candidate>> {
    let basis = paired(third_equations(), 5, 10)?;
    Some(
        rates(&basis, 5, 10)?
            .into_iter()
            .filter_map(|z| recover(&basis, z, 5, 10))
            .collect(),
    )
}

// Only after recovering the rates do we select an analytic rule.
fn periodic(kernel: Kernel, rate: i64, scale: i64, factor: i64) -> Option<(Goal, Proof)> {
    let candidate = discover_rates()?
        .into_iter()
        .find(|x| &x.rate * q(rate) == q(1) && &x.normalization * q(scale) == q(1))?;
    let proof = candidate.proof;
    let goal = Goal {
        kernel,
        weights: candidate.weights,
        multiple: (q(2) + &proof.shift) / q(2 * factor),
    };
    proof.check(&goal)?;
    Some((goal, proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn recover_both_rates_from_one_product() -> crate::Result<()> {
        let mut rows = equations();
        assert_eq!(
            algebra::rational_nullspace_basis(rows.clone(), 18)
                .ok_or("basis")?
                .len(),
            4
        );
        rows.reverse();
        let basis = reduce(rows.clone()).ok_or("reduced basis")?;
        assert_eq!(basis.len(), 3);
        let basis = paired(rows, 3, 6).ok_or("paired")?;
        assert_eq!(basis.len(), 2);
        let mut pair = rates(&basis, 3, 6).ok_or("roots")?;
        pair.sort();
        assert_eq!(pair, [q(-1) / q(8), q(1) / q(4)]);
        for (z, den) in pair.into_iter().zip([32, 16]) {
            let hit = recover(&basis, z, 3, 6).ok_or("no solution")?;
            assert_eq!(hit.normalization, q(1) / q(den));
            assert_eq!(hit.weights, [q(1), q(6)]);
        }
        assert!(recover(&basis, q(0), 3, 6).is_none());
        assert!(recover(&basis, q(1) / q(2), 3, 6).is_none());
        Ok(())
    }
    #[test]
    fn transferred_search_excludes_divergent_root() -> crate::Result<()> {
        let rows = third_equations();
        assert_eq!(
            algebra::rational_nullspace_basis(rows.clone(), 30)
                .ok_or("basis")?
                .len(),
            7
        );
        let basis = paired(rows, 5, 10).ok_or("paired")?;
        assert_eq!(basis.len(), 2);
        let mut pair = rates(&basis, 5, 10).ok_or("roots")?;
        pair.sort();
        assert_eq!(pair, [q(-9) / q(16), q(27) / q(16)]);
        assert!(recover(&basis, pair[1].clone(), 5, 10).is_none());
        let hit = recover(&basis, pair[0].clone(), 5, 10).ok_or("missing candidate")?;
        assert_eq!(hit.normalization, q(1) / q(4));
        assert_eq!(hit.proof.extra, [q(16), q(6)]);
        Ok(())
    }
    #[test]
    fn limit_products_exclude_second_quarter_rate() -> crate::Result<()> {
        for (kernel, expected) in [
            (Kernel::Third, vec![q(-4), q(1) / q(2)]),
            (Kernel::Quarter, vec![q(1) / q(9)]),
        ] {
            let rows = limit_equations(kernel).ok_or("equations")?;
            let basis = paired(rows, 3, 3).ok_or("no basis")?;
            let mut roots = rates(&basis, 3, 3).ok_or("roots")?;
            roots.sort();
            assert_eq!(roots, expected);
            assert!(recover(&basis, q(1) / q(81), 3, 3).is_none());
        }
        Ok(())
    }
    #[test]
    fn blind_fit_and_mutations() -> crate::Result<()> {
        for kernel in [
            Kernel::Third,
            Kernel::Quarter,
            Kernel::ShiftedThird,
            Kernel::AlternatingCube,
            Kernel::PositiveCube,
        ] {
            let (g, p) = infer(kernel).ok_or("no fit")?;
            assert!(search(&g).is_some());
            let mut scaled = g.clone();
            scaled.weights = scaled.weights.map(|x| x * q(-3));
            scaled.multiple *= q(-3);
            assert!(search(&scaled).is_some());
            for i in 0..p.flux.len() {
                let mut bad = p.clone();
                bad.flux[i] += q(1);
                assert!(bad.check(&g).is_none());
            }
            let mut truncated = p.clone();
            truncated.flux.pop();
            assert!(truncated.check(&g).is_none());
            let mut other = g.clone();
            other.kernel = if kernel == Kernel::Third {
                Kernel::Quarter
            } else {
                Kernel::Third
            };
            assert!(p.check(&other).is_none());
            other = g.clone();
            other.weights[1] += q(1);
            assert!(search(&other).is_none());
            other = g.clone();
            other.multiple = q(0);
            assert!(p.check(&other).is_none());
        }
        Ok(())
    }
}
