//! Search for short linear combinations of harmonic and distribution identities.
pub mod cubic;
pub mod hyperbolic;
pub mod parameter;
pub mod square;
pub mod tangent;
pub mod trilog;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::harmonic::{Distribution, Proof, Sum};
fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}

fn solve(terms: &[Vec<Q>], goal: &[Q]) -> Option<Vec<Q>> {
    let n = terms.len();
    let m = goal
        .iter()
        .enumerate()
        .map(|(i, c)| terms.iter().map(|v| v[i].clone()).chain([-c]).collect())
        .collect();
    let mut v = algebra::rational_nullspace_basis(m, n + 1)?
        .into_iter()
        .find(|b| b[n].is_one())?;
    v.pop();
    Some(v)
}
fn reduce(goal: &[Q], power: i32, factors: &[usize]) -> Option<Vec<Distribution>> {
    if goal.iter().all(Zero::is_zero) {
        return Some(vec![]);
    }
    let mut columns = vec![];
    let mut parts = vec![];
    for &h in factors {
        let len = 12 / h;
        let part = Distribution {
            factor: h as u8,
            values: vec![Q::zero(); len],
        };
        columns.extend(distribution(h, power));
        parts.push(part);
        if let Some(coeff) = solve(&columns, goal) {
            let mut start = 0;
            for p in &mut parts {
                let end = start + p.values.len();
                p.values.clone_from_slice(&coeff[start..end]);
                start = end;
            }
            parts.retain(|p| p.values.iter().any(|v| !v.is_zero()));
            return Some(parts);
        }
    }
    None
}
pub fn search(s: &Sum) -> Option<Proof> {
    if s.power == 4 {
        return cubic::search(s, true);
    }
    if s.power == 3 {
        return tangent::search(s);
    }
    if s.inverse_square {
        return trilog::search(s);
    }
    if s.inverse && s.z < q(0) {
        return hyperbolic::search(s);
    }
    restricted(s, &[2, 3, 4, 6, 12])
}
fn restricted(s: &Sum, factors: &[usize]) -> Option<Proof> {
    let [r, h, j, t] = &s.weights;
    if !s.inverse {
        let mut goal = vec![h / q(2), q(0), q(0), -t, q(0), q(0), t * q(3) / q(4)];
        goal[match s.target.as_str() {
            "pi2" => 1,
            "zeta3" => 6,
            _ => return None,
        }] -= &s.multiple;
        let columns = [
            [6, -1, 0, 0, 0, 0, 0],
            [0, 0, 1, 0, 0, 0, -1],
            [0, 0, 0, -4, 4, 4, 3],
            [0, 0, 1, 2, 2, 2, 0],
        ]
        .map(|v| v.map(q).to_vec());
        let w = Proof::Parity {
            relations: solve(&columns, &goal)?.try_into().ok()?,
        };
        return w.check(s).map(|()| w);
    }
    let a = j / q(2);
    let b = h + &a;
    let c = r + &b;
    let mut sine = vec![];
    let mut cosine = vec![];
    if s.power == 2 {
        let (values, residual) = fourier(&s.z, &a, &b, &c, &s.multiple);
        sine = reduce(&values, 2, factors)?;
        cosine = reduce(&residual, 3, factors)?;
    }
    [3, 4, 6]
        .into_iter()
        .map(|divisor| Proof::Angle {
            divisor,
            split: [a.clone(), b.clone(), c.clone()],
            sine: sine.clone(),
            cosine: cosine.clone(),
        })
        .find(|w| w.check(s).is_some())
}

fn distribution(h: usize, power: i32) -> Vec<Vec<Q>> {
    let len = 12 / h;
    let mut columns = vec![];
    for residue in 0..len {
        let mut v = vec![Q::zero(); 12];
        for m in 1..=12 {
            if m % len == residue {
                v[m - 1] += q(1);
                if m <= len {
                    v[m * h - 1] -= q(h as i64).pow(power);
                }
            }
        }
        columns.push(v);
    }
    columns
}
fn fourier(z: &Q, a: &Q, b: &Q, c: &Q, multiple: &Q) -> (Vec<Q>, Vec<Q>) {
    let x = q(2) - q(4) * z;
    let (mut last, mut current) = (q(2), x.clone());
    let (mut prev, mut next) = (q(0), q(1));
    let mut values = vec![];
    let mut residual = vec![];
    for i in 1..=12 {
        let k = a - (a + b) * q(if i % 2 == 0 { 1 } else { -1 });
        values.push((c - &k) * &next);
        residual.push((q(2) * k - c) * (q(2) - &current) - multiple);
        (last, current) = (current.clone(), &x * current - last);
        (prev, next) = (next.clone(), &x * next - prev);
    }
    (values, residual)
}

/// Infer only the index changes used in verified parents. Project out
/// the proof coefficients before counting independent weight vectors.
pub fn reverse(parents: &[(Sum, Proof)]) -> Option<Vec<(Sum, Proof)>> {
    let mut factors = std::collections::BTreeSet::new();
    for (s, w) in parents {
        w.check(s)?;
        let Proof::Angle { sine, cosine, .. } = w else {
            return None;
        };
        if s.power != 2 {
            return None;
        }
        for p in sine.iter().chain(cosine) {
            if p.values.iter().any(|v| !v.is_zero()) {
                factors.insert(usize::from(p.factor));
            }
        }
    }
    let factors: Vec<_> = factors.into_iter().collect();
    let mut answers = vec![];
    for i in 1..=3 {
        let z = q(i) / q(4);
        let mut columns = vec![];
        for j in 0..4 {
            let mut v = [q(0), q(0), q(0), q(0)];
            v[j] = q(1);
            let [a, b, c, m] = v;
            let (mut x, y) = fourier(&z, &a, &b, &c, &m);
            x.extend(y);
            x.push(if i == 1 { q(0) } else { c });
            columns.push(x);
        }
        for &h in &factors {
            for p in 2..=3 {
                for v in distribution(h, p) {
                    let mut col = vec![q(0); 25];
                    let start = if p == 2 { 0 } else { 12 };
                    col[start..start + 12].clone_from_slice(&v);
                    columns.push(col);
                }
            }
        }
        let rows = (0..25)
            .map(|j| columns.iter().map(|v| v[j].clone()).collect())
            .collect();
        let kernel = algebra::rational_nullspace_basis(rows, columns.len())?;
        let Some(base) = kernel.iter().find(|v| !v[3].is_zero()) else {
            continue;
        };
        let mut independent = vec![];
        for v in &kernel {
            let mut w = v[..4].to_vec();
            if w[3].is_zero() {
                for (x, y) in w.iter_mut().zip(base) {
                    *x += y;
                }
            }
            let m = w[3].clone();
            for x in &mut w {
                *x /= &m;
            }
            independent.push(w.clone());
            if algebra::rank(independent.clone())? != independent.len() {
                independent.pop();
                continue;
            }
            let [a, b, c, _]: [Q; 4] = w.try_into().ok()?;
            let goal = Sum {
                inverse_square: false,
                inverse: true,
                z: z.clone(),
                power: 2,
                weights: [c - &b, b - &a, q(2) * a, q(0)],
                target: "zeta3".into(),
                multiple: q(1),
            };
            let proof = restricted(&goal, &factors)?;
            answers.push((goal, proof));
        }
    }
    Some(answers)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn distribution_is_bound_to_the_angle_and_parent() -> crate::Result<()> {
        let mut g = Sum {
            inverse_square: false,
            inverse: true,
            z: q(1) / q(4),
            power: 2,
            weights: [q(0), q(2), q(1), q(0)],
            target: "zeta3".to_string(),
            multiple: q(5) / q(3),
        };
        let w = search(&g).ok_or("no harmonic proof")?;
        let out = reverse(&[(g.clone(), w.clone())]).ok_or("no reverse proof")?;
        assert_eq!(out.len(), 4);
        for (s, p) in out {
            assert!(p.check(&s).is_some());
        }
        g.z = q(3) / q(4);
        assert!(reverse(&[(g, w)]).is_none());
        Ok(())
    }

    #[test]
    fn parity_checks_signed_sums() -> crate::Result<()> {
        let mut g = Sum {
            inverse_square: false,
            inverse: false,
            z: q(1) / q(2),
            power: 1,
            weights: [q(0), q(0), q(0), q(1)],
            target: "zeta3".to_string(),
            multiple: q(5) / q(8),
        };
        let w = search(&g).ok_or("no parity proof")?;
        g.weights[3] = q(-1);
        assert!(w.check(&g).is_none());
        Ok(())
    }
}
