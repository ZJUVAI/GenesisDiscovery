//! Choose one pole per integer translation class and fit the boundary.
use super::{P, Q, multiplicity};
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;
use verify::series_product::residual::{Goal, Proof};

pub fn infer(goal: &Goal) -> Option<Proof> {
    let (z, [u, v]) = goal;
    if z.is_zero()
        || z.abs() >= Q::one()
        || [u, v]
            .iter()
            .any(|p| p.coeffs.len() > 17 || p.coeffs.last().is_none_or(Zero::is_zero))
        || !v.is_nonzero_from(1)
    {
        return None;
    }
    let mut principal = BTreeSet::new();
    let mut differences = BTreeSet::new();
    for r in -11i8..=24 {
        let count = multiplicity(v, &Q::new((-r).into(), 12.into()));
        if count > 8 {
            return None;
        }
        for m in 1..=count as u8 {
            let mut j = r;
            while j > 0 {
                j -= 12;
                differences.insert((j, m));
            }
            principal.insert((j, m));
        }
    }
    let terms = principal.len() + differences.len();
    let polys = (u.degree() + 1).saturating_sub(v.degree());
    let size = terms + polys;
    if terms > 32 || size == 0 {
        return None;
    }
    let mut grid = Vec::new();
    for i in 1..=size as i64 {
        let at = |n: i64, r: i8, m: u8| {
            Q::new(12.into(), (12 * n + i64::from(r)).into()).pow(i32::from(m))
        };
        let mut row: Vec<Q> = principal.iter().map(|&(r, m)| at(i, r, m)).collect();
        row.extend(
            differences
                .iter()
                .map(|&(r, m)| z * at(i + 1, r, m) - at(i, r, m)),
        );
        row.extend((0..polys).map(|j| {
            z * Q::from_integer((i + 1).into()).pow(j as i32)
                - Q::from_integer(i.into()).pow(j as i32)
        }));
        row.push(-u.eval_i64(i) / v.eval_i64(i));
        grid.push(row);
    }
    let space = algebra::rational_nullspace_basis(grid, size + 1)?;
    let [a] = space.as_slice() else {
        return None;
    };
    if a[size].is_zero() {
        return None;
    }
    let coeff = |j: usize| &a[j] / &a[size];
    let atoms = |keys: &BTreeSet<(i8, u8)>, start: usize| {
        keys.iter()
            .enumerate()
            .filter_map(|(j, &(r, m))| {
                let c = coeff(start + j);
                (!c.is_zero()).then_some((r, m, c))
            })
            .collect::<Vec<_>>()
    };
    let boundary = atoms(&differences, principal.len());
    let polynomial = P::from_coeffs((terms..size).map(coeff).collect());
    let endpoint = -polynomial.eval_i64(1)
        - boundary
            .iter()
            .map(|(r, m, c)| c * Q::new(12.into(), (12 + i64::from(*r)).into()).pow(i32::from(*m)))
            .sum::<Q>();
    let proof = Proof {
        residual: atoms(&principal, 0),
        boundary,
        polynomial,
        endpoint,
    };
    proof.check(goal)?;
    Some(proof)
}

use verify::series_product::residual::Group;

pub fn group(goals: &[Goal]) -> Option<Group> {
    let n = goals.len();
    if n == 0 || n > 64 {
        return None;
    }
    let proofs = goals.iter().map(infer).collect::<Option<Vec<_>>>()?;
    let w = reduce(goals, proofs, &vec![1; n])?;
    w.check(goals)?;
    Some(w)
}

use verify::series_product::residual::Blocks;

pub fn align(goals: &[Goal], limit: u8) -> Option<Blocks> {
    if goals.is_empty() || goals.len() > 64 || !(1..=16).contains(&limit) {
        return None;
    }
    let proofs = goals.iter().map(infer).collect::<Option<Vec<_>>>()?;
    let powers: Vec<_> = goals
        .iter()
        .map(|g| {
            (1..=limit)
                .map(|d| g.0.pow(i32::from(d)))
                .collect::<Vec<_>>()
        })
        .collect();
    let mut steps = vec![0u8; goals.len()];
    // Use the smallest common power for the largest available set.
    while steps.contains(&0) {
        let mut candidates = std::collections::BTreeMap::new();
        for (i, seq) in powers.iter().enumerate() {
            if steps[i] == 0 {
                for (j, q) in seq.iter().enumerate() {
                    candidates
                        .entry(q)
                        .or_insert_with(Vec::new)
                        .push((i, (j + 1) as u8));
                }
            }
        }
        let chosen = candidates.into_values().max_by_key(|v| {
            (
                v.len(),
                std::cmp::Reverse(v.iter().map(|x| usize::from(x.1)).sum::<usize>()),
            )
        })?;
        for (i, d) in chosen {
            steps[i] = d;
        }
    }
    let group = reduce(goals, proofs, &steps)?;
    let result = Blocks { steps, group };
    result.check(goals)?;
    Some(result)
}

fn reduce(goals: &[Goal], proofs: Vec<Proof>, steps: &[u8]) -> Option<Group> {
    let n = goals.len();
    let mut rows = std::collections::BTreeMap::new();
    for (i, p) in proofs.iter().enumerate() {
        let d = i32::from(steps[i]);
        let z = &goals[i].0;
        let common = z.pow(d);
        for (r, m, c) in &p.residual {
            let root = Q::new((-i32::from(*r)).into(), 12.into());
            let mut weight = c * Q::new(1.into(), d.into()).pow(i32::from(*m));
            for j in (0..d).rev() {
                let offset = (&root + Q::from_integer(j.into())) / Q::from_integer(d.into());
                rows.entry((common.clone(), offset, *m))
                    .or_insert_with(|| vec![Q::zero(); n])[i] += &weight;
                weight *= z;
            }
        }
    }
    let mut relations = algebra::rational_nullspace_basis(rows.into_values().collect(), n)?;
    for r in &mut relations {
        let offset = r
            .iter()
            .zip(&proofs)
            .map(|(c, p)| c * &p.endpoint)
            .sum::<Q>();
        r.push(-offset);
    }
    Some(Group { proofs, relations })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn even_odd_and_signed_rate() -> crate::Result<()> {
        let goal = |a: i64, b: i64, p: &[i64], q: &[i64]| {
            (Q::new(a.into(), b.into()), [P::from_i64(p), P::from_i64(q)])
        };
        let goals = vec![
            goal(-1, 2, &[1], &[0, 1]),
            goal(1, 4, &[1], &[-1, 2]),
            goal(1, 4, &[1], &[0, 1]),
        ];
        assert!(
            align(&goals, 1)
                .ok_or("baseline")?
                .group
                .relations
                .is_empty()
        );
        let pair = &goals[..2];
        let matched = align(pair, 2).ok_or("two strides")?;
        assert!(matched.separated(pair).is_some());
        assert!(
            align(pair, 1)
                .ok_or("one stride")?
                .separated(pair)
                .is_none()
        );
        let same = [goals[0].clone(), goals[0].clone()];
        let mut forged = align(&same, 2).ok_or("duplicate")?;
        forged.group.relations.clear();
        assert!(forged.separated(&same).is_none());
        let w = align(&goals, 2).ok_or("missing relation")?;
        assert_eq!(w.steps, [2, 1, 1]);
        assert_eq!(
            w.group.relations[0],
            [4, -4, 1, 0].map(|v| Q::from_integer(v.into()))
        );
        for v in [0, 1, 3, 17] {
            let mut bad = w.clone();
            bad.steps[0] = v;
            assert!(bad.check(&goals).is_none());
        }
        let mut bad = goals.clone();
        bad[0].0 = -bad[0].0.clone();
        assert!(w.check(&bad).is_none());
        assert!(w.group.check(&goals).is_none());
        Ok(())
    }
    #[test]
    fn combine_two_poles_and_keep_endpoint() -> crate::Result<()> {
        let goal =
            |p: &[i64], q: &[i64]| (Q::new(1.into(), 2.into()), [P::from_i64(p), P::from_i64(q)]);
        // W3 = 1/(j+1) + 1/(j+1/2).
        let goals = vec![
            goal(&[1], &[0, 1]),
            goal(&[2], &[-1, 2]),
            goal(&[3, 4], &[1, 3, 2]),
        ];
        let w = group(&goals).ok_or("no reduction")?;
        assert_eq!(w.relations.len(), 1);
        assert_eq!(
            w.relations[0],
            [-2, -2, 1, 6].map(|n| Q::from_integer(n.into()))
        );
        let mut bad = w.clone();
        bad.relations[0][3] = Q::zero();
        assert!(bad.check(&goals).is_none());
        bad = w.clone();
        bad.proofs[2].boundary.clear();
        assert!(bad.check(&goals).is_none());
        bad = w.clone();
        bad.proofs[0].residual[0].0 = 12;
        assert!(bad.check(&goals).is_none());
        assert!(infer(&goal(&[1], &[-1, 1])).is_none());
        assert!(infer(&goal(&[1], &[1, 5])).is_none());
        Ok(())
    }
}
