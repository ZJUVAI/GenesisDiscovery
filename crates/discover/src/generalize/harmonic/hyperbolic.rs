//! Eliminate log products and dilogarithms using a small rational library.
use super::{Proof, Q, Sum, q, solve};
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};
use verify::harmonic::hyperbolic::{Row, Rule, Term, terms};

pub(super) fn fractions(bound: i64) -> Vec<Q> {
    (2..=bound)
        .flat_map(|d| (1..d).map(move |n| q(n) / q(d)))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

pub(super) fn library(bound: i64) -> Vec<Rule> {
    let mut rules = vec![];
    for x in fractions(bound) {
        if &x * q(2) <= q(1) {
            rules.push(Rule::Reflection(x.clone()));
            rules.push(Rule::Landen(x.clone()));
        }
        rules.push(Rule::Duplicate(x));
    }
    rules
}

pub(super) fn dense<T: Ord>(rows: &[BTreeMap<T, Q>]) -> Vec<Vec<Q>> {
    let keys = rows.iter().flat_map(|r| r.keys()).collect::<BTreeSet<_>>();
    rows.iter()
        .map(|r| {
            keys.iter()
                .map(|k| r.get(*k).cloned().unwrap_or_default())
                .collect()
        })
        .collect()
}

pub fn search(s: &Sum) -> Option<Proof> {
    let u = fractions(32)
        .into_iter()
        .find(|x| q(4) * x * &s.z == -(q(1) - x).pow(2))?;
    let goal = terms(s, &u)?;
    for bound in 2..=6 {
        let rules = library(bound);
        let mut rows = rules.iter().map(Rule::terms).collect::<Option<Vec<_>>>()?;
        rows.push(goal.clone());
        let mut columns = dense(&rows);
        let target = columns.pop()?;
        if let Some(fit) = solve(&columns, &target) {
            let steps = rules
                .into_iter()
                .zip(fit)
                .filter(|(_, v)| !v.is_zero())
                .collect();
            let proof = Proof::Hyperbolic { u, steps };
            return proof.check(s).map(|()| proof);
        }
    }
    None
}

// Project a row modulo an echelon basis. A pivot row only introduces
// terms after its own pivot, so one pass suffices.
fn project(mut row: Row, basis: &BTreeMap<Term, Row>) -> Row {
    for (pivot, relation) in basis {
        if let Some(c) = row.get(pivot).filter(|v| !v.is_zero()).cloned() {
            for (term, v) in relation {
                *row.entry(term.clone()).or_default() -= &c * v;
            }
        }
    }
    row.retain(|_, v| !v.is_zero());
    row
}

fn echelon(rows: &[Row]) -> BTreeMap<Term, Row> {
    let mut basis = BTreeMap::new();
    for relation in rows {
        let mut row = project(relation.clone(), &basis);
        if let Some((key, value)) = row.first_key_value() {
            let (key, value) = (key.clone(), value.clone());
            for x in row.values_mut() {
                *x /= &value;
            }
            basis.insert(key, row);
        }
    }
    basis
}

fn bit(rule: &Rule) -> u8 {
    match rule {
        Rule::Reflection(_) => 1,
        Rule::Landen(_) => 2,
        Rule::Duplicate(_) => 4,
    }
}

/// Extract operations from the parent after replay, then optionally
/// add or remove operations to measure the effect on coverage.
pub fn transfer(
    g: &verify::dilog::Goal,
    p: &verify::dilog::Proof,
    add: u8,
    remove: u8,
    reuse: bool,
) -> Option<Vec<(Sum, Proof)>> {
    p.check(g)?;
    let mut mask = 0;
    for (rule, _) in &p.steps {
        use verify::dilog::Rule as D;
        mask |= match rule {
            D::Reflection(..) => 1,
            D::Landen(..) => 2,
            D::Duplicate(_) => 4,
        };
    }
    restricted(16, (mask | add) & !remove, reuse)
}

/// Select the three harmonic coefficients with the right side fixed to pi².
/// No row, input weights or precomputed dilogarithm values enter this fit.
pub fn reverse(limit: i64) -> Option<Vec<(Sum, Proof)>> {
    restricted(limit, 7, true)
}

fn restricted(limit: i64, mask: u8, reuse: bool) -> Option<Vec<(Sum, Proof)>> {
    if !(2..=16).contains(&limit) {
        return None;
    }
    let rules: Vec<_> = library(6)
        .into_iter()
        .filter(|rule| bit(rule) & mask != 0)
        .collect();
    let identities = rules.iter().map(Rule::terms).collect::<Option<Vec<_>>>()?;
    let basis = if reuse {
        echelon(&identities)
    } else {
        BTreeMap::new()
    };
    let mut hits = vec![];
    for u in fractions(limit) {
        let z = -(q(1) - &u).pow(2) / (q(4) * &u);
        if z <= -q(1) {
            continue;
        }
        let mut s = Sum {
            inverse_square: false,
            inverse: true,
            z,
            power: 1,
            weights: std::array::from_fn(|_| q(0)),
            target: "pi2".into(),
            multiple: q(0),
        };
        let mut rows = if reuse { vec![] } else { identities.clone() };
        let offset = rows.len();
        for j in 0..3 {
            s.weights[j] = q(-1);
            rows.push(project(terms(&s, &u)?, &basis));
            s.weights[j] = q(0);
        }
        s.multiple = q(1);
        rows.push(project(terms(&s, &u)?, &basis));
        let mut columns = dense(&rows);
        let target = columns.pop()?;
        if let Some(fit) = solve(&columns, &target) {
            s.weights[..3].clone_from_slice(&fit[offset..]);
            // Reconstruct only from permitted rules and verify in the
            // original coordinates. No reduced row is trusted.
            let mut full = identities.clone();
            full.push(terms(&s, &u)?);
            let mut matrix = dense(&full);
            let target = matrix.pop()?;
            let steps = rules
                .iter()
                .cloned()
                .zip(solve(&matrix, &target)?)
                .filter(|(_, v)| !v.is_zero())
                .collect();
            let p = Proof::Hyperbolic { u, steps };
            p.check(&s)?;
            hits.push((s, p));
        }
    }
    Some(hits)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negative_arguments_and_bad_reductions() -> crate::Result<()> {
        let hits = reverse(4).ok_or("reverse")?;
        assert!(hits.len() >= 2);
        let direct = restricted(4, 7, false).ok_or("full matrix")?;
        assert!(direct.iter().map(|p| &p.0).eq(hits.iter().map(|p| &p.0)));
        for (g, w) in hits {
            w.check(&g).ok_or("replay")?;
            let mut changed = g.clone();
            for i in 0..4 {
                changed.weights[i] += q(1);
                assert!(w.check(&changed).is_none());
                changed.weights[i] -= q(1);
            }
            for z in [q(0), q(-1), q(1), q(-2)] {
                changed.z = z;
                assert!(w.check(&changed).is_none());
            }
            let Proof::Hyperbolic { u, steps } = w else {
                return Err("wrong mode".into());
            };
            for i in 0..steps.len() {
                let mut bad = steps.clone();
                bad[i].1 += q(1);
                assert!(
                    Proof::Hyperbolic {
                        u: u.clone(),
                        steps: bad
                    }
                    .check(&g)
                    .is_none()
                );
            }
            assert!(Proof::Hyperbolic { u: q(1), steps }.check(&g).is_none());
        }
        assert!(Rule::Landen(q(2) / q(3)).terms().is_none());
        assert!(Rule::Reflection(q(0)).terms().is_none());
        assert!(Rule::Duplicate(-q(1)).terms().is_none());
        Ok(())
    }
}
