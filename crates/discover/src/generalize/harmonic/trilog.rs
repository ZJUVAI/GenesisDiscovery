//! Fit a negative inverse binomial sum and recover its two weights.
use super::{
    Proof, Q, Sum,
    hyperbolic::{dense, fractions, library},
    q, solve,
};
use num_traits::Zero;
use verify::harmonic::trilog::{Rule, terms};

fn rules(bound: i64, u: &Q) -> Vec<Rule> {
    let mut rules = vec![Rule::Alternating];
    for x in fractions(bound) {
        if &x * q(2) <= q(1) {
            rules.push(Rule::Three(x.clone()));
        }
        rules.push(Rule::Duplicate(x));
    }
    rules.extend(library(bound).into_iter().map(|r| Rule::Lift(r, u.clone())));
    rules
}

fn fit(mut s: Sum, u: Q, reverse: bool) -> Option<(Sum, Proof)> {
    let goal = terms(&s, &u)?;
    for bound in 2..=6 {
        let identities = rules(bound, &u);
        let mut rows = identities
            .iter()
            .map(Rule::terms)
            .collect::<Option<Vec<_>>>()?;
        if reverse {
            for index in [0, 3] {
                let mut base = s.clone();
                base.multiple = q(0);
                base.weights[index] = q(-1);
                rows.push(terms(&base, &u)?);
            }
        }
        rows.push(goal.clone());
        let mut columns = dense(&rows);
        let target = columns.pop()?;
        if let Some(fit) = solve(&columns, &target) {
            if reverse {
                s.weights[0] = fit[identities.len()].clone();
                s.weights[3] = fit[identities.len() + 1].clone();
            }
            let steps = identities
                .into_iter()
                .zip(fit)
                .filter(|(_, c)| !c.is_zero())
                .collect();
            let proof = Proof::Trilog { u, steps };
            proof.check(&s)?;
            return Some((s, proof));
        }
    }
    None
}

pub fn search(s: &Sum) -> Option<Proof> {
    let u = fractions(32)
        .into_iter()
        .find(|x| q(4) * x * &s.z == -(q(1) - x).pow(2))?;
    Some(fit(s.clone(), u, false)?.1)
}

pub fn reverse(limit: i64) -> Option<Vec<(Sum, Proof)>> {
    if !(2..=16).contains(&limit) {
        return None;
    }
    let mut hits = vec![];
    for u in fractions(limit) {
        let z = -(q(1) - &u).pow(2) / (q(4) * &u);
        if z <= -q(1) {
            continue;
        }
        let goal = Sum {
            power: 1,
            inverse: true,
            inverse_square: true,
            z,
            weights: std::array::from_fn(|_| q(0)),
            target: "zeta3".into(),
            multiple: q(1),
        };
        if let Some(hit) = fit(goal, u, true) {
            hits.push(hit);
        }
    }
    Some(hits)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fit_and_reject_corruption() -> crate::Result<()> {
        let hits = reverse(3).ok_or("reverse failed")?;
        assert!(!hits.is_empty());
        for (g, p) in hits {
            search(&g)
                .ok_or("forward failed")?
                .check(&g)
                .ok_or("replay")?;
            let mut bad = g.clone();
            bad.inverse_square = false;
            assert!(p.check(&bad).is_none());
            for i in 0..4 {
                let mut bad = g.clone();
                bad.weights[i] += q(1);
                assert!(p.check(&bad).is_none());
            }
            let Proof::Trilog { u, steps } = p else {
                return Err("wrong kind".into());
            };
            for i in 0..steps.len() {
                let mut wrong = steps.clone();
                wrong[i].1 += q(1);
                assert!(
                    Proof::Trilog {
                        u: u.clone(),
                        steps: wrong
                    }
                    .check(&g)
                    .is_none()
                );
            }
            for invalid in [q(0), q(-1), q(1), q(1) / q(65)] {
                assert!(
                    Proof::Trilog {
                        u: invalid,
                        steps: steps.clone()
                    }
                    .check(&g)
                    .is_none()
                );
            }
        }
        assert!(Rule::Three(q(2) / q(3)).terms().is_none());
        assert!(Rule::Duplicate(q(0)).terms().is_none());
        Ok(())
    }
}
