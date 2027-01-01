//! Recover harmonic weights and the endpoint from a square of a primitive.
use super::{Q, Sum, hyperbolic::dense, q, solve};
use num_traits::Zero;
use verify::harmonic::square::{Proof, Row, Rule, Term, Unit, derivative};

fn fit(unit: Unit, limit: u8, mask: u8) -> Option<(Sum, Proof)> {
    let z = unit.argument()?;
    let mut rules = vec![];
    let mut rows = vec![];
    for i in 1..=limit {
        let mut add = |bit, rule| {
            if mask & bit != 0
                && let Some(row) = unit.terms(&rule)
            {
                rules.push(rule);
                rows.push(row);
            }
        };
        add(1, Rule::Duplicate(i));
        for j in 1..=i {
            add(2, Rule::Reflection(i, j));
            add(4, Rule::Landen(i, j));
        }
    }
    rows.push(Row::from([(Term::Pi, q(1))]));
    rows.push(unit.primitive()?);
    let mut cols = dense(&rows);
    let goal = cols.pop()?;
    let mut sol = solve(&cols, &goal)?;
    let value = sol.pop()?;
    let steps = rules
        .into_iter()
        .zip(sol)
        .filter(|(_, c)| !c.is_zero())
        .collect();
    let columns: [Vec<Q>; 3] = std::array::from_fn(|i| {
        derivative(&std::array::from_fn(|j| q(i64::from(i == j)))).to_vec()
    });
    let weights = solve(&columns, &[q(1) / q(2), q(0), q(1) / q(2)])?;
    let s = Sum {
        inverse: true,
        inverse_square: false,
        z,
        power: 3,
        weights: [
            weights[0].clone(),
            weights[1].clone(),
            weights[2].clone(),
            q(0),
        ],
        target: "pi4".into(),
        multiple: value.pow(2),
    };
    let proof = Proof {
        unit,
        scale: q(1),
        value,
        steps,
    };
    proof.check(&s)?;
    Some((s, proof))
}

pub fn reverse(limit: u8, mask: u8) -> Option<Vec<(Sum, Proof)>> {
    if !(1..=16).contains(&limit) || mask > 7 {
        return None;
    }
    let mut hits = vec![];
    for m in 1..=4 {
        for power in 1..=limit {
            if let Some(hit) = fit(Unit { m, power }, limit, mask) {
                hits.push(hit);
            }
        }
    }
    Some(hits)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reverse_square_requires_all_three_rules() -> crate::Result<()> {
        for mask in 0..7 {
            assert!(reverse(16, mask).ok_or("search")?.is_empty());
        }
        let hits = reverse(16, 7).ok_or("search")?;
        assert_eq!(hits.len(), 1);
        let (g, p) = &hits[0];
        assert_eq!(g.z, -q(1) / q(4));
        assert_eq!(p.value, q(1) / q(20));
        for i in 0..4 {
            let mut bad = g.clone();
            bad.weights[i] += q(1);
            assert!(p.check(&bad).is_none());
        }
        for i in 0..p.steps.len() {
            let mut bad = p.clone();
            bad.steps.remove(i);
            assert!(bad.check(g).is_none());
        }
        for k in [0, 1, 3, 16, 17, 255] {
            let mut bad = p.clone();
            bad.unit.power = k;
            assert!(bad.check(g).is_none());
            assert!(p.unit.terms(&Rule::Landen(1, k)).is_none());
        }
        assert!(p.unit.terms(&Rule::Landen(1, 2)).is_none());
        assert!(p.unit.terms(&Rule::Duplicate(255)).is_none());
        Ok(())
    }
}
