//! Replay all tropical generator tests and an explicit two-generator identity.
mod wick_common;
use expr::{Expr as E, PolyLimits, RelOp, Relation};
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};
use verify::{L0Rule as R, Problem, ProofCert, verify_proof};
fn x(i: usize) -> E {
    E::var(format!("x{i}"))
}
fn relation(a: usize) -> E {
    (0..6).fold(E::int(0), |z, i| {
        let u = a ^ (1 << i);
        let term = E::mk_mul(x(u), x(63 - u));
        if i % 2 == 0 {
            E::mk_add(z, term)
        } else {
            E::mk_sub(z, term)
        }
    })
}
fn equal(lhs: E) -> Relation {
    Relation {
        lhs,
        rhs: E::int(0),
        op: RelOp::Eq,
    }
}
type Witness = (Vec<usize>, usize, usize, i64);
fn check((high, a, b, s): Witness) -> Option<(Vec<usize>, usize, usize, usize)> {
    let mut weights = [0u8; 64];
    for i in high {
        if i >= 64 || i.count_ones() % 2 != 0 || weights[i] > 0 {
            return None;
        }
        weights[i] = 1;
    }
    if [a, b].iter().any(|&u| u >= 64 || u.count_ones() % 2 == 0) || !matches!(s, -1 | 1) {
        return None;
    }
    let ties = wick_common::audit(&weights)?;
    let mut coeff = BTreeMap::new();
    for (u, c) in [(a, 1), (b, s)] {
        for i in 0..6 {
            let p = u ^ (1 << i);
            *coeff.entry(p.min(63 ^ p)).or_insert(0i64) += c * if i % 2 == 0 { 1 } else { -1 };
        }
    }
    let mut target = E::int(0);
    let mut costs = vec![];
    for (i, c) in coeff {
        if c == 0 {
            continue;
        }
        costs.push((weights[i] + weights[63 - i], i));
        target = E::mk_add(target, E::mk_mul(E::int(c), E::mk_mul(x(i), x(63 - i))));
    }
    costs.sort_unstable();
    if costs.len() < 2 || costs[0].0 == costs[1].0 {
        return None;
    }
    let p = Problem {
        variables: (0usize..64)
            .filter(|v| v.count_ones() % 2 == 0)
            .map(|v| format!("x{v}"))
            .collect(),
        assumptions: vec![equal(relation(a)), equal(relation(b))],
        goal: equal(target.clone()),
    };
    let cert = ProofCert {
        steps: vec![
            R::Assume(0),
            R::Assume(1),
            R::PolyIdentity {
                target,
                base: None,
                ideal_terms: vec![(E::int(1), 0), (E::int(s), 1)],
            },
        ],
        conclusion: 2,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&p, &cert, PolyLimits::default()).ok()?;
    Some((ties, costs.len(), costs[0].1, 63 - costs[0].1))
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&check(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
