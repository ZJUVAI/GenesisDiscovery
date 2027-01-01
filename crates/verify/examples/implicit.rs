//! Check a nontrivial polynomial relation after substituting each observation.
use expr::{Expr, Poly, PolyLimits, RelOp, Relation, parse};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead},
};
use verify::{L0Rule, Problem, ProofCert, verify_proof};
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    features: Vec<String>,
    law: String,
    degree: u32,
}
fn check(t: Request) -> Option<usize> {
    if !(2..=16).contains(&t.features.len()) || !(1..=8).contains(&t.degree) {
        return None;
    }
    let lim = PolyLimits::default();
    let mut vars = BTreeSet::new();
    let mut map = BTreeMap::new();
    for (i, s) in t.features.iter().enumerate() {
        let f = parse(s).ok()?;
        if Poly::from_expr(&f, lim).ok()?.degree() == 0 {
            return None;
        }
        vars.extend(f.free_vars());
        map.insert(format!("y{i}"), f);
    }
    let expr = parse(&t.law).ok()?;
    let p = Poly::from_expr(&expr, lim).ok()?;
    if p.degree() > t.degree
        || p.num_terms() < 2
        || expr.free_vars().iter().any(|v| !map.contains_key(v))
        || vars.iter().any(|v| map.contains_key(v))
    {
        return None;
    }
    // Rebuild the polynomial as a balanced sum with exact rational constants.
    let goal = p.to_expr().substitute(&map);
    let problem = Problem {
        variables: vars.into_iter().collect(),
        assumptions: vec![],
        goal: Relation {
            lhs: goal.clone(),
            op: RelOp::Eq,
            rhs: Expr::int(0),
        },
    };
    let cert = ProofCert {
        steps: vec![L0Rule::PolyIdentity {
            target: goal,
            base: None,
            ideal_terms: vec![],
        }],
        conclusion: 0,
        denom_guards: vec![],
        homogenization: None,
        radical_lifts: vec![],
        case_split: None,
    };
    verify_proof(&problem, &cert, lim).ok()?;
    Some(p.num_terms())
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let result = if line.len() <= 65536 {
            serde_json::from_str(&line).ok().and_then(check)
        } else {
            None
        };
        println!("{}", serde_json::to_string(&result)?);
    }
    Ok(())
}
