//! Replay the local bracket as the coefficient of a formal perturbation.
use expr::{Expr, Poly, PolyLimits, RelOp, Relation, parse};
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};
use verify::{L0Rule, Problem, ProofCert, verify_proof};

fn variable(i: i32) -> String {
    if i >= 0 {
        format!("p{i}")
    } else {
        format!("m{}", -i)
    }
}
fn local(s: &str) -> Option<Poly> {
    let f = parse(s).ok()?;
    let names: Vec<_> = (-6..=6).map(variable).collect();
    if !f.free_vars().iter().all(|v| names.contains(v)) {
        return None;
    }
    let p = Poly::from_expr(&f, PolyLimits::default()).ok()?;
    (p.degree() > 0 && p.degree() <= 6 && p.num_terms() <= 256).then_some(p)
}

// Use pairs (constant, linear) with multiplication modulo h².
fn linear(p: &Poly, v: &Poly) -> Option<Expr> {
    let lim = PolyLimits::default();
    let mut velocities = BTreeMap::new();
    for i in -6..=6 {
        let rename = (-6..=6)
            .map(|j| (variable(j), Expr::var(variable(j + i))))
            .collect();
        let w = Poly::from_expr(&v.to_expr().substitute(&rename), lim).ok()?;
        velocities.insert(variable(i), w);
    }
    jet::linear(p, &velocities)
}
#[path = "common/jet.rs"]
mod jet;
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Task {
    flow: String,
    other: String,
    degree: u32,
    radius: i32,
}
fn check(t: Task) -> Option<usize> {
    let f = local(&t.flow)?;
    let g = local(&t.other)?;
    if !(1..=6).contains(&t.radius) || !g.is_homogeneous().is_some_and(|d| d == t.degree) {
        return None;
    }
    let vars = g.to_expr().free_vars();
    if !vars.contains(&variable(t.radius))
        || !vars.contains(&variable(-t.radius))
        || (t.radius + 1..=6).any(|i| vars.contains(&variable(i)) || vars.contains(&variable(-i)))
    {
        return None;
    }
    let a = linear(&f, &g)?;
    let b = linear(&g, &f)?;
    let target = Expr::mk_sub(a.clone(), b.clone());
    let problem = Problem {
        variables: (-12..=12).map(variable).collect(),
        assumptions: vec![],
        goal: Relation {
            lhs: a,
            op: RelOp::Eq,
            rhs: b,
        },
    };
    let cert = ProofCert {
        steps: vec![L0Rule::PolyIdentity {
            target,
            base: None,
            ideal_terms: vec![],
        }],
        conclusion: 0,
        denom_guards: vec![],
        homogenization: None,
        radical_lifts: vec![],
        case_split: None,
    };
    verify_proof(&problem, &cert, PolyLimits::default()).ok()?;
    Some(g.num_terms())
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let out = if line.len() <= 32768 {
            serde_json::from_str(&line).ok().and_then(check)
        } else {
            None
        };
        println!("{}", serde_json::to_string(&out)?);
    }
    Ok(())
}
