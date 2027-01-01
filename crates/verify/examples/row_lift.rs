//! Reconstruct ordered rows and replay one implication with positive division.
use expr::{Expr as E, PolyLimits, RelOp, Relation};
use serde::Deserialize;
use std::io::{self, BufRead};
use verify::{L0Rule as R, Problem, ProofCert, verify_proof};
#[derive(Deserialize)]
struct Lift {
    scale: [Vec<usize>; 3],
    residual: Vec<(usize, i32, Vec<usize>)>,
}
fn claim(lhs: E, op: RelOp) -> Relation {
    Relation {
        lhs,
        op,
        rhs: E::int(0),
    }
}
fn push(steps: &mut Vec<R>, r: R) -> usize {
    steps.push(r);
    steps.len() - 1
}
#[derive(Deserialize)]
#[serde(untagged)]
enum Evidence {
    Proof(Lift),
    Counter(usize, Vec<i64>),
}
fn check((n, r, evidence): (usize, usize, Evidence), short: bool) -> Option<usize> {
    if !(4..=if short { 32 } else { 8 }).contains(&n) || r == 0 || r >= n - 1 {
        return None;
    }
    let l = n - 1;
    let edges: Vec<_> = (0..n)
        .flat_map(|i| (i + 1..n).map(move |j| (i, j)))
        .collect();
    let k = |i, j| E::var(format!("k{i}_{j}"));
    let y = |i| E::var(format!("y{i}"));
    let row = |o: usize| {
        let nodes: Vec<_> = (0..n).filter(|&i| i != o).collect();
        nodes.iter().enumerate().fold(E::int(0), |acc, (j, &i)| {
            let mut term = y(i);
            if short {
                term = E::mk_mul(term, k(o.min(i), o.max(i)));
            } else {
                for &a in &nodes {
                    for &b in &nodes {
                        if a < b && a != i && b != i {
                            term = E::mk_mul(term, k(a, b));
                        }
                    }
                }
            }
            if j % 2 == 0 {
                E::mk_add(acc, term)
            } else {
                E::mk_sub(acc, term)
            }
        })
    };
    let mut assumptions: Vec<_> = edges
        .iter()
        .map(|&(a, b)| claim(k(a, b), RelOp::Gt))
        .collect();
    let m = assumptions.len();
    assumptions.push(claim(row(l), RelOp::Ge));
    assumptions.push(claim(row(0), RelOp::Ge));
    let variables: Vec<_> = edges
        .iter()
        .map(|(a, b)| format!("k{a}_{b}"))
        .chain((0..n).map(|i| format!("y{i}")))
        .collect();
    let relation = |a, b| {
        E::mk_add(
            E::mk_sub(E::mk_mul(k(0, a), k(b, l)), E::mk_mul(k(0, b), k(a, l))),
            E::mk_mul(k(0, l), k(a, b)),
        )
    };
    let c = match evidence {
        Evidence::Proof(c) if c.residual.len() == n - 3 => c,
        Evidence::Counter(i, values)
            if i > 0 && i < l && i != r && values.len() == variables.len() =>
        {
            for a in 1..l {
                for b in a + 1..l {
                    if (a, b) != (i.min(r), i.max(r)) {
                        assumptions.push(claim(relation(a, b), RelOp::Eq));
                    }
                }
            }
            let cert = verify::CounterexampleCert {
                assignment: variables
                    .iter()
                    .cloned()
                    .zip(
                        values
                            .into_iter()
                            .map(|v| num_rational::BigRational::from_integer(v.into())),
                    )
                    .collect(),
                precision_bits: 128,
            };
            let p = Problem {
                variables,
                assumptions,
                goal: claim(row(r), RelOp::Ge),
            };
            verify::verify_counterexample(&p, &cert).ok()?;
            return Some(0);
        }
        _ => return None,
    };
    let mut ideal_terms = vec![];
    for (i, (id, s, f)) in (1..l).filter(|&i| i != r).zip(c.residual) {
        if i != id || !matches!(s, -1 | 1) || f.len() > 23 {
            return None;
        }
        let (a, b) = (i.min(r), i.max(r));
        let eq = relation(a, b);
        let mut term = if s == 1 { y(i) } else { E::mk_neg(y(i)) };
        for j in f {
            let &(u, v) = edges.get(j)?;
            term = E::mk_mul(term, k(u, v));
        }
        ideal_terms.push((term, assumptions.len()));
        assumptions.push(claim(eq, RelOp::Eq));
    }
    let mut steps: Vec<_> = (0..assumptions.len()).map(R::Assume).collect();
    let mut ids = vec![];
    for factors in &c.scale {
        if factors.is_empty() || factors.len() > n || factors.iter().any(|&i| i >= m) {
            return None;
        }
        let mut id = factors[0];
        for &j in &factors[1..] {
            id = push(&mut steps, R::MulPos(id, j));
        }
        ids.push(id);
    }
    let left = push(&mut steps, R::MulNonNeg(ids[0], m));
    let right = push(&mut steps, R::MulNonNeg(ids[1], m + 1));
    let base = push(&mut steps, R::AddNonNeg(left, right));
    let goal = row(r);
    let target = c.scale[2].iter().fold(goal.clone(), |t, &j| {
        let (a, b) = edges[j];
        E::mk_mul(t, k(a, b))
    });
    let product_step = push(
        &mut steps,
        R::PolyIdentity {
            target,
            base: Some(base),
            ideal_terms,
        },
    );
    let conclusion = push(
        &mut steps,
        R::DivPosFactor {
            product_step,
            pos_factor_step: ids[2],
            quotient: goal.clone(),
        },
    );
    let p = Problem {
        variables,
        assumptions,
        goal: claim(goal, RelOp::Ge),
    };
    let cert = ProofCert {
        conclusion,
        steps,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&p, &cert, PolyLimits::default()).ok()?;
    Some(cert.step_count())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let short = std::env::args().nth(1).as_deref() == Some("--short");
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&check(serde_json::from_str(&line?)?, short))?
        );
    }
    Ok(())
}
