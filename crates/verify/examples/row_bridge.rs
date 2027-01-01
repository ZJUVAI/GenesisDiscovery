//! Verify one variable change at a time. Other signed factors are free variables.
use expr::{Expr as E, PolyLimits, RelOp, Relation};
use std::{
    collections::BTreeSet,
    io::{self, BufRead},
};
use verify::{L0Rule as R, Problem, ProofCert, verify_proof};
fn claim(lhs: E, op: RelOp) -> Relation {
    Relation {
        lhs,
        op,
        rhs: E::int(0),
    }
}
fn replay(scale: u8, terms: Vec<(u8, u8)>) -> Option<usize> {
    let k = E::var("k");
    let mut variables = vec!["k".to_owned()];
    let mut raw = E::int(0);
    let mut short = E::int(0);
    for (i, (a, b)) in terms.into_iter().enumerate() {
        let name = format!("z{i}");
        let term = |power| (0..power).fold(E::var(&name), |v, _| E::mk_mul(v, k.clone()));
        raw = E::mk_add(raw, term(a));
        short = E::mk_add(short, term(b));
        variables.push(name);
    }
    let mut cost = 0;
    for reverse in [false, true] {
        let (source, target) = if reverse {
            (&short, &raw)
        } else {
            (&raw, &short)
        };
        let p = Problem {
            variables: variables.clone(),
            assumptions: vec![
                claim(k.clone(), RelOp::Gt),
                claim(source.clone(), RelOp::Ge),
            ],
            goal: claim(target.clone(), RelOp::Ge),
        };
        let mut steps = vec![R::Assume(0), R::Assume(1)];
        if scale == 1 && !reverse {
            steps.push(R::DivPosFactor {
                product_step: 1,
                pos_factor_step: 0,
                quotient: short.clone(),
            });
        } else {
            if scale == 1 {
                steps.push(R::MulNonNeg(0, 1));
            }
            steps.push(R::PolyIdentity {
                target: target.clone(),
                base: Some(steps.len() - 1),
                ideal_terms: vec![],
            });
        }
        let cert = ProofCert {
            conclusion: steps.len() - 1,
            steps,
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            denom_guards: vec![],
        };
        verify_proof(&p, &cert, PolyLimits::default()).ok()?;
        cost += cert.step_count();
    }
    Some(cost)
}
type Shift = (Vec<u8>, Vec<u8>);
fn check((n, shifts): (usize, Vec<Shift>)) -> Option<(usize, usize, usize)> {
    if !(4..=32).contains(&n) || shifts.len() != n * (n - 1) / 2 {
        return None;
    }
    let mut distinct = BTreeSet::new();
    for ((a, b), (column, row)) in (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
        .zip(shifts)
    {
        if column.len() != n || row.len() != n || column.iter().chain(&row).any(|&v| v > 1) {
            return None;
        }
        for (r, scale) in row.into_iter().enumerate() {
            let mut terms = vec![];
            for (i, &power) in column.iter().enumerate() {
                if i == r {
                    continue;
                }
                let raw = u8::from(a != i && b != i && a != r && b != r);
                let short = u8::from((a, b) == (i.min(r), i.max(r)));
                terms.push((raw + power, short));
            }
            terms.sort_unstable();
            distinct.insert((scale, terms));
        }
    }
    let count = distinct.len();
    let mut steps = 0;
    for (scale, terms) in distinct {
        steps += replay(scale, terms)?;
    }
    Some((n * n * (n - 1) / 2, count, steps))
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
