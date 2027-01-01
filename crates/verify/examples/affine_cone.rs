//! Translate affine combinations to ordinary L0 certificates and replay.
use expr::{Expr, PolyLimits, RelOp, Relation};
use num_rational::BigRational as Q;
use std::io::{self, BufRead};
use verify::{L0Rule as Rule, Problem, ProofCert, verify_proof};

fn relation(row: &[i64]) -> Relation {
    let mut lhs = Expr::int(row[0]);
    for (i, &c) in row.iter().enumerate().skip(1) {
        if c != 0 {
            lhs = Expr::mk_add(lhs, Expr::mk_mul(Expr::int(c), Expr::var(format!("x{i}"))));
        }
    }
    Relation {
        lhs,
        op: RelOp::Ge,
        rhs: Expr::int(0),
    }
}
fn check((a, b): (Vec<Vec<i64>>, Vec<i64>), weights: Vec<i64>) -> Option<usize> {
    if !(2..=24).contains(&b.len())
        || a.len() > 64
        || a.iter().any(|v| v.len() != b.len())
        || weights.len() != a.len() + 2
        || weights.iter().any(|&w| w < 0)
        || *weights.last()? == 0
    {
        return None;
    }
    let problem = Problem {
        variables: (1..b.len()).map(|i| format!("x{i}")).collect(),
        assumptions: a.iter().map(|v| relation(v)).collect(),
        goal: relation(&b),
    };
    let mut steps = vec![];
    let mut acc = None;
    for (i, &w) in weights[..weights.len() - 1].iter().enumerate() {
        if w == 0 {
            continue;
        }
        steps.push(Rule::ConstPos(Q::new(w.into(), (*weights.last()?).into())));
        let c = steps.len() - 1;
        if i == a.len() {
            steps.push(Rule::WeakenGtToGe(c));
        } else {
            steps.push(Rule::Assume(i));
            steps.push(Rule::MulNonNeg(c, c + 1));
        }
        if let Some(prev) = acc {
            steps.push(Rule::AddNonNeg(prev, steps.len() - 1));
        }
        acc = Some(steps.len() - 1);
    }
    if acc.is_none() {
        steps.push(Rule::SquareNonNeg(Expr::int(0)));
    }
    let conclusion = steps.len() - 1;
    let cert = ProofCert {
        steps,
        conclusion,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&problem, &cert, PolyLimits::default()).ok()?;
    Some(cert.step_count())
}
fn counter((a, b): (Vec<Vec<i64>>, Vec<i64>), point: Vec<Q>) -> bool {
    if !(2..=24).contains(&b.len())
        || a.len() > 64
        || a.iter().any(|v| v.len() != b.len())
        || point.len() + 1 != b.len()
        || point
            .iter()
            .any(|v| v.numer().bits().max(v.denom().bits()) > 2048)
    {
        return false;
    }
    let problem = Problem {
        variables: (1..b.len()).map(|i| format!("x{i}")).collect(),
        assumptions: a.iter().map(|v| relation(v)).collect(),
        goal: relation(&b),
    };
    let cert = verify::CounterexampleCert {
        assignment: problem.variables.iter().cloned().zip(point).collect(),
        precision_bits: 128,
    };
    verify::verify_counterexample(&problem, &cert).is_ok()
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        if std::env::args().nth(1).as_deref() == Some("counter") {
            let (key, w) = serde_json::from_str(&line)?;
            println!("{}", counter(key, w));
            continue;
        }
        let (key, w) = serde_json::from_str(&line)?;
        println!("{}", serde_json::to_string(&check(key, w))?);
    }
    Ok(())
}
