//! Check a parametric violation by exact L0 proofs on an open half-line.
use expr::{Expr as E, PolyLimits, RelOp, Relation};
use num_rational::BigRational as Q;
use std::io::{self, BufRead};
use verify::{L0Rule as R, Problem, ProofCert, verify_proof};

type Line = [i64; 2];
type System = (Line, Vec<Vec<Line>>, Vec<Line>);
type Witness = (Vec<Line>, Vec<[i64; 4]>);

fn expr([a, b]: Line) -> E {
    E::mk_add(E::int(a), E::mk_mul(E::int(b), E::var("c")))
}
fn check((domain, rows, goal): System, (point, weights): Witness) -> Option<usize> {
    if domain[1] == 0
        || rows.len() > 64
        || !(1..=23).contains(&point.len())
        || rows.len() + 1 != weights.len()
    {
        return None;
    }
    let last = rows.len();
    let mut total = 0;
    for (i, (row, [a, b, c, d])) in rows.into_iter().chain([goal]).zip(weights).enumerate() {
        if row.len() != point.len() + 1 || d <= 0 || a < 0 || b < 0 || c < 0 {
            return None;
        }
        let mut value = expr(row[0]);
        for (&v, &x) in row[1..].iter().zip(&point) {
            value = E::mk_add(value, E::mk_mul(expr(v), expr(x)));
        }
        let problem = Problem {
            variables: vec!["c".into()],
            assumptions: vec![Relation {
                lhs: expr(domain),
                op: RelOp::Gt,
                rhs: E::int(0),
            }],
            goal: Relation {
                lhs: if i == last { E::mk_neg(value) } else { value },
                op: if i == last { RelOp::Gt } else { RelOp::Ge },
                rhs: E::int(0),
            },
        };
        let mut steps = vec![R::Assume(0), R::MulPos(0, 0)];
        let mut acc = None;
        for (power, num) in [a, b, c].into_iter().enumerate() {
            if num == 0 {
                continue;
            }
            steps.push(R::ConstPos(Q::new(num.into(), d.into())));
            if power > 0 {
                steps.push(R::MulPos(steps.len() - 1, power - 1));
            }
            if let Some(t) = acc {
                steps.push(R::AddNonNeg(t, steps.len() - 1));
            }
            acc = Some(steps.len() - 1);
        }
        if i != last {
            if let Some(idx) = acc {
                steps.push(R::WeakenGtToGe(idx));
            } else {
                steps.push(R::SquareNonNeg(E::int(0)));
            }
        } else {
            acc?;
        }
        let cert = ProofCert {
            conclusion: steps.len() - 1,
            steps,
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            denom_guards: vec![],
        };
        verify_proof(&problem, &cert, PolyLimits::default()).ok()?;
        total += cert.step_count();
    }
    Some(total)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let (system, witness) = serde_json::from_str(&line?)?;
        println!("{}", serde_json::to_string(&check(system, witness))?);
    }
    Ok(())
}
