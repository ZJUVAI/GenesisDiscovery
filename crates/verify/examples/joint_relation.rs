//! Verify simultaneous identities on the nonnegative quadrant.
use expr::{Expr as E, Poly, PolyLimits, RelOp, Relation, parse};
use num_rational::BigRational as Q;
use num_traits::{One, Signed};
use std::io::{self, BufRead};
use verify::{L0Rule, Problem, ProofCert, verify_proof};
// Check the original tree before clearing fractions. A reciprocal or a
// zero power can remove a pole from the final denominator.
fn defined(f: &E, limits: PolyLimits, fractions: bool) -> bool {
    match f {
        E::Num(_) | E::Var(_) => true,
        E::Neg(a) => defined(a, limits, fractions),
        E::Add(a, b) | E::Sub(a, b) | E::Mul(a, b) => {
            defined(a, limits, fractions) && defined(b, limits, fractions)
        }
        E::Div(a, b) => {
            fractions
                && defined(a, limits, true)
                && defined(b, limits, false)
                && Poly::from_expr(b, limits).is_ok_and(|p| {
                    p.terms().iter().any(|(m, v)| m.is_one() && v.is_positive())
                        && p.terms().values().all(|v| !v.is_negative())
                })
        }
        E::Pow(a, b) => {
            matches!(b.as_ref(), E::Num(n) if n.is_integer() && !n.is_negative())
                && defined(a, limits, fractions)
        }
        E::Call(..) => false,
    }
}

fn check((tasks, weights): (Vec<Vec<String>>, Vec<Q>)) -> Option<bool> {
    if tasks.is_empty()
        || tasks.len() > 12
        || !(2..=48).contains(&weights.len())
        || !weights[0].is_one()
        || weights
            .iter()
            .any(|v| v.numer().bits() > 512 || v.denom().bits() > 512)
    {
        return None;
    }
    let limits = PolyLimits {
        max_degree: 96,
        max_monomials: 4096,
    };
    for task in tasks {
        if task.len() != weights.len() {
            return None;
        }
        let mut total = E::int(0);
        let mut product = E::int(1);
        let mut degree = 0;
        for (s, v) in task.iter().zip(&weights) {
            let f = parse(s).ok()?;
            if !defined(&f, limits, true) || f.free_vars().iter().any(|x| x != "x" && x != "y") {
                return None;
            }
            let (a, b) = Poly::rational_from_expr(&f, limits).ok()?;
            if !b.terms().iter().any(|(m, v)| m.is_one() && v.is_positive())
                || b.terms().values().any(Signed::is_negative)
            {
                return None;
            }
            degree += b.degree();
            if degree > 64 || a.degree() > 24 {
                return None;
            }
            let term = E::mk_mul(product.clone(), a.scale(v).to_expr());
            total = E::mk_add(E::mk_mul(total, b.to_expr()), term);
            product = E::mk_mul(product, b.to_expr());
        }
        let problem = Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: vec![],
            goal: Relation {
                lhs: total.clone(),
                op: RelOp::Eq,
                rhs: E::int(0),
            },
        };
        let cert = ProofCert {
            steps: vec![L0Rule::PolyIdentity {
                target: total,
                base: None,
                ideal_terms: vec![],
            }],
            conclusion: 0,
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            denom_guards: vec![],
        };
        verify_proof(&problem, &cert, limits).ok()?;
    }
    Some(true)
}
// Check a cleared polynomial statement without sampling values for the parameters.
fn identity(text: String) -> Option<bool> {
    let target = parse(&text).ok()?;
    let vars = target.free_vars();
    if vars.len() > 16 || !defined(&target, PolyLimits::default(), false) {
        return None;
    }
    let problem = Problem {
        variables: vars.into_iter().collect(),
        assumptions: vec![],
        goal: Relation {
            lhs: target.clone(),
            op: RelOp::Eq,
            rhs: E::int(0),
        },
    };
    let cert = ProofCert {
        steps: vec![L0Rule::PolyIdentity {
            target,
            base: None,
            ideal_terms: vec![],
        }],
        conclusion: 0,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&problem, &cert, PolyLimits::default()).ok()?;
    Some(true)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--identity") {
            println!(
                "{}",
                serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(identity))?
            );
            continue;
        }
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(check))?
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn check_domain_before_clearing_fractions() {
        let equal =
            |a: &str, b: &str| check((vec![vec![a.into(), b.into()]], vec![Q::one(), -Q::one()]));
        assert_eq!(equal("x/(1+y)", "x/(y+1)"), Some(true));
        for (a, b) in [
            ("1/(1/x)", "x"),
            ("(1/x)^0", "1"),
            ("0*(1/y)", "0"),
            ("(1/x)^(-1)", "x"),
            ("x/x", "1"),
        ] {
            assert_eq!(equal(a, b), None);
            assert_eq!(identity(format!("({a})-({b})")), None);
        }
    }
}
