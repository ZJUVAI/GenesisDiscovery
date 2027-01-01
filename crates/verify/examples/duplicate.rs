//! Check the sign of each changed quadruple under explicit positive step bounds.
use expr::{PolyLimits, parse_relation};
use verify::{L0Rule as R, Problem, ProofCert, verify_proof};
fn replay(both: bool, tilt: &str, gap: &str) -> Result<usize, Box<dyn std::error::Error>> {
    let (conditions, goal, mut steps) = if both {
        (
            vec!["e>0", "(k-j)*a*b-e*c>0"],
            format!("a*b*(1+{tilt}*k)-a*b*(1+{tilt}*j)-({gap})*c>0"),
            vec![R::Assume(0), R::Assume(1), R::MulPos(0, 1)],
        )
    } else {
        (
            vec![
                "e>0",
                "k>0",
                "k-j>0",
                "a>0",
                "f>0",
                "b*d-a*f-c*g>0",
                "b*d-a*f-c*g-e*(l-k)*c*g>0",
            ],
            format!("b*d*(1+{tilt}*k)-a*f*(1+{tilt}*j)-c*g*(1+{tilt}*l)>0"),
            vec![
                R::Assume(0),
                R::Assume(1),
                R::Assume(2),
                R::Assume(3),
                R::Assume(4),
                R::Assume(5),
                R::Assume(6),
                R::MulPos(0, 1),
                R::MulPos(7, 5),
                R::MulPos(0, 2),
                R::MulPos(9, 3),
                R::MulPos(10, 4),
                R::AddNonNeg(6, 8),
                R::AddNonNeg(12, 11),
            ],
        )
    };
    let p = Problem {
        variables: ["a", "b", "c", "d", "e", "f", "g", "j", "k", "l"]
            .map(String::from)
            .to_vec(),
        assumptions: conditions
            .into_iter()
            .map(parse_relation)
            .collect::<Result<_, _>>()?,
        goal: parse_relation(&goal)?,
    };
    let fact = expr::Expr::mk_sub(p.goal.lhs.clone(), p.goal.rhs.clone());
    steps.push(R::PolyIdentity {
        target: fact,
        base: Some(steps.len() - 1),
        ideal_terms: vec![],
    });
    let cert = ProofCert {
        conclusion: steps.len() - 1,
        steps,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&p, &cert, PolyLimits::default())?;
    Ok(cert.step_count())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for both in [false, true] {
        println!("{both} {}", replay(both, "e", "e^2")?);
        if replay(both, "(-e)", "e^2").is_ok() {
            return Err("reversed slope".into());
        }
    }
    if replay(true, "e", "e").is_ok() {
        return Err("wrong gap".into());
    }
    Ok(())
}
