use expr::{PolyLimits, parse_relation};
use proof::{prove_equality_cert, prove_order_cert};
use verify::Problem;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn problem(assumptions: &[&str], goal: &str) -> Result<Problem> {
    Ok(Problem {
        variables: vec!["x".into(), "y".into(), "z".into()],
        assumptions: assumptions
            .iter()
            .map(|a| parse_relation(a))
            .collect::<std::result::Result<_, _>>()?,
        goal: parse_relation(goal)?,
    })
}

#[test]
fn order_certificates_replay() -> Result<()> {
    let limits = PolyLimits::default();
    for (a, g) in [
        (vec!["2*x > y", "y >= z", "z=3"], "3 < 2*x"),
        (vec!["x >= y", "y >= z"], "x+1 > z"),
        (vec!["x+y=7", "y>=2"], "2*x<=10"),
        (vec!["x*y>=z", "z>1"], "x*y>1"),
        (vec!["x < y", "y<=z"], "x!=z"),
        (vec!["x=y", "y=z"], "x>=z"),
    ] {
        let p = problem(&a, g)?;
        let cert = prove_order_cert(&p, limits).ok_or(g.to_owned())?;
        p.check_proof(&cert, limits)?;
    }
    Ok(())
}

#[test]
fn equality_at_boundary_cannot_prove_strict_sign() -> Result<()> {
    let limits = PolyLimits::default();
    let mut p = problem(&["x>y", "y>=z"], "x>z")?;
    let cert = prove_order_cert(&p, limits).ok_or("missing strict proof")?;
    p.assumptions[0] = parse_relation("x>=y")?;
    assert!(p.check_proof(&cert, limits).is_err());
    for g in ["x>z", "x!=z", "x<z", "x>=z+1"] {
        p.goal = parse_relation(g)?;
        assert!(prove_order_cert(&p, limits).is_none());
    }
    p.goal = parse_relation("(x-z)/(x-z)=1")?;
    assert!(prove_equality_cert(&p, limits).is_none());
    p.assumptions[0] = parse_relation("x>y")?;
    p.check_proof(
        &prove_equality_cert(&p, limits).ok_or("missing guard")?,
        limits,
    )?;
    Ok(())
}

#[test]
fn elimination_uses_products_and_lifted_assumptions() -> Result<()> {
    let limits = PolyLimits::default();
    for (a, g) in [
        (vec!["x+y=3", "x-y=1"], "x^3*y=8"),
        (vec!["x>=0", "sqrt(x)=y", "y=3"], "x=9"),
        (vec!["x>=y", "y>=z"], "sqrt(x-z)^2=x-z"),
        (vec!["x*y=1", "x*z=1"], "y=z"),
    ] {
        let mut p = problem(&a, g)?;
        let cert = prove_equality_cert(&p, limits).ok_or(g.to_owned())?;
        p.check_proof(&cert, limits)?;
        p.goal.lhs = expr::Expr::mk_add(p.goal.lhs, expr::Expr::int(1));
        assert!(p.check_proof(&cert, limits).is_err());
        assert!(prove_equality_cert(&p, limits).is_none());
    }
    Ok(())
}

#[test]
fn no_missing_domain_or_unjustified_cancellation() -> Result<()> {
    let limits = PolyLimits::default();
    for (a, g) in [
        (vec!["x*y=x*z"], "y=z"),
        (vec!["x>=z"], "sqrt(z-x)^2=z-x"),
        (vec!["x^2=y^2"], "x=y"),
    ] {
        assert!(prove_equality_cert(&problem(&a, g)?, limits).is_none());
    }
    Ok(())
}

#[test]
fn generated_chains_preserve_strictness_and_scaling() -> Result<()> {
    let limits = PolyLimits::default();
    for a in 1..=4 {
        for b in 1..=4 {
            for strict in [false, true] {
                let op = if strict { ">" } else { ">=" };
                let left = format!("{a}*x {op} y+1");
                let right = format!("{b}*y >= z-1");
                let goal = format!("{}*x {op} z+{}", a * b, b - 1);
                let mut p = problem(&[&left, &right], &goal)?;
                let cert = prove_order_cert(&p, limits).ok_or(goal)?;
                p.check_proof(&cert, limits)?;
                p.goal = parse_relation(&format!("{}*x >= z+{b}", a * b))?;
                assert!(prove_order_cert(&p, limits).is_none());
            }
        }
    }
    Ok(())
}
