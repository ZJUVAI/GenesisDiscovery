use expr::{Expr, PolyLimits, Requirement, parse_relation};
use prover::{
    ProverConfig,
    counterexample::domain_violation,
    planner::{Options, prove},
};
use std::collections::{BTreeMap, BTreeSet};
use verify::{Problem, verify_attainment, verify_domain_violation};
type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;
fn problem(assumptions: &[&str], goal: &str) -> Result<Problem> {
    let goal = parse_relation(goal)?;
    let assumptions = assumptions
        .iter()
        .map(|s| parse_relation(s))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let variables = assumptions
        .iter()
        .chain([&goal])
        .flat_map(|r| r.lhs.free_vars().into_iter().chain(r.rhs.free_vars()))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    Ok(Problem {
        variables,
        assumptions,
        goal,
    })
}

#[test]
fn domain_certificates_bind_to_original_operations() -> Result {
    for (a, g) in [
        (vec![], "0/x=0"),
        (vec!["x>=0"], "1/x>0"),
        (vec!["x>=0", "y>=0"], "(x^2+y^2)/(x+y)>=0"),
        (vec!["x>=0", "y>=0"], "x/(x+y)+y/(x+y)=1"),
        (vec![], "(x^2+y^2)/(x^2+y^2)=1"),
        (vec![], "sqrt(x)>=0"),
        (vec![], "x^(-2)>0"),
        (vec![], "x^(1/4)>=0"),
    ] {
        let p = problem(&a, g)?;
        let c = domain_violation(&p).ok_or(g.to_string())?;
        assert!(verify_domain_violation(&p, &c));
        let mut bad = c.clone();
        bad.requirement = Requirement::Nonzero(Expr::int(0));
        assert!(!verify_domain_violation(&p, &bad));
        bad = c.clone();
        bad.assignment.clear();
        assert!(!verify_domain_violation(&p, &bad));
    }
    assert!(domain_violation(&problem(&["x>0"], "0/x=0")?).is_none());
    assert!(domain_violation(&problem(&[], "x^(1/3)>=0")?).is_none());
    assert!(domain_violation(&problem(&["1/x>0"], "x/x=1")?).is_none());
    Ok(())
}

#[test]
fn equality_at_an_excluded_point_is_not_attainment() -> Result {
    let pt = BTreeMap::from([(
        "x".into(),
        num_rational::BigRational::from_integer(0.into()),
    )]);
    assert!(verify_attainment(&problem(&["x>=0"], "x>=0")?, &pt));
    assert!(!verify_attainment(&problem(&["x>0"], "x>=0")?, &pt));
    assert!(!verify_attainment(&problem(&[], "x/x>=1")?, &pt));
    assert!(!verify_attainment(&problem(&[], "x>0")?, &pt));
    Ok(())
}

#[test]
fn equivalent_views_replay_under_the_original_scope() -> Result {
    for (a, g) in [
        (vec![], "x^2+y^2+z^2 >= sqrt(2)*(x*y+y*z)"),
        (vec![], "(x-z)^2+(x+z-sqrt(2)*y)^2>=0"),
        (vec![], "(x-2)^4*(x+3)^2>=0"),
        (vec!["x>=0", "x<=1"], "x-x^3>=0"),
        (vec!["x^3+y^3<=2"], "x+y<=2"),
        (vec![], "x^4*y^2+x^2*y^4-3*x^2*y^2+1>=0"),
        (vec![], "0<=y^2*x^2*(y^2+x^2-3)+1"),
    ] {
        let p = problem(&a, g)?;
        let (c, stats) = prove(&p, &ProverConfig::default(), &Options::default());
        let c = c.ok_or_else(|| format!("{g} {stats:?}"))?;
        p.check_proof(&c, PolyLimits::default())?;
        let mut bad = p.clone();
        bad.goal = parse_relation("0>=1")?;
        assert!(bad.check_proof(&c, PolyLimits::default()).is_err());
    }
    Ok(())
}

#[test]
fn no_scope_or_budget_escape() -> Result {
    let mut opt = Options::default();
    opt.budget.states = 0;
    let cfg = ProverConfig::default();
    assert!(prove(&problem(&[], "x^2>=0")?, &cfg, &opt).0.is_none());
    for goal in ["x^2>=1", "x/x>=1", "1/x>=0", "x^3>=0"] {
        assert!(
            prove(&problem(&[], goal)?, &cfg, &Options::default())
                .0
                .is_none()
        )
    }
    Ok(())
}

#[test]
fn square_only_with_sign_proofs() -> Result {
    let p = problem(
        &["a>=0", "b>=0", "c>=0", "d>=0"],
        "sqrt((a+c)*(b+d))>=sqrt(a*b)+sqrt(c*d)",
    )?;
    let (c, s) = prove(&p, &ProverConfig::default(), &Options::default());
    p.check_proof(&c.ok_or_else(|| format!("{s:?}"))?, PolyLimits::default())?;
    let bad = problem(&[], "-sqrt(x^2+1)>=x")?;
    assert!(
        prove(&bad, &ProverConfig::default(), &Options::default())
            .0
            .is_none()
    );
    Ok(())
}

#[test]
fn generated_weighted_squares_are_independent_of_names_and_scale() -> Result {
    for (x, y) in [("a", "b"), ("m", "n"), ("q", "__r0")] {
        for k in 1..=5 {
            let goal = format!("{}*{x}^2+{}*{y}^2>= {}*{x}*{y}", k * k, 4, 4 * k);
            let p = problem(&[], &goal)?;
            let (c, _) = prove(&p, &ProverConfig::default(), &Options::default());
            p.check_proof(&c.ok_or(goal)?, PolyLimits::default())?;
        }
    }
    Ok(())
}

#[test]
fn split_replay_rejects_lost_bound_and_swapped_children() -> Result {
    let mut p = problem(&["x^3+y^3<=2"], "x+y<=2")?;
    let mut opt = Options::default();
    opt.disabled
        .extend(["scale".into(), "newton".into(), "multiplier".into()]);
    let (c, stats) = prove(&p, &ProverConfig::default(), &opt);
    let mut cert = c.ok_or_else(|| format!("{stats:?}"))?;
    p.check_proof(&cert, PolyLimits::default())?;
    let mut swapped = cert.clone();
    let branch = swapped.case_split.as_mut().ok_or("missing split")?;
    std::mem::swap(&mut branch.nonneg_branch, &mut branch.nonpos_branch);
    assert!(p.check_proof(&swapped, PolyLimits::default()).is_err());
    p.assumptions.clear();
    assert!(p.check_proof(&cert, PolyLimits::default()).is_err());
    cert.case_split = None;
    assert!(p.check_proof(&cert, PolyLimits::default()).is_err());
    Ok(())
}

#[test]
fn ablation_and_malformed_input() -> Result {
    let mut opt = Options::default();
    opt.disabled.insert("all".into());
    let p = problem(&[], "x^2>=0")?;
    let (c, stats) = prove(&p, &ProverConfig::default(), &opt);
    assert!(c.is_none());
    assert_eq!(stats.states, 0);
    let bad = Expr::mk_pow(Expr::int(2), Expr::int(i64::from(i32::MIN)));
    assert!(expr::Algebraic::from_constant_expr(&bad).is_none());
    Ok(())
}
