use expr::{Expr, Poly, PolyLimits, parse, parse_relation};
use proof::{CertBuilder, Sign};
use prover::{
    ProverConfig, SolveOutcome, StepAction, Strategy, reduction, session::SearchSession,
    sign_search,
};
use verify::{L0Rule, Problem};

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;
fn problem(assumptions: &[&str], goal: &str) -> Result<Problem> {
    let goal = parse_relation(goal)?;
    let assumptions = assumptions
        .iter()
        .map(|r| parse_relation(r))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let mut vars = std::collections::BTreeSet::new();
    for a in assumptions.iter().chain([&goal]) {
        vars.extend(a.lhs.free_vars());
        vars.extend(a.rhs.free_vars())
    }
    Ok(Problem {
        variables: vars.into_iter().collect(),
        assumptions,
        goal,
    })
}
#[test]
fn basis_completion_and_replay() -> Result {
    let lim = PolyLimits::default();
    let mut p = problem(&["x*y=1", "x*z=1"], "y=z")?;
    let mut b = CertBuilder::new(lim);
    b.seed_assumptions(&p);
    let t = Poly::from_expr(&parse("y-z")?, lim)?;
    assert!(
        !b.reduce_ideal(&t, false)
            .ok_or("no normal form")?
            .remainder
            .is_zero()
    );
    let r = b.reduce_ideal(&t, true).ok_or("no completion")?;
    assert!(r.remainder.is_zero());
    let id = b.push_step(L0Rule::PolyIdentity {
        target: t.to_expr(),
        base: None,
        ideal_terms: r.terms,
    });
    let cert = b.finish(id);
    p.check_proof(&cert, lim)?;
    p.assumptions.pop();
    assert!(p.check_proof(&cert, lim).is_err());
    Ok(())
}
#[test]
fn sign_facts_track_orientation_and_strictness() -> Result {
    let lim = PolyLimits::default();
    let mut p = problem(&["x<y", "y<=z"], "x-z!=0")?;
    let mut b = CertBuilder::new(lim);
    b.seed_assumptions(&p);
    let e = parse("x-z")?;
    let id = b.sign(&e, Sign::Nonzero).ok_or("nonzero")?;
    assert_eq!(b.sign(&e, Sign::Nonzero), Some(id));
    p.check_proof(&b.finish(id), lim)?;
    p.assumptions[0] = parse_relation("x<=y")?;
    assert!(p.check_proof(&b.finish(id), lim).is_err());
    Ok(())
}
#[test]
fn independent_sos_blocks_and_substitution() -> Result {
    let lim = PolyLimits::default();
    let cfg = ProverConfig {
        max_sos_vars: 2,
        ..Default::default()
    };
    for (assumptions, g) in [
        (vec![], "a^2-2*a*b+b^2+c^2+2*c*d+d^2+e^2-2*e*f+f^2>=0"),
        (vec![], "a^2-2*a+b^2-4*b+c^2+6*c+14>=0"),
        (vec!["x=y+z"], "x^2-4*y*z>=0"),
        (vec!["x=y^2+1"], "x>0"),
        (vec![], "sqrt(2)+sqrt(3)>3"),
        (vec![], "root(81,4)=3"),
    ] {
        let p = problem(&assumptions, g)?;
        let cert = reduction::prove_reduced(&p, &cfg, lim).ok_or_else(|| g.to_owned())?;
        p.check_proof(&cert, lim).map_err(|e| format!("{g}: {e}"))?;
    }
    Ok(())
}
#[test]
fn automatic_branch_scope() -> Result {
    let lim = PolyLimits::default();
    let p = problem(&[], "x*(x^2+1)*x>=0")?;
    let cert = sign_search::prove_sign_tree(&p, &ProverConfig::default(), lim).ok_or("split")?;
    let split = cert.case_split.as_ref().ok_or("expected a case split")?;
    p.check_proof(&cert, lim)?;
    assert!(p.check_proof(&split.nonneg_branch, lim).is_err());
    assert!(
        sign_search::prove_sign_tree(
            &p,
            &ProverConfig {
                max_multistep_depth: 0,
                ..Default::default()
            },
            lim
        )
        .is_none()
    );
    Ok(())
}
#[test]
fn session_reuses_only_scoped_proofs() -> Result {
    let s = SearchSession::default();
    let cfg = ProverConfig::default();
    let p = problem(&["x>=y", "y>=z"], "x>=z")?;
    let c = s.solve_action(&p, &StepAction::InsertBridge { expr: "y".into() }, &cfg)?;
    p.check_proof(&c, PolyLimits::default())?;
    let before = s.hits();
    assert!(matches!(s.solve(&p, &cfg), SolveOutcome::Proved(_)));
    assert!(s.hits() > before);
    let mut wrong = p.clone();
    wrong.assumptions.pop();
    assert!(!matches!(s.solve(&wrong, &cfg), SolveOutcome::Proved(_)));
    let mut weak = p.clone();
    weak.goal.lhs = Expr::mk_add(weak.goal.lhs, Expr::int(1));
    let before = s.hits();
    let SolveOutcome::Proved(c) = s.solve(&weak, &cfg) else {
        return Err("weak".into());
    };
    weak.check_proof(&c, PolyLimits::default())?;
    assert!(s.hits() > before);
    Ok(())
}

#[test]
fn guarded_substitution_and_negative_denominators() -> Result {
    let lim = PolyLimits::default();
    let cfg = ProverConfig::default();
    let mut p = problem(&["x=y+z", "y=w^2"], "x-z>=0")?;
    let cert = reduction::substitute(&p, &cfg, lim).ok_or("missing substitution")?;
    p.check_proof(&cert, lim)?;
    p.assumptions.pop();
    assert!(p.check_proof(&cert, lim).is_err());
    for a in ["x>0", "x<0"] {
        let p = problem(&[a, "x*y=x*z"], "y=z")?;
        let c = proof::prove_equality_cert(&p, lim).ok_or("cancellation")?;
        p.check_proof(&c, lim)?;
    }
    let p = problem(&["x>=0", "x*y=x*z"], "y=z")?;
    assert!(proof::prove_equality_cert(&p, lim).is_none());
    let p = problem(&["x<0"], "sqrt((-1)/x)^2=(-1)/x")?;
    let c = proof::prove_equality_cert(&p, lim).ok_or("negative denominator")?;
    p.check_proof(&c, lim)?;
    let p = problem(&["x<0", "y=1"], "y/x>0")?;
    assert!(reduction::prove_reduced(&p, &cfg, lim).is_none());
    Ok(())
}

#[test]
fn bounded_search_reports_budget_and_rejects_bad_domains() -> Result {
    let cfg = ProverConfig {
        max_sos_vars: 0,
        max_multistep_depth: 0,
        max_counterexample_samples: 0,
        ..Default::default()
    };
    let p = problem(&[], "x^2-2*x*y+y^2>=0")?;
    let (_, trace) = prover::BaselineStrategy.solve_traced(&p, &cfg);
    assert!(trace.iter().any(|t| t.sos_events.size_limit > 0));
    let p = problem(&["x>=0"], "x/x=1")?;
    assert!(!matches!(
        prover::BaselineStrategy.solve(&p, &cfg),
        SolveOutcome::Proved(_)
    ));
    let p = problem(&["x<=0"], "sqrt((-1)/x)^2=(-1)/x")?;
    assert!(proof::prove_equality_cert(&p, PolyLimits::default()).is_none());
    Ok(())
}

#[test]
fn wrong_root_and_corrupt_block_do_not_replay() -> Result {
    let lim = PolyLimits::default();
    let cfg = ProverConfig::default();
    let p = problem(&[], "sqrt(2)+sqrt(3)>4")?;
    assert!(reduction::prove_reduced(&p, &cfg, lim).is_none());
    let p = problem(&[], "root(16,4)=-2")?;
    assert!(reduction::prove_reduced(&p, &cfg, lim).is_none());
    let p = problem(&[], "a^2-2*a*b+b^2+c^2+2*c*d+d^2>=0")?;
    let mut cert = reduction::prove_reduced(&p, &cfg, lim).ok_or("blocks")?;
    let L0Rule::PolyIdentity { target, .. } = &mut cert.steps[cert.conclusion] else {
        return Err("expected identity".into());
    };
    *target = Expr::int(-1);
    assert!(p.check_proof(&cert, lim).is_err());
    Ok(())
}
