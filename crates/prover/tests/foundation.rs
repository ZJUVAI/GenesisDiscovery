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

#[test]
fn phase5a_radical_equalities_and_adaptive_bounds() -> Result {
    let lim = PolyLimits::default();
    let cfg = ProverConfig::default();

    // Positive radical equalities certified in pure L0 via DivPosFactor.
    for g in [
        "sqrt(4)=2",
        "sqrt(2)*sqrt(3)=sqrt(6)",
        "sqrt(9/2)=3/2*sqrt(2)",
        "sqrt(3+2*sqrt(2))=1+sqrt(2)",
        "root(2,3)*root(4,3)=2",
    ] {
        let p = problem(&[], g)?;
        let cert = proof::prove_equality_cert(&p, lim).ok_or_else(|| format!("missing: {g}"))?;
        p.check_proof(&cert, lim)?;
    }

    // Negative radical equality traps: must never produce a false proof.
    for g in ["sqrt(2)*sqrt(3)=-sqrt(6)", "sqrt(x^2)=x"] {
        let p = problem(&[], g)?;
        assert!(
            !matches!(
                prover::BaselineStrategy.solve(&p, &cfg),
                SolveOutcome::Proved(_)
            ),
            "false proof for {g}"
        );
    }

    // Adaptive refinement: gap < 5e-5 requires > 12 bisection steps.
    let tight = problem(&[], "sqrt(2)+sqrt(3)>314626/100000")?;
    let cert = reduction::prove_reduced(&tight, &cfg, lim).ok_or("tight adaptive bound")?;
    tight.check_proof(&cert, lim)?;

    // Insufficient denominator guard: x^2 >= 0 does not prove x^2 != 0.
    let bad_denom = problem(&[], "1/x^2>=0")?;
    assert!(!matches!(
        prover::BaselineStrategy.solve(&bad_denom, &cfg),
        SolveOutcome::Proved(_)
    ));

    // Domain escalation: polynomial denominator strictly positive via SOS.
    let pos_denom = problem(&[], "1/(x^2-2*x+3)>0")?;
    let SolveOutcome::Proved(c) = prover::BaselineStrategy.solve(&pos_denom, &cfg) else {
        return Err("expected escalated positive denominator proof".into());
    };
    pos_denom.check_proof(&c, lim)?;

    // Unattained bound `x > 0 => x >= 0`: proves bound 0 but must not claim an attained witness.
    let unattained = Problem {
        variables: vec!["x".into()],
        assumptions: vec![parse_relation("x>0")?],
        goal: parse_relation("x>=C")?,
    };
    let bo = prover::solve_bound(&unattained, &prover::BaselineStrategy, &cfg);
    assert_eq!(bo.evidence, verify::EvidenceLevel::Proved);
    assert!(
        bo.witness.is_none(),
        "unattained optimum must not report a witness"
    );

    // Weak triangle Ravi substitution preserves domain and replays cleanly.
    let ravi = problem(
        &["a+b>=c", "b+c>=a", "c+a>=b"],
        "a^2+b^2+c^2-a*b-b*c-c*a>=0",
    )?;
    let SolveOutcome::Proved(rc) = prover::BaselineStrategy.solve(&ravi, &cfg) else {
        return Err("expected triangle proof".into());
    };
    ravi.check_proof(&rc, lim)?;
    Ok(())
}

#[test]
fn phase5b_sparse_chordal_and_symmetry_sos() -> Result {
    let lim = PolyLimits::default();

    // 1. S_2-invariant target requiring anti-invariant square factor (x - y).
    let s2 = problem(&[], "(x-y)^2>=0")?;
    let c_s2 = prover::sparse_sos::prove_via_symmetry_sos(&s2, lim).ok_or("S2 anti-invariant")?;
    s2.check_proof(&c_s2, lim)?;

    // 2. Overlapping chordal cliques: shared coefficient on y^2 and z^2 must match globally.
    let chordal = problem(&[], "(x-y)^2+(y-z)^2+(z-w)^2>=0")?;
    let c_ch = prover::sparse_sos::prove_via_chordal_sos(&chordal, lim).ok_or("chordal")?;
    chordal.check_proof(&c_ch, lim)?;

    // 3. Symmetric target with asymmetric assumption must reject symmetry reduction.
    let asym = problem(&["x>=1"], "(x-y)^2>=0")?;
    assert!(
        prover::sparse_sos::prove_via_symmetry_sos(&asym, lim).is_none(),
        "asymmetric assumptions must not use symmetry reduction"
    );

    // 4. Rank-deficient (singular) PSD block on 3-var symmetric square.
    let sing = problem(&[], "(x+y+z)^2>=0")?;
    let c_sing = prover::sparse_sos::prove_via_symmetry_sos(&sing, lim).ok_or("singular PSD")?;
    sing.check_proof(&c_sing, lim)?;

    // 5. High-variable (8-var) unconstrained degree-2 PSD form (exact LDL^T, no SDP).
    let hv_psd = problem(
        &[],
        "(a1-a2)^2+(a2-a3)^2+(a3-a4)^2+(a4-a5)^2+(a5-a6)^2+(a6-a7)^2+(a7-a8)^2>=0",
    )?;
    let c_hv = prover::sparse_sos::prove_via_highvar_quadratic_sos(&hv_psd, lim)
        .ok_or("highvar quadratic PSD")?;
    hv_psd.check_proof(&c_hv, lim)?;

    // 6. Constrained 8-variable Chebyshev inequality (degree 2 with pairwise linear weights).
    let cheb = problem(
        &["a1>=a2", "a2>=a3", "a3>=a4", "b1>=b2", "b2>=b3", "b3>=b4"],
        "4*(a1*b1+a2*b2+a3*b3+a4*b4)>=(a1+a2+a3+a4)*(b1+b2+b3+b4)",
    )?;
    let c_cheb =
        prover::sparse_sos::prove_via_highvar_quadratic_sos(&cheb, lim).ok_or("8-var Chebyshev")?;
    cheb.check_proof(&c_cheb, lim)?;
    Ok(())
}

#[test]
fn phase5c_homog_free_child_and_local_bounds() -> Result {
    let lim = PolyLimits::default();
    let cfg = ProverConfig::default();

    // 1. Homogenization-free child SOS unlocks 4-var cube-root Holder (`mo_int_P10` regression).
    let mo10 = problem(
        &["a>0", "b>0", "c>0", "d>0"],
        "1<=a/(a^3+63*b*c*d)^(1/3)+b/(b^3+63*c*d*a)^(1/3)+c/(c^3+63*d*a*b)^(1/3)+d/(d^3+63*a*b*c)^(1/3)",
    )?;
    let SolveOutcome::Proved(c_mo10) = prover::BaselineStrategy.solve(&mo10, &cfg) else {
        return Err("expected mo_int_P10 proof via homog-free child SOS".into());
    };
    mo10.check_proof(&c_mo10, lim)?;

    // 2. Subterm-level power-ratio local bounding: `sum a^2/(a^2+2bc) >= 1` via `a^2/(a^2+b^2+c^2)`.
    let local_p = problem(
        &["a>0", "b>0", "c>0"],
        "a^2/(a^2+2*b*c)+b^2/(b^2+2*c*a)+c^2/(c^2+2*a*b)>=1",
    )?;
    let c_loc =
        prover::local_bound::prove_via_local_bounds(&local_p, lim).ok_or("local power-ratio")?;
    local_p.check_proof(&c_loc, lim)?;

    // 3. Negative weight flips local bound direction: `(-1)*(x^2) + (-1)*(y^2) >= -2*(x^2 + y^2)`.
    let neg_w = problem(&["x>0", "y>0"], "-1*(x^2)+(-1)*(y^2)>=-2*(x^2+y^2)")?;
    let c_nw = prover::local_bound::compose_weighted_local_bounds(
        &neg_w,
        &[parse("-1")?, parse("-1")?],
        &[parse("x^2")?, parse("y^2")?],
        &[parse("2*x^2")?, parse("2*y^2")?],
        lim,
    )
    .ok_or("negative weight flip")?;
    neg_w.check_proof(&c_nw, lim)?;

    // 4. Strict goal with zero residual must be rejected by weak local bounds.
    let strict_zero = problem(&["x>0", "y>0"], "x^2+y^2>x^2+y^2")?;
    assert!(
        prover::local_bound::compose_weighted_local_bounds(
            &strict_zero,
            &[parse("1")?, parse("1")?],
            &[parse("x^2")?, parse("y^2")?],
            &[parse("x^2")?, parse("y^2")?],
            lim,
        )
        .is_none()
    );
    Ok(())
}

#[test]
fn paired_symmetry_and_guarded_rational_subst() -> Result {
    let lim = PolyLimits::default();
    let cfg = ProverConfig::default();

    // 1. Paired-variable symmetry S_3^pair: Diaz-Metcalf (n=3, 6 variables).
    let dm = problem(
        &[
            "a1 > 0",
            "a2 > 0",
            "a3 > 0",
            "b1 >= a1",
            "b2 >= a2",
            "b3 >= a3",
            "b1 <= 2*a1",
            "b2 <= 2*a2",
            "b3 <= 2*a3",
        ],
        "b1^2 + b2^2 + b3^2 + 2*(a1^2 + a2^2 + a3^2) <= 3*(a1*b1 + a2*b2 + a3*b3)",
    )?;
    let cert_dm =
        prover::sparse_sos::prove_via_symmetry_sos(&dm, lim).ok_or("diaz-metcalf failed")?;
    dm.check_proof(&cert_dm, lim)?;

    // 2. Guarded rational explicit substitution: c = 1/(a*b) under a,b > 0.
    let rs = problem(
        &["a > 0", "b > 0", "c = 1/(a*b)"],
        "a*b*c + a^2 + b^2 >= 1 + 2*a*b",
    )?;
    let cert_rs = prover::reduction::substitute(&rs, &cfg, lim).ok_or("rational subst failed")?;
    rs.check_proof(&cert_rs, lim)?;
    Ok(())
}
