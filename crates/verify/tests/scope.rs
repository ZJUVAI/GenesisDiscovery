//! Adversarial certificates must fail independently of the search strategy.
use expr::{Expr, PolyLimits, parse, parse_relation};
use verify::{Homogenization, L0Rule::*, Problem, ProofCert, RadicalLift, verify_proof};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;
fn problem(goal: &str) -> TestResult<Problem> {
    Ok(Problem {
        variables: vec!["x".into()],
        assumptions: vec![],
        goal: parse_relation(goal)?,
    })
}
fn proof(steps: Vec<verify::L0Rule>) -> ProofCert {
    ProofCert {
        case_split: None,
        radical_lifts: vec![],
        homogenization: None,
        denom_guards: vec![],
        conclusion: steps.len() - 1,
        steps,
    }
}
fn lift(s: &str) -> TestResult<RadicalLift> {
    Ok(RadicalLift {
        var: "r".into(),
        radicand: parse(s)?,
        nonneg_step: 0,
        degree: 2,
    })
}

#[test]
fn circular_root_cannot_prove_false() -> TestResult {
    // r = sqrt(r^2+1) would imply -1 = 0.
    let mut c = proof(vec![
        SquareNonNeg(parse("r")?),
        ConstPos(num_rational::BigRational::from_integer(1.into())),
        AddNonNeg(0, 1),
        RadicalEq(0),
    ]);
    c.radical_lifts.push(RadicalLift {
        nonneg_step: 2,
        ..lift("r^2+1")?
    });
    assert!(verify_proof(&problem("0=1")?, &c, PolyLimits::default()).is_err());
    Ok(())
}

#[test]
fn declaration_alone_cannot_hide_an_undefined_root() -> TestResult {
    let mut c = proof(vec![ConstZero]);
    c.radical_lifts.push(lift("x")?);
    assert!(verify_proof(&problem("sqrt(x)=sqrt(x)")?, &c, PolyLimits::default()).is_err());
    Ok(())
}
fn normalize() -> ProofCert {
    let mut c = proof(vec![
        HomogUnit,
        ConstPos(num_rational::BigRational::from_integer(1.into())),
        PolyIdentity {
            target: Expr::Var("x".into()),
            base: Some(1),
            ideal_terms: vec![(Expr::int(1), 0)],
        },
    ]);
    c.homogenization = Some(Homogenization {
        scale_sum: Expr::Var("x".into()),
        pos_sum_step: None,
        check_origin: true,
    });
    c
}

#[test]
fn origin_does_not_cover_negative_rays() -> TestResult {
    assert!(verify_proof(&problem("x>=0")?, &normalize(), PolyLimits::default()).is_err());
    Ok(())
}

#[test]
fn scale_cannot_omit_a_free_direction() -> TestResult {
    let mut p = problem("x>0")?;
    p.variables.push("y".into());
    p.assumptions.push(parse_relation("y>0")?);
    p.assumptions.push(parse_relation("x>=0")?);
    assert!(verify_proof(&p, &normalize(), PolyLimits::default()).is_err());
    Ok(())
}

#[test]
fn nonnegative_orthant_allows_normalization() -> TestResult {
    let mut p = problem("x>=0")?;
    p.assumptions.push(parse_relation("x>=0")?);
    verify_proof(&p, &normalize(), PolyLimits::default())?;
    Ok(())
}

#[test]
fn root_cannot_capture_an_undeclared_goal_variable() -> TestResult {
    let mut c = proof(vec![SquareNonNeg(Expr::var("x")), RadicalNonNeg(0)]);
    c.radical_lifts.push(lift("x^2")?);
    assert!(matches!(
        verify_proof(&problem("r >= 0")?, &c, PolyLimits::default()),
        Err(verify::VerifyError::InvalidVariable(_))
    ));
    Ok(())
}

#[test]
fn invalid_root_degree_cannot_reach_weight_division() -> TestResult {
    let mut c = normalize();
    c.radical_lifts.push(RadicalLift {
        degree: 0,
        ..lift("x")?
    });
    assert!(matches!(
        verify_proof(&problem("x >= 0")?, &c, PolyLimits::default()),
        Err(verify::VerifyError::InvalidRadicalLift(0))
    ));
    Ok(())
}

#[test]
fn nested_roots_follow_declaration_order() -> TestResult {
    let mut p = problem("sqrt(sqrt(x)) >= 0")?;
    p.assumptions.push(parse_relation("x >= 0")?);
    let mut c = proof(vec![Assume(0), RadicalNonNeg(0), RadicalNonNeg(1)]);
    c.radical_lifts.push(lift("x")?);
    c.radical_lifts.push(RadicalLift {
        var: "s".into(),
        nonneg_step: 1,
        ..lift("r")?
    });
    verify_proof(&p, &c, PolyLimits::default())?;
    c.radical_lifts.swap(0, 1);
    assert!(matches!(
        verify_proof(&p, &c, PolyLimits::default()),
        Err(verify::VerifyError::InvalidRadicalLift(0))
    ));
    Ok(())
}

#[test]
fn normalization_cannot_hide_a_pole() -> TestResult {
    // The reciprocal is defined at x = 1 but not at x = 2.
    let mut p = problem("1/(1/(2-x)) = 2-x")?;
    p.assumptions.push(parse_relation("x >= 0")?);
    let mut c = normalize();
    c.steps.push(PolyIdentity {
        target: parse("2-x")?,
        base: Some(1),
        ideal_terms: vec![(Expr::int(-1), 0)],
    });
    c.denom_guards.push((parse("2-x")?, 3));
    c.steps.push(ConstZero);
    c.conclusion = 4;
    assert!(matches!(
        verify_proof(&p, &c, PolyLimits::default()),
        Err(verify::VerifyError::InvalidHomogenization(_))
    ));
    Ok(())
}

#[test]
fn fixed_exponents_require_exact_bindings_and_defined_goals() -> TestResult {
    let mut p = problem("2^x = 8")?;
    let c = proof(vec![ConstZero]);
    let limits = PolyLimits::default();
    for assumption in ["x = 3", "3 = x", "x = 6/2"] {
        p.assumptions = vec![parse_relation(assumption)?];
        verify_proof(&p, &c, limits)?;
    }
    for assumption in ["x >= 3", "x = 4", "x = x", "x = 0/0"] {
        p.assumptions = vec![parse_relation(assumption)?];
        assert!(verify_proof(&p, &c, limits).is_err());
    }
    p.assumptions = vec![parse_relation("x=0")?];
    for goal in ["(1/x)^x = 1", "sqrt(-1)^x = 1", "2^x / x = 0"] {
        p.goal = parse_relation(goal)?;
        assert!(verify_proof(&p, &c, limits).is_err(), "{goal}");
    }
    Ok(())
}

#[test]
fn power_substitution_preserves_assumption_indices() -> TestResult {
    let mut p = problem("x^2 >= 3")?;
    p.variables.push("n".into());
    p.assumptions = vec![parse_relation("x^n >= 3")?, parse_relation("n=2")?];
    let c = proof(vec![Assume(0)]);
    verify_proof(&p, &c, PolyLimits::default())?;
    p.assumptions[1] = parse_relation("n=3")?;
    assert!(verify_proof(&p, &c, PolyLimits::default()).is_err());
    Ok(())
}
