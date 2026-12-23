use super::*;
use crate::{BaselineStrategy, ProverConfig, SolveOutcome, Strategy};
use expr::{PolyLimits, parse_relation};
use verify::{Problem, ProofCert, verify_proof};
#[test]
fn reduction_rejects_invalid_children_before_relocation() {
    let p = Problem {
        variables: vec!["x".into()],
        assumptions: vec![],
        goal: parse_relation("x^2+1 >= 0").unwrap(),
    };
    let action = StepAction::InsertBridge { expr: "1".into() };
    let plan = Reduction::plan(&p, &action).unwrap();
    let limits = PolyLimits::default();
    let mut children = Vec::new();
    for sub in plan.subgoals() {
        let SolveOutcome::Proved(cert) = BaselineStrategy.solve(sub, &ProverConfig::default())
        else {
            panic!("missing child")
        };
        children.push(cert);
    }
    plan.compose(&children, limits).unwrap();
    children.swap(0, 1);
    assert!(
        plan.compose(&children, limits)
            .unwrap_err()
            .contains("child 0")
    );
    children[0].conclusion = usize::MAX;
    assert!(plan.compose(&children, limits).is_err());
    assert!(plan.compose(&children[..1], limits).is_err());
}

fn assert_minimal_step_solves(prob: &StepProblem, action: StepAction) -> ProofCert {
    let resp = handle_step_request(StepRequest::Step {
        problem: prob.clone(),
        action,
        check_counterexample: true,
        try_fast_leaf: true,
        ce_samples: 256,
        minimal_leaf: true,
    });
    assert!(
        resp.ok && resp.status == "solved",
        "expected solved, got status={} ok={} subgoals={:?} err={:?}",
        resp.status,
        resp.ok,
        resp.subgoals,
        resp.error
    );
    let cert = resp.cert.expect("missing cert");
    verify_proof(&prob.to_problem().unwrap(), &cert, PolyLimits::default())
        .expect("must pass independent L0 verify");
    cert
}

#[test]
fn step_env_insert_bridge_solves_and_verifies_l0() {
    let prob = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec!["a >= 0".into(), "b >= 0".into(), "c >= 0".into()],
        goal: "a^2 + b^2 + c^2 + 3 >= 2*a + 2*b + 2*c".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(
        &prob,
        StepAction::InsertBridge {
            expr: "(a^2 + 1) + (b^2 + 1) + (c^2 + 1)".into(),
        },
    );
}

#[test]
fn step_env_refutes_false_bridge_with_exact_rational_counterexample() {
    let prob = StepProblem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec!["a > 0".into(), "b > 0".into()],
        goal: "a^2 + b^2 >= 2*a*b".into(),
        bound_constant: None,
    };
    let resp = handle_step_request(StepRequest::Step {
        problem: prob,
        action: StepAction::InsertBridge {
            expr: "3*a*b".into(),
        },
        check_counterexample: true,
        try_fast_leaf: true,
        ce_samples: 256,
        minimal_leaf: true,
    });
    assert!(resp.ok);
    assert_eq!(resp.status, "refuted");
    assert_eq!(resp.refuted_subgoal_idx, Some(0));
    assert!(resp.counterexample.is_some());
}

#[test]
fn step_env_add_lemma_cut_composes_pure_l0() {
    let prob = StepProblem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec!["a >= 0".into(), "b >= 0".into()],
        goal: "a^2 + b^2 + 1 >= 2*a*b".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(
        &prob,
        StepAction::AddLemma {
            lemma: "a^2 + b^2 >= 2*a*b".into(),
        },
    );
}

#[test]
fn step_env_case_split_and_abs_compose_pure_l0() {
    let prob = StepProblem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec!["a > 0".into()],
        goal: "abs(a - b) + b >= a".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(
        &prob,
        StepAction::CaseSplit {
            expr: "a - b".into(),
        },
    );
}

#[test]
fn step_env_ravi_subst_minimal_leaf_l0() {
    // Requires positive-orthant weights rx > 0, ry > 0, rz > 0 after Ravi substitution!
    let prob = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec!["a + b > c".into(), "b + c > a".into(), "c + a > b".into()],
        goal: "a^2*(b + c - a) + b^2*(c + a - b) + c^2*(a + b - c) <= 3*a*b*c".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(
        &prob,
        StepAction::Substitute {
            kind: "ravi".into(),
            order: None,
            scales: None,
        },
    );
}

#[test]
fn step_env_two_step_homogenize_then_titu_nesbitt_minimal_leaf() {
    // Exact 2-step example: a+b+c = 1 |- a/(1-a) + b/(1-b) + c/(1-c) >= 3/2
    let prob = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            "a > 0".into(),
            "b > 0".into(),
            "c > 0".into(),
            "a + b + c = 1".into(),
        ],
        goal: "a/(1 - a) + b/(1 - b) + c/(1 - c) >= 3/2".into(),
        bound_constant: None,
    };
    // Step 1: Homogenize -> produces unconstrained Nesbitt `a/(b+c) + b/(c+a) + c/(a+b) >= 3/2`
    let act1 = StepAction::Homogenize { expr: None };
    let r1 = handle_step_request(StepRequest::Step {
        problem: prob.clone(),
        action: act1.clone(),
        check_counterexample: true,
        try_fast_leaf: true,
        ce_samples: 256,
        minimal_leaf: true,
    });
    assert!(r1.ok);
    if r1.status == "solved" {
        verify_proof(
            &prob.to_problem().unwrap(),
            r1.cert.as_ref().unwrap(),
            PolyLimits::default(),
        )
        .unwrap();
    } else {
        assert_eq!(r1.status, "subgoals");
        assert_eq!(r1.subgoals.len(), 1);
        // Step 2: CauchyHolder(titu) on the homogenized subgoal!
        let c_sub = assert_minimal_step_solves(
            &r1.subgoals[0],
            StepAction::CauchyHolder {
                kind: "titu".into(),
                weights: Some(vec!["a".into(), "b".into(), "c".into()]),
            },
        );
        // Compose Step 1 + Step 2!
        let comp = handle_step_request(StepRequest::Compose {
            problem: prob.clone(),
            action: act1,
            child_certs: vec![c_sub],
        });
        assert!(comp.ok && comp.status == "solved", "err: {:?}", comp.error);
        verify_proof(
            &prob.to_problem().unwrap(),
            comp.cert.as_ref().unwrap(),
            PolyLimits::default(),
        )
        .unwrap();
    }
}

#[test]
fn step_env_imo_2001_p2_holder_minimal_leaf() {
    let prob = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
        goal: "a/sqrt(a^2 + 8*b*c) + b/sqrt(b^2 + 8*c*a) + c/sqrt(c^2 + 8*a*b) >= 1".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(
        &prob,
        StepAction::CauchyHolder {
            kind: "recip_radical_holder".into(),
            weights: None,
        },
    );
}

#[test]
fn step_env_sum_bound_tangent_and_term_bound_minimal_leaf() {
    // 1. Tangent line on 4 variables!
    let p_tan = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into(), "d".into()],
        assumptions: vec![
            "a > 0".into(),
            "b > 0".into(),
            "c > 0".into(),
            "d > 0".into(),
            "a + b + c + d = 4".into(),
        ],
        goal: "1/(1 + a^2) + 1/(1 + b^2) + 1/(1 + c^2) + 1/(1 + d^2) >= 2".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(
        &p_tan,
        StepAction::SumBound {
            kind: "tangent".into(),
            bound: None,
        },
    );

    // 2. 2-step `AddLemma` + `SumBound(term_bound)` replacing 160-line hardcoded patch!
    // Given `a*b + b*c + c*a = 3`, prove `sum 1/(1 + a^2*(b+c)) <= 1/(a*b*c)`:
    let p_patch = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            "a > 0".into(),
            "b > 0".into(),
            "c > 0".into(),
            "a*b + b*c + c*a = 3".into(),
        ],
        goal: "1/(1 + a^2*(b + c)) + 1/(1 + b^2*(c + a)) + 1/(1 + c^2*(a + b)) <= 1/(a*b*c)".into(),
        bound_constant: None,
    };
    let act_lem = StepAction::AddLemma {
        lemma: "1 >= a*b*c".into(),
    };
    let r_lem = handle_step_request(StepRequest::Step {
        problem: p_patch.clone(),
        action: act_lem.clone(),
        check_counterexample: true,
        try_fast_leaf: false,
        ce_samples: 128,
        minimal_leaf: true,
    });
    assert_eq!(r_lem.subgoals.len(), 2);
    // Subgoal 0 (`1 >= a*b*c` under `ab+bc+ca=3`): degree-2 lift (`1 >= a^2*b^2*c^2` via PowerLift(2) + CallLeafSolver(6))!
    let r_sq = handle_step_request(StepRequest::Step {
        problem: r_lem.subgoals[0].clone(),
        action: StepAction::PowerLift { degree: 2 },
        check_counterexample: false,
        try_fast_leaf: false,
        ce_samples: 0,
        minimal_leaf: true,
    });
    let c_sq_leaf = assert_minimal_step_solves(
        &r_sq.subgoals[0],
        StepAction::CallLeafSolver {
            max_sos_degree: 6,
            max_multistep_depth: 0,
        },
    );
    let c_lem0 = handle_step_request(StepRequest::Compose {
        problem: r_lem.subgoals[0].clone(),
        action: StepAction::PowerLift { degree: 2 },
        child_certs: vec![c_sq_leaf],
    })
    .cert
    .unwrap();
    // Subgoal 1: `SumBound(term_bound, "1/(3*a)")` closes in 1 step on MinimalLeafStrategy!
    let c_lem1 = assert_minimal_step_solves(
        &r_lem.subgoals[1],
        StepAction::SumBound {
            kind: "term_bound".into(),
            bound: Some("1/(3*a)".into()),
        },
    );
    let full = handle_step_request(StepRequest::Compose {
        problem: p_patch.clone(),
        action: act_lem,
        child_certs: vec![c_lem0, c_lem1],
    });
    assert!(full.ok && full.status == "solved", "err: {:?}", full.error);
    verify_proof(
        &p_patch.to_problem().unwrap(),
        full.cert.as_ref().unwrap(),
        PolyLimits::default(),
    )
    .unwrap();
}

#[test]
fn step_env_prod_bound_and_substitutions_minimal_leaf() {
    // 1. ProdBound(factor_amgm)
    let p_prod = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
        goal: "(a + b)*(b + c)*(c + a) >= 8*a*b*c".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(
        &p_prod,
        StepAction::ProdBound {
            kind: "factor_amgm".into(),
        },
    );

    // 2a. 1-step Substitute(even_power) on degree-6 symmetric `x^6 + y^6 + z^6 >= 3*x^2*y^2*z^2`!
    let p_deg6 = StepProblem {
        variables: vec!["x".into(), "y".into(), "z".into()],
        assumptions: vec![],
        goal: "x^6 + y^6 + z^6 >= 3*x^2*y^2*z^2".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(
        &p_deg6,
        StepAction::Substitute {
            kind: "even_power".into(),
            order: None,
            scales: None,
        },
    );

    // 2b. 2-step Substitute(even_power) + Substitute(buffalo) on Motzkin's famous non-SOS polynomial!
    let p_motz = StepProblem {
        variables: vec!["x".into(), "y".into(), "z".into()],
        assumptions: vec![],
        goal: "x^4*y^2 + x^2*y^4 + z^6 >= 3*x^2*y^2*z^2".into(),
        bound_constant: None,
    };
    let act_ev = StepAction::Substitute {
        kind: "even_power".into(),
        order: None,
        scales: None,
    };
    let r_ev = handle_step_request(StepRequest::Step {
        problem: p_motz.clone(),
        action: act_ev.clone(),
        check_counterexample: true,
        try_fast_leaf: false,
        ce_samples: 128,
        minimal_leaf: true,
    });
    assert_eq!(r_ev.subgoals.len(), 1);
    let c_motz_sub = assert_minimal_step_solves(
        &r_ev.subgoals[0],
        StepAction::Substitute {
            kind: "buffalo".into(),
            order: None,
            scales: None,
        },
    );
    let comp_motz = handle_step_request(StepRequest::Compose {
        problem: p_motz.clone(),
        action: act_ev,
        child_certs: vec![c_motz_sub],
    });
    assert!(
        comp_motz.ok && comp_motz.status == "solved",
        "err: {:?}",
        comp_motz.error
    );
    verify_proof(
        &p_motz.to_problem().unwrap(),
        comp_motz.cert.as_ref().unwrap(),
        PolyLimits::default(),
    )
    .unwrap();

    // 2c. 2-step Substitute(recip) + Homogenize on `1/a + 1/b + 1/c = 3 |- 1/a^2 + 1/b^2 + 1/c^2 >= 3`!
    let p_rc = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            "a > 0".into(),
            "b > 0".into(),
            "c > 0".into(),
            "1/a + 1/b + 1/c = 3".into(),
        ],
        goal: "1/a^2 + 1/b^2 + 1/c^2 >= 3".into(),
        bound_constant: None,
    };
    let act_rc = StepAction::Substitute {
        kind: "recip".into(),
        order: None,
        scales: None,
    };
    let r_rc = handle_step_request(StepRequest::Step {
        problem: p_rc.clone(),
        action: act_rc.clone(),
        check_counterexample: true,
        try_fast_leaf: false,
        ce_samples: 128,
        minimal_leaf: true,
    });
    assert_eq!(r_rc.subgoals.len(), 1);
    let c_rc_sub =
        assert_minimal_step_solves(&r_rc.subgoals[0], StepAction::Homogenize { expr: None });
    let comp_rc = handle_step_request(StepRequest::Compose {
        problem: p_rc.clone(),
        action: act_rc,
        child_certs: vec![c_rc_sub],
    });
    assert!(
        comp_rc.ok && comp_rc.status == "solved",
        "err: {:?}",
        comp_rc.error
    );
    verify_proof(
        &p_rc.to_problem().unwrap(),
        comp_rc.cert.as_ref().unwrap(),
        PolyLimits::default(),
    )
    .unwrap();

    // 3a. 1-step Substitute(prod_one_param) on `a*b*c = 1 |- a + b + c >= 3`!
    let p_p1_fast = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            "a > 0".into(),
            "b > 0".into(),
            "c > 0".into(),
            "a*b*c = 1".into(),
        ],
        goal: "a + b + c >= 3".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(
        &p_p1_fast,
        StepAction::Substitute {
            kind: "prod_one_param".into(),
            order: None,
            scales: None,
        },
    );

    // 3b. 2-step Substitute(prod_one_poly) + Substitute(buffalo) on degree-6 `a*b*c = 1 |- a^2 + b^2 + c^2 >= a + b + c`!
    let p_p1 = StepProblem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            "a > 0".into(),
            "b > 0".into(),
            "c > 0".into(),
            "a*b*c = 1".into(),
        ],
        goal: "a^2 + b^2 + c^2 >= a + b + c".into(),
        bound_constant: None,
    };
    let act_p1 = StepAction::Substitute {
        kind: "prod_one_poly".into(),
        order: None,
        scales: None,
    };
    let r_p1 = handle_step_request(StepRequest::Step {
        problem: p_p1.clone(),
        action: act_p1.clone(),
        check_counterexample: true,
        try_fast_leaf: false,
        ce_samples: 128,
        minimal_leaf: true,
    });
    assert_eq!(r_p1.subgoals.len(), 1);
    let c_p1_sub = assert_minimal_step_solves(
        &r_p1.subgoals[0],
        StepAction::Substitute {
            kind: "buffalo".into(),
            order: None,
            scales: None,
        },
    );
    let comp_p1 = handle_step_request(StepRequest::Compose {
        problem: p_p1.clone(),
        action: act_p1,
        child_certs: vec![c_p1_sub],
    });
    assert!(
        comp_p1.ok && comp_p1.status == "solved",
        "err: {:?}",
        comp_p1.error
    );
    verify_proof(
        &p_p1.to_problem().unwrap(),
        comp_p1.cert.as_ref().unwrap(),
        PolyLimits::default(),
    )
    .unwrap();

    // 4. Substitute(sqrt_var) + CauchyHolder(titu) 2-step!
    let p_sq = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
            goal: "a/(sqrt(b) + sqrt(c)) + b/(sqrt(c) + sqrt(a)) + c/(sqrt(a) + sqrt(b)) >= (sqrt(a) + sqrt(b) + sqrt(c))/2".into(),
        bound_constant: None,
};
    let act_sq = StepAction::Substitute {
        kind: "sqrt_var".into(),
        order: None,
        scales: None,
    };
    let r_sq = handle_step_request(StepRequest::Step {
        problem: p_sq.clone(),
        action: act_sq.clone(),
        check_counterexample: true,
        try_fast_leaf: true,
        ce_samples: 128,
        minimal_leaf: true,
    });
    assert!(r_sq.ok);
    if r_sq.status != "solved" {
        let c_titu = assert_minimal_step_solves(
            &r_sq.subgoals[0],
            StepAction::CauchyHolder {
                kind: "titu".into(),
                weights: None,
            },
        );
        let comp = handle_step_request(StepRequest::Compose {
            problem: p_sq.clone(),
            action: act_sq,
            child_certs: vec![c_titu],
        });
        assert!(comp.ok && comp.status == "solved", "err: {:?}", comp.error);
    }
}

#[test]
fn comparison_requires_evidence_for_both_results() {
    let compare = |a: &str, b: &str| {
        handle_step_request(StepRequest::CheckConstantsEqual {
            a: a.into(),
            b: b.into(),
        })
        .status
    };
    assert_eq!(compare("1/2", "2/4"), "equal");
    assert_eq!(compare("sqrt(8)", "2*sqrt(2)"), "equal");
    assert_eq!(compare("sqrt(2)", "3/2"), "unequal");
    // The two 128-bit enclosures intersect, but the constants differ.
    assert_ne!(compare("sqrt(2)", "sqrt(2)+1/2^160"), "equal");
    assert_eq!(compare("1/0", "1/0"), "unknown");
    assert_eq!(compare("x", "x"), "invalid");
}

#[test]
fn plans_reject_unknown_variables_partial_splits_and_invalid_permutations() {
    let p = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![],
        goal: parse_relation("a+b >= b+a").unwrap(),
    };
    for action in [
        StepAction::InsertBridge {
            expr: "undeclared".into(),
        },
        StepAction::AddLemma {
            lemma: "x>=0".into(),
        },
        StepAction::CaseSplit { expr: "a/b".into() },
        StepAction::CaseSplit { expr: "a^b".into() },
        StepAction::CaseSplit {
            expr: "abs(a)".into(),
        },
        StepAction::Substitute {
            kind: "buffalo".into(),
            order: Some(vec!["a".into(), "a".into()]),
            scales: None,
        },
    ] {
        assert!(Reduction::plan(&p, &action).is_err(), "{action:?}");
    }
    let mut wire = StepProblem::from_problem(&p);
    wire.bound_constant = Some("a".into());
    assert!(wire.to_problem().is_err());
}

#[test]
fn strict_bridge_splits_follow_the_kernel() {
    for (source, first, second) in [
        ("a>b", "a>0", "0>=b"),
        ("a<b", "a<0", "0<=b"),
        ("a=b", "a=0", "0=b"),
    ] {
        let p = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![],
            goal: parse_relation(source).unwrap(),
        };
        let action = StepAction::InsertBridge { expr: "0".into() };
        let children = generate_subgoals(&p, &action).unwrap();
        assert_eq!(children.len(), 2);
        assert_eq!(children[0].goal, parse_relation(first).unwrap());
        assert_eq!(children[1].goal, parse_relation(second).unwrap());
    }
}

#[test]
fn one_request_can_reuse_a_checked_child() {
    let p = Problem {
        variables: vec!["x".into()],
        assumptions: vec![],
        goal: parse_relation("x^2 >= 0").unwrap(),
    };
    crate::engine::with_step_strategy(true, |strategy| {
        let cfg = ProverConfig::default();
        let SolveOutcome::Proved(a) = strategy.solve(&p, &cfg) else {
            panic!("expected proof")
        };
        let SolveOutcome::Proved(b) = strategy.solve(&p, &cfg) else {
            panic!("expected proof")
        };
        assert_eq!(a, b);
        p.check_proof(&b, PolyLimits::default()).unwrap();
    })
}

#[test]
fn rational_bridge_uses_the_known_middle_denominator() {
    let p = StepProblem {
        variables: vec!["x".into()],
        assumptions: vec!["x > 0".into()],
        goal: "2/x >= 0".into(),
        bound_constant: None,
    };
    assert_minimal_step_solves(&p, StepAction::InsertBridge { expr: "1/x".into() });
}

#[test]
fn wire_rejects_an_out_of_scope_leaf_before_search() {
    let input = r#"{"cmd":"step","problem":{"variables":[],"assumptions":[],"goal":"x^2 >= 0"},"action":{"type":"call_leaf_solver"}}"#;
    let response = handle_step_request(serde_json::from_str(input).unwrap());
    assert!(!response.ok);
    assert_eq!(response.status, "invalid");
    assert!(response.cert.is_none());
}
