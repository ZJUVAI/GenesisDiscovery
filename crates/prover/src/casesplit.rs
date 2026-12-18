//! Pure-L0 case-splitting prover (`CaseSplitCert` totality: `P >= 0` or `-P >= 0`):
//! 1. Automatic `abs(E)` elimination (innermost-first recursive splitting up to depth 4).
//! 2. Vacuous-branch closure (`Gt(P)` + `Ge(-P)` => `Gt(0)` => `DivPosFactor` Ex Falso).
//! 3. Fallback WLOG / sign splitting for 2-variable and 3-variable inequalities.

use crate::sos::prove_inequality_sos;
use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, verify_proof};

const MAX_ABS_SPLIT_DEPTH: usize = 4;

fn problem_has_abs(problem: &Problem) -> bool {
    problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
        || problem
            .assumptions
            .iter()
            .any(|a| a.lhs.has_abs() || a.rhs.has_abs())
}

fn replace_abs_in_rel(rel: &Relation, target: &Expr, replacement: &Expr) -> Relation {
    Relation {
        lhs: rel.lhs.replace_abs(target, replacement),
        op: rel.op,
        rhs: rel.rhs.replace_abs(target, replacement),
    }
}

fn make_split_branches(problem: &Problem, split_expr: &Expr) -> (Problem, Problem) {
    let neg_split = Expr::mk_neg(split_expr.clone());

    let mut nonneg_assums: Vec<Relation> = problem
        .assumptions
        .iter()
        .map(|a| replace_abs_in_rel(a, split_expr, split_expr))
        .collect();
    nonneg_assums.push(Relation {
        lhs: split_expr.clone(),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let nonneg_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: nonneg_assums,
        goal: replace_abs_in_rel(&problem.goal, split_expr, split_expr),
    };

    let mut nonpos_assums: Vec<Relation> = problem
        .assumptions
        .iter()
        .map(|a| replace_abs_in_rel(a, split_expr, &neg_split))
        .collect();
    nonpos_assums.push(Relation {
        lhs: neg_split.clone(),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let nonpos_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: nonpos_assums,
        goal: replace_abs_in_rel(&problem.goal, split_expr, &neg_split),
    };

    (nonneg_prob, nonpos_prob)
}

/// Close a vacuous branch where assumptions contain contradicting signs `P > 0` and `-P >= 0`
/// (or `P >= 0` and `-P > 0`, or `P > 0` and `-P > 0`), deriving `0 > 0` and closing via
/// `DivPosFactor` (`0 == 0 * Q`). Always verified independently by `verify_proof`.
fn prove_vacuous_branch(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }

    // Collect polynomial assumptions with their strictness.
    let mut nonneg_polys: Vec<(usize, Poly, bool)> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
            || a.lhs.has_abs()
            || a.rhs.has_abs()
        {
            continue;
        }
        let (Ok(lp), Ok(rp)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        let Ok(diff) = lp.sub(&rp, limits) else {
            continue;
        };
        match a.op {
            RelOp::Gt => nonneg_polys.push((idx, diff, true)),
            RelOp::Ge => nonneg_polys.push((idx, diff, false)),
            RelOp::Lt => nonneg_polys.push((idx, diff.neg(), true)),
            RelOp::Le => nonneg_polys.push((idx, diff.neg(), false)),
            _ => {}
        }
    }

    let mut pair: Option<(usize, usize)> = None;
    'outer: for (i, (idx1, p1, strict1)) in nonneg_polys.iter().enumerate() {
        let neg_p1 = p1.neg();
        for (idx2, p2, strict2) in &nonneg_polys[i + 1..] {
            if (*strict1 || *strict2) && p2 == &neg_p1 {
                pair = Some((*idx1, *idx2));
                break 'outer;
            }
        }
    }
    let (idx1, idx2) = pair?;

    let mut steps = vec![
        L0Rule::Assume(idx1),    // 0
        L0Rule::Assume(idx2),    // 1
        L0Rule::AddNonNeg(0, 1), // 2: Gt(0)
    ];

    // Guard every syntactic denominator in the goal with `Gt(denom)` via `0 == 0 * denom`.
    let mut denom_guards: Vec<(Expr, usize)> = Vec::new();
    for d in problem
        .goal
        .lhs
        .denominators()
        .into_iter()
        .chain(problem.goal.rhs.denominators())
    {
        if d.has_radicals() || d.has_abs() {
            return None;
        }
        let (dn, dd) = Poly::rational_from_expr(&d, limits).ok()?;
        let guard_step = steps.len();
        steps.push(L0Rule::DivPosFactor {
            product_step: 2,
            pos_factor_step: 2,
            quotient: dn.to_expr(),
        });
        denom_guards.push((d.clone(), guard_step));
        if dd != Poly::one() {
            let dd_expr = dd.to_expr();
            let dd_step = steps.len();
            steps.push(L0Rule::DivPosFactor {
                product_step: 2,
                pos_factor_step: 2,
                quotient: dd_expr.clone(),
            });
            denom_guards.push((dd_expr, dd_step));
        }
    }

    // Build target polynomial `n1*d2 - n2*d1` (all denominators are guarded strictly positive).
    let (n1, d1) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (n2, d2) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let diff = n1
        .mul(&d2, limits)
        .ok()?
        .sub(&n2.mul(&d1, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Le | RelOp::Lt => diff.neg(),
        _ => diff,
    };

    let concl = steps.len();
    steps.push(L0Rule::DivPosFactor {
        product_step: 2,
        pos_factor_step: 2,
        quotient: target_poly.to_expr(),
    });

    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        steps,
        denom_guards,
        conclusion: concl,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Automatically eliminate `abs(E)` by splitting on the innermost polynomial argument `E`
/// (`E >= 0` vs `-E >= 0`), up to `MAX_ABS_SPLIT_DEPTH`.
pub fn prove_via_abs_split(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
    depth: usize,
) -> Option<ProofCert> {
    if depth >= MAX_ABS_SPLIT_DEPTH || !problem_has_abs(problem) {
        return None;
    }

    // Collect innermost polynomial `abs(arg)` arguments from goal and assumptions.
    let mut args = problem.goal.lhs.abs_args();
    args.extend(problem.goal.rhs.abs_args());
    for a in &problem.assumptions {
        args.extend(a.lhs.abs_args());
        args.extend(a.rhs.abs_args());
    }

    let split_expr = args.into_iter().find(|arg| {
        !arg.has_abs()
            && !arg.has_transcendental()
            && arg.denominators().is_empty()
            && Poly::from_expr(arg, limits).is_ok()
    })?;

    let (nonneg_prob, nonpos_prob) = make_split_branches(problem, &split_expr);

    let solve_branch = |branch: &Problem| -> Option<ProofCert> {
        if problem_has_abs(branch) {
            prove_via_abs_split(branch, strategy, config, limits, depth + 1)
        } else if let Some(vac) = prove_vacuous_branch(branch, limits) {
            Some(vac)
        } else if let SolveOutcome::Proved(cert) = strategy.solve(branch, config) {
            Some(cert)
        } else {
            None
        }
    };

    let nonneg_cert = solve_branch(&nonneg_prob)?;
    let nonpos_cert = solve_branch(&nonpos_prob)?;

    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr,
            nonneg_branch: Box::new(nonneg_cert),
            nonpos_branch: Box::new(nonpos_cert),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn solve_leaf_sos(
    problem: &Problem,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if let Some(vac) = prove_vacuous_branch(problem, limits) {
        return Some(vac);
    }
    prove_inequality_sos(
        problem,
        config.max_multiplier_degree.min(2),
        config.max_sos_degree.min(6),
        config.max_sos_vars,
        limits,
    )
}

fn wrap_split(split_expr: Expr, nonneg: ProofCert, nonpos: ProofCert) -> ProofCert {
    ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr,
            nonneg_branch: Box::new(nonneg),
            nonpos_branch: Box::new(nonpos),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    }
}

/// Fallback WLOG / sign-split prover for 2-var and 3-var non-SOS inequalities without `abs` or radicals.
pub fn prove_via_wlog_split(
    problem: &Problem,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.goal.op == RelOp::Eq
        || problem_has_abs(problem)
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
    {
        return None;
    }
    let n = problem.variables.len();
    if !(2..=3).contains(&n) {
        return None;
    }

    // 1. For 2 variables: try ordering split `a - b >= 0` vs `-(a - b) >= 0`.
    if n == 2 {
        let a = Expr::var(&problem.variables[0]);
        let b = Expr::var(&problem.variables[1]);
        let diff = Expr::mk_sub(a, b);
        let (p1, p2) = make_split_branches(problem, &diff);
        if let Some(c1) = solve_leaf_sos(&p1, config, limits)
            && let Some(c2) = solve_leaf_sos(&p2, config, limits)
        {
            let cert = wrap_split(diff, c1, c2);
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
        return None;
    }

    // 2. For 3 variables: try full WLOG ordering split (`a-b`, `b-c`, `a-c`),
    //    testing the primary branch `a >= b >= c` FIRST so failed attempts cost only 1 SOS call!
    let va = Expr::var(&problem.variables[0]);
    let vb = Expr::var(&problem.variables[1]);
    let vc = Expr::var(&problem.variables[2]);
    let ab = Expr::mk_sub(va.clone(), vb.clone());
    let bc = Expr::mk_sub(vb, vc.clone());
    let ac = Expr::mk_sub(va, vc);

    try_three_split(problem, &ab, &bc, &ac, config, limits)
}

fn try_three_split(
    problem: &Problem,
    s1: &Expr,
    s2: &Expr,
    s3: &Expr,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let (p_ge, p_le) = make_split_branches(problem, s1);
    let (p_ge_ge, p_ge_le) = make_split_branches(&p_ge, s2);
    let (leaf_1, leaf_2) = make_split_branches(&p_ge_ge, s3);

    // Quick gate: if primary branch fails SOS, abort immediately!
    let c1 = solve_leaf_sos(&leaf_1, config, limits)?;
    let c2 = solve_leaf_sos(&leaf_2, config, limits)?;
    let branch_12 = wrap_split(s3.clone(), c1, c2);

    let (leaf_3, leaf_4) = make_split_branches(&p_ge_le, s3);
    let c3 = solve_leaf_sos(&leaf_3, config, limits)?;
    let c4 = solve_leaf_sos(&leaf_4, config, limits)?;
    let branch_34 = wrap_split(s3.clone(), c3, c4);
    let branch_ge = wrap_split(s2.clone(), branch_12, branch_34);

    let (p_le_ge, p_le_le) = make_split_branches(&p_le, s2);
    let (leaf_5, leaf_6) = make_split_branches(&p_le_ge, s3);
    let c5 = solve_leaf_sos(&leaf_5, config, limits)?;
    let c6 = solve_leaf_sos(&leaf_6, config, limits)?;
    let branch_56 = wrap_split(s3.clone(), c5, c6);

    let (leaf_7, leaf_8) = make_split_branches(&p_le_le, s3);
    let c7 = solve_leaf_sos(&leaf_7, config, limits)?;
    let c8 = solve_leaf_sos(&leaf_8, config, limits)?;
    let branch_78 = wrap_split(s3.clone(), c7, c8);
    let branch_le = wrap_split(s2.clone(), branch_56, branch_78);

    let cert = wrap_split(s1.clone(), branch_ge, branch_le);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
