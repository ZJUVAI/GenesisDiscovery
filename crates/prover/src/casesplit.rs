//! Pure-L0 case-splitting prover (`CaseSplitCert` totality: `P >= 0` or `-P >= 0`):
//! 1. Automatic `abs(E)` elimination (innermost-first recursive splitting up to depth 4).
//! 2. Vacuous-branch closure (`Gt(P)` + `Ge(-P)` => `Gt(0)` => `DivPosFactor` Ex Falso).
//! 3. Fallback WLOG / sign splitting for 2-variable and 3-variable inequalities.

use crate::sos::prove_inequality_sos_no_homog;
use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use proof::CertBuilder;
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

const MAX_ABS_SPLIT_DEPTH: usize = 4;
const MAX_LINEAR_ABS_SPLIT_DEPTH: usize = 6;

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

pub(crate) fn make_split_branches(problem: &Problem, split_expr: &Expr) -> (Problem, Problem) {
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
pub(crate) fn prove_vacuous_branch(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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

/// Automatically eliminate `abs(E)` by splitting on the innermost polynomial (or rational,
/// at shallow depth) argument `E` (`E >= 0` vs `-E >= 0`), up to `MAX_ABS_SPLIT_DEPTH`
/// (or `MAX_LINEAR_ABS_SPLIT_DEPTH = 6` when all `abs` arguments and the goal are purely linear).
pub fn prove_via_abs_split(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
    depth: usize,
) -> Option<ProofCert> {
    if !problem_has_abs(problem) {
        return None;
    }

    // Collect innermost `abs(arg)` arguments from goal and assumptions.
    let mut args = problem.goal.lhs.abs_args();
    args.extend(problem.goal.rhs.abs_args());
    for a in &problem.assumptions {
        args.extend(a.lhs.abs_args());
        args.extend(a.rhs.abs_args());
    }

    let all_linear_abs = !args.is_empty()
        && !problem.goal.lhs.has_radicals()
        && !problem.goal.rhs.has_radicals()
        && problem.goal.lhs.denominators().is_empty()
        && problem.goal.rhs.denominators().is_empty()
        && args.iter().all(|arg| {
            !arg.has_abs()
                && !arg.has_transcendental()
                && arg.denominators().is_empty()
                && Poly::from_expr(arg, limits)
                    .map(|p| p.degree() <= 1)
                    .unwrap_or(false)
        });
    let max_depth = if all_linear_abs {
        MAX_LINEAR_ABS_SPLIT_DEPTH
    } else {
        MAX_ABS_SPLIT_DEPTH
    };
    if depth >= max_depth {
        return None;
    }

    let split_expr = args
        .iter()
        .find(|arg| {
            !arg.has_abs()
                && !arg.has_transcendental()
                && arg.denominators().is_empty()
                && Poly::from_expr(arg, limits).is_ok()
        })
        .or_else(|| {
            if depth < 2 {
                args.iter().find(|arg| {
                    !arg.has_abs()
                        && !arg.has_transcendental()
                        && !arg.has_radicals()
                        && Poly::rational_from_expr(arg, limits).is_ok()
                })
            } else {
                None
            }
        })?
        .clone();

    let (nonneg_prob, nonpos_prob) = make_split_branches(problem, &split_expr);

    let solve_branch = |branch: &Problem| -> Option<ProofCert> {
        if problem_has_abs(branch) {
            prove_via_abs_split(branch, strategy, config, limits, depth + 1)
        } else if let Some(vac) = prove_vacuous_branch(branch, limits) {
            Some(vac)
        } else if all_linear_abs
            && let Some(c) =
                prove_inequality_sos_no_homog(branch, 1, 2, branch.variables.len(), limits)
        {
            Some(c)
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
    prove_inequality_sos_no_homog(
        problem,
        config.max_multiplier_degree.min(2),
        config.max_sos_degree.min(6),
        config.max_sos_vars,
        limits,
    )
}

pub(crate) fn wrap_split(split_expr: Expr, nonneg: ProofCert, nonpos: ProofCert) -> ProofCert {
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

/// Pure-L0 3-Way Pigeonhole Split around `1`:
/// Among 3 real numbers `(a, b, c)`, at least one pair lies on the same side of `1`, so
/// `(a-1)(b-1) >= 0` OR `(b-1)(c-1) >= 0` OR `(c-1)(a-1) >= 0`.
///
/// Solves at most 3 Putinar SOS subproblems (each with just ONE extra quadratic weight `(u-1)(v-1) >= 0`,
/// keeping `base_nonneg.len() <= 4` so `sos.rs` automatically forms `w*(u-1)*(v-1) >= 0`!), then
/// compiles into a 6-leaf `CaseSplitCert` on `a-1, b-1, c-1` verified by `verify_proof`.
pub fn prove_via_pigeonhole_one(
    problem: &Problem,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3 {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    if problem.assumptions.iter().any(|a| {
        a.op == RelOp::Eq
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
            || a.lhs.has_transcendental()
            || a.rhs.has_transcendental()
    }) {
        return None;
    }

    // Only trigger on non-homogeneous degree 4..=6 polynomials that vanish at `(1, 1, 1)`.
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if dl != Poly::one() || dr != Poly::one() {
        return None;
    }
    let diff = nl.sub(&nr, limits).ok()?;
    if diff.is_homogeneous().is_some() || !(4..=6).contains(&diff.degree()) {
        return None;
    }
    let ones: std::collections::BTreeMap<String, num_rational::BigRational> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), num_rational::BigRational::from_integer(1.into())))
        .collect();
    if !diff
        .to_expr()
        .eval_rational(&ones)
        .is_ok_and(|v| v == num_rational::BigRational::from_integer(0.into()))
    {
        return None;
    }

    let a = Expr::Var(problem.variables[0].clone());
    let b = Expr::Var(problem.variables[1].clone());
    let c = Expr::Var(problem.variables[2].clone());

    // Try both `x^2 - 1` (e.g. `(a^2+2)(b^2+2)(c^2+2) >= 9*(ab+bc+ca)`) and `x - 1`!
    let split_modes = [
        (
            Expr::mk_sub(Expr::mk_pow(a.clone(), Expr::int(2)), Expr::int(1)),
            Expr::mk_sub(Expr::mk_pow(b.clone(), Expr::int(2)), Expr::int(1)),
            Expr::mk_sub(Expr::mk_pow(c.clone(), Expr::int(2)), Expr::int(1)),
        ),
        (
            Expr::mk_sub(a.clone(), Expr::int(1)),
            Expr::mk_sub(b.clone(), Expr::int(1)),
            Expr::mk_sub(c.clone(), Expr::int(1)),
        ),
    ];

    for (sa, sb, sc) in split_modes {
        let pair_ab = Expr::mk_mul(sa.clone(), sb.clone());
        let pair_bc = Expr::mk_mul(sb.clone(), sc.clone());
        let pair_ca = Expr::mk_mul(sc.clone(), sa.clone());

        // Solve with a MINIMAL 2-block SDP (`[1, pair_e]`) first (runs in ~15ms!),
        // falling back to `[all orig assumptions, pair_e]` if needed.
        let solve_with_pair = |pair_e: &Expr| -> Option<(ProofCert, bool)> {
            let p_min = Problem {
                variables: problem.variables.clone(),
                assumptions: vec![Relation {
                    lhs: pair_e.clone(),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                }],
                goal: problem.goal.clone(),
            };
            if let Some(cert) = prove_inequality_sos_no_homog(
                &p_min,
                config.max_multiplier_degree,
                config.max_sos_degree.max(6),
                config.max_sos_vars,
                limits,
            ) && cert.homogenization.is_none()
                && cert.case_split.is_none()
                && cert.radical_lifts.is_empty()
            {
                return Some((cert, true));
            }
            let mut p = problem.clone();
            p.assumptions.push(Relation {
                lhs: pair_e.clone(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
            let cert = prove_inequality_sos_no_homog(
                &p,
                config.max_multiplier_degree,
                config.max_sos_degree.max(6),
                config.max_sos_vars,
                limits,
            )?;
            if cert.homogenization.is_some()
                || cert.case_split.is_some()
                || !cert.radical_lifts.is_empty()
            {
                return None;
            }
            Some((cert, false))
        };

        let Some((cert_ab, min_ab)) = solve_with_pair(&pair_ab) else {
            continue;
        };
        let Some((cert_bc, min_bc)) = solve_with_pair(&pair_bc) else {
            continue;
        };
        let Some((cert_ca, min_ca)) = solve_with_pair(&pair_ca) else {
            continue;
        };

        let orig_len = problem.assumptions.len();
        let adapt_leaf = |pair_cert: &ProofCert,
                          is_min: bool,
                          pair_expr: &Expr,
                          idx1: usize,
                          idx2: usize|
         -> Option<ProofCert> {
            let mut steps = Vec::with_capacity(pair_cert.steps.len() + 4);
            let s1 = steps.len();
            steps.push(L0Rule::Assume(idx1));
            let s2 = steps.len();
            steps.push(L0Rule::Assume(idx2));
            let sm = steps.len();
            steps.push(L0Rule::MulNonNeg(s1, s2));
            let sp = steps.len();
            steps.push(L0Rule::PolyIdentity {
                target: pair_expr.clone(),
                base: Some(sm),
                ideal_terms: vec![],
            });

            let mut remap = Vec::with_capacity(pair_cert.steps.len());
            for rule in &pair_cert.steps {
                let nid = match rule {
                    L0Rule::Assume(idx) if is_min && *idx == 0 => sp,
                    L0Rule::Assume(idx) if !is_min && *idx == orig_len => sp,
                    L0Rule::Assume(idx) => {
                        let id = steps.len();
                        steps.push(L0Rule::Assume(*idx));
                        id
                    }
                    L0Rule::ConstPos(v) => {
                        let id = steps.len();
                        steps.push(L0Rule::ConstPos(v.clone()));
                        id
                    }
                    L0Rule::ConstZero => {
                        let id = steps.len();
                        steps.push(L0Rule::ConstZero);
                        id
                    }
                    L0Rule::SquareNonNeg(e) => {
                        let id = steps.len();
                        steps.push(L0Rule::SquareNonNeg(e.clone()));
                        id
                    }
                    L0Rule::AddNonNeg(x, y) => {
                        let id = steps.len();
                        steps.push(L0Rule::AddNonNeg(remap[*x], remap[*y]));
                        id
                    }
                    L0Rule::MulNonNeg(x, y) => {
                        let id = steps.len();
                        steps.push(L0Rule::MulNonNeg(remap[*x], remap[*y]));
                        id
                    }
                    L0Rule::MulPos(x, y) => {
                        let id = steps.len();
                        steps.push(L0Rule::MulPos(remap[*x], remap[*y]));
                        id
                    }
                    L0Rule::WeakenGtToGe(x) => {
                        let id = steps.len();
                        steps.push(L0Rule::WeakenGtToGe(remap[*x]));
                        id
                    }
                    L0Rule::PolyIdentity {
                        target,
                        base,
                        ideal_terms,
                    } => {
                        let id = steps.len();
                        steps.push(L0Rule::PolyIdentity {
                            target: target.clone(),
                            base: base.map(|b| remap[b]),
                            ideal_terms: ideal_terms
                                .iter()
                                .map(|(h, i)| (h.clone(), remap[*i]))
                                .collect(),
                        });
                        id
                    }
                    L0Rule::DivPosFactor {
                        product_step,
                        pos_factor_step,
                        quotient,
                    } => {
                        let id = steps.len();
                        steps.push(L0Rule::DivPosFactor {
                            product_step: remap[*product_step],
                            pos_factor_step: remap[*pos_factor_step],
                            quotient: quotient.clone(),
                        });
                        id
                    }
                    _ => return None,
                };
                remap.push(nid);
            }
            let denom_guards = pair_cert
                .denom_guards
                .iter()
                .map(|(de, sid)| (de.clone(), remap[*sid]))
                .collect();
            Some(ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: None,
                steps,
                denom_guards,
                conclusion: remap[pair_cert.conclusion],
            })
        };

        let Some(leaf_ge_ge) = adapt_leaf(&cert_ab, min_ab, &pair_ab, orig_len, orig_len + 1)
        else {
            continue;
        };
        let Some(leaf_ge_le_ge) = adapt_leaf(&cert_ca, min_ca, &pair_ca, orig_len + 2, orig_len)
        else {
            continue;
        };
        let Some(leaf_ge_le_le) =
            adapt_leaf(&cert_bc, min_bc, &pair_bc, orig_len + 1, orig_len + 2)
        else {
            continue;
        };
        let branch_ge_le = wrap_split(sc.clone(), leaf_ge_le_ge, leaf_ge_le_le);
        let branch_ge = wrap_split(sb.clone(), leaf_ge_ge, branch_ge_le);

        let Some(leaf_le_ge_ge) =
            adapt_leaf(&cert_bc, min_bc, &pair_bc, orig_len + 1, orig_len + 2)
        else {
            continue;
        };
        let Some(leaf_le_ge_le) = adapt_leaf(&cert_ca, min_ca, &pair_ca, orig_len + 2, orig_len)
        else {
            continue;
        };
        let branch_le_ge = wrap_split(sc, leaf_le_ge_ge, leaf_le_ge_le);
        let Some(leaf_le_le) = adapt_leaf(&cert_ab, min_ab, &pair_ab, orig_len, orig_len + 1)
        else {
            continue;
        };
        let branch_le = wrap_split(sb, branch_le_ge, leaf_le_le);

        let cert = wrap_split(sa, branch_ge, branch_le);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 Sphere Cubic Bound (`a^2 + b^2 + c^2 = 9 |- 2*(a+b+c) - a*b*c <= 10`):
/// 3-branch Pigeonhole `CaseSplitCert` picking `z^2 >= 3`, combined with exact Cauchy-Schwarz
/// `100 - (2*(a+b+c) - abc)^2 = (2*z - (x+y)*(2-xy))^2 + (xy+2)^2*(1 + (z^2-3) + (x-y)^2) - (x^2+y^2+z^2-9)*((xy+2)^2+(2-xy)^2+4) >= 0`
/// and 2-branch sign lift `A <= 10`.
pub fn prove_sphere_cubic_bound(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let v = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let sph_target = v[0]
        .pow(2, limits)
        .ok()?
        .add(&v[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&v[2].pow(2, limits).ok()?, limits)
        .ok()?
        .sub(&Poly::constant(c_int(9)), limits)
        .ok()?;
    let (sph_idx, sph_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == sph_target {
                Some((idx, 1i64))
            } else if n == sph_target.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if dl != Poly::one() || dr != Poly::one() {
        return None;
    }
    let goal_diff = match problem.goal.op {
        RelOp::Le => nr.sub(&nl, limits).ok()?,
        RelOp::Ge => nl.sub(&nr, limits).ok()?,
        _ => return None,
    };
    let a_poly = v[0]
        .add(&v[1], limits)
        .ok()?
        .add(&v[2], limits)
        .ok()?
        .scale(&c_int(2))
        .sub(
            &v[0].mul(&v[1], limits).ok()?.mul(&v[2], limits).ok()?,
            limits,
        )
        .ok()?;
    let expected_diff = Poly::constant(c_int(10)).sub(&a_poly, limits).ok()?;
    if goal_diff != expected_diff {
        return None;
    }

    let orig_len = problem.assumptions.len();
    let mk_leaf =
        |dist_idx: usize, z_ge_3_from_neg: bool, extra_count: usize| -> Option<ProofCert> {
            let x = &v[(dist_idx + 1) % 3];
            let y = &v[(dist_idx + 2) % 3];
            let z = &v[dist_idx];
            let xy = x.mul(y, limits).ok()?;
            let xpy = x.add(y, limits).ok()?;
            let xmy = x.sub(y, limits).ok()?;
            let two_m_xy = Poly::constant(c_int(2)).sub(&xy, limits).ok()?;
            let xy_p_2 = xy.add(&Poly::constant(c_int(2)), limits).ok()?;
            let cs_lin = z
                .scale(&c_int(2))
                .sub(&xpy.mul(&two_m_xy, limits).ok()?, limits)
                .ok()?;

            // Branch A >= 0: prove `100 - A^2 >= 0` -> `NonNegSquareDiff` -> `10 - A >= 0`!
            let mut b_pos = CertBuilder::new(limits);
            let sph_s = b_pos.push_step(L0Rule::Assume(sph_idx));
            let a_ge_0 = b_pos.push_step(L0Rule::Assume(orig_len + extra_count));
            let z2_m_3_s = if !z_ge_3_from_neg {
                b_pos.push_step(L0Rule::Assume(orig_len + extra_count - 1))
            } else {
                // `z^2 - 3 = (x^2+y^2+z^2 - 9) + (3 - x^2) + (3 - y^2) >= 0`!
                let s1 = b_pos.push_step(L0Rule::Assume(orig_len));
                let s2 = b_pos.push_step(L0Rule::Assume(orig_len + 1));
                let s12 = b_pos.push_step(L0Rule::AddNonNeg(s1, s2));
                let z2_m_3 = z
                    .pow(2, limits)
                    .ok()?
                    .sub(&Poly::constant(c_int(3)), limits)
                    .ok()?;
                b_pos.push_step(L0Rule::PolyIdentity {
                    target: z2_m_3.to_expr(),
                    base: Some(s12),
                    ideal_terms: vec![(Expr::int(sph_sign), sph_s)],
                })
            };
            let one_s = b_pos.push_step(L0Rule::ConstPos(c_int(1)));
            let sq_cs = b_pos.push_step(L0Rule::SquareNonNeg(cs_lin.to_expr()));
            let sq_xmy = b_pos.push_step(L0Rule::SquareNonNeg(xmy.to_expr()));
            let sq_xy2 = b_pos.push_step(L0Rule::SquareNonNeg(xy_p_2.to_expr()));
            let inner1 = b_pos.push_step(L0Rule::AddNonNeg(one_s, z2_m_3_s));
            let inner2 = b_pos.push_step(L0Rule::AddNonNeg(inner1, sq_xmy));
            let t2 = b_pos.push_step(L0Rule::MulNonNeg(sq_xy2, inner2));
            let sum_t = b_pos.push_step(L0Rule::AddNonNeg(sq_cs, t2));
            let ideal_q = xy_p_2
                .pow(2, limits)
                .ok()?
                .add(&two_m_xy.pow(2, limits).ok()?, limits)
                .ok()?
                .add(&Poly::constant(c_int(4)), limits)
                .ok()?
                .scale(&c_int(-sph_sign));
            let sq_diff_target = Poly::constant(c_int(100))
                .sub(&a_poly.pow(2, limits).ok()?, limits)
                .ok()?;
            let sq_diff = b_pos.push_step(L0Rule::PolyIdentity {
                target: sq_diff_target.to_expr(),
                base: Some(sum_t),
                ideal_terms: vec![(ideal_q.to_expr(), sph_s)],
            });
            let ten_s = b_pos.push_step(L0Rule::ConstPos(c_int(10)));
            let concl_pos = b_pos.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: ten_s,
                rhs_nonneg: a_ge_0,
                sq_diff,
            });
            let cert_pos = b_pos.finish(concl_pos);

            // Branch -A >= 0: `10 + (-A) >= 0`!
            let mut b_neg = CertBuilder::new(limits);
            let ten_n = b_neg.push_step(L0Rule::ConstPos(c_int(10)));
            let neg_a = b_neg.push_step(L0Rule::Assume(orig_len + extra_count));
            let sum_n = b_neg.push_step(L0Rule::AddNonNeg(ten_n, neg_a));
            let concl_neg = b_neg.push_step(L0Rule::PolyIdentity {
                target: expected_diff.to_expr(),
                base: Some(sum_n),
                ideal_terms: vec![],
            });
            let cert_neg = b_neg.finish(concl_neg);

            Some(ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(CaseSplitCert {
                    split_expr: a_poly.to_expr(),
                    nonneg_branch: Box::new(cert_pos),
                    nonpos_branch: Box::new(cert_neg),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            })
        };

    let split_c = v[2]
        .pow(2, limits)
        .ok()?
        .sub(&Poly::constant(c_int(3)), limits)
        .ok()?
        .to_expr();
    let split_b = v[1]
        .pow(2, limits)
        .ok()?
        .sub(&Poly::constant(c_int(3)), limits)
        .ok()?
        .to_expr();
    let leaf_c = mk_leaf(2, false, 1)?;
    let leaf_b = mk_leaf(1, false, 2)?;
    let leaf_a = mk_leaf(0, true, 2)?;
    let branch_bc = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr: split_b,
            nonneg_branch: Box::new(leaf_b),
            nonpos_branch: Box::new(leaf_a),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr: split_c,
            nonneg_branch: Box::new(leaf_c),
            nonpos_branch: Box::new(branch_bc),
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

/// Pure-L0 `x+y+z = xyz |- (x-1)(y-1)(z-1) <= 6*sqrt(3) - 10` Engine:
/// 2-branch `CaseSplitCert` on `e2 - 2*xyz` (`e2 >= 2*xyz` is trivial; `2*xyz >= e2` uses exact
/// Schur degree 3 on `(xy, yz, zx)` via a 6-branch variable ordering split!).
pub fn prove_s3_cubic_sqrt3_bound(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let mut rads = problem.goal.lhs.sqrt_radicands();
    rads.extend(problem.goal.rhs.sqrt_radicands());
    rads.dedup();
    if rads.len() != 1 || rads[0] != Expr::int(3) {
        return None;
    }

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let v = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let e1 = v[0].add(&v[1], limits).ok()?.add(&v[2], limits).ok()?;
    let p_xyz = v[0].mul(&v[1], limits).ok()?.mul(&v[2], limits).ok()?;
    let s3_target = e1.sub(&p_xyz, limits).ok()?;
    let (s3_idx, s3_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == s3_target {
                Some((idx, 1i64))
            } else if n == s3_target.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let gl = problem
        .goal
        .lhs
        .replace_frac_power(&Expr::int(3), 2, "__s3r");
    let gr = problem
        .goal
        .rhs
        .replace_frac_power(&Expr::int(3), 2, "__s3r");
    if gl.has_radicals() || gr.has_radicals() {
        return None;
    }
    let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
    if gdl != Poly::one() || gdr != Poly::one() {
        return None;
    }
    let goal_target = match problem.goal.op {
        RelOp::Le => gnr.sub(&gnl, limits).ok()?,
        RelOp::Ge => gnl.sub(&gnr, limits).ok()?,
        _ => return None,
    };

    let pr = Poly::var("__s3r");
    let u = v[0].mul(&v[1], limits).ok()?;
    let w_yz = v[1].mul(&v[2], limits).ok()?;
    let z_zx = v[2].mul(&v[0], limits).ok()?;
    let e2 = u.add(&w_yz, limits).ok()?.add(&z_zx, limits).ok()?;
    // Expected `goal_target` modulo `s3_target`: `(e2 - 2*p_xyz) + (6*r - 9) - (e1 - p_xyz)`!
    let six_r_m_9 = pr
        .scale(&c_int(6))
        .sub(&Poly::constant(c_int(9)), limits)
        .ok()?;
    let core_goal = e2
        .sub(&p_xyz.scale(&c_int(2)), limits)
        .ok()?
        .add(&six_r_m_9, limits)
        .ok()?;
    let expected_goal = core_goal.sub(&s3_target, limits).ok()?;
    if goal_target != expected_goal {
        return None;
    }

    let orig_len = problem.assumptions.len();
    // Helper: lift `__s3r = sqrt(3)` and prove `6*r - 9 > 0`.
    let setup_r3 = |b: &mut CertBuilder| -> Option<(usize, usize, usize)> {
        let three_pos = b.prove_pos(&Expr::int(3))?;
        let li = b.radical_lifts.len();
        b.radical_lifts.push(RadicalLift {
            var: "__s3r".into(),
            radicand: Expr::int(3),
            nonneg_step: three_pos,
            degree: 2,
        });
        let r_pos = b.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = b.push_step(L0Rule::RadicalEq(li));
        b.pos_steps.insert(pr.clone(), r_pos);
        b.nonneg_steps.insert(pr.clone(), r_pos);
        // `(6*r + 9)*(6*r - 9) = 36*(r^2 - 3) + 27 > 0`
        let c27 = b.push_step(L0Rule::ConstPos(c_int(27)));
        let six_r_p_9 = pr
            .scale(&c_int(6))
            .add(&Poly::constant(c_int(9)), limits)
            .ok()?;
        let six_r_p_9_pos = b.prove_pos(&six_r_p_9.to_expr())?;
        let prod_s = b.push_step(L0Rule::PolyIdentity {
            target: six_r_p_9.mul(&six_r_m_9, limits).ok()?.to_expr(),
            base: Some(c27),
            ideal_terms: vec![(Expr::int(36), r_eq)],
        });
        let six_r_m_9_pos = b.push_step(L0Rule::DivPosFactor {
            product_step: prod_s,
            pos_factor_step: six_r_p_9_pos,
            quotient: six_r_m_9.to_expr(),
        });
        Some((r_pos, r_eq, six_r_m_9_pos))
    };

    // Branch 1: `e2 - 2*p_xyz >= 0` -> `(e2 - 2*p_xyz) + (6*r - 9) - (e1 - p_xyz) >= 0`!
    let mut b1 = CertBuilder::new(limits);
    b1.seed_assumptions(problem);
    let (_, _, six_r_m_9_pos1) = setup_r3(&mut b1)?;
    let s3_s1 = b1.push_step(L0Rule::Assume(s3_idx));
    let e2_ge_2p = b1.push_step(L0Rule::Assume(orig_len));
    let sum1 = b1.push_step(L0Rule::AddNonNeg(e2_ge_2p, six_r_m_9_pos1));
    let sum1_ge = b1.push_step(L0Rule::WeakenGtToGe(sum1));
    let concl1 = b1.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(sum1_ge),
        ideal_terms: vec![(Expr::int(-s3_sign), s3_s1)],
    });
    let cert_nonneg = b1.finish(concl1);

    // Branch 2: `2*p_xyz - e2 >= 0` -> split into 6 orderings of `(u, w_yz, z_zx) = (xy, yz, zx)`!
    let uvw = [&u, &w_yz, &z_zx];
    let mk_schur_leaf = |ord: [usize; 3],
                         assump_specs: &[(usize, bool)]| // (idx_in_assumps, is_ge_already)
     -> Option<ProofCert> {
        let (a_i, b_i, c_i) = (ord[0], ord[1], ord[2]);
        let ua = uvw[a_i];
        let ub = uvw[b_i];
        let uc = uvw[c_i];
        let mut b = CertBuilder::new(limits);
        b.seed_assumptions(problem);
        let (_, r_eq, six_r_m_9_pos) = setup_r3(&mut b)?;
        let s3_s = b.push_step(L0Rule::Assume(s3_idx));
        let two_p_m_e2_s = b.push_step(L0Rule::Assume(orig_len));

        // Prove `ua - ub >= 0`, `ub - uc >= 0`, `ua - uc >= 0` from split assumptions!
        let mut diff_steps: Vec<(Poly, usize)> = Vec::new();
        for &(a_idx, _) in assump_specs {
            let st = b.push_step(L0Rule::Assume(a_idx));
            diff_steps.push((Poly::zero(), st));
        }
        // Build `Schur(ua, ub, uc) = (ua - ub)^2 * ((ua - uc) + ub) + uc * (ua - uc) * (ub - uc) >= 0`!
        // `assump_specs` passes `[idx(ua - ub), idx(ub - uc)]` (or derived `ua - uc = (ua - ub) + (ub - uc)`).
        let dab_s = diff_steps[0].1;
        let dbc_s = diff_steps[1].1;
        let dac_s = b.push_step(L0Rule::AddNonNeg(dab_s, dbc_s));
        let sq_ab = b.push_step(L0Rule::SquareNonNeg(ua.sub(ub, limits).ok()?.to_expr()));
        let ub_pos = b.prove_pos(&ub.to_expr())?;
        let uc_pos = b.prove_pos(&uc.to_expr())?;
        let fac1 = b.push_step(L0Rule::AddNonNeg(dac_s, ub_pos));
        let term1 = b.push_step(L0Rule::MulNonNeg(sq_ab, fac1));
        let ac_bc = b.push_step(L0Rule::MulNonNeg(dac_s, dbc_s));
        let term2 = b.push_step(L0Rule::MulNonNeg(uc_pos, ac_bc));
        let schur_s = b.push_step(L0Rule::AddNonNeg(term1, term2));

        // Prove `e2 - r*p_xyz >= 0` via `e2^2 - r^2*p_xyz^2 = (1/2)*sum(u-v)^2 + 3*p_xyz*(e1-p_xyz) - p_xyz^2*(r^2-3) >= 0`!
        let sq01 = b.push_step(L0Rule::SquareNonNeg(u.sub(&w_yz, limits).ok()?.to_expr()));
        let sq12 = b.push_step(L0Rule::SquareNonNeg(w_yz.sub(&z_zx, limits).ok()?.to_expr()));
        let sq20 = b.push_step(L0Rule::SquareNonNeg(z_zx.sub(&u, limits).ok()?.to_expr()));
        let sq012 = b.push_step(L0Rule::AddNonNeg(sq01, sq12));
        let sq_all = b.push_step(L0Rule::AddNonNeg(sq012, sq20));
        let half = b.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(2),
        )));
        let half_sq = b.push_step(L0Rule::MulNonNeg(half, sq_all));
        let r_p = pr.mul(&p_xyz, limits).ok()?;
        let e2_m_rp = e2.sub(&r_p, limits).ok()?;
        let e2_p_rp = e2.add(&r_p, limits).ok()?;
        let e2_p_rp_pos = b.prove_pos(&e2_p_rp.to_expr())?;
        let e2_sq_s = b.push_step(L0Rule::PolyIdentity {
            target: e2_p_rp.mul(&e2_m_rp, limits).ok()?.to_expr(),
            base: Some(half_sq),
            ideal_terms: vec![
                (p_xyz.scale(&c_int(3 * s3_sign)).to_expr(), s3_s),
                (p_xyz.pow(2, limits).ok()?.neg().to_expr(), r_eq),
            ],
        });
        let e2_ge_rp = b.push_step(L0Rule::DivPosFactor {
            product_step: e2_sq_s,
            pos_factor_step: e2_p_rp_pos,
            quotient: e2_m_rp.to_expr(),
        });

        // Combine `(6*r - 9)*Schur + (6*r - 9)*(2*p - e2)*(e2 - r*p)*(e2 + (r+2)*p) >= 0`!
        let part_a = b.push_step(L0Rule::MulNonNeg(six_r_m_9_pos, schur_s));
        let e2_p_r2p = e2
            .add(&pr.add(&Poly::constant(c_int(2)), limits).ok()?.mul(&p_xyz, limits).ok()?, limits)
            .ok()?;
        let e2_p_r2p_pos = b.prove_pos(&e2_p_r2p.to_expr())?;
        let m1 = b.push_step(L0Rule::MulNonNeg(six_r_m_9_pos, two_p_m_e2_s));
        let m2 = b.push_step(L0Rule::MulNonNeg(m1, e2_ge_rp));
        let part_b = b.push_step(L0Rule::MulNonNeg(m2, e2_p_r2p_pos));
        let total = b.push_step(L0Rule::AddNonNeg(part_a, part_b));

        let nine_p2 = p_xyz.pow(2, limits).ok()?.scale(&c_int(9));
        let nine_p2_pos = b.prove_pos(&nine_p2.to_expr())?;
        let two_p_m_e2 = p_xyz.scale(&c_int(2)).sub(&e2, limits).ok()?;
        let q_r = p_xyz
            .pow(2, limits)
            .ok()?
            .scale(&c_int(3))
            .mul(&pr.scale(&c_int(2)).add(&Poly::one(), limits).ok()?, limits)
            .ok()?
            .mul(&two_p_m_e2, limits)
            .ok()?;
        let q_s3 = p_xyz
            .scale(&c_int(12))
            .mul(&pr.scale(&c_int(2)).sub(&Poly::constant(c_int(3)), limits).ok()?, limits)
            .ok()?
            .mul(&e2, limits)
            .ok()?
            .sub(&nine_p2, limits)
            .ok()?
            .scale(&c_int(s3_sign));
        let prod_goal = b.push_step(L0Rule::PolyIdentity {
            target: nine_p2.mul(&goal_target, limits).ok()?.to_expr(),
            base: Some(total),
            ideal_terms: vec![(q_r.to_expr(), r_eq), (q_s3.to_expr(), s3_s)],
        });
        let concl = b.push_step(L0Rule::DivPosFactor {
            product_step: prod_goal,
            pos_factor_step: nine_p2_pos,
            quotient: goal_target.to_expr(),
        });
        Some(b.finish(concl))
    };

    // 6-branch ordering tree on `(u - w_yz)`, `(w_yz - z_zx)`, `(z_zx - u)`:
    // Branch indices: orig_len = `2*p - e2 >= 0`, orig_len+1 = split1 (`u - w`), orig_len+2 = split2, orig_len+3 = split3.
    let s_uv = u.sub(&w_yz, limits).ok()?.to_expr();
    let s_vw = w_yz.sub(&z_zx, limits).ok()?.to_expr();
    let s_wu = z_zx.sub(&u, limits).ok()?.to_expr();
    let wrap = |se: Expr, nn: ProofCert, np: ProofCert| ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr: se,
            nonneg_branch: Box::new(nn),
            nonpos_branch: Box::new(np),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    // 1. u >= v (`orig_len+1`):
    //    1a. v >= w (`orig_len+2`): ord = [0, 1, 2], diffs = [orig_len+1, orig_len+2]
    let leaf_012 = mk_schur_leaf([0, 1, 2], &[(orig_len + 1, true), (orig_len + 2, true)])?;
    //    1b. w >= v (`orig_len+2`): split on `w - u` (`orig_len+3`):
    //        1b-i.  w >= u (`orig_len+3`): ord = [2, 0, 1], diffs = [orig_len+3 (w-u), orig_len+1 (u-v)]
    //        1b-ii. u >= w (`orig_len+3`): ord = [0, 2, 1], diffs = [orig_len+3 (u-w), orig_len+2 (w-v)]
    let leaf_201 = mk_schur_leaf([2, 0, 1], &[(orig_len + 3, true), (orig_len + 1, true)])?;
    let leaf_021 = mk_schur_leaf([0, 2, 1], &[(orig_len + 3, true), (orig_len + 2, true)])?;
    let br_ge = wrap(
        s_vw.clone(),
        leaf_012,
        wrap(s_wu.clone(), leaf_201, leaf_021),
    );

    // 2. v >= u (`orig_len+1`):
    //    2a. w >= v (`orig_len+2` nonpos of `v - w`): ord = [2, 1, 0], diffs = [orig_len+2 (w-v), orig_len+1 (v-u)]
    let leaf_210 = mk_schur_leaf([2, 1, 0], &[(orig_len + 2, true), (orig_len + 1, true)])?;
    //    2b. v >= w (`orig_len+2` nonneg of `v - w`): split on `w - u` (`orig_len+3`):
    //        2b-i.  w >= u (`orig_len+3`): ord = [1, 2, 0], diffs = [orig_len+2 (v-w), orig_len+3 (w-u)]
    //        2b-ii. u >= w (`orig_len+3`): ord = [1, 0, 2], diffs = [orig_len+1 (v-u), orig_len+3 (u-w)]
    let leaf_120 = mk_schur_leaf([1, 2, 0], &[(orig_len + 2, true), (orig_len + 3, true)])?;
    let leaf_102 = mk_schur_leaf([1, 0, 2], &[(orig_len + 1, true), (orig_len + 3, true)])?;
    let br_le = wrap(s_vw, wrap(s_wu, leaf_120, leaf_102), leaf_210);

    let cert_nonpos = wrap(s_uv, br_ge, br_le);
    let cert = wrap(
        e2.sub(&p_xyz.scale(&c_int(2)), limits).ok()?.to_expr(),
        cert_nonneg,
        cert_nonpos,
    );
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Real `a+b+c >= a*b*c |- a^2+b^2+c^2 >= sqrt(3)*a*b*c` Engine:
/// 2-branch `CaseSplitCert` on `a*b*c`:
/// - `abc >= 0`: `(a^2+b^2+c^2)^2 - 3*(abc)^2 = (1/2)*sum(a^2-b^2)^2 + (3/2)*sum(ab-bc)^2 + 3*abc*(a+b+c-abc) >= 0` -> `NonNegSquareDiff`.
/// - `-abc >= 0`: `a^2+b^2+c^2 + sqrt(3)*(-abc) >= 0`.
pub fn prove_real_s3_quad_sqrt3(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let mut rads = problem.goal.lhs.sqrt_radicands();
    rads.extend(problem.goal.rhs.sqrt_radicands());
    rads.dedup();
    if rads.len() != 1 || rads[0] != Expr::int(3) {
        return None;
    }

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let v = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s1 = v[0].add(&v[1], limits).ok()?.add(&v[2], limits).ok()?;
    let p_xyz = v[0].mul(&v[1], limits).ok()?.mul(&v[2], limits).ok()?;
    let s3_ge_target = s1.sub(&p_xyz, limits).ok()?;
    let assump_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            if dl != Poly::one() || dr != Poly::one() {
                return None;
            }
            let diff = match a.op {
                RelOp::Ge | RelOp::Gt => nl.sub(&nr, limits).ok()?,
                RelOp::Le | RelOp::Lt => nr.sub(&nl, limits).ok()?,
                _ => return None,
            };
            if diff == s3_ge_target {
                Some(idx)
            } else {
                None
            }
        })?;

    let gl = problem
        .goal
        .lhs
        .replace_frac_power(&Expr::int(3), 2, "__rq3");
    let gr = problem
        .goal
        .rhs
        .replace_frac_power(&Expr::int(3), 2, "__rq3");
    if gl.has_radicals() || gr.has_radicals() {
        return None;
    }
    let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
    if gdl != Poly::one() || gdr != Poly::one() {
        return None;
    }
    let goal_target = match problem.goal.op {
        RelOp::Ge => gnl.sub(&gnr, limits).ok()?,
        RelOp::Le => gnr.sub(&gnl, limits).ok()?,
        _ => return None,
    };
    let s2 = v[0]
        .pow(2, limits)
        .ok()?
        .add(&v[1].pow(2, limits).ok()?, limits)
        .ok()?
        .add(&v[2].pow(2, limits).ok()?, limits)
        .ok()?;
    let pr = Poly::var("__rq3");
    let expected = s2.sub(&pr.mul(&p_xyz, limits).ok()?, limits).ok()?;
    if goal_target != expected {
        return None;
    }

    let orig_len = problem.assumptions.len();
    // Branch 1: `abc >= 0`
    let mut b1 = CertBuilder::new(limits);
    let three_p1 = b1.push_step(L0Rule::ConstPos(c_int(3)));
    b1.radical_lifts.push(RadicalLift {
        var: "__rq3".into(),
        radicand: Expr::int(3),
        nonneg_step: three_p1,
        degree: 2,
    });
    let r_pos1 = b1.push_step(L0Rule::RadicalNonNeg(0));
    let r_eq1 = b1.push_step(L0Rule::RadicalEq(0));
    let a_s = b1.push_step(L0Rule::Assume(assump_idx));
    let p_nn = b1.push_step(L0Rule::Assume(orig_len));

    let sq_a = b1.push_step(L0Rule::SquareNonNeg(v[0].to_expr()));
    let sq_b = b1.push_step(L0Rule::SquareNonNeg(v[1].to_expr()));
    let sq_c = b1.push_step(L0Rule::SquareNonNeg(v[2].to_expr()));
    let s2_ab = b1.push_step(L0Rule::AddNonNeg(sq_a, sq_b));
    let s2_nn = b1.push_step(L0Rule::AddNonNeg(s2_ab, sq_c));
    let rp_nn = b1.push_step(L0Rule::MulNonNeg(r_pos1, p_nn));

    let a2 = v[0].pow(2, limits).ok()?;
    let b2 = v[1].pow(2, limits).ok()?;
    let c2 = v[2].pow(2, limits).ok()?;
    let q01 = b1.push_step(L0Rule::SquareNonNeg(a2.sub(&b2, limits).ok()?.to_expr()));
    let q12 = b1.push_step(L0Rule::SquareNonNeg(b2.sub(&c2, limits).ok()?.to_expr()));
    let q20 = b1.push_step(L0Rule::SquareNonNeg(c2.sub(&a2, limits).ok()?.to_expr()));
    let q012 = b1.push_step(L0Rule::AddNonNeg(q01, q12));
    let q_all = b1.push_step(L0Rule::AddNonNeg(q012, q20));
    let half = b1.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(2),
    )));
    let part1 = b1.push_step(L0Rule::MulNonNeg(half, q_all));

    let ab = v[0].mul(&v[1], limits).ok()?;
    let bc = v[1].mul(&v[2], limits).ok()?;
    let ca = v[2].mul(&v[0], limits).ok()?;
    let e01 = b1.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
    let e12 = b1.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
    let e20 = b1.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
    let e012 = b1.push_step(L0Rule::AddNonNeg(e01, e12));
    let e_all = b1.push_step(L0Rule::AddNonNeg(e012, e20));
    let three_half = b1.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(3),
        BigInt::from(2),
    )));
    let part2 = b1.push_step(L0Rule::MulNonNeg(three_half, e_all));

    let three_c = b1.push_step(L0Rule::ConstPos(c_int(3)));
    let three_p = b1.push_step(L0Rule::MulNonNeg(three_c, p_nn));
    let part3 = b1.push_step(L0Rule::MulNonNeg(three_p, a_s));

    let p12 = b1.push_step(L0Rule::AddNonNeg(part1, part2));
    let p123 = b1.push_step(L0Rule::AddNonNeg(p12, part3));
    let sq_diff_target = s2
        .pow(2, limits)
        .ok()?
        .sub(&pr.mul(&p_xyz, limits).ok()?.pow(2, limits).ok()?, limits)
        .ok()?;
    let sq_diff = b1.push_step(L0Rule::PolyIdentity {
        target: sq_diff_target.to_expr(),
        base: Some(p123),
        ideal_terms: vec![(p_xyz.pow(2, limits).ok()?.neg().to_expr(), r_eq1)],
    });
    let concl1 = b1.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: s2_nn,
        rhs_nonneg: rp_nn,
        sq_diff,
    });
    let cert1 = b1.finish(concl1);

    // Branch 2: `-abc >= 0`
    let mut b2 = CertBuilder::new(limits);
    let three_p2 = b2.push_step(L0Rule::ConstPos(c_int(3)));
    b2.radical_lifts.push(RadicalLift {
        var: "__rq3".into(),
        radicand: Expr::int(3),
        nonneg_step: three_p2,
        degree: 2,
    });
    let r_pos2 = b2.push_step(L0Rule::RadicalNonNeg(0));
    let neg_p = b2.push_step(L0Rule::Assume(orig_len));
    let sq_a2 = b2.push_step(L0Rule::SquareNonNeg(v[0].to_expr()));
    let sq_b2 = b2.push_step(L0Rule::SquareNonNeg(v[1].to_expr()));
    let sq_c2 = b2.push_step(L0Rule::SquareNonNeg(v[2].to_expr()));
    let s2_ab2 = b2.push_step(L0Rule::AddNonNeg(sq_a2, sq_b2));
    let s2_nn2 = b2.push_step(L0Rule::AddNonNeg(s2_ab2, sq_c2));
    let r_neg_p = b2.push_step(L0Rule::MulNonNeg(r_pos2, neg_p));
    let sum2 = b2.push_step(L0Rule::AddNonNeg(s2_nn2, r_neg_p));
    let concl2 = b2.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(sum2),
        ideal_terms: vec![],
    });
    let cert2 = b2.finish(concl2);

    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr: p_xyz.to_expr(),
            nonneg_branch: Box::new(cert1),
            nonpos_branch: Box::new(cert2),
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

/// Pure-L0 2-Variable Quadratic Shift Case-Split (`x, y >= 0, y*(y+1) <= (x+1)^2 |- y*(y-1) <= x^2`):
/// Splits on `2*y - 2*x - 1` (and `2*x + 2*y - 1` on the second branch), closing all 3 leaves in
/// 5 L0 steps with zero SDP.
pub fn prove_quad_shift_casesplit(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 2 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if dl != Poly::one() || dr != Poly::one() {
        return None;
    }
    let goal_diff = match problem.goal.op {
        RelOp::Le => nr.sub(&nl, limits).ok()?,
        RelOp::Ge => nl.sub(&nr, limits).ok()?,
        _ => return None,
    };

    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    for (xi, yi) in [(0usize, 1usize), (1, 0)] {
        let px = Poly::var(&problem.variables[xi]);
        let py = Poly::var(&problem.variables[yi]);
        // Goal: `x^2 - y*(y - 1) >= 0`
        let exp_goal = px
            .pow(2, limits)
            .ok()?
            .sub(
                &py.mul(&py.sub(&Poly::one(), limits).ok()?, limits).ok()?,
                limits,
            )
            .ok()?;
        if goal_diff != exp_goal {
            continue;
        }
        // Assumption: `(x + 1)^2 - y*(y + 1) >= 0`
        let exp_assump = px
            .add(&Poly::one(), limits)
            .ok()?
            .pow(2, limits)
            .ok()?
            .sub(
                &py.mul(&py.add(&Poly::one(), limits).ok()?, limits).ok()?,
                limits,
            )
            .ok()?;
        let Some(a_idx) = problem.assumptions.iter().enumerate().find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (an, ad) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (bn, bd) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            if ad != Poly::one() || bd != Poly::one() {
                return None;
            }
            let d = match a.op {
                RelOp::Le | RelOp::Lt => bn.sub(&an, limits).ok()?,
                RelOp::Ge | RelOp::Gt => an.sub(&bn, limits).ok()?,
                _ => return None,
            };
            (d == exp_assump).then_some(idx)
        }) else {
            continue;
        };

        let orig_len = problem.assumptions.len();
        // Leaf 1 (`2*y - 2*x - 1 >= 0`): `exp_goal = exp_assump + (2*y - 2*x - 1) >= 0`!
        let mut b1 = CertBuilder::new(limits);
        let a_s = b1.push_step(L0Rule::Assume(a_idx));
        let sp1 = b1.push_step(L0Rule::Assume(orig_len));
        let sum1 = b1.push_step(L0Rule::AddNonNeg(a_s, sp1));
        let c1 = b1.push_step(L0Rule::PolyIdentity {
            target: exp_goal.to_expr(),
            base: Some(sum1),
            ideal_terms: vec![],
        });
        let leaf1 = b1.finish(c1);

        // Leaf 2a (`2*x + 1 - 2*y >= 0`, `2*x + 2*y - 1 >= 0`): `4*exp_goal = (2x+1-2y)*(2x+2y-1) + 1 >= 0`!
        let mut b2a = CertBuilder::new(limits);
        let s_a = b2a.push_step(L0Rule::Assume(orig_len));
        let s_b = b2a.push_step(L0Rule::Assume(orig_len + 1));
        let prod_ab = b2a.push_step(L0Rule::MulNonNeg(s_a, s_b));
        let one_s = b2a.push_step(L0Rule::ConstPos(c_int(1)));
        let sum_a = b2a.push_step(L0Rule::AddNonNeg(prod_ab, one_s));
        let sum_a_ge = b2a.push_step(L0Rule::WeakenGtToGe(sum_a));
        let qtr = b2a.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(4),
        )));
        let scaled_a = b2a.push_step(L0Rule::MulNonNeg(qtr, sum_a_ge));
        let c2a = b2a.push_step(L0Rule::PolyIdentity {
            target: exp_goal.to_expr(),
            base: Some(scaled_a),
            ideal_terms: vec![],
        });
        let leaf2a = b2a.finish(c2a);

        // Leaf 2b (`1 - 2*x - 2*y >= 0`): `2*exp_goal = 2*x^2 + y*(1 - 2*x - 2*y) + y + 2*x*y >= 0`!
        let mut b2b = CertBuilder::new(limits);
        b2b.seed_assumptions(problem);
        let x_nn = b2b.prove_nonneg(&px.to_expr())?;
        let y_nn = b2b.prove_nonneg(&py.to_expr())?;
        let s_c = b2b.push_step(L0Rule::Assume(orig_len + 1));
        let two_s = b2b.push_step(L0Rule::ConstPos(c_int(2)));
        let x2_s = b2b.push_step(L0Rule::SquareNonNeg(px.to_expr()));
        let two_x2 = b2b.push_step(L0Rule::MulNonNeg(two_s, x2_s));
        let y_sc = b2b.push_step(L0Rule::MulNonNeg(y_nn, s_c));
        let xy_nn = b2b.push_step(L0Rule::MulNonNeg(x_nn, y_nn));
        let two_xy = b2b.push_step(L0Rule::MulNonNeg(two_s, xy_nn));
        let t1 = b2b.push_step(L0Rule::AddNonNeg(two_x2, y_sc));
        let t2 = b2b.push_step(L0Rule::AddNonNeg(t1, y_nn));
        let t3 = b2b.push_step(L0Rule::AddNonNeg(t2, two_xy));
        let half = b2b.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(2),
        )));
        let scaled_b = b2b.push_step(L0Rule::MulNonNeg(half, t3));
        let c2b = b2b.push_step(L0Rule::PolyIdentity {
            target: exp_goal.to_expr(),
            base: Some(scaled_b),
            ideal_terms: vec![],
        });
        let leaf2b = b2b.finish(c2b);

        let split1 = py
            .scale(&c_int(2))
            .sub(&px.scale(&c_int(2)), limits)
            .ok()?
            .sub(&Poly::one(), limits)
            .ok()?
            .to_expr();
        let split2 = px
            .scale(&c_int(2))
            .add(&py.scale(&c_int(2)), limits)
            .ok()?
            .sub(&Poly::one(), limits)
            .ok()?
            .to_expr();
        let br2 = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: split2,
                nonneg_branch: Box::new(leaf2a),
                nonpos_branch: Box::new(leaf2b),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: split1,
                nonneg_branch: Box::new(leaf1),
                nonpos_branch: Box::new(br2),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}
