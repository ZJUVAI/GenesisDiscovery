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
            if let Some(cert) = prove_inequality_sos(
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
            let cert = prove_inequality_sos(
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
