//! Homogeneous reductions for a selected polynomial equality.
use super::flatten_add;
use expr::{Expr, Monomial, Poly, PolyLimits, RelOp, Relation, parse, parse_relation};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;

use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, verify_proof};

pub(super) struct HomogPlan {
    pub(super) subgoal: Problem,
    eq_orig_idx: usize,
    /// `eq_poly == eq_sign * (s_poly - c_val)` where `s_poly` is homogeneous of degree `d_s >= 1`, `c_val > 0`.
    eq_poly: Poly,
    s_poly: Poly,
    c_val: BigRational,
    /// For each non-trivial original assumption kept in `subgoal.assumptions`, its original index.
    kept_orig_indices: Vec<usize>,
    /// Pairs `(orig_denom_expr, hom_denom_poly)` for guarding original denominators modulo `eq_poly = 0`.
    denom_pairs: Vec<(Expr, Poly)>,
}

pub(super) fn exact_quotient(p: &Poly, divisor: &Poly, limits: PolyLimits) -> Option<Poly> {
    let (q, r) = algebra::divide(p, divisor, limits)?;
    r.is_zero().then_some(q)
}

/// Homogenize polynomial `p` using `u_poly = (1 / c_val) * s_poly` (homogeneous of degree `d_s`).
/// Returns `(hom_poly, hom_degree)`.
fn homogenize_poly_with_unit(
    p: &Poly,
    u_poly: &Poly,
    d_s: u32,
    limits: PolyLimits,
) -> Option<(Poly, u32)> {
    if p.is_zero() {
        return Some((Poly::zero(), 0));
    }
    let d_max = p.degree();
    let mut out = Poly::zero();
    for (m, coeff) in p.terms() {
        let deg_m = m.degree();
        if !(d_max - deg_m).is_multiple_of(d_s) {
            return None;
        }
        let q = (d_max - deg_m) / d_s;
        let term_p = Poly::from_terms([(m.clone(), coeff.clone())].into());
        let lifted = if q == 0 {
            term_p
        } else {
            let u_pow = u_poly.pow(q, limits).ok()?;
            term_p.mul(&u_pow, limits).ok()?
        };
        out = out.add(&lifted, limits).ok()?;
    }
    if out.is_zero() {
        return None;
    }
    // `out` may have cancelled top-degree terms (e.g. `(a+b+c) - a = b + c` still has degree `d_max`);
    // verify `out` is homogeneous and read its true homogeneous degree!
    let true_deg = out.is_homogeneous()?;
    Some((out, true_deg))
}

pub(super) fn build_homogenize_plan(
    problem: &Problem,
    opt_expr: Option<&str>,
    limits: PolyLimits,
) -> Option<HomogPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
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

    let wanted_poly = match opt_expr {
        Some(s) if !s.trim().is_empty() => {
            if let Ok(rel) = parse_relation(s) {
                let lp = Poly::from_expr(&rel.lhs, limits).ok()?;
                let rp = Poly::from_expr(&rel.rhs, limits).ok()?;
                Some(lp.sub(&rp, limits).ok()?)
            } else {
                let e = parse(s).ok()?;
                Some(Poly::from_expr(&e, limits).ok()?)
            }
        }
        _ => None,
    };

    // Find a matching equality assumption `S(x) = C` (`S` homogeneous of degree `d_s >= 1`, `C > 0`).
    let mut selected: Option<(usize, Poly, Poly, BigRational, u32)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq
            || !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
        {
            continue;
        }
        let (Ok(lp), Ok(rp)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        let Ok(eq_poly) = lp.sub(&rp, limits) else {
            continue;
        };
        // Separate constant term `c0` from non-constant part `nc`.
        let c0 = eq_poly
            .terms()
            .get(&Monomial::one())
            .cloned()
            .unwrap_or_else(BigRational::zero);
        if c0.is_zero() {
            continue;
        }
        let Ok(nc) = eq_poly.sub(&Poly::constant(c0.clone()), limits) else {
            continue;
        };
        let Some(d_s) = nc.is_homogeneous() else {
            continue;
        };
        if d_s == 0 {
            continue;
        }
        // Normalize sign so `s_poly - c_val` has `c_val > 0`.
        let (s_poly, c_val) = if c0.is_negative() {
            (nc, -c0)
        } else {
            (nc.neg(), c0)
        };
        // Require `s_poly` to have at least one positive coefficient so `S(x) = C > 0` is feasible on `R_+^n`.
        if !s_poly.terms().values().any(Signed::is_positive) {
            continue;
        }
        if let Some(ref wp) = wanted_poly
            && *wp != s_poly
            && *wp != eq_poly
            && *wp != eq_poly.neg()
        {
            continue;
        }
        selected = Some((idx, eq_poly, s_poly, c_val, d_s));
        if d_s == 1 || wanted_poly.is_some() {
            break;
        }
    }
    let (eq_orig_idx, eq_poly, s_poly, c_val, d_s) = selected?;
    let u_poly = s_poly.scale(&c_val.clone().recip());

    // Homogenize additive rational terms of LHS and RHS!
    let mut lhs_raw = Vec::new();
    let mut rhs_raw = Vec::new();
    flatten_add(&problem.goal.lhs, &mut lhs_raw);
    flatten_add(&problem.goal.rhs, &mut rhs_raw);

    let mut denom_pairs: Vec<(Expr, Poly)> = Vec::new();
    let prep_side = |terms: &[Expr],
                     dp_out: &mut Vec<(Expr, Poly)>|
     -> Option<Vec<(Poly, Poly, i32, bool)>> {
        let mut out = Vec::with_capacity(terms.len());
        for t in terms {
            let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
            if n_p.is_zero() {
                out.push((Poly::zero(), Poly::one(), i32::MIN, true));
                continue;
            }
            let (nh, dn) = homogenize_poly_with_unit(&n_p, &u_poly, d_s, limits)?;
            let (dh, dd) = homogenize_poly_with_unit(&d_p, &u_poly, d_s, limits)?;
            for raw_d in t.denominators() {
                if let Ok(rd_p) = Poly::from_expr(&raw_d, limits)
                    && let Some((rd_h, _)) = homogenize_poly_with_unit(&rd_p, &u_poly, d_s, limits)
                {
                    dp_out.push((raw_d, rd_h));
                }
            }
            out.push((nh, dh, dn as i32 - dd as i32, false));
        }
        Some(out)
    };

    let lhs_h = prep_side(&lhs_raw, &mut denom_pairs)?;
    let rhs_h = prep_side(&rhs_raw, &mut denom_pairs)?;

    let mut max_net = i32::MIN;
    for &(_, _, net, is_z) in lhs_h.iter().chain(rhs_h.iter()) {
        if !is_z && net > max_net {
            max_net = net;
        }
    }
    if max_net == i32::MIN {
        return None;
    }

    let lift_side = |items: Vec<(Poly, Poly, i32, bool)>| -> Option<Expr> {
        let mut exprs = Vec::with_capacity(items.len());
        for (nh, dh, net, is_z) in items {
            if is_z {
                exprs.push(Expr::int(0));
                continue;
            }
            let diff = max_net - net;
            if diff < 0 || !(diff as u32).is_multiple_of(d_s) {
                return None;
            }
            let q = (diff as u32) / d_s;
            let nh_lifted = if q == 0 {
                nh
            } else {
                nh.mul(&u_poly.pow(q, limits).ok()?, limits).ok()?
            };
            let te = if dh == Poly::one() {
                nh_lifted.to_expr()
            } else {
                Expr::mk_div(nh_lifted.to_expr(), dh.to_expr())
            };
            exprs.push(te);
        }
        exprs.into_iter().reduce(Expr::mk_add)
    };

    let new_lhs = lift_side(lhs_h)?;
    let new_rhs = lift_side(rhs_h)?;

    // Keep only homogeneous assumptions (dropping `eq_orig_idx`; fail cleanly if another inhomogeneous assumption exists).
    let mut kept_assums = Vec::new();
    let mut kept_orig_indices = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if idx == eq_orig_idx {
            continue;
        }
        if !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
        {
            return None;
        }
        let lp = Poly::from_expr(&a.lhs, limits).ok()?;
        let rp = Poly::from_expr(&a.rhs, limits).ok()?;
        let diff = lp.sub(&rp, limits).ok()?;
        diff.is_homogeneous()?;
        kept_assums.push(a.clone());
        kept_orig_indices.push(idx);
    }

    let subgoal = Problem {
        variables: problem.variables.clone(),
        assumptions: kept_assums,
        goal: Relation {
            lhs: new_lhs,
            op: problem.goal.op,
            rhs: new_rhs,
        },
    };
    // Skip if `subgoal` did not change anything at all.
    if subgoal == *problem {
        return None;
    }

    Some(HomogPlan {
        subgoal,
        eq_orig_idx,
        eq_poly,
        s_poly,
        c_val,
        kept_orig_indices,
        denom_pairs,
    })
}

pub(super) fn compose_homogenize_plan_cert(
    problem: &Problem,
    plan: &HomogPlan,
    child_cert: &ProofCert,
    extra_orig: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    if let Some(cs) = &child_cert.case_split {
        let new_orig_idx = problem.assumptions.len();
        let mut next_extra = extra_orig.to_vec();
        next_extra.push(new_orig_idx);

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nb =
            compose_homogenize_plan_cert(&nn_prob, plan, &cs.nonneg_branch, &next_extra, limits)?;

        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let pb =
            compose_homogenize_plan_cert(&np_prob, plan, &cs.nonpos_branch, &next_extra, limits)?;

        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(nb),
                nonpos_branch: Box::new(pb),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    // Support flat child certs (or child certs whose `Homogenization` matches `s_poly = 1` when `c_val == 1`).
    let homog_scale_eq_ok = match &child_cert.homogenization {
        None => true,
        Some(h) => {
            plan.c_val.is_one()
                && Poly::from_expr(&h.scale_sum, limits)
                    .ok()
                    .is_some_and(|hp| hp == plan.s_poly)
        }
    };
    if !homog_scale_eq_ok {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let eq_step = builder.push_step(L0Rule::Assume(plan.eq_orig_idx));

    // Prove positivity of original denominators `orig_d` via `hom_d > 0` modulo `eq_poly = 0`!
    for (orig_d_expr, hom_d_poly) in &plan.denom_pairs {
        if builder.guard_all_denominators(&Expr::mk_div(Expr::int(1), orig_d_expr.clone())) {
            continue;
        }
        let orig_d_poly = Poly::from_expr(orig_d_expr, limits).ok()?;
        let hom_d_pos = builder.prove_pos(&hom_d_poly.to_expr())?;
        let diff_d = orig_d_poly.sub(hom_d_poly, limits).ok()?;
        let q_d = exact_quotient(&diff_d, &plan.eq_poly, limits)?;
        let ideal = if q_d.is_zero() {
            vec![]
        } else {
            vec![(q_d.to_expr(), eq_step)]
        };
        let orig_pos = builder.push_step(L0Rule::PolyIdentity {
            target: orig_d_poly.to_expr(),
            base: Some(hom_d_pos),
            ideal_terms: ideal,
        });
        builder.pos_steps.insert(orig_d_poly.clone(), orig_pos);
        builder.nonneg_steps.insert(orig_d_poly.clone(), orig_pos);
        builder.nz_steps.insert(orig_d_poly, orig_pos);
        builder.denom_guards.push((orig_d_expr.clone(), orig_pos));
    }

    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Splice `child_cert.steps`, remapping `Assume(j)` and `HomogUnit`!
    let base_kept = plan.kept_orig_indices.len();
    let mut remap = Vec::with_capacity(child_cert.steps.len());
    for rule in &child_cert.steps {
        let nid = match rule {
            L0Rule::Assume(j) => {
                let orig_idx = if *j < base_kept {
                    plan.kept_orig_indices[*j]
                } else {
                    *extra_orig.get(*j - base_kept)?
                };
                builder.push_step(L0Rule::Assume(orig_idx))
            }
            L0Rule::HomogUnit => {
                let target_hu = plan.s_poly.sub(&Poly::one(), limits).ok()?;
                let q_hu = exact_quotient(&target_hu, &plan.eq_poly, limits)?;
                builder.push_step(L0Rule::PolyIdentity {
                    target: target_hu.to_expr(),
                    base: None,
                    ideal_terms: vec![(q_hu.to_expr(), eq_step)],
                })
            }
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(a, b) => builder.push_step(L0Rule::AddNonNeg(remap[*a], remap[*b])),
            L0Rule::MulNonNeg(a, b) => builder.push_step(L0Rule::MulNonNeg(remap[*a], remap[*b])),
            L0Rule::MulPos(a, b) => builder.push_step(L0Rule::MulPos(remap[*a], remap[*b])),
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(remap[*a])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.clone(),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), remap[*id]))
                    .collect(),
            }),
            L0Rule::InvertPos(a) => builder.push_step(L0Rule::InvertPos(remap[*a])),
            L0Rule::InvertNeg(a) => builder.push_step(L0Rule::InvertNeg(remap[*a])),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.clone(),
            }),
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: remap[*lhs_nonneg],
                rhs_nonneg: remap[*rhs_nonneg],
                sq_diff: remap[*sq_diff],
            }),
            L0Rule::RadicalNonNeg(_) | L0Rule::RadicalEq(_) => return None,
        };
        remap.push(nid);
    }
    let hom_concl = remap[child_cert.conclusion];

    // Relate `plan.subgoal`'s cleared polynomial `hom_target` to `problem`'s `orig_target` modulo `eq_poly`!
    let (hnl, hdl) = Poly::rational_from_expr(&plan.subgoal.goal.lhs, limits).ok()?;
    let (hnr, hdr) = Poly::rational_from_expr(&plan.subgoal.goal.rhs, limits).ok()?;
    let h_raw = hnl
        .mul(&hdr, limits)
        .ok()?
        .sub(&hnr.mul(&hdl, limits).ok()?, limits)
        .ok()?;
    let hom_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => h_raw,
        RelOp::Le | RelOp::Lt => h_raw.neg(),
        _ => return None,
    };
    let d_hom = hdl.mul(&hdr, limits).ok()?;

    let (onl, odl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (onr, odr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let o_raw = onl
        .mul(&odr, limits)
        .ok()?
        .sub(&onr.mul(&odl, limits).ok()?, limits)
        .ok()?;
    let orig_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => o_raw,
        RelOp::Le | RelOp::Lt => o_raw.neg(),
        _ => return None,
    };
    let d_orig = odl.mul(&odr, limits).ok()?;

    // Fast path: `orig_target - hom_target` is directly divisible by `eq_poly` (e.g. `d_hom == d_orig == 1`, or `1-a` vs `b+c`).
    let direct_diff = orig_target.sub(&hom_target, limits).ok()?;
    let concl = if let Some(q_direct) = exact_quotient(&direct_diff, &plan.eq_poly, limits) {
        let ideal = if q_direct.is_zero() {
            vec![]
        } else {
            vec![(q_direct.to_expr(), eq_step)]
        };
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_target.to_expr(),
            base: Some(hom_concl),
            ideal_terms: ideal,
        })
    } else {
        // Cross-cleared path: `d_hom * orig_target - d_orig * hom_target == Q * eq_poly`!
        let d_orig_pos = builder.prove_pos(&d_orig.to_expr())?;
        let d_hom_pos = builder.prove_pos(&d_hom.to_expr())?;
        let scaled_hom = if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
            builder.push_step(L0Rule::MulPos(d_orig_pos, hom_concl))
        } else {
            builder.push_step(L0Rule::MulNonNeg(d_orig_pos, hom_concl))
        };
        let wanted_prod = d_hom.mul(&orig_target, limits).ok()?;
        let have_prod = d_orig.mul(&hom_target, limits).ok()?;
        let cross_diff = wanted_prod.sub(&have_prod, limits).ok()?;
        let q_cross = exact_quotient(&cross_diff, &plan.eq_poly, limits)?;
        let ideal = if q_cross.is_zero() {
            vec![]
        } else {
            vec![(q_cross.to_expr(), eq_step)]
        };
        let prod_step = builder.push_step(L0Rule::PolyIdentity {
            target: wanted_prod.to_expr(),
            base: Some(scaled_hom),
            ideal_terms: ideal,
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: d_hom_pos,
            quotient: orig_target.to_expr(),
        })
    };

    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
