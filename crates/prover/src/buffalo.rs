//! Pure-L0 Buffalo Way (Difference-Substitution + 6-Leaf `CaseSplitCert`) Engine.
//!
//! For any 3-variable non-negative/positive inequality `P(a, b, c) >= 0` (including rational sums
//! and `S = K` constrained inequalities homogenized via `S - K = 0`), partitions the domain into
//! the 6 total-order regions `x >= y >= z >= 0` using a depth-3 `CaseSplitCert` tree (`a-b`, `b-c`, `a-c`),
//! substitutes `x = z + u + v`, `y = z + u`, `z = z` (`u = y - z >= 0`, `v = x - y >= 0`):
//! - **Fast Path (`allow_sos = false`, < 1 ms, up to degree 16)**: if every coefficient of `Q(z, u, v)`
//!   is `>= 0`, directly emits a pure-L0 sum of positive monomials `c * z^i * (y-z)^j * (x-y)^k`
//!   (solves Schur, Iran 96, high-degree symmetric/cyclic inequalities with ZERO SDP!).
//! - **SOS Fallback (`allow_sos = true`)**: solves `Q(z, u, v) >= 0` on `z >= 0, u >= 0, v >= 0`
//!   via pure-L0 SOS (deduplicating symmetric/cyclic leaves by `Q(z, u, v)`!) and back-substitutes
//!   `u -> y - z`, `v -> x - y` into 100% pure L0.

use crate::sos::prove_inequality_sos;
use expr::{Expr, Monomial, Poly, PolyLimits, RelOp, Relation};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
use std::collections::BTreeMap;
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, verify_proof};

/// Attempt to prove a 3-variable inequality via pure-L0 Buffalo Way.
/// Set `allow_sos = false` for the ultra-fast (< 1 ms, zero-SDP) positive-coefficient pass,
/// and `allow_sos = true` for the SOS-on-`(z, u, v)` fallback pass.
pub fn prove_via_buffalo_way(
    problem: &Problem,
    allow_sos: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    // Fast direct ordered-variable chain substitution (`v_{p(0)} >= v_{p(1)} >= ... >= v_{p(n-1)} >= 0`)
    // without any CaseSplit (handles `x >= y >= z > 0`, `a >= b >= c >= 0` in < 5 ms!).
    if (2..=4).contains(&problem.variables.len())
        && let Some(c) = prove_via_ordered_chain_diff(problem, allow_sos, limits)
    {
        return Some(c);
    }
    if problem.variables.len() == 2 {
        return prove_via_buffalo_way_2var(problem, allow_sos, limits);
    }
    if problem.variables.len() == 4 && !allow_sos {
        return prove_via_buffalo_way_4var(problem, limits);
    }
    if problem.variables.len() != 3 {
        return None;
    }
    let a_var = &problem.variables[0];
    let b_var = &problem.variables[1];
    let c_var = &problem.variables[2];

    // Check that all 3 variables are >= 0 (or > 0) and denominators can be guarded!
    let mut base_builder = CertBuilder::new(limits);
    base_builder.seed_assumptions(problem);
    for v in &problem.variables {
        if !base_builder.nonneg_steps.contains_key(&Poly::var(v)) {
            return None;
        }
    }
    let mut g_bud = 8usize;
    let mut gh =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    if !crate::sos::guard_all_denominators_nested(
        &mut base_builder,
        problem,
        &problem.goal.lhs,
        &mut gh,
        limits,
    ) || !crate::sos::guard_all_denominators_nested(
        &mut base_builder,
        problem,
        &problem.goal.rhs,
        &mut gh,
        limits,
    ) {
        return None;
    }

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };
    if target_poly.is_zero() || target_poly.degree() > 16 {
        return None;
    }

    // If `problem` has a homogeneous positive sum/product equality `S = K` (`d_eq in {1, 2, 3}`),
    // homogenize `target_poly` into `work_poly` so `target_poly - work_poly == homog_quot * eq_poly`!
    let eq_constraints: Vec<(Poly, usize)> = base_builder
        .eq_steps
        .iter()
        .map(|(p, &s)| (p.clone(), s))
        .collect();
    let homog_info: Option<(Poly, Poly, usize)> =
        detect_and_homogenize(&target_poly, &eq_constraints, limits);
    let work_poly = match &homog_info {
        Some((hp, _, _)) => hp,
        None => &target_poly,
    };
    if work_poly.degree() > 16 {
        return None;
    }

    let all_pos = problem
        .variables
        .iter()
        .all(|v| base_builder.pos_steps.contains_key(&Poly::var(v)));

    // Helper: check if `qp` satisfies the fast-path all-nonneg condition (plus strict pure-z/const term if `is_strict`).
    let is_fast_qp = |qp: &Poly| -> bool {
        if qp.terms().values().any(Signed::is_negative) {
            return false;
        }
        if !is_strict {
            return true;
        }
        qp.terms().iter().any(|(m, c)| {
            c.is_positive()
                && m.powers().get("__bu").copied().unwrap_or(0) == 0
                && m.powers().get("__bv").copied().unwrap_or(0) == 0
                && (m.powers().get("__bz").copied().unwrap_or(0) == 0 || all_pos)
        })
    };

    // Pre-check all 6 permutations of `(a, b, c)`:
    // Build `Q_perm(z, u, v)` for each of the 6 total orders!
    let perms: [(&str, &str, &str); 6] = [
        (a_var, b_var, c_var), // a >= b >= c
        (a_var, c_var, b_var), // a >= c >= b
        (c_var, a_var, b_var), // c >= a >= b
        (b_var, a_var, c_var), // b >= a >= c
        (b_var, c_var, a_var), // b >= c >= a
        (c_var, b_var, a_var), // c >= b >= a
    ];
    let mut q_polys: Vec<Poly> = Vec::with_capacity(6);
    let mut all_fast = true;
    for &(xv, yv, zv) in &perms {
        let qp = substitute_buffalo(work_poly, xv, yv, zv, limits)?;
        if !is_fast_qp(&qp) {
            all_fast = false;
        }
        q_polys.push(qp);
    }

    // Fast-path Pólya multipliers: if `!all_fast`, check whether `M * work_poly` has ALL non-negative
    // Buffalo coefficients across all 6 orderings (< 2 ms total, zero SDP!) for
    // `M in { a+b+c, (a+b+c)^2, ab+bc+ca, (a+b+c)^3 }` (when `deg(M * work_poly) <= 16`).
    let mut mult_pos_poly: Option<Poly> = None;
    if !all_fast && work_poly.degree() <= 15 {
        let mut mult_cands: Vec<Poly> = Vec::new();
        if let Ok(s_abc) = Poly::var(a_var)
            .add(&Poly::var(b_var), limits)
            .and_then(|p| p.add(&Poly::var(c_var), limits))
        {
            mult_cands.push(s_abc.clone());
            if work_poly.degree() <= 14
                && let Ok(s2) = s_abc.pow(2, limits)
            {
                mult_cands.push(s2);
            }
            if work_poly.degree() <= 13
                && let Ok(s3) = s_abc.pow(3, limits)
            {
                mult_cands.push(s3);
            }
        }
        if work_poly.degree() <= 14
            && let Ok(e2) = Poly::var(a_var)
                .mul(&Poly::var(b_var), limits)
                .and_then(|p| {
                    Poly::var(b_var)
                        .mul(&Poly::var(c_var), limits)
                        .and_then(|q| p.add(&q, limits))
                })
                .and_then(|p| {
                    Poly::var(c_var)
                        .mul(&Poly::var(a_var), limits)
                        .and_then(|q| p.add(&q, limits))
                })
        {
            mult_cands.push(e2);
        }
        for cand_m in mult_cands {
            if base_builder.prove_pos(&cand_m.to_expr()).is_none() {
                continue;
            }
            let Ok(mult_work) = work_poly.mul(&cand_m, limits) else {
                continue;
            };
            let mut m_qps = Vec::with_capacity(6);
            let mut m_fast = true;
            for &(xv, yv, zv) in &perms {
                if let Some(qp) = substitute_buffalo(&mult_work, xv, yv, zv, limits) {
                    if !is_fast_qp(&qp) {
                        m_fast = false;
                        break;
                    }
                    m_qps.push(qp);
                } else {
                    m_fast = false;
                    break;
                }
            }
            if m_fast && m_qps.len() == 6 {
                q_polys = m_qps;
                all_fast = true;
                mult_pos_poly = Some(cand_m);
                break;
            }
        }
    }

    if !all_fast && !allow_sos {
        return None;
    }

    // Solve each unique `Q(z, u, v)` via SOS if needed (at most 1 for symmetric, 2 for cyclic!).
    let mut sos_cache: BTreeMap<Poly, ProofCert> = BTreeMap::new();
    if !all_fast {
        let z_op = if all_pos { RelOp::Gt } else { RelOp::Ge };
        for qp in &q_polys {
            if is_fast_qp(qp) || sos_cache.contains_key(qp) {
                continue;
            }
            if qp.degree() > 10 {
                return None;
            }
            let q_prob = Problem {
                variables: vec!["__bz".into(), "__bu".into(), "__bv".into()],
                assumptions: vec![
                    Relation {
                        lhs: Expr::Var("__bz".into()),
                        op: z_op,
                        rhs: Expr::int(0),
                    },
                    Relation {
                        lhs: Expr::Var("__bu".into()),
                        op: RelOp::Ge,
                        rhs: Expr::int(0),
                    },
                    Relation {
                        lhs: Expr::Var("__bv".into()),
                        op: RelOp::Ge,
                        rhs: Expr::int(0),
                    },
                ],
                goal: Relation {
                    lhs: qp.to_expr(),
                    op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                    rhs: Expr::int(0),
                },
            };
            let q_cert = crate::sos::prove_inequality_sos_no_homog(&q_prob, 2, 10, 3, limits)
                .or_else(|| prove_inequality_sos(&q_prob, 1, 10, 3, limits))?;
            if q_cert.homogenization.is_some()
                || !q_cert.radical_lifts.is_empty()
                || q_cert.case_split.is_some()
            {
                return None;
            }
            sos_cache.insert(qp.clone(), q_cert);
        }
    }

    // Helper to build a single leaf `ProofCert` given the branch's extra assumptions!
    let make_leaf = |perm_idx: usize, branch_assumps: Vec<Relation>| -> Option<ProofCert> {
        let (xv, yv, zv) = perms[perm_idx];
        let qp = &q_polys[perm_idx];
        let mut full_assumps = problem.assumptions.clone();
        full_assumps.extend(branch_assumps);
        let branch_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: full_assumps,
            goal: problem.goal.clone(),
        };
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(&branch_prob);
        let mut b_bud = 8usize;
        let mut b_gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut b_bud, limits)
        };
        if !crate::sos::guard_all_denominators_nested(
            &mut builder,
            &branch_prob,
            &branch_prob.goal.lhs,
            &mut b_gh,
            limits,
        ) || !crate::sos::guard_all_denominators_nested(
            &mut builder,
            &branch_prob,
            &branch_prob.goal.rhs,
            &mut b_gh,
            limits,
        ) {
            return None;
        }
        let (z_step, z_is_pos) = if let Some(&ps) = builder.pos_steps.get(&Poly::var(zv)) {
            (ps, true)
        } else {
            (*builder.nonneg_steps.get(&Poly::var(zv))?, false)
        };
        let u_poly = Poly::var(yv).sub(&Poly::var(zv), limits).ok()?;
        let v_poly = Poly::var(xv).sub(&Poly::var(yv), limits).ok()?;
        let u_step = *builder.nonneg_steps.get(&u_poly)?;
        let v_step = *builder.nonneg_steps.get(&v_poly)?;

        let work_step = if let Some(q_cert) = sos_cache.get(qp) {
            // Splice `q_cert`, mapping `Assume(0) -> z_step`, `Assume(1) -> u_step`, `Assume(2) -> v_step`,
            // and substituting `__bz -> zv`, `__bu -> yv - zv`, `__bv -> xv - yv`!
            let mut sub_map = BTreeMap::new();
            sub_map.insert("__bz".to_string(), Expr::Var(zv.to_string()));
            sub_map.insert(
                "__bu".to_string(),
                Expr::mk_sub(Expr::Var(yv.to_string()), Expr::Var(zv.to_string())),
            );
            sub_map.insert(
                "__bv".to_string(),
                Expr::mk_sub(Expr::Var(xv.to_string()), Expr::Var(yv.to_string())),
            );
            let mut remap = Vec::with_capacity(q_cert.steps.len());
            for rule in &q_cert.steps {
                let nid = match rule {
                    L0Rule::Assume(0) => z_step,
                    L0Rule::Assume(1) => u_step,
                    L0Rule::Assume(2) => v_step,
                    L0Rule::Assume(_) => return None,
                    L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                    L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                    L0Rule::SquareNonNeg(e) => {
                        builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map)))
                    }
                    L0Rule::AddNonNeg(a, b) => {
                        builder.push_step(L0Rule::AddNonNeg(remap[*a], remap[*b]))
                    }
                    L0Rule::MulNonNeg(a, b) => {
                        builder.push_step(L0Rule::MulNonNeg(remap[*a], remap[*b]))
                    }
                    L0Rule::MulPos(a, b) => builder.push_step(L0Rule::MulPos(remap[*a], remap[*b])),
                    L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(remap[*a])),
                    L0Rule::PolyIdentity {
                        target,
                        base,
                        ideal_terms,
                    } => builder.push_step(L0Rule::PolyIdentity {
                        target: target.substitute(&sub_map),
                        base: base.map(|b| remap[b]),
                        ideal_terms: ideal_terms
                            .iter()
                            .map(|(h, id)| (h.substitute(&sub_map), remap[*id]))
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
                        quotient: quotient.substitute(&sub_map),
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
                    L0Rule::RadicalNonNeg(_) | L0Rule::RadicalEq(_) | L0Rule::HomogUnit => {
                        return None;
                    }
                };
                remap.push(nid);
            }
            remap[q_cert.conclusion]
        } else {
            // Fast Path: every coefficient of `qp(z, u, v)` is >= 0!
            emit_nonneg_poly_steps(&mut builder, qp, z_step, z_is_pos, u_step, v_step)?
        };

        // If multiplied by `M = a + b + c > 0`, divide out `M` via `DivPosFactor`!
        let unmult_step = if let Some(ref mp) = mult_pos_poly {
            let m_pos = builder.prove_pos(&mp.to_expr())?;
            let mult_work_poly = work_poly.mul(mp, limits).ok()?;
            let pid = builder.push_step(L0Rule::PolyIdentity {
                target: mult_work_poly.to_expr(),
                base: Some(work_step),
                ideal_terms: vec![],
            });
            builder.push_step(L0Rule::DivPosFactor {
                product_step: pid,
                pos_factor_step: m_pos,
                quotient: work_poly.to_expr(),
            })
        } else {
            work_step
        };

        // Link `unmult_step` to `target_poly` via ONE `PolyIdentity` (including `homog_quot * eq_poly` if homogenized)!
        let ideal_terms = if let Some((_, ref hq, eq_step)) = homog_info {
            vec![(hq.to_expr(), eq_step)]
        } else {
            vec![]
        };
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target_poly.to_expr(),
            base: Some(unmult_step),
            ideal_terms,
        });
        Some(builder.finish(concl))
    };

    // Build the 6-leaf `CaseSplitCert` tree:
    let ab = Expr::mk_sub(Expr::Var(a_var.clone()), Expr::Var(b_var.clone()));
    let bc = Expr::mk_sub(Expr::Var(b_var.clone()), Expr::Var(c_var.clone()));
    let ac = Expr::mk_sub(Expr::Var(a_var.clone()), Expr::Var(c_var.clone()));
    let ge0 = |e: Expr| Relation {
        lhs: e,
        op: RelOp::Ge,
        rhs: Expr::int(0),
    };
    let neg_ge0 = |e: Expr| Relation {
        lhs: Expr::mk_neg(e),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    };

    // Leaf 0: a >= b, b >= c  (a >= b >= c)
    let leaf0 = make_leaf(0, vec![ge0(ab.clone()), ge0(bc.clone())])?;
    // Leaf 1: a >= b, -(b-c) >= 0, a-c >= 0  (a >= c >= b)
    let leaf1 = make_leaf(
        1,
        vec![ge0(ab.clone()), neg_ge0(bc.clone()), ge0(ac.clone())],
    )?;
    // Leaf 2: a >= b, -(b-c) >= 0, -(a-c) >= 0  (c >= a >= b)
    let leaf2 = make_leaf(
        2,
        vec![ge0(ab.clone()), neg_ge0(bc.clone()), neg_ge0(ac.clone())],
    )?;
    // Leaf 3: -(a-b) >= 0, a-c >= 0  (b >= a >= c)
    let leaf3 = make_leaf(3, vec![neg_ge0(ab.clone()), ge0(ac.clone())])?;
    // Leaf 4: -(a-b) >= 0, -(a-c) >= 0, b-c >= 0  (b >= c >= a)
    let leaf4 = make_leaf(
        4,
        vec![neg_ge0(ab.clone()), neg_ge0(ac.clone()), ge0(bc.clone())],
    )?;
    // Leaf 5: -(a-b) >= 0, -(a-c) >= 0, -(b-c) >= 0  (c >= b >= a)
    let leaf5 = make_leaf(
        5,
        vec![
            neg_ge0(ab.clone()),
            neg_ge0(ac.clone()),
            neg_ge0(bc.clone()),
        ],
    )?;

    let wrap_split =
        |split_expr: Expr, nonneg_branch: ProofCert, nonpos_branch: ProofCert| ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr,
                nonneg_branch: Box::new(nonneg_branch),
                nonpos_branch: Box::new(nonpos_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };

    let node_a_ge_b = wrap_split(bc.clone(), leaf0, wrap_split(ac.clone(), leaf1, leaf2));
    let node_b_ge_a = wrap_split(ac, leaf3, wrap_split(bc, leaf4, leaf5));
    let root_cert = wrap_split(ab, node_a_ge_b, node_b_ge_a);

    if verify_proof(problem, &root_cert, limits).is_ok() {
        return Some(root_cert);
    }
    None
}

/// 4-variable ultra-fast zero-SDP Buffalo Way (`w >= x >= y >= z >= 0`,
/// `w = z + u + v + t, x = z + u + v, y = z + u, z = z`) using the optimal depth-5,
/// 24-leaf sorting network `CaseSplitCert` tree (`<= MAX_CASE_SPLIT_DEPTH = 6`)!
fn prove_via_buffalo_way_4var(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let vars = &problem.variables;

    let mut base_builder = CertBuilder::new(limits);
    base_builder.seed_assumptions(problem);
    for v in vars {
        if !base_builder.nonneg_steps.contains_key(&Poly::var(v)) {
            return None;
        }
    }
    let mut g_bud = 8usize;
    let mut gh =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    if !crate::sos::guard_all_denominators_nested(
        &mut base_builder,
        problem,
        &problem.goal.lhs,
        &mut gh,
        limits,
    ) || !crate::sos::guard_all_denominators_nested(
        &mut base_builder,
        problem,
        &problem.goal.rhs,
        &mut gh,
        limits,
    ) {
        return None;
    }

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };
    if target_poly.is_zero() || target_poly.degree() > 10 {
        return None;
    }

    let eq_constraints: Vec<(Poly, usize)> = base_builder
        .eq_steps
        .iter()
        .map(|(p, &s)| (p.clone(), s))
        .collect();
    let homog_info: Option<(Poly, Poly, usize)> =
        detect_and_homogenize(&target_poly, &eq_constraints, limits);
    let work_poly = match &homog_info {
        Some((hp, _, _)) => hp,
        None => &target_poly,
    };
    if work_poly.degree() > 10 {
        return None;
    }

    let all_pos = vars
        .iter()
        .all(|v| base_builder.pos_steps.contains_key(&Poly::var(v)));

    let sub_4 = |poly: &Poly, wv: &str, xv: &str, yv: &str, zv: &str| -> Option<Poly> {
        let pz = Poly::var("__bz");
        let pu = Poly::var("__bu");
        let pv = Poly::var("__bv");
        let pt = Poly::var("__bt");
        let py = pz.add(&pu, limits).ok()?;
        let px = py.add(&pv, limits).ok()?;
        let pw = px.add(&pt, limits).ok()?;
        let mut out = Poly::zero();
        for (m, c) in poly.terms() {
            let mut term = Poly::constant(c.clone());
            for (v, &e) in m.powers() {
                let base = if v == wv {
                    &pw
                } else if v == xv {
                    &px
                } else if v == yv {
                    &py
                } else if v == zv {
                    &pz
                } else {
                    return None;
                };
                term = term.mul(&base.pow(e, limits).ok()?, limits).ok()?;
            }
            out = out.add(&term, limits).ok()?;
        }
        Some(out)
    };

    let is_fast_qp = |qp: &Poly| -> bool {
        if qp.terms().values().any(Signed::is_negative) {
            return false;
        }
        if !is_strict {
            return true;
        }
        qp.terms().iter().any(|(m, c)| {
            c.is_positive()
                && m.powers().get("__bu").copied().unwrap_or(0) == 0
                && m.powers().get("__bv").copied().unwrap_or(0) == 0
                && m.powers().get("__bt").copied().unwrap_or(0) == 0
                && (m.powers().get("__bz").copied().unwrap_or(0) == 0 || all_pos)
        })
    };

    // Quick pre-check on the canonical ordering `(0, 1, 2, 3)` before checking all 24!
    let qp0 = sub_4(work_poly, &vars[0], &vars[1], &vars[2], &vars[3])?;
    if !is_fast_qp(&qp0) {
        return None;
    }

    // Check all 24 permutations and cache `Q(z, u, v, t)` by `[w, x, y, z]` index tuple!
    let mut q_map: BTreeMap<[usize; 4], Poly> = BTreeMap::new();
    for i0 in 0..4 {
        for i1 in 0..4 {
            if i1 == i0 {
                continue;
            }
            for i2 in 0..4 {
                if i2 == i0 || i2 == i1 {
                    continue;
                }
                let i3 = 6 - i0 - i1 - i2;
                let qp = sub_4(work_poly, &vars[i0], &vars[i1], &vars[i2], &vars[i3])?;
                if !is_fast_qp(&qp) {
                    return None;
                }
                q_map.insert([i0, i1, i2, i3], qp);
            }
        }
    }

    // Build a single leaf `ProofCert` for ordering `ord = [w, x, y, z]` (`vars[w] >= vars[x] >= vars[y] >= vars[z]`).
    let make_leaf = |ord: [usize; 4], branch_assumps: Vec<Relation>| -> Option<ProofCert> {
        let [iw, ix, iy, iz] = ord;
        let qp = q_map.get(&ord)?;
        let mut full_assumps = problem.assumptions.clone();
        full_assumps.extend(branch_assumps);
        let branch_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: full_assumps,
            goal: problem.goal.clone(),
        };
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(&branch_prob);
        let mut b_bud = 8usize;
        let mut b_gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut b_bud, limits)
        };
        if !crate::sos::guard_all_denominators_nested(
            &mut builder,
            &branch_prob,
            &branch_prob.goal.lhs,
            &mut b_gh,
            limits,
        ) || !crate::sos::guard_all_denominators_nested(
            &mut builder,
            &branch_prob,
            &branch_prob.goal.rhs,
            &mut b_gh,
            limits,
        ) {
            return None;
        }
        let (z_step, z_is_pos) = if let Some(&ps) = builder.pos_steps.get(&Poly::var(&vars[iz])) {
            (ps, true)
        } else {
            (*builder.nonneg_steps.get(&Poly::var(&vars[iz]))?, false)
        };
        // Each adjacent difference `vars[a] - vars[b] >= 0` is either directly in `nonneg_steps`
        // or derived by 1-step transitivity `(a - m) + (m - b) >= 0`!
        let get_diff_step = |hi: usize, lo: usize, b: &mut CertBuilder| -> Option<usize> {
            let dp = Poly::var(&vars[hi])
                .sub(&Poly::var(&vars[lo]), limits)
                .ok()?;
            if let Some(&s) = b.nonneg_steps.get(&dp) {
                return Some(s);
            }
            for mid in 0..4 {
                if mid == hi || mid == lo {
                    continue;
                }
                let p1 = Poly::var(&vars[hi])
                    .sub(&Poly::var(&vars[mid]), limits)
                    .ok()?;
                let p2 = Poly::var(&vars[mid])
                    .sub(&Poly::var(&vars[lo]), limits)
                    .ok()?;
                if let (Some(&s1), Some(&s2)) = (b.nonneg_steps.get(&p1), b.nonneg_steps.get(&p2)) {
                    let sum = b.push_step(L0Rule::AddNonNeg(s1, s2));
                    let id = b.push_step(L0Rule::PolyIdentity {
                        target: dp.to_expr(),
                        base: Some(sum),
                        ideal_terms: vec![],
                    });
                    b.nonneg_steps.insert(dp, id);
                    return Some(id);
                }
            }
            None
        };
        let u_step = get_diff_step(iy, iz, &mut builder)?;
        let v_step = get_diff_step(ix, iy, &mut builder)?;
        let t_step = get_diff_step(iw, ix, &mut builder)?;

        let work_step =
            emit_nonneg_poly_steps_4(&mut builder, qp, z_step, z_is_pos, u_step, v_step, t_step)?;
        let ideal_terms = if let Some((_, ref hq, eq_step)) = homog_info {
            vec![(hq.to_expr(), eq_step)]
        } else {
            vec![]
        };
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target_poly.to_expr(),
            base: Some(work_step),
            ideal_terms,
        });
        Some(builder.finish(concl))
    };

    // Build the exact depth-5 optimal 4-element sorting tree (24 leaves, 0 contradictory branches):
    // Step 1: compare (0, 1) -> (hi1, lo1)
    // Step 2: compare (2, 3) -> (hi2, lo2)
    // Step 3: compare (hi1, hi2) -> max = W, loser = m1
    // Step 4: compare (lo1, lo2) -> min = Z, winner = m2
    // Step 5: compare (m1, m2) -> (X, Y)
    let diff_expr =
        |i: usize, j: usize| Expr::mk_sub(Expr::Var(vars[i].clone()), Expr::Var(vars[j].clone()));
    let wrap = |split_expr: Expr, nonneg_branch: ProofCert, nonpos_branch: ProofCert| ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr,
            nonneg_branch: Box::new(nonneg_branch),
            nonpos_branch: Box::new(nonpos_branch),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    let ge0 = |e: Expr| Relation {
        lhs: e,
        op: RelOp::Ge,
        rhs: Expr::int(0),
    };

    let build_step5 =
        |w: usize, m1: usize, m2: usize, z: usize, assumps: Vec<Relation>| -> Option<ProofCert> {
            let e = diff_expr(m1, m2);
            let mut a_pos = assumps.clone();
            a_pos.push(ge0(e.clone()));
            let mut a_neg = assumps;
            a_neg.push(ge0(Expr::mk_neg(e.clone())));
            let b_pos = make_leaf([w, m1, m2, z], a_pos)?;
            let b_neg = make_leaf([w, m2, m1, z], a_neg)?;
            Some(wrap(e, b_pos, b_neg))
        };
    let build_step4 = |w: usize,
                       m1: usize,
                       lo1: usize,
                       lo2: usize,
                       assumps: Vec<Relation>|
     -> Option<ProofCert> {
        let e = diff_expr(lo1, lo2);
        let mut a_pos = assumps.clone();
        a_pos.push(ge0(e.clone()));
        let mut a_neg = assumps;
        a_neg.push(ge0(Expr::mk_neg(e.clone())));
        // If lo1 >= lo2: min = lo2, mid2 = lo1; else min = lo1, mid2 = lo2.
        let b_pos = build_step5(w, m1, lo1, lo2, a_pos)?;
        let b_neg = build_step5(w, m1, lo2, lo1, a_neg)?;
        Some(wrap(e, b_pos, b_neg))
    };
    let build_step3 = |hi1: usize,
                       lo1: usize,
                       hi2: usize,
                       lo2: usize,
                       assumps: Vec<Relation>|
     -> Option<ProofCert> {
        let e = diff_expr(hi1, hi2);
        let mut a_pos = assumps.clone();
        a_pos.push(ge0(e.clone()));
        let mut a_neg = assumps;
        a_neg.push(ge0(Expr::mk_neg(e.clone())));
        let b_pos = build_step4(hi1, hi2, lo1, lo2, a_pos)?;
        let b_neg = build_step4(hi2, hi1, lo1, lo2, a_neg)?;
        Some(wrap(e, b_pos, b_neg))
    };
    let build_step2 = |hi1: usize, lo1: usize, assumps: Vec<Relation>| -> Option<ProofCert> {
        let e = diff_expr(2, 3);
        let mut a_pos = assumps.clone();
        a_pos.push(ge0(e.clone()));
        let mut a_neg = assumps;
        a_neg.push(ge0(Expr::mk_neg(e.clone())));
        let b_pos = build_step3(hi1, lo1, 2, 3, a_pos)?;
        let b_neg = build_step3(hi1, lo1, 3, 2, a_neg)?;
        Some(wrap(e, b_pos, b_neg))
    };

    let e01 = diff_expr(0, 1);
    let b0 = build_step2(0, 1, vec![ge0(e01.clone())])?;
    let b1 = build_step2(1, 0, vec![ge0(Expr::mk_neg(e01.clone()))])?;
    let root_cert = wrap(e01, b0, b1);
    if verify_proof(problem, &root_cert, limits).is_ok() {
        return Some(root_cert);
    }
    None
}

fn emit_nonneg_poly_steps_4(
    builder: &mut CertBuilder,
    qp: &Poly,
    z_step: usize,
    z_is_pos: bool,
    u_step: usize,
    v_step: usize,
    t_step: usize,
) -> Option<usize> {
    if qp.is_zero() {
        return Some(builder.push_step(L0Rule::SquareNonNeg(Expr::int(0))));
    }
    let mut max_z = 0u32;
    let mut max_u = 0u32;
    let mut max_v = 0u32;
    let mut max_t = 0u32;
    for m in qp.terms().keys() {
        max_z = max_z.max(m.powers().get("__bz").copied().unwrap_or(0));
        max_u = max_u.max(m.powers().get("__bu").copied().unwrap_or(0));
        max_v = max_v.max(m.powers().get("__bv").copied().unwrap_or(0));
        max_t = max_t.max(m.powers().get("__bt").copied().unwrap_or(0));
    }
    let build_pows = |base_s: usize, max_e: u32, strict: bool, b: &mut CertBuilder| -> Vec<usize> {
        let mut v = Vec::with_capacity((max_e + 1) as usize);
        v.push(0);
        if max_e >= 1 {
            v.push(base_s);
            for _ in 2..=max_e {
                let prev = *v.last().unwrap_or(&base_s);
                let rule = if strict {
                    L0Rule::MulPos(prev, base_s)
                } else {
                    L0Rule::MulNonNeg(prev, base_s)
                };
                v.push(b.push_step(rule));
            }
        }
        v
    };
    let z_pows = build_pows(z_step, max_z, z_is_pos, builder);
    let u_pows = build_pows(u_step, max_u, false, builder);
    let v_pows = build_pows(v_step, max_v, false, builder);
    let t_pows = build_pows(t_step, max_t, false, builder);

    let mut acc: Option<usize> = None;
    for (m, c) in qp.terms() {
        if !c.is_positive() {
            return None;
        }
        let ez = m.powers().get("__bz").copied().unwrap_or(0) as usize;
        let eu = m.powers().get("__bu").copied().unwrap_or(0) as usize;
        let ev = m.powers().get("__bv").copied().unwrap_or(0) as usize;
        let et = m.powers().get("__bt").copied().unwrap_or(0) as usize;
        let mut s = builder.push_step(L0Rule::ConstPos(c.clone()));
        if ez > 0 {
            let rule = if z_is_pos {
                L0Rule::MulPos(s, z_pows[ez])
            } else {
                L0Rule::MulNonNeg(s, z_pows[ez])
            };
            s = builder.push_step(rule);
        }
        if eu > 0 {
            s = builder.push_step(L0Rule::MulNonNeg(s, u_pows[eu]));
        }
        if ev > 0 {
            s = builder.push_step(L0Rule::MulNonNeg(s, v_pows[ev]));
        }
        if et > 0 {
            s = builder.push_step(L0Rule::MulNonNeg(s, t_pows[et]));
        }
        acc = Some(match acc {
            None => s,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, s)),
        });
    }
    acc
}

/// Emit a pure-L0 sum of positive monomials `sum c * z^i * u^j * v^k >= 0` reusing powers!
fn emit_nonneg_poly_steps(
    builder: &mut CertBuilder,
    qp: &Poly,
    z_step: usize,
    z_is_pos: bool,
    u_step: usize,
    v_step: usize,
) -> Option<usize> {
    if qp.is_zero() {
        return Some(builder.push_step(L0Rule::SquareNonNeg(Expr::int(0))));
    }
    let mut max_z = 0u32;
    let mut max_u = 0u32;
    let mut max_v = 0u32;
    for m in qp.terms().keys() {
        max_z = max_z.max(m.powers().get("__bz").copied().unwrap_or(0));
        max_u = max_u.max(m.powers().get("__bu").copied().unwrap_or(0));
        max_v = max_v.max(m.powers().get("__bv").copied().unwrap_or(0));
    }
    let build_pows = |base_s: usize, max_e: u32, strict: bool, b: &mut CertBuilder| -> Vec<usize> {
        let mut v = Vec::with_capacity((max_e + 1) as usize);
        v.push(0); // unused for e=0
        if max_e >= 1 {
            v.push(base_s);
            for _ in 2..=max_e {
                let prev = *v.last().unwrap_or(&base_s);
                let rule = if strict {
                    L0Rule::MulPos(prev, base_s)
                } else {
                    L0Rule::MulNonNeg(prev, base_s)
                };
                v.push(b.push_step(rule));
            }
        }
        v
    };
    let z_pows = build_pows(z_step, max_z, z_is_pos, builder);
    let u_pows = build_pows(u_step, max_u, false, builder);
    let v_pows = build_pows(v_step, max_v, false, builder);

    let mut acc: Option<usize> = None;
    for (m, c) in qp.terms() {
        if !c.is_positive() {
            return None;
        }
        let ez = m.powers().get("__bz").copied().unwrap_or(0) as usize;
        let eu = m.powers().get("__bu").copied().unwrap_or(0) as usize;
        let ev = m.powers().get("__bv").copied().unwrap_or(0) as usize;
        let mut t = builder.push_step(L0Rule::ConstPos(c.clone()));
        if ez > 0 {
            let rule = if z_is_pos {
                L0Rule::MulPos(t, z_pows[ez])
            } else {
                L0Rule::MulNonNeg(t, z_pows[ez])
            };
            t = builder.push_step(rule);
        }
        if eu > 0 {
            t = builder.push_step(L0Rule::MulNonNeg(t, u_pows[eu]));
        }
        if ev > 0 {
            t = builder.push_step(L0Rule::MulNonNeg(t, v_pows[ev]));
        }
        acc = Some(match acc {
            None => t,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
        });
    }
    acc
}

/// Substitute `xv = __bz + __bu + __bv`, `yv = __bz + __bu`, `zv = __bz` into `poly`.
fn substitute_buffalo(
    poly: &Poly,
    xv: &str,
    yv: &str,
    zv: &str,
    limits: PolyLimits,
) -> Option<Poly> {
    let pz = Poly::var("__bz");
    let pu = Poly::var("__bu");
    let pv = Poly::var("__bv");
    let py = pz.add(&pu, limits).ok()?;
    let px = py.add(&pv, limits).ok()?;

    let mut out = Poly::zero();
    for (m, c) in poly.terms() {
        let mut term = Poly::constant(c.clone());
        for (v, &e) in m.powers() {
            let base = if v == xv {
                &px
            } else if v == yv {
                &py
            } else if v == zv {
                &pz
            } else {
                return None;
            };
            let bp = base.pow(e, limits).ok()?;
            term = term.mul(&bp, limits).ok()?;
        }
        out = out.add(&term, limits).ok()?;
    }
    Some(out)
}

/// Detect a homogeneous positive sum/product equality `S = K` (`d_eq in {1, 2, 3}`) and homogenize `target`.
fn detect_and_homogenize(
    target: &Poly,
    eq_constraints: &[(Poly, usize)],
    limits: PolyLimits,
) -> Option<(Poly, Poly, usize)> {
    if target.is_homogeneous().is_some() || target.degree() == 0 {
        return None;
    }
    for d_eq in [1u32, 2u32, 3u32] {
        for (eq_p, eq_step) in eq_constraints {
            if eq_p.degree() != d_eq {
                continue;
            }
            let const_c = eq_p
                .terms()
                .get(&Monomial::one())
                .cloned()
                .unwrap_or_else(BigRational::zero);
            if const_c.is_zero() {
                continue;
            }
            let (eq_sign, norm_p, k_val) = if const_c.is_negative() {
                (BigRational::one(), eq_p.clone(), -const_c)
            } else {
                (-BigRational::one(), eq_p.neg(), const_c)
            };
            let s_poly = norm_p.add(&Poly::constant(k_val.clone()), limits).ok()?;
            if s_poly.is_homogeneous() != Some(d_eq)
                || !s_poly.terms().values().all(Signed::is_positive)
            {
                continue;
            }
            let max_d = target.degree();
            if !target
                .terms()
                .keys()
                .all(|m| (max_d - m.degree()).is_multiple_of(d_eq))
            {
                continue;
            }
            let u_poly = s_poly.scale(&k_val.recip());
            let inv_k_signed = &eq_sign / &k_val;
            let mut homog = Poly::zero();
            let mut quotient = Poly::zero();
            for (m, c) in target.terms() {
                let d = m.degree();
                let mut term_p = Poly::constant(c.clone());
                for (v, &e) in m.powers() {
                    term_p = term_p
                        .mul(&Poly::var(v).pow(e, limits).ok()?, limits)
                        .ok()?;
                }
                if d == max_d {
                    homog = homog.add(&term_p, limits).ok()?;
                } else {
                    let steps = (max_d - d) / d_eq;
                    let u_pow = u_poly.pow(steps, limits).ok()?;
                    homog = homog.add(&term_p.mul(&u_pow, limits).ok()?, limits).ok()?;
                    let mut geom = Poly::zero();
                    let mut cur = Poly::one();
                    for _ in 0..steps {
                        geom = geom.add(&cur, limits).ok()?;
                        cur = cur.mul(&u_poly, limits).ok()?;
                    }
                    let q_term = term_p.mul(&geom, limits).ok()?.scale(&(-&inv_k_signed));
                    quotient = quotient.add(&q_term, limits).ok()?;
                }
            }
            return Some((homog, quotient, *eq_step));
        }
    }
    None
}

/// 2-variable Buffalo Way (`x = z + u, y = z`, 2-leaf `CaseSplitCert` on `a - b`), up to degree 16,
/// with auto-homogenization for `a + b = K`, `a^2 + b^2 = K`, `a*b = K`, Pólya multipliers `(a+b)^k`,
/// and optional SOS fallback on `(z, u) >= 0`.
fn prove_via_buffalo_way_2var(
    problem: &Problem,
    allow_sos: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let a_var = &problem.variables[0];
    let b_var = &problem.variables[1];

    let mut base_builder = CertBuilder::new(limits);
    base_builder.seed_assumptions(problem);
    for v in &problem.variables {
        if !base_builder.nonneg_steps.contains_key(&Poly::var(v)) {
            return None;
        }
    }
    let mut g_bud = 8usize;
    let mut gh =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    if !crate::sos::guard_all_denominators_nested(
        &mut base_builder,
        problem,
        &problem.goal.lhs,
        &mut gh,
        limits,
    ) || !crate::sos::guard_all_denominators_nested(
        &mut base_builder,
        problem,
        &problem.goal.rhs,
        &mut gh,
        limits,
    ) {
        return None;
    }

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };
    if target_poly.is_zero() || target_poly.degree() > 16 {
        return None;
    }

    let eq_constraints: Vec<(Poly, usize)> = base_builder
        .eq_steps
        .iter()
        .map(|(p, &s)| (p.clone(), s))
        .collect();
    let homog_info: Option<(Poly, Poly, usize)> =
        detect_and_homogenize(&target_poly, &eq_constraints, limits);
    let work_poly = match &homog_info {
        Some((hp, _, _)) => hp,
        None => &target_poly,
    };
    if work_poly.degree() > 16 {
        return None;
    }

    let all_pos = problem
        .variables
        .iter()
        .all(|v| base_builder.pos_steps.contains_key(&Poly::var(v)));

    let sub_2 = |poly: &Poly, xv: &str, yv: &str| -> Option<Poly> {
        let pz = Poly::var("__bz");
        let pu = Poly::var("__bu");
        let px = pz.add(&pu, limits).ok()?;
        let mut out = Poly::zero();
        for (m, c) in poly.terms() {
            let mut term = Poly::constant(c.clone());
            for (v, &e) in m.powers() {
                let base = if v == xv {
                    &px
                } else if v == yv {
                    &pz
                } else {
                    return None;
                };
                term = term.mul(&base.pow(e, limits).ok()?, limits).ok()?;
            }
            out = out.add(&term, limits).ok()?;
        }
        Some(out)
    };

    let is_fast_qp = |qp: &Poly| -> bool {
        if qp.terms().values().any(Signed::is_negative) {
            return false;
        }
        if !is_strict {
            return true;
        }
        qp.terms().iter().any(|(m, c)| {
            c.is_positive()
                && m.powers().get("__bu").copied().unwrap_or(0) == 0
                && (m.powers().get("__bz").copied().unwrap_or(0) == 0 || all_pos)
        })
    };

    let perms: [(&str, &str); 2] = [(a_var, b_var), (b_var, a_var)];
    let mut q_polys: Vec<Poly> = Vec::with_capacity(2);
    let mut all_fast = true;
    for &(xv, yv) in &perms {
        let qp = sub_2(work_poly, xv, yv)?;
        if !is_fast_qp(&qp) {
            all_fast = false;
        }
        q_polys.push(qp);
    }

    let mut mult_pos_poly: Option<Poly> = None;
    if !all_fast
        && work_poly.degree() <= 15
        && let Ok(s_ab) = Poly::var(a_var).add(&Poly::var(b_var), limits)
        && base_builder.prove_pos(&s_ab.to_expr()).is_some()
    {
        for k in 1..=2u32 {
            if work_poly.degree() + k > 16 {
                break;
            }
            if let Ok(mk) = s_ab.pow(k, limits)
                && let Ok(mw) = work_poly.mul(&mk, limits)
                && let (Some(q0), Some(q1)) = (sub_2(&mw, a_var, b_var), sub_2(&mw, b_var, a_var))
                && is_fast_qp(&q0)
                && is_fast_qp(&q1)
            {
                q_polys = vec![q0, q1];
                all_fast = true;
                mult_pos_poly = Some(mk);
                break;
            }
        }
    }

    if !all_fast && !allow_sos {
        return None;
    }

    let mut sos_cache: BTreeMap<Poly, ProofCert> = BTreeMap::new();
    if !all_fast {
        let z_op = if all_pos { RelOp::Gt } else { RelOp::Ge };
        for qp in &q_polys {
            if is_fast_qp(qp) || sos_cache.contains_key(qp) {
                continue;
            }
            if qp.degree() > 12 {
                return None;
            }
            let q_prob = Problem {
                variables: vec!["__bz".into(), "__bu".into()],
                assumptions: vec![
                    Relation {
                        lhs: Expr::Var("__bz".into()),
                        op: z_op,
                        rhs: Expr::int(0),
                    },
                    Relation {
                        lhs: Expr::Var("__bu".into()),
                        op: RelOp::Ge,
                        rhs: Expr::int(0),
                    },
                ],
                goal: Relation {
                    lhs: qp.to_expr(),
                    op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                    rhs: Expr::int(0),
                },
            };
            let q_cert = prove_inequality_sos(&q_prob, 1, 12, 2, limits)?;
            if q_cert.homogenization.is_some()
                || !q_cert.radical_lifts.is_empty()
                || q_cert.case_split.is_some()
            {
                return None;
            }
            sos_cache.insert(qp.clone(), q_cert);
        }
    }

    let make_leaf = |perm_idx: usize, branch_assump: Relation| -> Option<ProofCert> {
        let (xv, yv) = perms[perm_idx];
        let qp = &q_polys[perm_idx];
        let mut full_assumps = problem.assumptions.clone();
        full_assumps.push(branch_assump);
        let branch_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: full_assumps,
            goal: problem.goal.clone(),
        };
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(&branch_prob);
        let mut b_bud = 8usize;
        let mut b_gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut b_bud, limits)
        };
        if !crate::sos::guard_all_denominators_nested(
            &mut builder,
            &branch_prob,
            &branch_prob.goal.lhs,
            &mut b_gh,
            limits,
        ) || !crate::sos::guard_all_denominators_nested(
            &mut builder,
            &branch_prob,
            &branch_prob.goal.rhs,
            &mut b_gh,
            limits,
        ) {
            return None;
        }
        let (z_step, z_is_pos) = if let Some(&ps) = builder.pos_steps.get(&Poly::var(yv)) {
            (ps, true)
        } else {
            (*builder.nonneg_steps.get(&Poly::var(yv))?, false)
        };
        let u_poly = Poly::var(xv).sub(&Poly::var(yv), limits).ok()?;
        let u_step = *builder.nonneg_steps.get(&u_poly)?;

        let work_step = if let Some(q_cert) = sos_cache.get(qp) {
            let mut sub_map = BTreeMap::new();
            sub_map.insert("__bz".to_string(), Expr::Var(yv.to_string()));
            sub_map.insert(
                "__bu".to_string(),
                Expr::mk_sub(Expr::Var(xv.to_string()), Expr::Var(yv.to_string())),
            );
            let mut remap = Vec::with_capacity(q_cert.steps.len());
            for rule in &q_cert.steps {
                let nid = match rule {
                    L0Rule::Assume(0) => z_step,
                    L0Rule::Assume(1) => u_step,
                    L0Rule::Assume(_) => return None,
                    L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                    L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                    L0Rule::SquareNonNeg(e) => {
                        builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map)))
                    }
                    L0Rule::AddNonNeg(a, b) => {
                        builder.push_step(L0Rule::AddNonNeg(remap[*a], remap[*b]))
                    }
                    L0Rule::MulNonNeg(a, b) => {
                        builder.push_step(L0Rule::MulNonNeg(remap[*a], remap[*b]))
                    }
                    L0Rule::MulPos(a, b) => builder.push_step(L0Rule::MulPos(remap[*a], remap[*b])),
                    L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(remap[*a])),
                    L0Rule::PolyIdentity {
                        target,
                        base,
                        ideal_terms,
                    } => builder.push_step(L0Rule::PolyIdentity {
                        target: target.substitute(&sub_map),
                        base: base.map(|b| remap[b]),
                        ideal_terms: ideal_terms
                            .iter()
                            .map(|(h, id)| (h.substitute(&sub_map), remap[*id]))
                            .collect(),
                    }),
                    L0Rule::DivPosFactor {
                        product_step,
                        pos_factor_step,
                        quotient,
                    } => builder.push_step(L0Rule::DivPosFactor {
                        product_step: remap[*product_step],
                        pos_factor_step: remap[*pos_factor_step],
                        quotient: quotient.substitute(&sub_map),
                    }),
                    _ => return None,
                };
                remap.push(nid);
            }
            remap[q_cert.conclusion]
        } else {
            emit_nonneg_poly_steps(&mut builder, qp, z_step, z_is_pos, u_step, u_step)?
        };

        let unmult_step = if let Some(ref mp) = mult_pos_poly {
            let m_pos = builder.prove_pos(&mp.to_expr())?;
            let mult_work_poly = work_poly.mul(mp, limits).ok()?;
            let pid = builder.push_step(L0Rule::PolyIdentity {
                target: mult_work_poly.to_expr(),
                base: Some(work_step),
                ideal_terms: vec![],
            });
            builder.push_step(L0Rule::DivPosFactor {
                product_step: pid,
                pos_factor_step: m_pos,
                quotient: work_poly.to_expr(),
            })
        } else {
            work_step
        };

        let ideal_terms = if let Some((_, ref hq, eq_step)) = homog_info {
            vec![(hq.to_expr(), eq_step)]
        } else {
            vec![]
        };
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target_poly.to_expr(),
            base: Some(unmult_step),
            ideal_terms,
        });
        Some(builder.finish(concl))
    };

    let ab = Expr::mk_sub(Expr::Var(a_var.clone()), Expr::Var(b_var.clone()));
    let leaf0 = make_leaf(
        0,
        Relation {
            lhs: ab.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        },
    )?;
    let leaf1 = make_leaf(
        1,
        Relation {
            lhs: Expr::mk_neg(ab.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        },
    )?;
    let root_cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr: ab,
            nonneg_branch: Box::new(leaf0),
            nonpos_branch: Box::new(leaf1),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    if verify_proof(problem, &root_cert, limits).is_ok() {
        return Some(root_cert);
    }
    None
}

/// Direct Ordered-Variable Difference Substitution (no `CaseSplit`):
/// When `problem.assumptions` already imply a chain `v_{p(0)} >= v_{p(1)} >= ... >= v_{p(n-1)} >= 0`
/// (e.g. `x >= y >= z > 0` in `ineqmath_hf_train_579` or `0 < a, b <= a, c <= b`), substitutes
/// `v_{p(n-1)} = z`, `v_{p(n-2)} = z + u_1`, ..., `v_{p(0)} = z + u_1 + ... + u_{n-1}` and certifies
/// the resulting positive-orthant polynomial directly (all-nonnegative coefficients or SOS).
fn prove_via_ordered_chain_diff(
    problem: &Problem,
    allow_sos: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if !(2..=4).contains(&n) {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let mut base_builder = CertBuilder::new(limits);
    base_builder.seed_assumptions(problem);

    // Collect direct variable-difference assumptions `v_i - v_j >= 0` (or `> 0`) from `problem.assumptions`.
    // Also detect scaled inequalities `v_k * v_j <= v_k * v_i` with `v_k > 0` (e.g. `b*c <= a*c` -> `a - b >= 0`!).
    let mut edges: Vec<(usize, usize, usize, bool)> = Vec::new(); // (hi_idx, lo_idx, step_id, is_strict)
    let mut derived_diff_steps: Vec<(usize, usize, usize, bool)> = Vec::new();
    for (a_idx, a) in problem.assumptions.iter().enumerate() {
        if !matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
            || !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
        {
            continue;
        }
        let (Ok(pl), Ok(pr)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        let Ok(raw) = pl.sub(&pr, limits) else {
            continue;
        };
        let diff = match a.op {
            RelOp::Ge | RelOp::Gt => raw,
            RelOp::Le | RelOp::Lt => raw.neg(),
            _ => continue,
        };
        let st_strict = matches!(a.op, RelOp::Gt | RelOp::Lt);
        if diff.degree() == 1 && diff.num_terms() == 2 {
            let mut pos_v = None;
            let mut neg_v = None;
            for (m, c) in diff.terms() {
                if m.degree() == 1
                    && let Some(v) = m.powers().keys().next()
                    && let Some(vi) = problem.variables.iter().position(|pv| pv == v)
                {
                    if c.is_one() {
                        pos_v = Some(vi);
                    } else if *c == -BigRational::one() {
                        neg_v = Some(vi);
                    }
                }
            }
            if let (Some(hi), Some(lo)) = (pos_v, neg_v) {
                edges.push((hi, lo, a_idx, st_strict));
            }
        } else if diff.degree() == 2 && diff.num_terms() == 2 {
            // Check `v_k * (v_hi - v_lo) >= 0` with `v_k > 0` -> derive `v_hi - v_lo >= 0` via `DivPosFactor`!
            for (vk_i, vk) in problem.variables.iter().enumerate() {
                if let Some(vk_pos) = base_builder.prove_pos(&Expr::Var(vk.clone()))
                    && let Some(q) =
                        crate::constraint_homog::exact_poly_div(&diff, &Poly::var(vk), limits)
                    && q.degree() == 1
                    && q.num_terms() == 2
                {
                    let mut pos_v = None;
                    let mut neg_v = None;
                    for (m, c) in q.terms() {
                        if m.degree() == 1
                            && let Some(v) = m.powers().keys().next()
                            && let Some(vi) = problem.variables.iter().position(|pv| pv == v)
                        {
                            if c.is_one() {
                                pos_v = Some(vi);
                            } else if *c == -BigRational::one() {
                                neg_v = Some(vi);
                            }
                        }
                    }
                    if let (Some(hi), Some(lo)) = (pos_v, neg_v) {
                        let _ = (vk_i, vk_pos);
                        derived_diff_steps.push((hi, lo, a_idx, st_strict));
                    }
                }
            }
        }
    }
    if edges.is_empty() && derived_diff_steps.is_empty() {
        return None;
    }

    // Search for a permutation `order[0] >= order[1] >= ... >= order[n-1]` whose adjacent pairs
    // are all present in `edges` (or `derived_diff_steps`), and `order[n-1] >= 0`!
    let mut all_pairs: Vec<(usize, usize)> = edges.iter().map(|e| (e.0, e.1)).collect();
    for d in &derived_diff_steps {
        all_pairs.push((d.0, d.1));
    }
    let mut perm: Vec<usize> = (0..n).collect();
    let mut found_order: Option<Vec<usize>> = None;
    // Generate all `n! <= 24` permutations.
    fn next_perm(a: &mut [usize]) -> bool {
        let n = a.len();
        if n < 2 {
            return false;
        }
        let mut i = n - 2;
        while a[i] >= a[i + 1] {
            if i == 0 {
                return false;
            }
            i -= 1;
        }
        let mut j = n - 1;
        while a[j] <= a[i] {
            j -= 1;
        }
        a.swap(i, j);
        a[(i + 1)..].reverse();
        true
    }
    loop {
        let min_v = &problem.variables[perm[n - 1]];
        let min_ok = base_builder
            .prove_nonneg(&Expr::Var(min_v.clone()))
            .is_some();
        let chain_ok = min_ok && (0..(n - 1)).all(|k| all_pairs.contains(&(perm[k], perm[k + 1])));
        if chain_ok {
            found_order = Some(perm.clone());
            break;
        }
        if !next_perm(&mut perm) {
            break;
        }
    }
    let order = found_order?;

    // Guard denominators and compute cleared target polynomial.
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut g_bud = 8usize;
    let mut gh =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    if !crate::sos::guard_all_denominators_nested(
        &mut builder,
        problem,
        &problem.goal.lhs,
        &mut gh,
        limits,
    ) || !crate::sos::guard_all_denominators_nested(
        &mut builder,
        problem,
        &problem.goal.rhs,
        &mut gh,
        limits,
    ) {
        return None;
    }
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };
    if target_poly.is_zero() || target_poly.degree() > 14 {
        return None;
    }

    // Build L0 steps for `z = v_{order[n-1]} >= 0` (or `> 0`) and `u_k = v_{order[k]} - v_{order[k+1]} >= 0` (`k = 0..n-1`)!
    let mut diff_steps: Vec<(usize, bool)> = Vec::with_capacity(n); // [z_step, u_{n-2}, ..., u_0]
    let min_v = &problem.variables[order[n - 1]];
    let (z_step, z_strict) = if let Some(ps) = builder.prove_pos(&Expr::Var(min_v.clone())) {
        (ps, true)
    } else {
        let ns = builder.prove_nonneg(&Expr::Var(min_v.clone()))?;
        (ns, false)
    };
    diff_steps.push((z_step, z_strict));

    // Also store inverse expressions `inv_map`: `__oz -> v_{order[n-1]}`, `__ou{k} -> v_{order[n-2-k]} - v_{order[n-1-k]}`.
    let mut param_vars: Vec<String> = vec!["__oz".to_string()];
    let mut inv_map: BTreeMap<String, Expr> = BTreeMap::new();
    inv_map.insert("__oz".to_string(), Expr::Var(min_v.clone()));
    let mut fwd_map: BTreeMap<String, Expr> = BTreeMap::new();
    let mut cur_sum = Expr::Var("__oz".to_string());
    fwd_map.insert(min_v.clone(), cur_sum.clone());

    for step_idx in 0..(n - 1) {
        let lo_i = order[n - 1 - step_idx];
        let hi_i = order[n - 2 - step_idx];
        let u_var = format!("__ou{step_idx}");
        let hi_v = &problem.variables[hi_i];
        let lo_v = &problem.variables[lo_i];
        let diff_expr = Expr::mk_sub(Expr::Var(hi_v.clone()), Expr::Var(lo_v.clone()));
        let (u_step, u_strict) = if let Some(&(_, _, a_idx, st_s)) =
            edges.iter().find(|e| e.0 == hi_i && e.1 == lo_i)
        {
            let s = builder.push_step(L0Rule::Assume(a_idx));
            let aligned = builder.push_step(L0Rule::PolyIdentity {
                target: diff_expr.clone(),
                base: Some(s),
                ideal_terms: vec![],
            });
            (aligned, st_s)
        } else if let Some(&(_, _, a_idx, st_s)) = derived_diff_steps
            .iter()
            .find(|d| d.0 == hi_i && d.1 == lo_i)
        {
            let a = &problem.assumptions[a_idx];
            let pl = Poly::from_expr(&a.lhs, limits).ok()?;
            let pr = Poly::from_expr(&a.rhs, limits).ok()?;
            let raw = pl.sub(&pr, limits).ok()?;
            let d_p = match a.op {
                RelOp::Ge | RelOp::Gt => raw,
                _ => raw.neg(),
            };
            let mut div_s = None;
            for vk in &problem.variables {
                if let Some(vk_pos) = builder.prove_pos(&Expr::Var(vk.clone()))
                    && crate::constraint_homog::exact_poly_div(&d_p, &Poly::var(vk), limits)
                        .and_then(|q| Poly::from_expr(&diff_expr, limits).ok().map(|dp| q == dp))
                        .unwrap_or(false)
                {
                    let a_s = builder.push_step(L0Rule::Assume(a_idx));
                    div_s = Some(builder.push_step(L0Rule::DivPosFactor {
                        product_step: a_s,
                        pos_factor_step: vk_pos,
                        quotient: diff_expr.clone(),
                    }));
                    break;
                }
            }
            (div_s?, st_s)
        } else {
            return None;
        };
        diff_steps.push((u_step, u_strict));
        param_vars.push(u_var.clone());
        inv_map.insert(u_var.clone(), diff_expr);
        cur_sum = Expr::mk_add(cur_sum, Expr::Var(u_var));
        fwd_map.insert(hi_v.clone(), cur_sum.clone());
    }

    let sub_poly = Poly::from_expr(&target_poly.to_expr().substitute(&fwd_map), limits).ok()?;
    if sub_poly.is_zero() {
        return None;
    }

    // Fast Path 1: All coefficients of `sub_poly` nonnegative -> direct L0 sum of products (0 SDP)!
    if sub_poly.terms().values().all(|c| !c.is_negative()) {
        let mut sum_s: Option<usize> = None;
        let mut any_strict = false;
        for (m, c) in sub_poly.terms() {
            if c.is_zero() {
                continue;
            }
            let mut t_s = builder.push_step(L0Rule::ConstPos(c.clone()));
            let mut t_strict = true;
            for (pi, pv) in param_vars.iter().enumerate() {
                let e = m.powers().get(pv).copied().unwrap_or(0);
                for _ in 0..e {
                    if t_strict && diff_steps[pi].1 {
                        t_s = builder.push_step(L0Rule::MulPos(t_s, diff_steps[pi].0));
                    } else {
                        t_s = builder.push_step(L0Rule::MulNonNeg(t_s, diff_steps[pi].0));
                        t_strict = false;
                    }
                }
            }
            any_strict |= t_strict;
            sum_s = Some(match sum_s {
                None => t_s,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t_s)),
            });
        }
        if !is_strict || any_strict {
            let concl = builder.push_step(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: sum_s,
                ideal_terms: vec![],
            });
            let cert = builder.finish(concl);
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }

    // Path 2: If `allow_sos`, solve `sub_poly >= 0` on `param_vars >= 0` via SOS and substitute back!
    if allow_sos && !is_strict && sub_poly.degree() <= 8 {
        let sub_assumps: Vec<Relation> = param_vars
            .iter()
            .enumerate()
            .map(|(i, pv)| Relation {
                lhs: Expr::Var(pv.clone()),
                op: if diff_steps[i].1 {
                    RelOp::Gt
                } else {
                    RelOp::Ge
                },
                rhs: Expr::int(0),
            })
            .collect();
        let sub_prob = Problem {
            variables: param_vars,
            assumptions: sub_assumps,
            goal: Relation {
                lhs: sub_poly.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        let sc = crate::sos::prove_inequality_sos_no_homog(&sub_prob, 2, 8, n.max(3), limits)?;
        if sc.case_split.is_none() && sc.homogenization.is_none() && sc.radical_lifts.is_empty() {
            let mut remap = Vec::with_capacity(sc.steps.len());
            for rule in &sc.steps {
                let mapped = match rule {
                    L0Rule::Assume(j) => diff_steps.get(*j)?.0,
                    other => {
                        let r = crate::subst::map_rule_exprs_pub(other, &inv_map, &remap)?;
                        builder.push_step(r)
                    }
                };
                remap.push(mapped);
            }
            let c_step = *remap.get(sc.conclusion)?;
            let concl = builder.push_step(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(c_step),
                ideal_terms: vec![],
            });
            let cert = builder.finish(concl);
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }
    None
}
