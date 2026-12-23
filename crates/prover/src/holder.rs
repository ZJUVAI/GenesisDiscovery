//! Pure-L0 Hölder and Cauchy-Schwarz engines for reciprocal-radical sums `sum_i (P_i / sqrt(D_i))`:
//!
//! 1. **Lower Bound (`prove_recip_radical_via_holder`)**:
//!    Proves `sum_i (P_i / sqrt(D_i)) >= R` (or `> R`, including `R = c_R * sqrt(B)`) via the
//!    zero-cube-root pure-L0 polynomial identity:
//!    `sum_i P_i' * (prod_{j!=i} r_j') * (N_L*r_i' + 2*S*P) * (N_L*r_i' - S*P)^2 == N_L * P * (N_L^2 * M_r - S^3 * P^2)`
//!    reducing to the radical-free inequality `S^3 >= R^2 * M` (solves IMO 2001 P2, etc.!).
//!
//! 2. **Upper Bound (`prove_recip_radical_upper_via_cauchy`)**:
//!    Proves `sum_i (P_i / sqrt(D_i)) <= R` (or `< R`, including `R = c_R * sqrt(B)`) via
//!    weighted Cauchy-Schwarz:
//!    `(sum P_i / sqrt(D_i))^2 <= (sum w_i) * (sum P_i^2 / (w_i * D_i))`
//!    reducing to the radical-free rational inequality `(sum w_i) * (sum P_i^2 / (w_i * D_i)) <= R^2`.

use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
use proof::relocate::shift_rule;
use verify::{
    CaseSplitCert, Homogenization, L0Rule, Problem, ProofCert, RadicalLift, verify_proof,
};

/// Recursively lift a `CaseSplitCert` tree from a reduced polynomial proof into the original
/// radical problem, calling `assemble_leaf` at each non-split leaf.
pub(crate) fn lift_case_split_cert<F>(
    problem: &Problem,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
    assemble_leaf: &F,
) -> Option<ProofCert>
where
    F: Fn(&Problem, &ProofCert) -> Option<ProofCert>,
{
    if let Some(cs) = &reduced_cert.case_split {
        let mut nonneg_prob = problem.clone();
        nonneg_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch =
            lift_case_split_cert(&nonneg_prob, &cs.nonneg_branch, limits, assemble_leaf)?;

        let mut nonpos_prob = problem.clone();
        nonpos_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch =
            lift_case_split_cert(&nonpos_prob, &cs.nonpos_branch, limits, assemble_leaf)?;

        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(nonneg_branch),
                nonpos_branch: Box::new(nonpos_branch),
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
    assemble_leaf(problem, reduced_cert)
}

fn flatten_add<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Add(a, b) => {
            flatten_add(a, out);
            flatten_add(b, out);
        }
        Expr::Mul(a, b)
            if a.eval_rational(&std::collections::BTreeMap::new())
                .is_ok_and(|c| c.is_one()) =>
        {
            flatten_add(b, out);
        }
        Expr::Mul(a, b)
            if b.eval_rational(&std::collections::BTreeMap::new())
                .is_ok_and(|c| c.is_one()) =>
        {
            flatten_add(a, out);
        }
        _ => out.push(e),
    }
}

/// Extract `(P, D)` from a term `P / sqrt(D)` or `(c * P) / sqrt(D)` where `P` and `D` are radical-free.
fn extract_recip_sqrt_term(e: &Expr, limits: PolyLimits) -> Option<(Poly, Expr)> {
    match e {
        Expr::Div(num, den) => {
            if num.has_radicals() {
                return None;
            }
            if let Expr::Call(name, args) = den.as_ref()
                && name == "sqrt"
                && args.len() == 1
                && !args[0].has_radicals()
            {
                let p = Poly::from_expr(num, limits).ok()?;
                return Some((p, args[0].clone()));
            }
            // Also handle `P / (c * sqrt(D))` where `c` is a positive rational.
            if let Expr::Mul(a, b) = den.as_ref() {
                if let Ok(c) = a.eval_rational(&std::collections::BTreeMap::new())
                    && c.is_positive()
                    && let Expr::Call(name, args) = b.as_ref()
                    && name == "sqrt"
                    && args.len() == 1
                    && !args[0].has_radicals()
                {
                    let p = Poly::from_expr(num, limits)
                        .ok()?
                        .scale(&(BigRational::one() / c));
                    return Some((p, args[0].clone()));
                }
                if let Ok(c) = b.eval_rational(&std::collections::BTreeMap::new())
                    && c.is_positive()
                    && let Expr::Call(name, args) = a.as_ref()
                    && name == "sqrt"
                    && args.len() == 1
                    && !args[0].has_radicals()
                {
                    let p = Poly::from_expr(num, limits)
                        .ok()?
                        .scale(&(BigRational::one() / c));
                    return Some((p, args[0].clone()));
                }
            }
            None
        }
        Expr::Mul(a, b) => {
            if !a.has_radicals()
                && let Some((p, d)) = extract_recip_sqrt_term(b, limits)
            {
                let pa = Poly::from_expr(a, limits).ok()?;
                return Some((pa.mul(&p, limits).ok()?, d));
            }
            if !b.has_radicals()
                && let Some((p, d)) = extract_recip_sqrt_term(a, limits)
            {
                let pb = Poly::from_expr(b, limits).ok()?;
                return Some((pb.mul(&p, limits).ok()?, d));
            }
            None
        }
        _ => None,
    }
}

/// Recursively compute exact square `e^2` eliminating `sqrt(...)` in products/quotients
/// (e.g. `3*sqrt(3)/4 -> 27/16`, `sqrt(3)*sqrt(a*b*c*(a+b+c)) -> 3*a*b*c*(a+b+c)`, `1/sqrt(10) -> 1/10`).
fn square_expr_elim_sqrt(e: &Expr) -> Option<Expr> {
    if !e.has_radicals() {
        return Some(Expr::mk_pow(e.clone(), Expr::int(2)));
    }
    match e {
        Expr::Neg(a) => square_expr_elim_sqrt(a),
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() => {
            Some(args[0].clone())
        }
        Expr::Mul(a, b) => Some(Expr::mk_mul(
            square_expr_elim_sqrt(a)?,
            square_expr_elim_sqrt(b)?,
        )),
        Expr::Div(a, b) => Some(Expr::mk_div(
            square_expr_elim_sqrt(a)?,
            square_expr_elim_sqrt(b)?,
        )),
        _ => None,
    }
}

/// Extract `(R_sq_expr, opt_rhs_sqrt_radicand)` from `other_side`.
fn extract_rhs_sq(other: &Expr) -> Option<(Expr, Option<(Expr, Expr)>)> {
    let sq = square_expr_elim_sqrt(other)?;
    if sq.has_radicals() {
        return None;
    }
    Some((sq, None))
}

/// Pure-L0 Hölder prover for `sum_i (P_i / sqrt(D_i)) >= R` (or `> R`, or `R <= sum ...`).
pub fn prove_recip_radical_via_holder(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=4).contains(&k) {
        return None;
    }

    let mut terms: Vec<(Poly, Expr)> = Vec::with_capacity(k);
    for t in raw_terms {
        let (p, d) = extract_recip_sqrt_term(t, limits)?;
        if p.is_zero() {
            return None;
        }
        // Only support polynomial radicands `D_i` cleanly here.
        if Poly::from_expr(&d, limits).is_err() {
            return None;
        }
        terms.push((p, d));
    }

    let (r_sq_expr, _) = extract_rhs_sq(other_side)?;

    // Build weight choices `w_i`: (1) `w_i = 1`, (2) `w_i = var_i` if `P_i = 1` and `k == vars.len()`.
    let mut weight_sets: Vec<Vec<Poly>> = vec![vec![Poly::one(); k]];
    if problem.variables.len() == k && terms.iter().all(|(p, _)| p.degree() == 0) {
        weight_sets.push(problem.variables.iter().map(Poly::var).collect());
    }

    for weights in weight_sets {
        let mut s_poly = Poly::zero();
        let mut m_poly = Poly::zero();
        let mut ok = true;
        for (i, (p_i, d_expr)) in terms.iter().enumerate() {
            let Ok(d_poly) = Poly::from_expr(d_expr, limits) else {
                ok = false;
                break;
            };
            let w_i = &weights[i];
            let Ok(pw) = p_i.mul(w_i, limits) else {
                ok = false;
                break;
            };
            let Ok(w2) = w_i.pow(2, limits) else {
                ok = false;
                break;
            };
            let Ok(pw3d) = pw.mul(&w2, limits).and_then(|x| x.mul(&d_poly, limits)) else {
                ok = false;
                break;
            };
            let Ok(ns) = s_poly.add(&pw, limits) else {
                ok = false;
                break;
            };
            let Ok(nm) = m_poly.add(&pw3d, limits) else {
                ok = false;
                break;
            };
            s_poly = ns;
            m_poly = nm;
        }
        if !ok || s_poly.is_zero() || m_poly.is_zero() {
            continue;
        }

        // Reduced radical-free inequality: `S^3 >= R^2 * M` (or `>`).
        let reduced_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: Expr::mk_pow(s_poly.to_expr(), Expr::int(3)),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: Expr::mk_mul(r_sq_expr.clone(), m_poly.to_expr()),
            },
        };
        let SolveOutcome::Proved(reduced_cert) = strategy.solve(&reduced_prob, config) else {
            continue;
        };
        if !reduced_cert.radical_lifts.is_empty() {
            continue;
        }

        if let Some(cert) =
            lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
                assemble_holder_cert(
                    leaf_prob, &terms, &weights, other_side, &s_poly, &m_poly, is_strict,
                    leaf_cert, limits,
                )
            })
        {
            return Some(cert);
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn assemble_holder_cert(
    problem: &Problem,
    terms: &[(Poly, Expr)],
    weights: &[Poly],
    other_side: &Expr,
    s_poly: &Poly,
    m_poly: &Poly,
    is_strict: bool,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Lift all `sqrt(D_i)` on `sum_side` AND any `sqrt(...)` on `other_side`.
    let mut r_vars: Vec<String> = Vec::with_capacity(k);
    let mut r_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut r_eq_steps: Vec<usize> = Vec::with_capacity(k);

    for (i, (_, d_expr)) in terms.iter().enumerate() {
        let d_pos = builder.prove_pos(d_expr)?;
        let rv = format!("__hr{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: d_expr.clone(),
            nonneg_step: d_pos,
            degree: 2,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&rv), r_pos);
        builder.nonneg_steps.insert(Poly::var(&rv), r_pos);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![d_expr.clone()]), r_pos));
        builder.denom_guards.push((Expr::Var(rv.clone()), r_pos));
        r_vars.push(rv);
        r_pos_steps.push(r_pos);
        r_eq_steps.push(r_eq);
    }

    // Lift any radicals appearing in `other_side` (e.g. `sqrt((ab+bc+ca)/(a+b+c))`).
    let mut lifted_other = other_side.clone();
    let mut other_r_eqs: Vec<(Poly, usize)> = Vec::new();
    for (ri, rad) in other_side.sqrt_radicands().into_iter().enumerate() {
        if !builder.guard_all_denominators(&rad) {
            return None;
        }
        let (rn, rd) = Poly::rational_from_expr(&rad, limits).ok()?;
        let rn_expr = rn.to_expr();
        let (nn_step, strict_p) = if let Some(ps) = builder.prove_pos(&rn_expr) {
            (ps, true)
        } else if let Some(ns) = builder.prove_nonneg(&rn_expr) {
            (ns, false)
        } else if let Expr::Pow(base, exp) = &rad
            && exp
                .eval_rational(&std::collections::BTreeMap::new())
                .is_ok_and(|c| c == BigRational::from_integer(BigInt::from(2)))
            && rd == Poly::one()
            && !base.has_radicals()
            && base.denominators().is_empty()
        {
            let sq_s = builder.push_step(L0Rule::SquareNonNeg(base.as_ref().clone()));
            let id_s = builder.push_step(L0Rule::PolyIdentity {
                target: rn_expr.clone(),
                base: Some(sq_s),
                ideal_terms: vec![],
            });
            (id_s, false)
        } else {
            return None;
        };
        let rv = format!("__hro{ri}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: nn_step,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&rv), r_nn);
        if strict_p {
            builder.pos_steps.insert(Poly::var(&rv), r_nn);
        }
        let eq_p = rd
            .mul(&Poly::var(&rv).pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&rn, limits)
            .ok()?;
        other_r_eqs.push((eq_p, r_eq));
        lifted_other = lifted_other.replace_frac_power(&rad, 2, &rv);
    }

    if !builder.guard_all_denominators(&lifted_other) {
        return None;
    }

    // Prove `w_i > 0`, `P_i' >= 0`, `r_i' = w_i * r_i > 0`, `S > 0`, `M > 0`.
    let mut p_prime_polys: Vec<Poly> = Vec::with_capacity(k);
    let mut p_prime_nn: Vec<usize> = Vec::with_capacity(k);
    let mut r_prime_polys: Vec<Poly> = Vec::with_capacity(k);
    let mut r_prime_pos: Vec<usize> = Vec::with_capacity(k);

    for i in 0..k {
        let w_pos = builder.prove_pos(&weights[i].to_expr())?;
        let p_nn = builder.prove_nonneg(&terms[i].0.to_expr())?;
        let pp_poly = terms[i].0.mul(&weights[i], limits).ok()?;
        let pp_nn = if weights[i] == Poly::one() {
            p_nn
        } else {
            builder.push_step(L0Rule::MulNonNeg(p_nn, w_pos))
        };
        let rp_poly = weights[i].mul(&Poly::var(&r_vars[i]), limits).ok()?;
        let rp_pos = if weights[i] == Poly::one() {
            r_pos_steps[i]
        } else {
            builder.push_step(L0Rule::MulPos(w_pos, r_pos_steps[i]))
        };
        p_prime_polys.push(pp_poly);
        p_prime_nn.push(pp_nn);
        r_prime_polys.push(rp_poly);
        r_prime_pos.push(rp_pos);
    }

    let s_pos = builder.prove_pos(&s_poly.to_expr())?;
    let m_pos = builder.prove_pos(&m_poly.to_expr())?;

    // Compute `P = prod r_j'` (`Gt`), `prod_except[i] = prod_{j!=i} r_j'` (`Gt`), and `N_L = sum P_i' * prod_except[i]` (`Gt`).
    let mut prod_r = r_prime_polys[0].clone();
    let mut prod_r_pos = r_prime_pos[0];
    for i in 1..k {
        prod_r = prod_r.mul(&r_prime_polys[i], limits).ok()?;
        prod_r_pos = builder.push_step(L0Rule::MulPos(prod_r_pos, r_prime_pos[i]));
    }

    let mut prod_except_polys: Vec<Poly> = Vec::with_capacity(k);
    let mut prod_except_pos: Vec<usize> = Vec::with_capacity(k);
    let mut nl_poly = Poly::zero();
    let mut nl_nn: Option<usize> = None;
    for i in 0..k {
        let mut pe = Poly::one();
        let mut pe_pos: Option<usize> = None;
        for j in 0..k {
            if j == i {
                continue;
            }
            pe = pe.mul(&r_prime_polys[j], limits).ok()?;
            pe_pos = Some(match pe_pos {
                None => r_prime_pos[j],
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, r_prime_pos[j])),
            });
        }
        let pep = pe_pos?;
        let term_poly = p_prime_polys[i].mul(&pe, limits).ok()?;
        nl_poly = nl_poly.add(&term_poly, limits).ok()?;
        let t_step = builder.push_step(L0Rule::MulNonNeg(p_prime_nn[i], pep));
        nl_nn = Some(match nl_nn {
            None => t_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t_step)),
        });
        prod_except_polys.push(pe);
        prod_except_pos.push(pep);
    }

    // Prove `N_L > 0` (if every `P_i' > 0`, `nl_nn` is already `Gt`; otherwise prove via `builder.prove_pos` if possible).
    let nl_pos = {
        let mut strict_nl: Option<usize> = None;
        let mut all_strict = true;
        for i in 0..k {
            if let Some(pp_pos) = builder.prove_pos(&p_prime_polys[i].to_expr()) {
                let ts = builder.push_step(L0Rule::MulPos(pp_pos, prod_except_pos[i]));
                strict_nl = Some(match strict_nl {
                    None => ts,
                    Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ts)),
                });
            } else {
                all_strict = false;
                break;
            }
        }
        if all_strict {
            strict_nl?
        } else {
            // Fallback: `N_L > 0` may still be provable directly (e.g. `a*b + b*c + c*a > 0`).
            builder.prove_pos(&nl_poly.to_expr())?
        }
    };

    // Inline-expand pure-L0 Hölder identity:
    // `sum_i P_i' * prod_except[i] * (N_L * r_i' + 2 * S * P) * (N_L * r_i' - S * P)^2 >= 0`.
    let sp_poly = s_poly.mul(&prod_r, limits).ok()?;
    let sp_pos = builder.push_step(L0Rule::MulPos(s_pos, prod_r_pos));
    let two_pos = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
    let two_sp_pos = builder.push_step(L0Rule::MulPos(two_pos, sp_pos));

    let mut holder_sum: Option<usize> = None;
    for i in 0..k {
        let nl_ri = nl_poly.mul(&r_prime_polys[i], limits).ok()?;
        let nl_ri_pos = builder.push_step(L0Rule::MulPos(nl_pos, r_prime_pos[i]));
        let lin_pos = builder.push_step(L0Rule::AddNonNeg(nl_ri_pos, two_sp_pos));
        let diff_sq = builder.push_step(L0Rule::SquareNonNeg(
            nl_ri.sub(&sp_poly, limits).ok()?.to_expr(),
        ));
        let t1 = builder.push_step(L0Rule::MulNonNeg(p_prime_nn[i], prod_except_pos[i]));
        let t2 = builder.push_step(L0Rule::MulNonNeg(t1, lin_pos));
        let t3 = builder.push_step(L0Rule::MulNonNeg(t2, diff_sq));
        holder_sum = Some(match holder_sum {
            None => t3,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t3)),
        });
    }
    let holder_sum = holder_sum?;

    // Compute `M_r = sum_i P_i' * (r_i')^2` and rewrite `M_r - M = sum_i P_i' * w_i^2 * (r_i^2 - D_i)`.
    let mut m_r = Poly::zero();
    for i in 0..k {
        let ri2 = r_prime_polys[i].pow(2, limits).ok()?;
        m_r = m_r
            .add(&p_prime_polys[i].mul(&ri2, limits).ok()?, limits)
            .ok()?;
    }

    // Divide `holder_sum == (N_L * P) * (N_L^2 * M_r - S^3 * P^2)` by `N_L * P > 0`.
    let nl_p = nl_poly.mul(&prod_r, limits).ok()?;
    let nl_p_pos = builder.push_step(L0Rule::MulPos(nl_pos, prod_r_pos));
    let nl2 = nl_poly.pow(2, limits).ok()?;
    let p2 = prod_r.pow(2, limits).ok()?;
    let s3 = s_poly.pow(3, limits).ok()?;
    let holder_core_r = nl2
        .mul(&m_r, limits)
        .ok()?
        .sub(&s3.mul(&p2, limits).ok()?, limits)
        .ok()?;
    let holder_id = builder.push_step(L0Rule::PolyIdentity {
        target: nl_p.mul(&holder_core_r, limits).ok()?.to_expr(),
        base: Some(holder_sum),
        ideal_terms: vec![],
    });
    let holder_core_r_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: holder_id,
        pos_factor_step: nl_p_pos,
        quotient: holder_core_r.to_expr(),
    });

    // Replace `M_r` with `M` using `r_i^2 - D_i = 0`!
    let mut ideal_m: Vec<(Expr, usize)> = Vec::with_capacity(k);
    for i in 0..k {
        let w2 = weights[i].pow(2, limits).ok()?;
        let coeff = nl2
            .mul(&p_prime_polys[i], limits)
            .ok()?
            .mul(&w2, limits)
            .ok()?
            .neg();
        ideal_m.push((coeff.to_expr(), r_eq_steps[i]));
    }
    let holder_core_m = nl2
        .mul(m_poly, limits)
        .ok()?
        .sub(&s3.mul(&p2, limits).ok()?, limits)
        .ok()?;
    let holder_core_m_step = builder.push_step(L0Rule::PolyIdentity {
        target: holder_core_m.to_expr(),
        base: Some(holder_core_r_step),
        ideal_terms: ideal_m,
    });

    // Splice `reduced_cert` (`S^3 * d_rsq - n_rsq * M >= 0` or `> 0`) and its homogenization!
    let offset = builder.steps.len();
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for (de, sid) in &reduced_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;

    // Extract `(nr, dr)` of `lifted_other` (where `R = nr / dr`, `dr > 0`, `nr >= 0`).
    let (nr, dr) = Poly::rational_from_expr(&lifted_other, limits).ok()?;
    let dr_pos = if dr == Poly::one() {
        builder.push_step(L0Rule::ConstPos(BigRational::one()))
    } else {
        builder.prove_pos(&dr.to_expr())?
    };
    let dr2_pos = builder.push_step(L0Rule::MulPos(dr_pos, dr_pos));
    let p2_pos = builder.push_step(L0Rule::MulPos(prod_r_pos, prod_r_pos));

    // Scale `holder_core_m_step` by `dr^2` (or `d_rsq`) and combine with `p2 * reduced_concl`!
    // Check `other_side` squared rational form `(n_rsq, d_rsq)` so the denominator matches `reduced_concl`!
    let (r_sq_expr, _) = extract_rhs_sq(other_side)?;
    let (_, d_rsq) = Poly::rational_from_expr(&r_sq_expr, limits).ok()?;
    let d_rsq_pos = if d_rsq == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_rsq.to_expr())?)
    };

    let scaled_holder = if let Some(dp) = d_rsq_pos {
        builder.push_step(L0Rule::MulNonNeg(holder_core_m_step, dp))
    } else {
        holder_core_m_step
    };
    let scaled_reduced = if is_strict {
        builder.push_step(L0Rule::MulPos(p2_pos, reduced_concl))
    } else {
        builder.push_step(L0Rule::MulNonNeg(p2_pos, reduced_concl))
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_holder, scaled_reduced));

    // Now `combined` proves `d_rsq * N_L^2 * M - n_rsq * P^2 * M >= 0` (or `> 0`)!
    // Notice `dr^2 * N_L^2 - nr^2 * P^2` relates to `d_rsq * N_L^2 - n_rsq * P^2` via `other_r_eqs`
    // (when `other_side = sqrt(B_n / B_d)`, `d_rsq = B_d`, `dr = 1`, `nr = __hro0`, `B_d * __hro0^2 - B_n = 0`)!
    // Build `diff_sq_target = (dr * N_L + nr * P) * (dr * N_L - nr * P) * M` (scaled if `d_rsq != dr^2`).
    let mut ideal_rhs: Vec<(Expr, usize)> = Vec::new();
    let (scale_eq, use_dr2) = if other_r_eqs.is_empty() {
        (Poly::one(), true)
    } else if other_r_eqs.len() == 1 && dr == Poly::one() {
        // `d_rsq * N_L^2 * M - n_rsq * P^2 * M + (d_rsq * nr^2 - n_rsq) * P^2 * M` = `d_rsq * M * (N_L^2 - nr^2 * P^2)`!
        //Wait: `other_r_eqs[0]` is `B_d * r^2 - B_n = 0`!
        // Multiply `combined` (which has `B_d * N_L^2 * M - B_n * P^2 * M`) by `1`:
        // `B_d * M * (N_L^2 - r^2 * P^2) = (B_d * N_L^2 * M - B_n * P^2 * M) - P^2 * M * (B_d * r^2 - B_n)`!
        let h_coeff = p2.mul(m_poly, limits).ok()?.neg();
        ideal_rhs.push((h_coeff.to_expr(), other_r_eqs[0].1));
        (d_rsq.clone(), false)
    } else {
        return None;
    };

    let dr_nl = dr.mul(&nl_poly, limits).ok()?;
    let nr_p = nr.mul(&prod_r, limits).ok()?;
    let conj_poly = dr_nl.add(&nr_p, limits).ok()?;
    let diff_poly = dr_nl.sub(&nr_p, limits).ok()?;

    // Prove `conj_poly = dr * N_L + nr * P > 0`!
    let dr_nl_pos = builder.push_step(L0Rule::MulPos(dr_pos, nl_pos));
    let nr_nn = builder.prove_nonneg(&nr.to_expr())?;
    let nr_p_nn = builder.push_step(L0Rule::MulNonNeg(nr_nn, prod_r_pos));
    let conj_pos = builder.push_step(L0Rule::AddNonNeg(dr_nl_pos, nr_p_nn));

    let divisor_poly = if use_dr2 {
        m_poly.mul(&conj_poly, limits).ok()?
    } else {
        scale_eq
            .mul(m_poly, limits)
            .ok()?
            .mul(&conj_poly, limits)
            .ok()?
    };
    let divisor_pos = if use_dr2 {
        builder.push_step(L0Rule::MulPos(m_pos, conj_pos))
    } else if let Some(dp) = d_rsq_pos {
        let dm = builder.push_step(L0Rule::MulPos(dp, m_pos));
        builder.push_step(L0Rule::MulPos(dm, conj_pos))
    } else {
        builder.push_step(L0Rule::MulPos(m_pos, conj_pos))
    };

    // Scale `combined` if `use_dr2` and `dr^2 != d_rsq` (e.g. `d_rsq` was simplified).
    let base_step = if use_dr2 && d_rsq != dr.pow(2, limits).ok()? {
        let _ = dr2_pos;
        return None;
    } else {
        combined
    };

    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: divisor_poly.mul(&diff_poly, limits).ok()?.to_expr(),
        base: Some(base_step),
        ideal_terms: ideal_rhs,
    });
    let diff_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: prod_step,
        pos_factor_step: divisor_pos,
        quotient: diff_poly.to_expr(),
    });

    // Finally, relate `diff_poly = dr * N_L - nr * P` to the exact `target_poly` of `problem.goal`
    // (note `diff_poly` has extra factor `prod_i w_i` when weights != 1!).
    let mut w_prod = Poly::one();
    let mut w_prod_pos: Option<usize> = None;
    for w in weights {
        if *w != Poly::one() {
            let wp = builder.prove_pos(&w.to_expr())?;
            w_prod = w_prod.mul(w, limits).ok()?;
            w_prod_pos = Some(match w_prod_pos {
                None => wp,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, wp)),
            });
        }
    }

    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        lifted_lhs = lifted_lhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        lifted_rhs = lifted_rhs.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    let (gln, gld) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (grn, grd) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let raw_goal = gln
        .mul(&grd, limits)
        .ok()?
        .sub(&grn.mul(&gld, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_goal,
        RelOp::Le | RelOp::Lt => raw_goal.neg(),
        _ => return None,
    };

    let concl = if diff_poly == target_poly {
        diff_step
    } else if let Some(wpp) = w_prod_pos {
        let p_id = builder.push_step(L0Rule::PolyIdentity {
            target: w_prod.mul(&target_poly, limits).ok()?.to_expr(),
            base: Some(diff_step),
            ideal_terms: vec![],
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: p_id,
            pos_factor_step: wpp,
            quotient: target_poly.to_expr(),
        })
    } else {
        builder.push_step(L0Rule::PolyIdentity {
            target: target_poly.to_expr(),
            base: Some(diff_step),
            ideal_terms: vec![],
        })
    };

    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Cauchy-Schwarz upper-bound prover for `sum_i (P_i / sqrt(D_i)) <= R` (or `< R`).
/// Reduces to the radical-free rational inequality `(sum w_i) * (sum P_i^2 / (w_i * D_i)) <= R^2`
/// for weights `w_i = 1` or `w_i = P_i`.
pub fn prove_recip_radical_upper_via_cauchy(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=4).contains(&k) {
        return None;
    }

    let mut terms: Vec<(Poly, Expr)> = Vec::with_capacity(k);
    for t in raw_terms {
        let (p, d) = extract_recip_sqrt_term(t, limits)?;
        if p.is_zero() || Poly::from_expr(&d, limits).is_err() {
            return None;
        }
        terms.push((p, d));
    }

    let (r_sq_expr, _) = extract_rhs_sq(other_side)?;

    // Try weights: (1) `w_i = P_i` (when non-constant — solves `a/sqrt(3a+2b+c) + ... <= sqrt((a+b+c)/2)`!),
    // (2) `w_i = 1`.
    let mut weight_sets: Vec<Vec<Poly>> = Vec::new();
    if terms.iter().any(|(p, _)| p.degree() >= 1) {
        weight_sets.push(terms.iter().map(|(p, _)| p.clone()).collect());
    }
    weight_sets.push(vec![Poly::one(); k]);

    for weights in weight_sets {
        let mut w_sum_poly = Poly::zero();
        for w in &weights {
            w_sum_poly = w_sum_poly.add(w, limits).ok()?;
        }
        // Build `sum_i P_i^2 / (w_i * D_i)` (simplify `P_i^2 / P_i = P_i` when `w_i == P_i`!).
        let mut frac_terms: Vec<Expr> = Vec::with_capacity(k);
        for i in 0..k {
            let (p_i, d_expr) = &terms[i];
            let w_i = &weights[i];
            let term_expr = if w_i == p_i {
                Expr::mk_div(p_i.to_expr(), d_expr.clone())
            } else if *w_i == Poly::one() {
                Expr::mk_div(Expr::mk_pow(p_i.to_expr(), Expr::int(2)), d_expr.clone())
            } else {
                Expr::mk_div(
                    Expr::mk_pow(p_i.to_expr(), Expr::int(2)),
                    Expr::mk_mul(w_i.to_expr(), d_expr.clone()),
                )
            };
            frac_terms.push(term_expr);
        }
        let mut rat_sum = frac_terms[0].clone();
        for ft in &frac_terms[1..] {
            rat_sum = Expr::mk_add(rat_sum, ft.clone());
        }
        let reduced_lhs = Expr::mk_mul(w_sum_poly.to_expr(), rat_sum);
        let reduced_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: reduced_lhs,
                op: if is_strict { RelOp::Lt } else { RelOp::Le },
                rhs: r_sq_expr.clone(),
            },
        };
        let SolveOutcome::Proved(reduced_cert) = strategy.solve(&reduced_prob, config) else {
            continue;
        };
        if !reduced_cert.radical_lifts.is_empty() {
            continue;
        }

        if let Some(cert) =
            lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
                assemble_cauchy_upper_cert(
                    leaf_prob,
                    &terms,
                    &weights,
                    other_side,
                    &r_sq_expr,
                    &w_sum_poly,
                    is_strict,
                    leaf_cert,
                    limits,
                )
            })
        {
            return Some(cert);
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn assemble_cauchy_upper_cert(
    problem: &Problem,
    terms: &[(Poly, Expr)],
    weights: &[Poly],
    other_side: &Expr,
    r_sq_expr: &Expr,
    w_sum_poly: &Poly,
    is_strict: bool,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let mut r_vars: Vec<String> = Vec::with_capacity(k);
    let mut r_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut r_eq_steps: Vec<usize> = Vec::with_capacity(k);
    let mut d_polys: Vec<Poly> = Vec::with_capacity(k);

    for (i, (_, d_expr)) in terms.iter().enumerate() {
        let d_pos = builder.prove_pos(d_expr)?;
        let d_poly = Poly::from_expr(d_expr, limits).ok()?;
        let rv = format!("__cr{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: d_expr.clone(),
            nonneg_step: d_pos,
            degree: 2,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&rv), r_pos);
        builder.nonneg_steps.insert(Poly::var(&rv), r_pos);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![d_expr.clone()]), r_pos));
        builder.denom_guards.push((Expr::Var(rv.clone()), r_pos));
        r_vars.push(rv);
        r_pos_steps.push(r_pos);
        r_eq_steps.push(r_eq);
        d_polys.push(d_poly);
    }

    // Lift any radicals on `other_side` (handles `sqrt(B)`, `(1/sqrt(2))*sqrt(a+b+c)`, etc.).
    let mut lifted_other = other_side.clone();
    let mut other_r_eqs: Vec<(Poly, usize)> = Vec::new();
    for (ri, rad) in other_side.sqrt_radicands().into_iter().enumerate() {
        if !builder.guard_all_denominators(&rad) {
            return None;
        }
        let (rn, rd) = Poly::rational_from_expr(&rad, limits).ok()?;
        let rn_expr = rn.to_expr();
        let (nn_step, strict_p) = if let Some(ps) = builder.prove_pos(&rn_expr) {
            (ps, true)
        } else if let Some(ns) = builder.prove_nonneg(&rn_expr) {
            (ns, false)
        } else if let Expr::Pow(base, exp) = &rad
            && exp
                .eval_rational(&std::collections::BTreeMap::new())
                .is_ok_and(|c| c == BigRational::from_integer(BigInt::from(2)))
            && rd == Poly::one()
            && !base.has_radicals()
            && base.denominators().is_empty()
        {
            let sq_s = builder.push_step(L0Rule::SquareNonNeg(base.as_ref().clone()));
            let id_s = builder.push_step(L0Rule::PolyIdentity {
                target: rn_expr.clone(),
                base: Some(sq_s),
                ideal_terms: vec![],
            });
            (id_s, false)
        } else {
            return None;
        };
        let rv = format!("__cro{ri}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: nn_step,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&rv), r_nn);
        if strict_p {
            builder.pos_steps.insert(Poly::var(&rv), r_nn);
        }
        let eq_p = rd
            .mul(&Poly::var(&rv).pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&rn, limits)
            .ok()?;
        other_r_eqs.push((eq_p, r_eq));
        lifted_other = lifted_other.replace_frac_power(&rad, 2, &rv);
    }
    if !builder.guard_all_denominators(&lifted_other) {
        return None;
    }

    // Prove `w_i > 0` and build `W_prod`, `P = prod r_j`, `N_L = sum P_i * prod_{j!=i} r_j`.
    let mut w_pos_steps: Vec<usize> = Vec::with_capacity(k);
    for w in weights {
        w_pos_steps.push(builder.prove_pos(&w.to_expr())?);
    }
    let mut prod_r = Poly::var(&r_vars[0]);
    let mut prod_r_pos = r_pos_steps[0];
    let mut w_prod = weights[0].clone();
    let mut w_prod_pos = w_pos_steps[0];
    for i in 1..k {
        prod_r = prod_r.mul(&Poly::var(&r_vars[i]), limits).ok()?;
        prod_r_pos = builder.push_step(L0Rule::MulPos(prod_r_pos, r_pos_steps[i]));
        w_prod = w_prod.mul(&weights[i], limits).ok()?;
        w_prod_pos = builder.push_step(L0Rule::MulPos(w_prod_pos, w_pos_steps[i]));
    }

    // Inline-expand Cauchy-Schwarz:
    // `sum_{i<j} (w_i * P_j * r_i - w_j * P_i * r_j)^2 * prod_{m!=i,j} (w_m * r_m^2) >= 0`
    // which equals `W * sum_j (P_j^2 * prod_{m!=j} (w_m * r_m^2)) - W_prod * N_L^2`.
    let mut cs_sum: Option<usize> = None;
    for i in 0..k {
        for j in (i + 1)..k {
            let ri = Poly::var(&r_vars[i]);
            let rj = Poly::var(&r_vars[j]);
            let diff = weights[i]
                .mul(&terms[j].0, limits)
                .ok()?
                .mul(&ri, limits)
                .ok()?
                .sub(
                    &weights[j]
                        .mul(&terms[i].0, limits)
                        .ok()?
                        .mul(&rj, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let mut t = builder.push_step(L0Rule::SquareNonNeg(diff.to_expr()));
            for m in 0..k {
                if m == i || m == j {
                    continue;
                }
                t = builder.push_step(L0Rule::MulNonNeg(t, w_pos_steps[m]));
                let rm2 = builder.push_step(L0Rule::MulPos(r_pos_steps[m], r_pos_steps[m]));
                t = builder.push_step(L0Rule::MulNonNeg(t, rm2));
            }
            cs_sum = Some(match cs_sum {
                None => t,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
    }
    let cs_sum = cs_sum?;

    // Splice `reduced_cert` (`n_rsq * prod_D_red - d_rsq * W * num_rat_sum >= 0`)!
    let offset = builder.steps.len();
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for (de, sid) in &reduced_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;

    // Check `reduced_concl` polynomial matches `n_rsq * D_red - d_rsq * W * N_red`.
    // Note: if `w_i == P_i`, `D_red = prod D_j`, whereas `cs_sum` has `W_prod = prod P_j`!
    // Multiply `reduced_concl` by `W_prod` (when `w_i == P_i`, `W_prod` cancels `P_i` in numerator!) or `1`!
    let (n_rsq, d_rsq) = Poly::rational_from_expr(r_sq_expr, limits).ok()?;
    let d_rsq_pos = if d_rsq == Poly::one() {
        None
    } else {
        Some(builder.prove_pos(&d_rsq.to_expr())?)
    };

    let all_w_eq_p = (0..k).all(|i| weights[i] == terms[i].0);
    let scaled_cs = if let Some(dp) = d_rsq_pos {
        builder.push_step(L0Rule::MulNonNeg(cs_sum, dp))
    } else {
        cs_sum
    };
    let scaled_red = if all_w_eq_p {
        if is_strict {
            builder.push_step(L0Rule::MulPos(reduced_concl, w_prod_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(reduced_concl, w_prod_pos))
        }
    } else {
        reduced_concl
    };
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_cs, scaled_red));

    // Compute `N_L = sum P_i * prod_{j!=i} r_j`.
    let mut nl_poly = Poly::zero();
    for (i, (ti, _)) in terms.iter().enumerate() {
        let mut pe = Poly::one();
        for (j, rv) in r_vars.iter().enumerate() {
            if j != i {
                pe = pe.mul(&Poly::var(rv), limits).ok()?;
            }
        }
        nl_poly = nl_poly.add(&ti.mul(&pe, limits).ok()?, limits).ok()?;
    }

    // Rewrite `r_m^2` -> `D_m` in `cs_sum` using `r_eq_steps`!
    // Exact difference: `d_rsq * W * sum_j P_j^2 * prod_{m!=j} (w_m * r_m^2) - d_rsq * W * sum_j P_j^2 * prod_{m!=j} (w_m * D_m)`
    // Telescope `prod_{m!=j} r_m^2 - prod_{m!=j} D_m = sum_{m!=j} (r_m^2 - D_m) * (prod_{t<m, t!=j} D_t) * (prod_{t>m, t!=j} r_t^2)`!
    let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
    let mut r_eq_coeffs: Vec<Poly> = vec![Poly::zero(); k];
    for (j, (tj, _)) in terms.iter().enumerate() {
        let pj2 = tj.pow(2, limits).ok()?;
        let mut w_except_j = Poly::one();
        for (m, wm) in weights.iter().enumerate() {
            if m != j {
                w_except_j = w_except_j.mul(wm, limits).ok()?;
            }
        }
        let base_j = d_rsq
            .mul(w_sum_poly, limits)
            .ok()?
            .mul(&pj2, limits)
            .ok()?
            .mul(&w_except_j, limits)
            .ok()?;
        for (m, rc) in r_eq_coeffs.iter_mut().enumerate() {
            if m == j {
                continue;
            }
            let mut prefix = Poly::one();
            for (t, dt) in d_polys.iter().enumerate() {
                if t == j || t >= m {
                    continue;
                }
                prefix = prefix.mul(dt, limits).ok()?;
            }
            let mut suffix = Poly::one();
            for (t, rv) in r_vars.iter().enumerate() {
                if t == j || t <= m {
                    continue;
                }
                let rt2 = Poly::var(rv).pow(2, limits).ok()?;
                suffix = suffix.mul(&rt2, limits).ok()?;
            }
            let coeff = base_j
                .mul(&prefix, limits)
                .ok()?
                .mul(&suffix, limits)
                .ok()?
                .neg();
            *rc = rc.add(&coeff, limits).ok()?;
        }
    }
    // Also rewrite `prod D_j` in `n_rsq * W_prod * prod D_j` to `n_rsq * W_prod * P^2`!
    // `P^2 - prod D_j = sum_m (r_m^2 - D_m) * (prod_{t<m} D_t) * (prod_{t>m} r_t^2)`!
    let n_rsq_w = n_rsq.mul(&w_prod, limits).ok()?;
    for m in 0..k {
        let mut prefix = Poly::one();
        for dt in &d_polys[..m] {
            prefix = prefix.mul(dt, limits).ok()?;
        }
        let mut suffix = Poly::one();
        for rv in &r_vars[m + 1..] {
            let rt2 = Poly::var(rv).pow(2, limits).ok()?;
            suffix = suffix.mul(&rt2, limits).ok()?;
        }
        let coeff = n_rsq_w
            .mul(&prefix, limits)
            .ok()?
            .mul(&suffix, limits)
            .ok()?;
        r_eq_coeffs[m] = r_eq_coeffs[m].add(&coeff, limits).ok()?;
    }
    for (m, c) in r_eq_coeffs.into_iter().enumerate() {
        if !c.is_zero() {
            ideal_terms.push((c.to_expr(), r_eq_steps[m]));
        }
    }

    // Now `combined + ideal_terms == W_prod * (n_rsq * P^2 - d_rsq * N_L^2)`!
    let p2 = prod_r.pow(2, limits).ok()?;
    let nl2 = nl_poly.pow(2, limits).ok()?;
    let core_sq = n_rsq
        .mul(&p2, limits)
        .ok()?
        .sub(&d_rsq.mul(&nl2, limits).ok()?, limits)
        .ok()?;
    let id_step = builder.push_step(L0Rule::PolyIdentity {
        target: w_prod.mul(&core_sq, limits).ok()?.to_expr(),
        base: Some(combined),
        ideal_terms,
    });
    let core_sq_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: id_step,
        pos_factor_step: w_prod_pos,
        quotient: core_sq.to_expr(),
    });

    // Factor `n_rsq * P^2 - d_rsq * N_L^2` into `(nr * P + dr * N_L) * (nr * P - dr * N_L)`
    // (modulo `other_r_eqs` if `other_side` had square roots like `(1/sqrt(2)) * sqrt(a+b+c)`!).
    let (nr, dr) = Poly::rational_from_expr(&lifted_other, limits).ok()?;
    let nr_p = nr.mul(&prod_r, limits).ok()?;
    let dr_nl = dr.mul(&nl_poly, limits).ok()?;
    let conj_poly = nr_p.add(&dr_nl, limits).ok()?;
    let diff_poly = nr_p.sub(&dr_nl, limits).ok()?;

    // Prove `conj_poly > 0`!
    let nr_pos = builder.prove_pos(&nr.to_expr())?;
    let nr_p_pos = builder.push_step(L0Rule::MulPos(nr_pos, prod_r_pos));
    let dr_pos = if dr == Poly::one() {
        builder.push_step(L0Rule::ConstPos(BigRational::one()))
    } else {
        builder.prove_pos(&dr.to_expr())?
    };
    let mut nl_nn_step: Option<usize> = None;
    for (i, (ti, _)) in terms.iter().enumerate() {
        let p_nn = builder.prove_nonneg(&ti.to_expr())?;
        let mut ts = p_nn;
        for (j, &rp) in r_pos_steps.iter().enumerate() {
            if j != i {
                ts = builder.push_step(L0Rule::MulNonNeg(ts, rp));
            }
        }
        nl_nn_step = Some(match nl_nn_step {
            None => ts,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ts)),
        });
    }
    let dr_nl_nn = builder.push_step(L0Rule::MulNonNeg(dr_pos, nl_nn_step?));
    let conj_pos = builder.push_step(L0Rule::AddNonNeg(nr_p_pos, dr_nl_nn));

    // Match `conj_poly * diff_poly = nr^2 * P^2 - dr^2 * N_L^2` with `core_sq = n_rsq * P^2 - d_rsq * N_L^2`!
    let mut rhs_ideal: Vec<(Expr, usize)> = Vec::new();
    let target_factor = conj_poly.mul(&diff_poly, limits).ok()?;
    let gap = target_factor.sub(&core_sq, limits).ok()?;
    if !gap.is_zero() {
        // Simple 1- or 2-radical rewrite for `other_r_eqs` (e.g., `r_k^2 - 2 = 0`, `r_B^2 - (a+b+c) = 0`)!
        if other_r_eqs.len() == 1 {
            // Try `P^2` or `-N_L^2` as ideal multiplier.
            let eq0 = &other_r_eqs[0].0;
            if gap == p2.mul(eq0, limits).ok()? {
                rhs_ideal.push((p2.to_expr(), other_r_eqs[0].1));
            } else if gap == nl2.mul(eq0, limits).ok()?.neg() {
                rhs_ideal.push((nl2.neg().to_expr(), other_r_eqs[0].1));
            } else {
                return None;
            }
        } else if other_r_eqs.len() == 2 {
            // e.g. `(1/sqrt(2)) * sqrt(a+b+c)`: `nr = __cro1`, `dr = __cro0`,
            // `nr^2 * P^2 - dr^2 * N_L^2 - (B * P^2 - k * N_L^2) = P^2 * (__cro1^2 - B) - N_L^2 * (__cro0^2 - k)`!
            let eq0 = &other_r_eqs[0].0;
            let eq1 = &other_r_eqs[1].0;
            let try_a = p2
                .mul(eq1, limits)
                .ok()?
                .sub(&nl2.mul(eq0, limits).ok()?, limits)
                .ok()?;
            let try_b = p2
                .mul(eq0, limits)
                .ok()?
                .sub(&nl2.mul(eq1, limits).ok()?, limits)
                .ok()?;
            if gap == try_a {
                rhs_ideal.push((p2.to_expr(), other_r_eqs[1].1));
                rhs_ideal.push((nl2.neg().to_expr(), other_r_eqs[0].1));
            } else if gap == try_b {
                rhs_ideal.push((p2.to_expr(), other_r_eqs[0].1));
                rhs_ideal.push((nl2.neg().to_expr(), other_r_eqs[1].1));
            } else {
                return None;
            }
        } else {
            return None;
        }
    }

    let factor_step = builder.push_step(L0Rule::PolyIdentity {
        target: target_factor.to_expr(),
        base: Some(core_sq_step),
        ideal_terms: rhs_ideal,
    });
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: factor_step,
        pos_factor_step: conj_pos,
        quotient: diff_poly.to_expr(),
    });

    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Squaring Lift for `L >= R` / `L <= R` / `L > R` / `L < R` where one side is
/// radical-free and the other side has a square-root factor (e.g. `3*sqrt(3)/4`, `9*sqrt(2)/4`,
/// `sqrt(3)*a*b*c`, `sqrt(3)*sqrt(a*b*c*(a+b+c))`, `1/sqrt(10)`).
/// Squares both sides into a 100% radical-free inequality, solves via `strategy`, and divides
/// out `L + R > 0` via `DivPosFactor` in pure L0!
pub fn prove_via_square_lift(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let lhs_rad = problem.goal.lhs.has_radicals();
    let rhs_rad = problem.goal.rhs.has_radicals();
    // Apply when:
    // (a) exactly one side has radicals and squares cleanly to a radical-free expression, OR
    // (b) neither side has radicals, there is a degree-2 equality constraint (e.g. `ab+bc+ca = 1` or `a^2+b^2+c^2 = 1`),
    //     and `lhs` and `rhs` have opposite homogeneous parity (so squaring makes both even-degree for Upgrade A!).
    let parity_deg2_lift = if !lhs_rad && !rhs_rad {
        let has_deg2_eq = problem.assumptions.iter().any(|a| {
            a.op == RelOp::Eq
                && a.lhs.denominators().is_empty()
                && a.rhs.denominators().is_empty()
                && Poly::from_expr(&a.lhs, limits).is_ok_and(|p| p.is_homogeneous() == Some(2))
                && Poly::from_expr(&a.rhs, limits).is_ok_and(|p| p.degree() == 0)
        });
        if has_deg2_eq
            && let (Ok((n1, d1)), Ok((n2, d2))) = (
                Poly::rational_from_expr(&problem.goal.lhs, limits),
                Poly::rational_from_expr(&problem.goal.rhs, limits),
            )
            && let (Some(dn1), Some(dd1), Some(dn2), Some(dd2)) = (
                n1.is_homogeneous(),
                d1.is_homogeneous(),
                n2.is_homogeneous(),
                d2.is_homogeneous(),
            )
        {
            let deg_l = dn1 as i32 - dd1 as i32;
            let deg_r = dn2 as i32 - dd2 as i32;
            (deg_l - deg_r).abs() % 2 == 1
        } else {
            false
        }
    } else {
        false
    };
    if !lhs_rad && !rhs_rad && !parity_deg2_lift {
        if let Some(cert) = prove_via_parity_rearrange(problem, strategy, config, limits) {
            return Some(cert);
        }
        return None;
    }
    let (lhs_sq, _) = extract_rhs_sq(&problem.goal.lhs)?;
    let (rhs_sq, _) = extract_rhs_sq(&problem.goal.rhs)?;
    if lhs_sq.has_radicals() || rhs_sq.has_radicals() {
        return None;
    }

    let sq_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs_sq,
            op: problem.goal.op,
            rhs: rhs_sq,
        },
    };
    let SolveOutcome::Proved(sq_cert) = strategy.solve(&sq_prob, config) else {
        return None;
    };
    if !sq_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_case_split_cert(problem, &sq_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_square_lift_cert(leaf_prob, &sq_prob, leaf_cert, strategy, config, limits)
    })
}

/// Parity rearrangement for polynomial goals under a degree-2 equality constraint
/// (e.g., `a*b + b*c + c*a = 1` or `a^2 + b^2 + c^2 = 1`).
/// Splits the target `lhs - rhs` (negated for `<=`/`<`) into `even_part + odd_part >= 0`,
/// tests `A >= B` where `(A, B)` is `(even_part, -odd_part)` or `(odd_part, -even_part)`,
/// proves `A >= 0` and `B >= 0` explicitly in L0, solves `A^2 >= B^2` (purely even degree),
/// and applies `NonNegSquareDiff` + `PolyIdentity` to certify the original goal.
fn prove_via_parity_rearrange(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !problem.goal.lhs.denominators().is_empty() || !problem.goal.rhs.denominators().is_empty() {
        return None;
    }
    let has_deg2_eq = problem.assumptions.iter().any(|a| {
        a.op == RelOp::Eq
            && a.lhs.denominators().is_empty()
            && a.rhs.denominators().is_empty()
            && Poly::from_expr(&a.lhs, limits).is_ok_and(|p| p.is_homogeneous() == Some(2))
            && Poly::from_expr(&a.rhs, limits).is_ok_and(|p| p.degree() == 0)
    });
    if !has_deg2_eq {
        return None;
    }
    let lp = Poly::from_expr(&problem.goal.lhs, limits).ok()?;
    let rp = Poly::from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = lp.sub(&rp, limits).ok()?;
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw,
        RelOp::Le | RelOp::Lt => raw.neg(),
        _ => return None,
    };
    if target.num_terms() > 64 || target.degree() > 6 {
        return None;
    }
    let mut even_terms = std::collections::BTreeMap::new();
    let mut odd_terms = std::collections::BTreeMap::new();
    for (m, c) in target.terms() {
        if m.degree() % 2 == 0 {
            even_terms.insert(m.clone(), c.clone());
        } else {
            odd_terms.insert(m.clone(), c.clone());
        }
    }
    if even_terms.is_empty() || odd_terms.is_empty() {
        return None;
    }
    let even_p = Poly::from_terms(even_terms);
    let odd_p = Poly::from_terms(odd_terms);

    for (a_poly, b_poly) in [(&even_p, &odd_p.neg()), (&odd_p, &even_p.neg())] {
        let mut probe = CertBuilder::new(limits);
        probe.seed_assumptions(problem);
        let a_expr = a_poly.to_expr();
        let b_expr = b_poly.to_expr();
        if probe.prove_nonneg(&a_expr).is_none() || probe.prove_nonneg(&b_expr).is_none() {
            continue;
        }
        let a_sq = a_poly.mul(a_poly, limits).ok()?;
        let b_sq = b_poly.mul(b_poly, limits).ok()?;
        let sq_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: a_sq.to_expr(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: b_sq.to_expr(),
            },
        };
        let SolveOutcome::Proved(sq_cert) = strategy.solve(&sq_prob, config) else {
            continue;
        };
        if !sq_cert.radical_lifts.is_empty()
            || sq_cert.homogenization.is_some()
            || sq_cert.case_split.is_some()
            || !sq_cert.denom_guards.is_empty()
        {
            continue;
        }
        if sq_prob.check_proof(&sq_cert, limits).is_err() {
            continue;
        }
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        let lhs_nn = builder.prove_nonneg(&a_expr)?;
        let rhs_nn = builder.prove_nonneg(&b_expr)?;
        let offset = builder.steps.len();
        for r in &sq_cert.steps {
            builder.push_step(proof::relocate::shift_rule(r, offset));
        }
        let sq_diff = offset + sq_cert.conclusion;
        let diff_step = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nn,
            rhs_nonneg: rhs_nn,
            sq_diff,
        });
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(diff_step),
            ideal_terms: vec![],
        });
        let cert = builder.finish(concl);
        if problem.check_proof(&cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

fn assemble_square_lift_cert(
    problem: &Problem,
    sq_prob: &Problem,
    sq_cert: &ProofCert,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Lift all square roots in the radical side!
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    let mut r_eqs: Vec<(Poly, usize)> = Vec::new();
    let rads: Vec<Expr> = problem
        .goal
        .lhs
        .sqrt_radicands()
        .into_iter()
        .chain(problem.goal.rhs.sqrt_radicands())
        .collect();
    if rads.len() > 4 {
        return None;
    }
    for (ri, rad) in rads.into_iter().enumerate() {
        if !builder.guard_all_denominators(&rad) {
            return None;
        }
        let (rn, rd) = Poly::rational_from_expr(&rad, limits).ok()?;
        let rn_expr = rn.to_expr();
        let (nn_step, strict_p) = if let Some(ps) = builder.prove_pos(&rn_expr) {
            (ps, true)
        } else if let Some(ns) = builder.prove_nonneg(&rn_expr) {
            (ns, false)
        } else if let Expr::Pow(base, exp) = &rad
            && exp
                .eval_rational(&std::collections::BTreeMap::new())
                .is_ok_and(|c| c == BigRational::from_integer(BigInt::from(2)))
            && rd == Poly::one()
            && !base.has_radicals()
            && base.denominators().is_empty()
        {
            let sq_s = builder.push_step(L0Rule::SquareNonNeg(base.as_ref().clone()));
            let id_s = builder.push_step(L0Rule::PolyIdentity {
                target: rn_expr.clone(),
                base: Some(sq_s),
                ideal_terms: vec![],
            });
            (id_s, false)
        } else {
            return None;
        };
        let rv = format!("__sqr{ri}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad.clone(),
            nonneg_step: nn_step,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&rv), r_nn);
        if strict_p {
            builder.pos_steps.insert(Poly::var(&rv), r_nn);
            builder
                .denom_guards
                .push((Expr::Call("sqrt".into(), vec![rad.clone()]), r_nn));
            builder.denom_guards.push((Expr::Var(rv.clone()), r_nn));
        }
        let eq_p = rd
            .mul(&Poly::var(&rv).pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&rn, limits)
            .ok()?;
        r_eqs.push((eq_p, r_eq));
        lifted_lhs = lifted_lhs.replace_frac_power(&rad, 2, &rv);
        lifted_rhs = lifted_rhs.replace_frac_power(&rad, 2, &rv);
    }

    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }
    if !builder.guard_all_denominators(&lifted_lhs) || !builder.guard_all_denominators(&lifted_rhs)
    {
        return None;
    }

    // Splice `sq_cert`!
    let offset = builder.steps.len();
    let homogenization = sq_cert.homogenization.as_ref().map(|h| Homogenization {
        scale_sum: h.scale_sum.clone(),
        pos_sum_step: h.pos_sum_step.map(|s| s + offset),
        check_origin: h.check_origin,
    });
    for (de, sid) in &sq_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    for rule in &sq_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    let sq_concl = sq_cert.conclusion + offset;

    // Build `nl*dr + nr*dl > 0` and `nl*dr - nr*dl`!
    let (nl, dl) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let a_poly = nl.mul(&dr, limits).ok()?;
    let b_poly = nr.mul(&dl, limits).ok()?;
    let conj_poly = a_poly.add(&b_poly, limits).ok()?;
    let diff_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => a_poly.sub(&b_poly, limits).ok()?,
        RelOp::Le | RelOp::Lt => b_poly.sub(&a_poly, limits).ok()?,
        _ => return None,
    };
    let conj_pos = builder.prove_pos(&conj_poly.to_expr());
    let nonneg_pair = if conj_pos.is_none() {
        let (big_p, small_p) = match problem.goal.op {
            RelOp::Ge | RelOp::Gt => (&a_poly, &b_poly),
            RelOp::Le | RelOp::Lt => (&b_poly, &a_poly),
            _ => return None,
        };
        let big_nn = if let Some(s) = builder.prove_nonneg(&big_p.to_expr()) {
            s
        } else if !big_p.to_expr().has_radicals()
            && !big_p
                .to_expr()
                .free_vars()
                .iter()
                .any(|v| v.starts_with("__sqr"))
        {
            let nn_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: big_p.to_expr(),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                },
            };
            let mut sub_cfg = config.clone();
            sub_cfg.max_multistep_depth = 0;
            let nn_cert = if let Some(sc) = crate::sos::prove_inequality_sos(
                &nn_prob,
                sub_cfg.max_multiplier_degree,
                sub_cfg.max_sos_degree,
                sub_cfg.max_sos_vars,
                limits,
            ) {
                sc
            } else if let SolveOutcome::Proved(sc) = strategy.solve(&nn_prob, &sub_cfg) {
                sc
            } else {
                return None;
            };
            if nn_cert.case_split.is_some()
                || nn_cert.homogenization.is_some()
                || !nn_cert.radical_lifts.is_empty()
            {
                return None;
            }
            let off2 = builder.steps.len();
            for (de, sid) in &nn_cert.denom_guards {
                builder.denom_guards.push((de.clone(), sid + off2));
            }
            for rule in &nn_cert.steps {
                builder.push_step(shift_rule(rule, off2));
            }
            nn_cert.conclusion + off2
        } else {
            return None;
        };
        let small_nn = builder.prove_nonneg(&small_p.to_expr())?;
        Some((big_nn, small_nn))
    } else {
        None
    };

    // Compute exact `sq_target` proved by `sq_concl` and check `conj * diff - sq_target` modulo `r_eqs`!
    let (snl, sdl) = Poly::rational_from_expr(&sq_prob.goal.lhs, limits).ok()?;
    let (snr, sdr) = Poly::rational_from_expr(&sq_prob.goal.rhs, limits).ok()?;
    let sq_raw = snl
        .mul(&sdr, limits)
        .ok()?
        .sub(&snr.mul(&sdl, limits).ok()?, limits)
        .ok()?;
    let sq_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => sq_raw,
        RelOp::Le | RelOp::Lt => sq_raw.neg(),
        _ => return None,
    };

    let want_prod = conj_poly.mul(&diff_poly, limits).ok()?;
    let gap = want_prod.sub(&sq_target, limits).ok()?;
    let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
    if !gap.is_zero() {
        // Reduce `gap` using `r_eqs`: `r_i^2 = rn_i / rd_i`!
        let a2 = a_poly.pow(2, limits).ok()?;
        let b2 = b_poly.pow(2, limits).ok()?;
        let _ = (a2, b2);
        // Simple monomial-free reduction: divide `gap` by `r_eqs[0]` (and `r_eqs[1]` if 2 rads)
        // by checking exact substitution of `r_i^2` in `want_prod`!
        let mut rem = gap.clone();
        for (ri, (eq_p, eq_step)) in r_eqs.iter().enumerate() {
            let rv = &builder.radical_lifts[ri].var;
            let (q, next_rem) = div_rem_by_r_sq(&rem, eq_p, rv, limits)?;
            if !q.is_zero() {
                ideal_terms.push((q.to_expr(), *eq_step));
            }
            rem = next_rem;
        }
        if !rem.is_zero() {
            return None;
        }
    }

    let prod_step = builder.push_step(L0Rule::PolyIdentity {
        target: want_prod.to_expr(),
        base: Some(sq_concl),
        ideal_terms,
    });
    let concl = if let Some(cp) = conj_pos {
        builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: cp,
            quotient: diff_poly.to_expr(),
        })
    } else if let Some((lhs_nn, rhs_nn)) = nonneg_pair {
        builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nn,
            rhs_nonneg: rhs_nn,
            sq_diff: prod_step,
        })
    } else {
        return None;
    };
    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Divide `poly` by `eq_p = rd * r^2 - rn` (where `rd` is a non-zero constant) with respect to `r^2`.
fn div_rem_by_r_sq(
    poly: &Poly,
    eq_p: &Poly,
    r_var: &str,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    // Extract leading coefficient `rd` of `r^2` in `eq_p` (must be a non-zero constant!).
    let r2_mon = expr::Monomial::from_powers([(r_var.to_string(), 2u32)].into_iter().collect());
    let rd = eq_p.terms().get(&r2_mon)?.clone();
    if rd.is_zero() {
        return None;
    }
    let mut rem = poly.clone();
    let mut quot = Poly::zero();
    for _ in 0..8 {
        let mut step_q = Poly::zero();
        for (m, c) in rem.terms() {
            let e = m.powers().get(r_var).copied().unwrap_or(0);
            if e >= 2 {
                let mut new_p = m.powers().clone();
                if e == 2 {
                    new_p.remove(r_var);
                } else {
                    new_p.insert(r_var.to_string(), e - 2);
                }
                let mut term = Poly::constant(c / &rd);
                for (v, &pe) in &new_p {
                    term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
                }
                step_q = step_q.add(&term, limits).ok()?;
            }
        }
        if step_q.is_zero() {
            break;
        }
        quot = quot.add(&step_q, limits).ok()?;
        let sub_p = step_q.mul(eq_p, limits).ok()?;
        rem = rem.sub(&sub_p, limits).ok()?;
    }
    Some((quot, rem))
}

#[allow(dead_code)]
fn exact_div_by_r_sq(poly: &Poly, eq_p: &Poly, r_var: &str, limits: PolyLimits) -> Option<Poly> {
    let (q, rem) = div_rem_by_r_sq(poly, eq_p, r_var, limits)?;
    if rem.is_zero() { Some(q) } else { None }
}

/// Extract `(radicand, degree)` if `e` is `sqrt(A)` (`deg=2`) or `A^(1/3)` (`deg=3`).
fn extract_pure_root(e: &Expr) -> Option<(Expr, u32)> {
    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 => Some((args[0].clone(), 2)),
        Expr::Pow(base, exp) => {
            if let Ok(r) = exp.eval_rational(&std::collections::BTreeMap::new())
                && r == BigRational::new(BigInt::from(1), BigInt::from(3))
            {
                return Some((base.as_ref().clone(), 3));
            }
            None
        }
        _ => None,
    }
}

/// Pure-L0 6th-power lift for `sqrt(A) <= B^(1/3)` / `B^(1/3) >= sqrt(A)` (and strict):
/// Reduces to the radical-free polynomial inequality `A^3 <= B^2` (`B^2 - A^3 >= 0`),
/// proved via `strategy.solve` (including Buffalo Way `CaseSplitCert`!), and compiles back
/// using `r2^6 - r1^6 = (r2 - r1) * (r2^5 + r2^4*r1 + r2^3*r1^2 + r2^2*r1^3 + r2*r1^4 + r1^5)`
/// + `NonNegSquareDiff` + `RadicalLift(deg=2, deg=3)`!
pub fn prove_via_sixth_power_lift(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    let (a_expr, d_l) = extract_pure_root(&problem.goal.lhs)?;
    let (b_expr, d_r) = extract_pure_root(&problem.goal.rhs)?;
    if !((d_l == 2 && d_r == 3) || (d_l == 3 && d_r == 2)) {
        return None;
    }
    if a_expr.has_radicals() || b_expr.has_radicals() {
        return None;
    }
    // Raise both sides to the 6th power: `lhs^6 op rhs^6`.
    let lhs6 = Expr::mk_pow(a_expr.clone(), Expr::int(if d_l == 2 { 3 } else { 2 }));
    let rhs6 = Expr::mk_pow(b_expr.clone(), Expr::int(if d_r == 2 { 3 } else { 2 }));
    let sixth_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs6,
            op: problem.goal.op,
            rhs: rhs6,
        },
    };
    let sixth_cert =
        if let Some(bc) = crate::buffalo::prove_via_buffalo_way(&sixth_prob, false, limits) {
            bc
        } else if let SolveOutcome::Proved(sc) = strategy.solve(&sixth_prob, config) {
            sc
        } else {
            return None;
        };
    if !sixth_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_case_split_cert(problem, &sixth_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_sixth_power_leaf(leaf_prob, leaf_cert, &a_expr, d_l, &b_expr, d_r, limits)
    })
}

fn assemble_sixth_power_leaf(
    problem: &Problem,
    sixth_cert: &ProofCert,
    a_expr: &Expr,
    d_l: u32,
    b_expr: &Expr,
    d_r: u32,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if sixth_cert.homogenization.is_some() {
        return None;
    }
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(a_expr) || !builder.guard_all_denominators(b_expr) {
        return None;
    }
    let (an, ad) = Poly::rational_from_expr(a_expr, limits).ok()?;
    let (bn, bd) = Poly::rational_from_expr(b_expr, limits).ok()?;
    let ad_pos = builder.prove_pos(&ad.to_expr())?;
    let bd_pos = builder.prove_pos(&bd.to_expr())?;
    let a_nn = builder.prove_nonneg(&an.to_expr())?;
    let b_nn = builder.prove_nonneg(&bn.to_expr())?;

    // Lift `r_l = (a_expr)^(1/d_l)` and `r_r = (b_expr)^(1/d_r)`.
    let lift_l = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__r6l".to_string(),
        radicand: a_expr.clone(),
        nonneg_step: a_nn,
        degree: d_l,
    });
    let rl_nn = builder.push_step(L0Rule::RadicalNonNeg(lift_l));
    let rl_eq = builder.push_step(L0Rule::RadicalEq(lift_l));

    let lift_r = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "__r6r".to_string(),
        radicand: b_expr.clone(),
        nonneg_step: b_nn,
        degree: d_r,
    });
    let rr_nn = builder.push_step(L0Rule::RadicalNonNeg(lift_r));
    let rr_eq = builder.push_step(L0Rule::RadicalEq(lift_r));

    // Replay `sixth_cert.steps` directly into `builder` (same assumptions!).
    let mut remap = Vec::with_capacity(sixth_cert.steps.len());
    for rule in &sixth_cert.steps {
        let nid = match rule {
            L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(x, y) => builder.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y])),
            L0Rule::MulNonNeg(x, y) => builder.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y])),
            L0Rule::MulPos(x, y) => builder.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
            L0Rule::WeakenGtToGe(x) => builder.push_step(L0Rule::WeakenGtToGe(remap[*x])),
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
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.clone(),
            }),
            _ => return None,
        };
        remap.push(nid);
    }
    let sixth_concl = remap[sixth_cert.conclusion];

    // `sixth_concl` proves `(big_num^p - small_num^q) >= 0` cleared by `ad^p_l * bd^p_r`.
    // Using `ad * rl^{d_l} - an = 0` and `bd * rr^{d_r} - bn = 0`:
    // Let `(hi_v, hi_nn, lo_v, lo_nn)` be `(rl, rl_nn, rr, rr_nn)` for `Ge` or reversed for `Le`.
    let (hi_v, hi_nn, lo_v, lo_nn) = match problem.goal.op {
        RelOp::Ge => ("__r6l", rl_nn, "__r6r", rr_nn),
        RelOp::Le => ("__r6r", rr_nn, "__r6l", rl_nn),
        _ => return None,
    };
    let p_hi = Poly::var(hi_v);
    let p_lo = Poly::var(lo_v);
    // Step 1: prove `hi^6 - lo^6 >= 0` from `sixth_concl` via `PolyIdentity` modulo `rl_eq, rr_eq` and `DivPosFactor` on `ad^{p_l} * bd^{p_r}`!
    let p_l = if d_l == 2 { 3u32 } else { 2u32 };
    let p_r = if d_r == 2 { 3u32 } else { 2u32 };
    let mut denom_p = Poly::one();
    let mut denom_s = builder.push_step(L0Rule::ConstPos(BigRational::one()));
    for _ in 0..p_l {
        denom_p = denom_p.mul(&ad, limits).ok()?;
        denom_s = builder.push_step(L0Rule::MulPos(denom_s, ad_pos));
    }
    for _ in 0..p_r {
        denom_p = denom_p.mul(&bd, limits).ok()?;
        denom_s = builder.push_step(L0Rule::MulPos(denom_s, bd_pos));
    }

    // Exact ideal quotients:
    // `ad^{p_l} * rl^6 - an^{p_l} = (ad * rl^{d_l} - an) * sum_{j=0}^{p_l-1} (ad*rl^{d_l})^j * an^{p_l-1-j}`
    let build_geom = |base_a: &Poly, base_b: &Poly, k: u32| -> Option<Poly> {
        let mut g = Poly::zero();
        for j in 0..k {
            let t = base_a
                .pow(j, limits)
                .ok()?
                .mul(&base_b.pow(k - 1 - j, limits).ok()?, limits)
                .ok()?;
            g = g.add(&t, limits).ok()?;
        }
        Some(g)
    };
    let ad_rl = ad
        .mul(&Poly::var("__r6l").pow(d_l, limits).ok()?, limits)
        .ok()?;
    let bd_rr = bd
        .mul(&Poly::var("__r6r").pow(d_r, limits).ok()?, limits)
        .ok()?;
    let q_l = build_geom(&ad_rl, &an, p_l)?
        .mul(&bd.pow(p_r, limits).ok()?, limits)
        .ok()?;
    let q_r = build_geom(&bd_rr, &bn, p_r)?
        .mul(&ad.pow(p_l, limits).ok()?, limits)
        .ok()?;
    let (ql_signed, qr_signed) = match problem.goal.op {
        RelOp::Ge => (q_l, q_r.neg()),
        RelOp::Le => (q_l.neg(), q_r),
        _ => return None,
    };
    let hi6_minus_lo6 = p_hi
        .pow(6, limits)
        .ok()?
        .sub(&p_lo.pow(6, limits).ok()?, limits)
        .ok()?;
    let scaled_diff = denom_p.mul(&hi6_minus_lo6, limits).ok()?;
    let scaled_step = builder.push_step(L0Rule::PolyIdentity {
        target: scaled_diff.to_expr(),
        base: Some(sixth_concl),
        ideal_terms: vec![(ql_signed.to_expr(), rl_eq), (qr_signed.to_expr(), rr_eq)],
    });
    let diff6_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: scaled_step,
        pos_factor_step: denom_s,
        quotient: hi6_minus_lo6.to_expr(),
    });

    // Step 2: `hi^6 - lo^6 = (hi^3)^2 - (lo^3)^2 >= 0` -> `NonNegSquareDiff` -> `hi^3 - lo^3 >= 0`!
    let hi2 = builder.push_step(L0Rule::MulNonNeg(hi_nn, hi_nn));
    let hi3 = builder.push_step(L0Rule::MulNonNeg(hi2, hi_nn));
    let lo2 = builder.push_step(L0Rule::MulNonNeg(lo_nn, lo_nn));
    let lo3 = builder.push_step(L0Rule::MulNonNeg(lo2, lo_nn));
    let diff3_step = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: hi3,
        rhs_nonneg: lo3,
        sq_diff: diff6_step,
    });

    // Step 3: `hi >= 0, lo >= 0, hi^3 - lo^3 >= 0` -> `NonNegSquareDiff` (k=3) -> `hi - lo >= 0`!
    // Works cleanly even for nonstrict `a, b, c >= 0` where `hi = lo = 0` is attained on the boundary!
    let concl = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: hi_nn,
        rhs_nonneg: lo_nn,
        sq_diff: diff3_step,
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

// ---------------------------------------------------------------------------
// StepEnv Composable Subgoal & Pure-L0 Replay Exports
// ---------------------------------------------------------------------------

fn parse_optional_weights(
    weights: Option<&[String]>,
    k: usize,
    limits: PolyLimits,
) -> Option<Option<Vec<Poly>>> {
    match weights {
        None => Some(None),
        Some(ws) => {
            if ws.len() != k {
                return None;
            }
            let mut out = Vec::with_capacity(k);
            for w_str in ws {
                let e = expr::parse(w_str).ok()?;
                let p = Poly::from_expr(&e, limits).ok()?;
                if p.is_zero() {
                    return None;
                }
                out.push(p);
            }
            Some(Some(out))
        }
    }
}

pub(crate) type RecipRadHolderPlan = (
    Problem,
    Vec<(Poly, Expr)>,
    Vec<Poly>,
    Expr,
    Poly,
    Poly,
    bool,
);

pub(crate) fn step_build_recip_radical_holder(
    problem: &Problem,
    weights: Option<&[String]>,
    limits: PolyLimits,
) -> Option<RecipRadHolderPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    let mut terms: Vec<(Poly, Expr)> = Vec::with_capacity(k);
    for t in raw_terms {
        let (p, d) = extract_recip_sqrt_term(t, limits)?;
        if p.is_zero() || Poly::from_expr(&d, limits).is_err() {
            return None;
        }
        terms.push((p, d));
    }

    let (r_sq_expr, _) = extract_rhs_sq(other_side)?;
    let chosen_weights = match parse_optional_weights(weights, k, limits)? {
        Some(ws) => ws,
        None => vec![Poly::one(); k],
    };

    let mut s_poly = Poly::zero();
    let mut m_poly = Poly::zero();
    for (i, (p_i, d_expr)) in terms.iter().enumerate() {
        let d_poly = Poly::from_expr(d_expr, limits).ok()?;
        let w_i = &chosen_weights[i];
        let pw = p_i.mul(w_i, limits).ok()?;
        let w2 = w_i.pow(2, limits).ok()?;
        let pw3d = pw
            .mul(&w2, limits)
            .and_then(|x| x.mul(&d_poly, limits))
            .ok()?;
        s_poly = s_poly.add(&pw, limits).ok()?;
        m_poly = m_poly.add(&pw3d, limits).ok()?;
    }
    if s_poly.is_zero() || m_poly.is_zero() {
        return None;
    }

    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: Expr::mk_pow(s_poly.to_expr(), Expr::int(3)),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::mk_mul(r_sq_expr, m_poly.to_expr()),
        },
    };
    Some((
        reduced_prob,
        terms,
        chosen_weights,
        other_side.clone(),
        s_poly,
        m_poly,
        is_strict,
    ))
}

pub(crate) fn step_compose_recip_radical_holder(
    problem: &Problem,
    weights: Option<&[String]>,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (_, terms, chosen_weights, other_side, s_poly, m_poly, is_strict) =
        step_build_recip_radical_holder(problem, weights, limits)?;
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_holder_cert(
            leaf_prob,
            &terms,
            &chosen_weights,
            &other_side,
            &s_poly,
            &m_poly,
            is_strict,
            leaf_cert,
            limits,
        )
    })
}

pub(crate) type RecipRadCauchyPlan = (
    Problem,
    Vec<(Poly, Expr)>,
    Vec<Poly>,
    Expr,
    Expr,
    Poly,
    bool,
);

pub(crate) fn step_build_recip_radical_cauchy(
    problem: &Problem,
    weights: Option<&[String]>,
    limits: PolyLimits,
) -> Option<RecipRadCauchyPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Lt | RelOp::Gt);
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=6).contains(&k) {
        return None;
    }

    let mut terms: Vec<(Poly, Expr)> = Vec::with_capacity(k);
    for t in raw_terms {
        let (p, d) = extract_recip_sqrt_term(t, limits)?;
        if p.is_zero() || Poly::from_expr(&d, limits).is_err() {
            return None;
        }
        terms.push((p, d));
    }

    let (r_sq_expr, _) = extract_rhs_sq(other_side)?;
    let chosen_weights = match parse_optional_weights(weights, k, limits)? {
        Some(ws) => ws,
        None => {
            if terms.iter().any(|(p, _)| p.degree() >= 1) {
                terms.iter().map(|(p, _)| p.clone()).collect()
            } else {
                vec![Poly::one(); k]
            }
        }
    };

    let mut w_sum_poly = Poly::zero();
    for w in &chosen_weights {
        w_sum_poly = w_sum_poly.add(w, limits).ok()?;
    }
    let mut frac_terms: Vec<Expr> = Vec::with_capacity(k);
    for i in 0..k {
        let (p_i, d_expr) = &terms[i];
        let w_i = &chosen_weights[i];
        let term_expr = if w_i == p_i {
            Expr::mk_div(p_i.to_expr(), d_expr.clone())
        } else if *w_i == Poly::one() {
            Expr::mk_div(Expr::mk_pow(p_i.to_expr(), Expr::int(2)), d_expr.clone())
        } else {
            Expr::mk_div(
                Expr::mk_pow(p_i.to_expr(), Expr::int(2)),
                Expr::mk_mul(w_i.to_expr(), d_expr.clone()),
            )
        };
        frac_terms.push(term_expr);
    }
    let rat_sum = frac_terms.into_iter().reduce(Expr::mk_add)?;
    let reduced_lhs = Expr::mk_mul(w_sum_poly.to_expr(), rat_sum);
    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: reduced_lhs,
            op: if is_strict { RelOp::Lt } else { RelOp::Le },
            rhs: r_sq_expr.clone(),
        },
    };
    Some((
        reduced_prob,
        terms,
        chosen_weights,
        other_side.clone(),
        r_sq_expr,
        w_sum_poly,
        is_strict,
    ))
}

pub(crate) fn step_compose_recip_radical_cauchy(
    problem: &Problem,
    weights: Option<&[String]>,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (_, terms, chosen_weights, other_side, r_sq_expr, w_sum_poly, is_strict) =
        step_build_recip_radical_cauchy(problem, weights, limits)?;
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_cauchy_upper_cert(
            leaf_prob,
            &terms,
            &chosen_weights,
            &other_side,
            &r_sq_expr,
            &w_sum_poly,
            is_strict,
            leaf_cert,
            limits,
        )
    })
}

pub(crate) fn step_build_square_lift(problem: &Problem) -> Option<Problem> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (lhs_sq, _) = extract_rhs_sq(&problem.goal.lhs)?;
    let (rhs_sq, _) = extract_rhs_sq(&problem.goal.rhs)?;
    if lhs_sq.has_radicals() || rhs_sq.has_radicals() {
        return None;
    }
    Some(Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs_sq,
            op: problem.goal.op,
            rhs: rhs_sq,
        },
    })
}

pub(crate) fn step_compose_square_lift(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let sq_prob = step_build_square_lift(problem)?;
    let min_cfg = ProverConfig {
        max_counterexample_samples: 0,
        max_multiplier_degree: 1,
        max_sos_degree: 4,
        max_sos_vars: 4,
        max_multistep_depth: 0,
        ..Default::default()
    };
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_square_lift_cert(
            leaf_prob,
            &sq_prob,
            leaf_cert,
            &crate::MinimalLeafStrategy,
            &min_cfg,
            limits,
        )
    })
}

pub(crate) fn step_build_sixth_power_lift(
    problem: &Problem,
) -> Option<(Problem, Expr, u32, Expr, u32)> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    let (a_expr, d_l) = extract_pure_root(&problem.goal.lhs)?;
    let (b_expr, d_r) = extract_pure_root(&problem.goal.rhs)?;
    if !((d_l == 2 && d_r == 3) || (d_l == 3 && d_r == 2)) {
        return None;
    }
    if a_expr.has_radicals() || b_expr.has_radicals() {
        return None;
    }
    let lhs6 = Expr::mk_pow(a_expr.clone(), Expr::int(if d_l == 2 { 3 } else { 2 }));
    let rhs6 = Expr::mk_pow(b_expr.clone(), Expr::int(if d_r == 2 { 3 } else { 2 }));
    let sixth_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs6,
            op: problem.goal.op,
            rhs: rhs6,
        },
    };
    Some((sixth_prob, a_expr, d_l, b_expr, d_r))
}

pub(crate) fn step_compose_sixth_power_lift(
    problem: &Problem,
    child_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    let (_, a_expr, d_l, b_expr, d_r) = step_build_sixth_power_lift(problem)?;
    lift_case_split_cert(problem, child_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_sixth_power_leaf(leaf_prob, leaf_cert, &a_expr, d_l, &b_expr, d_r, limits)
    })
}

/// Pure-L0 Hölder prover for `sum_i (P_i / D_i^(1/3)) >= R` (or `R <= sum ...`), `k in 2..=4`.
pub fn prove_recip_cuberoot_via_holder(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    if other_side.has_radicals() {
        return None;
    }
    let (r_num, r_den) = Poly::rational_from_expr(other_side, limits).ok()?;

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=4).contains(&k) {
        return None;
    }
    let mut terms: Vec<(Poly, Expr, Poly)> = Vec::with_capacity(k);
    for t in raw_terms {
        let (p, d_expr) = extract_recip_cbrt_term(t, limits)?;
        if p.is_zero() {
            return None;
        }
        let d_poly = Poly::from_expr(&d_expr, limits).ok()?;
        terms.push((p, d_expr, d_poly));
    }

    let mut s_poly = Poly::zero();
    let mut b_poly = Poly::zero();
    for (p, _, d_poly) in &terms {
        s_poly = s_poly.add(p, limits).ok()?;
        b_poly = b_poly.add(&p.mul(d_poly, limits).ok()?, limits).ok()?;
    }
    if s_poly.is_zero() || b_poly.is_zero() {
        return None;
    }

    let reduced_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: Expr::mk_mul(
                Expr::mk_pow(s_poly.to_expr(), Expr::int(4)),
                Expr::mk_pow(r_den.to_expr(), Expr::int(3)),
            ),
            op: RelOp::Ge,
            rhs: Expr::mk_mul(
                Expr::mk_pow(r_num.to_expr(), Expr::int(3)),
                b_poly.to_expr(),
            ),
        },
    };
    let reduced_cert = if let Some(c) = crate::sos::prove_inequality_sos_no_homog(
        &reduced_prob,
        config.max_multiplier_degree,
        config.max_sos_degree,
        config.max_sos_vars,
        limits,
    ) {
        c
    } else if let Some(c) = crate::sparse_sos::prove_via_symmetry_sos(&reduced_prob, limits) {
        c
    } else if let Some(c) = crate::sparse_sos::prove_via_chordal_sos(&reduced_prob, limits) {
        c
    } else if let SolveOutcome::Proved(c) = strategy.solve(&reduced_prob, config) {
        c
    } else {
        return None;
    };
    if !reduced_cert.radical_lifts.is_empty() || reduced_cert.homogenization.is_some() {
        return None;
    }
    lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
        assemble_recip_cuberoot_leaf(
            leaf_prob, leaf_cert, &terms, &r_num, &r_den, &s_poly, &b_poly, limits,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn assemble_recip_cuberoot_leaf(
    problem: &Problem,
    reduced_cert: &ProofCert,
    terms: &[(Poly, Expr, Poly)],
    r_num: &Poly,
    r_den: &Poly,
    s_poly: &Poly,
    b_poly: &Poly,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let other_side = match problem.goal.op {
        RelOp::Ge => &problem.goal.rhs,
        RelOp::Le => &problem.goal.lhs,
        _ => return None,
    };
    if !builder.guard_all_denominators(other_side) {
        return None;
    }
    let mut t_vars: Vec<String> = Vec::with_capacity(k);
    let mut t_pos: Vec<usize> = Vec::with_capacity(k);
    let mut t_eqs: Vec<usize> = Vec::with_capacity(k);
    let mut p_pos: Vec<usize> = Vec::with_capacity(k);
    for (i, (p, d_expr, _)) in terms.iter().enumerate() {
        let pp = builder
            .prove_pos(&p.to_expr())
            .or_else(|| builder.prove_nonneg(&p.to_expr()))?;
        let dp = builder.prove_pos(d_expr)?;
        let tv = format!("__hc{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: tv.clone(),
            radicand: d_expr.clone(),
            nonneg_step: dp,
            degree: 3,
        });
        let t_p = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let t_e = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&tv), t_p);
        builder.nonneg_steps.insert(Poly::var(&tv), t_p);
        builder.denom_guards.push((
            Expr::mk_pow(d_expr.clone(), Expr::mk_div(Expr::int(1), Expr::int(3))),
            t_p,
        ));
        builder.denom_guards.push((Expr::Var(tv.clone()), t_p));
        t_vars.push(tv);
        t_pos.push(t_p);
        t_eqs.push(t_e);
        p_pos.push(pp);
    }

    let mut q_poly = Poly::one();
    let mut q_pos_step = t_pos[0];
    for i in 0..k {
        q_poly = q_poly.mul(&Poly::var(&t_vars[i]), limits).ok()?;
        if i > 0 {
            q_pos_step = builder.push_step(L0Rule::MulPos(q_pos_step, t_pos[i]));
        }
    }
    let mut a_num_poly = Poly::zero();
    let mut c_poly = Poly::zero();
    let mut a_num_nn: Option<usize> = None;
    let mut c_nn: Option<usize> = None;
    for i in 0..k {
        let mut prod_other = Poly::one();
        let mut prod_other_step: Option<usize> = None;
        for j in 0..k {
            if j != i {
                prod_other = prod_other.mul(&Poly::var(&t_vars[j]), limits).ok()?;
                prod_other_step = Some(match prod_other_step {
                    None => t_pos[j],
                    Some(prev) => builder.push_step(L0Rule::MulPos(prev, t_pos[j])),
                });
            }
        }
        let term_a = terms[i].0.mul(&prod_other, limits).ok()?;
        a_num_poly = a_num_poly.add(&term_a, limits).ok()?;
        let ta_step = builder.push_step(L0Rule::MulNonNeg(p_pos[i], prod_other_step?));
        a_num_nn = Some(match a_num_nn {
            None => ta_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ta_step)),
        });

        let term_c = terms[i].0.mul(&Poly::var(&t_vars[i]), limits).ok()?;
        c_poly = c_poly.add(&term_c, limits).ok()?;
        let tc_step = builder.push_step(L0Rule::MulNonNeg(p_pos[i], t_pos[i]));
        c_nn = Some(match c_nn {
            None => tc_step,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, tc_step)),
        });
    }
    let a_num_nn = a_num_nn?;
    let c_nn = c_nn?;
    let b_pos = builder.prove_pos(&b_poly.to_expr())?;
    let s_nn = builder
        .prove_pos(&s_poly.to_expr())
        .or_else(|| builder.prove_nonneg(&s_poly.to_expr()))?;
    let r_den_pos = builder.prove_pos(&r_den.to_expr())?;
    let r_num_nn = builder
        .prove_pos(&r_num.to_expr())
        .or_else(|| builder.prove_nonneg(&r_num.to_expr()))?;

    let mut c1_step: Option<usize> = None;
    let mut c2_step: Option<usize> = None;
    for i in 0..k {
        for j in (i + 1)..k {
            let pij = builder.push_step(L0Rule::MulNonNeg(p_pos[i], p_pos[j]));
            let mut rest_step: Option<usize> = None;
            for (m_idx, &tm) in t_pos.iter().enumerate() {
                if m_idx != i && m_idx != j {
                    rest_step = Some(match rest_step {
                        None => tm,
                        Some(prev) => builder.push_step(L0Rule::MulPos(prev, tm)),
                    });
                }
            }
            let w_ij = match rest_step {
                None => pij,
                Some(rs) => builder.push_step(L0Rule::MulNonNeg(pij, rs)),
            };
            let sq1 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::Var(t_vars[i].clone()),
                Expr::Var(t_vars[j].clone()),
            )));
            let t1 = builder.push_step(L0Rule::MulNonNeg(w_ij, sq1));
            c1_step = Some(match c1_step {
                None => t1,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t1)),
            });

            let sq2 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::mk_pow(Expr::Var(t_vars[i].clone()), Expr::int(2)),
                Expr::mk_pow(Expr::Var(t_vars[j].clone()), Expr::int(2)),
            )));
            let t2 = builder.push_step(L0Rule::MulNonNeg(w_ij, sq2));
            c2_step = Some(match c2_step {
                None => t2,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t2)),
            });
        }
    }
    let c1_ge = {
        let target = a_num_poly
            .mul(&c_poly, limits)
            .ok()?
            .sub(
                &q_poly.mul(&s_poly.pow(2, limits).ok()?, limits).ok()?,
                limits,
            )
            .ok()?;
        builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(c1_step?),
            ideal_terms: vec![],
        })
    };

    let c2_ge = {
        let target = a_num_poly
            .mul(b_poly, limits)
            .ok()?
            .sub(
                &q_poly.mul(&c_poly.pow(2, limits).ok()?, limits).ok()?,
                limits,
            )
            .ok()?;
        let mut ideal = Vec::with_capacity(k);
        for i in 0..k {
            let h_i = a_num_poly.mul(&terms[i].0, limits).ok()?.neg();
            ideal.push((h_i.to_expr(), t_eqs[i]));
        }
        builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(c2_step?),
            ideal_terms: ideal,
        })
    };

    let ac_nn = builder.push_step(L0Rule::MulNonNeg(a_num_nn, c_nn));
    let s2_nn = builder.push_step(L0Rule::MulNonNeg(s_nn, s_nn));
    let qs2_nn = builder.push_step(L0Rule::MulNonNeg(q_pos_step, s2_nn));
    let ac_plus_qs2 = builder.push_step(L0Rule::AddNonNeg(ac_nn, qs2_nn));
    let sq_c1 = builder.push_step(L0Rule::MulNonNeg(c1_ge, ac_plus_qs2));
    let q_sq_c1 = builder.push_step(L0Rule::MulNonNeg(q_pos_step, sq_c1));
    let a2_nn = builder.push_step(L0Rule::MulNonNeg(a_num_nn, a_num_nn));
    let a2_c2 = builder.push_step(L0Rule::MulNonNeg(a2_nn, c2_ge));
    let holder_ge = builder.push_step(L0Rule::AddNonNeg(a2_c2, q_sq_c1));

    let offset = builder.steps.len();
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for rule in &reduced_cert.steps {
        builder.push_step(shift_rule(rule, offset));
    }
    for (g_expr, g_step) in &reduced_cert.denom_guards {
        builder.denom_guards.push((g_expr.clone(), g_step + offset));
    }
    let red_concl = reduced_cert.conclusion + offset;

    let r_den2 = builder.push_step(L0Rule::MulPos(r_den_pos, r_den_pos));
    let r_den3 = builder.push_step(L0Rule::MulPos(r_den2, r_den_pos));
    let q2_pos = builder.push_step(L0Rule::MulPos(q_pos_step, q_pos_step));
    let q3_pos = builder.push_step(L0Rule::MulPos(q2_pos, q_pos_step));
    let lhs_part = builder.push_step(L0Rule::MulNonNeg(r_den3, holder_ge));
    let rhs_part = builder.push_step(L0Rule::MulNonNeg(q3_pos, red_concl));
    let total_prod = builder.push_step(L0Rule::AddNonNeg(lhs_part, rhs_part));

    let lhs_cubed_base = a_num_poly.mul(r_den, limits).ok()?;
    let rhs_cubed_base = q_poly.mul(r_num, limits).ok()?;
    let cube_diff = lhs_cubed_base
        .pow(3, limits)
        .ok()?
        .sub(&rhs_cubed_base.pow(3, limits).ok()?, limits)
        .ok()?;
    let cube_diff_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: total_prod,
        pos_factor_step: b_pos,
        quotient: cube_diff.to_expr(),
    });

    let lhs_base_nn = builder.push_step(L0Rule::MulNonNeg(a_num_nn, r_den_pos));
    let rhs_base_nn = builder.push_step(L0Rule::MulNonNeg(q_pos_step, r_num_nn));
    let concl_raw = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: lhs_base_nn,
        rhs_nonneg: rhs_base_nn,
        sq_diff: cube_diff_step,
    });
    let goal_poly = lhs_cubed_base.sub(&rhs_cubed_base, limits).ok()?;
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_poly.to_expr(),
        base: Some(concl_raw),
        ideal_terms: vec![],
    });
    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn extract_recip_cbrt_term(e: &Expr, limits: PolyLimits) -> Option<(Poly, Expr)> {
    match e {
        Expr::Div(num, den) => {
            if num.has_radicals() {
                return None;
            }
            if let Expr::Pow(base, exp) = den.as_ref()
                && !base.has_radicals()
                && exp
                    .eval_rational(&std::collections::BTreeMap::new())
                    .is_ok_and(|c| c == BigRational::new(BigInt::from(1), BigInt::from(3)))
            {
                let p = Poly::from_expr(num, limits).ok()?;
                return Some((p, base.as_ref().clone()));
            }
            None
        }
        Expr::Mul(a, b) => {
            if !a.has_radicals()
                && let Some((p, d)) = extract_recip_cbrt_term(b, limits)
            {
                let pa = Poly::from_expr(a, limits).ok()?;
                return Some((pa.mul(&p, limits).ok()?, d));
            }
            if !b.has_radicals()
                && let Some((p, d)) = extract_recip_cbrt_term(a, limits)
            {
                let pb = Poly::from_expr(b, limits).ok()?;
                return Some((pb.mul(&p, limits).ok()?, d));
            }
            None
        }
        _ => None,
    }
}
