//! Pure-L0 Rational Radical Envelope Engine (`rad_env.rs`).
//!
//! For inequalities containing sums of `C_i * sqrt(E_i)` or `C_i / sqrt(E_i)` (with rational
//! `E_i = N_i / D_i > 0` and `C_i > 0`), replaces each `sqrt(E_i)` with a tight pure-L0
//! rational AM-GM envelope parameterized by a positive rational/linear function `T_i > 0`:
//!
//! - Lower bound on `sqrt(E_i)`:  `sqrt(E_i) >= 2 * T_i * N_i / (N_i + D_i * T_i^2)`
//!   (L0 proof: `D_i * r_i * (r_i - T_i)^2 >= 0` modulo `D_i * r_i^2 - N_i = 0`).
//! - Upper bound on `sqrt(E_i)`:  `sqrt(E_i) <= (N_i + D_i * T_i^2) / (2 * T_i * D_i)`
//!   (L0 proof: `D_i * (r_i - T_i)^2 >= 0` modulo `D_i * r_i^2 - N_i = 0`).
//! - Lower bound on `1/sqrt(E_i)`: `1/sqrt(E_i) >= 2 * T_i * D_i / (N_i + D_i * T_i^2)`
//!   (L0 proof: `D_i * (r_i - T_i)^2 >= 0` modulo `D_i * r_i^2 - N_i = 0`).
//! - Upper bound on `1/sqrt(E_i)`: `1/sqrt(E_i) <= (N_i + D_i * T_i^2) / (2 * T_i * N_i)`
//!   (L0 proof: `D_i * r_i * (r_i - T_i)^2 >= 0` modulo `D_i * r_i^2 - N_i = 0`).
//!
//! Candidate `T_i` expressions are generated from exact first-order Taylor linearization at
//! `(1, ..., 1)` and symmetric blends, pre-filtered in < 0.2 ms via numerical counterexample
//! sampling before calling the radical-free solver.

use crate::counterexample::find_counterexample;
use crate::holder::lift_case_split_cert;
use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use proof::CertBuilder;
use proof::relocate::shift_rule;
use std::collections::BTreeMap;
use verify::{Homogenization, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

#[derive(Debug, Clone)]
struct SqrtTerm {
    /// Positive rational coefficient `C_i = c_num / c_den` multiplying `sqrt(E_i)` or `1/sqrt(E_i)`.
    c_expr: Expr,
    /// Radicand `E_i = n_i / d_i`.
    radicand: Expr,
    n_poly: Poly,
    d_poly: Poly,
    /// True if `C_i / sqrt(E_i)`, false if `C_i * sqrt(E_i)`.
    is_recip: bool,
}

fn flatten_add<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Add(a, b) => {
            flatten_add(a, out);
            flatten_add(b, out);
        }
        _ => out.push(e),
    }
}

fn is_sqrt_call(e: &Expr) -> Option<&Expr> {
    if let Expr::Call(name, args) = e
        && name == "sqrt"
        && args.len() == 1
        && !args[0].has_radicals()
    {
        return Some(&args[0]);
    }
    None
}

/// Extract `(C_expr, radicand, is_recip)` from a single additive term.
fn extract_sqrt_term(e: &Expr, limits: PolyLimits) -> Option<SqrtTerm> {
    // Direct `sqrt(E)`
    if let Some(rad) = is_sqrt_call(e) {
        let (n_poly, d_poly) = Poly::rational_from_expr(rad, limits).ok()?;
        return Some(SqrtTerm {
            c_expr: Expr::int(1),
            radicand: rad.clone(),
            n_poly,
            d_poly,
            is_recip: false,
        });
    }
    match e {
        Expr::Mul(a, b) => {
            if !a.has_radicals()
                && let Some(mut t) = extract_sqrt_term(b, limits)
            {
                t.c_expr = Expr::mk_mul(a.as_ref().clone(), t.c_expr);
                return Some(t);
            }
            if !b.has_radicals()
                && let Some(mut t) = extract_sqrt_term(a, limits)
            {
                t.c_expr = Expr::mk_mul(t.c_expr, b.as_ref().clone());
                return Some(t);
            }
            None
        }
        Expr::Div(num, den) => {
            if !num.has_radicals() {
                if let Some(rad) = is_sqrt_call(den) {
                    let (n_poly, d_poly) = Poly::rational_from_expr(rad, limits).ok()?;
                    return Some(SqrtTerm {
                        c_expr: num.as_ref().clone(),
                        radicand: rad.clone(),
                        n_poly,
                        d_poly,
                        is_recip: true,
                    });
                }
                // `num / (Q * sqrt(E))`
                if let Expr::Mul(da, db) = den.as_ref() {
                    if !da.has_radicals()
                        && let Some(rad) = is_sqrt_call(db)
                    {
                        let (n_poly, d_poly) = Poly::rational_from_expr(rad, limits).ok()?;
                        return Some(SqrtTerm {
                            c_expr: Expr::mk_div(num.as_ref().clone(), da.as_ref().clone()),
                            radicand: rad.clone(),
                            n_poly,
                            d_poly,
                            is_recip: true,
                        });
                    }
                    if !db.has_radicals()
                        && let Some(rad) = is_sqrt_call(da)
                    {
                        let (n_poly, d_poly) = Poly::rational_from_expr(rad, limits).ok()?;
                        return Some(SqrtTerm {
                            c_expr: Expr::mk_div(num.as_ref().clone(), db.as_ref().clone()),
                            radicand: rad.clone(),
                            n_poly,
                            d_poly,
                            is_recip: true,
                        });
                    }
                }
            } else if !den.has_radicals()
                && let Some(mut t) = extract_sqrt_term(num, limits)
            {
                t.c_expr = Expr::mk_div(t.c_expr, den.as_ref().clone());
                return Some(t);
            }
            None
        }
        _ => None,
    }
}

/// Exact rational square root if `q = (a/b)^2` with `a, b > 0`.
fn exact_rat_sqrt(q: &BigRational) -> Option<BigRational> {
    if !q.is_positive() {
        return None;
    }
    let n = q.numer();
    let d = q.denom();
    let sn = n.sqrt();
    let sd = d.sqrt();
    if &(&sn * &sn) == n && &(&sd * &sd) == d {
        Some(BigRational::new(sn, sd))
    } else {
        None
    }
}

/// Evaluate polynomial `p` at `(1, 1, ..., 1)`.
fn eval_at_ones(p: &Poly) -> BigRational {
    let mut sum = BigRational::zero();
    for c in p.terms().values() {
        sum += c;
    }
    sum
}

/// Compute exact first-order homogeneous linear Taylor form `sum_j (dp/dx_j)(1) * x_j` for polynomial `p`.
fn linear_grad_at_ones(p: &Poly, vars: &[String]) -> Option<Poly> {
    let mut out = Poly::zero();
    let mut all_nonneg = true;
    for v in vars {
        let mut partial = BigRational::zero();
        for (m, c) in p.terms() {
            let exp = m.powers().get(v).copied().unwrap_or(0);
            if exp > 0 {
                partial += c * BigRational::from_integer(BigInt::from(exp));
            }
        }
        if partial.is_negative() {
            all_nonneg = false;
            break;
        }
        if !partial.is_zero() {
            out = out
                .add(&Poly::var(v).scale(&partial), PolyLimits::default())
                .ok()?;
        }
    }
    if !all_nonneg || out.is_zero() {
        return None;
    }
    Some(out)
}

/// Build candidate `T_i` expressions for a single `SqrtTerm`, all matching `sqrt(E_i(1,...,1))` at `1`.
fn candidate_envelopes_for_term(
    term: &SqrtTerm,
    vars: &[String],
    limits: PolyLimits,
) -> Vec<(Expr, Poly, Poly)> {
    let n_val = eval_at_ones(&term.n_poly);
    let d_val = eval_at_ones(&term.d_poly);
    if !n_val.is_positive() || !d_val.is_positive() {
        return vec![];
    }
    let e_val = &n_val / &d_val;
    let Some(s0) = exact_rat_sqrt(&e_val) else {
        return vec![];
    };
    let n_vars = vars.len();
    if n_vars == 0 {
        return vec![];
    }
    let n_rat = BigRational::from_integer(BigInt::from(n_vars));
    let mut sum_vars = Poly::zero();
    for v in vars {
        if let Ok(s) = sum_vars.add(&Poly::var(v), limits) {
            sum_vars = s;
        }
    }

    let mut out: Vec<(Expr, Poly, Poly)> = Vec::new();
    let dn = term.n_poly.is_homogeneous();
    let dd = term.d_poly.is_homogeneous();

    if let (Some(deg_n), Some(deg_d)) = (dn, dd) {
        let diff_deg = deg_n as i32 - deg_d as i32;
        if diff_deg == 2 {
            // `sqrt(E_i)` is homogeneous of degree 1!
            let t_sym = sum_vars.scale(&(&s0 / &n_rat));
            let t_taylor = if deg_d == 0 {
                linear_grad_at_ones(&term.n_poly, vars).map(|g| {
                    let g_val = eval_at_ones(&g);
                    g.scale(&(&s0 / &g_val))
                })
            } else {
                None
            };
            if let Some(ref tt) = t_taylor {
                out.push((tt.to_expr(), tt.clone(), Poly::one()));
                // Midpoint blend `(T_taylor + T_sym) / 2`
                if let Ok(mid) = tt.add(&t_sym, limits) {
                    let half = BigRational::new(BigInt::from(1), BigInt::from(2));
                    let m = mid.scale(&half);
                    out.push((m.to_expr(), m, Poly::one()));
                }
                // 1/3 Taylor + 2/3 Sym
                if let Ok(b1) = tt
                    .scale(&BigRational::new(BigInt::from(1), BigInt::from(3)))
                    .add(
                        &t_sym.scale(&BigRational::new(BigInt::from(2), BigInt::from(3))),
                        limits,
                    )
                {
                    out.push((b1.to_expr(), b1, Poly::one()));
                }
                // 2/3 Taylor + 1/3 Sym
                if let Ok(b2) = tt
                    .scale(&BigRational::new(BigInt::from(2), BigInt::from(3)))
                    .add(
                        &t_sym.scale(&BigRational::new(BigInt::from(1), BigInt::from(3))),
                        limits,
                    )
                {
                    out.push((b2.to_expr(), b2, Poly::one()));
                }
            }
            out.push((t_sym.to_expr(), t_sym, Poly::one()));
        } else if diff_deg == 0 {
            // `sqrt(E_i)` is homogeneous of degree 0!
            // 1. Ratio of linear Taylor forms `s0 * (grad(N)/grad(N)(1)) / (grad(D)/grad(D)(1))`
            if let (Some(gn), Some(gd)) = (
                linear_grad_at_ones(&term.n_poly, vars),
                linear_grad_at_ones(&term.d_poly, vars),
            ) {
                let gn_val = eval_at_ones(&gn);
                let gd_val = eval_at_ones(&gd);
                let num_p = gn.scale(&(&s0 * &gd_val));
                let den_p = gd.scale(&gn_val);
                let expr = Expr::mk_div(num_p.to_expr(), den_p.to_expr());
                out.push((expr, num_p, den_p));
            }
            // 2. `s0 * (grad(N)/grad(N)(1)) / (sum_vars / n)` (e.g. `a / (a+b+c)` for `567_P86`)
            if let Some(gn) = linear_grad_at_ones(&term.n_poly, vars) {
                let gn_val = eval_at_ones(&gn);
                let num_p = gn.scale(&(&s0 * &n_rat));
                let den_p = sum_vars.scale(&gn_val);
                let expr = Expr::mk_div(num_p.to_expr(), den_p.to_expr());
                out.push((expr, num_p, den_p));
            }
            // 3. `s0 * (sum_vars / n) / (grad(D)/grad(D)(1))` (e.g. `(a+b+c)/a` for `567_P68`)
            if let Some(gd) = linear_grad_at_ones(&term.d_poly, vars) {
                let gd_val = eval_at_ones(&gd);
                let num_p = sum_vars.scale(&(&s0 * &gd_val));
                let den_p = gd.scale(&n_rat);
                let expr = Expr::mk_div(num_p.to_expr(), den_p.to_expr());
                out.push((expr, num_p, den_p));
            }
            // 4. Constant `s0`
            let cp = Poly::constant(s0.clone());
            out.push((cp.to_expr(), cp, Poly::one()));
        } else {
            let cp = Poly::constant(s0.clone());
            out.push((cp.to_expr(), cp, Poly::one()));
        }
    } else {
        // Inhomogeneous radicand: try constant `s0`!
        let cp = Poly::constant(s0.clone());
        out.push((cp.to_expr(), cp, Poly::one()));
    }
    out
}

/// Cancel any common monomial factor (and rational constant) between `num` and `den`.
fn cancel_monomial_gcd(num: &Poly, den: &Poly, limits: PolyLimits) -> (Poly, Poly) {
    if num.is_zero() || den.is_zero() {
        return (num.clone(), den.clone());
    }
    let mut common: Option<BTreeMap<String, u32>> = None;
    for m in num.terms().keys().chain(den.terms().keys()) {
        match &mut common {
            None => {
                common = Some(m.powers().clone());
            }
            Some(c) => {
                c.retain(|k, v| {
                    if let Some(&e) = m.powers().get(k) {
                        *v = (*v).min(e);
                        *v > 0
                    } else {
                        false
                    }
                });
            }
        }
    }
    let Some(c_map) = common else {
        return (num.clone(), den.clone());
    };
    if c_map.is_empty() {
        return (num.clone(), den.clone());
    }
    let mut gcd_poly = Poly::one();
    for (v, e) in c_map {
        if let Ok(p) = Poly::var(&v).pow(e, limits)
            && let Ok(g) = gcd_poly.mul(&p, limits)
        {
            gcd_poly = g;
        }
    }
    if let (Some(qn), Some(qd)) = (
        crate::constraint_homog::exact_poly_div(num, &gcd_poly, limits),
        crate::constraint_homog::exact_poly_div(den, &gcd_poly, limits),
    ) {
        return (qn, qd);
    }
    (num.clone(), den.clone())
}

/// Pure-L0 rational radical envelope prover for `sum_i (C_i * sqrt(E_i)) >= R`,
/// `sum_i (C_i * sqrt(E_i)) <= R`, `sum_i (C_i / sqrt(E_i)) >= R`, `sum_i (C_i / sqrt(E_i)) <= R`.
pub fn prove_via_rational_sqrt_envelope(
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
    let lhs_rad = problem.goal.lhs.has_radicals();
    let rhs_rad = problem.goal.rhs.has_radicals();
    if lhs_rad == rhs_rad {
        return None;
    }

    // `need_lower_bound = true` means we need `sum_side >= other_side` (so bound each term from BELOW).
    let (sum_side, other_side, need_lower_bound) = match (problem.goal.op, lhs_rad) {
        (RelOp::Ge, true) => (&problem.goal.lhs, &problem.goal.rhs, true),
        (RelOp::Le, false) => (&problem.goal.rhs, &problem.goal.lhs, true),
        (RelOp::Le, true) => (&problem.goal.lhs, &problem.goal.rhs, false),
        (RelOp::Ge, false) => (&problem.goal.rhs, &problem.goal.lhs, false),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=4).contains(&k) {
        return None;
    }
    let mut terms = Vec::with_capacity(k);
    for t in raw_terms {
        terms.push(extract_sqrt_term(t, limits)?);
    }

    // Generate aligned candidate envelopes across all `k` terms.
    let per_term_cands: Vec<Vec<(Expr, Poly, Poly)>> = terms
        .iter()
        .map(|t| candidate_envelopes_for_term(t, &problem.variables, limits))
        .collect();
    let num_templates = per_term_cands.iter().map(|v| v.len()).min().unwrap_or(0);
    if num_templates == 0 {
        return None;
    }

    #[allow(clippy::needless_range_loop)]
    for tmpl_idx in 0..num_templates {
        let mut bound_terms: Vec<Expr> = Vec::with_capacity(k);
        let mut t_choices: Vec<(Poly, Poly)> = Vec::with_capacity(k);
        for (i, term) in terms.iter().enumerate() {
            let (ref _t_expr, ref tn, ref td) = per_term_cands[i][tmpl_idx];
            t_choices.push((tn.clone(), td.clone()));
            // Compute the simplified single-fraction rational bound for `sqrt(E_i)` or `1/sqrt(E_i)`,
            // canceling any shared monomial GCD between numerator and denominator so SOS degree stays minimal!
            let td2 = td.pow(2, limits).ok()?;
            let tn2 = tn.pow(2, limits).ok()?;
            let b_poly = term
                .n_poly
                .mul(&td2, limits)
                .ok()?
                .add(&term.d_poly.mul(&tn2, limits).ok()?, limits)
                .ok()?;
            let two_tn_td = tn
                .mul(td, limits)
                .ok()?
                .scale(&BigRational::from_integer(BigInt::from(2)));
            let (raw_num, raw_den) = match (term.is_recip, need_lower_bound) {
                // `sqrt(E) >= 2*tn*td*N / (N*td^2 + D*tn^2)`
                (false, true) => (two_tn_td.mul(&term.n_poly, limits).ok()?, b_poly),
                // `sqrt(E) <= (N*td^2 + D*tn^2) / (2*tn*td*D)`
                (false, false) => (b_poly, two_tn_td.mul(&term.d_poly, limits).ok()?),
                // `1/sqrt(E) >= 2*tn*td*D / (N*td^2 + D*tn^2)`
                (true, true) => (two_tn_td.mul(&term.d_poly, limits).ok()?, b_poly),
                // `1/sqrt(E) <= (N*td^2 + D*tn^2) / (2*tn*td*N)`
                (true, false) => (b_poly, two_tn_td.mul(&term.n_poly, limits).ok()?),
            };
            let (simp_num, simp_den) = cancel_monomial_gcd(&raw_num, &raw_den, limits);
            let env_i = Expr::mk_div(simp_num.to_expr(), simp_den.to_expr());
            bound_terms.push(Expr::mk_mul(term.c_expr.clone(), env_i));
        }

        let bound_sum = bound_terms.into_iter().reduce(Expr::mk_add)?;
        let reduced_goal = if need_lower_bound {
            Relation {
                lhs: bound_sum,
                op: RelOp::Ge,
                rhs: other_side.clone(),
            }
        } else {
            Relation {
                lhs: other_side.clone(),
                op: RelOp::Ge,
                rhs: bound_sum,
            }
        };
        let reduced_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: reduced_goal,
        };

        // Fast numerical counterexample pre-filter (< 0.2 ms)!
        if find_counterexample(&reduced_prob, 256).is_some() {
            continue;
        }

        let reduced_cert = if let Some(c) = crate::sos::prove_inequality_sos_no_homog(
            &reduced_prob,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            c
        } else if let SolveOutcome::Proved(c) = strategy.solve(&reduced_prob, config) {
            c
        } else {
            continue;
        };
        if !reduced_cert.radical_lifts.is_empty() {
            continue;
        }

        if let Some(cert) =
            lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
                assemble_envelope_cert(
                    leaf_prob,
                    &terms,
                    &t_choices,
                    &reduced_prob,
                    leaf_cert,
                    need_lower_bound,
                    limits,
                )
            })
        {
            return Some(cert);
        }
    }
    None
}

fn assemble_envelope_cert(
    problem: &Problem,
    terms: &[SqrtTerm],
    t_choices: &[(Poly, Poly)],
    reduced_prob: &Problem,
    reduced_cert: &ProofCert,
    need_lower_bound: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Lift each distinct radicand `r_i = sqrt(E_i)` with `d_i * r_i^2 - n_i = 0`.
    let mut lift_map: BTreeMap<Expr, (String, usize, usize)> = BTreeMap::new();
    let mut term_r_vars: Vec<String> = Vec::with_capacity(terms.len());
    let mut term_r_pos: Vec<usize> = Vec::with_capacity(terms.len());
    let mut term_r_eqs: Vec<usize> = Vec::with_capacity(terms.len());
    for (i, term) in terms.iter().enumerate() {
        if let Some((v, rp, re)) = lift_map.get(&term.radicand) {
            term_r_vars.push(v.clone());
            term_r_pos.push(*rp);
            term_r_eqs.push(*re);
            continue;
        }
        let _d_pos = builder.prove_pos(&term.d_poly.to_expr())?;
        let n_pos = builder.prove_pos(&term.n_poly.to_expr())?;
        let rv = format!("__re{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: term.radicand.clone(),
            nonneg_step: n_pos,
            degree: 2,
        });
        let r_p = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_e = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&rv), r_p);
        builder.nonneg_steps.insert(Poly::var(&rv), r_p);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![term.radicand.clone()]), r_p));
        builder.denom_guards.push((Expr::Var(rv.clone()), r_p));
        lift_map.insert(term.radicand.clone(), (rv.clone(), r_p, r_e));
        term_r_vars.push(rv);
        term_r_pos.push(r_p);
        term_r_eqs.push(r_e);
    }

    // For each term `i`, compute the pure-L0 rational gap `gap_i = gap_num_i / gap_den_i >= 0`
    // where `gap_i = (original_term_i - env_term_i)` if `need_lower_bound` else `(env_term_i - original_term_i)`.
    // All four cases share the exact factor `(td * r_i - tn)^2 >= 0`!
    // Let `B_i = n_i * td^2 + d_i * tn^2 > 0`.
    // Notice:
    // - `(false, true)` (`sqrt(E) - 2*T*E/(E+T^2)`):
    //   `((n*td^2 + d*tn^2)*r - 2*tn*td*n) / (n*td^2 + d*tn^2) = d*r*(td*r - tn)^2 / B_i`
    // - `(false, false)` (`(E+T^2)/(2*T) - sqrt(E)`):
    //   `((n*td^2 + d*tn^2) - 2*tn*td*d*r) / (2*tn*td*d) = d*(td*r - tn)^2 / (2*tn*td*d)`
    // - `(true, true)` (`1/sqrt(E) - 2*T/(E+T^2)`):
    //   `((n*td^2 + d*tn^2) - 2*tn*td*d*r) / (r * (n*td^2 + d*tn^2)) = d*(td*r - tn)^2 / (r * B_i)`
    // - `(true, false)` (`(E+T^2)/(2*T*E) - 1/sqrt(E)`):
    //   `((n*td^2 + d*tn^2)*r - 2*tn*td*n) / (2*tn*td*n*r) = d*r*(td*r - tn)^2 / (2*tn*td*n*r)`
    let mut gap_steps: Vec<usize> = Vec::with_capacity(terms.len());
    let mut gap_dens: Vec<Poly> = Vec::with_capacity(terms.len());
    let mut gap_den_pos: Vec<usize> = Vec::with_capacity(terms.len());
    for (i, term) in terms.iter().enumerate() {
        let (cn, cd) = Poly::rational_from_expr(&term.c_expr, limits).ok()?;
        let cn_nn = builder
            .prove_pos(&cn.to_expr())
            .or_else(|| builder.prove_nonneg(&cn.to_expr()))?;
        let cd_pos = builder.prove_pos(&cd.to_expr())?;
        let d_pos = builder.prove_pos(&term.d_poly.to_expr())?;
        let n_pos = builder.prove_pos(&term.n_poly.to_expr())?;
        let (tn, td) = &t_choices[i];
        let tn_pos = builder.prove_pos(&tn.to_expr())?;
        let td_pos = builder.prove_pos(&td.to_expr())?;
        let rv = &term_r_vars[i];
        let r_p = Poly::var(rv);

        // `sq = (td * r_i - tn)^2 >= 0`
        let td_r_minus_tn = td.mul(&r_p, limits).ok()?.sub(tn, limits).ok()?;
        let sq = builder.push_step(L0Rule::SquareNonNeg(td_r_minus_tn.to_expr()));
        let d_sq = builder.push_step(L0Rule::MulNonNeg(d_pos, sq));

        let use_r_mul =
            (!term.is_recip && need_lower_bound) || (term.is_recip && !need_lower_bound);
        let raw_num_step = if use_r_mul {
            builder.push_step(L0Rule::MulNonNeg(term_r_pos[i], d_sq))
        } else {
            d_sq
        };

        // Reduce `d_i * r_i^2` -> `n_i` modulo `term_r_eqs[i]`!
        let td2 = td.pow(2, limits).ok()?;
        let tn2 = tn.pow(2, limits).ok()?;
        let b_poly = term
            .n_poly
            .mul(&td2, limits)
            .ok()?
            .add(&term.d_poly.mul(&tn2, limits).ok()?, limits)
            .ok()?;
        let two_tn_td = tn
            .mul(td, limits)
            .ok()?
            .scale(&BigRational::from_integer(BigInt::from(2)));
        let (reduced_num, ideal_h) = if use_r_mul {
            let target = b_poly
                .mul(&r_p, limits)
                .ok()?
                .sub(&two_tn_td.mul(&term.n_poly, limits).ok()?, limits)
                .ok()?;
            // `d*r*(td*r - tn)^2 = (td^2 * r - 2*td*tn) * (d*r^2 - n) + (n*td^2 + d*tn^2)*r - 2*tn*td*n`
            let h = two_tn_td.sub(&td2.mul(&r_p, limits).ok()?, limits).ok()?;
            (target, h)
        } else {
            let target = b_poly
                .sub(
                    &two_tn_td
                        .mul(&term.d_poly, limits)
                        .ok()?
                        .mul(&r_p, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            // `d*(td*r - tn)^2 = td^2 * (d*r^2 - n) + (n*td^2 + d*tn^2) - 2*tn*td*d*r`
            let h = td2.neg();
            (target, h)
        };
        let red_num_step = builder.push_step(L0Rule::PolyIdentity {
            target: reduced_num.to_expr(),
            base: Some(raw_num_step),
            ideal_terms: vec![(ideal_h.to_expr(), term_r_eqs[i])],
        });
        let cn_red = builder.push_step(L0Rule::MulNonNeg(cn_nn, red_num_step));

        // Build exact denominator `gap_den_i > 0` for term `i`:
        let b_pos = {
            let td2_pos = builder.push_step(L0Rule::MulPos(td_pos, td_pos));
            let tn2_pos = builder.push_step(L0Rule::MulPos(tn_pos, tn_pos));
            let t1 = builder.push_step(L0Rule::MulPos(n_pos, td2_pos));
            let t2 = builder.push_step(L0Rule::MulPos(d_pos, tn2_pos));
            builder.push_step(L0Rule::AddNonNeg(t1, t2))
        };
        let c2_pos =
            builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
        let two_tn_td_pos = {
            let p1 = builder.push_step(L0Rule::MulPos(c2_pos, tn_pos));
            builder.push_step(L0Rule::MulPos(p1, td_pos))
        };

        let (den_poly, den_pos) = match (term.is_recip, need_lower_bound) {
            (false, true) => (
                cd.mul(&b_poly, limits).ok()?,
                builder.push_step(L0Rule::MulPos(cd_pos, b_pos)),
            ),
            (false, false) => {
                let dp = cd
                    .mul(&two_tn_td, limits)
                    .ok()?
                    .mul(&term.d_poly, limits)
                    .ok()?;
                let s1 = builder.push_step(L0Rule::MulPos(cd_pos, two_tn_td_pos));
                (dp, builder.push_step(L0Rule::MulPos(s1, d_pos)))
            }
            (true, true) => {
                let dp = cd.mul(&r_p, limits).ok()?.mul(&b_poly, limits).ok()?;
                let s1 = builder.push_step(L0Rule::MulPos(cd_pos, term_r_pos[i]));
                (dp, builder.push_step(L0Rule::MulPos(s1, b_pos)))
            }
            (true, false) => {
                let dp = cd
                    .mul(&two_tn_td, limits)
                    .ok()?
                    .mul(&term.n_poly, limits)
                    .ok()?
                    .mul(&r_p, limits)
                    .ok()?;
                let s1 = builder.push_step(L0Rule::MulPos(cd_pos, two_tn_td_pos));
                let s2 = builder.push_step(L0Rule::MulPos(s1, n_pos));
                (dp, builder.push_step(L0Rule::MulPos(s2, term_r_pos[i])))
            }
        };
        gap_steps.push(cn_red);
        gap_dens.push(den_poly);
        gap_den_pos.push(den_pos);
    }

    // Combine all `k` term gaps onto their common positive denominator `G_den = prod gap_dens[i]`:
    let mut g_den_poly = Poly::one();
    let mut g_den_pos_step = gap_den_pos[0];
    for i in 0..terms.len() {
        g_den_poly = g_den_poly.mul(&gap_dens[i], limits).ok()?;
        if i > 0 {
            g_den_pos_step = builder.push_step(L0Rule::MulPos(g_den_pos_step, gap_den_pos[i]));
        }
    }
    let mut total_gap_step: Option<usize> = None;
    for (i, &gap_step) in gap_steps.iter().enumerate() {
        let mut factor_step: Option<usize> = None;
        for (j, &gp) in gap_den_pos.iter().enumerate() {
            if j != i {
                factor_step = Some(match factor_step {
                    None => gp,
                    Some(prev) => builder.push_step(L0Rule::MulPos(prev, gp)),
                });
            }
        }
        let scaled = match factor_step {
            None => gap_step,
            Some(fs) => builder.push_step(L0Rule::MulNonNeg(fs, gap_step)),
        };
        total_gap_step = Some(match total_gap_step {
            None => scaled,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, scaled)),
        });
    }
    let total_gap_step = total_gap_step?;

    // Splice `reduced_cert` (`n_red_lhs * d_red_rhs - n_red_rhs * d_red_lhs >= 0`)!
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

    let (_, d_red_l) = Poly::rational_from_expr(&reduced_prob.goal.lhs, limits).ok()?;
    let (_, d_red_r) = Poly::rational_from_expr(&reduced_prob.goal.rhs, limits).ok()?;
    let red_den = d_red_l.mul(&d_red_r, limits).ok()?;
    let red_den_pos = builder.prove_pos(&red_den.to_expr())?;

    // Build lifted original goal `(nl, dl)` and `(nr, dr)`:
    let mut lifted_l = problem.goal.lhs.clone();
    let mut lifted_r = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        lifted_l = lifted_l.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        lifted_r = lifted_r.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    if lifted_l.has_radicals() || lifted_r.has_radicals() {
        return None;
    }
    let (nl, dl) = Poly::rational_from_expr(&lifted_l, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&lifted_r, limits).ok()?;
    let orig_den = dl.mul(&dr, limits).ok()?;
    let orig_diff = match problem.goal.op {
        RelOp::Ge => nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => nr
            .mul(&dl, limits)
            .ok()?
            .sub(&nl.mul(&dr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };

    // Combine: `g_den * red_concl + red_den * total_gap_step == (g_den * red_den / orig_den) * orig_diff`!
    // Multiply by `orig_den > 0` first if needed:
    // Actually: `orig_den * (g_den * red_concl + red_den * total_gap_step) == (g_den * red_den) * orig_diff`!
    //Wait: check the denominators!
    // `red_concl / red_den` is `bound_sum - other` (or `other - bound_sum`).
    // `total_gap_step / g_den` is `orig_sum - bound_sum` (or `bound_sum - orig_sum`).
    // Their sum `(g_den * red_concl + red_den * total_gap_step) / (g_den * red_den)` equals `orig_diff / orig_den`!
    // Therefore: `orig_den * (g_den * red_concl + red_den * total_gap_step) == (g_den * red_den) * orig_diff`!
    // Cancel common factor `d_red_l` between `g_den_poly` and `red_den = d_red_l * d_red_r`
    // so degree does not double!
    let (mul_red, mul_gap, common_den_pos) = if let Some(q_g) =
        crate::constraint_homog::exact_poly_div(&g_den_poly, &d_red_l, limits)
        && let Some(qg_pos) = builder.prove_pos(&q_g.to_expr())
    {
        let d_red_r_pos = builder.prove_pos(&d_red_r.to_expr())?;
        let f_pos = builder.push_step(L0Rule::MulPos(g_den_pos_step, d_red_r_pos));
        (qg_pos, d_red_r_pos, f_pos)
    } else {
        let f_pos = builder.push_step(L0Rule::MulPos(g_den_pos_step, red_den_pos));
        (g_den_pos_step, red_den_pos, f_pos)
    };
    let orig_den_pos = builder.prove_pos(&orig_den.to_expr())?;
    let p1 = builder.push_step(L0Rule::MulNonNeg(mul_red, red_concl));
    let p2 = builder.push_step(L0Rule::MulNonNeg(mul_gap, total_gap_step));
    let sum_step = builder.push_step(L0Rule::AddNonNeg(p1, p2));
    let scaled_sum = builder.push_step(L0Rule::MulNonNeg(orig_den_pos, sum_step));
    let concl = builder.push_step(L0Rule::DivPosFactor {
        product_step: scaled_sum,
        pos_factor_step: common_den_pos,
        quotient: orig_diff.to_expr(),
    });
    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
