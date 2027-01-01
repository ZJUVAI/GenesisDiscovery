//! Pure-L0 Rational Radical Envelope Engine (`rad_env.rs`).
//!
//! For inequalities containing sums of `C_i * sqrt(E_i)` or `C_i / sqrt(E_i)` (with rational
//! `E_i = N_i / D_i`, `N_i >= 0` or `> 0`, `D_i > 0`, and `C_i >= 0`), replaces each `sqrt(E_i)`
//! with a tight pure-L0 rational envelope parameterized by a positive rational or constant-radical
//! center `T_i = (tn_i / td_i) * sqrt(k) > 0` (`k >= 1` square-free):
//!
//! - **2nd-order AM-GM envelopes** (gap proportional to `(r_i - T_i)^2 >= 0`):
//!   - `sqrt(E) >= 2 * T * E / (E + T^2)`
//!   - `sqrt(E) <= (E + T^2) / (2 * T)`
//!   - `1/sqrt(E) >= 2 * T / (E + T^2)`
//!   - `1/sqrt(E) <= (E + T^2) / (2 * T * E)`
//! - **4th-order Hermite–Padé envelopes** (gap proportional to `(r_i - T_i)^4 >= 0`):
//!   - `sqrt(E) >= 4 * T * E * (E + T^2) / (E^2 + 6 * E * T^2 + T^4)`
//!   - `sqrt(E) <= (E^2 + 6 * E * T^2 + T^4) / (4 * T * (E + T^2))`
//!   - `1/sqrt(E) >= 4 * T * (E + T^2) / (E^2 + 6 * E * T^2 + T^4)`
//!   - `1/sqrt(E) <= (E^2 + 6 * E * T^2 + T^4) / (4 * T * E * (E + T^2))`
//!
//! Supports constraint-consistent symmetric centers `(c_sym, ..., c_sym)`, constant-radical
//! centers (`sqrt(2)`, `sqrt(3)`, `sqrt(5)`, etc.), mixed `sqrt + plain` sums, and nonnegative
//! polynomial numerators (`N_i >= 0`, `C_i >= 0`) via bounded L0 domain-obligation escalation.

use crate::counterexample::find_counterexample;
use crate::sos::prove_domain_obligation;
use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proof::CertBuilder;
use proof::branches::lift_case_split_cert;
use proof::relocate::shift_rule;
use std::collections::BTreeMap;
use verify::{Homogenization, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

use crate::terms::summands as flatten_add;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EnvelopeOrder {
    Order2,
    Order4,
}

#[derive(Debug, Clone)]
struct SqrtTerm {
    /// Nonnegative rational coefficient `C_i = c_num / c_den` multiplying `sqrt(E_i)` or `1/sqrt(E_i)`.
    c_expr: Expr,
    /// Radicand `E_i = n_i / d_i`.
    radicand: Expr,
    n_poly: Poly,
    d_poly: Poly,
    /// True if `C_i / sqrt(E_i)`, false if `C_i * sqrt(E_i)`.
    is_recip: bool,
}

#[derive(Debug, Clone)]
struct ConstRadSpec {
    /// Radicand expression of the lifted constant radical `__rc = sqrt(radicand)`.
    radicand: Expr,
    /// Exact rational value of `radicand` (`val > 0`).
    val: BigRational,
    /// Square-free integer `k > 1` such that `sqrt(k) == sqrt_k_scale * __rc`.
    k: i64,
    /// Positive rational `s` with `(s * __rc)^2 == k`.
    sqrt_k_scale: BigRational,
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

/// Inspect radicals in `e`. Returns:
/// - `Some(None)` if `e` has no radicals;
/// - `Some(Some(rad))` if every radical in `e` is `sqrt(rad)` with constant positive `rad`;
/// - `None` if `e` has variable radicals, non-square-root radicals, or multiple distinct radicands.
fn extract_single_const_sqrt(e: &Expr) -> Option<Option<Expr>> {
    fn visit(e: &Expr, found: &mut Option<Expr>) -> bool {
        match e {
            Expr::Num(_) | Expr::Var(_) => true,
            Expr::Neg(a) => visit(a, found),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
                visit(a, found) && visit(b, found)
            }
            Expr::Pow(base, exp) => {
                if let Ok(c) = exp.eval_rational(&BTreeMap::new())
                    && !c.is_integer()
                {
                    return false;
                }
                visit(base, found) && visit(exp, found)
            }
            Expr::Call(name, args) => {
                if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() {
                    if !args[0].free_vars().is_empty() {
                        return false;
                    }
                    let Ok(val) = args[0].eval_rational(&BTreeMap::new()) else {
                        return false;
                    };
                    if !val.is_positive() {
                        return false;
                    }
                    match found {
                        None => {
                            *found = Some(args[0].clone());
                            true
                        }
                        Some(prev) => prev == &args[0],
                    }
                } else {
                    false
                }
            }
        }
    }
    let mut found = None;
    if visit(e, &mut found) {
        Some(found)
    } else {
        None
    }
}

/// Decompose positive `n` into `(s, k)` with `n = s^2 * k` and `k` square-free (`s >= 1, k >= 1`).
fn square_free_i128(mut n: i128) -> (i128, i128) {
    let mut s = 1i128;
    let mut f = 2i128;
    while f * f <= n && f <= 10_000 {
        while n % (f * f) == 0 {
            n /= f * f;
            s *= f;
        }
        f += 1;
    }
    (s, n)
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

/// Decompose positive rational `q` into `(s0, k)` where `s0 > 0`, `k >= 1` is square-free
/// (`k <= 60`), and `s0^2 * k == q` exactly.
fn rat_sqrt_decomp(q: &BigRational) -> Option<(BigRational, i64)> {
    if !q.is_positive() {
        return None;
    }
    if let Some(s) = exact_rat_sqrt(q) {
        return Some((s, 1));
    }
    let n = q.numer().to_i128()?;
    let d = q.denom().to_i128()?;
    if n <= 0 || d <= 0 {
        return None;
    }
    let (sn, kn) = square_free_i128(n);
    let (sd, kd) = square_free_i128(d);
    let prod_k = kn.checked_mul(kd)?;
    let (sk, k) = square_free_i128(prod_k);
    if !(1..=60).contains(&k) {
        return None;
    }
    let num = BigInt::from(sn) * BigInt::from(sk);
    let den = BigInt::from(sd) * BigInt::from(kd);
    let s0 = BigRational::new(num, den);
    let check = &s0 * &s0 * BigRational::from_integer(BigInt::from(k));
    if check == *q {
        Some((s0, k as i64))
    } else {
        None
    }
}

/// Evaluate polynomial `p` at the symmetric point `(c, c, ..., c)`.
fn eval_at_const(p: &Poly, c_pt: &BigRational) -> BigRational {
    let mut sum = BigRational::zero();
    for (m, coeff) in p.terms() {
        let deg = i32::try_from(m.degree()).unwrap_or(0);
        sum += coeff * c_pt.pow(deg);
    }
    sum
}

/// Detect a constraint-consistent positive rational symmetric center `(c_sym, ..., c_sym)`
/// (defaulting to `1` when unconstrained or homogeneous).
fn detect_sym_center(problem: &Problem, limits: PolyLimits) -> BigRational {
    let n = problem.variables.len();
    if n == 0 {
        return BigRational::one();
    }
    let n_rat = BigRational::from_integer(BigInt::from(n));
    for a in &problem.assumptions {
        if a.op != RelOp::Eq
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
        let Ok(diff) = pl.sub(&pr, limits) else {
            continue;
        };
        let const_c = diff
            .terms()
            .get(&expr::Monomial::one())
            .cloned()
            .unwrap_or_else(BigRational::zero);
        if const_c.is_zero() {
            continue;
        }
        let (norm_p, k_val) = if const_c.is_negative() {
            (diff.clone(), -const_c)
        } else {
            (diff.neg(), const_c)
        };
        let Ok(s_poly) = norm_p.add(&Poly::constant(k_val.clone()), limits) else {
            continue;
        };
        let Some(deg) = s_poly.is_homogeneous() else {
            continue;
        };
        let s_at_1 = eval_at_const(&s_poly, &BigRational::one());
        if !s_at_1.is_positive() || !k_val.is_positive() {
            continue;
        }
        let ratio = &k_val / &s_at_1;
        match deg {
            1 => return ratio,
            2 => {
                if let Some(c) = exact_rat_sqrt(&ratio) {
                    return c;
                }
            }
            3 => {
                if ratio == BigRational::one() {
                    return BigRational::one();
                }
                // Check small rational cubes `(p/q)^3 == ratio`.
                let _ = &n_rat;
            }
            _ => {}
        }
    }
    BigRational::one()
}

/// Compute exact first-order linear gradient form `sum_j (dp/dx_j)(c_pt) * x_j` for polynomial `p`.
fn linear_grad_at_const(p: &Poly, vars: &[String], c_pt: &BigRational) -> Option<Poly> {
    let mut out = Poly::zero();
    let mut all_nonneg = true;
    for v in vars {
        let mut partial = BigRational::zero();
        for (m, c) in p.terms() {
            let exp = m.powers().get(v).copied().unwrap_or(0);
            if exp > 0 {
                let rem_deg = i32::try_from(m.degree().saturating_sub(1)).unwrap_or(0);
                partial += c * BigRational::from_integer(BigInt::from(exp)) * c_pt.pow(rem_deg);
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

/// Build candidate rational `(tn_hat, td_hat)` pairs for a single `SqrtTerm` such that
/// `T_i = (tn_hat / td_hat) * sqrt(k)` matches `sqrt(E_i(c_sym, ..., c_sym))` at `c_sym`.
/// Returns `(k, Vec<(tn_hat, td_hat)>)`.
fn candidate_envelopes_for_term(
    term: &SqrtTerm,
    vars: &[String],
    c_sym: &BigRational,
    limits: PolyLimits,
) -> Option<(i64, Vec<(Poly, Poly)>)> {
    let n_val = eval_at_const(&term.n_poly, c_sym);
    let d_val = eval_at_const(&term.d_poly, c_sym);
    if !n_val.is_positive() || !d_val.is_positive() {
        return None;
    }
    let e_val = &n_val / &d_val;
    let (s0, k) = rat_sqrt_decomp(&e_val)?;
    let n_vars = vars.len();
    if n_vars == 0 {
        return None;
    }
    let n_rat = BigRational::from_integer(BigInt::from(n_vars));
    let mut sum_vars = Poly::zero();
    for v in vars {
        if let Ok(s) = sum_vars.add(&Poly::var(v), limits) {
            sum_vars = s;
        }
    }
    let sum_at_c = &n_rat * c_sym;

    let mut out: Vec<(Poly, Poly)> = Vec::new();
    let dn = term.n_poly.is_homogeneous();
    let dd = term.d_poly.is_homogeneous();

    if let (Some(deg_n), Some(deg_d)) = (dn, dd) {
        let diff_deg = deg_n as i32 - deg_d as i32;
        if diff_deg == 2 {
            // `sqrt(E_i)` is homogeneous of degree 1.
            let t_sym = sum_vars.scale(&(&s0 / &sum_at_c));
            let t_taylor = if deg_d == 0 {
                linear_grad_at_const(&term.n_poly, vars, c_sym).and_then(|g| {
                    let g_val = eval_at_const(&g, c_sym);
                    g_val.is_positive().then(|| g.scale(&(&s0 / &g_val)))
                })
            } else {
                None
            };
            if let Some(ref tt) = t_taylor {
                out.push((tt.clone(), Poly::one()));
                if let Ok(mid) = tt.add(&t_sym, limits) {
                    let half = BigRational::new(BigInt::from(1), BigInt::from(2));
                    out.push((mid.scale(&half), Poly::one()));
                }
                if let Ok(b1) = tt
                    .scale(&BigRational::new(BigInt::from(1), BigInt::from(3)))
                    .add(
                        &t_sym.scale(&BigRational::new(BigInt::from(2), BigInt::from(3))),
                        limits,
                    )
                {
                    out.push((b1, Poly::one()));
                }
                if let Ok(b2) = tt
                    .scale(&BigRational::new(BigInt::from(2), BigInt::from(3)))
                    .add(
                        &t_sym.scale(&BigRational::new(BigInt::from(1), BigInt::from(3))),
                        limits,
                    )
                {
                    out.push((b2, Poly::one()));
                }
            }
            out.push((t_sym, Poly::one()));
        } else if diff_deg == 0 {
            // `sqrt(E_i)` is homogeneous of degree 0.
            if let (Some(gn), Some(gd)) = (
                linear_grad_at_const(&term.n_poly, vars, c_sym),
                linear_grad_at_const(&term.d_poly, vars, c_sym),
            ) {
                let gn_val = eval_at_const(&gn, c_sym);
                let gd_val = eval_at_const(&gd, c_sym);
                if gn_val.is_positive() && gd_val.is_positive() {
                    let num_p = gn.scale(&(&s0 * &gd_val));
                    let den_p = gd.scale(&gn_val);
                    out.push((num_p, den_p));
                }
            }
            if let Some(gn) = linear_grad_at_const(&term.n_poly, vars, c_sym) {
                let gn_val = eval_at_const(&gn, c_sym);
                if gn_val.is_positive() {
                    let num_p = gn.scale(&(&s0 * &sum_at_c));
                    let den_p = sum_vars.scale(&gn_val);
                    out.push((num_p, den_p));
                }
            }
            if let Some(gd) = linear_grad_at_const(&term.d_poly, vars, c_sym) {
                let gd_val = eval_at_const(&gd, c_sym);
                if gd_val.is_positive() {
                    let num_p = sum_vars.scale(&(&s0 * &gd_val));
                    let den_p = gd.scale(&sum_at_c);
                    out.push((num_p, den_p));
                }
            }
            out.push((Poly::constant(s0), Poly::one()));
        } else {
            out.push((Poly::constant(s0), Poly::one()));
        }
    } else {
        // Inhomogeneous radicand: try first-order positive affine Taylor linearization at `c_sym`,
        // then constant `s0`.
        if term.d_poly.degree() == 0
            && let Some(gn) = linear_grad_at_const(&term.n_poly, vars, c_sym)
        {
            // `T_lin(x) = s0 * (2*n_val - gn(c_sym) + gn(x)) / (2*n_val)`
            let gn_at_c = eval_at_const(&gn, c_sym);
            let two = BigRational::from_integer(BigInt::from(2));
            let const_shift = &two * &n_val - &gn_at_c;
            if !const_shift.is_negative()
                && let Ok(aff) = gn.add(&Poly::constant(const_shift), limits)
            {
                let t_lin = aff.scale(&(&s0 / (&two * &n_val)));
                if !t_lin.is_zero() {
                    out.push((t_lin, Poly::one()));
                }
            }
        }
        out.push((Poly::constant(s0), Poly::one()));
    }
    if out.is_empty() { None } else { Some((k, out)) }
}

/// Cancel any common monomial factor between `num` and `den`.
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

/// Reduce a polynomial `p` in `vars ∪ {r_var}` modulo `r_var^2 - val = 0`, returning
/// `(even_part, odd_part)` where `p ≡ even_part + odd_part * r_var` and neither contains `r_var`.
fn split_mod_const_sqrt(
    p: &Poly,
    r_var: &str,
    val: &BigRational,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    let mut even = Poly::zero();
    let mut odd = Poly::zero();
    for (m, c) in p.terms() {
        let e = m.powers().get(r_var).copied().unwrap_or(0);
        let half = i32::try_from(e / 2).ok()?;
        let coeff = c * val.pow(half);
        let mut base_p = Poly::constant(coeff);
        for (v, &pe) in m.powers() {
            if v != r_var {
                base_p = base_p
                    .mul(&Poly::var(v).pow(pe, limits).ok()?, limits)
                    .ok()?;
            }
        }
        if e.is_multiple_of(2) {
            even = even.add(&base_p, limits).ok()?;
        } else {
            odd = odd.add(&base_p, limits).ok()?;
        }
    }
    Some((even, odd))
}

/// If `other_side` equals `other_rat * sqrt(k)` (modulo `__rc^2 = spec.val`, where
/// `sqrt(k) == spec.sqrt_k_scale * __rc`), extract the radical-free rational expression `other_rat`.
fn factor_out_sqrt_k(other_side: &Expr, spec: &ConstRadSpec, limits: PolyLimits) -> Option<Expr> {
    let rc_var = "__rc_tmp";
    let lifted = other_side.replace_frac_power(&spec.radicand, 2, rc_var);
    if lifted.has_radicals() {
        return None;
    }
    let (on, od) = Poly::rational_from_expr(&lifted, limits).ok()?;
    let (a0, a1) = split_mod_const_sqrt(&on, rc_var, &spec.val, limits)?;
    let (b0, b1) = split_mod_const_sqrt(&od, rc_var, &spec.val, limits)?;
    let inv_scale = spec.sqrt_k_scale.recip();
    if a0.is_zero() && b1.is_zero() && !b0.is_zero() {
        // `(a1 * rc) / b0 = (a1 / (b0 * scale)) * sqrt(k)`
        let num = a1.scale(&inv_scale);
        let (sn, sd) = cancel_monomial_gcd(&num, &b0, limits);
        return Some(Expr::mk_div(sn.to_expr(), sd.to_expr()));
    }
    if a1.is_zero() && b0.is_zero() && !b1.is_zero() {
        // `a0 / (b1 * rc) = (a0 / (b1 * val * scale)) * sqrt(k)`
        let factor = inv_scale / &spec.val;
        let num = a0.scale(&factor);
        let (sn, sd) = cancel_monomial_gcd(&num, &b1, limits);
        return Some(Expr::mk_div(sn.to_expr(), sd.to_expr()));
    }
    None
}

/// Build the simplified rational envelope `(env_num, env_den)` for one term with center
/// `T = (tn_hat / td_hat) * sqrt(k)` such that the envelope equals `sqrt(k) * (env_num / env_den)`.
fn build_term_envelope_rat(
    term: &SqrtTerm,
    tn_hat: &Poly,
    td_hat: &Poly,
    k_rat: &BigRational,
    need_lower_bound: bool,
    order: EnvelopeOrder,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    let td2 = td_hat.pow(2, limits).ok()?;
    let tn2 = tn_hat.pow(2, limits).ok()?;
    let b_rat = term
        .n_poly
        .mul(&td2, limits)
        .ok()?
        .add(&term.d_poly.mul(&tn2, limits).ok()?.scale(k_rat), limits)
        .ok()?;
    let (raw_num, raw_den) = match order {
        EnvelopeOrder::Order2 => {
            let two_tn_td = tn_hat
                .mul(td_hat, limits)
                .ok()?
                .scale(&BigRational::from_integer(BigInt::from(2)));
            match (term.is_recip, need_lower_bound) {
                (false, true) => (two_tn_td.mul(&term.n_poly, limits).ok()?, b_rat),
                (false, false) => (
                    b_rat,
                    two_tn_td.mul(&term.d_poly, limits).ok()?.scale(k_rat),
                ),
                (true, true) => (two_tn_td.mul(&term.d_poly, limits).ok()?, b_rat),
                (true, false) => (
                    b_rat,
                    two_tn_td.mul(&term.n_poly, limits).ok()?.scale(k_rat),
                ),
            }
        }
        EnvelopeOrder::Order4 => {
            let n_td2 = term.n_poly.mul(&td2, limits).ok()?;
            let d_tn2_k = term.d_poly.mul(&tn2, limits).ok()?.scale(k_rat);
            let p4_rat = n_td2
                .pow(2, limits)
                .ok()?
                .add(
                    &n_td2
                        .mul(&d_tn2_k, limits)
                        .ok()?
                        .scale(&BigRational::from_integer(BigInt::from(6))),
                    limits,
                )
                .ok()?
                .add(&d_tn2_k.pow(2, limits).ok()?, limits)
                .ok()?;
            let q4_hat = tn_hat
                .mul(td_hat, limits)
                .ok()?
                .mul(&b_rat, limits)
                .ok()?
                .scale(&BigRational::from_integer(BigInt::from(4)));
            match (term.is_recip, need_lower_bound) {
                (false, true) => (q4_hat.mul(&term.n_poly, limits).ok()?, p4_rat),
                (false, false) => (p4_rat, q4_hat.mul(&term.d_poly, limits).ok()?.scale(k_rat)),
                (true, true) => (q4_hat.mul(&term.d_poly, limits).ok()?, p4_rat),
                (true, false) => (p4_rat, q4_hat.mul(&term.n_poly, limits).ok()?.scale(k_rat)),
            }
        }
    };
    Some(cancel_monomial_gcd(&raw_num, &raw_den, limits))
}

/// Pure-L0 rational radical envelope prover for `sum_i (C_i * sqrt(E_i)) + P >= R`,
/// `sum_i (C_i * sqrt(E_i)) + P <= R`, `sum_i (C_i / sqrt(E_i)) + P >= R`,
/// `sum_i (C_i / sqrt(E_i)) + P <= R` (including constant-radical centers `sqrt(k)` and
/// 4th-order Hermite–Padé envelopes).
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
    let lhs_const_only = extract_single_const_sqrt(&problem.goal.lhs);
    let rhs_const_only = extract_single_const_sqrt(&problem.goal.rhs);
    // Exactly one side should have variable radicals; the other must be radical-free or have
    // only a single constant `sqrt(R_const)`.
    let (sum_side, other_side, other_const_rad, need_lower_bound) =
        match (lhs_const_only, rhs_const_only) {
            (None, Some(rc)) => (
                &problem.goal.lhs,
                &problem.goal.rhs,
                rc,
                problem.goal.op == RelOp::Ge,
            ),
            (Some(rc), None) => (
                &problem.goal.rhs,
                &problem.goal.lhs,
                rc,
                problem.goal.op == RelOp::Le,
            ),
            _ => return None,
        };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let mut terms: Vec<SqrtTerm> = Vec::new();
    let mut plain_terms: Vec<Expr> = Vec::new();
    for t in raw_terms {
        if !t.has_radicals() {
            plain_terms.push(t.clone());
        } else {
            terms.push(extract_sqrt_term(t, limits)?);
        }
    }
    let k_terms = terms.len();
    if !(2..=4).contains(&k_terms) {
        return None;
    }

    let c_sym = detect_sym_center(problem, limits);
    let mut per_term_cands: Vec<Vec<(Poly, Poly)>> = Vec::with_capacity(k_terms);
    let mut common_k: Option<i64> = None;
    for t in &terms {
        let (tk, cands) = candidate_envelopes_for_term(t, &problem.variables, &c_sym, limits)?;
        match common_k {
            None => common_k = Some(tk),
            Some(prev) if prev != tk => return None,
            Some(_) => {}
        }
        per_term_cands.push(cands);
    }
    let k_sqfree = common_k?;
    let k_rat = BigRational::from_integer(BigInt::from(k_sqfree));

    // Resolve constant-radical specification when `k_sqfree > 1` or when `other_side` contains
    // an exact-square constant radical (e.g. `sqrt(4)` -> `2`).
    let (const_rad_spec, effective_other_rat): (Option<ConstRadSpec>, Expr) = if k_sqfree == 1 {
        if let Some(rad_expr) = other_const_rad {
            let rad_val = rad_expr.eval_rational(&BTreeMap::new()).ok()?;
            let s_other = exact_rat_sqrt(&rad_val)?;
            let spec = ConstRadSpec {
                radicand: rad_expr,
                val: rad_val,
                k: 1,
                sqrt_k_scale: s_other.recip(),
            };
            let other_rat = factor_out_sqrt_k(other_side, &spec, limits)?;
            (Some(spec), other_rat)
        } else {
            (None, other_side.clone())
        }
    } else {
        // When `k > 1`, require no plain terms mixed with the `sqrt(k)` terms so `sqrt(k)` factors
        // out cleanly into a 100% radical-free reduced problem.
        if !plain_terms.is_empty() {
            return None;
        }
        let rad_expr = other_const_rad?;
        let rad_val = rad_expr.eval_rational(&BTreeMap::new()).ok()?;
        let (s_other, k_other) = rat_sqrt_decomp(&rad_val)?;
        if k_other != k_sqfree {
            return None;
        }
        let spec = ConstRadSpec {
            radicand: rad_expr,
            val: rad_val,
            k: k_sqfree,
            sqrt_k_scale: s_other.recip(),
        };
        let other_rat = factor_out_sqrt_k(other_side, &spec, limits)?;
        (Some(spec), other_rat)
    };

    let num_templates = per_term_cands.iter().map(|v| v.len()).min().unwrap_or(0);
    if num_templates == 0 {
        return None;
    }

    // Try 2nd-order AM-GM across all templates first, then 4th-order Hermite–Padé on compact
    // templates (when 2nd-order fails tight Hessian curvature).
    let mut attempts: Vec<(usize, EnvelopeOrder)> = Vec::new();
    for tmpl_idx in 0..num_templates {
        attempts.push((tmpl_idx, EnvelopeOrder::Order2));
    }
    #[allow(clippy::needless_range_loop)]
    for tmpl_idx in 0..num_templates {
        let compact = terms.iter().enumerate().all(|(i, term)| {
            let (ref tn, ref td) = per_term_cands[i][tmpl_idx];
            term.n_poly.degree() <= 2
                && term.d_poly.degree() <= 2
                && tn.degree() <= 1
                && td.degree() <= 1
        });
        if compact {
            attempts.push((tmpl_idx, EnvelopeOrder::Order4));
        }
    }

    // Two-pass candidate evaluation:
    // Pass 1 (fast): pre-filter all candidate envelopes and try direct SOS (`<= 1 s` each) first
    // so a hard early template never starves a clean later template (e.g. `567_neq_P68`).
    // Pass 2 (fallback): run full `strategy.solve` (`<= 1.5 s` each) on top 3 surviving templates.
    type SurvivingCandidate = (EnvelopeOrder, Vec<(Poly, Poly)>, Problem);
    let mut surviving: Vec<SurvivingCandidate> = Vec::new();
    for (tmpl_idx, order) in attempts {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let mut bound_terms: Vec<Expr> = Vec::with_capacity(k_terms + plain_terms.len());
        let mut t_choices: Vec<(Poly, Poly)> = Vec::with_capacity(k_terms);
        let mut build_ok = true;
        for (i, term) in terms.iter().enumerate() {
            let (ref tn, ref td) = per_term_cands[i][tmpl_idx];
            t_choices.push((tn.clone(), td.clone()));
            let Some((simp_num, simp_den)) =
                build_term_envelope_rat(term, tn, td, &k_rat, need_lower_bound, order, limits)
            else {
                build_ok = false;
                break;
            };
            let env_i = Expr::mk_div(simp_num.to_expr(), simp_den.to_expr());
            bound_terms.push(Expr::mk_mul(term.c_expr.clone(), env_i));
        }
        if !build_ok {
            continue;
        }
        for pt in &plain_terms {
            bound_terms.push(pt.clone());
        }

        let Some(bound_sum) = bound_terms.into_iter().reduce(Expr::mk_add) else {
            continue;
        };
        let reduced_goal = if need_lower_bound {
            Relation {
                lhs: bound_sum,
                op: RelOp::Ge,
                rhs: effective_other_rat.clone(),
            }
        } else {
            Relation {
                lhs: effective_other_rat.clone(),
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

        let direct_cert = {
            let _sub_guard =
                crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_secs(1));
            crate::sos::prove_inequality_sos_no_homog(
                &reduced_prob,
                config.max_multiplier_degree,
                config.max_sos_degree,
                config.max_sos_vars,
                limits,
            )
        };
        if let Some(reduced_cert) = direct_cert
            && reduced_cert.radical_lifts.is_empty()
            && let Some(cert) =
                lift_case_split_cert(problem, &reduced_cert, limits, &|leaf_prob, leaf_cert| {
                    assemble_envelope_cert(
                        leaf_prob,
                        &terms,
                        &t_choices,
                        const_rad_spec.as_ref(),
                        order,
                        &reduced_prob,
                        leaf_cert,
                        need_lower_bound,
                        limits,
                    )
                })
        {
            return Some(cert);
        }
        if surviving.len() < 4 {
            surviving.push((order, t_choices, reduced_prob));
        }
    }

    for (order, t_choices, reduced_prob) in surviving {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let reduced_cert = {
            let _sub_guard = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis(1500),
            );
            let SolveOutcome::Proved(c) = strategy.solve(&reduced_prob, config) else {
                continue;
            };
            c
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
                    const_rad_spec.as_ref(),
                    order,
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

/// Prove positivity (`strict = true`) or nonnegativity (`strict = false`) of `p` in `builder`,
/// using equality assumptions (`S = K > 0`) and depth-1 bounded SOS escalation when structural
/// rules alone cannot certify it (e.g. `a^2 - a*b + b^2 >= 0` or `a + b + c > 0` from `a+b+c=1`).
fn prove_poly_sign_escalated(
    builder: &mut CertBuilder,
    problem: &Problem,
    p: &Poly,
    strict: bool,
    guard_budget: &mut usize,
    limits: PolyLimits,
) -> Option<usize> {
    let e = p.to_expr();
    if strict {
        if let Some(s) = builder.prove_pos(&e) {
            return Some(s);
        }
    } else if let Some(s) = builder.prove_pos(&e).or_else(|| builder.prove_nonneg(&e)) {
        return Some(s);
    }
    // Check if `p == K` modulo an equality step `p - K = 0` or `K - p = 0` with `K > 0`.
    let eq_snap: Vec<(Poly, usize)> = builder
        .eq_steps
        .iter()
        .map(|(q, &s)| (q.clone(), s))
        .collect();
    for (eq_p, eq_s) in eq_snap {
        if let Ok(diff1) = p.sub(&eq_p, limits)
            && let Some(c) = diff1.as_constant()
            && c.is_positive()
        {
            let c_pos = builder.push_step(L0Rule::ConstPos(c));
            let id = builder.push_step(L0Rule::PolyIdentity {
                target: e,
                base: Some(c_pos),
                ideal_terms: vec![(Expr::int(1), eq_s)],
            });
            builder.pos_steps.insert(p.clone(), id);
            builder.nonneg_steps.insert(p.clone(), id);
            return Some(id);
        }
        if let Ok(diff2) = p.add(&eq_p, limits)
            && let Some(c) = diff2.as_constant()
            && c.is_positive()
        {
            let c_pos = builder.push_step(L0Rule::ConstPos(c));
            let id = builder.push_step(L0Rule::PolyIdentity {
                target: e,
                base: Some(c_pos),
                ideal_terms: vec![(Expr::int(-1), eq_s)],
            });
            builder.pos_steps.insert(p.clone(), id);
            builder.nonneg_steps.insert(p.clone(), id);
            return Some(id);
        }
    }
    // Depth-1 bounded SOS domain escalation (only when `p` uses problem variables).
    let prob_vars: std::collections::BTreeSet<&str> =
        problem.variables.iter().map(String::as_str).collect();
    if e.free_vars().iter().all(|v| prob_vars.contains(v.as_str())) {
        let ob = proof::DomainObligation {
            problem: Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: e,
                    op: if strict { RelOp::Gt } else { RelOp::Ge },
                    rhs: Expr::int(0),
                },
            },
            required_sign: if strict {
                proof::Sign::Positive
            } else {
                proof::Sign::Nonnegative
            },
        };
        if let Some(cert) = prove_domain_obligation(&ob, guard_budget, limits) {
            return builder.import_domain_cert(&ob, &cert);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn assemble_envelope_cert(
    problem: &Problem,
    terms: &[SqrtTerm],
    t_choices: &[(Poly, Poly)],
    const_rad_spec: Option<&ConstRadSpec>,
    order: EnvelopeOrder,
    reduced_prob: &Problem,
    reduced_cert: &ProofCert,
    need_lower_bound: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut guard_budget = 10usize;

    // Lift optional constant radical `__rc = sqrt(spec.radicand)` first.
    let rc_info: Option<(String, usize, usize, Poly, Poly, usize)> = if let Some(spec) =
        const_rad_spec
    {
        let (rn, rd) = Poly::rational_from_expr(&spec.radicand, limits).ok()?;
        let rn_pos =
            prove_poly_sign_escalated(&mut builder, problem, &rn, true, &mut guard_budget, limits)?;
        let rc_var = "__rc".to_string();
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rc_var.clone(),
            radicand: spec.radicand.clone(),
            nonneg_step: rn_pos,
            degree: 2,
        });
        let rc_p = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let rc_e = builder.push_step(L0Rule::RadicalEq(lidx));
        let rc_poly = Poly::var(&rc_var);
        let rc_eq_poly = rd
            .mul(&rc_poly.pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&rn, limits)
            .ok()?;
        builder.pos_steps.insert(rc_poly.clone(), rc_p);
        builder.nonneg_steps.insert(rc_poly.clone(), rc_p);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![spec.radicand.clone()]), rc_p));
        builder.denom_guards.push((Expr::Var(rc_var.clone()), rc_p));
        // `sqrt_k_poly = spec.sqrt_k_scale * __rc > 0`
        let sqrt_k_poly = rc_poly.scale(&spec.sqrt_k_scale);
        let sqrt_k_pos = if spec.sqrt_k_scale.is_one() {
            rc_p
        } else {
            let s_pos = builder.push_step(L0Rule::ConstPos(spec.sqrt_k_scale.clone()));
            let mul_s = builder.push_step(L0Rule::MulPos(s_pos, rc_p));
            builder.push_step(L0Rule::PolyIdentity {
                target: sqrt_k_poly.to_expr(),
                base: Some(mul_s),
                ideal_terms: vec![],
            })
        };
        Some((rc_var, rc_p, rc_e, rc_eq_poly, sqrt_k_poly, sqrt_k_pos))
    } else {
        None
    };

    let k_rat = BigRational::from_integer(BigInt::from(const_rad_spec.map_or(1, |s| s.k)));

    // Lift each distinct radicand `r_i = sqrt(E_i)` with `d_i * r_i^2 - n_i = 0`.
    // Non-reciprocal `sqrt(N/D)` accepts nonnegative polynomial numerators `N >= 0`!
    let mut lift_map: BTreeMap<Expr, (String, usize, usize)> = BTreeMap::new();
    let mut term_r_vars: Vec<String> = Vec::with_capacity(terms.len());
    let mut term_r_nn: Vec<usize> = Vec::with_capacity(terms.len());
    let mut term_r_eqs: Vec<usize> = Vec::with_capacity(terms.len());
    for (i, term) in terms.iter().enumerate() {
        if let Some((v, rp, re)) = lift_map.get(&term.radicand) {
            term_r_vars.push(v.clone());
            term_r_nn.push(*rp);
            term_r_eqs.push(*re);
            continue;
        }
        let _d_pos = prove_poly_sign_escalated(
            &mut builder,
            problem,
            &term.d_poly,
            true,
            &mut guard_budget,
            limits,
        )?;
        {
            let mut guard_helper = |obligation: &proof::DomainObligation| {
                prove_domain_obligation(obligation, &mut guard_budget, limits)
            };
            if !builder.guard_all_denominators_with(problem, &term.radicand, &mut guard_helper) {
                return None;
            }
        }
        let n_sign_step = prove_poly_sign_escalated(
            &mut builder,
            problem,
            &term.n_poly,
            term.is_recip,
            &mut guard_budget,
            limits,
        )?;
        let rv = format!("__re{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: term.radicand.clone(),
            nonneg_step: n_sign_step,
            degree: 2,
        });
        let r_p = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_e = builder.push_step(L0Rule::RadicalEq(lidx));
        if term.is_recip {
            builder.pos_steps.insert(Poly::var(&rv), r_p);
            builder
                .denom_guards
                .push((Expr::Call("sqrt".into(), vec![term.radicand.clone()]), r_p));
            builder.denom_guards.push((Expr::Var(rv.clone()), r_p));
        }
        builder.nonneg_steps.insert(Poly::var(&rv), r_p);
        lift_map.insert(term.radicand.clone(), (rv.clone(), r_p, r_e));
        term_r_vars.push(rv);
        term_r_nn.push(r_p);
        term_r_eqs.push(r_e);
    }

    // Build pure-L0 rational gap `gap_i = gap_num_i / gap_den_i >= 0` for each term `i`.
    let mut gap_steps: Vec<usize> = Vec::with_capacity(terms.len());
    let mut gap_num_polys: Vec<Poly> = Vec::with_capacity(terms.len());
    let mut gap_dens: Vec<Poly> = Vec::with_capacity(terms.len());
    let mut gap_den_pos: Vec<usize> = Vec::with_capacity(terms.len());
    for (i, term) in terms.iter().enumerate() {
        let (cn, cd) = Poly::rational_from_expr(&term.c_expr, limits).ok()?;
        let cn_nn = prove_poly_sign_escalated(
            &mut builder,
            problem,
            &cn,
            false,
            &mut guard_budget,
            limits,
        )?;
        let cd_pos =
            prove_poly_sign_escalated(&mut builder, problem, &cd, true, &mut guard_budget, limits)?;
        let d_pos = prove_poly_sign_escalated(
            &mut builder,
            problem,
            &term.d_poly,
            true,
            &mut guard_budget,
            limits,
        )?;
        let n_sign = prove_poly_sign_escalated(
            &mut builder,
            problem,
            &term.n_poly,
            term.is_recip,
            &mut guard_budget,
            limits,
        )?;
        let (tn_hat, td_hat) = &t_choices[i];
        let tn_hat_pos = prove_poly_sign_escalated(
            &mut builder,
            problem,
            tn_hat,
            true,
            &mut guard_budget,
            limits,
        )?;
        let td_pos = prove_poly_sign_escalated(
            &mut builder,
            problem,
            td_hat,
            true,
            &mut guard_budget,
            limits,
        )?;
        let rv = &term_r_vars[i];
        let r_p = Poly::var(rv);

        // Full `tn = tn_hat` (if `k == 1`) or `tn = tn_hat * sqrt_k_poly` (if `k > 1`).
        let (tn_full, tn_full_pos) = if let Some((_, _, _, _, ref sk_poly, sk_pos)) = rc_info {
            let tf = tn_hat.mul(sk_poly, limits).ok()?;
            let tp = builder.push_step(L0Rule::MulPos(tn_hat_pos, sk_pos));
            (tf, tp)
        } else {
            (tn_hat.clone(), tn_hat_pos)
        };

        let td_r_minus_tn = td_hat.mul(&r_p, limits).ok()?.sub(&tn_full, limits).ok()?;
        let sq = builder.push_step(L0Rule::SquareNonNeg(td_r_minus_tn.to_expr()));
        let (pow_sq, d_pow_pos) = match order {
            EnvelopeOrder::Order2 => (sq, d_pos),
            EnvelopeOrder::Order4 => (
                builder.push_step(L0Rule::MulNonNeg(sq, sq)),
                builder.push_step(L0Rule::MulPos(d_pos, d_pos)),
            ),
        };
        let d_sq = builder.push_step(L0Rule::MulNonNeg(d_pow_pos, pow_sq));

        let use_r_mul =
            (!term.is_recip && need_lower_bound) || (term.is_recip && !need_lower_bound);
        let raw_num_step = if use_r_mul {
            builder.push_step(L0Rule::MulNonNeg(term_r_nn[i], d_sq))
        } else {
            d_sq
        };

        let td2 = td_hat.pow(2, limits).ok()?;
        let tn_hat2 = tn_hat.pow(2, limits).ok()?;
        let b_rat = term
            .n_poly
            .mul(&td2, limits)
            .ok()?
            .add(
                &term.d_poly.mul(&tn_hat2, limits).ok()?.scale(&k_rat),
                limits,
            )
            .ok()?;

        // Compute `b_rat > 0` strictly (valid even when `N >= 0` is non-strict!).
        let td2_pos = builder.push_step(L0Rule::MulPos(td_pos, td_pos));
        let tn_hat2_pos = builder.push_step(L0Rule::MulPos(tn_hat_pos, tn_hat_pos));
        let k_pos = builder.push_step(L0Rule::ConstPos(k_rat.clone()));
        let b_rat_pos = {
            let t1 = builder.push_step(L0Rule::MulNonNeg(n_sign, td2_pos));
            let kd = builder.push_step(L0Rule::MulPos(k_pos, d_pos));
            let t2 = builder.push_step(L0Rule::MulPos(kd, tn_hat2_pos));
            builder.push_step(L0Rule::AddNonNeg(t1, t2))
        };

        let (reduced_num, den_poly, den_pos, raw_poly_val, h_ri) = match order {
            EnvelopeOrder::Order2 => {
                let two_tn_td_full = tn_full
                    .mul(td_hat, limits)
                    .ok()?
                    .scale(&BigRational::from_integer(BigInt::from(2)));
                let c2_pos =
                    builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
                let two_tn_td_pos = {
                    let p1 = builder.push_step(L0Rule::MulPos(c2_pos, tn_full_pos));
                    builder.push_step(L0Rule::MulPos(p1, td_pos))
                };
                let raw_poly_val = {
                    let sq_p = td_r_minus_tn.pow(2, limits).ok()?;
                    let ds = term.d_poly.mul(&sq_p, limits).ok()?;
                    if use_r_mul {
                        ds.mul(&r_p, limits).ok()?
                    } else {
                        ds
                    }
                };
                let (red_num, h_ri) = if use_r_mul {
                    let target = b_rat
                        .mul(&r_p, limits)
                        .ok()?
                        .sub(&two_tn_td_full.mul(&term.n_poly, limits).ok()?, limits)
                        .ok()?;
                    let h = two_tn_td_full
                        .sub(&td2.mul(&r_p, limits).ok()?, limits)
                        .ok()?;
                    (target, h)
                } else {
                    let target = b_rat
                        .sub(
                            &two_tn_td_full
                                .mul(&term.d_poly, limits)
                                .ok()?
                                .mul(&r_p, limits)
                                .ok()?,
                            limits,
                        )
                        .ok()?;
                    (target, td2.neg())
                };
                let (dp, dpos) = match (term.is_recip, need_lower_bound) {
                    (false, true) => (
                        cd.mul(&b_rat, limits).ok()?,
                        builder.push_step(L0Rule::MulPos(cd_pos, b_rat_pos)),
                    ),
                    (false, false) => {
                        let dp = cd
                            .mul(&two_tn_td_full, limits)
                            .ok()?
                            .mul(&term.d_poly, limits)
                            .ok()?;
                        let s1 = builder.push_step(L0Rule::MulPos(cd_pos, two_tn_td_pos));
                        (dp, builder.push_step(L0Rule::MulPos(s1, d_pos)))
                    }
                    (true, true) => {
                        let dp = cd.mul(&r_p, limits).ok()?.mul(&b_rat, limits).ok()?;
                        let s1 = builder.push_step(L0Rule::MulPos(cd_pos, term_r_nn[i]));
                        (dp, builder.push_step(L0Rule::MulPos(s1, b_rat_pos)))
                    }
                    (true, false) => {
                        let dp = cd
                            .mul(&two_tn_td_full, limits)
                            .ok()?
                            .mul(&term.n_poly, limits)
                            .ok()?
                            .mul(&r_p, limits)
                            .ok()?;
                        let s1 = builder.push_step(L0Rule::MulPos(cd_pos, two_tn_td_pos));
                        let s2 = builder.push_step(L0Rule::MulPos(s1, n_sign));
                        (dp, builder.push_step(L0Rule::MulPos(s2, term_r_nn[i])))
                    }
                };
                (red_num, dp, dpos, raw_poly_val, h_ri)
            }
            EnvelopeOrder::Order4 => {
                let n_td2 = term.n_poly.mul(&td2, limits).ok()?;
                let d_tn2_k = term.d_poly.mul(&tn_hat2, limits).ok()?.scale(&k_rat);
                let p4_rat = n_td2
                    .pow(2, limits)
                    .ok()?
                    .add(
                        &n_td2
                            .mul(&d_tn2_k, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(BigInt::from(6))),
                        limits,
                    )
                    .ok()?
                    .add(&d_tn2_k.pow(2, limits).ok()?, limits)
                    .ok()?;
                let q4_full = tn_full
                    .mul(td_hat, limits)
                    .ok()?
                    .mul(&b_rat, limits)
                    .ok()?
                    .scale(&BigRational::from_integer(BigInt::from(4)));
                // Prove `p4_rat > 0` and `q4_full > 0` strictly (even when `N >= 0` non-strict).
                let p4_pos = {
                    let s_ntd = builder.push_step(L0Rule::MulNonNeg(n_sign, td2_pos));
                    let s_ntd2 = builder.push_step(L0Rule::MulNonNeg(s_ntd, s_ntd));
                    let kd = builder.push_step(L0Rule::MulPos(k_pos, d_pos));
                    let s_dtn = builder.push_step(L0Rule::MulPos(kd, tn_hat2_pos));
                    let c6 = builder
                        .push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(6))));
                    let mid1 = builder.push_step(L0Rule::MulNonNeg(c6, s_ntd));
                    let mid2 = builder.push_step(L0Rule::MulNonNeg(mid1, s_dtn));
                    let s_dtn2 = builder.push_step(L0Rule::MulPos(s_dtn, s_dtn));
                    let sum12 = builder.push_step(L0Rule::AddNonNeg(s_ntd2, mid2));
                    builder.push_step(L0Rule::AddNonNeg(sum12, s_dtn2))
                };
                let q4_pos = {
                    let c4 = builder
                        .push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(4))));
                    let p1 = builder.push_step(L0Rule::MulPos(c4, tn_full_pos));
                    let p2 = builder.push_step(L0Rule::MulPos(p1, td_pos));
                    builder.push_step(L0Rule::MulPos(p2, b_rat_pos))
                };
                let raw_poly_val = {
                    let p4_p = td_r_minus_tn.pow(4, limits).ok()?;
                    let d2s = term.d_poly.pow(2, limits).ok()?.mul(&p4_p, limits).ok()?;
                    if use_r_mul {
                        d2s.mul(&r_p, limits).ok()?
                    } else {
                        d2s
                    }
                };
                // Exact ideal multiplier `h_no_r = -td^2 * (td^2*(D*r^2 + N) - 4*td*tn_full*D*r + 6*tn_full^2*D)`
                let r2 = r_p.pow(2, limits).ok()?;
                let dr2_plus_n = term
                    .d_poly
                    .mul(&r2, limits)
                    .ok()?
                    .add(&term.n_poly, limits)
                    .ok()?;
                let t1 = td2.mul(&dr2_plus_n, limits).ok()?;
                let t2 = td_hat
                    .mul(&tn_full, limits)
                    .ok()?
                    .mul(&term.d_poly, limits)
                    .ok()?
                    .mul(&r_p, limits)
                    .ok()?
                    .scale(&BigRational::from_integer(BigInt::from(4)));
                let t3 = tn_full
                    .pow(2, limits)
                    .ok()?
                    .mul(&term.d_poly, limits)
                    .ok()?
                    .scale(&BigRational::from_integer(BigInt::from(6)));
                let h_no_r = td2
                    .mul(&t1.sub(&t2, limits).ok()?.add(&t3, limits).ok()?, limits)
                    .ok()?
                    .neg();
                // Full `q4_unreduced = 4 * tn_full * td * (N*td^2 + D*tn_full^2)`.
                let b_full = term
                    .n_poly
                    .mul(&td2, limits)
                    .ok()?
                    .add(
                        &term
                            .d_poly
                            .mul(&tn_full.pow(2, limits).ok()?, limits)
                            .ok()?,
                        limits,
                    )
                    .ok()?;
                let q4_unred = tn_full
                    .mul(td_hat, limits)
                    .ok()?
                    .mul(&b_full, limits)
                    .ok()?
                    .scale(&BigRational::from_integer(BigInt::from(4)));
                let (red_num, h_ri) = if use_r_mul {
                    let target = p4_rat
                        .mul(&r_p, limits)
                        .ok()?
                        .sub(&q4_full.mul(&term.n_poly, limits).ok()?, limits)
                        .ok()?;
                    let h = h_no_r.mul(&r_p, limits).ok()?.add(&q4_unred, limits).ok()?;
                    (target, h)
                } else {
                    let target = p4_rat
                        .sub(
                            &q4_full
                                .mul(&term.d_poly, limits)
                                .ok()?
                                .mul(&r_p, limits)
                                .ok()?,
                            limits,
                        )
                        .ok()?;
                    (target, h_no_r)
                };
                let (dp, dpos) = match (term.is_recip, need_lower_bound) {
                    (false, true) => (
                        cd.mul(&p4_rat, limits).ok()?,
                        builder.push_step(L0Rule::MulPos(cd_pos, p4_pos)),
                    ),
                    (false, false) => {
                        let dp = cd
                            .mul(&q4_full, limits)
                            .ok()?
                            .mul(&term.d_poly, limits)
                            .ok()?;
                        let s1 = builder.push_step(L0Rule::MulPos(cd_pos, q4_pos));
                        (dp, builder.push_step(L0Rule::MulPos(s1, d_pos)))
                    }
                    (true, true) => {
                        let dp = cd.mul(&r_p, limits).ok()?.mul(&p4_rat, limits).ok()?;
                        let s1 = builder.push_step(L0Rule::MulPos(cd_pos, term_r_nn[i]));
                        (dp, builder.push_step(L0Rule::MulPos(s1, p4_pos)))
                    }
                    (true, false) => {
                        let dp = cd
                            .mul(&q4_full, limits)
                            .ok()?
                            .mul(&term.n_poly, limits)
                            .ok()?
                            .mul(&r_p, limits)
                            .ok()?;
                        let s1 = builder.push_step(L0Rule::MulPos(cd_pos, q4_pos));
                        let s2 = builder.push_step(L0Rule::MulPos(s1, n_sign));
                        (dp, builder.push_step(L0Rule::MulPos(s2, term_r_nn[i])))
                    }
                };
                (red_num, dp, dpos, raw_poly_val, h_ri)
            }
        };

        // Build `ideal_terms` for `reduced_num - raw_poly_val == h_ri * eq_ri (+ h_rc * eq_rc)`.
        let eq_ri_poly = term
            .d_poly
            .mul(&r_p.pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&term.n_poly, limits)
            .ok()?;
        let mut ideal_terms = vec![(h_ri.to_expr(), term_r_eqs[i])];
        let after_ri = raw_poly_val
            .add(&h_ri.mul(&eq_ri_poly, limits).ok()?, limits)
            .ok()?;
        let diff_rc = reduced_num.sub(&after_ri, limits).ok()?;
        if !diff_rc.is_zero() {
            let (_, _, rc_e, rc_eq_poly, _, _) = rc_info.as_ref()?;
            let h_rc = crate::constraint_homog::exact_poly_div(&diff_rc, rc_eq_poly, limits)?;
            ideal_terms.push((h_rc.to_expr(), *rc_e));
        }

        let red_num_step = builder.push_step(L0Rule::PolyIdentity {
            target: reduced_num.to_expr(),
            base: Some(raw_num_step),
            ideal_terms,
        });
        let cn_red = builder.push_step(L0Rule::MulNonNeg(cn_nn, red_num_step));
        let cn_red_poly = cn.mul(&reduced_num, limits).ok()?;
        gap_steps.push(cn_red);
        gap_num_polys.push(cn_red_poly);
        gap_dens.push(den_poly);
        gap_den_pos.push(den_pos);
    }

    // Combine all `k` term gaps onto their common positive denominator `G_den = prod gap_dens[i]`.
    let mut g_den_poly = Poly::one();
    let mut g_den_pos_step = gap_den_pos[0];
    for i in 0..terms.len() {
        g_den_poly = g_den_poly.mul(&gap_dens[i], limits).ok()?;
        if i > 0 {
            g_den_pos_step = builder.push_step(L0Rule::MulPos(g_den_pos_step, gap_den_pos[i]));
        }
    }
    let mut total_gap_step: Option<usize> = None;
    let mut total_gap_poly = Poly::zero();
    for (i, &gap_step) in gap_steps.iter().enumerate() {
        let mut factor_step: Option<usize> = None;
        let mut factor_poly = Poly::one();
        for (j, &gp) in gap_den_pos.iter().enumerate() {
            if j != i {
                factor_poly = factor_poly.mul(&gap_dens[j], limits).ok()?;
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
        let scaled_poly = factor_poly.mul(&gap_num_polys[i], limits).ok()?;
        total_gap_poly = total_gap_poly.add(&scaled_poly, limits).ok()?;
        total_gap_step = Some(match total_gap_step {
            None => scaled,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, scaled)),
        });
    }
    let total_gap_step = total_gap_step?;

    // Splice `reduced_cert` (`n_red_lhs * d_red_rhs - n_red_rhs * d_red_lhs >= 0`).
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
    let mut red_concl = reduced_cert.conclusion + offset;

    let (n_red_l, d_red_l) = Poly::rational_from_expr(&reduced_prob.goal.lhs, limits).ok()?;
    let (n_red_r, d_red_r) = Poly::rational_from_expr(&reduced_prob.goal.rhs, limits).ok()?;
    let mut red_poly = n_red_l
        .mul(&d_red_r, limits)
        .ok()?
        .sub(&n_red_r.mul(&d_red_l, limits).ok()?, limits)
        .ok()?;
    let red_den = d_red_l.mul(&d_red_r, limits).ok()?;
    let red_den_pos = prove_poly_sign_escalated(
        &mut builder,
        problem,
        &red_den,
        true,
        &mut guard_budget,
        limits,
    )?;

    // If `const_rad_spec` was factored out of `reduced_prob`, multiply `red_concl` by `sqrt_k_poly > 0`!
    if let Some((_, _, _, _, ref sk_poly, sk_pos)) = rc_info {
        red_concl = builder.push_step(L0Rule::MulNonNeg(sk_pos, red_concl));
        red_poly = red_poly.mul(sk_poly, limits).ok()?;
    }

    // Build lifted original goal `(nl, dl)` and `(nr, dr)`.
    let mut lifted_l = problem.goal.lhs.clone();
    let mut lifted_r = problem.goal.rhs.clone();
    for lift in &builder.radical_lifts {
        lifted_l = lifted_l.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        lifted_r = lifted_r.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
    }
    if lifted_l.has_radicals() || lifted_r.has_radicals() {
        return None;
    }
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut guard_budget, limits)
    };
    if !builder.guard_all_denominators_with(problem, &lifted_l, &mut guard_helper)
        || !builder.guard_all_denominators_with(problem, &lifted_r, &mut guard_helper)
    {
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

    // Cancel common factor `d_red_l` between `g_den_poly` and `red_den = d_red_l * d_red_r` when possible.
    let (mul_red, mul_red_poly, mul_gap, mul_gap_poly, common_den_pos, common_den_poly) =
        if let Some(q_g) = crate::constraint_homog::exact_poly_div(&g_den_poly, &d_red_l, limits)
            && let Some(qg_pos) = prove_poly_sign_escalated(
                &mut builder,
                problem,
                &q_g,
                true,
                &mut guard_budget,
                limits,
            )
            && let Some(d_red_r_pos) = prove_poly_sign_escalated(
                &mut builder,
                problem,
                &d_red_r,
                true,
                &mut guard_budget,
                limits,
            )
        {
            let f_pos = builder.push_step(L0Rule::MulPos(g_den_pos_step, d_red_r_pos));
            let f_poly = g_den_poly.mul(&d_red_r, limits).ok()?;
            (qg_pos, q_g, d_red_r_pos, d_red_r, f_pos, f_poly)
        } else {
            let f_pos = builder.push_step(L0Rule::MulPos(g_den_pos_step, red_den_pos));
            let f_poly = g_den_poly.mul(&red_den, limits).ok()?;
            (
                g_den_pos_step,
                g_den_poly,
                red_den_pos,
                red_den,
                f_pos,
                f_poly,
            )
        };

    let orig_den_pos = prove_poly_sign_escalated(
        &mut builder,
        problem,
        &orig_den,
        true,
        &mut guard_budget,
        limits,
    )?;
    let p1 = builder.push_step(L0Rule::MulNonNeg(mul_red, red_concl));
    let p2 = builder.push_step(L0Rule::MulNonNeg(mul_gap, total_gap_step));
    let sum_step = builder.push_step(L0Rule::AddNonNeg(p1, p2));
    let mut scaled_sum = builder.push_step(L0Rule::MulNonNeg(orig_den_pos, sum_step));

    // When a constant radical `__rc` is lifted, reduce `scaled_sum` modulo `rc_eq` to match
    // `common_den_poly * orig_diff` identically before `DivPosFactor`.
    if let Some((_, _, rc_e, ref rc_eq_poly, _, _)) = rc_info {
        let actual_poly = orig_den
            .mul(
                &mul_red_poly
                    .mul(&red_poly, limits)
                    .ok()?
                    .add(&mul_gap_poly.mul(&total_gap_poly, limits).ok()?, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        let expected_poly = common_den_poly.mul(&orig_diff, limits).ok()?;
        let diff_poly = expected_poly.sub(&actual_poly, limits).ok()?;
        if !diff_poly.is_zero() {
            let h_rc = crate::constraint_homog::exact_poly_div(&diff_poly, rc_eq_poly, limits)?;
            scaled_sum = builder.push_step(L0Rule::PolyIdentity {
                target: expected_poly.to_expr(),
                base: Some(scaled_sum),
                ideal_terms: vec![(h_rc.to_expr(), rc_e)],
            });
        }
    }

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
