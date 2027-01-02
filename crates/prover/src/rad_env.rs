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
    if crate::search::deadline_exceeded() {
        return None;
    }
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
            let _sub_guard = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis(1000),
            );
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
        if surviving.len() < 8 {
            surviving.push((order, t_choices, reduced_prob));
        }
    }

    for (order, t_choices, reduced_prob) in surviving {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let reduced_cert = {
            let _sub_guard = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis(1200),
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
    if p.degree() <= 1
        && let Some(s) = crate::sos::try_prove_linear_farkas_in_builder(builder, p, strict, limits)
    {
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

/// Clone a `CertBuilder` snapshot (all fields are public).
fn clone_builder(src: &CertBuilder) -> CertBuilder {
    CertBuilder {
        steps: src.steps.clone(),
        radical_lifts: src.radical_lifts.clone(),
        denom_guards: src.denom_guards.clone(),
        pos_steps: src.pos_steps.clone(),
        nonneg_steps: src.nonneg_steps.clone(),
        nz_steps: src.nz_steps.clone(),
        eq_steps: src.eq_steps.clone(),
        limits: src.limits,
    }
}

/// Info for one lifted `sqrt(R_j)` atom: `(var_name, N_j, D_j, r_nn_step, r_eq_step)`.
struct LiftedSqrtInfo {
    var: String,
    num: Poly,
    den: Poly,
    nn_step: usize,
    eq_step: usize,
}

/// For a nonempty subset `sig` of lifted `sqrt` indices, compute:
/// - `M = prod_{j in sig} r_j`
/// - `M_nn` step proving `M >= 0`
/// - `(N_M, D_M)` where `D_M * M^2 - N_M == sum_a h_a * eq_a`
/// - `ideal_terms` witnessing `D_M * M^2 - N_M = 0`.
#[allow(clippy::type_complexity)]
fn rad_monom_sq_data(
    sig: &[usize],
    lifts: &[LiftedSqrtInfo],
    builder: &mut CertBuilder,
    limits: PolyLimits,
) -> Option<(Poly, usize, Poly, Poly, Vec<(Expr, usize)>)> {
    if sig.is_empty() {
        return None;
    }
    let mut m_poly = Poly::one();
    let mut m_nn: Option<usize> = None;
    let mut n_prod = Poly::one();
    let mut d_prod = Poly::one();
    for &j in sig {
        let info = lifts.get(j)?;
        m_poly = m_poly.mul(&Poly::var(&info.var), limits).ok()?;
        m_nn = Some(match m_nn {
            None => info.nn_step,
            Some(prev) => builder.push_step(L0Rule::MulNonNeg(prev, info.nn_step)),
        });
        n_prod = n_prod.mul(&info.num, limits).ok()?;
        d_prod = d_prod.mul(&info.den, limits).ok()?;
    }
    // Telescoping identity:
    // `prod (D_a * r_a^2) - prod N_a == sum_a (prod_{b < a} N_b) * (prod_{b > a} D_b * r_b^2) * (D_a * r_a^2 - N_a)`.
    let mut ideal_terms: Vec<(Expr, usize)> = Vec::with_capacity(sig.len());
    for a in 0..sig.len() {
        let mut coeff = Poly::one();
        for &jb in &sig[..a] {
            coeff = coeff.mul(&lifts[jb].num, limits).ok()?;
        }
        for &jb in &sig[(a + 1)..] {
            let dr2 = lifts[jb]
                .den
                .mul(&Poly::var(&lifts[jb].var).pow(2, limits).ok()?, limits)
                .ok()?;
            coeff = coeff.mul(&dr2, limits).ok()?;
        }
        ideal_terms.push((coeff.to_expr(), lifts[sig[a]].eq_step));
    }
    Some((m_poly, m_nn?, n_prod, d_prod, ideal_terms))
}

/// Prove a radical-free polynomial inequality `poly >= 0` (or `> 0`) on `problem` using fast
/// pure-L0 solvers, returning a certificate with `radical_lifts.is_empty()`.
/// Set `allow_homog = false` whenever the resulting certificate will be spliced into a `CaseSplit`
/// branch (so `HomogUnit` never collides with an inhomogeneous split assumption like `-U >= 0`).
fn solve_radfree_poly_cert(
    problem: &Problem,
    poly: &Poly,
    is_strict: bool,
    allow_homog: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let sub_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: poly.to_expr(),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        },
    };
    if find_counterexample(&sub_prob, 128).is_some() {
        return None;
    }
    // 1. Direct structural / CertBuilder sign check + Linear Farkas cone (instant).
    {
        let mut b = CertBuilder::new(limits);
        b.seed_assumptions(&sub_prob);
        let id_opt = if is_strict {
            b.prove_pos(&poly.to_expr())
        } else {
            b.prove_nonneg(&poly.to_expr())
        }
        .or_else(|| {
            if poly.degree() <= 1 {
                crate::sos::try_prove_linear_farkas_in_builder(&mut b, poly, is_strict, limits)
            } else {
                None
            }
        });
        if let Some(id) = id_opt {
            let c = b.finish(id);
            if verify_proof(&sub_prob, &c, limits).is_ok() {
                return Some(c);
            }
        }
    }
    // 2. Fast algebraic + SOS + symmetry SOS portfolio under bounded sub-deadline.
    // When equality constraints exist (e.g. `a+b+c = 1`), run SOS FIRST
    // so Upgrade A homogenization discharges it in milliseconds without starving behind equality SDP.
    let n = sub_prob.variables.len();
    let max_d = if n <= 3 { 10 } else { 8 };
    let has_eq = sub_prob.assumptions.iter().any(|a| a.op == RelOp::Eq);
    let run_sos = |prob: &Problem| -> Option<ProofCert> {
        if allow_homog {
            crate::sos::prove_inequality_sos(prob, 2, max_d, n.max(4), limits)
        } else {
            crate::sos::prove_inequality_sos_no_homog(prob, 2, max_d, n.max(4), limits)
        }
    };
    let cert = crate::buffalo::prove_via_buffalo_way(&sub_prob, false, limits)
        .or_else(|| crate::sos::prove_via_sparse_newton_sos(&sub_prob, limits))
        .or_else(|| {
            if has_eq {
                let _g = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(900),
                );
                run_sos(&sub_prob)
            } else {
                let _g = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(600),
                );
                crate::sparse_sos::prove_via_symmetry_sos(&sub_prob, limits)
            }
        })
        .or_else(|| {
            if allow_homog {
                crate::subst::prove_via_even_power_subst(&sub_prob, 2, max_d, n.max(4), limits)
            } else {
                None
            }
        })
        .or_else(|| {
            if has_eq {
                let _g = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(600),
                );
                crate::sparse_sos::prove_via_symmetry_sos(&sub_prob, limits)
            } else {
                let _g = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(900),
                );
                run_sos(&sub_prob)
            }
        })
        .or_else(|| crate::buffalo::prove_via_buffalo_way(&sub_prob, true, limits))?;
    if cert.radical_lifts.is_empty()
        && (allow_homog || cert.homogenization.is_none())
        && verify_proof(&sub_prob, &cert, limits).is_ok()
    {
        return Some(cert);
    }
    None
}

/// Splice a leaf radical-free `ProofCert` (with no `case_split` and no `radical_lifts`) into `builder`.
fn splice_leaf_cert(
    builder: &mut CertBuilder,
    sub_cert: &ProofCert,
) -> Option<(usize, Option<Homogenization>)> {
    if !sub_cert.radical_lifts.is_empty() || sub_cert.case_split.is_some() {
        return None;
    }
    let offset = builder.steps.len();
    let homog = sub_cert.homogenization.as_ref().map(|h| Homogenization {
        scale_sum: h.scale_sum.clone(),
        pos_sum_step: h.pos_sum_step.map(|s| s + offset),
        check_origin: h.check_origin,
    });
    for (de, sid) in &sub_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    for r in &sub_cert.steps {
        builder.push_step(shift_rule(r, offset));
    }
    Some((sub_cert.conclusion + offset, homog))
}

/// Prove `poly >= 0` (or `> 0`) inline inside `builder`, falling back to `prove_domain_obligation`
/// or `solve_radfree_poly_cert` (only accepting non-splitting, non-homogenized certs).
fn prove_poly_inline(
    builder: &mut CertBuilder,
    problem: &Problem,
    poly: &Poly,
    strict: bool,
    budget: &mut usize,
    limits: PolyLimits,
) -> Option<usize> {
    if let Some(s) = prove_poly_sign_escalated(builder, problem, poly, strict, budget, limits) {
        return Some(s);
    }
    let cert = solve_radfree_poly_cert(problem, poly, strict, false, limits)?;
    if cert.homogenization.is_some() || cert.case_split.is_some() {
        return None;
    }
    let (id, _) = splice_leaf_cert(builder, &cert)?;
    Some(id)
}

/// Reduce any `r_j^2` (for polynomial radicands `D_j == 1`) in `p` modulo `r_j^2 - N_j = 0`,
/// returning `(reduced_p, ideal_terms)` such that `p - reduced_p == sum h_k * eq_k`.
fn reduce_sqrt_squares(
    p: &Poly,
    lifts: &[LiftedSqrtInfo],
    limits: PolyLimits,
) -> Option<(Poly, Vec<(Expr, usize)>)> {
    let mut cur = p.clone();
    let mut quot_map: BTreeMap<usize, Poly> = BTreeMap::new();
    for _ in 0..8 {
        let mut changed = false;
        for info in lifts {
            if info.den != Poly::one() {
                continue;
            }
            let r_var = &info.var;
            let mut next_cur = Poly::zero();
            let mut q_add = Poly::zero();
            for (m, c) in cur.terms() {
                let e = m.powers().get(r_var).copied().unwrap_or(0);
                if e >= 2 {
                    changed = true;
                    let mut rem_pows = m.powers().clone();
                    if e == 2 {
                        rem_pows.remove(r_var);
                    } else {
                        rem_pows.insert(r_var.clone(), e - 2);
                    }
                    let mut rem_poly = Poly::constant(c.clone());
                    for (v, &pe) in &rem_pows {
                        rem_poly = rem_poly
                            .mul(&Poly::var(v).pow(pe, limits).ok()?, limits)
                            .ok()?;
                    }
                    q_add = q_add.add(&rem_poly, limits).ok()?;
                    let repl = rem_poly.mul(&info.num, limits).ok()?;
                    next_cur = next_cur.add(&repl, limits).ok()?;
                } else {
                    let mut term_p = Poly::constant(c.clone());
                    for (v, &pe) in m.powers() {
                        term_p = term_p
                            .mul(&Poly::var(v).pow(pe, limits).ok()?, limits)
                            .ok()?;
                    }
                    next_cur = next_cur.add(&term_p, limits).ok()?;
                }
            }
            if !q_add.is_zero() {
                cur = next_cur;
                let entry = quot_map.entry(info.eq_step).or_insert_with(Poly::zero);
                *entry = entry.add(&q_add, limits).ok()?;
            }
        }
        if !changed {
            break;
        }
    }
    let ideal_terms: Vec<(Expr, usize)> = quot_map
        .into_iter()
        .filter(|(_, q)| !q.is_zero())
        .map(|(s, q)| (q.to_expr(), s))
        .collect();
    Some((cur, ideal_terms))
}

/// Split `p` by radical variable signature (`sig = sorted indices of lifted sqrt vars with exp 1`).
/// Returns `(u_radfree, terms: Vec<(sig, V_s)>)`, failing if any radical var still has exponent >= 2.
#[allow(clippy::type_complexity)]
fn decompose_by_rad_sigs(
    p: &Poly,
    lifts: &[LiftedSqrtInfo],
    limits: PolyLimits,
) -> Option<(Poly, Vec<(Vec<usize>, Poly)>)> {
    let rad_idx: BTreeMap<&str, usize> = lifts
        .iter()
        .enumerate()
        .map(|(i, l)| (l.var.as_str(), i))
        .collect();
    let mut u_poly = Poly::zero();
    let mut groups: BTreeMap<Vec<usize>, Poly> = BTreeMap::new();
    for (m, c) in p.terms() {
        let mut sig: Vec<usize> = Vec::new();
        let mut base_p = Poly::constant(c.clone());
        for (v, &e) in m.powers() {
            if let Some(&ri) = rad_idx.get(v.as_str()) {
                if e != 1 {
                    return None;
                }
                sig.push(ri);
            } else {
                base_p = base_p
                    .mul(&Poly::var(v).pow(e, limits).ok()?, limits)
                    .ok()?;
            }
        }
        sig.sort_unstable();
        if sig.is_empty() {
            u_poly = u_poly.add(&base_p, limits).ok()?;
        } else {
            let entry = groups.entry(sig).or_insert_with(Poly::zero);
            *entry = entry.add(&base_p, limits).ok()?;
        }
    }
    let terms: Vec<(Vec<usize>, Poly)> =
        groups.into_iter().filter(|(_, vp)| !vp.is_zero()).collect();
    Some((u_poly, terms))
}

/// Helper: check whether `p` contains any variable from `lifts`.
fn poly_has_any_lift_var(p: &Poly, lifts: &[LiftedSqrtInfo]) -> bool {
    p.terms()
        .keys()
        .any(|m| lifts.iter().any(|l| m.powers().contains_key(&l.var)))
}

/// Fallback root-lifting helper supporting nested constant radicals (`sqrt(2)`, `sqrt(3)`, `sqrt(5)`, etc.),
/// where an outer radicand like `a^2 + b^2 + sqrt(2)*a + sqrt(2)*b + 1` requires SOS modulo `__r0^2 - 2 = 0`
/// to certify its nonnegativity in pure L0.
fn lift_roots_with_const_sos<F>(
    problem: &Problem,
    limits: PolyLimits,
    helper: &mut F,
) -> Option<(CertBuilder, Expr, Expr)>
where
    F: FnMut(&proof::DomainObligation) -> Option<ProofCert>,
{
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();

    let mut radicands: Vec<(Expr, u32)> = lifted_lhs
        .sqrt_radicands()
        .into_iter()
        .chain(lifted_rhs.sqrt_radicands())
        .map(|r| (r, 2u32))
        .collect();
    radicands.extend(lifted_lhs.frac_power_radicands());
    radicands.extend(lifted_rhs.frac_power_radicands());
    radicands
        .sort_by_cached_key(|(r, _)| r.sqrt_radicands().len() + r.frac_power_radicands().len());

    let mut seen: std::collections::BTreeSet<(Expr, u32)> = std::collections::BTreeSet::new();
    let mut lift_idx = 0usize;
    // Track lifted constant radicals `(var, deg, const_rad_expr, nn_step, eq_step)`.
    let mut const_lifted: Vec<(String, u32, Expr, usize, usize)> = Vec::new();

    for (raw_rad, deg) in radicands {
        let mut rad = raw_rad;
        if rad.has_radicals() {
            for lift in &builder.radical_lifts {
                rad = rad.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            }
        }
        if rad.has_radicals() || !seen.insert((rad.clone(), deg)) {
            continue;
        }
        if !builder.guard_all_denominators_with(problem, &rad, helper) {
            return None;
        }
        let (rad_n, rad_d) = Poly::rational_from_expr(&rad, limits).ok()?;
        let (rad_n, rad_d) = if builder.negative_product(&rad_d, &Poly::one()) == Some(true) {
            (rad_n.neg(), rad_d.neg())
        } else {
            (rad_n, rad_d)
        };
        let rad_n_expr = rad_n.to_expr();
        let prob_var_set: std::collections::BTreeSet<&str> =
            problem.variables.iter().map(String::as_str).collect();
        let uses_const_rad = rad_n_expr
            .free_vars()
            .iter()
            .any(|v| !prob_var_set.contains(v.as_str()));

        let (nonneg_step, is_strict_pos) = if !uses_const_rad {
            if let Some(ps) =
                builder.resolve_sign_with(problem, &rad_n_expr, proof::Sign::Positive, helper)
            {
                (ps, true)
            } else {
                (
                    builder.resolve_sign_with(
                        problem,
                        &rad_n_expr,
                        proof::Sign::Nonnegative,
                        helper,
                    )?,
                    false,
                )
            }
        } else {
            // Certify `rad_n >= 0` via SOS on `[problem.variables..., const_vars...]` modulo `r^2 = c`!
            if const_lifted.is_empty() || const_lifted.len() > 2 {
                return None;
            }
            let mut aux_vars = problem.variables.clone();
            let mut aux_assumps = problem.assumptions.clone();
            let base_assump_len = aux_assumps.len();
            let mut extra_step_map: Vec<usize> = Vec::new();
            for (cv, cdeg, cr_expr, c_nn, c_eq) in &const_lifted {
                aux_vars.push(cv.clone());
                aux_assumps.push(Relation {
                    lhs: Expr::Var(cv.clone()),
                    op: RelOp::Gt,
                    rhs: Expr::int(0),
                });
                extra_step_map.push(*c_nn);
                aux_assumps.push(Relation {
                    lhs: Expr::mk_pow(Expr::Var(cv.clone()), Expr::int(*cdeg as i64)),
                    op: RelOp::Eq,
                    rhs: cr_expr.clone(),
                });
                extra_step_map.push(*c_eq);
            }
            let aux_prob = Problem {
                variables: aux_vars,
                assumptions: aux_assumps,
                goal: Relation {
                    lhs: rad_n_expr.clone(),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                },
            };
            let aux_cert = crate::sos::prove_inequality_sos_no_homog(
                &aux_prob,
                1,
                6,
                aux_prob.variables.len().max(4),
                limits,
            )?;
            if aux_cert.case_split.is_some()
                || aux_cert.homogenization.is_some()
                || !aux_cert.radical_lifts.is_empty()
            {
                return None;
            }
            let mut step_remap: Vec<usize> = Vec::with_capacity(aux_cert.steps.len());
            for rule in &aux_cert.steps {
                let mapped_id = match rule {
                    L0Rule::Assume(idx) if *idx >= base_assump_len => {
                        *extra_step_map.get(*idx - base_assump_len)?
                    }
                    other => {
                        let r = match other {
                            L0Rule::AddNonNeg(a, b) => {
                                L0Rule::AddNonNeg(*step_remap.get(*a)?, *step_remap.get(*b)?)
                            }
                            L0Rule::MulNonNeg(a, b) => {
                                L0Rule::MulNonNeg(*step_remap.get(*a)?, *step_remap.get(*b)?)
                            }
                            L0Rule::MulPos(a, b) => {
                                L0Rule::MulPos(*step_remap.get(*a)?, *step_remap.get(*b)?)
                            }
                            L0Rule::WeakenGtToGe(a) => L0Rule::WeakenGtToGe(*step_remap.get(*a)?),
                            L0Rule::InvertPos(a) => L0Rule::InvertPos(*step_remap.get(*a)?),
                            L0Rule::InvertNeg(a) => L0Rule::InvertNeg(*step_remap.get(*a)?),
                            L0Rule::PolyIdentity {
                                target,
                                base,
                                ideal_terms,
                            } => L0Rule::PolyIdentity {
                                target: target.clone(),
                                base: match base {
                                    None => None,
                                    Some(b) => Some(*step_remap.get(*b)?),
                                },
                                ideal_terms: ideal_terms
                                    .iter()
                                    .map(|(h, s)| step_remap.get(*s).map(|&ms| (h.clone(), ms)))
                                    .collect::<Option<Vec<_>>>()?,
                            },
                            L0Rule::DivPosFactor {
                                product_step,
                                pos_factor_step,
                                quotient,
                            } => L0Rule::DivPosFactor {
                                product_step: *step_remap.get(*product_step)?,
                                pos_factor_step: *step_remap.get(*pos_factor_step)?,
                                quotient: quotient.clone(),
                            },
                            L0Rule::NonNegSquareDiff {
                                lhs_nonneg,
                                rhs_nonneg,
                                sq_diff,
                            } => L0Rule::NonNegSquareDiff {
                                lhs_nonneg: *step_remap.get(*lhs_nonneg)?,
                                rhs_nonneg: *step_remap.get(*rhs_nonneg)?,
                                sq_diff: *step_remap.get(*sq_diff)?,
                            },
                            simple => simple.clone(),
                        };
                        builder.push_step(r)
                    }
                };
                step_remap.push(mapped_id);
            }
            (*step_remap.get(aux_cert.conclusion)?, false)
        };

        let fresh_var = loop {
            let v = format!("__r{lift_idx}");
            lift_idx += 1;
            if !problem.variables.contains(&v) {
                break v;
            }
        };
        let lift_id = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: fresh_var.clone(),
            radicand: rad.clone(),
            nonneg_step,
            degree: deg,
        });
        let r_nonneg = builder.push_step(L0Rule::RadicalNonNeg(lift_id));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lift_id));
        builder.nonneg_steps.insert(Poly::var(&fresh_var), r_nonneg);
        if is_strict_pos {
            builder.pos_steps.insert(Poly::var(&fresh_var), r_nonneg);
        }
        if rad_n.degree() == 0 && rad_d.degree() == 0 {
            const_lifted.push((fresh_var.clone(), deg, rad.clone(), r_nonneg, r_eq));
        }
        let power = Poly::var(&fresh_var).pow(deg, limits).ok()?;
        let equation = rad_d.mul(&power, limits).ok()?.sub(&rad_n, limits).ok()?;
        builder.eq_steps.insert(equation, r_eq);
        lifted_lhs = lifted_lhs.replace_frac_power(&rad, deg, &fresh_var);
        lifted_rhs = lifted_rhs.replace_frac_power(&rad, deg, &fresh_var);
    }

    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }
    Some((builder, lifted_lhs, lifted_rhs))
}

/// Pure-L0 Single Cube-Root Elimination via `L0Rule::NonNegSquareDiff` (`k = 3`):
/// Handles 1-cuberoot goals `U + V * r >= 0` (`D_r * r^3 - N_r = 0`, `r >= 0`, `D_r > 0`)
/// by certifying `V^3 * N_r + D_r * U^3 >= 0` (when `V >= 0`) or `D_r * U^3 - (-V)^3 * N_r >= 0`
/// (when `-V >= 0`) and linking back via `NonNegSquareDiff` (`k = 3`) + `DivPosFactor`.
fn prove_via_single_cuberoot_diff(
    problem: &Problem,
    probe_builder: &CertBuilder,
    lifted_lhs: &Expr,
    lifted_rhs: &Expr,
    is_strict: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if probe_builder.radical_lifts.len() != 1 || probe_builder.radical_lifts[0].degree != 3 {
        return None;
    }
    let mut pb = clone_builder(probe_builder);
    let mut guard_budget = 8usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut guard_budget, limits)
    };
    if !pb.guard_all_denominators_with(problem, lifted_lhs, &mut guard_helper)
        || !pb.guard_all_denominators_with(problem, lifted_rhs, &mut guard_helper)
    {
        return None;
    }
    let (n1, d1) = Poly::rational_from_expr(lifted_lhs, limits).ok()?;
    let (n2, d2) = Poly::rational_from_expr(lifted_rhs, limits).ok()?;
    let neg_denom = pb.negative_product(&d1, &d2).unwrap_or(false);
    let raw_diff = n1
        .mul(&d2, limits)
        .ok()?
        .sub(&n2.mul(&d1, limits).ok()?, limits)
        .ok()?;
    let raw_target = if matches!(problem.goal.op, RelOp::Le | RelOp::Lt) ^ neg_denom {
        raw_diff.neg()
    } else {
        raw_diff
    };
    let (target_poly, stripped_pos) = crate::sos::strip_lcm_excess_factor(
        &mut pb,
        lifted_lhs,
        lifted_rhs,
        &d1,
        &d2,
        &raw_target,
        limits,
    );

    let rl = pb.radical_lifts[0].clone();
    let (rn, rd) = Poly::rational_from_expr(&rl.radicand, limits).ok()?;
    let r_nn_step = pb.push_step(L0Rule::RadicalNonNeg(0));
    let r_eq_step = pb.push_step(L0Rule::RadicalEq(0));
    let r_var = rl.var.clone();
    let r_poly = Poly::var(&r_var);

    // Require `target_poly` to be affine in `r_var`: `U + V * r_var` (deg <= 1 in `r_var`).
    let mut u_poly = Poly::zero();
    let mut v_poly = Poly::zero();
    for (m, c) in target_poly.terms() {
        let er = m.powers().get(&r_var).copied().unwrap_or(0);
        if er > 1 {
            return None;
        }
        let mut base_p = Poly::constant(c.clone());
        for (v, &e) in m.powers() {
            if v != &r_var {
                base_p = base_p
                    .mul(&Poly::var(v).pow(e, limits).ok()?, limits)
                    .ok()?;
            }
        }
        if er == 0 {
            u_poly = u_poly.add(&base_p, limits).ok()?;
        } else {
            v_poly = v_poly.add(&base_p, limits).ok()?;
        }
    }
    if v_poly.is_zero() {
        return None;
    }

    let finalize_target =
        |builder: &mut CertBuilder, t_step: usize, homog: Option<Homogenization>| -> ProofCert {
            let mut concl = t_step;
            if let Some(pos_s) = stripped_pos {
                let mul_s = if is_strict {
                    builder.push_step(L0Rule::MulPos(concl, pos_s))
                } else {
                    builder.push_step(L0Rule::MulNonNeg(concl, pos_s))
                };
                concl = builder.push_step(L0Rule::PolyIdentity {
                    target: raw_target.to_expr(),
                    base: Some(mul_s),
                    ideal_terms: vec![],
                });
            }
            let mut cert = builder.finish(concl);
            cert.homogenization = homog;
            cert
        };

    let mut b_probe = clone_builder(&pb);
    let mut bud = 6usize;

    // Case A: `V >= 0` -> `V * r >= -U`.
    if prove_poly_inline(&mut b_probe, problem, &v_poly, false, &mut bud, limits).is_some() {
        let cb_poly = v_poly
            .pow(3, limits)
            .ok()?
            .mul(&rn, limits)
            .ok()?
            .add(&rd.mul(&u_poly.pow(3, limits).ok()?, limits).ok()?, limits)
            .ok()?;
        if cb_poly.degree() > 14 {
            return None;
        }
        let u_expr = u_poly.to_expr();
        let mut neg_u_prob = problem.clone();
        neg_u_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(u_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let cb_cert = solve_radfree_poly_cert(&neg_u_prob, &cb_poly, is_strict, false, limits)
            .or_else(|| {
                solve_radfree_poly_cert(problem, &cb_poly, is_strict, false, limits)
                    .filter(|c| c.case_split.is_none())
            })?;

        let pos_branch = {
            let mut bp = clone_builder(&pb);
            let mut bud_p = 4usize;
            let u_a = bp.push_step(L0Rule::Assume(problem.assumptions.len()));
            let v_nn = prove_poly_inline(&mut bp, problem, &v_poly, false, &mut bud_p, limits)?;
            let vr_nn = bp.push_step(L0Rule::MulNonNeg(v_nn, r_nn_step));
            let sum_s = bp.push_step(L0Rule::AddNonNeg(u_a, vr_nn));
            let p_s = bp.push_step(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(sum_s),
                ideal_terms: vec![],
            });
            finalize_target(&mut bp, p_s, None)
        };

        let neg_branch =
            lift_case_split_cert(&neg_u_prob, &cb_cert, limits, &|leaf_prob, leaf_cb| {
                let mut bn = clone_builder(&pb);
                let mut bud_n = 6usize;
                let neg_u_a = bn.push_step(L0Rule::Assume(problem.assumptions.len()));
                let v_nn =
                    prove_poly_inline(&mut bn, leaf_prob, &v_poly, false, &mut bud_n, limits)?;
                let vr_nn = bn.push_step(L0Rule::MulNonNeg(v_nn, r_nn_step));
                let (cb_s, homog) = splice_leaf_cert(&mut bn, leaf_cb)?;
                // `D_r * ((V*r)^3 - (-U)^3) = (V^3 * N_r + D_r * U^3) + V^3 * (D_r * r^3 - N_r)`
                let vr3_plus_u3 = v_poly
                    .mul(&r_poly, limits)
                    .ok()?
                    .pow(3, limits)
                    .ok()?
                    .add(&u_poly.pow(3, limits).ok()?, limits)
                    .ok()?;
                let v3_expr = v_poly.pow(3, limits).ok()?.to_expr();
                let diff3_s = if rd == Poly::one() {
                    bn.push_step(L0Rule::PolyIdentity {
                        target: vr3_plus_u3.to_expr(),
                        base: Some(cb_s),
                        ideal_terms: vec![(v3_expr, r_eq_step)],
                    })
                } else {
                    let rd_pos =
                        prove_poly_inline(&mut bn, leaf_prob, &rd, true, &mut bud_n, limits)?;
                    let prod_s = bn.push_step(L0Rule::PolyIdentity {
                        target: rd.mul(&vr3_plus_u3, limits).ok()?.to_expr(),
                        base: Some(cb_s),
                        ideal_terms: vec![(v3_expr, r_eq_step)],
                    });
                    bn.push_step(L0Rule::DivPosFactor {
                        product_step: prod_s,
                        pos_factor_step: rd_pos,
                        quotient: vr3_plus_u3.to_expr(),
                    })
                };
                let diff_s = bn.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: vr_nn,
                    rhs_nonneg: neg_u_a,
                    sq_diff: diff3_s,
                });
                let p_s = bn.push_step(L0Rule::PolyIdentity {
                    target: target_poly.to_expr(),
                    base: Some(diff_s),
                    ideal_terms: vec![],
                });
                let c = finalize_target(&mut bn, p_s, homog);
                verify_proof(leaf_prob, &c, limits).ok()?;
                Some(c)
            })?;

        let full_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(verify::CaseSplitCert {
                split_expr: u_expr,
                nonneg_branch: Box::new(pos_branch),
                nonpos_branch: Box::new(neg_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        if verify_proof(problem, &full_cert, limits).is_ok() {
            return Some(full_cert);
        }
        return None;
    }

    // Case B: `W = -V >= 0` -> `U >= W * r`.
    let w_poly = v_poly.neg();
    if prove_poly_inline(&mut b_probe, problem, &w_poly, false, &mut bud, limits).is_some() {
        let cb_poly = rd
            .mul(&u_poly.pow(3, limits).ok()?, limits)
            .ok()?
            .sub(&w_poly.pow(3, limits).ok()?.mul(&rn, limits).ok()?, limits)
            .ok()?;
        if cb_poly.degree() > 14 {
            return None;
        }
        let u_cert = solve_radfree_poly_cert(problem, &u_poly, false, false, limits)?;
        if u_cert.case_split.is_some() || u_cert.homogenization.is_some() {
            return None;
        }
        let cb_cert = solve_radfree_poly_cert(problem, &cb_poly, is_strict, true, limits)?;
        return lift_case_split_cert(problem, &cb_cert, limits, &|leaf_prob, leaf_cb| {
            let mut bn = clone_builder(&pb);
            let mut bud_n = 6usize;
            let w_nn = prove_poly_inline(&mut bn, leaf_prob, &w_poly, false, &mut bud_n, limits)?;
            let wr_nn = bn.push_step(L0Rule::MulNonNeg(w_nn, r_nn_step));
            let (u_nn, _) = splice_leaf_cert(&mut bn, &u_cert)?;
            let (cb_s, homog) = splice_leaf_cert(&mut bn, leaf_cb)?;
            let u3_minus_wr3 = u_poly
                .pow(3, limits)
                .ok()?
                .sub(
                    &w_poly.mul(&r_poly, limits).ok()?.pow(3, limits).ok()?,
                    limits,
                )
                .ok()?;
            let neg_w3_expr = w_poly.pow(3, limits).ok()?.neg().to_expr();
            let diff3_s = if rd == Poly::one() {
                bn.push_step(L0Rule::PolyIdentity {
                    target: u3_minus_wr3.to_expr(),
                    base: Some(cb_s),
                    ideal_terms: vec![(neg_w3_expr, r_eq_step)],
                })
            } else {
                let rd_pos = prove_poly_inline(&mut bn, leaf_prob, &rd, true, &mut bud_n, limits)?;
                let prod_s = bn.push_step(L0Rule::PolyIdentity {
                    target: rd.mul(&u3_minus_wr3, limits).ok()?.to_expr(),
                    base: Some(cb_s),
                    ideal_terms: vec![(neg_w3_expr, r_eq_step)],
                });
                bn.push_step(L0Rule::DivPosFactor {
                    product_step: prod_s,
                    pos_factor_step: rd_pos,
                    quotient: u3_minus_wr3.to_expr(),
                })
            };
            let diff_s = bn.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: u_nn,
                rhs_nonneg: wr_nn,
                sq_diff: diff3_s,
            });
            let p_s = bn.push_step(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(diff_s),
                ideal_terms: vec![],
            });
            let c = finalize_target(&mut bn, p_s, homog);
            verify_proof(leaf_prob, &c, limits).ok()?;
            Some(c)
        });
    }
    None
}

/// Pure-L0 Radical Squaring Elimination (`B - A >= 0` with 1 or 2 `sqrt` atoms, 3-atom
/// `sqrt(R1) + sqrt(R2) >= sqrt(R3)`, conjugate radicands with constant `sqrt(2)/sqrt(3)/sqrt(5)`,
/// rational radicands `N/D`, and 1-cuberoot `NonNegSquareDiff` `k = 3`).
pub fn prove_via_radical_squaring(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    if !problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let _guard =
        crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(2200));

    // Probe root lifting on `problem` first, falling back to constant-radical SOS lifting
    // for nested constant radicands (e.g. `sqrt(a^2+b^2+sqrt(2)*a+sqrt(2)*b+1)`).
    let mut guard_budget = 8usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut guard_budget, limits)
    };
    let (mut probe_builder, lifted_lhs, lifted_rhs) =
        proof::lift_roots_with(problem, limits, false, &mut guard_helper)
            .or_else(|| lift_roots_with_const_sos(problem, limits, &mut guard_helper))?;
    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }
    // Single cube-root `NonNegSquareDiff` (`k = 3`) dispatch!
    if probe_builder.radical_lifts.len() == 1
        && probe_builder.radical_lifts[0].degree == 3
        && let Some(c) = prove_via_single_cuberoot_diff(
            problem,
            &probe_builder,
            &lifted_lhs,
            &lifted_rhs,
            is_strict,
            limits,
        )
    {
        return Some(c);
    }
    // Monomial power-raising `A^k - B^k >= 0` (`k in {2, 3, 4, 6}` via 1 or 2 `NonNegSquareDiff` steps):
    // handles 2-sqrt products (`Usa2010P3_ineq_ee/oe`), mixed `sqrt` vs `cbrt` (`k=6`, e.g.
    // `2*sqrt(bc+ca+ab) <= sqrt(3)*((b+c)(c+a)(a+b))^(1/3)`), and 4th-root AM-GM (`k=4`)!
    if (1..=4).contains(&probe_builder.radical_lifts.len())
        && probe_builder
            .radical_lifts
            .iter()
            .all(|l| matches!(l.degree, 2..=4))
        && let Some(c) = prove_via_monomial_power_raise(
            problem,
            &probe_builder,
            &lifted_lhs,
            &lifted_rhs,
            is_strict,
            limits,
        )
    {
        return Some(c);
    }

    let num_lifts = probe_builder.radical_lifts.len();
    if !(1..=4).contains(&num_lifts) || probe_builder.radical_lifts.iter().any(|l| l.degree != 2) {
        return None;
    }
    if !probe_builder.guard_all_denominators_with(problem, &lifted_lhs, &mut guard_helper)
        || !probe_builder.guard_all_denominators_with(problem, &lifted_rhs, &mut guard_helper)
    {
        return None;
    }
    let (n1, d1) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (n2, d2) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let neg_denom = probe_builder.negative_product(&d1, &d2).unwrap_or(false);
    let raw_diff = n1
        .mul(&d2, limits)
        .ok()?
        .sub(&n2.mul(&d1, limits).ok()?, limits)
        .ok()?;
    let raw_target = if matches!(problem.goal.op, RelOp::Le | RelOp::Lt) ^ neg_denom {
        raw_diff.neg()
    } else {
        raw_diff
    };
    let (target_poly, stripped_pos) = crate::sos::strip_lcm_excess_factor(
        &mut probe_builder,
        &lifted_lhs,
        &lifted_rhs,
        &d1,
        &d2,
        &raw_target,
        limits,
    );

    let mut lift_infos: Vec<LiftedSqrtInfo> = Vec::with_capacity(num_lifts);
    for (idx, rl) in probe_builder.radical_lifts.clone().into_iter().enumerate() {
        let (rn, rd) = Poly::rational_from_expr(&rl.radicand, limits).ok()?;
        let nn_step = probe_builder.push_step(L0Rule::RadicalNonNeg(idx));
        let eq_step = probe_builder.push_step(L0Rule::RadicalEq(idx));
        lift_infos.push(LiftedSqrtInfo {
            var: rl.var,
            num: rn,
            den: rd,
            nn_step,
            eq_step,
        });
    }
    let const_lifts: Vec<LiftedSqrtInfo> = lift_infos
        .iter()
        .filter(|l| l.num.degree() == 0 && l.den.degree() == 0)
        .map(|l| LiftedSqrtInfo {
            var: l.var.clone(),
            num: l.num.clone(),
            den: l.den.clone(),
            nn_step: l.nn_step,
            eq_step: l.eq_step,
        })
        .collect();

    let (p_red, red_ideal) = reduce_sqrt_squares(&target_poly, &lift_infos, limits)?;
    let (u_poly, rad_terms) = decompose_by_rad_sigs(&p_red, &lift_infos, limits)?;
    if rad_terms.is_empty() || rad_terms.len() > 3 {
        return None;
    }

    // Wrap final `p_red >= 0` step back to `raw_target >= 0`.
    let finalize_target = |builder: &mut CertBuilder,
                           p_red_step: usize,
                           homog: Option<Homogenization>|
     -> ProofCert {
        let mut concl = if red_ideal.is_empty() {
            p_red_step
        } else {
            builder.push_step(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(p_red_step),
                ideal_terms: red_ideal.clone(),
            })
        };
        if let Some(pos_s) = stripped_pos {
            let mul_s = if is_strict {
                builder.push_step(L0Rule::MulPos(concl, pos_s))
            } else {
                builder.push_step(L0Rule::MulNonNeg(concl, pos_s))
            };
            concl = builder.push_step(L0Rule::PolyIdentity {
                target: raw_target.to_expr(),
                base: Some(mul_s),
                ideal_terms: vec![],
            });
        }
        let mut cert = builder.finish(concl);
        cert.homogenization = homog;
        cert
    };

    // --- CASE 1: Single effective radical term `U + V * M >= 0` ---
    if rad_terms.len() == 1 {
        let (ref sig, ref v_poly) = rad_terms[0];
        let mut b = clone_builder(&probe_builder);
        let mut bud = 6usize;
        let (m_poly, m_nn, n_m, d_m, m_sq_ideal) =
            rad_monom_sq_data(sig, &lift_infos, &mut b, limits)?;

        // Check sign of `V`: either `V >= 0` (`V*M >= -U`) or `-V >= 0` (`U >= (-V)*M`).
        if let Some(v_nn) = prove_poly_inline(&mut b, problem, v_poly, false, &mut bud, limits) {
            // `V * M >= 0`, need `V * M + U >= 0`.
            if !u_poly.is_zero()
                && let Some(u_nn) =
                    prove_poly_inline(&mut b, problem, &u_poly, is_strict, &mut bud, limits)
            {
                let vm_nn = b.push_step(L0Rule::MulNonNeg(v_nn, m_nn));
                let sum_s = b.push_step(L0Rule::AddNonNeg(u_nn, vm_nn));
                let p_step = b.push_step(L0Rule::PolyIdentity {
                    target: p_red.to_expr(),
                    base: Some(sum_s),
                    ideal_terms: vec![],
                });
                let cert = finalize_target(&mut b, p_step, None);
                if verify_proof(problem, &cert, limits).is_ok() {
                    return Some(cert);
                }
            }
            // Otherwise `CaseSplit` on `U` (`U >= 0` trivial; on `-U >= 0`, prove `V^2 * N_M - D_M * U^2 >= 0`)!
            let sq_poly = v_poly
                .pow(2, limits)
                .ok()?
                .mul(&n_m, limits)
                .ok()?
                .sub(&d_m.mul(&u_poly.pow(2, limits).ok()?, limits).ok()?, limits)
                .ok()?;
            if sq_poly.degree() > 14 {
                return None;
            }
            // Try proving `sq_poly >= 0` on `problem` first (preserving symmetry/unconstrained
            // structure like IMO 2006 P3), then fall back to `problem + (-U >= 0)`.
            let mut neg_u_prob = problem.clone();
            let neg_u_expr = Expr::mk_neg(u_poly.to_expr());
            neg_u_prob.assumptions.push(Relation {
                lhs: neg_u_expr,
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
            let sq_cert = solve_radfree_poly_cert(problem, &sq_poly, is_strict, false, limits)
                .or_else(|| {
                    solve_radfree_poly_cert(&neg_u_prob, &sq_poly, is_strict, false, limits)
                })?;
            let u_expr = u_poly.to_expr();
            // Branch 1 (`U >= 0`): `U + V * M >= 0` directly!
            let mut pos_u_prob = problem.clone();
            pos_u_prob.assumptions.push(Relation {
                lhs: u_expr.clone(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
            let pos_branch = {
                let mut bp = clone_builder(&probe_builder);
                let mut bud_p = 4usize;
                let u_assump = bp.push_step(L0Rule::Assume(problem.assumptions.len()));
                let v_nn_p =
                    prove_poly_inline(&mut bp, &pos_u_prob, v_poly, false, &mut bud_p, limits)?;
                let (_, m_nn_p, _, _, _) = rad_monom_sq_data(sig, &lift_infos, &mut bp, limits)?;
                let vm_nn_p = bp.push_step(L0Rule::MulNonNeg(v_nn_p, m_nn_p));
                let sum_p = bp.push_step(L0Rule::AddNonNeg(u_assump, vm_nn_p));
                let p_step = bp.push_step(L0Rule::PolyIdentity {
                    target: p_red.to_expr(),
                    base: Some(sum_p),
                    ideal_terms: vec![],
                });
                finalize_target(&mut bp, p_step, None)
            };
            // Branch 2 (`-U >= 0`): `NonNegSquareDiff(V*M >= 0, -U >= 0, (V*M)^2 - U^2 >= 0)`!
            let neg_branch =
                lift_case_split_cert(&neg_u_prob, &sq_cert, limits, &|leaf_prob, leaf_sq_cert| {
                    let mut bn = clone_builder(&probe_builder);
                    let mut bud_n = 6usize;
                    let neg_u_step = bn.push_step(L0Rule::Assume(problem.assumptions.len()));
                    let v_nn_n =
                        prove_poly_inline(&mut bn, leaf_prob, v_poly, false, &mut bud_n, limits)?;
                    let (_, m_nn_n, _, _, m_ideal_n) =
                        rad_monom_sq_data(sig, &lift_infos, &mut bn, limits)?;
                    let vm_nn_n = bn.push_step(L0Rule::MulNonNeg(v_nn_n, m_nn_n));
                    let (sq_step, homog) = splice_leaf_cert(&mut bn, leaf_sq_cert)?;
                    // `D_M * ((V*M)^2 - U^2) == (V^2 * N_M - D_M * U^2) + V^2 * (D_M * M^2 - N_M)`
                    let vm2_minus_u2 = v_poly
                        .mul(&m_poly, limits)
                        .ok()?
                        .pow(2, limits)
                        .ok()?
                        .sub(&u_poly.pow(2, limits).ok()?, limits)
                        .ok()?;
                    let v2 = v_poly.pow(2, limits).ok()?;
                    let scaled_ideal: Vec<(Expr, usize)> = m_ideal_n
                        .iter()
                        .filter_map(|(he, sid)| {
                            let hp = Poly::from_expr(he, limits).ok()?;
                            Some((v2.mul(&hp, limits).ok()?.to_expr(), *sid))
                        })
                        .collect();
                    let sq_diff_step = if d_m == Poly::one() {
                        bn.push_step(L0Rule::PolyIdentity {
                            target: vm2_minus_u2.to_expr(),
                            base: Some(sq_step),
                            ideal_terms: scaled_ideal,
                        })
                    } else {
                        let dm_pos =
                            prove_poly_inline(&mut bn, leaf_prob, &d_m, true, &mut bud_n, limits)?;
                        let prod_s = bn.push_step(L0Rule::PolyIdentity {
                            target: d_m.mul(&vm2_minus_u2, limits).ok()?.to_expr(),
                            base: Some(sq_step),
                            ideal_terms: scaled_ideal,
                        });
                        bn.push_step(L0Rule::DivPosFactor {
                            product_step: prod_s,
                            pos_factor_step: dm_pos,
                            quotient: vm2_minus_u2.to_expr(),
                        })
                    };
                    let diff_s = bn.push_step(L0Rule::NonNegSquareDiff {
                        lhs_nonneg: vm_nn_n,
                        rhs_nonneg: neg_u_step,
                        sq_diff: sq_diff_step,
                    });
                    let p_step = bn.push_step(L0Rule::PolyIdentity {
                        target: p_red.to_expr(),
                        base: Some(diff_s),
                        ideal_terms: vec![],
                    });
                    let c = finalize_target(&mut bn, p_step, homog);
                    verify_proof(leaf_prob, &c, limits).ok()?;
                    Some(c)
                })?;
            let full_cert = ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(verify::CaseSplitCert {
                    split_expr: u_expr,
                    nonneg_branch: Box::new(pos_branch),
                    nonpos_branch: Box::new(neg_branch),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            };
            if verify_proof(problem, &full_cert, limits).is_ok() {
                return Some(full_cert);
            }
            return None;
        }

        // Case 1b: `W = -V >= 0` (`U >= W * M`).
        let w_poly = v_poly.neg();
        if prove_poly_inline(&mut b, problem, &w_poly, false, &mut bud, limits).is_some() {
            let sq_poly = d_m
                .mul(&u_poly.pow(2, limits).ok()?, limits)
                .ok()?
                .sub(&w_poly.pow(2, limits).ok()?.mul(&n_m, limits).ok()?, limits)
                .ok()?;
            if sq_poly.degree() > 14 {
                return None;
            }
            let u_cert = solve_radfree_poly_cert(problem, &u_poly, false, false, limits)?;
            let sq_cert = solve_radfree_poly_cert(problem, &sq_poly, is_strict, true, limits)?;
            if u_cert.case_split.is_some() || u_cert.homogenization.is_some() {
                return None;
            }
            let cert = lift_case_split_cert(problem, &sq_cert, limits, &|leaf_prob, leaf_sq| {
                let mut bn = clone_builder(&probe_builder);
                let mut bud_n = 6usize;
                let w_nn =
                    prove_poly_inline(&mut bn, leaf_prob, &w_poly, false, &mut bud_n, limits)?;
                let (_, m_nn_n, _, _, m_ideal_n) =
                    rad_monom_sq_data(sig, &lift_infos, &mut bn, limits)?;
                let wm_nn = bn.push_step(L0Rule::MulNonNeg(w_nn, m_nn_n));
                let (u_nn, _) = splice_leaf_cert(&mut bn, &u_cert)?;
                let (sq_step, homog) = splice_leaf_cert(&mut bn, leaf_sq)?;
                let u2_minus_wm2 = u_poly
                    .pow(2, limits)
                    .ok()?
                    .sub(
                        &w_poly.mul(&m_poly, limits).ok()?.pow(2, limits).ok()?,
                        limits,
                    )
                    .ok()?;
                let neg_w2 = w_poly.pow(2, limits).ok()?.neg();
                let scaled_ideal: Vec<(Expr, usize)> = m_ideal_n
                    .iter()
                    .filter_map(|(he, sid)| {
                        let hp = Poly::from_expr(he, limits).ok()?;
                        Some((neg_w2.mul(&hp, limits).ok()?.to_expr(), *sid))
                    })
                    .collect();
                let sq_diff_step = if d_m == Poly::one() {
                    bn.push_step(L0Rule::PolyIdentity {
                        target: u2_minus_wm2.to_expr(),
                        base: Some(sq_step),
                        ideal_terms: scaled_ideal,
                    })
                } else {
                    let dm_pos =
                        prove_poly_inline(&mut bn, leaf_prob, &d_m, true, &mut bud_n, limits)?;
                    let prod_s = bn.push_step(L0Rule::PolyIdentity {
                        target: d_m.mul(&u2_minus_wm2, limits).ok()?.to_expr(),
                        base: Some(sq_step),
                        ideal_terms: scaled_ideal,
                    });
                    bn.push_step(L0Rule::DivPosFactor {
                        product_step: prod_s,
                        pos_factor_step: dm_pos,
                        quotient: u2_minus_wm2.to_expr(),
                    })
                };
                let diff_s = bn.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: u_nn,
                    rhs_nonneg: wm_nn,
                    sq_diff: sq_diff_step,
                });
                let p_step = bn.push_step(L0Rule::PolyIdentity {
                    target: p_red.to_expr(),
                    base: Some(diff_s),
                    ideal_terms: vec![],
                });
                let c = finalize_target(&mut bn, p_step, homog);
                verify_proof(leaf_prob, &c, limits).ok()?;
                Some(c)
            })?;
            return Some(cert);
        }
        let _ = m_sq_ideal;
        return None;
    }

    // --- CASE 2: Two effective radical terms `U + V1 * M1 + V2 * M2 >= 0`
    // (supports rational radicands `D1_M * M1^2 = N1_M`, `D2_M * M2^2 = N2_M` via `DivPosFactor`
    // on `D1_M * D2_M > 0`, and conjugate radicands with constant `sqrt(2)/sqrt(3)/sqrt(5)`!) ---
    if rad_terms.len() == 2 {
        let (ref sig1, ref v1) = rad_terms[0];
        let (ref sig2, ref v2) = rad_terms[1];
        let mut b_probe = clone_builder(&probe_builder);
        let mut bud = 6usize;
        let (m1, _, n1_m, d1_m, _) = rad_monom_sq_data(sig1, &lift_infos, &mut b_probe, limits)?;
        let (m2, _, n2_m, d2_m, _) = rad_monom_sq_data(sig2, &lift_infos, &mut b_probe, limits)?;
        let d12 = d1_m.mul(&d2_m, limits).ok()?;
        let need_d12_div = d12 != Poly::one();
        if need_d12_div
            && prove_poly_inline(&mut b_probe, problem, &d12, true, &mut bud, limits).is_none()
        {
            return None;
        }
        let v1_pos =
            prove_poly_inline(&mut b_probe, problem, v1, false, &mut bud, limits).is_some();
        let v1_neg = !v1_pos
            && prove_poly_inline(&mut b_probe, problem, &v1.neg(), false, &mut bud, limits)
                .is_some();
        let v2_pos =
            prove_poly_inline(&mut b_probe, problem, v2, false, &mut bud, limits).is_some();
        let v2_neg = !v2_pos
            && prove_poly_inline(&mut b_probe, problem, &v2.neg(), false, &mut bud, limits)
                .is_some();

        // Subcase 2a: `V1 >= 0, V2 >= 0` -> `V1*M1 + V2*M2 >= -U`.
        if v1_pos && v2_pos && !u_poly.is_zero() {
            let q_raw = d12
                .mul(&u_poly.pow(2, limits).ok()?, limits)
                .ok()?
                .sub(
                    &d2_m
                        .mul(&v1.pow(2, limits).ok()?, limits)
                        .ok()?
                        .mul(&n1_m, limits)
                        .ok()?,
                    limits,
                )
                .ok()?
                .sub(
                    &d1_m
                        .mul(&v2.pow(2, limits).ok()?, limits)
                        .ok()?
                        .mul(&n2_m, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let (q_poly, q_const_ideal) = reduce_sqrt_squares(&q_raw, &const_lifts, limits)?;
            if poly_has_any_lift_var(&q_poly, &lift_infos) {
                return None;
            }
            let sq2_raw = d12
                .mul(&v1.pow(2, limits).ok()?, limits)
                .ok()?
                .mul(&v2.pow(2, limits).ok()?, limits)
                .ok()?
                .mul(&n1_m, limits)
                .ok()?
                .mul(&n2_m, limits)
                .ok()?
                .scale(&BigRational::from_integer(BigInt::from(4)))
                .sub(&q_poly.pow(2, limits).ok()?, limits)
                .ok()?;
            let (sq2_poly, sq2_const_ideal) = reduce_sqrt_squares(&sq2_raw, &const_lifts, limits)?;
            if poly_has_any_lift_var(&sq2_poly, &lift_infos) || sq2_poly.degree() > 14 {
                return None;
            }
            let u_expr = u_poly.to_expr();
            let q_expr = q_poly.to_expr();
            let mut neg_u_prob = problem.clone();
            neg_u_prob.assumptions.push(Relation {
                lhs: Expr::mk_neg(u_expr.clone()),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
            let mut pos_q_prob = neg_u_prob.clone();
            pos_q_prob.assumptions.push(Relation {
                lhs: q_expr.clone(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
            let sq2_cert =
                solve_radfree_poly_cert(&pos_q_prob, &sq2_poly, is_strict, false, limits).or_else(
                    || solve_radfree_poly_cert(problem, &sq2_poly, is_strict, false, limits),
                )?;
            if sq2_cert.case_split.is_some() {
                return None;
            }

            // Branch `U >= 0`: `U + V1*M1 + V2*M2 >= 0` directly!
            let b_u_pos = {
                let mut bp = clone_builder(&probe_builder);
                let mut bud_p = 4usize;
                let u_a = bp.push_step(L0Rule::Assume(problem.assumptions.len()));
                let s_v1 = prove_poly_inline(&mut bp, problem, v1, false, &mut bud_p, limits)?;
                let s_v2 = prove_poly_inline(&mut bp, problem, v2, false, &mut bud_p, limits)?;
                let (_, m1_nn, _, _, _) = rad_monom_sq_data(sig1, &lift_infos, &mut bp, limits)?;
                let (_, m2_nn, _, _, _) = rad_monom_sq_data(sig2, &lift_infos, &mut bp, limits)?;
                let t1 = bp.push_step(L0Rule::MulNonNeg(s_v1, m1_nn));
                let t2 = bp.push_step(L0Rule::MulNonNeg(s_v2, m2_nn));
                let s12 = bp.push_step(L0Rule::AddNonNeg(t1, t2));
                let sum_s = bp.push_step(L0Rule::AddNonNeg(u_a, s12));
                let p_s = bp.push_step(L0Rule::PolyIdentity {
                    target: p_red.to_expr(),
                    base: Some(sum_s),
                    ideal_terms: vec![],
                });
                finalize_target(&mut bp, p_s, None)
            };

            let build_neg_u_leaf = |q_is_nonneg: bool| -> Option<ProofCert> {
                let mut bn = clone_builder(&probe_builder);
                let mut bud_n = 6usize;
                let neg_u_a = bn.push_step(L0Rule::Assume(problem.assumptions.len()));
                let q_a = bn.push_step(L0Rule::Assume(problem.assumptions.len() + 1));
                let s_v1 = prove_poly_inline(&mut bn, problem, v1, false, &mut bud_n, limits)?;
                let s_v2 = prove_poly_inline(&mut bn, problem, v2, false, &mut bud_n, limits)?;
                let (_, m1_nn, _, _, id1) = rad_monom_sq_data(sig1, &lift_infos, &mut bn, limits)?;
                let (_, m2_nn, _, _, id2) = rad_monom_sq_data(sig2, &lift_infos, &mut bn, limits)?;
                let t1 = bn.push_step(L0Rule::MulNonNeg(s_v1, m1_nn));
                let t2 = bn.push_step(L0Rule::MulNonNeg(s_v2, m2_nn));
                let b_nn = bn.push_step(L0Rule::AddNonNeg(t1, t2)); // `V1*M1 + V2*M2 >= 0`
                let two_pos = bn.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
                let t12 = bn.push_step(L0Rule::MulNonNeg(t1, t2));
                let d12_pos_opt = if need_d12_div {
                    Some(prove_poly_inline(
                        &mut bn, problem, &d12, true, &mut bud_n, limits,
                    )?)
                } else {
                    None
                };
                let cross_base = match d12_pos_opt {
                    Some(dp) => bn.push_step(L0Rule::MulNonNeg(dp, t12)),
                    None => t12,
                };
                let cross_nn = bn.push_step(L0Rule::MulNonNeg(two_pos, cross_base)); // `2*D1*D2*V1*V2*M1*M2 >= 0`
                let mut homog = None;
                let sq1_step = if q_is_nonneg {
                    let (sq2_s, h) = splice_leaf_cert(&mut bn, &sq2_cert)?;
                    homog = h;
                    let two_d12_v1v2_m1m2 = d12
                        .mul(v1, limits)
                        .ok()?
                        .mul(v2, limits)
                        .ok()?
                        .mul(&m1, limits)
                        .ok()?
                        .mul(&m2, limits)
                        .ok()?
                        .scale(&BigRational::from_integer(2.into()));
                    let diff2 = two_d12_v1v2_m1m2
                        .pow(2, limits)
                        .ok()?
                        .sub(&q_poly.pow(2, limits).ok()?, limits)
                        .ok()?;
                    // `4*D1*D2*V1^2*V2^2*(D1*M1^2 * D2*M2^2 - N1*N2)
                    //   == 4*D1*D2*V1^2*V2^2 * (D2*M2^2*(D1*M1^2 - N1) + N1*(D2*M2^2 - N2))`
                    let four_d12_v12v22 = d12
                        .mul(&v1.pow(2, limits).ok()?, limits)
                        .ok()?
                        .mul(&v2.pow(2, limits).ok()?, limits)
                        .ok()?
                        .scale(&BigRational::from_integer(4.into()));
                    let d2_m22 = d2_m.mul(&m2.pow(2, limits).ok()?, limits).ok()?;
                    let mut id_all: Vec<(Expr, usize)> = sq2_const_ideal.clone();
                    for (he, sid) in &id1 {
                        let hp = Poly::from_expr(he, limits).ok()?;
                        id_all.push((
                            four_d12_v12v22
                                .mul(&d2_m22, limits)
                                .ok()?
                                .mul(&hp, limits)
                                .ok()?
                                .to_expr(),
                            *sid,
                        ));
                    }
                    for (he, sid) in &id2 {
                        let hp = Poly::from_expr(he, limits).ok()?;
                        id_all.push((
                            four_d12_v12v22
                                .mul(&n1_m, limits)
                                .ok()?
                                .mul(&hp, limits)
                                .ok()?
                                .to_expr(),
                            *sid,
                        ));
                    }
                    let sq2_aligned = bn.push_step(L0Rule::PolyIdentity {
                        target: diff2.to_expr(),
                        base: Some(sq2_s),
                        ideal_terms: id_all,
                    });
                    bn.push_step(L0Rule::NonNegSquareDiff {
                        lhs_nonneg: cross_nn,
                        rhs_nonneg: q_a,
                        sq_diff: sq2_aligned,
                    })
                } else {
                    bn.push_step(L0Rule::AddNonNeg(cross_nn, q_a))
                };
                // Link `2*D1*D2*V1*V2*M1*M2 - Q` to `D1*D2*((V1*M1 + V2*M2)^2 - U^2)` via
                // `D2*V1^2*(D1*M1^2 - N1) + D1*V2^2*(D2*M2^2 - N2) - (Q_raw - Q_poly)`.
                let b_poly = v1
                    .mul(&m1, limits)
                    .ok()?
                    .add(&v2.mul(&m2, limits).ok()?, limits)
                    .ok()?;
                let b2_minus_u2 = b_poly
                    .pow(2, limits)
                    .ok()?
                    .sub(&u_poly.pow(2, limits).ok()?, limits)
                    .ok()?;
                let d2_v12 = d2_m.mul(&v1.pow(2, limits).ok()?, limits).ok()?;
                let d1_v22 = d1_m.mul(&v2.pow(2, limits).ok()?, limits).ok()?;
                let mut id_sq1: Vec<(Expr, usize)> = q_const_ideal
                    .iter()
                    .map(|(he, sid)| (Expr::mk_neg(he.clone()), *sid))
                    .collect();
                for (he, sid) in &id1 {
                    let hp = Poly::from_expr(he, limits).ok()?;
                    id_sq1.push((d2_v12.mul(&hp, limits).ok()?.to_expr(), *sid));
                }
                for (he, sid) in &id2 {
                    let hp = Poly::from_expr(he, limits).ok()?;
                    id_sq1.push((d1_v22.mul(&hp, limits).ok()?.to_expr(), *sid));
                }
                let b2_u2_s = if let Some(dp) = d12_pos_opt {
                    let scaled_s = bn.push_step(L0Rule::PolyIdentity {
                        target: d12.mul(&b2_minus_u2, limits).ok()?.to_expr(),
                        base: Some(sq1_step),
                        ideal_terms: id_sq1,
                    });
                    bn.push_step(L0Rule::DivPosFactor {
                        product_step: scaled_s,
                        pos_factor_step: dp,
                        quotient: b2_minus_u2.to_expr(),
                    })
                } else {
                    bn.push_step(L0Rule::PolyIdentity {
                        target: b2_minus_u2.to_expr(),
                        base: Some(sq1_step),
                        ideal_terms: id_sq1,
                    })
                };
                let diff1 = bn.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: b_nn,
                    rhs_nonneg: neg_u_a,
                    sq_diff: b2_u2_s,
                });
                let p_s = bn.push_step(L0Rule::PolyIdentity {
                    target: p_red.to_expr(),
                    base: Some(diff1),
                    ideal_terms: vec![],
                });
                Some(finalize_target(&mut bn, p_s, homog))
            };

            let b_q_pos = build_neg_u_leaf(true)?;
            let b_q_neg = build_neg_u_leaf(false)?;
            let neg_u_branch = ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(verify::CaseSplitCert {
                    split_expr: q_expr,
                    nonneg_branch: Box::new(b_q_pos),
                    nonpos_branch: Box::new(b_q_neg),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            };
            let full_cert = ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(verify::CaseSplitCert {
                    split_expr: u_expr,
                    nonneg_branch: Box::new(b_u_pos),
                    nonpos_branch: Box::new(neg_u_branch),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            };
            if verify_proof(problem, &full_cert, limits).is_ok() {
                return Some(full_cert);
            }
            return None;
        }

        // Subcase 2b: `W1 = -V1 >= 0, W2 = -V2 >= 0` -> `U >= W1*M1 + W2*M2` (ZERO CaseSplit!).
        if v1_neg && v2_neg {
            let w1 = v1.neg();
            let w2 = v2.neg();
            let q_raw = d12
                .mul(&u_poly.pow(2, limits).ok()?, limits)
                .ok()?
                .sub(
                    &d2_m
                        .mul(&w1.pow(2, limits).ok()?, limits)
                        .ok()?
                        .mul(&n1_m, limits)
                        .ok()?,
                    limits,
                )
                .ok()?
                .sub(
                    &d1_m
                        .mul(&w2.pow(2, limits).ok()?, limits)
                        .ok()?
                        .mul(&n2_m, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let (q_poly, q_const_ideal) = reduce_sqrt_squares(&q_raw, &const_lifts, limits)?;
            if poly_has_any_lift_var(&q_poly, &lift_infos) {
                return None;
            }
            let sq2_raw = q_poly
                .pow(2, limits)
                .ok()?
                .sub(
                    &d12.mul(&w1.pow(2, limits).ok()?, limits)
                        .ok()?
                        .mul(&w2.pow(2, limits).ok()?, limits)
                        .ok()?
                        .mul(&n1_m, limits)
                        .ok()?
                        .mul(&n2_m, limits)
                        .ok()?
                        .scale(&BigRational::from_integer(4.into())),
                    limits,
                )
                .ok()?;
            let (sq2_poly, sq2_const_ideal) = reduce_sqrt_squares(&sq2_raw, &const_lifts, limits)?;
            if poly_has_any_lift_var(&sq2_poly, &lift_infos) || sq2_poly.degree() > 14 {
                return None;
            }
            let u_cert = solve_radfree_poly_cert(problem, &u_poly, false, false, limits)?;
            let q_cert = solve_radfree_poly_cert(problem, &q_poly, false, false, limits)?;
            let sq2_cert = solve_radfree_poly_cert(problem, &sq2_poly, is_strict, true, limits)?;
            if u_cert.case_split.is_some()
                || u_cert.homogenization.is_some()
                || q_cert.case_split.is_some()
                || q_cert.homogenization.is_some()
                || sq2_cert.case_split.is_some()
            {
                return None;
            }
            let mut bn = clone_builder(&probe_builder);
            let mut bud_n = 6usize;
            let s_w1 = prove_poly_inline(&mut bn, problem, &w1, false, &mut bud_n, limits)?;
            let s_w2 = prove_poly_inline(&mut bn, problem, &w2, false, &mut bud_n, limits)?;
            let (_, m1_nn, _, _, id1) = rad_monom_sq_data(sig1, &lift_infos, &mut bn, limits)?;
            let (_, m2_nn, _, _, id2) = rad_monom_sq_data(sig2, &lift_infos, &mut bn, limits)?;
            let t1 = bn.push_step(L0Rule::MulNonNeg(s_w1, m1_nn));
            let t2 = bn.push_step(L0Rule::MulNonNeg(s_w2, m2_nn));
            let a_nn = bn.push_step(L0Rule::AddNonNeg(t1, t2));
            let two_pos = bn.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
            let t12 = bn.push_step(L0Rule::MulNonNeg(t1, t2));
            let d12_pos_opt = if need_d12_div {
                Some(prove_poly_inline(
                    &mut bn, problem, &d12, true, &mut bud_n, limits,
                )?)
            } else {
                None
            };
            let cross_base = match d12_pos_opt {
                Some(dp) => bn.push_step(L0Rule::MulNonNeg(dp, t12)),
                None => t12,
            };
            let cross_nn = bn.push_step(L0Rule::MulNonNeg(two_pos, cross_base));
            let (u_nn, _) = splice_leaf_cert(&mut bn, &u_cert)?;
            let (q_nn, _) = splice_leaf_cert(&mut bn, &q_cert)?;
            let (sq2_s, homog) = splice_leaf_cert(&mut bn, &sq2_cert)?;
            let two_d12_w1w2_m1m2 = d12
                .mul(&w1, limits)
                .ok()?
                .mul(&w2, limits)
                .ok()?
                .mul(&m1, limits)
                .ok()?
                .mul(&m2, limits)
                .ok()?
                .scale(&BigRational::from_integer(2.into()));
            let diff2 = q_poly
                .pow(2, limits)
                .ok()?
                .sub(&two_d12_w1w2_m1m2.pow(2, limits).ok()?, limits)
                .ok()?;
            let neg_four_d12_w12w22 = d12
                .mul(&w1.pow(2, limits).ok()?, limits)
                .ok()?
                .mul(&w2.pow(2, limits).ok()?, limits)
                .ok()?
                .scale(&BigRational::from_integer(BigInt::from(-4)));
            let d2_m22 = d2_m.mul(&m2.pow(2, limits).ok()?, limits).ok()?;
            let mut id_all: Vec<(Expr, usize)> = sq2_const_ideal;
            for (he, sid) in &id1 {
                let hp = Poly::from_expr(he, limits).ok()?;
                id_all.push((
                    neg_four_d12_w12w22
                        .mul(&d2_m22, limits)
                        .ok()?
                        .mul(&hp, limits)
                        .ok()?
                        .to_expr(),
                    *sid,
                ));
            }
            for (he, sid) in &id2 {
                let hp = Poly::from_expr(he, limits).ok()?;
                id_all.push((
                    neg_four_d12_w12w22
                        .mul(&n1_m, limits)
                        .ok()?
                        .mul(&hp, limits)
                        .ok()?
                        .to_expr(),
                    *sid,
                ));
            }
            let sq2_aligned = bn.push_step(L0Rule::PolyIdentity {
                target: diff2.to_expr(),
                base: Some(sq2_s),
                ideal_terms: id_all,
            });
            let q_minus_cross = bn.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: q_nn,
                rhs_nonneg: cross_nn,
                sq_diff: sq2_aligned,
            });
            let a_poly = w1
                .mul(&m1, limits)
                .ok()?
                .add(&w2.mul(&m2, limits).ok()?, limits)
                .ok()?;
            let u2_minus_a2 = u_poly
                .pow(2, limits)
                .ok()?
                .sub(&a_poly.pow(2, limits).ok()?, limits)
                .ok()?;
            let neg_d2_w12 = d2_m.mul(&w1.pow(2, limits).ok()?, limits).ok()?.neg();
            let neg_d1_w22 = d1_m.mul(&w2.pow(2, limits).ok()?, limits).ok()?.neg();
            let mut id_sq1: Vec<(Expr, usize)> = q_const_ideal;
            for (he, sid) in &id1 {
                let hp = Poly::from_expr(he, limits).ok()?;
                id_sq1.push((neg_d2_w12.mul(&hp, limits).ok()?.to_expr(), *sid));
            }
            for (he, sid) in &id2 {
                let hp = Poly::from_expr(he, limits).ok()?;
                id_sq1.push((neg_d1_w22.mul(&hp, limits).ok()?.to_expr(), *sid));
            }
            let u2_a2_s = if let Some(dp) = d12_pos_opt {
                let scaled_s = bn.push_step(L0Rule::PolyIdentity {
                    target: d12.mul(&u2_minus_a2, limits).ok()?.to_expr(),
                    base: Some(q_minus_cross),
                    ideal_terms: id_sq1,
                });
                bn.push_step(L0Rule::DivPosFactor {
                    product_step: scaled_s,
                    pos_factor_step: dp,
                    quotient: u2_minus_a2.to_expr(),
                })
            } else {
                bn.push_step(L0Rule::PolyIdentity {
                    target: u2_minus_a2.to_expr(),
                    base: Some(q_minus_cross),
                    ideal_terms: id_sq1,
                })
            };
            let diff1 = bn.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: u_nn,
                rhs_nonneg: a_nn,
                sq_diff: u2_a2_s,
            });
            let p_s = bn.push_step(L0Rule::PolyIdentity {
                target: p_red.to_expr(),
                base: Some(diff1),
                ideal_terms: vec![],
            });
            let cert = finalize_target(&mut bn, p_s, homog);
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
            return None;
        }

        // Subcase 2c: `U == 0` and opposite signs `V1*M1 - W2*M2 >= 0` -> single squaring!
        if u_poly.is_zero() && ((v1_pos && v2_neg) || (v1_neg && v2_pos)) {
            let (s_pos_i, vp, n_p, d_p, m_p, s_neg_i, wn, n_n, d_n, m_n) = if v1_pos {
                (
                    sig1,
                    v1.clone(),
                    n1_m,
                    d1_m,
                    m1,
                    sig2,
                    v2.neg(),
                    n2_m,
                    d2_m,
                    m2,
                )
            } else {
                (
                    sig2,
                    v2.clone(),
                    n2_m,
                    d2_m,
                    m2,
                    sig1,
                    v1.neg(),
                    n1_m,
                    d1_m,
                    m1,
                )
            };
            let sq_raw = d_n
                .mul(&vp.pow(2, limits).ok()?, limits)
                .ok()?
                .mul(&n_p, limits)
                .ok()?
                .sub(
                    &d_p.mul(&wn.pow(2, limits).ok()?, limits)
                        .ok()?
                        .mul(&n_n, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let (sq_poly, sq_const_ideal) = reduce_sqrt_squares(&sq_raw, &const_lifts, limits)?;
            if poly_has_any_lift_var(&sq_poly, &lift_infos) || sq_poly.degree() > 14 {
                return None;
            }
            let sq_cert = solve_radfree_poly_cert(problem, &sq_poly, is_strict, true, limits)?;
            return lift_case_split_cert(problem, &sq_cert, limits, &|leaf_prob, leaf_sq| {
                let mut bn = clone_builder(&probe_builder);
                let mut bud_n = 6usize;
                let svp = prove_poly_inline(&mut bn, leaf_prob, &vp, false, &mut bud_n, limits)?;
                let swn = prove_poly_inline(&mut bn, leaf_prob, &wn, false, &mut bud_n, limits)?;
                let (_, mp_nn, _, _, idp) =
                    rad_monom_sq_data(s_pos_i, &lift_infos, &mut bn, limits)?;
                let (_, mn_nn, _, _, idn) =
                    rad_monom_sq_data(s_neg_i, &lift_infos, &mut bn, limits)?;
                let lhs_nn = bn.push_step(L0Rule::MulNonNeg(svp, mp_nn));
                let rhs_nn = bn.push_step(L0Rule::MulNonNeg(swn, mn_nn));
                let (sq_s, homog) = splice_leaf_cert(&mut bn, leaf_sq)?;
                let diff2 = vp
                    .mul(&m_p, limits)
                    .ok()?
                    .pow(2, limits)
                    .ok()?
                    .sub(&wn.mul(&m_n, limits).ok()?.pow(2, limits).ok()?, limits)
                    .ok()?;
                let dn_vp2 = d_n.mul(&vp.pow(2, limits).ok()?, limits).ok()?;
                let neg_dp_wn2 = d_p.mul(&wn.pow(2, limits).ok()?, limits).ok()?.neg();
                let mut id_all: Vec<(Expr, usize)> = sq_const_ideal.clone();
                for (he, sid) in &idp {
                    let hp = Poly::from_expr(he, limits).ok()?;
                    id_all.push((dn_vp2.mul(&hp, limits).ok()?.to_expr(), *sid));
                }
                for (he, sid) in &idn {
                    let hp = Poly::from_expr(he, limits).ok()?;
                    id_all.push((neg_dp_wn2.mul(&hp, limits).ok()?.to_expr(), *sid));
                }
                let sq_aligned = if need_d12_div {
                    let dp = prove_poly_inline(&mut bn, leaf_prob, &d12, true, &mut bud_n, limits)?;
                    let scaled_s = bn.push_step(L0Rule::PolyIdentity {
                        target: d12.mul(&diff2, limits).ok()?.to_expr(),
                        base: Some(sq_s),
                        ideal_terms: id_all,
                    });
                    bn.push_step(L0Rule::DivPosFactor {
                        product_step: scaled_s,
                        pos_factor_step: dp,
                        quotient: diff2.to_expr(),
                    })
                } else {
                    bn.push_step(L0Rule::PolyIdentity {
                        target: diff2.to_expr(),
                        base: Some(sq_s),
                        ideal_terms: id_all,
                    })
                };
                let diff_s = bn.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: lhs_nn,
                    rhs_nonneg: rhs_nn,
                    sq_diff: sq_aligned,
                });
                let p_s = bn.push_step(L0Rule::PolyIdentity {
                    target: p_red.to_expr(),
                    base: Some(diff_s),
                    ideal_terms: vec![],
                });
                let c = finalize_target(&mut bn, p_s, homog);
                verify_proof(leaf_prob, &c, limits).ok()?;
                Some(c)
            });
        }
        return None;
    }

    // --- CASE 3: Triangle 3-sqrt `V1*M1 + V2*M2 >= W3*M3` (`U == 0`, polynomial radicands `D_i = 1`) ---
    if rad_terms.len() == 3 && u_poly.is_zero() {
        let mut b_probe = clone_builder(&probe_builder);
        let mut bud = 6usize;
        let mut pos_terms: Vec<(usize, Poly, Poly, Poly)> = Vec::new();
        let mut neg_terms: Vec<(usize, Poly, Poly, Poly)> = Vec::new();
        for (idx, (sig, vp)) in rad_terms.iter().enumerate() {
            let (m, _, nm, dm, _) = rad_monom_sq_data(sig, &lift_infos, &mut b_probe, limits)?;
            if dm != Poly::one() {
                return None;
            }
            if prove_poly_inline(&mut b_probe, problem, vp, false, &mut bud, limits).is_some() {
                pos_terms.push((idx, vp.clone(), m, nm));
            } else if prove_poly_inline(&mut b_probe, problem, &vp.neg(), false, &mut bud, limits)
                .is_some()
            {
                neg_terms.push((idx, vp.neg(), m, nm));
            } else {
                return None;
            }
        }
        // `V1*M1 + V2*M2 >= W3*M3`
        if pos_terms.len() == 2 && neg_terms.len() == 1 {
            let (i1, v1, m1, n1_m) = pos_terms.remove(0);
            let (i2, v2, m2, n2_m) = pos_terms.remove(0);
            let (i3, w3, m3, n3_m) = neg_terms.remove(0);
            let sig1 = &rad_terms[i1].0;
            let sig2 = &rad_terms[i2].0;
            let sig3 = &rad_terms[i3].0;
            let q_poly = w3
                .pow(2, limits)
                .ok()?
                .mul(&n3_m, limits)
                .ok()?
                .sub(&v1.pow(2, limits).ok()?.mul(&n1_m, limits).ok()?, limits)
                .ok()?
                .sub(&v2.pow(2, limits).ok()?.mul(&n2_m, limits).ok()?, limits)
                .ok()?;
            let sq2_poly = v1
                .pow(2, limits)
                .ok()?
                .mul(&v2.pow(2, limits).ok()?, limits)
                .ok()?
                .mul(&n1_m, limits)
                .ok()?
                .mul(&n2_m, limits)
                .ok()?
                .scale(&BigRational::from_integer(4.into()))
                .sub(&q_poly.pow(2, limits).ok()?, limits)
                .ok()?;
            if sq2_poly.degree() > 12 {
                return None;
            }
            let q_expr = q_poly.to_expr();
            let mut pos_q_prob = problem.clone();
            pos_q_prob.assumptions.push(Relation {
                lhs: q_expr.clone(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            });
            let sq2_cert =
                solve_radfree_poly_cert(&pos_q_prob, &sq2_poly, is_strict, false, limits)?;
            if sq2_cert.case_split.is_some() {
                return None;
            }
            let build_tri_leaf = |q_is_nonneg: bool| -> Option<ProofCert> {
                let mut bn = clone_builder(&probe_builder);
                let mut bud_n = 6usize;
                let q_a = bn.push_step(L0Rule::Assume(problem.assumptions.len()));
                let s_v1 = prove_poly_inline(&mut bn, problem, &v1, false, &mut bud_n, limits)?;
                let s_v2 = prove_poly_inline(&mut bn, problem, &v2, false, &mut bud_n, limits)?;
                let s_w3 = prove_poly_inline(&mut bn, problem, &w3, false, &mut bud_n, limits)?;
                let (_, m1_nn, _, _, id1) = rad_monom_sq_data(sig1, &lift_infos, &mut bn, limits)?;
                let (_, m2_nn, _, _, id2) = rad_monom_sq_data(sig2, &lift_infos, &mut bn, limits)?;
                let (_, m3_nn, _, _, id3) = rad_monom_sq_data(sig3, &lift_infos, &mut bn, limits)?;
                let t1 = bn.push_step(L0Rule::MulNonNeg(s_v1, m1_nn));
                let t2 = bn.push_step(L0Rule::MulNonNeg(s_v2, m2_nn));
                let b_nn = bn.push_step(L0Rule::AddNonNeg(t1, t2));
                let a_nn = bn.push_step(L0Rule::MulNonNeg(s_w3, m3_nn));
                let two_pos = bn.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
                let t12 = bn.push_step(L0Rule::MulNonNeg(t1, t2));
                let cross_nn = bn.push_step(L0Rule::MulNonNeg(two_pos, t12));
                let mut homog = None;
                let sq1_step = if q_is_nonneg {
                    let (sq2_s, h) = splice_leaf_cert(&mut bn, &sq2_cert)?;
                    homog = h;
                    let two_v1v2_m1m2 = v1
                        .mul(&v2, limits)
                        .ok()?
                        .mul(&m1, limits)
                        .ok()?
                        .mul(&m2, limits)
                        .ok()?
                        .scale(&BigRational::from_integer(2.into()));
                    let diff2 = two_v1v2_m1m2
                        .pow(2, limits)
                        .ok()?
                        .sub(&q_poly.pow(2, limits).ok()?, limits)
                        .ok()?;
                    let four_v12v22 = v1
                        .pow(2, limits)
                        .ok()?
                        .mul(&v2.pow(2, limits).ok()?, limits)
                        .ok()?
                        .scale(&BigRational::from_integer(4.into()));
                    let m22 = m2.pow(2, limits).ok()?;
                    let mut id_all: Vec<(Expr, usize)> = Vec::new();
                    for (he, sid) in &id1 {
                        let hp = Poly::from_expr(he, limits).ok()?;
                        id_all.push((
                            four_v12v22
                                .mul(&m22, limits)
                                .ok()?
                                .mul(&hp, limits)
                                .ok()?
                                .to_expr(),
                            *sid,
                        ));
                    }
                    for (he, sid) in &id2 {
                        let hp = Poly::from_expr(he, limits).ok()?;
                        id_all.push((
                            four_v12v22
                                .mul(&n1_m, limits)
                                .ok()?
                                .mul(&hp, limits)
                                .ok()?
                                .to_expr(),
                            *sid,
                        ));
                    }
                    let sq2_aligned = bn.push_step(L0Rule::PolyIdentity {
                        target: diff2.to_expr(),
                        base: Some(sq2_s),
                        ideal_terms: id_all,
                    });
                    bn.push_step(L0Rule::NonNegSquareDiff {
                        lhs_nonneg: cross_nn,
                        rhs_nonneg: q_a,
                        sq_diff: sq2_aligned,
                    })
                } else {
                    bn.push_step(L0Rule::AddNonNeg(cross_nn, q_a))
                };
                let b_poly = v1
                    .mul(&m1, limits)
                    .ok()?
                    .add(&v2.mul(&m2, limits).ok()?, limits)
                    .ok()?;
                let a_poly = w3.mul(&m3, limits).ok()?;
                let b2_minus_a2 = b_poly
                    .pow(2, limits)
                    .ok()?
                    .sub(&a_poly.pow(2, limits).ok()?, limits)
                    .ok()?;
                let v12 = v1.pow(2, limits).ok()?;
                let v22 = v2.pow(2, limits).ok()?;
                let neg_w32 = w3.pow(2, limits).ok()?.neg();
                let mut id_sq1: Vec<(Expr, usize)> = Vec::new();
                for (he, sid) in &id1 {
                    let hp = Poly::from_expr(he, limits).ok()?;
                    id_sq1.push((v12.mul(&hp, limits).ok()?.to_expr(), *sid));
                }
                for (he, sid) in &id2 {
                    let hp = Poly::from_expr(he, limits).ok()?;
                    id_sq1.push((v22.mul(&hp, limits).ok()?.to_expr(), *sid));
                }
                for (he, sid) in &id3 {
                    let hp = Poly::from_expr(he, limits).ok()?;
                    id_sq1.push((neg_w32.mul(&hp, limits).ok()?.to_expr(), *sid));
                }
                let b2_a2_s = bn.push_step(L0Rule::PolyIdentity {
                    target: b2_minus_a2.to_expr(),
                    base: Some(sq1_step),
                    ideal_terms: id_sq1,
                });
                let diff1 = bn.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: b_nn,
                    rhs_nonneg: a_nn,
                    sq_diff: b2_a2_s,
                });
                let p_s = bn.push_step(L0Rule::PolyIdentity {
                    target: p_red.to_expr(),
                    base: Some(diff1),
                    ideal_terms: vec![],
                });
                Some(finalize_target(&mut bn, p_s, homog))
            };
            let b_pos = build_tri_leaf(true)?;
            let b_neg = build_tri_leaf(false)?;
            let full_cert = ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(verify::CaseSplitCert {
                    split_expr: q_expr,
                    nonneg_branch: Box::new(b_pos),
                    nonpos_branch: Box::new(b_neg),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            };
            if verify_proof(problem, &full_cert, limits).is_ok() {
                return Some(full_cert);
            }
        }
    }

    None
}

/// Pure-L0 Cyclic Per-Term Radical Envelope Prover:
/// For 3-variable cyclic goals `sum_{i=0}^2 T_i <= RHS` (or `>= RHS`, `<`, `>`), where each
/// `T_i` is a single-sqrt term (`p_i / sqrt(q_i)` or `p_i * sqrt(q_i)`), tests compact
/// boundary-matched rational templates `R_i(a, b, c)`, certifies each `T_i <= R_i` (or `>= R_i`)
/// via exact single-radical squaring (`NonNegSquareDiff`), certifies `sum R_i <= RHS` via SOS,
/// and combines all 4 steps in a single pure-L0 DAG verified by `verify_proof`.
pub fn prove_via_cyclic_radical_term_envelope(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    if !(2..=4).contains(&problem.variables.len()) {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    let _guard =
        crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));

    // Fast path: Weighted Cauchy-Schwarz on sum of sqrts `(sum sqrt(A_i))^2 <= (sum W_i)*(sum A_i / W_i)`
    // for `n in 2..=4` (e.g. `sum_{cyc} sqrt(2a/(a+b)) <= 4` in 4 vars, `sum sqrt(x(y+z)) <= ...`)!
    if let Some(c) = prove_via_sqrt_sum_cauchy_l0(problem, limits) {
        return Some(c);
    }
    if problem.variables.len() != 3 {
        return None;
    }

    let lhs_has_rad = problem.goal.lhs.has_radicals();
    let rhs_has_rad = problem.goal.rhs.has_radicals();
    let (sum_side, other_side, need_upper) = match (lhs_has_rad, rhs_has_rad) {
        (true, false) => (
            &problem.goal.lhs,
            &problem.goal.rhs,
            matches!(problem.goal.op, RelOp::Le | RelOp::Lt),
        ),
        (false, true) => (
            &problem.goal.rhs,
            &problem.goal.lhs,
            matches!(problem.goal.op, RelOp::Ge | RelOp::Gt),
        ),
        _ => return None,
    };
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    if raw_terms.len() != 3 {
        return None;
    }
    let mut terms: Vec<SqrtTerm> = Vec::with_capacity(3);
    for t in raw_terms {
        if !t.has_radicals() {
            return None;
        }
        terms.push(extract_sqrt_term(t, limits)?);
    }

    // Require all 3 variables to be nonnegative (or positive).
    let mut probe = CertBuilder::new(limits);
    probe.seed_assumptions(problem);
    for v in &problem.variables {
        probe.prove_nonneg(&Expr::Var(v.clone()))?;
    }

    let (v0, v1, v2) = (
        problem.variables[0].clone(),
        problem.variables[1].clone(),
        problem.variables[2].clone(),
    );
    let cyc_shift = |e: &Expr, shift: usize| -> Expr {
        let mut map = BTreeMap::new();
        match shift {
            1 => {
                map.insert(v0.clone(), Expr::Var(v1.clone()));
                map.insert(v1.clone(), Expr::Var(v2.clone()));
                map.insert(v2.clone(), Expr::Var(v0.clone()));
            }
            2 => {
                map.insert(v0.clone(), Expr::Var(v2.clone()));
                map.insert(v1.clone(), Expr::Var(v0.clone()));
                map.insert(v2.clone(), Expr::Var(v1.clone()));
            }
            _ => return e.clone(),
        }
        e.substitute(&map)
    };

    // Build deterministic positive feasible sample points for fast numerical template screening.
    let mut sample_pts: Vec<BTreeMap<String, f64>> = Vec::new();
    let raw_samples: &[(f64, f64, f64)] = &[
        (1.0, 1.0, 1.0),
        (1.0, 1.0, 0.01),
        (1.0, 0.01, 1.0),
        (0.01, 1.0, 1.0),
        (1.0, 0.01, 0.01),
        (0.01, 1.0, 0.01),
        (0.01, 0.01, 1.0),
        (2.0, 1.0, 1.0),
        (1.0, 2.0, 1.0),
        (1.0, 1.0, 2.0),
        (3.0, 1.0, 0.2),
        (0.2, 3.0, 1.0),
        (1.0, 0.2, 3.0),
        (5.0, 2.0, 1.0),
        (2.0, 5.0, 1.0),
        (1.0, 2.0, 5.0),
        (0.5, 1.5, 3.5),
        (3.5, 0.5, 1.5),
        (1.5, 3.5, 0.5),
        (10.0, 1.0, 0.1),
    ];
    let has_eq = problem.assumptions.iter().any(|a| a.op == RelOp::Eq);
    for &(x, y, z) in raw_samples {
        let mut env = BTreeMap::new();
        env.insert(v0.clone(), x);
        env.insert(v1.clone(), y);
        env.insert(v2.clone(), z);
        if has_eq {
            // Check approximate feasibility for equality constraints (e.g. skip if violated;
            // we also add normalized simplex/sphere/prod points below).
            let ok = problem.assumptions.iter().all(|a| {
                let (Some(lv), Some(rv)) = (a.lhs.eval_f64(&env), a.rhs.eval_f64(&env)) else {
                    return false;
                };
                match a.op {
                    RelOp::Eq => (lv - rv).abs() < 1e-6,
                    RelOp::Ge | RelOp::Gt => lv >= rv - 1e-6,
                    RelOp::Le | RelOp::Lt => lv <= rv + 1e-6,
                    RelOp::Ne => (lv - rv).abs() > 1e-6,
                }
            });
            if !ok {
                // Try scaling `(x, y, z)` to satisfy `sum = 1`, `sum = 3`, `prod = 1`, or `e2 = 1`.
                let s = x + y + z;
                let p = (x * y * z).cbrt();
                let e2 = (x * y + y * z + z * x).sqrt();
                for scale in [1.0 / s, 3.0 / s, 1.0 / p, 1.0 / e2] {
                    if !scale.is_finite() || scale <= 0.0 {
                        continue;
                    }
                    let mut env2 = BTreeMap::new();
                    env2.insert(v0.clone(), x * scale);
                    env2.insert(v1.clone(), y * scale);
                    env2.insert(v2.clone(), z * scale);
                    let ok2 = problem.assumptions.iter().all(|a| {
                        let (Some(lv), Some(rv)) = (a.lhs.eval_f64(&env2), a.rhs.eval_f64(&env2))
                        else {
                            return false;
                        };
                        match a.op {
                            RelOp::Eq => (lv - rv).abs() < 1e-5,
                            RelOp::Ge | RelOp::Gt => lv >= rv - 1e-6,
                            RelOp::Le | RelOp::Lt => lv <= rv + 1e-6,
                            RelOp::Ne => (lv - rv).abs() > 1e-6,
                        }
                    });
                    if ok2 {
                        sample_pts.push(env2);
                        break;
                    }
                }
                continue;
            }
        }
        sample_pts.push(env);
    }
    if sample_pts.is_empty() {
        return None;
    }

    // Build exact term expressions `T_i` and evaluate them on `sample_pts`.
    let term_exprs: Vec<Expr> = terms
        .iter()
        .map(|t| {
            let sq = Expr::Call("sqrt".to_string(), vec![t.radicand.clone()]);
            if t.is_recip {
                Expr::mk_div(t.c_expr.clone(), sq)
            } else {
                Expr::mk_mul(t.c_expr.clone(), sq)
            }
        })
        .collect();
    let mut t_vals: Vec<[f64; 3]> = Vec::with_capacity(sample_pts.len());
    let mut rhs_vals: Vec<f64> = Vec::with_capacity(sample_pts.len());
    for pt in &sample_pts {
        let v_rhs = other_side.eval_f64(pt)?;
        let v_t0 = term_exprs[0].eval_f64(pt)?;
        let v_t1 = term_exprs[1].eval_f64(pt)?;
        let v_t2 = term_exprs[2].eval_f64(pt)?;
        if !v_rhs.is_finite() || !v_t0.is_finite() || !v_t1.is_finite() || !v_t2.is_finite() {
            return None;
        }
        t_vals.push([v_t0, v_t1, v_t2]);
        rhs_vals.push(v_rhs);
    }

    // Detect homogeneity degree of `T_0` (`0` or `1`).
    let mut pt1 = BTreeMap::new();
    pt1.insert(v0.clone(), 1.0);
    pt1.insert(v1.clone(), 1.0);
    pt1.insert(v2.clone(), 1.0);
    let mut pt2 = BTreeMap::new();
    pt2.insert(v0.clone(), 2.0);
    pt2.insert(v1.clone(), 2.0);
    pt2.insert(v2.clone(), 2.0);
    let deg_hint = match (term_exprs[0].eval_f64(&pt1), term_exprs[0].eval_f64(&pt2)) {
        (Some(f1), Some(f2)) if f1.abs() > 1e-9 => {
            let ratio = f2 / f1;
            if (ratio - 1.0).abs() < 1e-5 {
                Some(0i32)
            } else if (ratio - 2.0).abs() < 1e-5 {
                Some(1i32)
            } else {
                None
            }
        }
        _ => None,
    };

    let a = Expr::Var(v0.clone());
    let b = Expr::Var(v1.clone());
    let c = Expr::Var(v2.clone());
    let a2 = Expr::mk_pow(a.clone(), Expr::int(2));
    let b2 = Expr::mk_pow(b.clone(), Expr::int(2));
    let c2 = Expr::mk_pow(c.clone(), Expr::int(2));
    let ab = Expr::mk_mul(a.clone(), b.clone());
    let bc = Expr::mk_mul(b.clone(), c.clone());
    let ca = Expr::mk_mul(c.clone(), a.clone());
    let b_plus_c = Expr::mk_add(b.clone(), c.clone());
    let s1 = Expr::mk_add(Expr::mk_add(a.clone(), b.clone()), c.clone());
    let s2 = Expr::mk_add(Expr::mk_add(a2.clone(), b2.clone()), c2.clone());
    let e2 = Expr::mk_add(Expr::mk_add(ab.clone(), bc.clone()), ca.clone());
    let a_s1 = Expr::mk_mul(a.clone(), s1.clone());
    let a_bc_sum = Expr::mk_mul(a.clone(), b_plus_c.clone());
    let r_num = |n: i64, d: i64| Expr::Num(BigRational::new(BigInt::from(n), BigInt::from(d)));

    let mut base_templates: Vec<Expr> = Vec::new();
    if deg_hint == Some(0) || deg_hint.is_none() {
        // Boundary-matched `a*(a+b+c) / (a*(a+b+c) + alpha*b*c)` (exact at `(1,1,0)` and `(1,0,0)`!).
        for (an, ad) in [
            (2i64, 1i64),
            (1, 1),
            (3, 2),
            (1, 2),
            (3, 1),
            (4, 1),
            (6, 1),
            (8, 1),
        ] {
            let den = Expr::mk_add(a_s1.clone(), Expr::mk_mul(r_num(an, ad), bc.clone()));
            base_templates.push(Expr::mk_div(a_s1.clone(), den));
        }
        // `(a^2 + beta*a*(b+c)) / (a^2 + beta*a*(b+c) + alpha*b*c)`
        for (bn, bd, an, ad) in [(2i64, 1i64, 2i64, 1i64), (2, 1, 1, 1), (1, 2, 1, 1)] {
            let num = Expr::mk_add(a2.clone(), Expr::mk_mul(r_num(bn, bd), a_bc_sum.clone()));
            let den = Expr::mk_add(num.clone(), Expr::mk_mul(r_num(an, ad), bc.clone()));
            base_templates.push(Expr::mk_div(num, den));
        }
        // `a*(b+c) / (ab + bc + ca)` and `(a^2 + gamma*a*(b+c)) / (s2 + delta*e2)`
        base_templates.push(Expr::mk_div(a_bc_sum.clone(), e2.clone()));
        for (gn, gd, dn, dd) in [
            (0i64, 1i64, 0i64, 1i64),
            (1, 1, 1, 1),
            (1, 1, 2, 1),
            (1, 2, 1, 1),
            (2, 1, 2, 1),
        ] {
            let num = if gn == 0 {
                a2.clone()
            } else {
                Expr::mk_add(a2.clone(), Expr::mk_mul(r_num(gn, gd), a_bc_sum.clone()))
            };
            let den = if dn == 0 {
                s2.clone()
            } else {
                Expr::mk_add(s2.clone(), Expr::mk_mul(r_num(dn, dd), e2.clone()))
            };
            base_templates.push(Expr::mk_div(num, den));
        }
        // Linear denominator templates `a / (a + beta*(b+c))` and `(a + beta*(b+c)) / (a + b + c)`
        for (bn, bd) in [(1i64, 2i64), (1, 1), (2, 1), (1, 3)] {
            let den = Expr::mk_add(a.clone(), Expr::mk_mul(r_num(bn, bd), b_plus_c.clone()));
            base_templates.push(Expr::mk_div(a.clone(), den));
            let num = Expr::mk_add(a.clone(), Expr::mk_mul(r_num(bn, bd), b_plus_c.clone()));
            base_templates.push(Expr::mk_div(num, s1.clone()));
        }
        base_templates.push(Expr::mk_div(a.clone(), s1.clone()));
        // Asymmetric cyclic `a / (a + alpha*b)` and `(a + alpha*b) / (a + b + c)`
        for (an, ad) in [(1i64, 1i64), (1, 2), (2, 1)] {
            base_templates.push(Expr::mk_div(
                a.clone(),
                Expr::mk_add(a.clone(), Expr::mk_mul(r_num(an, ad), b.clone())),
            ));
            base_templates.push(Expr::mk_div(
                Expr::mk_add(a.clone(), Expr::mk_mul(r_num(an, ad), b.clone())),
                s1.clone(),
            ));
        }
    }
    if deg_hint == Some(1) || deg_hint.is_none() {
        base_templates.push(Expr::mk_div(
            Expr::mk_add(a.clone(), b.clone()),
            Expr::int(2),
        ));
        base_templates.push(Expr::mk_div(
            Expr::mk_add(a2.clone(), b2.clone()),
            Expr::mk_add(a.clone(), b.clone()),
        ));
        for (an, ad) in [(0i64, 1i64), (1, 1), (2, 1)] {
            let num = if an == 0 {
                a2.clone()
            } else {
                Expr::mk_add(a2.clone(), Expr::mk_mul(r_num(an, ad), bc.clone()))
            };
            base_templates.push(Expr::mk_div(num, s1.clone()));
        }
        base_templates.push(Expr::mk_div(
            Expr::mk_add(a_s1.clone(), bc.clone()),
            s1.clone(),
        ));
    }

    // Build `(R_0, R_1, R_2)` candidates passing numerical screening.
    let mut passing: Vec<[Expr; 3]> = Vec::new();
    let mut edge_pt = BTreeMap::new();
    edge_pt.insert(v0.clone(), 1.0);
    edge_pt.insert(v1.clone(), 1.0);
    edge_pt.insert(v2.clone(), 1e-4);

    for base in &base_templates {
        let mut scales: Vec<BigRational> = vec![BigRational::one()];
        for ref_pt in [&pt1, &edge_pt] {
            if let (Some(tv), Some(bv)) = (term_exprs[0].eval_f64(ref_pt), base.eval_f64(ref_pt))
                && bv.abs() > 1e-9
                && tv.is_finite()
                && tv / bv > 0.0
                && let Some(k) = crate::counterexample::snap_rational(tv / bv, 12)
                && k.is_positive()
                && !scales.contains(&k)
            {
                scales.push(k);
            }
        }
        if let (Some(rv), Some(bv)) = (other_side.eval_f64(&pt1), base.eval_f64(&pt1))
            && bv.abs() > 1e-9
            && rv / (3.0 * bv) > 0.0
            && let Some(k) = crate::counterexample::snap_rational(rv / (3.0 * bv), 12)
            && k.is_positive()
            && !scales.contains(&k)
        {
            scales.push(k);
        }

        for k in scales {
            let r0 = if k.is_one() {
                base.clone()
            } else {
                Expr::mk_mul(Expr::Num(k), base.clone())
            };
            let r1 = cyc_shift(&r0, 1);
            let r2 = cyc_shift(&r0, 2);
            let mut ok = true;
            for (pi, pt) in sample_pts.iter().enumerate() {
                let (Some(rv0), Some(rv1), Some(rv2)) =
                    (r0.eval_f64(pt), r1.eval_f64(pt), r2.eval_f64(pt))
                else {
                    ok = false;
                    break;
                };
                if !rv0.is_finite() || !rv1.is_finite() || !rv2.is_finite() {
                    ok = false;
                    break;
                }
                let r_sum = rv0 + rv1 + rv2;
                let tv = t_vals[pi];
                let rhs_v = rhs_vals[pi];
                if need_upper {
                    if rv0 + 1e-7 < tv[0]
                        || rv1 + 1e-7 < tv[1]
                        || rv2 + 1e-7 < tv[2]
                        || rhs_v + 1e-7 < r_sum
                    {
                        ok = false;
                        break;
                    }
                } else if tv[0] + 1e-7 < rv0
                    || tv[1] + 1e-7 < rv1
                    || tv[2] + 1e-7 < rv2
                    || r_sum + 1e-7 < rhs_v
                {
                    ok = false;
                    break;
                }
            }
            if ok {
                passing.push([r0, r1, r2]);
                if passing.len() >= 6 {
                    break;
                }
            }
        }
        if passing.len() >= 6 {
            break;
        }
    }

    // Try certifying each passing template `(R_0, R_1, R_2)` in 100% pure L0!
    for [r0, r1, r2] in passing {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let r_exprs = [r0, r1, r2];
        let mut r_polys: Vec<(Poly, Poly)> = Vec::with_capacity(3);
        let mut c_polys: Vec<(Poly, Poly)> = Vec::with_capacity(3);
        let mut parse_ok = true;
        for i in 0..3 {
            let (Ok((rn, rd)), Ok((cn, cd))) = (
                Poly::rational_from_expr(&r_exprs[i], limits),
                Poly::rational_from_expr(&terms[i].c_expr, limits),
            ) else {
                parse_ok = false;
                break;
            };
            r_polys.push((rn, rd));
            c_polys.push((cn, cd));
        }
        if !parse_ok {
            continue;
        }

        // Step 1: Certify each per-term squared polynomial inequality `sq_i >= 0`!
        let mut term_sq_certs: Vec<ProofCert> = Vec::with_capacity(3);
        let mut all_terms_ok = true;
        for i in 0..3 {
            let (ref rn, ref rd) = r_polys[i];
            let (ref cn, ref cd) = c_polys[i];
            let t = &terms[i];
            // If `is_recip`: `T = (cn/cd)/r`, `R = rn/rd`.
            //   `R >= T` <=> `cd*rn*r >= cn*rd` <=> `cd^2*rn^2*n - d*cn^2*rd^2 >= 0`
            //   `T >= R` <=> `cn*rd >= cd*rn*r` <=> `d*cn^2*rd^2 - cd^2*rn^2*n >= 0`
            // If `!is_recip`: `T = (cn/cd)*r`, `R = rn/rd`.
            //   `R >= T` <=> `cd*rn >= cn*rd*r` <=> `d*cd^2*rn^2 - cn^2*rd^2*n >= 0`
            //   `T >= R` <=> `cn*rd*r >= cd*rn` <=> `cn^2*rd^2*n - d*cd^2*rn^2 >= 0`
            let sq_poly_opt = if t.is_recip {
                let a2 = cd
                    .pow(2, limits)
                    .ok()
                    .and_then(|x| rn.pow(2, limits).ok().and_then(|y| x.mul(&y, limits).ok()))
                    .and_then(|x| x.mul(&t.n_poly, limits).ok());
                let b2 = t
                    .d_poly
                    .mul(&cn.pow(2, limits).ok()?, limits)
                    .ok()
                    .and_then(|x| rd.pow(2, limits).ok().and_then(|y| x.mul(&y, limits).ok()));
                match (a2, b2) {
                    (Some(a2), Some(b2)) => {
                        if need_upper {
                            a2.sub(&b2, limits).ok()
                        } else {
                            b2.sub(&a2, limits).ok()
                        }
                    }
                    _ => None,
                }
            } else {
                let a2 = t
                    .d_poly
                    .mul(&cd.pow(2, limits).ok()?, limits)
                    .ok()
                    .and_then(|x| rn.pow(2, limits).ok().and_then(|y| x.mul(&y, limits).ok()));
                let b2 = cn
                    .pow(2, limits)
                    .ok()
                    .and_then(|x| rd.pow(2, limits).ok().and_then(|y| x.mul(&y, limits).ok()))
                    .and_then(|x| x.mul(&t.n_poly, limits).ok());
                match (a2, b2) {
                    (Some(a2), Some(b2)) => {
                        if need_upper {
                            a2.sub(&b2, limits).ok()
                        } else {
                            b2.sub(&a2, limits).ok()
                        }
                    }
                    _ => None,
                }
            };
            let Some(sq_p) = sq_poly_opt else {
                all_terms_ok = false;
                break;
            };
            if sq_p.degree() > 12 {
                all_terms_ok = false;
                break;
            }
            let Some(c_sq) = solve_radfree_poly_cert(problem, &sq_p, false, false, limits) else {
                all_terms_ok = false;
                break;
            };
            if c_sq.case_split.is_some() || c_sq.homogenization.is_some() {
                all_terms_ok = false;
                break;
            }
            term_sq_certs.push(c_sq);
        }
        if !all_terms_ok {
            continue;
        }

        // Step 2: Certify `sum R_i <= RHS` (or `>= RHS`) via radical-free SOS!
        let sum_r_expr = Expr::mk_add(
            Expr::mk_add(r_exprs[0].clone(), r_exprs[1].clone()),
            r_exprs[2].clone(),
        );
        let (Ok((sr_n, sr_d)), Ok((oth_n, oth_d))) = (
            Poly::rational_from_expr(&sum_r_expr, limits),
            Poly::rational_from_expr(other_side, limits),
        ) else {
            continue;
        };
        let sum_gap_raw = if need_upper {
            oth_n.mul(&sr_d, limits).ok().and_then(|a| {
                sr_n.mul(&oth_d, limits)
                    .ok()
                    .and_then(|b| a.sub(&b, limits).ok())
            })
        } else {
            sr_n.mul(&oth_d, limits).ok().and_then(|a| {
                oth_n
                    .mul(&sr_d, limits)
                    .ok()
                    .and_then(|b| a.sub(&b, limits).ok())
            })
        };
        let Some(sum_gap_poly) = sum_gap_raw else {
            continue;
        };
        if sum_gap_poly.degree() > 12 {
            continue;
        }
        let Some(sum_cert) =
            solve_radfree_poly_cert(problem, &sum_gap_poly, is_strict, false, limits)
        else {
            continue;
        };
        if sum_cert.case_split.is_some() || sum_cert.homogenization.is_some() {
            continue;
        }

        // Step 3: Assemble the complete 100% pure-L0 certificate inside one `CertBuilder`!
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        let mut bud = 12usize;
        let mut rad_g_bud = 8usize;
        // Lift the 3 radicals `r_i = sqrt(n_i / d_i)`.
        let mut r_vars: Vec<String> = Vec::with_capacity(3);
        let mut r_nn_steps: Vec<usize> = Vec::with_capacity(3);
        let mut r_eq_steps: Vec<usize> = Vec::with_capacity(3);
        let mut lift_ok = true;
        for (i, t) in terms.iter().enumerate() {
            let mut guard_helper = |obligation: &proof::DomainObligation| {
                prove_domain_obligation(obligation, &mut rad_g_bud, limits)
            };
            if !builder.guard_all_denominators_with(problem, &t.radicand, &mut guard_helper) {
                lift_ok = false;
                break;
            }
            let Some(n_sign) = prove_poly_inline(
                &mut builder,
                problem,
                &t.n_poly,
                t.is_recip,
                &mut bud,
                limits,
            ) else {
                lift_ok = false;
                break;
            };
            let rv = format!("__cte{i}");
            let lidx = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: rv.clone(),
                radicand: t.radicand.clone(),
                nonneg_step: n_sign,
                degree: 2,
            });
            let rnn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
            let req = builder.push_step(L0Rule::RadicalEq(lidx));
            builder.nonneg_steps.insert(Poly::var(&rv), rnn);
            if t.is_recip {
                builder.pos_steps.insert(Poly::var(&rv), rnn);
            }
            r_vars.push(rv);
            r_nn_steps.push(rnn);
            r_eq_steps.push(req);
        }
        if !lift_ok {
            continue;
        }

        // Guard all goal denominators (after radical replacement).
        let mut lifted_lhs = problem.goal.lhs.clone();
        let mut lifted_rhs = problem.goal.rhs.clone();
        for rl in &builder.radical_lifts {
            lifted_lhs = lifted_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
            lifted_rhs = lifted_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        }
        if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
            continue;
        }
        let mut g_bud = 8usize;
        let mut gh = |ob: &proof::DomainObligation| prove_domain_obligation(ob, &mut g_bud, limits);
        if !builder.guard_all_denominators_with(problem, &lifted_lhs, &mut gh)
            || !builder.guard_all_denominators_with(problem, &lifted_rhs, &mut gh)
        {
            continue;
        }

        // Prove each term difference `diff_i >= 0` with denominator `den_i > 0` where
        // `R_i - T_i = diff_i / den_i` (if `need_upper`) or `T_i - R_i = diff_i / den_i` (if `!need_upper`).
        let mut term_diffs: Vec<(Poly, usize, Poly, usize)> = Vec::with_capacity(3);
        let mut assemble_ok = true;
        for i in 0..3 {
            let (ref rn, ref rd) = r_polys[i];
            let (ref cn, ref cd) = c_polys[i];
            let t = &terms[i];
            let rp = Poly::var(&r_vars[i]);
            let (Some(rn_nn), Some(rd_pos), Some(cn_nn), Some(cd_pos)) = (
                prove_poly_inline(&mut builder, problem, rn, false, &mut bud, limits),
                prove_poly_inline(&mut builder, problem, rd, true, &mut bud, limits),
                prove_poly_inline(&mut builder, problem, cn, false, &mut bud, limits),
                prove_poly_inline(&mut builder, problem, cd, true, &mut bud, limits),
            ) else {
                assemble_ok = false;
                break;
            };
            let Some((sq_s, _)) = splice_leaf_cert(&mut builder, &term_sq_certs[i]) else {
                assemble_ok = false;
                break;
            };
            // LHS and RHS of `NonNegSquareDiff`:
            let (a_p, a_nn, b_p, b_nn, scale_eq_p, den_p, den_pos) = if t.is_recip {
                let lhs_p = cd
                    .mul(rn, limits)
                    .ok()
                    .and_then(|x| x.mul(&rp, limits).ok());
                let rhs_p = cn.mul(rd, limits).ok();
                let (Some(lhs_p), Some(rhs_p)) = (lhs_p, rhs_p) else {
                    assemble_ok = false;
                    break;
                };
                let cdrn = builder.push_step(L0Rule::MulNonNeg(cd_pos, rn_nn));
                let lhs_nn = builder.push_step(L0Rule::MulNonNeg(cdrn, r_nn_steps[i]));
                let rhs_nn = builder.push_step(L0Rule::MulNonNeg(cn_nn, rd_pos));
                let eq_scale = cd
                    .pow(2, limits)
                    .ok()
                    .and_then(|x| rn.pow(2, limits).ok().and_then(|y| x.mul(&y, limits).ok()));
                let Some(eq_scale) = eq_scale else {
                    assemble_ok = false;
                    break;
                };
                let dp = cd
                    .mul(rd, limits)
                    .ok()
                    .and_then(|x| x.mul(&rp, limits).ok());
                let Some(dp) = dp else {
                    assemble_ok = false;
                    break;
                };
                let cd_rd = builder.push_step(L0Rule::MulPos(cd_pos, rd_pos));
                let dp_s = builder.push_step(L0Rule::MulPos(cd_rd, r_nn_steps[i]));
                if need_upper {
                    (lhs_p, lhs_nn, rhs_p, rhs_nn, eq_scale, dp, dp_s)
                } else {
                    (rhs_p, rhs_nn, lhs_p, lhs_nn, eq_scale.neg(), dp, dp_s)
                }
            } else {
                let lhs_p = cd.mul(rn, limits).ok();
                let rhs_p = cn
                    .mul(rd, limits)
                    .ok()
                    .and_then(|x| x.mul(&rp, limits).ok());
                let (Some(lhs_p), Some(rhs_p)) = (lhs_p, rhs_p) else {
                    assemble_ok = false;
                    break;
                };
                let lhs_nn = builder.push_step(L0Rule::MulNonNeg(cd_pos, rn_nn));
                let cnrd = builder.push_step(L0Rule::MulNonNeg(cn_nn, rd_pos));
                let rhs_nn = builder.push_step(L0Rule::MulNonNeg(cnrd, r_nn_steps[i]));
                let eq_scale = cn
                    .pow(2, limits)
                    .ok()
                    .and_then(|x| rd.pow(2, limits).ok().and_then(|y| x.mul(&y, limits).ok()));
                let Some(eq_scale) = eq_scale else {
                    assemble_ok = false;
                    break;
                };
                let Some(dp) = cd.mul(rd, limits).ok() else {
                    assemble_ok = false;
                    break;
                };
                let dp_s = builder.push_step(L0Rule::MulPos(cd_pos, rd_pos));
                if need_upper {
                    (lhs_p, lhs_nn, rhs_p, rhs_nn, eq_scale.neg(), dp, dp_s)
                } else {
                    (rhs_p, rhs_nn, lhs_p, lhs_nn, eq_scale, dp, dp_s)
                }
            };
            let a2_b2 = a_p
                .pow(2, limits)
                .ok()
                .and_then(|x| b_p.pow(2, limits).ok().and_then(|y| x.sub(&y, limits).ok()));
            let Some(a2_b2) = a2_b2 else {
                assemble_ok = false;
                break;
            };
            let sq_diff_s = if t.d_poly == Poly::one() {
                builder.push_step(L0Rule::PolyIdentity {
                    target: a2_b2.to_expr(),
                    base: Some(sq_s),
                    ideal_terms: vec![(scale_eq_p.to_expr(), r_eq_steps[i])],
                })
            } else {
                let Some(di_pos) =
                    prove_poly_inline(&mut builder, problem, &t.d_poly, true, &mut bud, limits)
                else {
                    assemble_ok = false;
                    break;
                };
                let Some(scaled_a2_b2) = t.d_poly.mul(&a2_b2, limits).ok() else {
                    assemble_ok = false;
                    break;
                };
                let prod_s = builder.push_step(L0Rule::PolyIdentity {
                    target: scaled_a2_b2.to_expr(),
                    base: Some(sq_s),
                    ideal_terms: vec![(scale_eq_p.to_expr(), r_eq_steps[i])],
                });
                builder.push_step(L0Rule::DivPosFactor {
                    product_step: prod_s,
                    pos_factor_step: di_pos,
                    quotient: a2_b2.to_expr(),
                })
            };
            let diff_s = builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: a_nn,
                rhs_nonneg: b_nn,
                sq_diff: sq_diff_s,
            });
            let Some(diff_p) = a_p.sub(&b_p, limits).ok() else {
                assemble_ok = false;
                break;
            };
            term_diffs.push((diff_p, diff_s, den_p, den_pos));
        }
        if !assemble_ok {
            continue;
        }

        // Splice `sum_gap_poly >= 0` (`> 0` if strict), with denominator `sr_d * oth_d > 0`.
        let Some((sum_s, _)) = splice_leaf_cert(&mut builder, &sum_cert) else {
            continue;
        };
        let (Some(srd_pos), Some(othd_pos)) = (
            prove_poly_inline(&mut builder, problem, &sr_d, true, &mut bud, limits),
            prove_poly_inline(&mut builder, problem, &oth_d, true, &mut bud, limits),
        ) else {
            continue;
        };
        let sum_den_p = match sr_d.mul(&oth_d, limits) {
            Ok(p) => p,
            Err(_) => continue,
        };
        let sum_den_pos = builder.push_step(L0Rule::MulPos(srd_pos, othd_pos));

        // Combine: `sum_{i=0}^2 (diff_i / den_i) + (sum_gap / sum_den) == orig_goal_diff / orig_goal_den`!
        let mut all_fracs: Vec<(usize, Poly, usize)> = Vec::with_capacity(4);
        for (_, ds, dp, dpos) in &term_diffs {
            all_fracs.push((*ds, dp.clone(), *dpos));
        }
        all_fracs.push((sum_s, sum_den_p, sum_den_pos));

        let (Ok((gl_n, gl_d)), Ok((gr_n, gr_d))) = (
            Poly::rational_from_expr(&lifted_lhs, limits),
            Poly::rational_from_expr(&lifted_rhs, limits),
        ) else {
            continue;
        };
        let orig_den = match gl_d.mul(&gr_d, limits) {
            Ok(p) => p,
            Err(_) => continue,
        };
        let neg_orig = builder.negative_product(&gl_d, &gr_d).unwrap_or(false);
        let raw_orig_diff = match gl_n
            .mul(&gr_d, limits)
            .and_then(|a| gr_n.mul(&gl_d, limits).and_then(|b| a.sub(&b, limits)))
        {
            Ok(p) => p,
            Err(_) => continue,
        };
        let orig_target = if matches!(problem.goal.op, RelOp::Le | RelOp::Lt) ^ neg_orig {
            raw_orig_diff.neg()
        } else {
            raw_orig_diff
        };
        let Some(orig_den_pos) =
            prove_poly_inline(&mut builder, problem, &orig_den, true, &mut bud, limits)
        else {
            continue;
        };

        // Total common denominator `M = prod_{k=0}^3 den_k > 0`.
        let mut total_den_p = Poly::one();
        let mut total_den_pos: Option<usize> = None;
        let mut acc_num: Option<usize> = None;
        let mut comb_ok = true;
        for (k, &(num_s, ref den_p, den_pos)) in all_fracs.iter().enumerate() {
            total_den_p = match total_den_p.mul(den_p, limits) {
                Ok(p) => p,
                Err(_) => {
                    comb_ok = false;
                    break;
                }
            };
            total_den_pos = Some(match total_den_pos {
                None => den_pos,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, den_pos)),
            });
            let mut other_pos = orig_den_pos;
            for (j, &(_, _, other_dpos)) in all_fracs.iter().enumerate() {
                if j != k {
                    other_pos = builder.push_step(L0Rule::MulPos(other_pos, other_dpos));
                }
            }
            let term_s = if is_strict && k == 3 {
                builder.push_step(L0Rule::MulPos(num_s, other_pos))
            } else {
                builder.push_step(L0Rule::MulNonNeg(num_s, other_pos))
            };
            acc_num = Some(match acc_num {
                None => term_s,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_s)),
            });
        }
        if !comb_ok {
            continue;
        }
        let (Some(total_den_pos), Some(acc_num)) = (total_den_pos, acc_num) else {
            continue;
        };
        let Ok(scaled_target) = total_den_p.mul(&orig_target, limits) else {
            continue;
        };
        let scaled_s = builder.push_step(L0Rule::PolyIdentity {
            target: scaled_target.to_expr(),
            base: Some(acc_num),
            ideal_terms: vec![],
        });
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: scaled_s,
            pos_factor_step: total_den_pos,
            quotient: orig_target.to_expr(),
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }

    None
}

/// Pure-L0 Monomial Power-Raising (`k in {2, 3, 4, 6}` via 1 or 2 `NonNegSquareDiff` steps):
/// Given `A >= B` (with `A >= 0, B >= 0`, lifted radical variables `r_j` of degrees `d_j in {2,3,4}`),
/// computes `k = lcm(d_j)` (`k in {2, 3, 4, 6}`), checks whether reducing `A^k` and `B^k` modulo
/// `D_j * r_j^{d_j} - N_j = 0` eliminates ALL radical variables, solves the radical-free polynomial
/// via `solve_radfree_poly_cert`, and discharges `A >= B` via 1 (`k=2,3`) or 2 (`k=4,6`) `NonNegSquareDiff` steps!
fn prove_via_monomial_power_raise(
    problem: &Problem,
    probe_builder: &CertBuilder,
    lifted_lhs: &Expr,
    lifted_rhs: &Expr,
    is_strict: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let mut k = 1u32;
    for rl in &probe_builder.radical_lifts {
        let g = match (k, rl.degree) {
            (a, b) if a == b => a,
            (2, 4) | (4, 2) => 2,
            (2, 6) | (6, 2) => 2,
            (3, 6) | (6, 3) => 3,
            _ => 1,
        };
        k = (k / g).saturating_mul(rl.degree);
    }
    if !matches!(k, 2 | 3 | 4 | 6) {
        return None;
    }
    // For `k == 2` with 1 lift, standard Case 1 of `prove_via_radical_squaring` already handles it;
    // run here when `k > 2` OR when `k == 2` has >= 2 lifts (e.g. `r0 * r1` product!).
    if k == 2 && probe_builder.radical_lifts.len() == 1 {
        return None;
    }

    let mut pb = clone_builder(probe_builder);
    let mut g_bud = 10usize;
    let mut gh = |ob: &proof::DomainObligation| prove_domain_obligation(ob, &mut g_bud, limits);
    if !pb.guard_all_denominators_with(problem, lifted_lhs, &mut gh)
        || !pb.guard_all_denominators_with(problem, lifted_rhs, &mut gh)
    {
        return None;
    }
    let (nl, dl) = Poly::rational_from_expr(lifted_lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(lifted_rhs, limits).ok()?;
    let neg_denom = pb.negative_product(&dl, &dr).unwrap_or(false);
    let (big_p, small_p) = if matches!(problem.goal.op, RelOp::Le | RelOp::Lt) ^ neg_denom {
        (nr.mul(&dl, limits).ok()?, nl.mul(&dr, limits).ok()?)
    } else {
        (nl.mul(&dr, limits).ok()?, nr.mul(&dl, limits).ok()?)
    };
    let raw_target = big_p.sub(&small_p, limits).ok()?;

    // Collect lift info `(var, deg, rn, rd, nn_step, eq_step)`.
    let mut lifts = Vec::with_capacity(pb.radical_lifts.len());
    for (idx, rl) in pb.radical_lifts.clone().into_iter().enumerate() {
        let (rn, rd) = Poly::rational_from_expr(&rl.radicand, limits).ok()?;
        let nn = pb.push_step(L0Rule::RadicalNonNeg(idx));
        let eq = pb.push_step(L0Rule::RadicalEq(idx));
        pb.nonneg_steps.insert(Poly::var(&rl.var), nn);
        lifts.push((rl.var, rl.degree, rn, rd, nn, eq));
    }

    // Seed derived linear variable signs via Linear Farkas (e.g. `0 <= p, p + 1 <= q |- q > 0`)
    // so `prove_poly_inline` immediately proves products like `(4*p + 3)*(4*q + 3) >= 0`!
    for v in &problem.variables {
        let vp = Poly::var(v);
        if !pb.pos_steps.contains_key(&vp) {
            if let Some(ps) =
                crate::sos::try_prove_linear_farkas_in_builder(&mut pb, &vp, true, limits)
            {
                pb.pos_steps.insert(vp.clone(), ps);
                pb.nonneg_steps.insert(vp, ps);
            } else if !pb.nonneg_steps.contains_key(&vp)
                && let Some(ns) =
                    crate::sos::try_prove_linear_farkas_in_builder(&mut pb, &vp, false, limits)
            {
                pb.nonneg_steps.insert(vp, ns);
            }
        }
    }

    // Check `big_p >= 0` and `small_p >= 0` directly (via structural nonneg + Linear Farkas).
    let mut bud = 8usize;
    let big_nn = prove_poly_inline(&mut pb, problem, &big_p, false, &mut bud, limits)?;
    let small_nn = prove_poly_inline(&mut pb, problem, &small_p, false, &mut bud, limits)?;

    // Compute `big_p^k - small_p^k` and reduce every `r_j^{d_j} -> rn_j / rd_j`!
    let big_k = big_p.pow(k, limits).ok()?;
    let small_k = small_p.pow(k, limits).ok()?;
    let diff_k = big_k.sub(&small_k, limits).ok()?;

    // Track `scale_den * diff_k == radfree_p + sum_j q_j * (rd_j * r_j^{d_j} - rn_j)`.
    let mut cur = diff_k.clone();
    let mut scale_den = Poly::one();
    let mut scale_den_pos_opt: Option<usize> = None;
    let mut ideal_terms: Vec<(Poly, usize)> = Vec::new();
    for (r_var, deg, rn, rd, _nn, eq_step) in &lifts {
        let mut max_e = 0u32;
        for m in cur.terms().keys() {
            let e = m.powers().get(r_var).copied().unwrap_or(0);
            if !e.is_multiple_of(*deg) {
                return None;
            }
            max_e = max_e.max(e);
        }
        let max_q = max_e / *deg;
        if max_q == 0 {
            continue;
        }
        if *rd != Poly::one() {
            let rd_pos = prove_poly_inline(&mut pb, problem, rd, true, &mut bud, limits)?;
            let rd_pow = rd.pow(max_q, limits).ok()?;
            scale_den = scale_den.mul(&rd_pow, limits).ok()?;
            for _ in 0..max_q {
                scale_den_pos_opt = Some(match scale_den_pos_opt {
                    None => rd_pos,
                    Some(prev) => pb.push_step(L0Rule::MulPos(prev, rd_pos)),
                });
            }
            // Also multiply previous `ideal_terms` quotients by `rd^max_q`!
            for (prev_q, _) in &mut ideal_terms {
                *prev_q = prev_q.mul(&rd_pow, limits).ok()?;
            }
            cur = cur.mul(&rd_pow, limits).ok()?;
        }
        // Now divide out `rd * r_var^deg - rn` iteratively!
        let r_eq_p = rd
            .mul(&Poly::var(r_var).pow(*deg, limits).ok()?, limits)
            .ok()?
            .sub(rn, limits)
            .ok()?;
        let mut rem = Poly::zero();
        for (m, c) in cur.terms() {
            let e = m.powers().get(r_var).copied().unwrap_or(0);
            let q = e / *deg;
            let mut base_t = Poly::constant(c.clone());
            for (v, &ev) in m.powers() {
                if v != r_var {
                    base_t = base_t
                        .mul(&Poly::var(v).pow(ev, limits).ok()?, limits)
                        .ok()?;
                }
            }
            if q > 0 {
                // `rd^q * r^{q*deg} == rn^q (mod rd*r^deg - rn)`.
                // Divide `base_t` by `rd^q` if `rd != 1` (guaranteed divisible since we multiplied by `rd^max_q`!).
                let coeff_t = if *rd == Poly::one() {
                    base_t
                } else {
                    let rd_q = rd.pow(q, limits).ok()?;
                    crate::constraint_homog::exact_poly_div(&base_t, &rd_q, limits)?
                };
                let repl = coeff_t.mul(&rn.pow(q, limits).ok()?, limits).ok()?;
                rem = rem.add(&repl, limits).ok()?;
            } else {
                rem = rem.add(&base_t, limits).ok()?;
            }
        }
        let gap = cur.sub(&rem, limits).ok()?;
        if !gap.is_zero() {
            let q_eq = crate::constraint_homog::exact_poly_div(&gap, &r_eq_p, limits)?;
            ideal_terms.push((q_eq, *eq_step));
        }
        cur = rem;
    }
    // Verify ALL radical variables vanished!
    for (r_var, _, _, _, _, _) in &lifts {
        if cur.terms().keys().any(|m| m.powers().contains_key(r_var)) {
            return None;
        }
    }
    if cur.degree() > 14 {
        return None;
    }

    // Solve `cur >= 0` (or `> 0`) on `problem` (supporting `CaseSplit` via `lift_case_split_cert`)!
    let radfree_cert = solve_radfree_poly_cert(problem, &cur, is_strict, false, limits)?;
    if radfree_cert.homogenization.is_some() || !radfree_cert.radical_lifts.is_empty() {
        return None;
    }

    let ideal_exprs: Vec<(Expr, usize)> = ideal_terms
        .into_iter()
        .map(|(q, s)| (q.to_expr(), s))
        .collect();
    let full_cert = lift_case_split_cert(problem, &radfree_cert, limits, &|leaf_prob, leaf_rf| {
        let mut lb = clone_builder(&pb);
        let (rf_step, _) = splice_leaf_cert(&mut lb, leaf_rf)?;
        let diff_k_step = if let Some(sd_pos) = scale_den_pos_opt {
            let sd_pos_id = lb.push_step(L0Rule::PolyIdentity {
                target: scale_den.to_expr(),
                base: Some(sd_pos),
                ideal_terms: vec![],
            });
            let prod_s = lb.push_step(L0Rule::PolyIdentity {
                target: scale_den.mul(&diff_k, limits).ok()?.to_expr(),
                base: Some(rf_step),
                ideal_terms: ideal_exprs.clone(),
            });
            lb.push_step(L0Rule::DivPosFactor {
                product_step: prod_s,
                pos_factor_step: sd_pos_id,
                quotient: diff_k.to_expr(),
            })
        } else {
            lb.push_step(L0Rule::PolyIdentity {
                target: diff_k.to_expr(),
                base: Some(rf_step),
                ideal_terms: ideal_exprs.clone(),
            })
        };
        let diff_step = match k {
            2 | 3 => lb.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: big_nn,
                rhs_nonneg: small_nn,
                sq_diff: diff_k_step,
            }),
            4 => {
                let big2_nn = lb.push_step(L0Rule::MulNonNeg(big_nn, big_nn));
                let small2_nn = lb.push_step(L0Rule::MulNonNeg(small_nn, small_nn));
                let d2 = lb.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: big2_nn,
                    rhs_nonneg: small2_nn,
                    sq_diff: diff_k_step,
                });
                lb.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: big_nn,
                    rhs_nonneg: small_nn,
                    sq_diff: d2,
                })
            }
            6 => {
                let big2_nn = lb.push_step(L0Rule::MulNonNeg(big_nn, big_nn));
                let big3_nn = lb.push_step(L0Rule::MulNonNeg(big2_nn, big_nn));
                let small2_nn = lb.push_step(L0Rule::MulNonNeg(small_nn, small_nn));
                let small3_nn = lb.push_step(L0Rule::MulNonNeg(small2_nn, small_nn));
                let d3 = lb.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: big3_nn,
                    rhs_nonneg: small3_nn,
                    sq_diff: diff_k_step,
                });
                lb.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: big_nn,
                    rhs_nonneg: small_nn,
                    sq_diff: d3,
                })
            }
            _ => return None,
        };
        let concl = lb.push_step(L0Rule::PolyIdentity {
            target: raw_target.to_expr(),
            base: Some(diff_step),
            ideal_terms: vec![],
        });
        let c = lb.finish(concl);
        verify_proof(leaf_prob, &c, limits).ok()?;
        Some(c)
    })?;
    if verify_proof(problem, &full_cert, limits).is_ok() {
        return Some(full_cert);
    }
    None
}

/// Pure-L0 Weighted Cauchy-Schwarz on a sum of square roots `sum_{i=0}^{k-1} sqrt(A_i) <= B`
/// (`k in 2..=4`): chooses positive polynomial weights `W_i > 0` (`1`, `v_i`, `v_{i+1}`, `v_i + v_{i+1}`,
/// `v_i + v_{i+2}`), proves the radical-free rational upper bound `B^2 >= (sum W_i) * (sum A_i / W_i)`,
/// and bridges to `sum sqrt(A_i) <= B` via exact Lagrange squares `sum_{i<j} (W_j*r_i - W_i*r_j)^2 >= 0`
/// + `NonNegSquareDiff`!
fn prove_via_sqrt_sum_cauchy_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let n = problem.variables.len();
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, bound_side) = match problem.goal.op {
        RelOp::Le | RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Ge | RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };
    if !sum_side.has_radicals() {
        return None;
    }
    let bound_rad_opt = if bound_side.has_radicals() {
        let (bq, br) = match_pos_const_sqrt(bound_side)?;
        if br.has_radicals() {
            return None;
        }
        Some((bq, br))
    } else {
        None
    };
    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=4).contains(&k) {
        return None;
    }
    // Extract each term as `c_i * sqrt(A_i)` where `c_i` is radical-free rational -> `sqrt(c_i^2 * A_i)`.
    let mut term_rads: Vec<(Expr, Expr, Poly, Poly)> = Vec::with_capacity(k); // (orig_sqrt_rad, coeff_expr, A_num, A_den)
    for t in &raw_terms {
        let st = extract_sqrt_term(t, limits)?;
        if st.is_recip {
            return None;
        }
        // `st = c_expr * sqrt(radicand)` where `radicand = n_poly / d_poly`.
        let (cn, cd) = Poly::rational_from_expr(&st.c_expr, limits).ok()?;
        let a_n = cn.pow(2, limits).ok()?.mul(&st.n_poly, limits).ok()?;
        let a_d = cd.pow(2, limits).ok()?.mul(&st.d_poly, limits).ok()?;
        term_rads.push((st.radicand, st.c_expr, a_n, a_d));
    }

    // Build candidate weight tuples `W = [W_0, ..., W_{k-1}]`:
    let mut weight_cands: Vec<Vec<Expr>> = Vec::new();
    weight_cands.push(vec![Expr::int(1); k]);
    if k == n {
        // `W_i = v_i`, `W_i = v_{(i+1)%n}`, `W_i = v_i + v_{(i+1)%n}`, `W_i = v_i + v_{(i+2)%n}` (key for 4-var `567_pdf_P132`!),
        // and `W_i = v_i + v_{(i+1)%n} + v_{(i+2)%n}`!
        let vs = &problem.variables;
        weight_cands.push((0..n).map(|i| Expr::Var(vs[i].clone())).collect());
        weight_cands.push((0..n).map(|i| Expr::Var(vs[(i + 1) % n].clone())).collect());
        weight_cands.push(
            (0..n)
                .map(|i| Expr::mk_add(Expr::Var(vs[i].clone()), Expr::Var(vs[(i + 1) % n].clone())))
                .collect(),
        );
        if n >= 3 {
            weight_cands.push(
                (0..n)
                    .map(|i| {
                        Expr::mk_add(Expr::Var(vs[i].clone()), Expr::Var(vs[(i + 2) % n].clone()))
                    })
                    .collect(),
            );
            weight_cands.push(
                (0..n)
                    .map(|i| {
                        Expr::mk_add(
                            Expr::Var(vs[(i + 1) % n].clone()),
                            Expr::Var(vs[(i + 2) % n].clone()),
                        )
                    })
                    .collect(),
            );
            weight_cands.push(
                (0..n)
                    .map(|i| Expr::mk_add(Expr::Var(vs[i].clone()), Expr::int(1)))
                    .collect(),
            );
            weight_cands.push(
                (0..n)
                    .map(|i| Expr::mk_add(Expr::Var(vs[(i + 1) % n].clone()), Expr::int(1)))
                    .collect(),
            );
            weight_cands.push(
                (0..n)
                    .map(|i| {
                        Expr::mk_mul(
                            Expr::mk_add(Expr::Var(vs[i].clone()), Expr::int(1)),
                            Expr::mk_add(Expr::Var(vs[(i + 1) % n].clone()), Expr::int(1)),
                        )
                    })
                    .collect(),
            );
            weight_cands.push(
                (0..n)
                    .map(|i| {
                        Expr::mk_mul(Expr::Var(vs[i].clone()), Expr::Var(vs[(i + 1) % n].clone()))
                    })
                    .collect(),
            );
            weight_cands.push(
                (0..n)
                    .map(|i| {
                        Expr::mk_add(
                            Expr::mk_pow(Expr::Var(vs[i].clone()), Expr::int(2)),
                            Expr::mk_mul(
                                Expr::Var(vs[(i + 1) % n].clone()),
                                Expr::Var(vs[(i + 2) % n].clone()),
                            ),
                        )
                    })
                    .collect(),
            );
        }
    }

    let mut g_bud = 10usize;
    let mut gh = |ob: &proof::DomainObligation| prove_domain_obligation(ob, &mut g_bud, limits);
    let (base_b, lifted_lhs, lifted_rhs) = proof::lift_roots_with(problem, limits, false, &mut gh)?;
    let expected_lifts = k + usize::from(bound_rad_opt.is_some());
    if base_b.radical_lifts.len() != expected_lifts
        || base_b.radical_lifts.iter().any(|rl| rl.degree != 2)
        || lifted_lhs.has_radicals()
        || lifted_rhs.has_radicals()
    {
        return None;
    }

    let b_sq_expr = match &bound_rad_opt {
        None => Expr::mk_pow(bound_side.clone(), Expr::int(2)),
        Some((bq, br)) => Expr::mk_mul(Expr::Num(bq * bq), br.clone()),
    };
    for w_vec in weight_cands {
        if crate::search::deadline_exceeded() {
            return None;
        }
        // Build `sum_W * sum (A_i / W_i) <= B^2`!
        let sum_w_expr = w_vec.iter().cloned().reduce(Expr::mk_add)?;
        let mut sum_aw_terms = Vec::with_capacity(k);
        for i in 0..k {
            let a_i_expr = if term_rads[i].3 == Poly::one() {
                term_rads[i].2.to_expr()
            } else {
                Expr::mk_div(term_rads[i].2.to_expr(), term_rads[i].3.to_expr())
            };
            sum_aw_terms.push(Expr::mk_div(a_i_expr, w_vec[i].clone()));
        }
        let sum_aw_expr = sum_aw_terms.into_iter().reduce(Expr::mk_add)?;
        let cs_rhs = Expr::mk_mul(sum_w_expr.clone(), sum_aw_expr);
        let cs_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: b_sq_expr.clone(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: cs_rhs.clone(),
            },
        };
        if find_counterexample(&cs_prob, 128).is_some() {
            continue;
        }
        // Solve `B^2 >= (sum W_i)*(sum A_i / W_i)` via fast polynomial/rational solvers!
        let is_plain = |c: &ProofCert| {
            c.homogenization.is_none() && c.radical_lifts.is_empty() && c.case_split.is_none()
        };
        let cs_cert_opt = {
            let _cg =
                crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(600));
            crate::buffalo::prove_via_buffalo_way(&cs_prob, false, limits)
                .filter(is_plain)
                .or_else(|| {
                    crate::sparse_sos::prove_via_symmetry_sos(&cs_prob, limits).filter(is_plain)
                })
                .or_else(|| {
                    crate::sos::prove_inequality_sos_no_homog(
                        &cs_prob,
                        2,
                        if n <= 3 { 8 } else { 6 },
                        n.max(4),
                        limits,
                    )
                    .filter(is_plain)
                })
        };
        let Some(cs_cert) = cs_cert_opt else {
            continue;
        };

        // Pure-L0 replay combining `cs_cert` + Lagrange squares `sum_{i<j} (W_j*c_i*r_i - W_i*c_j*r_j)^2 >= 0` + `NonNegSquareDiff`!
        let mut pb = clone_builder(&base_b);
        if !pb.guard_all_denominators_with(problem, &lifted_lhs, &mut gh)
            || !pb.guard_all_denominators_with(problem, &lifted_rhs, &mut gh)
        {
            continue;
        }
        // Check all `W_i > 0`!
        let mut w_polys = Vec::with_capacity(k);
        let mut w_pos = Vec::with_capacity(k);
        let mut w_ok = true;
        for w_e in &w_vec {
            let Ok(wp) = Poly::from_expr(w_e, limits) else {
                w_ok = false;
                break;
            };
            let Some(ws) = pb.prove_pos(w_e) else {
                w_ok = false;
                break;
            };
            w_polys.push(wp);
            w_pos.push(ws);
        }
        if !w_ok {
            continue;
        }
        // Splice `cs_cert`: proves `cs_num >= 0` where `cs_num / cs_den == B^2 - (sum W_i)*(sum A_i / W_i)`.
        let Some((cs_step, _)) = splice_leaf_cert(&mut pb, &cs_cert) else {
            continue;
        };
        let (Ok((bn, bd)), Ok((cs_rn, cs_rd))) = (
            Poly::rational_from_expr(&b_sq_expr, limits),
            Poly::rational_from_expr(&cs_rhs, limits),
        ) else {
            continue;
        };
        let Ok(cs_den) = bd.mul(&cs_rd, limits) else {
            continue;
        };
        let Ok(cs_num) = bn
            .mul(&cs_rd, limits)
            .and_then(|a| cs_rn.mul(&bd, limits).and_then(|b| a.sub(&b, limits)))
        else {
            continue;
        };
        let Some(cs_den_pos) = pb.prove_pos(&cs_den.to_expr()) else {
            continue;
        };

        // Original lifted goal `lifted_bound - lifted_sum`:
        let (lifted_sum, lifted_bound) = match problem.goal.op {
            RelOp::Le | RelOp::Lt => (&lifted_lhs, &lifted_rhs),
            RelOp::Ge | RelOp::Gt => (&lifted_rhs, &lifted_lhs),
            _ => continue,
        };
        let (Ok((sn, sd)), Ok((bnd_n, bnd_d))) = (
            Poly::rational_from_expr(lifted_sum, limits),
            Poly::rational_from_expr(lifted_bound, limits),
        ) else {
            continue;
        };
        let Ok(orig_den) = sd.mul(&bnd_d, limits) else {
            continue;
        };
        let Some(orig_den_pos) = pb.prove_pos(&orig_den.to_expr()) else {
            continue;
        };
        let Ok(big_p) = bnd_n.mul(&sd, limits) else {
            continue;
        };
        let Ok(small_p) = sn.mul(&bnd_d, limits) else {
            continue;
        };
        let mut bud = 6usize;
        let Some(big_nn) = prove_poly_inline(&mut pb, problem, &big_p, false, &mut bud, limits)
        else {
            continue;
        };
        let Some(small_nn) = prove_poly_inline(&mut pb, problem, &small_p, false, &mut bud, limits)
        else {
            continue;
        };

        // Build `lagrange_sum = sum_{i < j} (prod_{t != i,j} W_t) * (prod_m a_d_m) * (W_j * c_i * r_i - W_i * c_j * r_j)^2 >= 0`!
        // Note: `c_i * r_i` has rational form `(c_num_i * r_i) / c_den_i`, so multiply by `prod c_den_m^2`!
        // Compute exact common denominator `D_rad = prod_m (c_den_m * rd_m) > 0` where `r_m^2 = rn_m / rd_m`.
        let mut lift_map: Vec<(String, Poly, Poly, usize)> = Vec::with_capacity(k);
        let mut l_ok = true;
        for (rad_e, _, _, _) in &term_rads {
            let Some(lidx) = pb
                .radical_lifts
                .iter()
                .position(|rl| rl.degree == 2 && rl.radicand == *rad_e)
            else {
                l_ok = false;
                break;
            };
            let rl = pb.radical_lifts[lidx].clone();
            let Ok((rn, rd)) = Poly::rational_from_expr(&rl.radicand, limits) else {
                l_ok = false;
                break;
            };
            let r_eq = pb.push_step(L0Rule::RadicalEq(lidx));
            lift_map.push((rl.var, rn, rd, r_eq));
        }
        if !l_ok {
            continue;
        }
        let mut bound_lift: Vec<(String, Poly, Poly, usize)> = Vec::new();
        if let Some((_, br)) = &bound_rad_opt {
            let Some(lidx) = pb
                .radical_lifts
                .iter()
                .position(|rl| rl.degree == 2 && rl.radicand == *br)
            else {
                continue;
            };
            let rl = pb.radical_lifts[lidx].clone();
            let Ok((rn, rd)) = Poly::rational_from_expr(&rl.radicand, limits) else {
                continue;
            };
            let r_eq = pb.push_step(L0Rule::RadicalEq(lidx));
            bound_lift.push((rl.var, rn, rd, r_eq));
        }
        // Build `T_i = c_num_i * (prod_{m != i} c_den_m) * r_i` so `sum T_i = C_den_all * (sum c_i * r_i)`.
        let mut c_nums = Vec::with_capacity(k);
        let mut c_dens = Vec::with_capacity(k);
        for (_, c_e, _, _) in &term_rads {
            let Ok((cn, cd)) = Poly::rational_from_expr(c_e, limits) else {
                l_ok = false;
                break;
            };
            c_nums.push(cn);
            c_dens.push(cd);
        }
        if !l_ok {
            continue;
        }
        let mut t_polys = Vec::with_capacity(k);
        for i in 0..k {
            let mut tp = c_nums[i].mul(&Poly::var(&lift_map[i].0), limits).ok()?;
            for (m, cd) in c_dens.iter().enumerate() {
                if m != i {
                    tp = tp.mul(cd, limits).ok()?;
                }
            }
            t_polys.push(tp);
        }
        let mut lag_step: Option<usize> = None;
        let mut lag_poly = Poly::zero();
        for i in 0..k {
            for j in (i + 1)..k {
                let Ok(diff_ij) = w_polys[j].mul(&t_polys[i], limits).and_then(|a| {
                    w_polys[i]
                        .mul(&t_polys[j], limits)
                        .and_then(|b| a.sub(&b, limits))
                }) else {
                    l_ok = false;
                    break;
                };
                let sq_s = pb.push_step(L0Rule::SquareNonNeg(diff_ij.to_expr()));
                let Ok(mut sq_p) = diff_ij.pow(2, limits) else {
                    l_ok = false;
                    break;
                };
                let mut cur_s = sq_s;
                for (m, (wp, &wps)) in w_polys.iter().zip(&w_pos).enumerate() {
                    if m != i && m != j {
                        cur_s = pb.push_step(L0Rule::MulNonNeg(cur_s, wps));
                        sq_p = sq_p.mul(wp, limits).ok()?;
                    }
                }
                lag_poly = lag_poly.add(&sq_p, limits).ok()?;
                lag_step = Some(match lag_step {
                    None => cur_s,
                    Some(prev) => pb.push_step(L0Rule::AddNonNeg(prev, cur_s)),
                });
            }
            if !l_ok {
                break;
            }
        }
        let Some(lag_s) = lag_step else {
            continue;
        };
        if !l_ok {
            continue;
        }
        // Now combine `cs_step` (`cs_num >= 0`) and `lag_s` (`lag_poly >= 0`) to prove
        // `M * (big_p^2 - small_p^2) >= 0` modulo `rd_m * r_m^2 - rn_m = 0`!
        // Specifically:
        // - `cs_num / cs_den == B^2 - (sum W) * (sum A_i / W_i)`
        // - `lag_poly / (prod W_m * prod c_den_m^2) == (sum W) * (sum c_i^2 * r_i^2 / W_i) - (sum c_i * r_i)^2`
        // - `(big_p^2 - small_p^2) / orig_den^2 == B^2 - (sum c_i * r_i)^2`!
        // So `M_den * (big_p^2 - small_p^2) == orig_den^2 * [w_prod * c_den_all^2 * cs_num + cs_den * lag_poly] (mod r_m^2 = rn_m/rd_m)`!
        let mut w_prod = Poly::one();
        let mut w_prod_pos = w_pos[0];
        w_prod = w_prod.mul(&w_polys[0], limits).ok()?;
        for i in 1..k {
            w_prod = w_prod.mul(&w_polys[i], limits).ok()?;
            w_prod_pos = pb.push_step(L0Rule::MulPos(w_prod_pos, w_pos[i]));
        }
        let mut c_den_all = Poly::one();
        for cd in &c_dens {
            c_den_all = c_den_all.mul(cd, limits).ok()?;
        }
        let Ok(c_den_all2) = c_den_all.pow(2, limits) else {
            continue;
        };
        let Some(c_den_all2_pos) = pb.prove_pos(&c_den_all2.to_expr()) else {
            continue;
        };
        let mut rd_prod = Poly::one();
        let mut rd_prod_pos_opt: Option<usize> = None;
        for (_, _, rd, _) in &lift_map {
            if *rd != Poly::one() {
                let Some(rp) = pb.prove_pos(&rd.to_expr()) else {
                    l_ok = false;
                    break;
                };
                rd_prod = rd_prod.mul(rd, limits).ok()?;
                rd_prod_pos_opt = Some(match rd_prod_pos_opt {
                    None => rp,
                    Some(prev) => pb.push_step(L0Rule::MulPos(prev, rp)),
                });
            }
        }
        if !l_ok {
            continue;
        }
        // Build `have_step = orig_den^2 * rd_prod * (w_prod * c_den_all^2 * cs_num + cs_den * lag_poly)`.
        let orig_den2_pos = pb.push_step(L0Rule::MulPos(orig_den_pos, orig_den_pos));
        let wc_pos = pb.push_step(L0Rule::MulPos(w_prod_pos, c_den_all2_pos));
        let t1 = if is_strict {
            pb.push_step(L0Rule::MulPos(wc_pos, cs_step))
        } else {
            pb.push_step(L0Rule::MulNonNeg(wc_pos, cs_step))
        };
        let t2 = pb.push_step(L0Rule::MulNonNeg(cs_den_pos, lag_s));
        let inner_s = pb.push_step(L0Rule::AddNonNeg(t1, t2));
        let mut mult_pos = orig_den2_pos;
        if let Some(rdp) = rd_prod_pos_opt {
            mult_pos = pb.push_step(L0Rule::MulPos(mult_pos, rdp));
        }
        let have_s = if is_strict {
            pb.push_step(L0Rule::MulPos(mult_pos, inner_s))
        } else {
            pb.push_step(L0Rule::MulNonNeg(mult_pos, inner_s))
        };
        let Ok(orig_den2) = orig_den.pow(2, limits) else {
            continue;
        };
        let Ok(have_p) = orig_den2.mul(&rd_prod, limits).and_then(|x| {
            w_prod
                .mul(&c_den_all2, limits)
                .and_then(|wc| wc.mul(&cs_num, limits))
                .and_then(|p1| {
                    cs_den
                        .mul(&lag_poly, limits)
                        .and_then(|p2| p1.add(&p2, limits))
                })
                .and_then(|ins| x.mul(&ins, limits))
        }) else {
            continue;
        };
        let Ok(div_p) = cs_den
            .mul(&w_prod, limits)
            .and_then(|a| a.mul(&c_den_all2, limits))
            .and_then(|b| b.mul(&rd_prod, limits))
        else {
            continue;
        };
        let Ok(big2_minus_small2) = big_p
            .pow(2, limits)
            .and_then(|a| small_p.pow(2, limits).and_then(|b| a.sub(&b, limits)))
        else {
            continue;
        };
        let Ok(want_p) = div_p.mul(&big2_minus_small2, limits) else {
            continue;
        };
        let Ok(mut rem) = want_p.sub(&have_p, limits) else {
            continue;
        };
        // Reduce `rem` modulo each `rd_m * r_m^2 - rn_m = 0`!
        let mut ideal_terms = Vec::new();
        for (r_var, rn, rd, r_eq) in lift_map.iter().chain(bound_lift.iter()) {
            let Ok(r_eq_p) = rd
                .mul(&Poly::var(r_var).pow(2, limits).ok()?, limits)
                .and_then(|a| a.sub(rn, limits))
            else {
                l_ok = false;
                break;
            };
            // Collect terms containing `r_var^2` and divide!
            let mut has_r2 = false;
            for m in rem.terms().keys() {
                if m.powers().get(r_var).copied().unwrap_or(0) >= 2 {
                    has_r2 = true;
                    break;
                }
            }
            if has_r2 {
                // Divide `rem` by `rd * r_var^2 - rn` term-by-term in `r_var^2`:
                let mut q_acc = Poly::zero();
                let mut next_rem = Poly::zero();
                for (m, c) in rem.terms() {
                    let e = m.powers().get(r_var).copied().unwrap_or(0);
                    if e >= 2 {
                        let mut rest = Poly::constant(c.clone());
                        for (v, &ev) in m.powers() {
                            if v == r_var {
                                if ev > 2 {
                                    rest = rest
                                        .mul(&Poly::var(v).pow(ev - 2, limits).ok()?, limits)
                                        .ok()?;
                                }
                            } else {
                                rest =
                                    rest.mul(&Poly::var(v).pow(ev, limits).ok()?, limits).ok()?;
                            }
                        }
                        let Some(q_term) = (if *rd == Poly::one() {
                            Some(rest)
                        } else {
                            crate::constraint_homog::exact_poly_div(&rest, rd, limits)
                        }) else {
                            l_ok = false;
                            break;
                        };
                        q_acc = q_acc.add(&q_term, limits).ok()?;
                        let repl = q_term.mul(rn, limits).ok()?;
                        next_rem = next_rem.add(&repl, limits).ok()?;
                    } else {
                        let mut t = Poly::constant(c.clone());
                        for (v, &ev) in m.powers() {
                            t = t.mul(&Poly::var(v).pow(ev, limits).ok()?, limits).ok()?;
                        }
                        next_rem = next_rem.add(&t, limits).ok()?;
                    }
                }
                if !l_ok {
                    break;
                }
                let _ = r_eq_p;
                if !q_acc.is_zero() {
                    ideal_terms.push((q_acc.to_expr(), *r_eq));
                }
                rem = next_rem;
            }
        }
        if !l_ok || !rem.is_zero() {
            continue;
        }
        let mut div_pos = pb.push_step(L0Rule::MulPos(cs_den_pos, wc_pos));
        if let Some(rdp) = rd_prod_pos_opt {
            div_pos = pb.push_step(L0Rule::MulPos(div_pos, rdp));
        }
        let div_pos_id = pb.push_step(L0Rule::PolyIdentity {
            target: div_p.to_expr(),
            base: Some(div_pos),
            ideal_terms: vec![],
        });
        let prod_s = pb.push_step(L0Rule::PolyIdentity {
            target: want_p.to_expr(),
            base: Some(have_s),
            ideal_terms,
        });
        let sq_diff_s = pb.push_step(L0Rule::DivPosFactor {
            product_step: prod_s,
            pos_factor_step: div_pos_id,
            quotient: big2_minus_small2.to_expr(),
        });
        let diff_s = pb.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: big_nn,
            rhs_nonneg: small_nn,
            sq_diff: sq_diff_s,
        });
        let raw_target = big_p.sub(&small_p, limits).ok()?;
        let concl = pb.push_step(L0Rule::PolyIdentity {
            target: raw_target.to_expr(),
            base: Some(diff_s),
            ideal_terms: vec![],
        });
        let cert = pb.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

// ===========================================================================
// Wave 3d: Pure-L0 3-Sqrt Triangle/Difference Squaring &
//          Constraint-Factored Radicand Cauchy (`ab+bc+ca=1`, `1/a+1/b+1/c=1`)
// ===========================================================================

/// Strip outer unit multipliers `(1) * e` or `e * (1)` (common in Suite 2 benchmarks).
fn strip_unit_mul(mut e: &Expr) -> &Expr {
    loop {
        if let Expr::Mul(a, b) = e {
            if a.eval_rational(&BTreeMap::new())
                .map(|r| r.is_one())
                .unwrap_or(false)
            {
                e = b;
                continue;
            }
            if b.eval_rational(&BTreeMap::new())
                .map(|r| r.is_one())
                .unwrap_or(false)
            {
                e = a;
                continue;
            }
        }
        return e;
    }
}

/// Match an additive expression of the form `c * sqrt(R)` (`c > 0`, rational constant `c`).
fn match_pos_const_sqrt(e: &Expr) -> Option<(BigRational, Expr)> {
    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 => {
            Some((BigRational::one(), args[0].clone()))
        }
        Expr::Pow(base, exp) => {
            if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                && *r.numer() == BigInt::from(1)
                && *r.denom() == BigInt::from(2)
            {
                Some((BigRational::one(), (**base).clone()))
            } else {
                None
            }
        }
        Expr::Mul(a, b) => {
            if let Ok(c) = a.eval_rational(&BTreeMap::new())
                && c.is_positive()
                && let Some((c2, r)) = match_pos_const_sqrt(b)
            {
                return Some((c * c2, r));
            }
            if let Ok(c) = b.eval_rational(&BTreeMap::new())
                && c.is_positive()
                && let Some((c2, r)) = match_pos_const_sqrt(a)
            {
                return Some((c * c2, r));
            }
            None
        }
        Expr::Div(a, b) => {
            if let Ok(d) = b.eval_rational(&BTreeMap::new())
                && d.is_positive()
                && let Some((c2, r)) = match_pos_const_sqrt(a)
            {
                return Some((c2 / d, r));
            }
            None
        }
        _ => None,
    }
}

/// Pure-L0 3-sqrt triangle inequality prover:
/// For `c1 * sqrt(A) + c2 * sqrt(B) >= c3 * sqrt(C)` (or `>`, `<=`, `<`) with positive rational
/// constants `c1, c2, c3` and polynomial radicands `A, B, C >= 0`:
/// Splits on `U = c3^2 * C - c1^2 * A - c2^2 * B`:
/// - On `-U >= 0`: `(c1*sA + c2*sB)^2 - (c3*sC)^2 = -U + 2*c1*c2*sA*sB >= 0` directly!
/// - On `U >= 0`: proves radical-free `4 * c1^2 * c2^2 * A * B - U^2 >= 0` (or `> 0`), then
///   applies two `NonNegSquareDiff` steps (`2*c1*c2*sA*sB >= U` => `c1*sA + c2*sB >= c3*sC`).
pub fn prove_via_3sqrt_squaring(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    let (ge_side, le_side, is_strict) = match problem.goal.op {
        RelOp::Ge => (
            strip_unit_mul(&problem.goal.lhs),
            strip_unit_mul(&problem.goal.rhs),
            false,
        ),
        RelOp::Gt => (
            strip_unit_mul(&problem.goal.lhs),
            strip_unit_mul(&problem.goal.rhs),
            true,
        ),
        RelOp::Le => (
            strip_unit_mul(&problem.goal.rhs),
            strip_unit_mul(&problem.goal.lhs),
            false,
        ),
        RelOp::Lt => (
            strip_unit_mul(&problem.goal.rhs),
            strip_unit_mul(&problem.goal.lhs),
            true,
        ),
        _ => return None,
    };
    let Expr::Add(t1_e, t2_e) = ge_side else {
        return None;
    };
    let (c1, r1) = match_pos_const_sqrt(t1_e)?;
    let (c2, r2) = match_pos_const_sqrt(t2_e)?;
    let (c3, r3) = match_pos_const_sqrt(le_side)?;
    if r1.has_radicals()
        || r2.has_radicals()
        || r3.has_radicals()
        || !r1.denominators().is_empty()
        || !r2.denominators().is_empty()
        || !r3.denominators().is_empty()
    {
        return None;
    }
    let p1 = Poly::from_expr(&r1, limits).ok()?;
    let p2 = Poly::from_expr(&r2, limits).ok()?;
    let p3 = Poly::from_expr(&r3, limits).ok()?;
    if p1 == p2 || p1 == p3 || p2 == p3 {
        return None;
    }

    let c1_sq = &c1 * &c1;
    let c2_sq = &c2 * &c2;
    let c3_sq = &c3 * &c3;
    let u_poly = p3
        .scale(&c3_sq)
        .sub(&p1.scale(&c1_sq), limits)
        .ok()?
        .sub(&p2.scale(&c2_sq), limits)
        .ok()?;
    let four_c12_sq = BigRational::from_integer(4.into()) * &c1_sq * &c2_sq;
    let sq_target = p1
        .mul(&p2, limits)
        .ok()?
        .scale(&four_c12_sq)
        .sub(&u_poly.pow(2, limits).ok()?, limits)
        .ok()?;
    if sq_target.degree() > 10 {
        return None;
    }

    // Build branches for `CaseSplit` on `U = c3^2*C - c1^2*A - c2^2*B`:
    let u_expr = u_poly.to_expr();
    let mut pos_u_prob = problem.clone();
    pos_u_prob.assumptions.push(Relation {
        lhs: u_expr.clone(),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let mut neg_u_prob = problem.clone();
    neg_u_prob.assumptions.push(Relation {
        lhs: Expr::mk_neg(u_expr.clone()),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let u_assump_idx = problem.assumptions.len();

    // 1. Solve `-U >= 0` branch directly (zero SDP!).
    let neg_branch = {
        let mut b = CertBuilder::new(limits);
        b.seed_assumptions(&neg_u_prob);
        let mut g_bud = 8usize;
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
        };
        let n1 = b.resolve_sign_with(
            &neg_u_prob,
            &r1,
            if is_strict {
                proof::Sign::Positive
            } else {
                proof::Sign::Nonnegative
            },
            &mut gh,
        )?;
        let n2 = b.resolve_sign_with(
            &neg_u_prob,
            &r2,
            if is_strict {
                proof::Sign::Positive
            } else {
                proof::Sign::Nonnegative
            },
            &mut gh,
        )?;
        let n3 = b
            .resolve_sign_with(&neg_u_prob, &r3, proof::Sign::Positive, &mut gh)
            .or_else(|| b.resolve_sign_with(&neg_u_prob, &r3, proof::Sign::Nonnegative, &mut gh))?;
        let mut mk = |var: &str, rad: &Expr, nn: usize| -> (usize, usize) {
            let idx = b.radical_lifts.len();
            b.radical_lifts.push(verify::RadicalLift {
                var: var.to_string(),
                radicand: rad.clone(),
                nonneg_step: nn,
                degree: 2,
            });
            (
                b.push_step(L0Rule::RadicalNonNeg(idx)),
                b.push_step(L0Rule::RadicalEq(idx)),
            )
        };
        let (s1_nn, s1_eq) = mk("__ts1", &r1, n1);
        let (s2_nn, s2_eq) = mk("__ts2", &r2, n2);
        let (s3_nn, s3_eq) = mk("__ts3", &r3, n3);
        let c1_s = b.push_step(L0Rule::ConstPos(c1.clone()));
        let c2_s = b.push_step(L0Rule::ConstPos(c2.clone()));
        let c3_s = b.push_step(L0Rule::ConstPos(c3.clone()));
        let two_c12 = b.push_step(L0Rule::ConstPos(
            BigRational::from_integer(2.into()) * &c1 * &c2,
        ));
        let prod12 = if is_strict {
            b.push_step(L0Rule::MulPos(s1_nn, s2_nn))
        } else {
            b.push_step(L0Rule::MulNonNeg(s1_nn, s2_nn))
        };
        let cross = if is_strict {
            b.push_step(L0Rule::MulPos(two_c12, prod12))
        } else {
            b.push_step(L0Rule::MulNonNeg(two_c12, prod12))
        };
        let neg_u_step = b.push_step(L0Rule::Assume(u_assump_idx));
        let sum_pos = b.push_step(L0Rule::AddNonNeg(neg_u_step, cross));
        let lhs_p = Poly::var("__ts1")
            .scale(&c1)
            .add(&Poly::var("__ts2").scale(&c2), limits)
            .ok()?;
        let rhs_p = Poly::var("__ts3").scale(&c3);
        let sq_diff_p = lhs_p
            .pow(2, limits)
            .ok()?
            .sub(&rhs_p.pow(2, limits).ok()?, limits)
            .ok()?;
        let sq_diff = b.push_step(L0Rule::PolyIdentity {
            target: sq_diff_p.to_expr(),
            base: Some(sum_pos),
            ideal_terms: vec![
                (Expr::Num(c1_sq.clone()), s1_eq),
                (Expr::Num(c2_sq.clone()), s2_eq),
                (Expr::Num(-c3_sq.clone()), s3_eq),
            ],
        });
        let t1_nn = b.push_step(L0Rule::MulNonNeg(c1_s, s1_nn));
        let t2_nn = b.push_step(L0Rule::MulNonNeg(c2_s, s2_nn));
        let lhs_nn = b.push_step(L0Rule::AddNonNeg(t1_nn, t2_nn));
        let lhs_nn = b.push_step(L0Rule::PolyIdentity {
            target: lhs_p.to_expr(),
            base: Some(lhs_nn),
            ideal_terms: vec![],
        });
        let rhs_nn = b.push_step(L0Rule::MulNonNeg(c3_s, s3_nn));
        let rhs_nn = b.push_step(L0Rule::PolyIdentity {
            target: rhs_p.to_expr(),
            base: Some(rhs_nn),
            ideal_terms: vec![],
        });
        let diff_s = b.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nn,
            rhs_nonneg: rhs_nn,
            sq_diff,
        });
        let concl = b.push_step(L0Rule::PolyIdentity {
            target: lhs_p.sub(&rhs_p, limits).ok()?.to_expr(),
            base: Some(diff_s),
            ideal_terms: vec![],
        });
        let cert = b.finish(concl);
        verify_proof(&neg_u_prob, &cert, limits).ok()?;
        cert
    };

    // 2. Solve `U >= 0` branch: prove `4*c1^2*c2^2*A*B - U^2 >= 0` (or `> 0`) radical-free!
    let sq_prob = Problem {
        variables: pos_u_prob.variables.clone(),
        assumptions: pos_u_prob.assumptions.clone(),
        goal: Relation {
            lhs: sq_target.to_expr(),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        },
    };
    let sq_cert = solve_radfree_poly_cert(&sq_prob, &sq_target, is_strict, false, limits)?;
    let pos_branch = lift_case_split_cert(&pos_u_prob, &sq_cert, limits, &|leaf_prob, leaf_sq| {
        if leaf_sq.homogenization.is_some() || !leaf_sq.radical_lifts.is_empty() {
            return None;
        }
        let mut b = CertBuilder::new(limits);
        b.seed_assumptions(leaf_prob);
        let mut g_bud = 8usize;
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
        };
        let n1 = b
            .resolve_sign_with(leaf_prob, &r1, proof::Sign::Positive, &mut gh)
            .or_else(|| {
                if !is_strict {
                    b.resolve_sign_with(leaf_prob, &r1, proof::Sign::Nonnegative, &mut gh)
                } else {
                    None
                }
            })?;
        let n2 = b
            .resolve_sign_with(leaf_prob, &r2, proof::Sign::Positive, &mut gh)
            .or_else(|| {
                if !is_strict {
                    b.resolve_sign_with(leaf_prob, &r2, proof::Sign::Nonnegative, &mut gh)
                } else {
                    None
                }
            })?;
        let n3 = b
            .resolve_sign_with(leaf_prob, &r3, proof::Sign::Positive, &mut gh)
            .or_else(|| b.resolve_sign_with(leaf_prob, &r3, proof::Sign::Nonnegative, &mut gh))?;
        let mut mk = |var: &str, rad: &Expr, nn: usize| -> (usize, usize) {
            let idx = b.radical_lifts.len();
            b.radical_lifts.push(verify::RadicalLift {
                var: var.to_string(),
                radicand: rad.clone(),
                nonneg_step: nn,
                degree: 2,
            });
            (
                b.push_step(L0Rule::RadicalNonNeg(idx)),
                b.push_step(L0Rule::RadicalEq(idx)),
            )
        };
        let (s1_nn, s1_eq) = mk("__ts1", &r1, n1);
        let (s2_nn, s2_eq) = mk("__ts2", &r2, n2);
        let (s3_nn, s3_eq) = mk("__ts3", &r3, n3);

        let off = b.steps.len();
        for r in &leaf_sq.steps {
            b.push_step(shift_rule(r, off));
        }
        let sq_concl = leaf_sq.conclusion + off;

        let cross_p = Poly::var("__ts1")
            .mul(&Poly::var("__ts2"), limits)
            .ok()?
            .scale(&(BigRational::from_integer(2.into()) * &c1 * &c2));
        let cross_sq_diff_p = cross_p
            .pow(2, limits)
            .ok()?
            .sub(&u_poly.pow(2, limits).ok()?, limits)
            .ok()?;
        // `(2*c1*c2*s1*s2)^2 - 4*c1^2*c2^2*A*B = 4*c1^2*c2^2 * (s2^2*(s1^2 - A) + A*(s2^2 - B))`.
        let s2_sq_coeff = Poly::var("__ts2").pow(2, limits).ok()?.scale(&four_c12_sq);
        let a_coeff = p1.scale(&four_c12_sq);
        let cross_sq_diff = b.push_step(L0Rule::PolyIdentity {
            target: cross_sq_diff_p.to_expr(),
            base: Some(sq_concl),
            ideal_terms: vec![(s2_sq_coeff.to_expr(), s1_eq), (a_coeff.to_expr(), s2_eq)],
        });

        let two_c12 = b.push_step(L0Rule::ConstPos(
            BigRational::from_integer(2.into()) * &c1 * &c2,
        ));
        let prod12 = b.push_step(L0Rule::MulNonNeg(s1_nn, s2_nn));
        let cross_nn = b.push_step(L0Rule::MulNonNeg(two_c12, prod12));
        let cross_nn = b.push_step(L0Rule::PolyIdentity {
            target: cross_p.to_expr(),
            base: Some(cross_nn),
            ideal_terms: vec![],
        });
        let u_nn = b.push_step(L0Rule::Assume(u_assump_idx));
        let cross_ge_u = b.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: cross_nn,
            rhs_nonneg: u_nn,
            sq_diff: cross_sq_diff,
        });

        let lhs_p = Poly::var("__ts1")
            .scale(&c1)
            .add(&Poly::var("__ts2").scale(&c2), limits)
            .ok()?;
        let rhs_p = Poly::var("__ts3").scale(&c3);
        let sq_diff_p = lhs_p
            .pow(2, limits)
            .ok()?
            .sub(&rhs_p.pow(2, limits).ok()?, limits)
            .ok()?;
        let sq_diff = b.push_step(L0Rule::PolyIdentity {
            target: sq_diff_p.to_expr(),
            base: Some(cross_ge_u),
            ideal_terms: vec![
                (Expr::Num(c1_sq.clone()), s1_eq),
                (Expr::Num(c2_sq.clone()), s2_eq),
                (Expr::Num(-c3_sq.clone()), s3_eq),
            ],
        });
        let c1_s = b.push_step(L0Rule::ConstPos(c1.clone()));
        let c2_s = b.push_step(L0Rule::ConstPos(c2.clone()));
        let c3_s = b.push_step(L0Rule::ConstPos(c3.clone()));
        let t1_nn = b.push_step(L0Rule::MulNonNeg(c1_s, s1_nn));
        let t2_nn = b.push_step(L0Rule::MulNonNeg(c2_s, s2_nn));
        let lhs_nn = b.push_step(L0Rule::AddNonNeg(t1_nn, t2_nn));
        let lhs_nn = b.push_step(L0Rule::PolyIdentity {
            target: lhs_p.to_expr(),
            base: Some(lhs_nn),
            ideal_terms: vec![],
        });
        let rhs_nn = b.push_step(L0Rule::MulNonNeg(c3_s, s3_nn));
        let rhs_nn = b.push_step(L0Rule::PolyIdentity {
            target: rhs_p.to_expr(),
            base: Some(rhs_nn),
            ideal_terms: vec![],
        });
        let diff_s = b.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nn,
            rhs_nonneg: rhs_nn,
            sq_diff,
        });
        let concl = b.push_step(L0Rule::PolyIdentity {
            target: lhs_p.sub(&rhs_p, limits).ok()?.to_expr(),
            base: Some(diff_s),
            ideal_terms: vec![],
        });
        let cert = b.finish(concl);
        verify_proof(leaf_prob, &cert, limits).ok()?;
        Some(cert)
    })?;

    let root = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(verify::CaseSplitCert {
            split_expr: u_expr,
            nonneg_branch: Box::new(pos_branch),
            nonpos_branch: Box::new(neg_branch),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    if verify_proof(problem, &root, limits).is_ok() {
        return Some(root);
    }
    None
}

/// Pure-L0 Constraint-Factored Radicand Cauchy Envelope:
/// Under 3-var positive constraints `ab + bc + ca = 1` or `1/a + 1/b + 1/c = 1` (`ab + bc + ca = abc`):
/// - Rewrites `a^2 + 1 == (a+b)(a+c)` or `a + 1/a == (a+b)(a+c)/a` or `a + b*c == (a+b)(a+c)/a`
///   modulo the equality assumption,
/// - Applies exact 1-square Cauchy lower bounds `sqrt((a+b)(a+c)) >= a + sqrt(bc)` (or
///   `sqrt((a+b)(a+c)/a) >= sqrt(a) + sqrt(bc/a)`), and
/// - Proves the resulting reduced inequality in pure `sqrt(a), sqrt(b), sqrt(c)` via `sqrt_var_subst`.
pub fn prove_via_constraint_factored_sqrt_cauchy(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3
        || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
        || (!problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals())
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (
            strip_unit_mul(&problem.goal.lhs),
            strip_unit_mul(&problem.goal.rhs),
        ),
        RelOp::Le => (
            strip_unit_mul(&problem.goal.rhs),
            strip_unit_mul(&problem.goal.lhs),
        ),
        _ => return None,
    };

    let v0 = &problem.variables[0];
    let v1 = &problem.variables[1];
    let v2 = &problem.variables[2];
    let p0 = Poly::var(v0);
    let p1 = Poly::var(v1);
    let p2 = Poly::var(v2);
    let e2 = p0
        .mul(&p1, limits)
        .ok()?
        .add(&p1.mul(&p2, limits).ok()?, limits)
        .ok()?
        .add(&p2.mul(&p0, limits).ok()?, limits)
        .ok()?;
    let e3 = p0.mul(&p1, limits).ok()?.mul(&p2, limits).ok()?;
    let s1 = p0.add(&p1, limits).ok()?.add(&p2, limits).ok()?;
    let eq_e2_1 = e2.sub(&Poly::one(), limits).ok()?;
    let eq_e2_e3 = e2.sub(&e3, limits).ok()?;
    let eq_s1_1 = s1.sub(&Poly::one(), limits).ok()?;

    let mut eq_match: Option<(usize, bool, Poly)> = None; // (eq_idx, is_e2_eq_1, eq_poly)
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let Ok((nl, dl)) = Poly::rational_from_expr(&a.lhs, limits) else {
            continue;
        };
        let Ok((nr, dr)) = Poly::rational_from_expr(&a.rhs, limits) else {
            continue;
        };
        let Ok(ep) = nl
            .mul(&dr, limits)
            .and_then(|x| nr.mul(&dl, limits).and_then(|y| x.sub(&y, limits)))
        else {
            continue;
        };
        if ep == eq_e2_1 || ep == eq_e2_1.neg() {
            eq_match = Some((idx, true, ep));
            break;
        }
        if ep == eq_e2_e3 || ep == eq_e2_e3.neg() {
            eq_match = Some((idx, false, ep));
            break;
        }
        if ep == eq_s1_1 || ep == eq_s1_1.neg() {
            eq_match = Some((idx, false, ep));
            break;
        }
    }
    let (eq_idx, is_e2_eq_1, eq_poly) = eq_match?;

    // Collect 3 additive sqrt terms on `ge_side`.
    let mut ge_terms = Vec::new();
    fn split_add(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Add(a, b) => {
                split_add(a, out);
                split_add(b, out);
            }
            _ => out.push(e.clone()),
        }
    }
    split_add(ge_side, &mut ge_terms);
    if ge_terms.len() != 3 {
        return None;
    }

    let mut rads: Vec<Expr> = Vec::with_capacity(3);
    for t in &ge_terms {
        let (c, r) = match_pos_const_sqrt(t)?;
        if !c.is_one() || r.has_radicals() {
            return None;
        }
        rads.push(r);
    }

    let mut probe = CertBuilder::new(limits);
    probe.seed_assumptions(problem);
    for v in &problem.variables {
        probe.prove_pos(&Expr::Var(v.clone()))?;
    }

    // Match each of the 3 radicands against `(a+b)(a+c)/a` (div_by_var = true) or `(a+b)(a+c)` (div_by_var = false)
    // modulo `eq_poly == 0`.
    let vars = [v0, v1, v2];
    let ps = [&p0, &p1, &p2];
    let mut matched_mode: Option<(bool, [usize; 3])> = None; // (div_by_var, var_index_for_term_i)
    for div_by_var in [true, false] {
        let mut perm = [0usize; 3];
        let mut used = [false; 3];
        let mut ok = true;
        for (ti, r) in rads.iter().enumerate() {
            let Ok((rn, rd)) = Poly::rational_from_expr(r, limits) else {
                ok = false;
                break;
            };
            let mut found_vi = None;
            for vi in 0..3 {
                if used[vi] {
                    continue;
                }
                let vj = (vi + 1) % 3;
                let vk = (vi + 2) % 3;
                let fact_num = ps[vi]
                    .add(ps[vj], limits)
                    .ok()?
                    .mul(&ps[vi].add(ps[vk], limits).ok()?, limits)
                    .ok()?;
                let fact_den = if div_by_var {
                    ps[vi].clone()
                } else {
                    Poly::one()
                };
                // Check `rn * fact_den - rd * fact_num` is divisible by `eq_poly`.
                let gap = rn
                    .mul(&fact_den, limits)
                    .ok()?
                    .sub(&rd.mul(&fact_num, limits).ok()?, limits)
                    .ok()?;
                if gap.is_zero()
                    || crate::constraint_homog::exact_poly_div(&gap, &eq_poly, limits).is_some()
                {
                    found_vi = Some(vi);
                    break;
                }
            }
            if let Some(vi) = found_vi {
                used[vi] = true;
                perm[ti] = vi;
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            matched_mode = Some((div_by_var, perm));
            break;
        }
    }
    let (div_by_var, perm) = matched_mode?;
    let _ = is_e2_eq_1;

    // Build reduced lower-bound sum using ONLY `sqrt(v_0), sqrt(v_1), sqrt(v_2)` (no compound lifts!):
    // - if `div_by_var`: `sum_i (v_i + sqrt(v_j)*sqrt(v_k)) / sqrt(v_i)`
    // - if `!div_by_var`: `sum_i (v_i + sqrt(v_j)*sqrt(v_k))`
    let mut red_lhs: Option<Expr> = None;
    for &vi in &perm {
        let vj = (vi + 1) % 3;
        let vk = (vi + 2) % 3;
        let va = Expr::Var(vars[vi].clone());
        let sv_a = Expr::Call("sqrt".to_string(), vec![va.clone()]);
        let sv_b = Expr::Call("sqrt".to_string(), vec![Expr::Var(vars[vj].clone())]);
        let sv_c = Expr::Call("sqrt".to_string(), vec![Expr::Var(vars[vk].clone())]);
        let num = Expr::mk_add(va, Expr::mk_mul(sv_b, sv_c));
        let term = if div_by_var {
            Expr::mk_div(num, sv_a)
        } else {
            num
        };
        red_lhs = Some(match red_lhs {
            None => term,
            Some(prev) => Expr::mk_add(prev, term),
        });
    }
    let red_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: red_lhs?,
            op: RelOp::Ge,
            rhs: le_side.clone(),
        },
    };
    let red_cert = crate::subst::prove_via_sqrt_var_subst(&red_prob, strategy, config, limits)?;
    if red_cert.homogenization.is_some() {
        return None;
    }

    let wrap_leaf = |problem: &Problem, red_cert: &ProofCert| -> Option<ProofCert> {
        if red_cert.homogenization.is_some() || red_cert.case_split.is_some() {
            return None;
        }
        // Replay `red_cert` inside a `CertBuilder` for `problem`, adding the 3 exact Cauchy lower bounds!
        let mut b = CertBuilder::new(limits);
        b.seed_assumptions(problem);
        let mut g_bud = 8usize;
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
        };
        let eq_rel = problem.assumptions.get(eq_idx)?;
        if !crate::sos::guard_all_denominators_nested(&mut b, problem, &eq_rel.lhs, &mut gh, limits)
            || !crate::sos::guard_all_denominators_nested(
                &mut b,
                problem,
                &eq_rel.rhs,
                &mut gh,
                limits,
            )
        {
            return None;
        }
        let eq_step = b.push_step(L0Rule::Assume(eq_idx));

        // Import `red_cert`'s radical lifts & steps first.
        let mut lifted_red_lhs = red_prob.goal.lhs.clone();
        let mut lifted_red_rhs = red_prob.goal.rhs.clone();
        let mut lift_map: Vec<usize> = Vec::with_capacity(red_cert.radical_lifts.len());
        let mut red_step_remap: Vec<usize> = Vec::with_capacity(red_cert.steps.len());

        // Replay `red_cert.steps` sequentially, registering lifts on demand as their nonneg_step is reached.
        // Since all `red_cert.radical_lifts` reference steps in `red_cert`, import `red_cert` cleanly by
        // reserving lift indices after shifting steps? Wait: `RadicalLift.nonneg_step` points to a step
        // BEFORE `RadicalNonNeg(idx)` / `RadicalEq(idx)`. So we can pre-shift all lifts at the end
        // because `b.radical_lifts` currently has 0 entries — `idx` stays `idx`!
        let red_off = b.steps.len();
        for rl in &red_cert.radical_lifts {
            b.radical_lifts.push(verify::RadicalLift {
                var: rl.var.clone(),
                radicand: rl.radicand.clone(),
                nonneg_step: rl.nonneg_step + red_off,
                degree: rl.degree,
            });
            lifted_red_lhs = lifted_red_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
            lifted_red_rhs = lifted_red_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
            lift_map.push(b.radical_lifts.len() - 1);
        }
        for (de, s) in &red_cert.denom_guards {
            if !b.denom_guards.iter().any(|(e, _)| e == de) {
                b.denom_guards.push((de.clone(), s + red_off));
            }
        }
        for r in &red_cert.steps {
            let s = b.push_step(shift_rule(r, red_off));
            red_step_remap.push(s);
        }
        let red_concl = *red_step_remap.get(red_cert.conclusion)?;

        // Ensure `sqrt(v_0), sqrt(v_1), sqrt(v_2)` exist as lifts in `b.radical_lifts`.
        let mut sv_vars = Vec::with_capacity(3);
        let mut sv_pos = Vec::with_capacity(3);
        let mut sv_eq = Vec::with_capacity(3);
        for (vi, vname_orig) in vars.iter().enumerate() {
            let ve = Expr::Var((*vname_orig).clone());
            if let Some(lidx) = b
                .radical_lifts
                .iter()
                .position(|rl| rl.radicand == ve && rl.degree == 2)
            {
                sv_vars.push(b.radical_lifts[lidx].var.clone());
                sv_pos.push(b.push_step(L0Rule::RadicalNonNeg(lidx)));
                sv_eq.push(b.push_step(L0Rule::RadicalEq(lidx)));
            } else {
                let vpos = b.prove_pos(&ve)?;
                let lidx = b.radical_lifts.len();
                let vname = format!("__cfs{vi}");
                b.radical_lifts.push(verify::RadicalLift {
                    var: vname.clone(),
                    radicand: ve,
                    nonneg_step: vpos,
                    degree: 2,
                });
                sv_vars.push(vname);
                sv_pos.push(b.push_step(L0Rule::RadicalNonNeg(lidx)));
                sv_eq.push(b.push_step(L0Rule::RadicalEq(lidx)));
            }
        }

        // Lift the 3 original radicands `rads[ti]` as `__cfr{ti}` and certify each
        // `__cfr{ti} >= bound_ti`!
        let mut cf_vars = Vec::with_capacity(3);
        let mut gap_steps = Vec::with_capacity(3);
        let mut gap_polys = Vec::with_capacity(3);
        for ti in 0..3 {
            let vi = perm[ti];
            let vj = (vi + 1) % 3;
            let vk = (vi + 2) % 3;
            let r = &rads[ti];
            if !crate::sos::guard_all_denominators_nested(&mut b, problem, r, &mut gh, limits) {
                return None;
            }
            let (rn, rd) = Poly::rational_from_expr(r, limits).ok()?;
            let rn_pos = b.prove_pos(&rn.to_expr()).or_else(|| {
                b.resolve_sign_with(problem, &rn.to_expr(), proof::Sign::Positive, &mut gh)
            })?;
            let lidx = b.radical_lifts.len();
            let cname = format!("__cfr{ti}");
            b.radical_lifts.push(verify::RadicalLift {
                var: cname.clone(),
                radicand: r.clone(),
                nonneg_step: rn_pos,
                degree: 2,
            });
            let cr_pos = b.push_step(L0Rule::RadicalNonNeg(lidx));
            let cr_eq = b.push_step(L0Rule::RadicalEq(lidx)); // `rd * cr^2 - rn = 0`
            cf_vars.push(cname.clone());

            let sva = Poly::var(&sv_vars[vi]);
            let svb = Poly::var(&sv_vars[vj]);
            let svc = Poly::var(&sv_vars[vk]);
            let cr_p = Poly::var(&cname);

            // We certify `lhs_t >= rhs_t`:
            // - if `div_by_var`: `lhs_t = sva * cr`, `rhs_t = v_i + svb * svc` (then divide by `sva > 0`?
            //   Even better: keep cleared form `rd_prod * (cr - bound_expr)` via `sva`!)
            let sq_bc = b.push_step(L0Rule::SquareNonNeg(svb.sub(&svc, limits).ok()?.to_expr()));
            let va_pos = b.prove_pos(&Expr::Var(vars[vi].clone()))?;
            let rd_pos = b.prove_pos(&rd.to_expr())?;
            let a_sq = b.push_step(L0Rule::MulNonNeg(va_pos, sq_bc));
            let rd_a_sq = b.push_step(L0Rule::MulNonNeg(rd_pos, a_sq));

            let lhs_t = if div_by_var {
                sva.mul(&cr_p, limits).ok()?
            } else {
                cr_p.clone()
            };
            let rhs_t = ps[vi].add(&svb.mul(&svc, limits).ok()?, limits).ok()?;
            let lhs_t_pos = if div_by_var {
                b.push_step(L0Rule::MulPos(sv_pos[vi], cr_pos))
            } else {
                cr_pos
            };
            let bc_pos = b.push_step(L0Rule::MulPos(sv_pos[vj], sv_pos[vk]));
            let rhs_t_pos = b.push_step(L0Rule::AddNonNeg(va_pos, bc_pos));
            let lhs_t_nn = b.push_step(L0Rule::PolyIdentity {
                target: lhs_t.to_expr(),
                base: Some(lhs_t_pos),
                ideal_terms: vec![],
            });
            let rhs_t_nn = b.push_step(L0Rule::PolyIdentity {
                target: rhs_t.to_expr(),
                base: Some(rhs_t_pos),
                ideal_terms: vec![],
            });

            // Prove `rd * (lhs_t^2 - rhs_t^2) >= 0` from `rd * v_i * (svb - svc)^2 >= 0`:
            let fact_num = ps[vi]
                .add(ps[vj], limits)
                .ok()?
                .mul(&ps[vi].add(ps[vk], limits).ok()?, limits)
                .ok()?;
            let fact_den = if div_by_var {
                ps[vi].clone()
            } else {
                Poly::one()
            };
            let gap_eq = rn
                .mul(&fact_den, limits)
                .ok()?
                .sub(&rd.mul(&fact_num, limits).ok()?, limits)
                .ok()?;
            let mut ideal: Vec<(Expr, usize)> = Vec::new();
            // `rd * lhs_t^2 - rd * rhs_t^2 - rd * v_i * (svb - svc)^2`
            //   = `rd * (sva^2 - v_i) * cr^2` (if div_by_var)
            //   + `fact_den * (rd * cr^2 - rn)`
            //   + `(rn * fact_den - rd * fact_num)`  (divisible by `eq_poly`)
            //   - `rd * v_i * ((svb^2 - v_j) + (svc^2 - v_k))`
            //   - `rd * (v_j * (svc^2 - v_k) + (svb^2 - v_j) * svc^2)` -> wait: `(svb*svc)^2 - v_j*v_k = svb^2*(svc^2-v_k) + v_k*(svb^2-v_j)`!
            if div_by_var {
                let c_sva = rd.mul(&cr_p.pow(2, limits).ok()?, limits).ok()?;
                ideal.push((c_sva.to_expr(), sv_eq[vi]));
            }
            ideal.push((fact_den.to_expr(), cr_eq));
            if !gap_eq.is_zero() {
                let q = crate::constraint_homog::exact_poly_div(&gap_eq, &eq_poly, limits)?;
                ideal.push((q.to_expr(), eq_step));
            }
            // Adjust `-rd * (svb*svc)^2 + rd * v_j*v_k` and `-rd * v_i * (svb^2 + svc^2 - v_j - v_k)`:
            // Check: `rd * fact_num - rd * rhs_t^2 - rd * v_i * (svb - svc)^2`
            //   `= rd * (v_i^2 + v_i*v_j + v_i*v_k + v_j*v_k) - rd*(v_i^2 + 2*v_i*svb*svc + svb^2*svc^2) - rd*v_i*(svb^2 - 2*svb*svc + svc^2)`
            //   `= rd * (v_i*(v_j - svb^2) + v_i*(v_k - svc^2) + v_j*v_k - svb^2*svc^2)`
            //   `= -rd*(v_i + v_k)*(svb^2 - v_j) - rd*(v_i + svb^2)*(svc^2 - v_k)`!
            let c_svb = rd
                .mul(&ps[vi].add(ps[vk], limits).ok()?, limits)
                .ok()?
                .neg();
            let c_svc = rd
                .mul(&ps[vi].add(&svb.pow(2, limits).ok()?, limits).ok()?, limits)
                .ok()?
                .neg();
            ideal.push((c_svb.to_expr(), sv_eq[vj]));
            ideal.push((c_svc.to_expr(), sv_eq[vk]));

            let sq_diff_p = lhs_t
                .pow(2, limits)
                .ok()?
                .sub(&rhs_t.pow(2, limits).ok()?, limits)
                .ok()?;
            let scaled_sq_diff = b.push_step(L0Rule::PolyIdentity {
                target: rd.mul(&sq_diff_p, limits).ok()?.to_expr(),
                base: Some(rd_a_sq),
                ideal_terms: ideal,
            });
            let sq_diff = b.push_step(L0Rule::DivPosFactor {
                product_step: scaled_sq_diff,
                pos_factor_step: rd_pos,
                quotient: sq_diff_p.to_expr(),
            });
            let bound_s = b.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: lhs_t_nn,
                rhs_nonneg: rhs_t_nn,
                sq_diff,
            });
            gap_steps.push(bound_s);
            gap_polys.push(lhs_t.sub(&rhs_t, limits).ok()?);
        }

        // Now combine the 3 gap steps with `red_concl`!
        // In `div_by_var` mode, `gap_steps[ti]` proves `sva * cr_ti - (v_i + svb*svc) >= 0`, so multiply
        // by `svb * svc` to get common denominator `sv0 * sv1 * sv2`:
        //   `sv0*sv1*sv2 * (cr_0 + cr_1 + cr_2 - sum_i (sv_i + sv_j*sv_k/sv_i)) >= 0`!
        let mut sum_gap_step: Option<usize> = None;
        for ti in 0..3 {
            let vi = perm[ti];
            let vj = (vi + 1) % 3;
            let vk = (vi + 2) % 3;
            let term_s = if div_by_var {
                let mul_jk = b.push_step(L0Rule::MulPos(sv_pos[vj], sv_pos[vk]));
                b.push_step(L0Rule::MulNonNeg(mul_jk, gap_steps[ti]))
            } else {
                gap_steps[ti]
            };
            sum_gap_step = Some(match sum_gap_step {
                None => term_s,
                Some(prev) => b.push_step(L0Rule::AddNonNeg(prev, term_s)),
            });
        }
        let sum_gap_step = sum_gap_step?;

        // Compute lifted original goal polynomial and lifted reduced goal polynomial.
        let mut lifted_orig_lhs = problem.goal.lhs.clone();
        let mut lifted_orig_rhs = problem.goal.rhs.clone();
        for rl in &b.radical_lifts {
            lifted_orig_lhs = lifted_orig_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
            lifted_orig_rhs = lifted_orig_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        }
        if lifted_orig_lhs.has_radicals() || lifted_orig_rhs.has_radicals() {
            return None;
        }
        if !crate::sos::guard_all_denominators_nested(
            &mut b,
            problem,
            &lifted_orig_lhs,
            &mut gh,
            limits,
        ) || !crate::sos::guard_all_denominators_nested(
            &mut b,
            problem,
            &lifted_orig_rhs,
            &mut gh,
            limits,
        ) {
            return None;
        }
        let (o_nl, o_dl) = Poly::rational_from_expr(&lifted_orig_lhs, limits).ok()?;
        let (o_nr, o_dr) = Poly::rational_from_expr(&lifted_orig_rhs, limits).ok()?;
        let o_raw = o_nl
            .mul(&o_dr, limits)
            .ok()?
            .sub(&o_nr.mul(&o_dl, limits).ok()?, limits)
            .ok()?;
        let orig_target = match problem.goal.op {
            RelOp::Ge => o_raw,
            RelOp::Le => o_raw.neg(),
            _ => return None,
        };
        let o_den = o_dl.mul(&o_dr, limits).ok()?;

        let (r_nl, r_dl) = Poly::rational_from_expr(&lifted_red_lhs, limits).ok()?;
        let (r_nr, r_dr) = Poly::rational_from_expr(&lifted_red_rhs, limits).ok()?;
        let red_target = r_nl
            .mul(&r_dr, limits)
            .ok()?
            .sub(&r_nr.mul(&r_dl, limits).ok()?, limits)
            .ok()?;
        let r_den = r_dl.mul(&r_dr, limits).ok()?;

        let sv012_pos = {
            let p01 = b.push_step(L0Rule::MulPos(sv_pos[0], sv_pos[1]));
            b.push_step(L0Rule::MulPos(p01, sv_pos[2]))
        };
        let sv012_p = Poly::var(&sv_vars[0])
            .mul(&Poly::var(&sv_vars[1]), limits)
            .ok()?
            .mul(&Poly::var(&sv_vars[2]), limits)
            .ok()?;
        let o_den_pos = b.prove_pos(&o_den.to_expr())?;
        let r_den_pos = b.prove_pos(&r_den.to_expr())?;

        // Combine: `o_den * sv012 * red_target + r_den * o_den * sum_gap >= 0` (if `div_by_var`)
        //   and divide by `r_den * sv012 > 0`!
        let scaled_red = if div_by_var {
            let m1 = b.push_step(L0Rule::MulPos(o_den_pos, sv012_pos));
            b.push_step(L0Rule::MulNonNeg(m1, red_concl))
        } else {
            b.push_step(L0Rule::MulNonNeg(o_den_pos, red_concl))
        };
        let scaled_gap = {
            let m1 = b.push_step(L0Rule::MulPos(r_den_pos, o_den_pos));
            b.push_step(L0Rule::MulNonNeg(m1, sum_gap_step))
        };
        let combined = b.push_step(L0Rule::AddNonNeg(scaled_red, scaled_gap));

        let div_p = if div_by_var {
            r_den.mul(&sv012_p, limits).ok()?
        } else {
            r_den.clone()
        };
        let div_pos = if div_by_var {
            b.push_step(L0Rule::MulPos(r_den_pos, sv012_pos))
        } else {
            r_den_pos
        };

        // Reduce any difference between `div_p * orig_target` and `combined` modulo `sv_eq` & `red_cert` lifts!
        let mut sum_gap_poly = Poly::zero();
        for ti in 0..3 {
            let vi = perm[ti];
            let vj = (vi + 1) % 3;
            let vk = (vi + 2) % 3;
            let tp = if div_by_var {
                Poly::var(&sv_vars[vj])
                    .mul(&Poly::var(&sv_vars[vk]), limits)
                    .ok()?
                    .mul(&gap_polys[ti], limits)
                    .ok()?
            } else {
                gap_polys[ti].clone()
            };
            sum_gap_poly = sum_gap_poly.add(&tp, limits).ok()?;
        }
        let have_p = if div_by_var {
            o_den
                .mul(&sv012_p, limits)
                .ok()?
                .mul(&red_target, limits)
                .ok()?
                .add(
                    &r_den
                        .mul(&o_den, limits)
                        .ok()?
                        .mul(&sum_gap_poly, limits)
                        .ok()?,
                    limits,
                )
                .ok()?
        } else {
            o_den
                .mul(&red_target, limits)
                .ok()?
                .add(
                    &r_den
                        .mul(&o_den, limits)
                        .ok()?
                        .mul(&sum_gap_poly, limits)
                        .ok()?,
                    limits,
                )
                .ok()?
        };
        let wanted_p = div_p.mul(&orig_target, limits).ok()?;
        let mut rem = wanted_p.sub(&have_p, limits).ok()?;
        let mut final_ideal: Vec<(Expr, usize)> = Vec::new();
        // Eliminate any compound `__srm*` or `v_i` via `red_cert`'s `DivPosFactor` equalities and `sv_eq`.
        for (si, step) in b.steps.iter().enumerate() {
            if let L0Rule::DivPosFactor { quotient, .. } = step
                && let Ok(qp) = Poly::from_expr(quotient, limits)
                && !rem.is_zero()
                && let Some(q) = crate::constraint_homog::exact_poly_div(&rem, &qp, limits)
            {
                final_ideal.push((q.to_expr(), si));
                rem = Poly::zero();
                break;
            }
        }
        if !rem.is_zero() {
            // Try reducing `rem` modulo `sv_eq` (`sv_i^2 - v_i = 0`).
            for vi in 0..3 {
                let eqp = Poly::var(&sv_vars[vi])
                    .pow(2, limits)
                    .ok()?
                    .sub(ps[vi], limits)
                    .ok()?;
                if let Some(q) = crate::constraint_homog::exact_poly_div(&rem, &eqp, limits) {
                    final_ideal.push((q.to_expr(), sv_eq[vi]));
                    rem = Poly::zero();
                    break;
                }
            }
        }
        if !rem.is_zero() {
            return None;
        }
        let aligned = b.push_step(L0Rule::PolyIdentity {
            target: wanted_p.to_expr(),
            base: Some(combined),
            ideal_terms: final_ideal,
        });
        let concl = b.push_step(L0Rule::DivPosFactor {
            product_step: aligned,
            pos_factor_step: div_pos,
            quotient: orig_target.to_expr(),
        });
        let cert = b.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    };
    let full = if red_cert.case_split.is_none() {
        wrap_leaf(problem, &red_cert)?
    } else {
        lift_case_split_cert(problem, &red_cert, limits, &wrap_leaf)?
    };
    if verify_proof(problem, &full, limits).is_ok() {
        return Some(full);
    }
    None
}

/// Pure-L0 Constant-Alpha AM-GM Radical Linearization:
/// For upper-bound radical sums `sum_{i=0}^{k-1} c_i * sqrt(R_i) <= RHS` (or `<`), where each
/// `c_i` is a positive rational or `q * sqrt(m)` (absorbing `m` into `R_i_eff = m * R_i`),
/// applies exact 1-square AM-GM `sqrt(R_i_eff) <= (alpha^2 + R_i_eff) / (2 * alpha)` for
/// candidate positive rationals `alpha` (including the symmetric-point exact square root) and
/// proves the resulting 100% radical-free rational inequality!
/// Also handles `sqrt(P_i^2 + Q_i^2) < P_i + Q_i` on positive `(P_i, Q_i)` (e.g. `ineqmath_ext_2247`).
pub fn prove_via_amgm_sqrt_linearize(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) || (!problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals())
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
        || problem.variables.len() > 6
    {
        return None;
    }
    let (le_side, ge_side, is_strict) = match problem.goal.op {
        RelOp::Le => (&problem.goal.lhs, &problem.goal.rhs, false),
        RelOp::Lt => (&problem.goal.lhs, &problem.goal.rhs, true),
        RelOp::Ge => (&problem.goal.rhs, &problem.goal.lhs, false),
        RelOp::Gt => (&problem.goal.rhs, &problem.goal.lhs, true),
        _ => return None,
    };
    if ge_side.has_radicals() {
        return None;
    }

    // Parse an additive term of the form `q * sqrt(m) * sqrt(R)` or `q * sqrt(R)` (`q > 0`, rational `m > 0`).
    fn parse_sqrt_term(e: &Expr) -> Option<(BigRational, BigRational, Expr)> {
        if let Some((q, r)) = match_pos_const_sqrt(e)
            && !r.has_radicals()
        {
            return Some((q, BigRational::one(), r));
        }
        if let Expr::Mul(a, b) = e {
            if let Ok(q) = a.eval_rational(&BTreeMap::new())
                && q.is_positive()
                && let Some((q2, m, r)) = parse_sqrt_term(b)
            {
                return Some((q * q2, m, r));
            }
            if let Ok(q) = b.eval_rational(&BTreeMap::new())
                && q.is_positive()
                && let Some((q2, m, r)) = parse_sqrt_term(a)
            {
                return Some((q * q2, m, r));
            }
            if let Some((q1, r1)) = match_pos_const_sqrt(a)
                && let Some((q2, r2)) = match_pos_const_sqrt(b)
            {
                if let Ok(m) = r1.eval_rational(&BTreeMap::new())
                    && m.is_positive()
                    && !r2.has_radicals()
                {
                    return Some((q1 * q2, m, r2));
                }
                if let Ok(m) = r2.eval_rational(&BTreeMap::new())
                    && m.is_positive()
                    && !r1.has_radicals()
                {
                    return Some((q1 * q2, m, r1));
                }
            }
        }
        None
    }

    // Split `le_side` into additive terms, distributing any outer positive constant or `q * sqrt(m)`.
    let mut raw_terms: Vec<(BigRational, BigRational, Expr)> = Vec::new();
    fn collect_terms(
        e: &Expr,
        q_scale: BigRational,
        m_scale: BigRational,
        out: &mut Vec<(BigRational, BigRational, Expr)>,
    ) -> bool {
        match e {
            Expr::Add(a, b) => {
                collect_terms(a, q_scale.clone(), m_scale.clone(), out)
                    && collect_terms(b, q_scale, m_scale, out)
            }
            Expr::Mul(a, b) => {
                if let Ok(c) = a.eval_rational(&BTreeMap::new())
                    && c.is_positive()
                {
                    return collect_terms(b, q_scale * c, m_scale, out);
                }
                if let Ok(c) = b.eval_rational(&BTreeMap::new())
                    && c.is_positive()
                {
                    return collect_terms(a, q_scale * c, m_scale, out);
                }
                if let Some((qc, rc)) = match_pos_const_sqrt(a)
                    && let Ok(mc) = rc.eval_rational(&BTreeMap::new())
                    && mc.is_positive()
                {
                    return collect_terms(b, q_scale * qc, m_scale * mc, out);
                }
                if let Some((qc, rc)) = match_pos_const_sqrt(b)
                    && let Ok(mc) = rc.eval_rational(&BTreeMap::new())
                    && mc.is_positive()
                {
                    return collect_terms(a, q_scale * qc, m_scale * mc, out);
                }
                if let Some((q, m, r)) = parse_sqrt_term(e) {
                    out.push((q_scale * q, m_scale * m, r));
                    return true;
                }
                false
            }
            _ => {
                if let Some((q, m, r)) = parse_sqrt_term(e) {
                    out.push((q_scale * q, m_scale * m, r));
                    true
                } else {
                    false
                }
            }
        }
    }
    if !collect_terms(
        le_side,
        BigRational::one(),
        BigRational::one(),
        &mut raw_terms,
    ) || !(2..=6).contains(&raw_terms.len())
    {
        return None;
    }

    // Strategy A: `sqrt(P_i^2 + Q_i^2) < P_i + Q_i` (when `P_i > 0, Q_i > 0`, e.g. `ineqmath_ext_2247`).
    if raw_terms.iter().all(|(q, m, _)| q.is_one() && m.is_one()) {
        let mut pq_pairs: Vec<(Expr, Expr)> = Vec::new();
        for (_, _, r) in &raw_terms {
            if let Expr::Add(a, b) = r
                && let (Expr::Pow(pa, ea), Expr::Pow(pb, eb)) = (a.as_ref(), b.as_ref())
                && **ea == Expr::int(2)
                && **eb == Expr::int(2)
            {
                pq_pairs.push(((**pa).clone(), (**pb).clone()));
            } else {
                pq_pairs.clear();
                break;
            }
        }
        if pq_pairs.len() == raw_terms.len() {
            let mut sum_pq: Option<Expr> = None;
            for (p, q) in &pq_pairs {
                let s = Expr::mk_add(p.clone(), q.clone());
                sum_pq = Some(match sum_pq {
                    None => s,
                    Some(prev) => Expr::mk_add(prev, s),
                });
            }
            if let Some(spq) = sum_pq {
                let red_prob = Problem {
                    variables: problem.variables.clone(),
                    assumptions: problem.assumptions.clone(),
                    goal: Relation {
                        lhs: ge_side.clone(),
                        op: RelOp::Ge,
                        rhs: spq.clone(),
                    },
                };
                if let Some(red_cert) = crate::sos::prove_inequality_sos_no_homog(
                    &red_prob,
                    1,
                    2,
                    problem.variables.len(),
                    limits,
                ) && red_cert.homogenization.is_none()
                    && red_cert.case_split.is_none()
                    && red_cert.radical_lifts.is_empty()
                {
                    let mut b = CertBuilder::new(limits);
                    b.seed_assumptions(problem);
                    let mut g_bud = 12usize;
                    let mut gh = |ob: &proof::DomainObligation| {
                        crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
                    };
                    let mut acc: Option<usize> = None;
                    let mut ok = true;
                    for (ti, ((_, _, r), (pe, qe))) in
                        raw_terms.iter().zip(pq_pairs.iter()).enumerate()
                    {
                        let Some(p_pos) =
                            b.resolve_sign_with(problem, pe, proof::Sign::Positive, &mut gh)
                        else {
                            ok = false;
                            break;
                        };
                        let Some(q_pos) =
                            b.resolve_sign_with(problem, qe, proof::Sign::Positive, &mut gh)
                        else {
                            ok = false;
                            break;
                        };
                        let Some(r_pos) =
                            b.resolve_sign_with(problem, r, proof::Sign::Positive, &mut gh)
                        else {
                            ok = false;
                            break;
                        };
                        let lidx = b.radical_lifts.len();
                        let rv = format!("__apq{ti}");
                        b.radical_lifts.push(verify::RadicalLift {
                            var: rv.clone(),
                            radicand: r.clone(),
                            nonneg_step: r_pos,
                            degree: 2,
                        });
                        let r_nn = b.push_step(L0Rule::RadicalNonNeg(lidx));
                        let r_eq = b.push_step(L0Rule::RadicalEq(lidx));
                        let pq_pos = b.push_step(L0Rule::MulPos(p_pos, q_pos));
                        let two_c =
                            b.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
                        let two_pq = b.push_step(L0Rule::MulPos(two_c, pq_pos));
                        let pq_sum_pos = b.push_step(L0Rule::AddNonNeg(p_pos, q_pos));
                        let Ok(pp) = Poly::from_expr(pe, limits) else {
                            ok = false;
                            break;
                        };
                        let Ok(qp) = Poly::from_expr(qe, limits) else {
                            ok = false;
                            break;
                        };
                        let Ok(sum_p) = pp.add(&qp, limits) else {
                            ok = false;
                            break;
                        };
                        let pq_sum_nn = b.push_step(L0Rule::PolyIdentity {
                            target: sum_p.to_expr(),
                            base: Some(pq_sum_pos),
                            ideal_terms: vec![],
                        });
                        let Ok(sq_diff_p) = sum_p.pow(2, limits).and_then(|s2| {
                            Poly::var(&rv)
                                .pow(2, limits)
                                .and_then(|r2| s2.sub(&r2, limits))
                        }) else {
                            ok = false;
                            break;
                        };
                        let sq_diff = b.push_step(L0Rule::PolyIdentity {
                            target: sq_diff_p.to_expr(),
                            base: Some(two_pq),
                            ideal_terms: vec![(Expr::int(-1), r_eq)],
                        });
                        let term_gt = b.push_step(L0Rule::NonNegSquareDiff {
                            lhs_nonneg: pq_sum_nn,
                            rhs_nonneg: r_nn,
                            sq_diff,
                        });
                        acc = Some(match acc {
                            None => term_gt,
                            Some(prev) => b.push_step(L0Rule::AddNonNeg(prev, term_gt)),
                        });
                    }
                    if ok && let Some(gap_s) = acc {
                        let off = b.steps.len();
                        for r in &red_cert.steps {
                            b.push_step(shift_rule(r, off));
                        }
                        let comb = b.push_step(L0Rule::AddNonNeg(gap_s, red_cert.conclusion + off));
                        let mut lifted_lhs = problem.goal.lhs.clone();
                        let mut lifted_rhs = problem.goal.rhs.clone();
                        for rl in &b.radical_lifts {
                            lifted_lhs =
                                lifted_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
                            lifted_rhs =
                                lifted_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
                        }
                        if !lifted_lhs.has_radicals()
                            && !lifted_rhs.has_radicals()
                            && let (Ok(pl), Ok(pr)) = (
                                Poly::from_expr(&lifted_lhs, limits),
                                Poly::from_expr(&lifted_rhs, limits),
                            )
                        {
                            let raw = match problem.goal.op {
                                RelOp::Le | RelOp::Lt => pr.sub(&pl, limits).ok(),
                                _ => pl.sub(&pr, limits).ok(),
                            };
                            if let Some(tp) = raw {
                                let concl = b.push_step(L0Rule::PolyIdentity {
                                    target: tp.to_expr(),
                                    base: Some(comb),
                                    ideal_terms: vec![],
                                });
                                let cert = b.finish(concl);
                                if verify_proof(problem, &cert, limits).is_ok() {
                                    return Some(cert);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Strategy B: Constant-alpha AM-GM `q * sqrt(m) * sqrt(R) <= q * (alpha^2 + m * R) / (2 * alpha)`
    // (certified by `(alpha - sqrt(m)*sqrt(R))^2 >= 0`!).
    let mut alphas: Vec<BigRational> = Vec::new();
    // Estimate symmetric-point `sqrt(m * R(c,...,c))` for common `c in {1, 1/3, 1/2, 2}`.
    for c_num in [1i64, 2] {
        for c_den in [1i64, 2, 3] {
            let cv = BigRational::new(c_num.into(), c_den.into());
            let env: BTreeMap<String, BigRational> = problem
                .variables
                .iter()
                .map(|v| (v.clone(), cv.clone()))
                .collect();
            if let Ok(val) = raw_terms[0].2.eval_rational(&env) {
                let prod = &raw_terms[0].1 * val;
                if prod.is_positive() {
                    let ns = prod.numer().sqrt();
                    let ds = prod.denom().sqrt();
                    if &ns * &ns == *prod.numer() && &ds * &ds == *prod.denom() {
                        let a = BigRational::new(ns, ds);
                        if !alphas.contains(&a) {
                            alphas.push(a);
                        }
                    }
                }
            }
        }
    }
    for (n, d) in [(1, 1), (2, 1), (1, 2), (3, 2), (3, 1)] {
        let a = BigRational::new(n.into(), d.into());
        if !alphas.contains(&a) {
            alphas.push(a);
        }
    }

    for alpha in alphas {
        let two_alpha = BigRational::from_integer(2.into()) * &alpha;
        let alpha_sq = &alpha * &alpha;
        let mut upper_sum: Option<Expr> = None;
        for (q, m, r) in &raw_terms {
            // `q * (alpha^2 + m * R) / (2 * alpha)`
            let num = Expr::mk_add(
                Expr::Num(alpha_sq.clone()),
                Expr::mk_mul(Expr::Num(m.clone()), r.clone()),
            );
            let term = Expr::mk_mul(Expr::Num(q / &two_alpha), num);
            upper_sum = Some(match upper_sum {
                None => term,
                Some(prev) => Expr::mk_add(prev, term),
            });
        }
        let Some(usum) = upper_sum else {
            continue;
        };
        let red_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: ge_side.clone(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: usum.clone(),
            },
        };
        let red_cert_opt = {
            let _g =
                crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(700));
            crate::sos::prove_inequality_sos_no_homog(
                &red_prob,
                config.max_multiplier_degree,
                config.max_sos_degree,
                problem.variables.len().max(4),
                limits,
            )
            .or_else(|| match strategy.solve(&red_prob, config) {
                SolveOutcome::Proved(c) => Some(c),
                _ => None,
            })
        };
        let Some(red_cert) = red_cert_opt else {
            continue;
        };
        if red_cert.homogenization.is_some()
            || red_cert.case_split.is_some()
            || !red_cert.radical_lifts.is_empty()
        {
            continue;
        }

        // Assemble pure-L0 proof combining `red_cert` + `sum_i (q_i/(2*alpha)) * (alpha - sqrt(m_i)*sqrt(R_i))^2 >= 0`!
        let mut b = CertBuilder::new(limits);
        b.seed_assumptions(problem);
        let mut g_bud = 12usize;
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut g_bud, limits)
        };
        let off = b.steps.len();
        for (de, s) in &red_cert.denom_guards {
            if !b.denom_guards.iter().any(|(e, _)| e == de) {
                b.denom_guards.push((de.clone(), s + off));
            }
        }
        for r in &red_cert.steps {
            b.push_step(shift_rule(r, off));
        }
        let red_concl = red_cert.conclusion + off;

        // Lift distinct constant `sqrt(m)` and radicands `sqrt(R_i)`.
        let mut const_lifts: Vec<(BigRational, String, usize)> = Vec::new();
        let mut rad_lifts: Vec<(Expr, String, usize, Poly)> = Vec::new();
        let mut term_steps: Vec<(usize, Poly, Poly)> = Vec::new(); // (step, gap_num_poly, r_den_poly)
        let mut ok = true;
        for (ti, (q, m, r)) in raw_terms.iter().enumerate() {
            let m_var_opt = if m.is_one() {
                None
            } else if let Some((_, mv, meq)) = const_lifts.iter().find(|(cm, _, _)| cm == m) {
                Some((mv.clone(), *meq))
            } else {
                let m_pos = b.push_step(L0Rule::ConstPos(m.clone()));
                let lidx = b.radical_lifts.len();
                let mv = format!("__amc{}", const_lifts.len());
                b.radical_lifts.push(verify::RadicalLift {
                    var: mv.clone(),
                    radicand: Expr::Num(m.clone()),
                    nonneg_step: m_pos,
                    degree: 2,
                });
                let meq = b.push_step(L0Rule::RadicalEq(lidx));
                const_lifts.push((m.clone(), mv.clone(), meq));
                Some((mv, meq))
            };
            if !crate::sos::guard_all_denominators_nested(&mut b, problem, r, &mut gh, limits) {
                ok = false;
                break;
            }
            let Ok((rn, rd)) = Poly::rational_from_expr(r, limits) else {
                ok = false;
                break;
            };
            let (rv, req) =
                if let Some((_, rv, req, _)) = rad_lifts.iter().find(|(re, _, _, _)| re == r) {
                    (rv.clone(), *req)
                } else {
                    let Some(rn_nn) = b
                        .resolve_sign_with(problem, &rn.to_expr(), proof::Sign::Positive, &mut gh)
                        .or_else(|| {
                            b.resolve_sign_with(
                                problem,
                                &rn.to_expr(),
                                proof::Sign::Nonnegative,
                                &mut gh,
                            )
                        })
                    else {
                        ok = false;
                        break;
                    };
                    let lidx = b.radical_lifts.len();
                    let rv = format!("__amr{ti}");
                    b.radical_lifts.push(verify::RadicalLift {
                        var: rv.clone(),
                        radicand: r.clone(),
                        nonneg_step: rn_nn,
                        degree: 2,
                    });
                    let req = b.push_step(L0Rule::RadicalEq(lidx)); // `rd * rv^2 - rn = 0`
                    rad_lifts.push((r.clone(), rv.clone(), req, rd.clone()));
                    (rv, req)
                };
            let Some(rd_pos) = b.prove_pos(&rd.to_expr()).or_else(|| {
                b.resolve_sign_with(problem, &rd.to_expr(), proof::Sign::Positive, &mut gh)
            }) else {
                ok = false;
                break;
            };

            let prod_rad = match &m_var_opt {
                None => Poly::var(&rv),
                Some((mv, _)) => match Poly::var(mv).mul(&Poly::var(&rv), limits) {
                    Ok(p) => p,
                    Err(_) => {
                        ok = false;
                        break;
                    }
                },
            };
            let Ok(diff_p) = Poly::constant(alpha.clone()).sub(&prod_rad, limits) else {
                ok = false;
                break;
            };
            let sq_s = b.push_step(L0Rule::SquareNonNeg(diff_p.to_expr()));
            let rd_sq = b.push_step(L0Rule::MulNonNeg(rd_pos, sq_s));
            let coeff = q / &two_alpha;
            let c_pos = b.push_step(L0Rule::ConstPos(coeff.clone()));
            let scaled = b.push_step(L0Rule::MulNonNeg(c_pos, rd_sq));

            // Rewrite `coeff * rd * (alpha - prod_rad)^2` modulo `rd * rv^2 - rn = 0` (and `mv^2 - m = 0`):
            // `rd * (alpha - mv*rv)^2 = rd*alpha^2 - 2*alpha*rd*mv*rv + rd*mv^2*rv^2`
            //   `= rd*alpha^2 + m*rn - 2*alpha*rd*mv*rv + m*(rd*rv^2 - rn) + rd*rv^2*(mv^2 - m)`.
            let mut ideal: Vec<(Expr, usize)> = vec![(Expr::Num(-(&coeff * m)), req)];
            if let Some((_, meq)) = &m_var_opt {
                let Ok(rv2) = Poly::var(&rv).pow(2, limits) else {
                    ok = false;
                    break;
                };
                let Ok(c_meq) = rd.mul(&rv2, limits) else {
                    ok = false;
                    break;
                };
                ideal.push((c_meq.scale(&(-&coeff)).to_expr(), *meq));
            }
            let Ok(gap_num) = rd
                .scale(&(&coeff * &alpha_sq))
                .add(&rn.scale(&(&coeff * m)), limits)
                .and_then(|p| p.sub(&rd.mul(&prod_rad, limits)?.scale(q), limits))
            else {
                ok = false;
                break;
            };
            let gap_s = b.push_step(L0Rule::PolyIdentity {
                target: gap_num.to_expr(),
                base: Some(scaled),
                ideal_terms: ideal,
            });
            term_steps.push((gap_s, gap_num, rd));
        }
        if !ok {
            continue;
        }

        // Guard lifted original goal and assemble common-denominator sum with `red_concl`.
        let mut lifted_orig_lhs = problem.goal.lhs.clone();
        let mut lifted_orig_rhs = problem.goal.rhs.clone();
        for rl in &b.radical_lifts {
            lifted_orig_lhs = lifted_orig_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
            lifted_orig_rhs = lifted_orig_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        }
        if lifted_orig_lhs.has_radicals() || lifted_orig_rhs.has_radicals() {
            continue;
        }
        if !crate::sos::guard_all_denominators_nested(
            &mut b,
            problem,
            &lifted_orig_lhs,
            &mut gh,
            limits,
        ) || !crate::sos::guard_all_denominators_nested(
            &mut b,
            problem,
            &lifted_orig_rhs,
            &mut gh,
            limits,
        ) {
            continue;
        }
        let Ok((o_nl, o_dl)) = Poly::rational_from_expr(&lifted_orig_lhs, limits) else {
            continue;
        };
        let Ok((o_nr, o_dr)) = Poly::rational_from_expr(&lifted_orig_rhs, limits) else {
            continue;
        };
        let Ok(o_raw) = o_nl
            .mul(&o_dr, limits)
            .and_then(|x| o_nr.mul(&o_dl, limits).and_then(|y| x.sub(&y, limits)))
        else {
            continue;
        };
        let orig_target = match problem.goal.op {
            RelOp::Ge | RelOp::Gt => o_raw,
            RelOp::Le | RelOp::Lt => o_raw.neg(),
            _ => continue,
        };
        let Ok(o_den) = o_dl.mul(&o_dr, limits) else {
            continue;
        };
        let Ok((r_nl, r_dl)) = Poly::rational_from_expr(ge_side, limits) else {
            continue;
        };
        let Ok((r_nr, r_dr)) = Poly::rational_from_expr(&usum, limits) else {
            continue;
        };
        let Ok(r_den) = r_dl.mul(&r_dr, limits) else {
            continue;
        };
        let _ = (r_nl, r_nr);

        // Compute `prod_rd = prod_i rd_i` and sum `term_steps` over common denominator `prod_rd`.
        let mut rd_pos_steps = Vec::with_capacity(term_steps.len());
        let mut rd_ok = true;
        for (_, _, rd) in &term_steps {
            let Some(p) = b.prove_pos(&rd.to_expr()).or_else(|| {
                b.resolve_sign_with(problem, &rd.to_expr(), proof::Sign::Positive, &mut gh)
            }) else {
                rd_ok = false;
                break;
            };
            rd_pos_steps.push(p);
        }
        if !rd_ok {
            continue;
        }
        let mut sum_gap: Option<usize> = None;
        for (i, (step_i, _, _)) in term_steps.iter().enumerate() {
            let mut s = *step_i;
            for (j, &rpj) in rd_pos_steps.iter().enumerate() {
                if j != i {
                    s = b.push_step(L0Rule::MulNonNeg(rpj, s));
                }
            }
            sum_gap = Some(match sum_gap {
                None => s,
                Some(prev) => b.push_step(L0Rule::AddNonNeg(prev, s)),
            });
        }
        let Some(sum_gap_s) = sum_gap else {
            continue;
        };
        let mut prod_rd_pos = rd_pos_steps[0];
        let mut prod_rd_poly = term_steps[0].2.clone();
        for i in 1..term_steps.len() {
            prod_rd_pos = b.push_step(L0Rule::MulPos(prod_rd_pos, rd_pos_steps[i]));
            let Ok(np) = prod_rd_poly.mul(&term_steps[i].2, limits) else {
                rd_ok = false;
                break;
            };
            prod_rd_poly = np;
        }
        if !rd_ok {
            continue;
        }
        let Some(o_den_pos) = b.prove_pos(&o_den.to_expr()).or_else(|| {
            b.resolve_sign_with(problem, &o_den.to_expr(), proof::Sign::Positive, &mut gh)
        }) else {
            continue;
        };
        let Some(r_den_pos) = b.prove_pos(&r_den.to_expr()).or_else(|| {
            b.resolve_sign_with(problem, &r_den.to_expr(), proof::Sign::Positive, &mut gh)
        }) else {
            continue;
        };
        // `o_den * prod_rd * red_concl + o_den * r_den * sum_gap == r_den * prod_rd * orig_target`!
        let m_red_fac = b.push_step(L0Rule::MulPos(o_den_pos, prod_rd_pos));
        let scaled_red = if is_strict {
            b.push_step(L0Rule::MulPos(m_red_fac, red_concl))
        } else {
            b.push_step(L0Rule::MulNonNeg(m_red_fac, red_concl))
        };
        let m_gap_fac = b.push_step(L0Rule::MulPos(o_den_pos, r_den_pos));
        let scaled_gap = b.push_step(L0Rule::MulNonNeg(m_gap_fac, sum_gap_s));
        let combined = b.push_step(L0Rule::AddNonNeg(scaled_red, scaled_gap));
        let div_pos = b.push_step(L0Rule::MulPos(r_den_pos, prod_rd_pos));
        let Ok(wanted) = r_den
            .mul(&prod_rd_poly, limits)
            .and_then(|p| p.mul(&orig_target, limits))
        else {
            continue;
        };
        let aligned = b.push_step(L0Rule::PolyIdentity {
            target: wanted.to_expr(),
            base: Some(combined),
            ideal_terms: vec![],
        });
        let concl = b.push_step(L0Rule::DivPosFactor {
            product_step: aligned,
            pos_factor_step: div_pos,
            quotient: orig_target.to_expr(),
        });
        let cert = b.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 2-vs-2 Square-Root Sum Comparison:
/// For `sqrt(A) + sqrt(B) >= sqrt(C) + sqrt(D)` (or `>`, `<=`, `<`) with polynomial radicands
/// `A, B, C, D >= 0`, proves `A + B - C - D >= 0` AND `A*B - C*D >= 0` (at least one strict
/// when the goal is strict), then applies two `NonNegSquareDiff` steps (`sqrt(AB) >= sqrt(CD)`,
/// then `sqrt(A)+sqrt(B) >= sqrt(C)+sqrt(D)`) with zero CaseSplit!
pub fn prove_via_2v2_sqrt_sum_diff(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    let (ge_side, le_side, is_strict) = match problem.goal.op {
        RelOp::Ge => (
            strip_unit_mul(&problem.goal.lhs),
            strip_unit_mul(&problem.goal.rhs),
            false,
        ),
        RelOp::Gt => (
            strip_unit_mul(&problem.goal.lhs),
            strip_unit_mul(&problem.goal.rhs),
            true,
        ),
        RelOp::Le => (
            strip_unit_mul(&problem.goal.rhs),
            strip_unit_mul(&problem.goal.lhs),
            false,
        ),
        RelOp::Lt => (
            strip_unit_mul(&problem.goal.rhs),
            strip_unit_mul(&problem.goal.lhs),
            true,
        ),
        _ => return None,
    };
    let (Expr::Add(a1, b1), Expr::Add(c1, d1)) = (ge_side, le_side) else {
        return None;
    };
    let (ca, ra) = match_pos_const_sqrt(a1)?;
    let (cb, rb) = match_pos_const_sqrt(b1)?;
    let (cc, rc) = match_pos_const_sqrt(c1)?;
    let (cd, rd) = match_pos_const_sqrt(d1)?;
    if !ca.is_one() || !cb.is_one() || !cc.is_one() || !cd.is_one() {
        return None;
    }
    for r in [&ra, &rb, &rc, &rd] {
        if r.has_radicals() || !r.denominators().is_empty() {
            return None;
        }
    }
    let pa = Poly::from_expr(&ra, limits).ok()?;
    let pb = Poly::from_expr(&rb, limits).ok()?;
    let pc = Poly::from_expr(&rc, limits).ok()?;
    let pd = Poly::from_expr(&rd, limits).ok()?;
    let sum_diff = pa
        .add(&pb, limits)
        .ok()?
        .sub(&pc, limits)
        .ok()?
        .sub(&pd, limits)
        .ok()?;
    let prod_diff = pa
        .mul(&pb, limits)
        .ok()?
        .sub(&pc.mul(&pd, limits).ok()?, limits)
        .ok()?;
    if sum_diff.degree() > 8 || prod_diff.degree() > 10 {
        return None;
    }

    let prod_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: prod_diff.to_expr(),
            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
            rhs: Expr::int(0),
        },
    };
    let prod_cert = crate::sos::prove_inequality_sos_no_homog(
        &prod_prob,
        2,
        6,
        problem.variables.len(),
        limits,
    )
    .or_else(|| solve_radfree_poly_cert(&prod_prob, &prod_diff, is_strict, false, limits))?;
    if prod_cert.homogenization.is_some()
        || prod_cert.case_split.is_some()
        || !prod_cert.radical_lifts.is_empty()
    {
        return None;
    }

    let sum_cert_opt = if sum_diff.is_zero() {
        None
    } else {
        let sum_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: sum_diff.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        let sc = crate::sos::prove_inequality_sos_no_homog(
            &sum_prob,
            2,
            6,
            problem.variables.len(),
            limits,
        )
        .or_else(|| solve_radfree_poly_cert(&sum_prob, &sum_diff, false, false, limits))?;
        if sc.homogenization.is_some() || sc.case_split.is_some() || !sc.radical_lifts.is_empty() {
            return None;
        }
        Some(sc)
    };

    let mut b = CertBuilder::new(limits);
    b.seed_assumptions(problem);
    let mut g_bud = 8usize;
    let mut gh =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    let mut mk = |var: &str, r: &Expr| -> Option<(usize, usize)> {
        let nn = b
            .resolve_sign_with(problem, r, proof::Sign::Positive, &mut gh)
            .or_else(|| b.resolve_sign_with(problem, r, proof::Sign::Nonnegative, &mut gh))?;
        let idx = b.radical_lifts.len();
        b.radical_lifts.push(verify::RadicalLift {
            var: var.to_string(),
            radicand: r.clone(),
            nonneg_step: nn,
            degree: 2,
        });
        Some((
            b.push_step(L0Rule::RadicalNonNeg(idx)),
            b.push_step(L0Rule::RadicalEq(idx)),
        ))
    };
    let (sa_nn, sa_eq) = mk("__s2a", &ra)?;
    let (sb_nn, sb_eq) = mk("__s2b", &rb)?;
    let (sc_nn, sc_eq) = mk("__s2c", &rc)?;
    let (sd_nn, sd_eq) = mk("__s2d", &rd)?;

    let p_off = b.steps.len();
    for r in &prod_cert.steps {
        b.push_step(shift_rule(r, p_off));
    }
    let prod_concl = prod_cert.conclusion + p_off;

    let sab_p = Poly::var("__s2a").mul(&Poly::var("__s2b"), limits).ok()?;
    let scd_p = Poly::var("__s2c").mul(&Poly::var("__s2d"), limits).ok()?;
    let sab_nn = b.push_step(L0Rule::MulNonNeg(sa_nn, sb_nn));
    let scd_nn = b.push_step(L0Rule::MulNonNeg(sc_nn, sd_nn));
    // `sab^2 - scd^2 = (A*B - C*D) + sb^2*(sa^2 - A) + A*(sb^2 - B) - sd^2*(sc^2 - C) - C*(sd^2 - D)`.
    let prod_sq_diff_p = sab_p
        .pow(2, limits)
        .ok()?
        .sub(&scd_p.pow(2, limits).ok()?, limits)
        .ok()?;
    let prod_sq_diff = b.push_step(L0Rule::PolyIdentity {
        target: prod_sq_diff_p.to_expr(),
        base: Some(prod_concl),
        ideal_terms: vec![
            (Poly::var("__s2b").pow(2, limits).ok()?.to_expr(), sa_eq),
            (pa.to_expr(), sb_eq),
            (
                Poly::var("__s2d").pow(2, limits).ok()?.neg().to_expr(),
                sc_eq,
            ),
            (pc.neg().to_expr(), sd_eq),
        ],
    });
    let prod_ge = b.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: sab_nn,
        rhs_nonneg: scd_nn,
        sq_diff: prod_sq_diff,
    });
    let two_c = b.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
    let two_prod_ge = if is_strict {
        b.push_step(L0Rule::MulPos(two_c, prod_ge))
    } else {
        b.push_step(L0Rule::MulNonNeg(two_c, prod_ge))
    };
    let comb = if let Some(sc) = sum_cert_opt {
        let s_off = b.steps.len();
        for r in &sc.steps {
            b.push_step(shift_rule(r, s_off));
        }
        b.push_step(L0Rule::AddNonNeg(two_prod_ge, sc.conclusion + s_off))
    } else {
        two_prod_ge
    };
    let lhs_p = Poly::var("__s2a").add(&Poly::var("__s2b"), limits).ok()?;
    let rhs_p = Poly::var("__s2c").add(&Poly::var("__s2d"), limits).ok()?;
    let lhs_nn = b.push_step(L0Rule::AddNonNeg(sa_nn, sb_nn));
    let rhs_nn = b.push_step(L0Rule::AddNonNeg(sc_nn, sd_nn));
    let sq_diff_p = lhs_p
        .pow(2, limits)
        .ok()?
        .sub(&rhs_p.pow(2, limits).ok()?, limits)
        .ok()?;
    let sq_diff = b.push_step(L0Rule::PolyIdentity {
        target: sq_diff_p.to_expr(),
        base: Some(comb),
        ideal_terms: vec![
            (Expr::int(1), sa_eq),
            (Expr::int(1), sb_eq),
            (Expr::int(-1), sc_eq),
            (Expr::int(-1), sd_eq),
        ],
    });
    let diff_s = b.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: lhs_nn,
        rhs_nonneg: rhs_nn,
        sq_diff,
    });
    let concl = b.push_step(L0Rule::PolyIdentity {
        target: lhs_p.sub(&rhs_p, limits).ok()?.to_expr(),
        base: Some(diff_s),
        ideal_terms: vec![],
    });
    let cert = b.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Lift square roots `sqrt(R)` occurring inside assumptions (and optionally the goal) into fresh
/// radical variables `__ar_k` (`__ar_k >= 0`, `__ar_k^2 - R_k = 0`) when every `R_k` is
/// radical-free and provably nonnegative, then prove via direct radical-square reduction or SOS.
/// Handles e.g. `a*d - b*c = sqrt(3) |- a^2+b^2+c^2+d^2+a*c+b*d >= 3` and
/// `0 <= 3-x, 0 <= x+1, (2*sqrt(3-x)*sqrt(x+1))^2 < (15/4)^2 |- 4*(x+1)*(3-x) < 225/16`.
pub fn prove_via_assumption_sqrt_lift(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) || !problem
        .assumptions
        .iter()
        .any(|a| a.lhs.has_radicals() || a.rhs.has_radicals())
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
        || problem.assumptions.iter().any(|a| {
            a.lhs.has_transcendental()
                || a.rhs.has_transcendental()
                || a.lhs.has_abs()
                || a.rhs.has_abs()
        })
    {
        return None;
    }

    fn collect_sqrt_rads(e: &Expr, out: &mut Vec<Expr>) -> bool {
        match e {
            Expr::Call(name, args) if name == "sqrt" && args.len() == 1 => {
                if args[0].has_radicals() || !args[0].denominators().is_empty() {
                    return false;
                }
                if !out.contains(&args[0]) {
                    out.push(args[0].clone());
                }
                true
            }
            Expr::Pow(base, exp) => {
                if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                    && *r.numer() == BigInt::from(1)
                    && *r.denom() == BigInt::from(2)
                {
                    if base.has_radicals() || !base.denominators().is_empty() {
                        return false;
                    }
                    if !out.contains(base.as_ref()) {
                        out.push((**base).clone());
                    }
                    return true;
                }
                collect_sqrt_rads(base, out) && collect_sqrt_rads(exp, out)
            }
            Expr::Neg(a) => collect_sqrt_rads(a, out),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
                collect_sqrt_rads(a, out) && collect_sqrt_rads(b, out)
            }
            Expr::Call(_, args) => args.iter().all(|a| collect_sqrt_rads(a, out)),
            _ => true,
        }
    }

    let mut rads: Vec<Expr> = Vec::new();
    for a in &problem.assumptions {
        if !collect_sqrt_rads(&a.lhs, &mut rads) || !collect_sqrt_rads(&a.rhs, &mut rads) {
            return None;
        }
    }
    if !collect_sqrt_rads(&problem.goal.lhs, &mut rads)
        || !collect_sqrt_rads(&problem.goal.rhs, &mut rads)
    {
        return None;
    }
    if rads.is_empty() || rads.len() > 4 {
        return None;
    }

    fn replace_rads(e: &Expr, rads: &[Expr], rvars: &[String]) -> Expr {
        match e {
            Expr::Call(name, args) if name == "sqrt" && args.len() == 1 => {
                if let Some(pos) = rads.iter().position(|r| r == &args[0]) {
                    return Expr::Var(rvars[pos].clone());
                }
                e.clone()
            }
            Expr::Pow(base, exp) => {
                if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                    && *r.numer() == BigInt::from(1)
                    && *r.denom() == BigInt::from(2)
                    && let Some(pos) = rads.iter().position(|rd| rd == base.as_ref())
                {
                    return Expr::Var(rvars[pos].clone());
                }
                Expr::Pow(
                    Box::new(replace_rads(base, rads, rvars)),
                    Box::new(replace_rads(exp, rads, rvars)),
                )
            }
            Expr::Neg(a) => Expr::Neg(Box::new(replace_rads(a, rads, rvars))),
            Expr::Add(a, b) => Expr::Add(
                Box::new(replace_rads(a, rads, rvars)),
                Box::new(replace_rads(b, rads, rvars)),
            ),
            Expr::Sub(a, b) => Expr::Sub(
                Box::new(replace_rads(a, rads, rvars)),
                Box::new(replace_rads(b, rads, rvars)),
            ),
            Expr::Mul(a, b) => Expr::Mul(
                Box::new(replace_rads(a, rads, rvars)),
                Box::new(replace_rads(b, rads, rvars)),
            ),
            Expr::Div(a, b) => Expr::Div(
                Box::new(replace_rads(a, rads, rvars)),
                Box::new(replace_rads(b, rads, rvars)),
            ),
            Expr::Call(n, args) => Expr::Call(
                n.clone(),
                args.iter().map(|a| replace_rads(a, rads, rvars)).collect(),
            ),
            _ => e.clone(),
        }
    }

    let rvars: Vec<String> = (0..rads.len()).map(|k| format!("__ar_{k}")).collect();
    let sub_assumps: Vec<Relation> = problem
        .assumptions
        .iter()
        .map(|a| Relation {
            lhs: replace_rads(&a.lhs, &rads, &rvars),
            op: a.op,
            rhs: replace_rads(&a.rhs, &rads, &rvars),
        })
        .collect();
    let sub_goal = Relation {
        lhs: replace_rads(&problem.goal.lhs, &rads, &rvars),
        op: problem.goal.op,
        rhs: replace_rads(&problem.goal.rhs, &rads, &rvars),
    };
    if sub_goal.lhs.has_radicals()
        || sub_goal.rhs.has_radicals()
        || sub_assumps
            .iter()
            .any(|a| a.lhs.has_radicals() || a.rhs.has_radicals())
    {
        return None;
    }

    // Build parent CertBuilder and prove `R_k >= 0` for every lifted radicand.
    let mut b = CertBuilder::new(limits);
    b.seed_assumptions(problem);
    let mut g_bud = 8usize;
    let mut gh =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud, limits);
    let mut rad_polys: Vec<Poly> = Vec::with_capacity(rads.len());
    for (k, r) in rads.iter().enumerate() {
        let rp = Poly::from_expr(r, limits).ok()?;
        let nn = b
            .resolve_sign_with(problem, r, proof::Sign::Positive, &mut gh)
            .or_else(|| b.resolve_sign_with(problem, r, proof::Sign::Nonnegative, &mut gh))?;
        b.radical_lifts.push(verify::RadicalLift {
            var: rvars[k].clone(),
            radicand: r.clone(),
            nonneg_step: nn,
            degree: 2,
        });
        rad_polys.push(rp);
    }

    // Fast path 1: direct reduction of an inequality assumption modulo `__ar_k^2 - R_k = 0`.
    if sub_goal
        .lhs
        .denominators()
        .iter()
        .all(|d| d.free_vars().is_empty())
        && sub_goal
            .rhs
            .denominators()
            .iter()
            .all(|d| d.free_vars().is_empty())
    {
        let g_strict = matches!(sub_goal.op, RelOp::Gt | RelOp::Lt);
        if let (Ok((gnl, gdl)), Ok((gnr, gdr))) = (
            Poly::rational_from_expr(&sub_goal.lhs, limits),
            Poly::rational_from_expr(&sub_goal.rhs, limits),
        ) && let Ok(g_den) = gdl.mul(&gdr, limits)
            && let Some(gd_c) = g_den.as_constant()
            && gd_c.is_positive()
            && let Ok(g_raw) = gnl
                .mul(&gdr, limits)
                .and_then(|a| gnr.mul(&gdl, limits).and_then(|b| a.sub(&b, limits)))
        {
            let goal_num = match sub_goal.op {
                RelOp::Ge | RelOp::Gt => g_raw,
                RelOp::Le | RelOp::Lt => g_raw.neg(),
                _ => return None,
            };
            for (i, sa) in sub_assumps.iter().enumerate() {
                if !matches!(sa.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
                    || !sa
                        .lhs
                        .denominators()
                        .iter()
                        .all(|d| d.free_vars().is_empty())
                    || !sa
                        .rhs
                        .denominators()
                        .iter()
                        .all(|d| d.free_vars().is_empty())
                {
                    continue;
                }
                let a_strict = matches!(sa.op, RelOp::Gt | RelOp::Lt);
                if g_strict && !a_strict {
                    continue;
                }
                let (Ok((anl, adl)), Ok((anr, adr))) = (
                    Poly::rational_from_expr(&sa.lhs, limits),
                    Poly::rational_from_expr(&sa.rhs, limits),
                ) else {
                    continue;
                };
                let Ok(a_den) = adl.mul(&adr, limits) else {
                    continue;
                };
                let Some(ad_c) = a_den.as_constant() else {
                    continue;
                };
                if !ad_c.is_positive() {
                    continue;
                }
                let Ok(a_raw) = anl
                    .mul(&adr, limits)
                    .and_then(|a| anr.mul(&adl, limits).and_then(|b| a.sub(&b, limits)))
                else {
                    continue;
                };
                let a_poly = match sa.op {
                    RelOp::Ge | RelOp::Gt => a_raw,
                    RelOp::Le | RelOp::Lt => a_raw.neg(),
                    _ => continue,
                };
                // Reduce `a_poly` by replacing `__ar_k^2 -> rad_polys[k]` tracking exact quotients.
                let mut cur = a_poly.clone();
                let mut mults: Vec<Poly> = vec![Poly::zero(); rvars.len()];
                for (k, rv) in rvars.iter().enumerate() {
                    let mut next = Poly::zero();
                    let mut ok_red = true;
                    for (m, c) in cur.terms() {
                        let e = m.powers().get(rv).copied().unwrap_or(0);
                        if e < 2 {
                            let tp = Poly::from_terms(BTreeMap::from([(m.clone(), c.clone())]));
                            next = next.add(&tp, limits).ok()?;
                        } else {
                            let q_e = e / 2;
                            let r_e = e % 2;
                            let mut base_pows = m.powers().clone();
                            if r_e == 0 {
                                base_pows.remove(rv);
                            } else {
                                base_pows.insert(rv.clone(), r_e);
                            }
                            let coeff_m = Poly::from_terms(BTreeMap::from([(
                                expr::Monomial::from_powers(base_pows),
                                c.clone(),
                            )]));
                            // `rv^{2*q_e} - R^{q_e} = (rv^2 - R) * sum_{j=0}^{q_e-1} rv^{2j} * R^{q_e-1-j}`
                            let Ok(r_pow) = rad_polys[k].pow(q_e, limits) else {
                                ok_red = false;
                                break;
                            };
                            let Ok(rep) = coeff_m.mul(&r_pow, limits) else {
                                ok_red = false;
                                break;
                            };
                            next = next.add(&rep, limits).ok()?;
                            let mut q_sum = Poly::zero();
                            for j in 0..q_e {
                                let Ok(rv2j) = Poly::var(rv).pow(2 * j, limits) else {
                                    ok_red = false;
                                    break;
                                };
                                let Ok(rkj) = rad_polys[k].pow(q_e - 1 - j, limits) else {
                                    ok_red = false;
                                    break;
                                };
                                let Ok(tj) = rv2j.mul(&rkj, limits) else {
                                    ok_red = false;
                                    break;
                                };
                                q_sum = q_sum.add(&tj, limits).ok()?;
                            }
                            if !ok_red {
                                break;
                            }
                            let Ok(qm) = coeff_m.mul(&q_sum, limits) else {
                                ok_red = false;
                                break;
                            };
                            // `next = cur - qm * (rv^2 - R)`
                            mults[k] = mults[k].sub(&qm, limits).ok()?;
                        }
                    }
                    if !ok_red {
                        break;
                    }
                    cur = next;
                }
                let scale_ratio = &gd_c / &ad_c;
                if cur.scale(&scale_ratio) == goal_num {
                    let mut b1 = CertBuilder::new(limits);
                    b1.steps.extend(b.steps.iter().cloned());
                    b1.denom_guards.extend(b.denom_guards.iter().cloned());
                    b1.radical_lifts.extend(b.radical_lifts.iter().cloned());
                    let mut gb1 = 8usize;
                    let mut gh1 = |ob: &proof::DomainObligation| {
                        crate::sos::prove_domain_obligation(ob, &mut gb1, limits)
                    };
                    if !crate::sos::guard_all_denominators_nested(
                        &mut b1,
                        problem,
                        &problem.goal.lhs,
                        &mut gh1,
                        limits,
                    ) || !crate::sos::guard_all_denominators_nested(
                        &mut b1,
                        problem,
                        &problem.goal.rhs,
                        &mut gh1,
                        limits,
                    ) || !crate::sos::guard_all_denominators_nested(
                        &mut b1,
                        problem,
                        &problem.assumptions[i].lhs,
                        &mut gh1,
                        limits,
                    ) || !crate::sos::guard_all_denominators_nested(
                        &mut b1,
                        problem,
                        &problem.assumptions[i].rhs,
                        &mut gh1,
                        limits,
                    ) {
                        continue;
                    }
                    let a_step = b1.push_step(L0Rule::Assume(i));
                    let base_s = if scale_ratio.is_one() {
                        a_step
                    } else {
                        let sc = b1.push_step(L0Rule::ConstPos(scale_ratio.clone()));
                        if a_strict {
                            b1.push_step(L0Rule::MulPos(sc, a_step))
                        } else {
                            b1.push_step(L0Rule::MulNonNeg(sc, a_step))
                        }
                    };
                    let mut ideal_terms = Vec::new();
                    for (k, mp) in mults.iter().enumerate() {
                        if !mp.is_zero() {
                            let req = b1.push_step(L0Rule::RadicalEq(k));
                            ideal_terms.push((mp.scale(&scale_ratio).to_expr(), req));
                        }
                    }
                    let concl = b1.push_step(L0Rule::PolyIdentity {
                        target: goal_num.to_expr(),
                        base: Some(base_s),
                        ideal_terms,
                    });
                    let cert = b1.finish(concl);
                    if verify_proof(problem, &cert, limits).is_ok() {
                        return Some(cert);
                    }
                }
            }
        }
    }

    // Fast path 1b: single constant-radicand equality `P(vars) = c_r * sqrt(K)` (`K > 0` rational)
    // and polynomial goal `G >= C` (`C > 0` rational, `deg G <= 3`):
    // Prove `G >= 0` and homogeneous/free `G^2 - (C^2 / (c_r^2 * K)) * P^2 >= 0` via SOS,
    // bridge `P^2 - c_r^2 * K = 0` via `Assume(eq_idx)` + `RadicalEq(0)`, then `NonNegSquareDiff`!
    if rads.len() == 1
        && let Some(k_rat) = rad_polys[0].as_constant()
        && k_rat.is_positive()
        && !problem.goal.lhs.has_radicals()
        && !problem.goal.rhs.has_radicals()
        && problem.goal.lhs.denominators().is_empty()
        && problem.goal.rhs.denominators().is_empty()
        && matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
    {
        let (ge_e, le_e) = match problem.goal.op {
            RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
            RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
            _ => return None,
        };
        if let (Ok(g_poly), Ok(c_poly)) =
            (Poly::from_expr(ge_e, limits), Poly::from_expr(le_e, limits))
            && let Some(c_val) = c_poly.as_constant()
            && c_val.is_positive()
            && g_poly.degree() <= 3
        {
            let rv = &rvars[0];
            for (eq_idx, sa) in sub_assumps.iter().enumerate() {
                if sa.op != RelOp::Eq
                    || !sa.lhs.denominators().is_empty()
                    || !sa.rhs.denominators().is_empty()
                {
                    continue;
                }
                let Ok(eq_p) = Poly::from_expr(&sa.lhs, limits)
                    .and_then(|l| Poly::from_expr(&sa.rhs, limits).and_then(|r| l.sub(&r, limits)))
                else {
                    continue;
                };
                // Check `eq_p = c_r * rv + rem(orig_vars)` with `c_r != 0`, so `P = -rem`, `eq_p = c_r*rv - P`.
                let mut c_r = BigRational::zero();
                let mut rem = Poly::zero();
                let mut ok_lin = true;
                for (m, c) in eq_p.terms() {
                    let e = m.powers().get(rv).copied().unwrap_or(0);
                    if e == 1 && m.degree() == 1 {
                        c_r += c;
                    } else if e == 0 {
                        let tp = Poly::from_terms(BTreeMap::from([(m.clone(), c.clone())]));
                        rem = rem.add(&tp, limits).ok()?;
                    } else {
                        ok_lin = false;
                        break;
                    }
                }
                if !ok_lin || c_r.is_zero() || rem.degree() > 3 {
                    continue;
                }
                let p_poly = rem.neg(); // `P = c_r * rv`, `eq_p = c_r * rv - P`
                let cr2_k = &c_r * &c_r * &k_rat;
                let ratio = (&c_val * &c_val) / &cr2_k;
                let Ok(sq_homog) = g_poly.pow(2, limits).and_then(|g2| {
                    p_poly
                        .pow(2, limits)
                        .and_then(|p2| g2.sub(&p2.scale(&ratio), limits))
                }) else {
                    continue;
                };
                if sq_homog.degree() > 6 {
                    continue;
                }
                let g_nn_prob = Problem {
                    variables: problem.variables.clone(),
                    assumptions: vec![],
                    goal: Relation {
                        lhs: g_poly.to_expr(),
                        op: RelOp::Ge,
                        rhs: Expr::int(0),
                    },
                };
                let sq_prob = Problem {
                    variables: problem.variables.clone(),
                    assumptions: vec![],
                    goal: Relation {
                        lhs: sq_homog.to_expr(),
                        op: RelOp::Ge,
                        rhs: Expr::int(0),
                    },
                };
                if let Some(g_cert) = crate::sos::prove_inequality_sos_no_homog(
                    &g_nn_prob,
                    0,
                    4,
                    problem.variables.len().max(4),
                    limits,
                ) && g_cert.homogenization.is_none()
                    && g_cert.case_split.is_none()
                    && g_cert.radical_lifts.is_empty()
                    && let Some(sq_cert) = crate::sos::prove_inequality_sos_no_homog(
                        &sq_prob,
                        0,
                        6,
                        problem.variables.len().max(4),
                        limits,
                    )
                    && sq_cert.homogenization.is_none()
                    && sq_cert.case_split.is_none()
                    && sq_cert.radical_lifts.is_empty()
                {
                    let mut b1 = CertBuilder::new(limits);
                    b1.steps.extend(b.steps.iter().cloned());
                    b1.denom_guards.extend(b.denom_guards.iter().cloned());
                    b1.radical_lifts.extend(b.radical_lifts.iter().cloned());
                    let off_g = b1.steps.len();
                    for r in &g_cert.steps {
                        b1.push_step(shift_rule(r, off_g));
                    }
                    let g_nn = g_cert.conclusion + off_g;
                    let off_sq = b1.steps.len();
                    for r in &sq_cert.steps {
                        b1.push_step(shift_rule(r, off_sq));
                    }
                    let sq_base = sq_cert.conclusion + off_sq;
                    let c_pos = b1.push_step(L0Rule::ConstPos(c_val.clone()));
                    let eq_step = b1.push_step(L0Rule::Assume(eq_idx));
                    let rad_eq = b1.push_step(L0Rule::RadicalEq(0));
                    // `G^2 - C^2 - (G^2 - ratio * P^2) = ratio * (P^2 - c_r^2 * K)`
                    // `P^2 - c_r^2 * K = -(P + c_r * rv) * (c_r * rv - P) + c_r^2 * (rv^2 - K)`
                    let m_eq = p_poly
                        .add(&Poly::var(rv).scale(&c_r), limits)
                        .ok()?
                        .scale(&(-&ratio));
                    let m_rad = &ratio * &c_r * &c_r;
                    let g2_minus_c2 = g_poly
                        .pow(2, limits)
                        .ok()?
                        .sub(&Poly::constant(&c_val * &c_val), limits)
                        .ok()?;
                    let sq_diff = b1.push_step(L0Rule::PolyIdentity {
                        target: g2_minus_c2.to_expr(),
                        base: Some(sq_base),
                        ideal_terms: vec![(m_eq.to_expr(), eq_step), (Expr::Num(m_rad), rad_eq)],
                    });
                    let diff_s = b1.push_step(L0Rule::NonNegSquareDiff {
                        lhs_nonneg: g_nn,
                        rhs_nonneg: c_pos,
                        sq_diff,
                    });
                    let target_p = g_poly.sub(&Poly::constant(c_val.clone()), limits).ok()?;
                    let concl = b1.push_step(L0Rule::PolyIdentity {
                        target: target_p.to_expr(),
                        base: Some(diff_s),
                        ideal_terms: vec![],
                    });
                    let cert = b1.finish(concl);
                    if verify_proof(problem, &cert, limits).is_ok() {
                        return Some(cert);
                    }
                }
            }
        }
    }

    // Fast path 2: solve lifted polynomial problem via SOS (`deg <= 4` or `<= 6`) and replay!
    if rads.len() > 1 {
        return None;
    }
    let mut child_vars = problem.variables.clone();
    child_vars.extend(rvars.iter().cloned());
    let n_orig = sub_assumps.len();
    let mut child_assumps = sub_assumps;
    for (k, rv) in rvars.iter().enumerate() {
        child_assumps.push(Relation {
            lhs: Expr::Var(rv.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        child_assumps.push(Relation {
            lhs: Expr::mk_pow(Expr::Var(rv.clone()), Expr::int(2)),
            op: RelOp::Eq,
            rhs: rads[k].clone(),
        });
    }
    let child_prob = Problem {
        variables: child_vars.clone(),
        assumptions: child_assumps,
        goal: sub_goal,
    };
    let max_sos_d = if child_vars.len() <= 4 { 6 } else { 4 };
    let child_cert = {
        let _g =
            crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(400));
        crate::sos::prove_inequality_sos_no_homog(
            &child_prob,
            2,
            max_sos_d,
            child_vars.len().max(5),
            limits,
        )?
    };
    if child_cert.homogenization.is_some()
        || child_cert.case_split.is_some()
        || !child_cert.radical_lifts.is_empty()
    {
        return None;
    }

    let mut g_bud2 = 8usize;
    let mut gh2 =
        |ob: &proof::DomainObligation| crate::sos::prove_domain_obligation(ob, &mut g_bud2, limits);
    if !crate::sos::guard_all_denominators_nested(
        &mut b,
        problem,
        &problem.goal.lhs,
        &mut gh2,
        limits,
    ) || !crate::sos::guard_all_denominators_nested(
        &mut b,
        problem,
        &problem.goal.rhs,
        &mut gh2,
        limits,
    ) {
        return None;
    }
    let mut step_map: Vec<usize> = Vec::with_capacity(child_cert.steps.len());
    for rule in &child_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(idx) if *idx < n_orig => L0Rule::Assume(*idx),
            L0Rule::Assume(idx) => {
                let rem = *idx - n_orig;
                let k = rem / 2;
                if rem.is_multiple_of(2) {
                    L0Rule::RadicalNonNeg(k)
                } else {
                    L0Rule::RadicalEq(k)
                }
            }
            L0Rule::ConstPos(r) => L0Rule::ConstPos(r.clone()),
            L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.clone()),
            L0Rule::AddNonNeg(x, y) => L0Rule::AddNonNeg(step_map[*x], step_map[*y]),
            L0Rule::MulNonNeg(x, y) => L0Rule::MulNonNeg(step_map[*x], step_map[*y]),
            L0Rule::MulPos(x, y) => L0Rule::MulPos(step_map[*x], step_map[*y]),
            L0Rule::InvertPos(x) => L0Rule::InvertPos(step_map[*x]),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => L0Rule::PolyIdentity {
                target: target.clone(),
                base: base.map(|i| step_map[i]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(m, i)| (m.clone(), step_map[*i]))
                    .collect(),
            },
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => L0Rule::DivPosFactor {
                product_step: step_map[*product_step],
                pos_factor_step: step_map[*pos_factor_step],
                quotient: quotient.clone(),
            },
            _ => return None,
        };
        let s = b.push_step(mapped);
        step_map.push(s);
    }
    let cert = b.finish(step_map[child_cert.conclusion]);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
