//! Discovery engines:
//! - `bound`: find tightest constant `C*` via canonical witnesses + multi-start numerical
//!   optimization + rational snapping, prove the bound via L0. Tightness needs separate evidence.
//! - `relation`: determine exact relation (`=`, `>`, `>=`, `<`, `<=`, or `incomparable`)
//!   backed by L0 proofs or exact counterexamples.

use crate::counterexample::{find_counterexample, snap_rational};
use crate::strategy::{BoundOutcome, ProverConfig, RelationOutcome, SolveOutcome, Strategy};
use expr::{Algebraic, Expr, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use verify::{EvidenceLevel, Problem};

/// Verify that `pt` is an exact admissible equality witness for `problem.goal.lhs == cand`:
/// every assumption (including strict inequalities) holds, every syntactic denominator of
/// `problem.goal.lhs` is nonzero at `pt`, and `lhs(pt) == cand` via exact rational or
/// `expr::Algebraic` comparison.
fn is_exact_equality_witness(
    problem: &Problem,
    cand: &Expr,
    pt: &BTreeMap<String, BigRational>,
) -> bool {
    let sub: BTreeMap<String, Expr> = pt
        .iter()
        .map(|(k, v)| (k.clone(), Expr::Num(v.clone())))
        .collect();
    for a in &problem.assumptions {
        let al = a.lhs.substitute(&sub);
        let ar = a.rhs.substitute(&sub);
        let ord = if let (Ok(lv), Ok(rv)) = (
            al.eval_rational(&BTreeMap::new()),
            ar.eval_rational(&BTreeMap::new()),
        ) {
            lv.cmp(&rv)
        } else if let (Some(la), Some(ra)) = (
            Algebraic::from_constant_expr(&al),
            Algebraic::from_constant_expr(&ar),
        ) {
            let Some(o) = la.compare(&ra) else {
                return false;
            };
            o
        } else {
            return false;
        };
        let ok = match a.op {
            RelOp::Eq => ord == Ordering::Equal,
            RelOp::Ge => ord != Ordering::Less,
            RelOp::Gt => ord == Ordering::Greater,
            RelOp::Le => ord != Ordering::Greater,
            RelOp::Lt => ord == Ordering::Less,
            RelOp::Ne => ord != Ordering::Equal,
        };
        if !ok {
            return false;
        }
    }
    for d in problem.goal.lhs.denominators() {
        let ds = d.substitute(&sub);
        let nz = if let Ok(v) = ds.eval_rational(&BTreeMap::new()) {
            !v.is_zero()
        } else if let Some(da) = Algebraic::from_constant_expr(&ds) {
            da.sign().is_some_and(|o| o != Ordering::Equal)
        } else {
            false
        };
        if !nz {
            return false;
        }
    }
    let lhs_at_pt = problem.goal.lhs.substitute(&sub);
    if let (Ok(lv), Ok(cv)) = (
        lhs_at_pt.eval_rational(&BTreeMap::new()),
        cand.eval_rational(&BTreeMap::new()),
    ) {
        return lv == cv;
    }
    if let (Some(la), Some(ca)) = (
        Algebraic::from_constant_expr(&lhs_at_pt),
        Algebraic::from_constant_expr(cand),
    ) {
        return la.compare(&ca) == Some(Ordering::Equal);
    }
    false
}

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn next_f64(&mut self) -> f64 {
        (self.next_u64() as f64) / (u64::MAX as f64)
    }
}

/// Numerical multi-start infimum/supremum search over simple domains/constraints to discover
/// non-obvious tight rational constants `C*` (never trusted without `verify` proof!).
fn numerical_opt_bound(problem: &Problem, is_ge: bool) -> Option<f64> {
    numerical_opt_bound_with_min(problem, is_ge, 1e-6)
}

fn numerical_opt_bound_with_min(problem: &Problem, is_ge: bool, min_pos: f64) -> Option<f64> {
    let n = problem.variables.len();
    if n == 0 || n > 6 {
        return None;
    }
    let mut is_pos = false;
    let mut is_nonneg = false;
    let mut is_unit = false;
    let mut sum_target: Option<f64> = None;
    let mut prod_target: Option<f64> = None;
    let mut sq_target: Option<f64> = None;
    let mut generic_eq: Option<&Relation> = None;

    for a in &problem.assumptions {
        match (&a.lhs, a.op, &a.rhs) {
            (Expr::Var(_), RelOp::Gt, Expr::Num(r)) if r.is_zero() => is_pos = true,
            (Expr::Var(_), RelOp::Ge, Expr::Num(r)) if r.is_zero() => is_nonneg = true,
            (Expr::Var(_), RelOp::Lt | RelOp::Le, Expr::Num(r))
                if *r == BigRational::from_integer(BigInt::from(1)) =>
            {
                is_unit = true;
            }
            (_, RelOp::Eq, _) => {
                let s = a.lhs.to_string().replace(' ', "");
                let rv = a.rhs.eval_f64(&BTreeMap::new());
                let sum_s = problem.variables.join("+");
                let prod_s = problem.variables.join("*");
                let sq_s = problem
                    .variables
                    .iter()
                    .map(|v| format!("{v}^2"))
                    .collect::<Vec<_>>()
                    .join("+");
                if let Some(k) = rv
                    && k > 0.0
                {
                    if s == sum_s {
                        sum_target = Some(k);
                    } else if s == prod_s {
                        prod_target = Some(k);
                    } else if s == sq_s {
                        sq_target = Some(k);
                    } else if generic_eq.is_none() {
                        generic_eq = Some(a);
                    }
                } else if generic_eq.is_none() {
                    generic_eq = Some(a);
                }
            }
            (_, RelOp::Ge | RelOp::Le, _) => {
                let mut vars = a.lhs.free_vars();
                vars.extend(a.rhs.free_vars());
                if vars.len() >= 2 && generic_eq.is_none() {
                    generic_eq = Some(a);
                }
            }
            _ => {}
        }
    }

    let eval_eq_scaled = |eq: &Relation, vals: &[f64], t: f64| -> Option<f64> {
        let env: BTreeMap<String, f64> = problem
            .variables
            .iter()
            .cloned()
            .zip(vals.iter().map(|v| v * t))
            .collect();
        Some(eq.lhs.eval_f64(&env)? - eq.rhs.eval_f64(&env)?)
    };

    let project = |vals: &mut [f64]| -> bool {
        for v in vals.iter_mut() {
            if is_unit {
                if is_nonneg && !is_pos {
                    *v = v.clamp(0.0, 1.0);
                } else {
                    *v = v.clamp(min_pos, 1.0 - min_pos);
                }
            } else if is_pos {
                *v = v.max(min_pos);
            } else if is_nonneg {
                *v = v.max(0.0);
            }
        }
        if let Some(k) = sum_target {
            let s: f64 = vals.iter().sum();
            if s <= 1e-12 {
                return false;
            }
            for v in vals.iter_mut() {
                *v *= k / s;
            }
        } else if let Some(k) = prod_target {
            if n < 2 {
                return false;
            }
            let mut p = 1.0;
            for v in &vals[..n - 1] {
                if *v <= 1e-6 {
                    return false;
                }
                p *= *v;
            }
            vals[n - 1] = k / p;
        } else if let Some(k) = sq_target {
            let s2: f64 = vals.iter().map(|v| v * v).sum();
            if s2 <= 1e-12 {
                return false;
            }
            let sc = (k / s2).sqrt();
            for v in vals.iter_mut() {
                *v *= sc;
            }
        } else if let Some(eq) = generic_eq {
            // 1. Try 1D radial scaling projection `x -> t * x` via bisection on `t > 0`.
            // 2. Fallback: 8-step finite-difference Gauss-Newton manifold projection.
            let mut radial_ok = false;
            let mut lo = 1e-3f64;
            let mut hi = 1e2f64;
            if let (Some(mut f_lo), Some(f_hi)) =
                (eval_eq_scaled(eq, vals, lo), eval_eq_scaled(eq, vals, hi))
                && f_lo.is_finite()
                && f_hi.is_finite()
                && f_lo * f_hi <= 0.0
            {
                let mut eval_failed = false;
                for _ in 0..36 {
                    let mid = (lo * hi).sqrt();
                    let Some(f_mid) = eval_eq_scaled(eq, vals, mid) else {
                        eval_failed = true;
                        break;
                    };
                    if !f_mid.is_finite() {
                        eval_failed = true;
                        break;
                    }
                    if f_mid.abs() < 1e-10 {
                        lo = mid;
                        hi = mid;
                        break;
                    }
                    if f_lo * f_mid <= 0.0 {
                        hi = mid;
                    } else {
                        lo = mid;
                        f_lo = f_mid;
                    }
                }
                let t = (lo * hi).sqrt();
                if !eval_failed
                    && t.is_finite()
                    && eval_eq_scaled(eq, vals, t).is_some_and(|r| r.is_finite() && r.abs() < 1e-5)
                {
                    for v in vals.iter_mut() {
                        *v *= t;
                    }
                    radial_ok = true;
                }
            }
            if !radial_ok {
                let eval_h = |xs: &[f64]| -> Option<f64> {
                    let env: BTreeMap<String, f64> = problem
                        .variables
                        .iter()
                        .cloned()
                        .zip(xs.iter().copied())
                        .collect();
                    let v = eq.lhs.eval_f64(&env)? - eq.rhs.eval_f64(&env)?;
                    v.is_finite().then_some(v)
                };
                let eps = 1e-6f64;
                for _ in 0..8 {
                    let Some(h) = eval_h(vals) else {
                        return false;
                    };
                    if h.abs() < 1e-9 {
                        break;
                    }
                    let mut grad = vec![0.0f64; n];
                    let mut g2 = 0.0f64;
                    for d in 0..n {
                        let orig = vals[d];
                        vals[d] = orig + eps;
                        let hp = eval_h(vals);
                        vals[d] = orig;
                        let Some(hp_v) = hp else {
                            return false;
                        };
                        let gd = (hp_v - h) / eps;
                        if !gd.is_finite() {
                            return false;
                        }
                        grad[d] = gd;
                        g2 += gd * gd;
                    }
                    if !g2.is_finite() || g2 < 1e-16 {
                        return false;
                    }
                    let step = (h / g2).clamp(-2.0, 2.0);
                    for d in 0..n {
                        vals[d] -= step * grad[d];
                        if is_unit {
                            vals[d] = vals[d].clamp(min_pos, 1.0 - min_pos);
                        } else if is_pos {
                            vals[d] = vals[d].max(min_pos);
                        } else if is_nonneg {
                            vals[d] = vals[d].max(0.0);
                        }
                    }
                }
                if !eval_h(vals).is_some_and(|r| r.abs() < 1e-5) {
                    return false;
                }
            }
        }
        true
    };

    let eval_pt = |vals: &[f64]| -> Option<f64> {
        let env: BTreeMap<String, f64> = problem
            .variables
            .iter()
            .cloned()
            .zip(vals.iter().copied())
            .collect();
        // Verify all assumptions numerically.
        for a in &problem.assumptions {
            let lv = a.lhs.eval_f64(&env)?;
            let rv = a.rhs.eval_f64(&env)?;
            let ok = match a.op {
                RelOp::Eq => (lv - rv).abs() <= 1e-5 * (1.0 + lv.abs() + rv.abs()),
                RelOp::Ge => lv >= rv - 1e-7,
                RelOp::Gt => lv > rv,
                RelOp::Le => lv <= rv + 1e-7,
                RelOp::Lt => lv < rv,
                RelOp::Ne => (lv - rv).abs() > 1e-7,
            };
            if !ok {
                return None;
            }
        }
        problem.goal.lhs.eval_f64(&env)
    };

    let mut rng = Rng(0xA076_1D64_78BD_642F ^ (n as u64));
    let mut best: Option<f64> = None;
    let mut feasible_starts: Vec<Vec<f64>> = Vec::with_capacity(28);

    // Collect up to 24 feasible starting points via fast rejection sampling (up to 400 attempts),
    // including symmetric, small-scale (`0.01..1.0` for `a+b <= 1`, `x^3+y^3 <= x-y`), and
    // near-boundary seeds (for asymmetric extrema like `(4/5, 1/5, 0)` on `a+b+c = 1`).
    for attempt in 0..400 {
        if feasible_starts.len() >= 24 {
            break;
        }
        let mut x: Vec<f64> = (0..n)
            .map(|i| {
                let u = rng.next_f64();
                if is_unit {
                    0.05 + 0.9 * u
                } else if is_pos || is_nonneg {
                    if attempt == 0 {
                        1.0
                    } else if attempt == 1 {
                        0.25
                    } else if attempt == 2 && n >= 2 {
                        if i == 0 {
                            0.8
                        } else if i == 1 {
                            0.2
                        } else {
                            1e-4
                        }
                    } else if attempt % 3 == 0 {
                        0.02 + 0.96 * u
                    } else {
                        10.0_f64.powf(u * 2.4 - 1.2)
                    }
                } else {
                    (u - 0.5) * 6.0
                }
            })
            .collect();
        if !project(&mut x) {
            continue;
        }
        if eval_pt(&x).is_some() {
            feasible_starts.push(x);
        }
    }

    for mut x in feasible_starts {
        let Some(mut cur_v) = eval_pt(&x) else {
            continue;
        };
        let mut step = 0.5;
        for _ in 0..80 {
            let mut improved = false;
            // 1. Axis-aligned coordinate moves.
            for d in 0..n {
                for dir in [-1.0, 1.0] {
                    let mut cand = x.clone();
                    cand[d] += dir * step;
                    if !project(&mut cand) {
                        continue;
                    }
                    if let Some(cv) = eval_pt(&cand) {
                        let better = if is_ge {
                            cv < cur_v - 1e-12
                        } else {
                            cv > cur_v + 1e-12
                        };
                        if better {
                            x = cand;
                            cur_v = cv;
                            improved = true;
                        }
                    }
                }
            }
            // 2. Radial scaling moves (slides directly to slanted inequality boundaries like
            //    `ab+bc+ca >= 3`, `a*sqrt(bc)+... >= 1`, `21ab+2bc+8ca <= 12`).
            if is_pos || is_nonneg {
                for dir in [-1.0, 1.0] {
                    let fac = 1.0 + dir * step * 0.5;
                    if fac <= 0.05 {
                        continue;
                    }
                    let mut cand: Vec<f64> = x.iter().map(|v| v * fac).collect();
                    if !project(&mut cand) {
                        continue;
                    }
                    if let Some(cv) = eval_pt(&cand) {
                        let better = if is_ge {
                            cv < cur_v - 1e-12
                        } else {
                            cv > cur_v + 1e-12
                        };
                        if better {
                            x = cand;
                            cur_v = cv;
                            improved = true;
                        }
                    }
                }
            }
            // 3. Pairwise opposite moves (slides smoothly along `a+b <= 1`, `a+b+c = 1`, `a >= b+c`).
            if n <= 4 {
                for d1 in 0..n {
                    for d2 in (d1 + 1)..n {
                        for dir in [-1.0, 1.0] {
                            let mut cand = x.clone();
                            cand[d1] += dir * step;
                            cand[d2] -= dir * step;
                            if !project(&mut cand) {
                                continue;
                            }
                            if let Some(cv) = eval_pt(&cand) {
                                let better = if is_ge {
                                    cv < cur_v - 1e-12
                                } else {
                                    cv > cur_v + 1e-12
                                };
                                if better {
                                    x = cand;
                                    cur_v = cv;
                                    improved = true;
                                }
                            }
                        }
                    }
                }
            }
            if !improved {
                step *= 0.5;
                if step < 1e-8 {
                    break;
                }
            }
        }
        best = Some(match best {
            None => cur_v,
            Some(b) => {
                if is_ge {
                    b.min(cur_v)
                } else {
                    b.max(cur_v)
                }
            }
        });
    }
    best
}

/// Factor positive `n = s^2 * d` where `d` is square-free (`s >= 1`, `d >= 1`).
fn square_free_decomp(mut n: i64) -> (i64, i64) {
    let mut s = 1i64;
    let mut f = 2i64;
    while f * f <= n {
        while n % (f * f) == 0 {
            n /= f * f;
            s *= f;
        }
        f += 1;
    }
    (s, n)
}

/// Build canonical exact `Expr` for `coeff * sqrt(d)` (`d >= 1`).
fn build_sqrt_multiple(coeff: BigRational, d: i64) -> Expr {
    if d == 1 {
        return Expr::Num(coeff);
    }
    let rad = Expr::Call("sqrt".to_string(), vec![Expr::int(d)]);
    let one = BigRational::from_integer(BigInt::from(1));
    let neg_one = BigRational::from_integer(BigInt::from(-1));
    if coeff == one {
        rad
    } else if coeff == neg_one {
        Expr::mk_neg(rad)
    } else {
        Expr::mk_mul(Expr::Num(coeff), rad)
    }
}

/// General algebraic number recognizer for candidate tight constants (never trusted without `verify`!):
/// 1. Clean rational `p/q` (`q <= 60`).
/// 2. Pure square-root multiple `(a/b) * sqrt(d)` via `v^2` snapping (`q <= 64`, `d <= 200`).
/// 3. Small-height quadratic irrational `(-B ± k*sqrt(d)) / (2A)` solving `A*v^2 + B*v + C = 0`.
/// 4. Pure cube-root multiple `(p/q)^(1/3)` via `v^3` snapping (`q <= 32`).
fn snap_algebraic_constants(v: f64) -> Vec<Expr> {
    if !v.is_finite() {
        return vec![];
    }
    if v.abs() < 2e-6 {
        return vec![Expr::int(0)];
    }
    // 1. Clean rational first (keep denom <= 100 before `sqrt`/`cbrt` so irrationals like `1/sqrt(3)`
    // are never snapped to convergents like `2131/3691`; larger denoms like `256/3125` are checked after radicals!).
    if let Some(snapped) = snap_rational(v, 100)
        && let Some(sf) = snapped.to_f64()
        && (sf - v).abs() < 1e-7 * (1.0 + v.abs())
    {
        return vec![Expr::Num(snapped)];
    }

    let mut out: Vec<Expr> = Vec::new();

    // 2. Pure square root `r * sqrt(d)` via `v^2`.
    let v2 = v * v;
    if v2 > 1e-8
        && v2 < 1e6
        && let Some(snapped) = snap_rational(v2, 64)
        && let Some(sf) = snapped.to_f64()
        && (sf - v2).abs() < 1e-5 * (1.0 + v2)
        && let (Some(num), Some(den)) = (snapped.numer().to_i64(), snapped.denom().to_i64())
        && num > 0
        && den > 0
        && let Some(prod) = num.checked_mul(den)
    {
        let (s, d) = square_free_decomp(prod);
        if d > 1 && d <= 200 {
            let signed_s = if v < 0.0 { -s } else { s };
            let coeff = BigRational::new(BigInt::from(signed_s), BigInt::from(den));
            out.push(build_sqrt_multiple(coeff, d));
        }
    }

    // 3. Small-height quadratic irrational `A*v^2 + B*v + C = 0`.
    if out.is_empty() {
        let mut best_quad: Option<(i64, Expr)> = None;
        for a in 1..=6i64 {
            for b in -24..=24i64 {
                let c_f = -((a as f64) * v2 + (b as f64) * v);
                if !c_f.is_finite() || c_f.abs() > 36.5 {
                    continue;
                }
                let c = c_f.round() as i64;
                if c == 0 || c.abs() > 36 {
                    continue;
                }
                let resid = ((a as f64) * v2 + (b as f64) * v + (c as f64)).abs();
                let scale = 1.0 + (a as f64) * v2 + (b.abs() as f64) * v.abs();
                if resid >= 1e-5 * scale {
                    continue;
                }
                let disc = b * b - 4 * a * c;
                if disc <= 1 {
                    continue;
                }
                let (k, d) = square_free_decomp(disc);
                if d <= 1 || d > 60 {
                    continue;
                }
                let sqrt_d = (d as f64).sqrt();
                for sign in [-1i64, 1i64] {
                    let root = (-(b as f64) + ((sign * k) as f64) * sqrt_d) / (2.0 * a as f64);
                    if (root - v).abs() < 1e-5 * (1.0 + v.abs()) {
                        let height = a + b.abs() + c.abs();
                        if best_quad.as_ref().is_none_or(|(h, _)| height < *h) {
                            let rat_part = BigRational::new(BigInt::from(-b), BigInt::from(2 * a));
                            let rad_coeff =
                                BigRational::new(BigInt::from(sign * k), BigInt::from(2 * a));
                            let expr = if rat_part.is_zero() {
                                build_sqrt_multiple(rad_coeff, d)
                            } else if rad_coeff.is_positive() {
                                Expr::mk_add(Expr::Num(rat_part), build_sqrt_multiple(rad_coeff, d))
                            } else {
                                Expr::mk_sub(
                                    Expr::Num(rat_part),
                                    build_sqrt_multiple(-rad_coeff, d),
                                )
                            };
                            best_quad = Some((height, expr));
                        }
                    }
                }
            }
        }
        if let Some((_, expr)) = best_quad {
            out.push(expr);
        }
    }

    // 4. Pure cube root `(p/q)^(1/3)` via `v^3`.
    if out.is_empty() && v > 1e-3 {
        let v3 = v * v * v;
        if v3 < 1e5
            && let Some(snapped) = snap_rational(v3, 32)
            && let Some(sf) = snapped.to_f64()
            && (sf - v3).abs() < 1e-5 * (1.0 + v3)
            && snapped.is_positive()
        {
            out.push(Expr::mk_pow(
                Expr::Num(snapped),
                Expr::Num(BigRational::new(BigInt::from(1), BigInt::from(3))),
            ));
        }
    }

    // 5. Fallback high-denominator rational (e.g., `1/2401`, `256/3125`) only when no radical matched!
    if out.is_empty()
        && let Some(snapped) = snap_rational(v, 5000)
        && let Some(sf) = snapped.to_f64()
        && (sf - v).abs() < 1e-9 * (1.0 + v.abs())
    {
        out.push(Expr::Num(snapped));
    }

    out
}

/// A strategy can propose any certificate. Only the kernel can accept it.
fn checked_proof(
    strategy: &dyn Strategy,
    problem: &Problem,
    config: &ProverConfig,
) -> Option<verify::ProofCert> {
    let SolveOutcome::Proved(cert) = strategy.solve(problem, config) else {
        return None;
    };
    problem
        .check_proof(&cert, expr::PolyLimits::default())
        .ok()?;
    Some(cert)
}

/// Search only after the bound is proved. A failed probe says nothing about sharpness.
fn attainment_grid(p: &Problem) -> Option<BTreeMap<String, BigRational>> {
    let n = p.variables.len();
    if n == 0 || n > 6 {
        return None;
    }
    let values = [
        (0, 1),
        (1, 1),
        (-1, 1),
        (1, 2),
        (2, 1),
        (1, 3),
        (3, 1),
        (1, 4),
        (-2, 1),
        (1, 5),
    ];
    for (a, b) in values {
        for exceptional in 0..=n {
            if crate::search::deadline_exceeded() {
                return None;
            }
            let pt = p
                .variables
                .iter()
                .enumerate()
                .map(|(i, x)| {
                    let v = if i == exceptional {
                        BigRational::from_integer(1.into())
                    } else {
                        BigRational::new(a.into(), b.into())
                    };
                    (x.clone(), v)
                })
                .collect();
            if verify::verify_attainment(p, &pt) {
                return Some(pt);
            }
        }
    }
    None
}

/// Solve a `bound` discovery problem where `goal` has unknown symbol `C` on the RHS
/// (e.g., `a/(b+c) + b/(c+a) + c/(a+b) >= C`).
pub fn solve_bound(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
) -> BoundOutcome {
    let _deadline = crate::search::DeadlineGuard::enter(config.timeout);
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return BoundOutcome {
            constant: None,
            proof: None,
            witness: None,
            evidence: EvidenceLevel::Unknown,
            reason: Some("transcendental_unsupported".to_string()),
        };
    }

    let is_ge = matches!(problem.goal.op, RelOp::Ge | RelOp::Gt);
    let n = problem.variables.len();
    let mut trial_points: Vec<Vec<BigRational>> = Vec::new();
    let r = |num: i64, den: i64| BigRational::new(BigInt::from(num), BigInt::from(den));
    let n_i = n.max(1) as i64;
    for k in [1i64, 2, 3, 4, n_i, 2 * n_i] {
        trial_points.push(vec![r(k, n_i); n]);
    }
    for (num, den) in [(1i64, 2i64), (3, 2), (2, 3), (3, 4), (1, 4)] {
        trial_points.push(vec![r(num, den); n]);
    }
    for k in [0i64, -1, 1, 2, 3] {
        trial_points.push(vec![r(k, 1); n]);
    }
    if n == 3 {
        trial_points.push(vec![r(2, 1), r(1, 1), r(1, 1)]);
        trial_points.push(vec![r(1, 1), r(2, 1), r(1, 1)]);
        trial_points.push(vec![r(1, 1), r(1, 1), r(2, 1)]);
    }
    for c in [1i64, 2, 3, 4] {
        if n >= 1 {
            let mut p1 = vec![r(0, 1); n];
            p1[0] = r(c, 1);
            trial_points.push(p1);
        }
        if n >= 2 {
            let mut p2 = vec![r(0, 1); n];
            p2[0] = r(c, 2);
            p2[1] = r(c, 2);
            trial_points.push(p2);
            let mut p3 = vec![r(0, 1); n];
            p3[0] = r(c, 1);
            p3[1] = r(c, 1);
            trial_points.push(p3);
        }
    }

    type BoundCandidate = (Expr, f64, Option<BTreeMap<String, BigRational>>);
    let mut candidates: Vec<BoundCandidate> = Vec::new();
    let push_candidate = |cands: &mut Vec<BoundCandidate>,
                          expr: Expr,
                          val: f64,
                          witness: Option<BTreeMap<String, BigRational>>| {
        if !val.is_finite() {
            return;
        }
        if let Some(existing) = cands.iter_mut().find(|(ex, ev, _)| {
            if let (Some(a), Some(b)) = (
                Algebraic::from_constant_expr(ex),
                Algebraic::from_constant_expr(&expr),
            ) && let Some(ord) = a.compare(&b)
            {
                return ord == Ordering::Equal;
            }
            (*ev - val).abs() < 1e-7
        }) {
            // Prefer witness-backed or rational candidate if same numerical value.
            if existing.2.is_none() && witness.is_some() {
                existing.2 = witness;
            }
            if !matches!(existing.0, Expr::Num(_)) && matches!(expr, Expr::Num(_)) {
                existing.0 = expr;
            }
            return;
        }
        cands.push((expr, val, witness));
    };

    for raw in trial_points {
        let pt: BTreeMap<String, BigRational> =
            problem.variables.iter().cloned().zip(raw).collect();
        let feasible = problem.assumptions.iter().all(|a| {
            let (Ok(lv), Ok(rv)) = (a.lhs.eval_rational(&pt), a.rhs.eval_rational(&pt)) else {
                return false;
            };
            match a.op {
                RelOp::Eq => lv == rv,
                RelOp::Ge => lv >= rv,
                RelOp::Gt => lv > rv,
                RelOp::Le => lv <= rv,
                RelOp::Lt => lv < rv,
                RelOp::Ne => lv != rv,
            }
        });
        if !feasible {
            continue;
        }
        if let Ok(c_val) = problem.goal.lhs.eval_rational(&pt)
            && let Some(cf) = c_val.to_f64()
        {
            push_candidate(&mut candidates, Expr::Num(c_val), cf, Some(pt));
        } else {
            // Exact rational eval failed (e.g., `lhs` contains `sqrt(...)`): evaluate in f64 and snap algebraically!
            let pt_f64: Option<BTreeMap<String, f64>> = pt
                .iter()
                .map(|(k, v)| v.to_f64().map(|vf| (k.clone(), vf)))
                .collect();
            if let Some(env_f64) = pt_f64
                && let Some(val_f64) = problem.goal.lhs.eval_f64(&env_f64)
            {
                for expr_c in snap_algebraic_constants(val_f64) {
                    if let Some(cf) = expr_c.eval_f64(&BTreeMap::new()) {
                        push_candidate(&mut candidates, expr_c, cf, Some(pt.clone()));
                    }
                }
            }
        }
    }

    // Also run multi-start numerical optimizer once to discover tight rational or algebraic irrational constants!
    let num_opt = numerical_opt_bound(problem, is_ge);
    if let Some(opt_v) = num_opt {
        for expr_c in snap_algebraic_constants(opt_v) {
            if let Some(cf) = expr_c.eval_f64(&BTreeMap::new()) {
                push_candidate(&mut candidates, expr_c, cf, None);
            }
        }
    }

    // Sort so tightest constant (smallest for `>=`, largest for `<=`) is tried first, cap to top 2!
    if is_ge {
        candidates.sort_by(|a, b| a.1.total_cmp(&b.1));
    } else {
        candidates.sort_by(|a, b| b.1.total_cmp(&a.1));
    }
    candidates.truncate(2);

    for (cand_expr, cf, witness) in candidates {
        // Guard against proving a loose bound when numerical optimizer found a strictly tighter value!
        // Never discard a witness-backed candidate (since a verified feasible witness proves the true
        // optimum is at least as extreme as `cf`).
        if witness.is_none()
            && let Some(opt_v) = num_opt
        {
            let is_loose = if is_ge {
                cf < opt_v - 1e-3
            } else {
                cf > opt_v + 1e-3
            };
            if is_loose {
                continue;
            }
        }
        // Canonicalize `cand_expr` identically to `bench replay` (rational -> `Expr::Num`,
        // irrational -> parsed AST) so `solve_bound` and `bench replay` see the exact same AST.
        let cand_expr = expr::parse(&cand_expr.to_string())
            .ok()
            .map(|e| {
                e.eval_rational(&BTreeMap::new())
                    .map(Expr::Num)
                    .unwrap_or(e)
            })
            .unwrap_or(cand_expr);
        let mut sub = BTreeMap::new();
        sub.insert("C".to_string(), cand_expr.clone());
        let inst_problem = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: problem.goal.lhs.substitute(&sub),
                op: problem.goal.op,
                rhs: problem.goal.rhs.substitute(&sub),
            },
        };
        if let Some(cert) = checked_proof(strategy, &inst_problem, config) {
            let verified_witness = witness
                .filter(|pt| {
                    is_exact_equality_witness(problem, &cand_expr, pt)
                        && verify::verify_attainment(&inst_problem, pt)
                })
                .or_else(|| attainment_grid(&inst_problem));
            return BoundOutcome {
                constant: Some(cand_expr),
                proof: Some(cert),
                witness: verified_witness,
                evidence: EvidenceLevel::Proved,
                reason: None,
            };
        }
    }

    BoundOutcome {
        constant: None,
        proof: None,
        witness: None,
        evidence: EvidenceLevel::Unknown,
        reason: Some("bound_not_proved".to_string()),
    }
}

/// Propose up to 2 canonicalized candidate sharp constants `C*` for a `bound` task
/// using feasible witnesses + multi-start numerical optimization + algebraic snapping
/// (never trusted without an independent L0 `ProofCert`!).
pub fn propose_bound_candidates(problem: &Problem) -> Vec<String> {
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return vec![];
    }
    let is_ge = matches!(problem.goal.op, RelOp::Ge | RelOp::Gt);
    let n = problem.variables.len();
    let mut trial_points: Vec<Vec<BigRational>> = Vec::new();
    let r = |num: i64, den: i64| BigRational::new(BigInt::from(num), BigInt::from(den));
    let n_i = n.max(1) as i64;
    for k in [1i64, 2, 3, 4, n_i, 2 * n_i] {
        trial_points.push(vec![r(k, n_i); n]);
    }
    for (num, den) in [(1i64, 2i64), (3, 2), (2, 3), (3, 4), (1, 4)] {
        trial_points.push(vec![r(num, den); n]);
    }
    for k in [0i64, -1, 1, 2, 3] {
        trial_points.push(vec![r(k, 1); n]);
    }
    if n == 3 {
        trial_points.push(vec![r(2, 1), r(1, 1), r(1, 1)]);
        trial_points.push(vec![r(1, 1), r(2, 1), r(1, 1)]);
        trial_points.push(vec![r(1, 1), r(1, 1), r(2, 1)]);
    }
    for c in [1i64, 2, 3, 4] {
        if n >= 1 {
            let mut p1 = vec![r(0, 1); n];
            p1[0] = r(c, 1);
            trial_points.push(p1);
        }
        if n >= 2 {
            let mut p2 = vec![r(0, 1); n];
            p2[0] = r(c, 2);
            p2[1] = r(c, 2);
            trial_points.push(p2);
            let mut p3 = vec![r(0, 1); n];
            p3[0] = r(c, 1);
            p3[1] = r(c, 1);
            trial_points.push(p3);
        }
    }

    type BoundCand = (Expr, f64, bool);
    let mut candidates: Vec<BoundCand> = Vec::new();
    let push_cand = |cands: &mut Vec<BoundCand>, expr: Expr, val: f64, has_witness: bool| {
        if !val.is_finite() {
            return;
        }
        if let Some(existing) = cands.iter_mut().find(|(ex, ev, _)| {
            if let (Some(a), Some(b)) = (
                Algebraic::from_constant_expr(ex),
                Algebraic::from_constant_expr(&expr),
            ) && let Some(ord) = a.compare(&b)
            {
                return ord == Ordering::Equal;
            }
            (*ev - val).abs() < 1e-7
        }) {
            if !existing.2 && has_witness {
                existing.2 = true;
            }
            if !matches!(existing.0, Expr::Num(_)) && matches!(expr, Expr::Num(_)) {
                existing.0 = expr;
            }
            return;
        }
        cands.push((expr, val, has_witness));
    };

    for raw in trial_points {
        let pt: BTreeMap<String, BigRational> =
            problem.variables.iter().cloned().zip(raw).collect();
        let feasible = problem.assumptions.iter().all(|a| {
            let (Ok(lv), Ok(rv)) = (a.lhs.eval_rational(&pt), a.rhs.eval_rational(&pt)) else {
                return false;
            };
            match a.op {
                RelOp::Eq => lv == rv,
                RelOp::Ge => lv >= rv,
                RelOp::Gt => lv > rv,
                RelOp::Le => lv <= rv,
                RelOp::Lt => lv < rv,
                RelOp::Ne => lv != rv,
            }
        });
        if !feasible {
            continue;
        }
        if let Ok(c_val) = problem.goal.lhs.eval_rational(&pt)
            && let Some(cf) = c_val.to_f64()
        {
            push_cand(&mut candidates, Expr::Num(c_val), cf, true);
        } else {
            let pt_f64: Option<BTreeMap<String, f64>> = pt
                .iter()
                .map(|(k, v)| v.to_f64().map(|vf| (k.clone(), vf)))
                .collect();
            if let Some(env_f64) = pt_f64
                && let Some(val_f64) = problem.goal.lhs.eval_f64(&env_f64)
            {
                for expr_c in snap_algebraic_constants(val_f64) {
                    if let Some(cf) = expr_c.eval_f64(&BTreeMap::new()) {
                        push_cand(&mut candidates, expr_c, cf, true);
                    }
                }
            }
        }
    }

    let num_opt = numerical_opt_bound(problem, is_ge);
    if let Some(opt_v) = num_opt {
        for expr_c in snap_algebraic_constants(opt_v) {
            if let Some(cf) = expr_c.eval_f64(&BTreeMap::new()) {
                push_cand(&mut candidates, expr_c, cf, false);
            }
        }
    }
    if is_ge {
        candidates.sort_by(|a, b| a.1.total_cmp(&b.1));
    } else {
        candidates.sort_by(|a, b| b.1.total_cmp(&a.1));
    }
    candidates.truncate(2);

    let mut out = Vec::new();
    for (cand_expr, cf, has_witness) in candidates {
        if !has_witness && let Some(opt_v) = num_opt {
            let is_loose = if is_ge {
                cf < opt_v - 1e-3
            } else {
                cf > opt_v + 1e-3
            };
            if is_loose {
                continue;
            }
        }
        let canon = expr::parse(&cand_expr.to_string())
            .ok()
            .map(|e| {
                e.eval_rational(&BTreeMap::new())
                    .map(Expr::Num)
                    .unwrap_or(e)
            })
            .unwrap_or(cand_expr);
        out.push(canon.to_string());
    }
    out
}

/// Fast numerical check for whether equality `lhs == rhs` is attained (or nearly attained,
/// including at irrational points like `1/sqrt(3)`) on the feasible domain, so `solve_relation`
/// does not waste seconds trying to prove an impossible strict `>` or `<`!
fn has_near_equality_point(problem: &Problem) -> bool {
    let diff_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: Expr::mk_sub(problem.goal.lhs.clone(), problem.goal.rhs.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        },
    };
    // Check `min (lhs - rhs)` when `lhs >= rhs` is proved, or `max (lhs - rhs)` when `lhs <= rhs` is proved.
    let is_ge = matches!(problem.goal.op, RelOp::Ge | RelOp::Gt);
    if let Some(opt_diff) = numerical_opt_bound_with_min(&diff_prob, is_ge, 1e-4)
        && opt_diff.abs() < 1e-5
    {
        return true;
    }
    false
}

/// Solve a `relation` prediction task between `problem.goal.lhs` and `problem.goal.rhs`.
pub fn solve_relation(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
) -> RelationOutcome {
    let _deadline = crate::search::DeadlineGuard::enter(config.timeout);
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return RelationOutcome {
            relation: None,
            evidence: EvidenceLevel::Unknown,
            proofs: vec![],
            counterexamples: vec![],
            reason: Some("transcendental_unsupported".to_string()),
        };
    }

    let make_prob = |op: RelOp| Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: problem.goal.lhs.clone(),
            op,
            rhs: problem.goal.rhs.clone(),
        },
    };

    // 1. Test equality `=`.
    if let Some(cert) = checked_proof(strategy, &make_prob(RelOp::Eq), config) {
        return RelationOutcome {
            relation: Some("=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![cert],
            counterexamples: vec![],
            reason: None,
        };
    }

    // 2. Test `>=` (and upgrade to strict `>` if no equality point exists and `Gt` is proved!).
    let ge_prob = make_prob(RelOp::Ge);
    if let Some(ge_cert) = checked_proof(strategy, &ge_prob, config) {
        let gt_prob = make_prob(RelOp::Gt);
        if let Some(gt_cert) =
            crate::rad_lower::prove_strict_2var_sqrt_amgm(&gt_prob, expr::PolyLimits::default())
            && verify::verify_proof(&gt_prob, &gt_cert, expr::PolyLimits::default()).is_ok()
        {
            return RelationOutcome {
                relation: Some(">".to_string()),
                evidence: EvidenceLevel::Proved,
                proofs: vec![gt_cert],
                counterexamples: vec![],
                reason: None,
            };
        }
        if !has_near_equality_point(&gt_prob)
            && find_counterexample(&gt_prob, 256).is_none()
            && let Some(gt_cert) = checked_proof(strategy, &gt_prob, config)
        {
            return RelationOutcome {
                relation: Some(">".to_string()),
                evidence: EvidenceLevel::Proved,
                proofs: vec![gt_cert],
                counterexamples: vec![],
                reason: None,
            };
        }
        return RelationOutcome {
            relation: Some(">=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![ge_cert],
            counterexamples: vec![],
            reason: None,
        };
    }

    // 3. Test `<=` (and upgrade to strict `<` if no equality point exists and `Lt` is proved!).
    let le_prob = make_prob(RelOp::Le);
    if let Some(le_cert) = checked_proof(strategy, &le_prob, config) {
        let lt_prob = make_prob(RelOp::Lt);
        if let Some(lt_cert) =
            crate::rad_lower::prove_strict_2var_sqrt_amgm(&lt_prob, expr::PolyLimits::default())
            && verify::verify_proof(&lt_prob, &lt_cert, expr::PolyLimits::default()).is_ok()
        {
            return RelationOutcome {
                relation: Some("<".to_string()),
                evidence: EvidenceLevel::Proved,
                proofs: vec![lt_cert],
                counterexamples: vec![],
                reason: None,
            };
        }
        if !has_near_equality_point(&lt_prob)
            && find_counterexample(&lt_prob, 256).is_none()
            && let Some(lt_cert) = checked_proof(strategy, &lt_prob, config)
        {
            return RelationOutcome {
                relation: Some("<".to_string()),
                evidence: EvidenceLevel::Proved,
                proofs: vec![lt_cert],
                counterexamples: vec![],
                reason: None,
            };
        }
        return RelationOutcome {
            relation: Some("<=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![le_cert],
            counterexamples: vec![],
            reason: None,
        };
    }

    // 4. If both `>=` and `<=` have exact counterexamples, then `lhs` and `rhs` are provably incomparable!
    if let (Some(ce_ge), Some(ce_le)) = (
        find_counterexample(&ge_prob, config.max_counterexample_samples),
        find_counterexample(&le_prob, config.max_counterexample_samples),
    ) {
        return RelationOutcome {
            relation: Some("incomparable".to_string()),
            evidence: EvidenceLevel::Disproved,
            proofs: vec![],
            counterexamples: vec![ce_ge, ce_le],
            reason: None,
        };
    }

    RelationOutcome {
        relation: None,
        evidence: EvidenceLevel::Unknown,
        proofs: vec![],
        counterexamples: vec![],
        reason: Some("relation_undetermined".to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    struct InvalidStrategy;
    impl Strategy for InvalidStrategy {
        fn name(&self) -> &'static str {
            "invalid"
        }
        fn solve(&self, _: &Problem, _: &ProverConfig) -> SolveOutcome {
            SolveOutcome::Proved(verify::ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: None,
                steps: vec![verify::L0Rule::ConstZero],
                denom_guards: vec![],
                conclusion: 0,
            })
        }
    }
    #[test]
    fn rejects_unverified_relation() -> Result<(), Box<dyn std::error::Error>> {
        let p = Problem {
            variables: vec!["x".into()],
            assumptions: vec![],
            goal: expr::parse_relation("x^2 >= 0")?,
        };
        let outcome = solve_relation(&p, &InvalidStrategy, &ProverConfig::default());
        assert_eq!(outcome.evidence, EvidenceLevel::Unknown);
        assert!(outcome.proofs.is_empty());
        Ok(())
    }
}
