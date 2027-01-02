//! Discovery engines:
//! - `bound`: find tightest constant `C*` via canonical witnesses + multi-start numerical
//!   optimization + rational snapping, prove the bound via L0. Tightness needs separate evidence.
//! - `relation`: determine exact relation (`=`, `>`, `>=`, `<`, `<=`, or `incomparable`)
//!   backed by L0 proofs or exact counterexamples.

use crate::counterexample::{find_counterexample, snap_rational};
use crate::sos::prove_domain_obligation;
use crate::strategy::{BoundOutcome, ProverConfig, RelationOutcome, SolveOutcome, Strategy};
use expr::{Algebraic, Expr, Monomial, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proof::CertBuilder;
use proof::relocate::shift_rule;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use verify::{EvidenceLevel, L0Rule, Problem, ProofCert, verify_proof};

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
    let mut lower_bounds: Vec<Option<f64>> = vec![None; n];
    let mut upper_bounds: Vec<Option<f64>> = vec![None; n];
    let mut sum_target: Option<f64> = None;
    let mut prod_target: Option<f64> = None;
    let mut sq_target: Option<f64> = None;
    let mut e2_target: Option<f64> = None;
    let mut generic_eq: Option<&Relation> = None;

    let var_idx: BTreeMap<&str, usize> = problem
        .variables
        .iter()
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();
    let lim = PolyLimits::default();
    let mut sym_sum_poly = Poly::zero();
    let mut sym_prod_poly = Poly::one();
    let mut sym_sq_poly = Poly::zero();
    let mut sym_e2_poly = Poly::zero();
    for i in 0..n {
        let vi = Poly::var(&problem.variables[i]);
        if let Ok(s) = sym_sum_poly.add(&vi, lim) {
            sym_sum_poly = s;
        }
        if let Ok(p) = sym_prod_poly.mul(&vi, lim) {
            sym_prod_poly = p;
        }
        if let Ok(v2) = vi.pow(2, lim)
            && let Ok(sq) = sym_sq_poly.add(&v2, lim)
        {
            sym_sq_poly = sq;
        }
        for vj in problem.variables.iter().take(n).skip(i + 1) {
            if let Ok(ij) = vi.mul(&Poly::var(vj), lim)
                && let Ok(e2) = sym_e2_poly.add(&ij, lim)
            {
                sym_e2_poly = e2;
            }
        }
    }

    for a in &problem.assumptions {
        // Detect general per-variable box bounds `x_i >= L`, `x_i > L`, `x_i <= U`, `x_i < U`
        // (and flipped `L <= x_i`, `U >= x_i`).
        let mut matched_box = false;
        if let (Expr::Var(v), Ok(c)) = (&a.lhs, a.rhs.eval_rational(&BTreeMap::new()))
            && let (Some(&idx), Some(cf)) = (var_idx.get(v.as_str()), c.to_f64())
        {
            match a.op {
                RelOp::Gt => {
                    if cf == 0.0 {
                        is_pos = true;
                    }
                    lower_bounds[idx] =
                        Some(lower_bounds[idx].map_or(cf + min_pos, |p| p.max(cf + min_pos)));
                    matched_box = true;
                }
                RelOp::Ge => {
                    if cf == 0.0 {
                        is_nonneg = true;
                    }
                    lower_bounds[idx] = Some(lower_bounds[idx].map_or(cf, |p| p.max(cf)));
                    matched_box = true;
                }
                RelOp::Lt => {
                    upper_bounds[idx] =
                        Some(upper_bounds[idx].map_or(cf - min_pos, |p| p.min(cf - min_pos)));
                    matched_box = true;
                }
                RelOp::Le => {
                    upper_bounds[idx] = Some(upper_bounds[idx].map_or(cf, |p| p.min(cf)));
                    matched_box = true;
                }
                _ => {}
            }
        } else if let (Ok(c), Expr::Var(v)) = (a.lhs.eval_rational(&BTreeMap::new()), &a.rhs)
            && let (Some(&idx), Some(cf)) = (var_idx.get(v.as_str()), c.to_f64())
        {
            match a.op {
                RelOp::Lt => {
                    if cf == 0.0 {
                        is_pos = true;
                    }
                    lower_bounds[idx] =
                        Some(lower_bounds[idx].map_or(cf + min_pos, |p| p.max(cf + min_pos)));
                    matched_box = true;
                }
                RelOp::Le => {
                    if cf == 0.0 {
                        is_nonneg = true;
                    }
                    lower_bounds[idx] = Some(lower_bounds[idx].map_or(cf, |p| p.max(cf)));
                    matched_box = true;
                }
                RelOp::Gt => {
                    upper_bounds[idx] =
                        Some(upper_bounds[idx].map_or(cf - min_pos, |p| p.min(cf - min_pos)));
                    matched_box = true;
                }
                RelOp::Ge => {
                    upper_bounds[idx] = Some(upper_bounds[idx].map_or(cf, |p| p.min(cf)));
                    matched_box = true;
                }
                _ => {}
            }
        }
        if matched_box {
            continue;
        }
        match a.op {
            RelOp::Eq => {
                let mut matched_eq = false;
                if !a.lhs.has_radicals()
                    && !a.rhs.has_radicals()
                    && a.lhs.denominators().is_empty()
                    && a.rhs.denominators().is_empty()
                    && let (Ok(pl), Ok(pr)) =
                        (Poly::from_expr(&a.lhs, lim), Poly::from_expr(&a.rhs, lim))
                    && let Ok(diff) = pl.sub(&pr, lim)
                {
                    let const_c = diff
                        .terms()
                        .get(&Monomial::one())
                        .cloned()
                        .unwrap_or_else(BigRational::zero);
                    if !const_c.is_zero() {
                        let (norm, k_rat) = if const_c.is_negative() {
                            (diff.clone(), -const_c)
                        } else {
                            (diff.neg(), const_c)
                        };
                        if let Ok(s_poly) = norm.add(&Poly::constant(k_rat.clone()), lim)
                            && let Some(kf) = k_rat.to_f64()
                            && kf > 0.0
                        {
                            if s_poly == sym_sum_poly {
                                sum_target = Some(kf);
                                matched_eq = true;
                            } else if s_poly == sym_prod_poly {
                                prod_target = Some(kf);
                                matched_eq = true;
                            } else if s_poly == sym_sq_poly {
                                sq_target = Some(kf);
                                matched_eq = true;
                            } else if n >= 2 && s_poly == sym_e2_poly {
                                e2_target = Some(kf);
                                matched_eq = true;
                            }
                        }
                    }
                }
                if !matched_eq && generic_eq.is_none() {
                    generic_eq = Some(a);
                }
            }
            RelOp::Ge | RelOp::Le => {
                let mut vars = a.lhs.free_vars();
                vars.extend(a.rhs.free_vars());
                if vars.len() >= 2 && generic_eq.is_none() {
                    generic_eq = Some(a);
                }
            }
            _ => {}
        }
    }
    let has_box = lower_bounds
        .iter()
        .zip(&upper_bounds)
        .all(|(l, u)| l.is_some() && u.is_some());

    let eval_eq_scaled = |eq: &Relation, vals: &[f64], t: f64| -> Option<f64> {
        let env: BTreeMap<String, f64> = problem
            .variables
            .iter()
            .cloned()
            .zip(vals.iter().map(|v| v * t))
            .collect();
        Some(eq.lhs.eval_f64(&env)? - eq.rhs.eval_f64(&env)?)
    };

    let clamp_box = |vals: &mut [f64]| {
        for (i, v) in vals.iter_mut().enumerate() {
            if let Some(lo) = lower_bounds[i] {
                *v = v.max(lo);
            } else if is_pos {
                *v = v.max(min_pos);
            } else if is_nonneg {
                *v = v.max(0.0);
            }
            if let Some(hi) = upper_bounds[i] {
                *v = v.min(hi);
            }
        }
    };

    let project = |vals: &mut [f64]| -> bool {
        clamp_box(vals);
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
        } else if let Some(k) = e2_target {
            let mut e2 = 0.0;
            for i in 0..n {
                for j in (i + 1)..n {
                    e2 += vals[i] * vals[j];
                }
            }
            if e2 <= 1e-12 {
                return false;
            }
            let sc = (k / e2).sqrt();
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
                    }
                    clamp_box(vals);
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

    // Seed box corners and face centers when all variables have explicit box bounds `[L_i, U_i]`.
    if has_box && n <= 4 {
        for mask in 0..(1usize << n) {
            let mut corner = Vec::with_capacity(n);
            for i in 0..n {
                let lo = lower_bounds[i].unwrap_or(0.0);
                let hi = upper_bounds[i].unwrap_or(1.0);
                corner.push(if (mask >> i) & 1 == 0 { lo } else { hi });
            }
            if eval_pt(&corner).is_some() {
                feasible_starts.push(corner);
            }
        }
        // Also seed interior-on-face points (e.g. `(2/3, 0, 1)` on `[0, 1]^3`).
        if n == 3 {
            for free_d in 0..3 {
                for mask in 0..4usize {
                    let mut pt = vec![0.0; 3];
                    let mut bit = 0;
                    for d in 0..3 {
                        let lo = lower_bounds[d].unwrap_or(0.0);
                        let hi = upper_bounds[d].unwrap_or(1.0);
                        if d == free_d {
                            pt[d] = lo + 0.65 * (hi - lo);
                        } else {
                            pt[d] = if (mask >> bit) & 1 == 0 { lo } else { hi };
                            bit += 1;
                        }
                    }
                    if eval_pt(&pt).is_some() {
                        feasible_starts.push(pt);
                    }
                }
            }
        }
    }

    // Collect up to 28 feasible starting points via fast rejection sampling (up to 400 attempts),
    // including symmetric, small-scale (`0.01..1.0` for `a+b <= 1`, `x^3+y^3 <= x-y`), and
    // near-boundary seeds (for asymmetric extrema like `(4/5, 1/5, 0)` on `a+b+c = 1`).
    let target_starts = feasible_starts.len().saturating_add(24).min(40);
    for attempt in 0..400 {
        if feasible_starts.len() >= target_starts {
            break;
        }
        let mut x: Vec<f64> = (0..n)
            .map(|i| {
                let u = rng.next_f64();
                if let (Some(lo), Some(hi)) = (lower_bounds[i], upper_bounds[i]) {
                    lo + (hi - lo) * (0.05 + 0.9 * u)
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
            // 3. Pairwise opposite moves (slides smoothly along `a+b <= 1`, `a+b+c = 1`, `a >= b+c`)
            //    and multiplicative moves (slides smoothly along `a*b*c = K`).
            if n <= 4 {
                for d1 in 0..n {
                    for d2 in (d1 + 1)..n {
                        for dir in [-1.0, 1.0] {
                            let mut cand = x.clone();
                            cand[d1] += dir * step;
                            cand[d2] -= dir * step;
                            if project(&mut cand)
                                && let Some(cv) = eval_pt(&cand)
                            {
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
                            if prod_target.is_some() && x[d1] > min_pos && x[d2] > min_pos {
                                let fac = (1.0 + dir * step * 0.5).max(0.1);
                                let mut mcand = x.clone();
                                mcand[d1] *= fac;
                                mcand[d2] /= fac;
                                if project(&mut mcand)
                                    && let Some(cv) = eval_pt(&mcand)
                                {
                                    let better = if is_ge {
                                        cv < cur_v - 1e-12
                                    } else {
                                        cv > cur_v + 1e-12
                                    };
                                    if better {
                                        x = mcand;
                                        cur_v = cv;
                                        improved = true;
                                    }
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

    // Nelder-Mead projected simplex polish (f64 search only!) starting from the best coordinate-descent
    // solution to resolve curved-ridge and asymmetric optima to ~1e-11 before algebraic snapping.
    if (2..=5).contains(&n) && best.is_some() {
        // Re-collect top 3 distinct feasible starts from a quick seeded pass (incl. simplex edge points).
        let mut nm_seeds: Vec<(f64, Vec<f64>)> = Vec::new();
        let mut extra_pts: Vec<Vec<f64>> = Vec::new();
        if is_pos || is_nonneg {
            if n == 3 {
                extra_pts.push(vec![0.8, 0.2, min_pos.max(1e-5)]);
                extra_pts.push(vec![0.5, 0.5, min_pos.max(1e-5)]);
                extra_pts.push(vec![0.2, 0.8, min_pos.max(1e-5)]);
                extra_pts.push(vec![0.95, 0.05, min_pos.max(1e-5)]);
            } else if n == 2 {
                extra_pts.push(vec![0.95, 0.05]);
                extra_pts.push(vec![0.05, 0.95]);
                extra_pts.push(vec![0.75, 0.25]);
            }
        }
        for mut pt in extra_pts {
            if project(&mut pt)
                && let Some(v) = eval_pt(&pt)
                && v.is_finite()
            {
                nm_seeds.push((v, pt));
            }
        }
        for _ in 0..24 {
            let mut pt: Vec<f64> = (0..n)
                .map(|i| {
                    let u = rng.next_f64();
                    if let (Some(lo), Some(hi)) = (lower_bounds[i], upper_bounds[i]) {
                        lo + (hi - lo) * u
                    } else if is_pos || is_nonneg {
                        10.0_f64.powf(u * 2.4 - 1.2)
                    } else {
                        (u - 0.5) * 6.0
                    }
                })
                .collect();
            if project(&mut pt)
                && let Some(v) = eval_pt(&pt)
                && v.is_finite()
            {
                nm_seeds.push((v, pt));
            }
        }
        if is_ge {
            nm_seeds.sort_by(|a, b| a.0.total_cmp(&b.0));
        } else {
            nm_seeds.sort_by(|a, b| b.0.total_cmp(&a.0));
        }
        nm_seeds.truncate(3);

        for (init_v, init_x) in nm_seeds {
            // Build `n + 1` simplex vertices around `init_x`.
            let mut simplex: Vec<(f64, Vec<f64>)> = Vec::with_capacity(n + 1);
            simplex.push((init_v, init_x.clone()));
            for d in 0..n {
                let mut vx = init_x.clone();
                let delta = 0.08 * (1.0 + vx[d].abs());
                vx[d] += delta;
                if !project(&mut vx) || eval_pt(&vx).is_none() {
                    vx = init_x.clone();
                    vx[d] -= delta;
                    if !project(&mut vx) {
                        continue;
                    }
                }
                if let Some(vv) = eval_pt(&vx)
                    && vv.is_finite()
                {
                    simplex.push((vv, vx));
                }
            }
            if simplex.len() < 3 {
                continue;
            }
            let obj = |v: f64| if is_ge { v } else { -v };
            for _iter in 0..60 {
                simplex.sort_by(|a, b| obj(a.0).total_cmp(&obj(b.0)));
                let m = simplex.len();
                let f_best = obj(simplex[0].0);
                let f_worst = obj(simplex[m - 1].0);
                if (f_worst - f_best).abs() < 1e-12 {
                    break;
                }
                // Centroid of all vertices except the worst.
                let mut centroid = vec![0.0f64; n];
                for (_, vx) in &simplex[..m - 1] {
                    for d in 0..n {
                        centroid[d] += vx[d];
                    }
                }
                let inv_cnt = 1.0 / ((m - 1) as f64);
                for c in &mut centroid {
                    *c *= inv_cnt;
                }
                let worst_x = simplex[m - 1].1.clone();
                // Reflection `xr = centroid + (centroid - worst_x)`.
                let mut xr: Vec<f64> = (0..n).map(|d| 2.0 * centroid[d] - worst_x[d]).collect();
                let mut replaced = false;
                if project(&mut xr)
                    && let Some(vr) = eval_pt(&xr)
                    && vr.is_finite()
                {
                    let fr = obj(vr);
                    if fr < f_best {
                        // Expansion `xe = centroid + 2 * (xr - centroid)`.
                        let mut xe: Vec<f64> = (0..n)
                            .map(|d| centroid[d] + 2.0 * (xr[d] - centroid[d]))
                            .collect();
                        if project(&mut xe)
                            && let Some(ve) = eval_pt(&xe)
                            && ve.is_finite()
                            && obj(ve) < fr
                        {
                            simplex[m - 1] = (ve, xe);
                        } else {
                            simplex[m - 1] = (vr, xr);
                        }
                        replaced = true;
                    } else if fr < obj(simplex[m - 2].0) {
                        simplex[m - 1] = (vr, xr);
                        replaced = true;
                    }
                }
                if !replaced {
                    // Contraction `xc = 0.5 * (centroid + worst_x)`.
                    let mut xc: Vec<f64> =
                        (0..n).map(|d| 0.5 * (centroid[d] + worst_x[d])).collect();
                    if project(&mut xc)
                        && let Some(vc) = eval_pt(&xc)
                        && vc.is_finite()
                        && obj(vc) < f_worst
                    {
                        simplex[m - 1] = (vc, xc);
                    } else {
                        // Shrink toward best vertex.
                        let best_x = simplex[0].1.clone();
                        for item in simplex.iter_mut().skip(1) {
                            let mut xs: Vec<f64> =
                                (0..n).map(|d| 0.5 * (best_x[d] + item.1[d])).collect();
                            if project(&mut xs)
                                && let Some(vs) = eval_pt(&xs)
                                && vs.is_finite()
                            {
                                *item = (vs, xs);
                            }
                        }
                    }
                }
            }
            simplex.sort_by(|a, b| obj(a.0).total_cmp(&obj(b.0)));
            let nm_v = simplex[0].0;
            best = Some(match best {
                None => nm_v,
                Some(b) => {
                    if is_ge {
                        b.min(nm_v)
                    } else {
                        b.max(nm_v)
                    }
                }
            });
        }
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
        && let Some(snapped) = snap_rational(v2, 128)
        && let Some(sf) = snapped.to_f64()
        && (sf - v2).abs() < 1e-5 * (1.0 + v2)
        && let (Some(num), Some(den)) = (snapped.numer().to_i64(), snapped.denom().to_i64())
        && num > 0
        && den > 0
        && let Some(prod) = num.checked_mul(den)
    {
        let (s, d) = square_free_decomp(prod);
        if d > 1 && d <= 300 {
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

    // 4. Pure cube root `(p/q)^(1/3)` via `v^3` (tight 1e-7 tol so quadratic irrationals like
    // `(9 - 3*sqrt(3))/2` never falsely match a nearby cube root!).
    if v > 1e-3 {
        let v3 = v * v * v;
        if v3 < 1e6
            && let Some(snapped) = snap_rational(v3, 128)
            && let Some(sf) = snapped.to_f64()
            && (sf - v3).abs() < 1e-7 * (1.0 + v3)
            && snapped.is_positive()
        {
            out.push(Expr::mk_pow(
                Expr::Num(snapped),
                Expr::Num(BigRational::new(BigInt::from(1), BigInt::from(3))),
            ));
        }
    }

    // 4b. Direct linear quadratic-irrational recognizer `r0 + r1 * sqrt(d)` for wider square-free
    // `d` and rational `r0, r1` (handles constants like `1 + 3*sqrt(3)/4`, `(9 - 3*sqrt(3))/2`,
    // `(9*sqrt(2))/4`, etc.). Always check so a bogus `v^2`/`v^3` snap never shadows an exact match.
    {
        let mut best_lin: Option<(i64, Expr)> = None;
        for d in [
            2i64, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30,
        ] {
            let sd = (d as f64).sqrt();
            for q in [1i64, 2, 3, 4, 6, 8, 9, 12, 16] {
                for num in -16..=16i64 {
                    if num == 0 {
                        continue;
                    }
                    let r1_f = (num as f64) / (q as f64);
                    let rem = v - r1_f * sd;
                    if let Some(r0) = snap_rational(rem, 16)
                        && let Some(r0_f) = r0.to_f64()
                        && (r0_f + r1_f * sd - v).abs() < 1e-7 * (1.0 + v.abs())
                    {
                        let r0_h = r0.numer().abs().to_i64().unwrap_or(100)
                            + r0.denom().to_i64().unwrap_or(100);
                        let height = d + q + num.abs() + r0_h;
                        if best_lin.as_ref().is_none_or(|(h, _)| height < *h) {
                            let rad_coeff = BigRational::new(BigInt::from(num), BigInt::from(q));
                            let expr = if r0.is_zero() {
                                build_sqrt_multiple(rad_coeff, d)
                            } else if rad_coeff.is_positive() {
                                Expr::mk_add(Expr::Num(r0), build_sqrt_multiple(rad_coeff, d))
                            } else {
                                Expr::mk_sub(Expr::Num(r0), build_sqrt_multiple(-rad_coeff, d))
                            };
                            best_lin = Some((height, expr));
                        }
                    }
                }
            }
        }
        if let Some((_, expr)) = best_lin {
            out.push(expr);
        }
    }

    // 5. Fallback high-denominator rational (e.g., `1/2401`, `256/3125`) with tight 1e-8 check
    //    only when no simpler algebraic constant matched (so `1405/4443` never shadows `1/sqrt(10)`!).
    if out.is_empty()
        && let Some(snapped) = snap_rational(v, 5000)
        && let Some(sf) = snapped.to_f64()
        && (sf - v).abs() < 1e-8 * (1.0 + v.abs())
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

/// Generate near-boundary 1-var and 2-var degenerate limit seeds (`c -> 0`, `a = b, c -> 0`,
/// `a + b = 1, c -> 0`) and evaluate `problem.goal.lhs` at feasible limit points so `solve_bound`
/// discovers unattained sharp boundary extrema (e.g., `ineqmath_train_44` at `a + b = 1, c -> 0`).
fn degenerate_boundary_limit_values(problem: &Problem) -> Vec<f64> {
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return Vec::new();
    }
    let eps = 1e-8f64;
    let mut pts: Vec<Vec<f64>> = Vec::new();

    // 1-var corner limits: `x_i = s`, others `= eps`.
    let rem_1 = ((n - 1) as f64) * eps;
    for i in 0..n {
        for s in [1.0 - rem_1, 1.0, 2.0, 3.0, n as f64] {
            if s > 0.0 {
                let mut v = vec![eps; n];
                v[i] = s;
                pts.push(v);
            }
        }
    }

    // 2-var pair-equal edge limits: `x_i = x_j = s`, others `= eps`.
    // Include exact surface-projected `s = sqrt(k + eps^2) - eps` for `ab + bc + ca = k` (`k in {1, 3}`).
    let rem_2 = ((n - 2) as f64) * eps;
    let pair_scales = [
        0.5 * (1.0 - rem_2),
        (1.0 + eps * eps).sqrt() - eps,
        (3.0 + eps * eps).sqrt() - eps,
        1.0,
        1.5 - 0.5 * rem_2,
        std::f64::consts::FRAC_1_SQRT_2,
        1.5_f64.sqrt(),
        0.5 * (n as f64 - rem_2),
    ];
    for i in 0..n {
        for j in (i + 1)..n {
            for &s in &pair_scales {
                if s > 0.0 {
                    let mut v = vec![eps; n];
                    v[i] = s;
                    v[j] = s;
                    pts.push(v);
                }
            }
        }
    }

    // Asymmetric 2-var edge limits (`a + b = 1, c -> 0` and `(1, 2, eps)` for `n <= 4`).
    if n <= 4 {
        for i in 0..n {
            for j in 0..n {
                if i == j {
                    continue;
                }
                for t in [0.25, 1.0 / 3.0, 0.75, 0.8] {
                    let s2 = 1.0 - t - rem_2;
                    if s2 > 0.0 {
                        let mut v = vec![eps; n];
                        v[i] = t;
                        v[j] = s2;
                        pts.push(v);
                    }
                }
                let mut v12 = vec![eps; n];
                v12[i] = 1.0;
                v12[j] = 2.0;
                pts.push(v12);
            }
        }
    }

    let mut out: Vec<f64> = Vec::new();
    for raw in pts {
        let env: BTreeMap<String, f64> = problem.variables.iter().cloned().zip(raw).collect();
        let feasible = problem.assumptions.iter().all(|a| {
            let (Some(lv), Some(rv)) = (a.lhs.eval_f64(&env), a.rhs.eval_f64(&env)) else {
                return false;
            };
            if !lv.is_finite() || !rv.is_finite() {
                return false;
            }
            match a.op {
                RelOp::Eq => (lv - rv).abs() < 1e-10 * (1.0 + lv.abs() + rv.abs()),
                RelOp::Ge => lv >= rv - 1e-10,
                RelOp::Gt => lv > rv,
                RelOp::Le => lv <= rv + 1e-10,
                RelOp::Lt => lv < rv,
                RelOp::Ne => (lv - rv).abs() > 1e-10,
            }
        });
        if feasible
            && let Some(val) = problem.goal.lhs.eval_f64(&env)
            && val.is_finite()
        {
            out.push(val);
        }
    }
    out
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

    // Also run multi-start numerical optimizer + 1-var/2-var degenerate boundary limit seeds
    // (`c -> 0`, `a = b, c -> 0`, `a + b = 1, c -> 0`) to discover tight rational or algebraic constants!
    let mut num_opt = numerical_opt_bound(problem, is_ge);
    for bval in degenerate_boundary_limit_values(problem) {
        let snapped = snap_algebraic_constants(bval);
        if !snapped.is_empty() {
            num_opt = Some(match num_opt {
                None => bval,
                Some(prev) => {
                    if is_ge {
                        prev.min(bval)
                    } else {
                        prev.max(bval)
                    }
                }
            });
            for expr_c in snapped {
                if let Some(cf) = expr_c.eval_f64(&BTreeMap::new()) {
                    push_candidate(&mut candidates, expr_c, cf, None);
                }
            }
        }
    }
    if let Some(opt_v) = num_opt {
        for expr_c in snap_algebraic_constants(opt_v) {
            if let Some(cf) = expr_c.eval_f64(&BTreeMap::new()) {
                push_candidate(&mut candidates, expr_c, cf, None);
            }
        }
    }

    // Filter out candidates immediately refuted by exact counterexamples (< 0.2 ms each),
    // then sort TIGHTEST FIRST (largest lower bound for `>=`, smallest upper bound for `<=`)
    // so we never prove a loose trivial bound like `>= 0` when a sharper bound `>= 27` holds!
    candidates.retain(|(cand_expr, _, _)| {
        let mut sub = BTreeMap::new();
        sub.insert("C".to_string(), cand_expr.clone());
        let inst = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: problem.goal.lhs.substitute(&sub),
                op: problem.goal.op,
                rhs: problem.goal.rhs.substitute(&sub),
            },
        };
        find_counterexample(&inst, 256).is_none()
    });
    if is_ge {
        candidates.sort_by(|a, b| b.1.total_cmp(&a.1));
    } else {
        candidates.sort_by(|a, b| a.1.total_cmp(&b.1));
    }
    candidates.truncate(5);

    let num_cands = candidates.len().max(1);
    let total_ms = if config.timeout > 0 {
        config.timeout.saturating_mul(1000)
    } else {
        60_000
    };
    for (cand_idx, (cand_expr, cf, witness)) in candidates.into_iter().enumerate() {
        if crate::search::deadline_exceeded() {
            break;
        }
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
        let cand_budget_ms = if num_cands == 1 {
            total_ms
        } else if cand_idx == 0 {
            (total_ms * 55 / 100).max(3000)
        } else {
            (total_ms / (num_cands as u64)).max(2000)
        };
        let cert_opt = {
            let _cg = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis(cand_budget_ms),
            );
            checked_proof(strategy, &inst_problem, config)
        };
        if let Some(cert) = cert_opt {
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

    let mut num_opt = numerical_opt_bound(problem, is_ge);
    for bval in degenerate_boundary_limit_values(problem) {
        num_opt = Some(match num_opt {
            None => bval,
            Some(prev) => {
                if is_ge {
                    prev.min(bval)
                } else {
                    prev.max(bval)
                }
            }
        });
        for expr_c in snap_algebraic_constants(bval) {
            if let Some(cf) = expr_c.eval_f64(&BTreeMap::new()) {
                push_cand(&mut candidates, expr_c, cf, false);
            }
        }
    }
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
        && opt_diff.abs() < 1e-6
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

    // Fast numerical orientation probe (< 1 ms) so `solve_relation` never wastes the whole
    // time budget trying to prove the wrong direction (`>=` when the true relation is `<=`).
    let diff_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: Expr::mk_sub(problem.goal.lhs.clone(), problem.goal.rhs.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        },
    };
    let min_diff = numerical_opt_bound_with_min(&diff_prob, true, 1e-4);
    let max_diff = numerical_opt_bound_with_min(&diff_prob, false, 1e-4);
    let ge_prob = make_prob(RelOp::Ge);
    let le_prob = make_prob(RelOp::Le);

    // If numerical probe saw both strictly positive and strictly negative feasible points,
    // check exact counterexamples immediately for `incomparable`.
    if let (Some(mn), Some(mx)) = (min_diff, max_diff)
        && mn < -1e-5
        && mx > 1e-5
        && let (Some(ce_ge), Some(ce_le)) = (
            find_counterexample(&ge_prob, config.max_counterexample_samples),
            find_counterexample(&le_prob, config.max_counterexample_samples),
        )
    {
        return RelationOutcome {
            relation: Some("incomparable".to_string()),
            evidence: EvidenceLevel::Disproved,
            proofs: vec![],
            counterexamples: vec![ce_ge, ce_le],
            reason: None,
        };
    }

    let total_ms = if config.timeout > 0 {
        config.timeout.saturating_mul(1000)
    } else {
        60_000
    };
    // 1. Test equality `=` only if numerical probe did not witness a nonzero gap.
    let maybe_eq = match (min_diff, max_diff) {
        (Some(mn), Some(mx)) => mn.abs() < 1e-4 && mx.abs() < 1e-4,
        _ => true,
    };
    if maybe_eq {
        let eq_cert = {
            let _eg = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis((total_ms / 4).clamp(1500, 3000)),
            );
            checked_proof(strategy, &make_prob(RelOp::Eq), config)
        };
        if let Some(cert) = eq_cert {
            return RelationOutcome {
                relation: Some("=".to_string()),
                evidence: EvidenceLevel::Proved,
                proofs: vec![cert],
                counterexamples: vec![],
                reason: None,
            };
        }
    }

    // Decide whether to test `Le` or `Ge` first based on numerical orientation.
    // NEVER rule out a direction purely from approximate `f64` optimization (which can violate
    // non-linear constraints); only skip a direction if an EXACT counterexample refutes it!
    let prefer_le_first = match (min_diff, max_diff) {
        (Some(mn), Some(mx)) => mn < -1e-5 && mx <= 1e-4,
        (Some(mn), None) => mn < -1e-5,
        _ => false,
    };
    let ge_ruled_out = find_counterexample(&ge_prob, 256).is_some();
    let le_ruled_out = find_counterexample(&le_prob, 256).is_some();
    let primary_ms = (total_ms * 75 / 100).max(5000);
    let strict_ms = (total_ms * 40 / 100).max(3000);
    let secondary_ms = (total_ms * 50 / 100).max(3000);

    let try_ge = |budget_ms: u64| -> Option<RelationOutcome> {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let ge_cert = {
            let _g = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis(budget_ms),
            );
            checked_proof(strategy, &ge_prob, config)?
        };
        let gt_prob = make_prob(RelOp::Gt);
        let lim = expr::PolyLimits::default();
        if let Some(gt_cert) = crate::rad_lower::prove_strict_2var_sqrt_amgm(&gt_prob, lim)
            .or_else(|| crate::rad_env::prove_via_radical_squaring(&gt_prob, lim))
            .or_else(|| crate::rad_env::prove_via_cyclic_radical_term_envelope(&gt_prob, lim))
            && verify::verify_proof(&gt_prob, &gt_cert, lim).is_ok()
        {
            return Some(RelationOutcome {
                relation: Some(">".to_string()),
                evidence: EvidenceLevel::Proved,
                proofs: vec![gt_cert],
                counterexamples: vec![],
                reason: None,
            });
        }
        if !has_near_equality_point(&gt_prob) && find_counterexample(&gt_prob, 256).is_none() {
            let gt_opt = {
                let _sg = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(strict_ms),
                );
                crate::subst::prove_via_geom_mean_ratio_param(&gt_prob, strategy, config, lim)
                    .or_else(|| {
                        crate::subst::prove_via_sqrt_var_subst(&gt_prob, strategy, config, lim)
                    })
                    .or_else(|| {
                        crate::subst::prove_via_prod_one_param(
                            &gt_prob,
                            config.max_multiplier_degree,
                            config.max_sos_degree,
                            config.max_sos_vars,
                            lim,
                        )
                    })
                    .or_else(|| {
                        crate::constraint_homog::prove_via_expr_eq_homog(
                            &gt_prob, strategy, config, lim,
                        )
                    })
                    .filter(|c| verify::verify_proof(&gt_prob, c, lim).is_ok())
                    .or_else(|| checked_proof(strategy, &gt_prob, config))
            };
            if let Some(gt_cert) = gt_opt {
                return Some(RelationOutcome {
                    relation: Some(">".to_string()),
                    evidence: EvidenceLevel::Proved,
                    proofs: vec![gt_cert],
                    counterexamples: vec![],
                    reason: None,
                });
            }
        }
        Some(RelationOutcome {
            relation: Some(">=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![ge_cert],
            counterexamples: vec![],
            reason: None,
        })
    };

    let try_le = |budget_ms: u64| -> Option<RelationOutcome> {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let le_cert = {
            let _g = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis(budget_ms),
            );
            checked_proof(strategy, &le_prob, config)?
        };
        let lt_prob = make_prob(RelOp::Lt);
        let lim = expr::PolyLimits::default();
        if let Some(lt_cert) = crate::rad_lower::prove_strict_2var_sqrt_amgm(&lt_prob, lim)
            .or_else(|| crate::rad_env::prove_via_radical_squaring(&lt_prob, lim))
            .or_else(|| crate::rad_env::prove_via_cyclic_radical_term_envelope(&lt_prob, lim))
            && verify::verify_proof(&lt_prob, &lt_cert, lim).is_ok()
        {
            return Some(RelationOutcome {
                relation: Some("<".to_string()),
                evidence: EvidenceLevel::Proved,
                proofs: vec![lt_cert],
                counterexamples: vec![],
                reason: None,
            });
        }
        if !has_near_equality_point(&lt_prob) && find_counterexample(&lt_prob, 256).is_none() {
            let lt_opt = {
                let _sg = crate::search::DeadlineGuard::enter_duration(
                    std::time::Duration::from_millis(strict_ms),
                );
                crate::subst::prove_via_geom_mean_ratio_param(&lt_prob, strategy, config, lim)
                    .or_else(|| {
                        crate::subst::prove_via_sqrt_var_subst(&lt_prob, strategy, config, lim)
                    })
                    .or_else(|| {
                        crate::subst::prove_via_prod_one_param(
                            &lt_prob,
                            config.max_multiplier_degree,
                            config.max_sos_degree,
                            config.max_sos_vars,
                            lim,
                        )
                    })
                    .or_else(|| {
                        crate::constraint_homog::prove_via_expr_eq_homog(
                            &lt_prob, strategy, config, lim,
                        )
                    })
                    .filter(|c| verify::verify_proof(&lt_prob, c, lim).is_ok())
                    .or_else(|| checked_proof(strategy, &lt_prob, config))
            };
            if let Some(lt_cert) = lt_opt {
                return Some(RelationOutcome {
                    relation: Some("<".to_string()),
                    evidence: EvidenceLevel::Proved,
                    proofs: vec![lt_cert],
                    counterexamples: vec![],
                    reason: None,
                });
            }
        }
        Some(RelationOutcome {
            relation: Some("<=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![le_cert],
            counterexamples: vec![],
            reason: None,
        })
    };

    // 2 & 3. Test preferred direction first, then the opposite direction (if not numerically ruled out).
    if prefer_le_first {
        if !le_ruled_out && let Some(out) = try_le(primary_ms) {
            return out;
        }
        if !ge_ruled_out && let Some(out) = try_ge(secondary_ms) {
            return out;
        }
    } else {
        if !ge_ruled_out && let Some(out) = try_ge(primary_ms) {
            return out;
        }
        if !le_ruled_out && let Some(out) = try_le(secondary_ms) {
            return out;
        }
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

/// Extract explicit constant box bounds `L <= v <= U` (`L < U`) from `problem.assumptions`,
/// returning `var -> (L, lo_assump_idx, U, hi_assump_idx)`.
fn extract_box_bounds(
    problem: &Problem,
) -> BTreeMap<String, (BigRational, usize, BigRational, usize)> {
    let mut lo_map: BTreeMap<String, (BigRational, usize)> = BTreeMap::new();
    let mut hi_map: BTreeMap<String, (BigRational, usize)> = BTreeMap::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if let (Expr::Var(v), Ok(c)) = (&a.lhs, a.rhs.eval_rational(&BTreeMap::new())) {
            match a.op {
                RelOp::Ge | RelOp::Gt => {
                    lo_map.entry(v.clone()).or_insert((c, idx));
                }
                RelOp::Le | RelOp::Lt => {
                    hi_map.entry(v.clone()).or_insert((c, idx));
                }
                _ => {}
            }
        } else if let (Ok(c), Expr::Var(v)) = (a.lhs.eval_rational(&BTreeMap::new()), &a.rhs) {
            match a.op {
                RelOp::Le | RelOp::Lt => {
                    lo_map.entry(v.clone()).or_insert((c, idx));
                }
                RelOp::Ge | RelOp::Gt => {
                    hi_map.entry(v.clone()).or_insert((c, idx));
                }
                _ => {}
            }
        }
    }
    let mut out = BTreeMap::new();
    for (v, (lo, lo_i)) in lo_map {
        if let Some((hi, hi_i)) = hi_map.get(&v)
            && hi > &lo
        {
            out.insert(v, (lo, lo_i, hi.clone(), *hi_i));
        }
    }
    out
}

fn max_var_degree(p: &Poly, var: &str) -> u32 {
    p.terms()
        .keys()
        .map(|m| m.powers().get(var).copied().unwrap_or(0))
        .max()
        .unwrap_or(0)
}

fn subst_var_in_poly(p: &Poly, var: &str, val: &BigRational, limits: PolyLimits) -> Option<Poly> {
    let mut out = Poly::zero();
    for (m, c) in p.terms() {
        let e = m.powers().get(var).copied().unwrap_or(0);
        let scale = c * val.pow(i32::try_from(e).ok()?);
        let mut term = Poly::constant(scale);
        for (v, &pe) in m.powers() {
            if v != var {
                term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
            }
        }
        out = out.add(&term, limits).ok()?;
    }
    Some(out)
}

/// Pure-L0 Box-Affine Face Reduction (`(U - L)*F(v) == (U - v)*F(L) + (v - L)*F(U)`):
/// For 2- to 4-variable polynomial/rational inequalities with constant box bounds `L_i <= x_i <= U_i`,
/// eliminates every variable appearing linearly (degree 1) in the cleared target polynomial by
/// reducing to exact face subproblems `F(L) >= 0` and `F(U) >= 0`, certifying the combination in L0!
pub fn prove_via_box_affine_reduction(
    problem: &Problem,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !(2..=4).contains(&problem.variables.len()) {
        return None;
    }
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
    let boxes = extract_box_bounds(problem);
    if boxes.is_empty() {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut budget = 8usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut budget, limits)
    };
    if !builder.guard_all_denominators_with(problem, &problem.goal.lhs, &mut guard_helper)
        || !builder.guard_all_denominators_with(problem, &problem.goal.rhs, &mut guard_helper)
    {
        return None;
    }
    let (n1, d1) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (n2, d2) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let neg_denom = builder.negative_product(&d1, &d2).unwrap_or(false);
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
    let (target, stripped_pos) = crate::sos::strip_lcm_excess_factor(
        &mut builder,
        &problem.goal.lhs,
        &problem.goal.rhs,
        &d1,
        &d2,
        &raw_target,
        limits,
    );

    // Collect box-bounded variables that appear linearly (degree 1) in `target`.
    let affine_vars: Vec<String> = boxes
        .keys()
        .filter(|v| max_var_degree(&target, v) == 1)
        .cloned()
        .collect();
    if affine_vars.is_empty() || affine_vars.len() > 3 {
        if boxes.len() == problem.variables.len() && (2..=3).contains(&problem.variables.len()) {
            return prove_via_mobius_bernstein_box(
                problem,
                &boxes,
                &target,
                &raw_target,
                stripped_pos,
                is_strict,
                builder,
                limits,
            );
        }
        return None;
    }

    // Recursively build an L0 step proving `poly >= 0` (and whether strictly `> 0`) over `affine_vars[idx..]`.
    fn prove_face_rec(
        poly: &Poly,
        affine_vars: &[String],
        boxes: &BTreeMap<String, (BigRational, usize, BigRational, usize)>,
        problem: &Problem,
        builder: &mut CertBuilder,
        config: &ProverConfig,
        limits: PolyLimits,
    ) -> Option<(usize, bool)> {
        if crate::search::deadline_exceeded() {
            return None;
        }
        if affine_vars.is_empty() {
            // Base case: prove `poly > 0` (preferred) or `poly >= 0` on remaining variables.
            if let Some(s) = builder.prove_pos(&poly.to_expr()) {
                return Some((s, true));
            }
            if let Some(s) = builder.prove_nonneg(&poly.to_expr()) {
                return Some((s, false));
            }
            let free: Vec<String> = poly.to_expr().free_vars().into_iter().collect();
            let mut face_assumps = Vec::new();
            let mut assum_map = Vec::new();
            for (idx, a) in problem.assumptions.iter().enumerate() {
                if !a.lhs.has_radicals()
                    && !a.rhs.has_radicals()
                    && a.lhs.denominators().is_empty()
                    && a.rhs.denominators().is_empty()
                    && a.lhs.free_vars().iter().all(|v| free.contains(v))
                    && a.rhs.free_vars().iter().all(|v| free.contains(v))
                {
                    face_assumps.push(a.clone());
                    assum_map.push(idx);
                }
            }
            let face_prob = Problem {
                variables: free,
                assumptions: face_assumps,
                goal: Relation {
                    lhs: poly.to_expr(),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                },
            };
            let cert = crate::sos::prove_inequality_sos_no_homog(
                &face_prob,
                config.max_multiplier_degree,
                config.max_sos_degree,
                config.max_sos_vars,
                limits,
            )?;
            if !cert.radical_lifts.is_empty()
                || cert.homogenization.is_some()
                || cert.case_split.is_some()
            {
                return None;
            }
            let offset = builder.steps.len();
            for rule in &cert.steps {
                let mapped = match rule {
                    L0Rule::Assume(j) => L0Rule::Assume(*assum_map.get(*j)?),
                    other => shift_rule(other, offset),
                };
                builder.push_step(mapped);
            }
            return Some((cert.conclusion + offset, false));
        }

        let v = &affine_vars[0];
        let rest = &affine_vars[1..];
        if max_var_degree(poly, v) == 0 {
            return prove_face_rec(poly, rest, boxes, problem, builder, config, limits);
        }
        let (lo, lo_idx, hi, hi_idx) = boxes.get(v)?;
        let f_lo = subst_var_in_poly(poly, v, lo, limits)?;
        let f_hi = subst_var_in_poly(poly, v, hi, limits)?;
        let (s_lo, lo_strict) =
            prove_face_rec(&f_lo, rest, boxes, problem, builder, config, limits)?;
        let (s_hi, hi_strict) =
            prove_face_rec(&f_hi, rest, boxes, problem, builder, config, limits)?;

        // `(U - L) * F(v) == (U - v) * F(L) + (v - L) * F(U)`
        let a_lo = builder.push_step(L0Rule::Assume(*lo_idx)); // `v - L >= 0` (or `> 0`)
        let a_hi = builder.push_step(L0Rule::Assume(*hi_idx)); // `U - v >= 0` (or `> 0`)
        let a_lo_strict = matches!(problem.assumptions[*lo_idx].op, RelOp::Gt | RelOp::Lt);
        let a_hi_strict = matches!(problem.assumptions[*hi_idx].op, RelOp::Gt | RelOp::Lt);
        let t1_strict = a_hi_strict && lo_strict;
        let t2_strict = a_lo_strict && hi_strict;
        let t1 = if t1_strict {
            builder.push_step(L0Rule::MulPos(a_hi, s_lo))
        } else {
            builder.push_step(L0Rule::MulNonNeg(a_hi, s_lo))
        };
        let t2 = if t2_strict {
            builder.push_step(L0Rule::MulPos(a_lo, s_hi))
        } else {
            builder.push_step(L0Rule::MulNonNeg(a_lo, s_hi))
        };
        let sum = builder.push_step(L0Rule::AddNonNeg(t1, t2));
        let res_strict = t1_strict || t2_strict;
        let span = hi - lo;
        if span.is_one() {
            Some((
                builder.push_step(L0Rule::PolyIdentity {
                    target: poly.to_expr(),
                    base: Some(sum),
                    ideal_terms: vec![],
                }),
                res_strict,
            ))
        } else {
            let scaled = poly.scale(&span);
            let aligned = builder.push_step(L0Rule::PolyIdentity {
                target: scaled.to_expr(),
                base: Some(sum),
                ideal_terms: vec![],
            });
            let span_pos = builder.push_step(L0Rule::ConstPos(span));
            Some((
                builder.push_step(L0Rule::DivPosFactor {
                    product_step: aligned,
                    pos_factor_step: span_pos,
                    quotient: poly.to_expr(),
                }),
                res_strict,
            ))
        }
    }

    let (mut concl, concl_strict) = prove_face_rec(
        &target,
        &affine_vars,
        &boxes,
        problem,
        &mut builder,
        config,
        limits,
    )?;
    if is_strict && !concl_strict {
        return None;
    }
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
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Multivariate Bernstein / Möbius Box Reduction for nonlinear box-bounded inequalities
/// (`L_i <= v_i <= U_i` for all `i`, e.g., Ky Fan `0 < a, b, c <= 1/2`):
/// Transforms `target(v)` via `v_i = (L_i * u_i + U_i) / (1 + u_i)` (`u_i >= 0`), giving the exact
/// Bernstein identity `(prod (U_i - L_i)^{d_i}) * target(v) == sum c_m * prod (U_i - v_i)^{e_i} * (v_i - L_i)^{d_i - e_i}`.
/// When all Bernstein coefficients `c_m >= 0`, certifies directly in pure L0 (zero SDP); otherwise
/// solves `Q(u) >= 0` on `u_i >= 0` via Buffalo Way / SOS and homogenizes back onto `(U_i - v_i, v_i - L_i)`.
#[allow(clippy::too_many_arguments)]
fn prove_via_mobius_bernstein_box(
    problem: &Problem,
    boxes: &BTreeMap<String, (BigRational, usize, BigRational, usize)>,
    target: &Poly,
    raw_target: &Poly,
    stripped_pos: Option<usize>,
    is_strict: bool,
    mut builder: CertBuilder,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if is_strict || target.is_zero() || target.degree() > 10 {
        return None;
    }
    let vars = &problem.variables;
    let n = vars.len();
    let d_vec: Vec<u32> = vars.iter().map(|v| max_var_degree(target, v)).collect();
    if d_vec.iter().all(|&d| d == 0) || d_vec.iter().sum::<u32>() > 10 {
        return None;
    }
    let u_vars: Vec<String> = (0..n).map(|i| format!("__bu{i}")).collect();

    // Compute `Q(u) = prod_i (1 + u_i)^{d_i} * target((L_i * u_i + U_i) / (1 + u_i))`.
    let mut q_poly = Poly::zero();
    for (m, c) in target.terms() {
        let mut term = Poly::constant(c.clone());
        for i in 0..n {
            let (lo, _, hi, _) = boxes.get(&vars[i])?;
            let ei = m.powers().get(&vars[i]).copied().unwrap_or(0);
            let di = d_vec[i];
            if ei > 0 {
                let lin = Poly::var(&u_vars[i])
                    .scale(lo)
                    .add(&Poly::constant(hi.clone()), limits)
                    .ok()?;
                term = term.mul(&lin.pow(ei, limits).ok()?, limits).ok()?;
            }
            if di > ei {
                let one_plus_u = Poly::var(&u_vars[i]).add(&Poly::one(), limits).ok()?;
                term = term
                    .mul(&one_plus_u.pow(di - ei, limits).ok()?, limits)
                    .ok()?;
            }
        }
        q_poly = q_poly.add(&term, limits).ok()?;
    }
    if q_poly.is_zero() {
        return None;
    }

    // Scale factor `S = prod_i (U_i - L_i)^{d_i} > 0`.
    let mut scale_s = BigRational::one();
    for i in 0..n {
        let (lo, _, hi, _) = boxes.get(&vars[i])?;
        let diff = hi - lo;
        if !diff.is_positive() {
            return None;
        }
        for _ in 0..d_vec[i] {
            scale_s = &scale_s * &diff;
        }
    }

    // Precompute L0 steps for `(v_i - L_i) >= 0` and `(U_i - v_i) >= 0`.
    let mut lo_steps: Vec<usize> = Vec::with_capacity(n);
    let mut hi_steps: Vec<usize> = Vec::with_capacity(n);
    for v in vars {
        let (_, lo_idx, _, hi_idx) = boxes.get(v)?;
        lo_steps.push(builder.push_step(L0Rule::Assume(*lo_idx)));
        hi_steps.push(builder.push_step(L0Rule::Assume(*hi_idx)));
    }

    // Fast Path 1: All Bernstein coefficients nonnegative -> direct pure-L0 sum of products (0 SDP)!
    if q_poly.terms().values().all(|c| !c.is_negative()) {
        let mut sum_step: Option<usize> = None;
        for (m, c) in q_poly.terms() {
            if c.is_zero() {
                continue;
            }
            let mut t_step = builder.push_step(L0Rule::ConstPos(c.clone()));
            for i in 0..n {
                let ei = m.powers().get(&u_vars[i]).copied().unwrap_or(0);
                let di = d_vec[i];
                for _ in 0..ei {
                    t_step = builder.push_step(L0Rule::MulNonNeg(t_step, hi_steps[i]));
                }
                for _ in 0..(di - ei) {
                    t_step = builder.push_step(L0Rule::MulNonNeg(t_step, lo_steps[i]));
                }
            }
            sum_step = Some(match sum_step {
                None => t_step,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t_step)),
            });
        }
        let s_raw = sum_step?;
        let inv_s = builder.push_step(L0Rule::ConstPos(scale_s.recip()));
        let scaled = builder.push_step(L0Rule::MulNonNeg(inv_s, s_raw));
        let mut concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(scaled),
            ideal_terms: vec![],
        });
        if let Some(pos_s) = stripped_pos {
            let mul_s = builder.push_step(L0Rule::MulNonNeg(concl, pos_s));
            concl = builder.push_step(L0Rule::PolyIdentity {
                target: raw_target.to_expr(),
                base: Some(mul_s),
                ideal_terms: vec![],
            });
        }
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    // Path 2: Shift `v_i = U_i - sv_i` (`0 <= sv_i <= U_i - L_i`) and solve via Buffalo Way /
    // Symmetry SOS / SOS on the positive orthant `sv_i >= 0, (U_i - L_i) - sv_i > 0`!
    let is_plain = |c: &ProofCert| {
        c.homogenization.is_none() && c.radical_lifts.is_empty() && c.case_split.is_none()
    };
    let mut shifted_vars = Vec::with_capacity(n);
    let mut fwd_s = BTreeMap::new();
    let mut inv_s = BTreeMap::new();
    let mut s_assumps = Vec::with_capacity(2 * n);
    for (i, v) in vars.iter().enumerate() {
        let (lo, _, hi, _) = boxes.get(v)?;
        let sv = format!("__bs{i}");
        // `v = U - sv` (`0 <= sv < U - L`).
        let diff = hi - lo;
        fwd_s.insert(
            v.clone(),
            Expr::mk_sub(Expr::Num(hi.clone()), Expr::Var(sv.clone())),
        );
        inv_s.insert(
            sv.clone(),
            Expr::mk_sub(Expr::Num(hi.clone()), Expr::Var(v.clone())),
        );
        s_assumps.push(Relation {
            lhs: Expr::Var(sv.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        s_assumps.push(Relation {
            lhs: Expr::mk_sub(Expr::Num(diff), Expr::Var(sv.clone())),
            op: RelOp::Gt,
            rhs: Expr::int(0),
        });
        shifted_vars.push(sv);
    }
    let shifted_target = Poly::from_expr(&target.to_expr().substitute(&fwd_s), limits).ok()?;
    let s_prob = Problem {
        variables: shifted_vars,
        assumptions: s_assumps,
        goal: Relation {
            lhs: shifted_target.to_expr(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        },
    };
    let s_cert = crate::buffalo::prove_via_buffalo_way(&s_prob, false, limits)
        .filter(is_plain)
        .or_else(|| crate::sparse_sos::prove_via_symmetry_sos(&s_prob, limits).filter(is_plain))
        .or_else(|| {
            crate::sos::prove_inequality_sos_no_homog(&s_prob, 2, 8, n.max(3), limits)
                .filter(is_plain)
        })?;
    let mut remap: Vec<usize> = Vec::with_capacity(s_cert.steps.len());
    for rule in &s_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(j) => {
                let var_i = j / 2;
                if j % 2 == 0 {
                    hi_steps[var_i]
                } else {
                    lo_steps[var_i]
                }
            }
            other => {
                let r = crate::subst::map_rule_exprs_pub(other, &inv_s, &remap)?;
                builder.push_step(r)
            }
        };
        remap.push(mapped);
    }
    let mut concl = *remap.get(s_cert.conclusion)?;
    concl = builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(concl),
        ideal_terms: vec![],
    });
    if let Some(pos_s) = stripped_pos {
        let mul_s = builder.push_step(L0Rule::MulNonNeg(concl, pos_s));
        concl = builder.push_step(L0Rule::PolyIdentity {
            target: raw_target.to_expr(),
            base: Some(mul_s),
            ideal_terms: vec![],
        });
    }
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Weighted Cauchy-Schwarz Lagrange SOS (`n <= 16`) & Nonnegative-Slack Even-Power AM-GM:
/// 1. Weighted Cauchy-Schwarz: `(sum c_k a_k b_k)^2 <= (sum c_k a_k^2) * (sum c_k b_k^2)`
///    via exact Lagrange SOS `sum_{i<j} c_i*c_j * (a_i*b_j - a_j*b_i)^2 >= 0` (e.g. `res_trace_cs_sym_3x3`).
/// 2. Nonnegative-Slack Even-Power AM-GM: `(sum_{i in I} a_i v_i^2 + sum_{j in J} b_j w_j^2)^k >= k^k * prod (a_i v_i^2)`
///    for `|I| in 2..=4` (e.g. `res_trace_det_psd_3x3`).
pub fn prove_via_weighted_cs_or_slack_amgm_l0(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || !problem.goal.lhs.denominators().is_empty()
        || !problem.goal.rhs.denominators().is_empty()
    {
        return None;
    }
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    // Pattern 1: Weighted Cauchy-Schwarz `(sum c_k a_k^2)*(sum c_k b_k^2) >= (sum c_k a_k b_k)^2`.
    if let (Expr::Mul(s1, s2), Expr::Pow(inner, exp)) = (ge_side, le_side)
        && matches!(exp.as_ref(), Expr::Num(r) if *r == BigRational::from_integer(BigInt::from(2)))
        && let (Ok(p1), Ok(p2), Ok(p_in)) = (
            Poly::from_expr(s1, limits),
            Poly::from_expr(s2, limits),
            Poly::from_expr(inner, limits),
        )
        && p1.degree() == 2
        && p2.degree() == 2
        && p_in.degree() == 2
        && (2..=16).contains(&p_in.num_terms())
        && p1.num_terms() == p_in.num_terms()
        && p2.num_terms() == p_in.num_terms()
    {
        // Extract `(c_k, a_k, b_k)` from `p_in`: each term is `c_k * a_k * b_k` where `a_k^2` is in `p1`
        // with coefficient `c_k` (or `|c_k|`) and `b_k^2` is in `p2` with the same coefficient!
        let mut triples: Vec<(BigRational, String, String)> = Vec::with_capacity(p_in.num_terms());
        let mut ok = true;
        for (m, c) in p_in.terms() {
            let mut vars_m: Vec<(String, u32)> =
                m.powers().iter().map(|(v, &e)| (v.clone(), e)).collect();
            let (va, vb) = if vars_m.len() == 2 && vars_m[0].1 == 1 && vars_m[1].1 == 1 {
                let v0 = vars_m.remove(0).0;
                let v1 = vars_m.remove(0).0;
                let m0 = expr::Monomial::from_powers([(v0.clone(), 2u32)].into_iter().collect());
                let m1 = expr::Monomial::from_powers([(v1.clone(), 2u32)].into_iter().collect());
                if p1.terms().contains_key(&m0) && p2.terms().contains_key(&m1) {
                    (v0, v1)
                } else if p1.terms().contains_key(&m1) && p2.terms().contains_key(&m0) {
                    (v1, v0)
                } else {
                    ok = false;
                    break;
                }
            } else {
                ok = false;
                break;
            };
            let w = c.abs();
            let ma = expr::Monomial::from_powers([(va.clone(), 2u32)].into_iter().collect());
            let mb = expr::Monomial::from_powers([(vb.clone(), 2u32)].into_iter().collect());
            if p1.terms().get(&ma) != Some(&w) || p2.terms().get(&mb) != Some(&w) {
                ok = false;
                break;
            }
            // Account for sign of `c`: `c_k * a_k * b_k` -> keep sign on `a_k` via `(sign*a_k)`.
            if !c.is_positive() {
                ok = false;
                break;
            }
            triples.push((w, va, vb));
        }
        if ok && triples.len() >= 2 {
            let mut builder = CertBuilder::new(limits);
            builder.seed_assumptions(problem);
            let mut sum_step: Option<usize> = None;
            for i in 0..triples.len() {
                for j in (i + 1)..triples.len() {
                    let (wi, ai, bi) = &triples[i];
                    let (wj, aj, bj) = &triples[j];
                    let w_ij = wi * wj;
                    let diff_e = Expr::mk_sub(
                        Expr::mk_mul(Expr::Var(ai.clone()), Expr::Var(bj.clone())),
                        Expr::mk_mul(Expr::Var(aj.clone()), Expr::Var(bi.clone())),
                    );
                    let sq_s = builder.push_step(L0Rule::SquareNonNeg(diff_e));
                    let c_s = builder.push_step(L0Rule::ConstPos(w_ij));
                    let t_s = builder.push_step(L0Rule::MulNonNeg(c_s, sq_s));
                    sum_step = Some(match sum_step {
                        None => t_s,
                        Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t_s)),
                    });
                }
            }
            if let Some(s_step) = sum_step {
                let raw_diff = Poly::from_expr(ge_side, limits)
                    .ok()?
                    .sub(&Poly::from_expr(le_side, limits).ok()?, limits)
                    .ok()?;
                let concl = builder.push_step(L0Rule::PolyIdentity {
                    target: raw_diff.to_expr(),
                    base: Some(s_step),
                    ideal_terms: vec![],
                });
                let cert = builder.finish(concl);
                if verify_proof(problem, &cert, limits).is_ok() {
                    return Some(cert);
                }
            }
        }
    }

    // Pattern 2: Nonnegative-Slack Even-Power AM-GM
    // `(sum_{i in I} a_i v_i^2 + sum_{j in J} b_j w_j^2)^k >= c * prod_{i in I} v_i^2` (`|I| = k in 2..=4`).
    if let Expr::Pow(sum_base, exp) = ge_side
        && let Expr::Num(er) = exp.as_ref()
        && er.is_integer()
        && let Some(k) = er.to_integer().to_u32()
        && (2..=4).contains(&k)
        && let (Ok(sb_p), Ok(le_p)) = (
            Poly::from_expr(sum_base, limits),
            Poly::from_expr(le_side, limits),
        )
        && le_p.num_terms() == 1
        && sb_p.degree() == 2
        && sb_p.num_terms() > (k as usize)
        && sb_p.num_terms() <= 16
    {
        let (le_m, le_c) = le_p.terms().iter().next()?;
        if le_c.is_positive()
            && le_m.powers().len() == (k as usize)
            && le_m.powers().values().all(|&e| e == 2)
        {
            let active_vars: std::collections::BTreeSet<String> =
                le_m.powers().keys().cloned().collect();
            let mut active_poly = Poly::zero();
            let mut slack_terms: Vec<(BigRational, String)> = Vec::new();
            let mut active_coeff_prod = BigRational::one();
            let mut all_sq = true;
            for (m, c) in sb_p.terms() {
                if !c.is_positive() || m.powers().len() != 1 {
                    all_sq = false;
                    break;
                }
                let (v, &e) = m.powers().iter().next()?;
                if e != 2 {
                    all_sq = false;
                    break;
                }
                if active_vars.contains(v) {
                    active_coeff_prod = &active_coeff_prod * c;
                    active_poly = active_poly
                        .add(&Poly::var(v).pow(2, limits).ok()?.scale(c), limits)
                        .ok()?;
                } else {
                    slack_terms.push((c.clone(), v.clone()));
                }
            }
            let kk = BigRational::from_integer(BigInt::from(k).pow(k));
            let expected_c = &kk * &active_coeff_prod;
            if all_sq && !slack_terms.is_empty() && le_c <= &expected_c {
                // Build subproblem on the `k` active variables only: `active_poly^k >= le_p`!
                let sub_vars: Vec<String> = active_vars.into_iter().collect();
                let sub_prob = Problem {
                    variables: sub_vars,
                    assumptions: vec![],
                    goal: Relation {
                        lhs: Expr::mk_pow(active_poly.to_expr(), Expr::int(k as i64)),
                        op: RelOp::Ge,
                        rhs: le_p.to_expr(),
                    },
                };
                let sub_cert = crate::sos::prove_inequality_sos_no_homog(
                    &sub_prob,
                    0,
                    2 * k,
                    (k as usize).max(3),
                    limits,
                )?;
                if sub_cert.case_split.is_none()
                    && sub_cert.homogenization.is_none()
                    && sub_cert.radical_lifts.is_empty()
                {
                    let mut builder = CertBuilder::new(limits);
                    builder.seed_assumptions(problem);
                    // Splice `sub_cert` (no `Assume` steps since `sub_prob.assumptions` is empty!).
                    let mut ok_splice = true;
                    let off = builder.steps.len();
                    for r in &sub_cert.steps {
                        if matches!(r, L0Rule::Assume(_)) {
                            ok_splice = false;
                            break;
                        }
                        builder.push_step(shift_rule(r, off));
                    }
                    if ok_splice {
                        let base_amgm = sub_cert.conclusion + off;
                        // Build `S_active >= 0` and `S_slack >= 0`.
                        let mut a_nn: Option<usize> = None;
                        for (m, c) in active_poly.terms() {
                            let v = m.powers().keys().next()?;
                            let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone())));
                            let cs = builder.push_step(L0Rule::ConstPos(c.clone()));
                            let ts = builder.push_step(L0Rule::MulNonNeg(cs, sq));
                            a_nn = Some(match a_nn {
                                None => ts,
                                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ts)),
                            });
                        }
                        let a_step = builder.push_step(L0Rule::PolyIdentity {
                            target: active_poly.to_expr(),
                            base: a_nn,
                            ideal_terms: vec![],
                        });
                        let mut s_nn: Option<usize> = None;
                        for (c, v) in &slack_terms {
                            let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone())));
                            let cs = builder.push_step(L0Rule::ConstPos(c.clone()));
                            let ts = builder.push_step(L0Rule::MulNonNeg(cs, sq));
                            s_nn = Some(match s_nn {
                                None => ts,
                                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ts)),
                            });
                        }
                        let s_step = s_nn?;
                        // `(A + S)^k - A^k = sum_{j=1}^k C(k, j) * A^{k-j} * S^j >= 0`.
                        let mut binom_sum: Option<usize> = None;
                        let mut binom = 1i64;
                        for j in 1..=k {
                            binom = binom * ((k - j + 1) as i64) / (j as i64);
                            let mut term = builder.push_step(L0Rule::ConstPos(
                                BigRational::from_integer(BigInt::from(binom)),
                            ));
                            for _ in 0..(k - j) {
                                term = builder.push_step(L0Rule::MulNonNeg(term, a_step));
                            }
                            for _ in 0..j {
                                term = builder.push_step(L0Rule::MulNonNeg(term, s_step));
                            }
                            binom_sum = Some(match binom_sum {
                                None => term,
                                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term)),
                            });
                        }
                        let diff_step = builder.push_step(L0Rule::AddNonNeg(base_amgm, binom_sum?));
                        let target_p = sb_p.pow(k, limits).ok()?.sub(&le_p, limits).ok()?;
                        let concl = builder.push_step(L0Rule::PolyIdentity {
                            target: target_p.to_expr(),
                            base: Some(diff_step),
                            ideal_terms: vec![],
                        });
                        let cert = builder.finish(concl);
                        if verify_proof(problem, &cert, limits).is_ok() {
                            return Some(cert);
                        }
                    }
                }
            }
        }
    }
    None
}

mod high_arity;
pub use high_arity::{
    prove_via_aczel_l0, prove_via_box_separable_l0, prove_via_holder_power_l0,
    prove_via_minkowski_cauchy_l0, prove_via_radon_titu_l0, prove_via_schur_even_l0,
    prove_via_weighted_radical_holder_l0, prove_via_young_power_popoviciu_stengle_l0,
};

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
