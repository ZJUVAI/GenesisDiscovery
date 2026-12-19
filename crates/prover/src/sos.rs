//! Pure-L0 exact rational SOS prover backed by untrusted `clarabel` SDP +
//! exact rational projection + pivoted square-root-free rational LDL^T decomposition +
//! automatic homogenization (`sum(x_i) = k` & non-strict `HomogUnit`) +
//! radical lifting with conjugate positive multipliers +
//! positive-orthant product SOS and `(sum x_i)^k` multipliers.
//! Every generated certificate is independently verified by `verify::verify_proof`.

use crate::counterexample::snap_rational;
use clarabel::algebra::CscMatrix;
use clarabel::solver::{DefaultSettings, DefaultSolver, IPSolver, SolverStatus, SupportedConeT};
use egraph::CertBuilder;
use expr::{Expr, Monomial, Poly, PolyLimits, RelOp};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};
use verify::{Homogenization, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

type SosBlocks = Vec<(Option<usize>, Vec<(BigRational, Poly)>)>;

#[derive(Clone)]
struct WeightBlock {
    poly: Poly,
    /// `None` means weight `1`; `Some(step_id)` is a verified `Ge`/`Gt` step for `poly`.
    step_id: Option<usize>,
    basis: Vec<Monomial>,
}

/// Generate all monomials in `vars` with total degree in `min_deg..=max_deg`.
fn gen_monomials(vars: &[String], min_deg: u32, max_deg: u32) -> Vec<Monomial> {
    let mut out = Vec::new();
    let mut cur = vec![0u32; vars.len()];
    fn rec(
        idx: usize,
        vars: &[String],
        rem_max: u32,
        cur_deg: u32,
        min_deg: u32,
        cur: &mut [u32],
        out: &mut Vec<Monomial>,
    ) {
        if idx == vars.len() {
            if cur_deg >= min_deg {
                let mut map = BTreeMap::new();
                for (i, &e) in cur.iter().enumerate() {
                    if e > 0 {
                        map.insert(vars[i].clone(), e);
                    }
                }
                out.push(Monomial::from_powers(map));
            }
            return;
        }
        for e in 0..=rem_max {
            cur[idx] = e;
            rec(idx + 1, vars, rem_max - e, cur_deg + e, min_deg, cur, out);
        }
        cur[idx] = 0;
    }
    rec(0, vars, max_deg, 0, min_deg, &mut cur, &mut out);
    out
}

/// Pivoted exact rational LDL^T decomposition of a symmetric matrix `q` (n x n)
/// with respect to an arbitrary polynomial basis `basis`.
fn rational_ldlt_polys(
    q: &[Vec<BigRational>],
    basis: &[Poly],
    limits: PolyLimits,
) -> Option<Vec<(BigRational, Poly)>> {
    let n = q.len();
    let mut a: Vec<Vec<BigRational>> = q.to_vec();
    let mut perm: Vec<usize> = (0..n).collect();
    let mut terms = Vec::new();

    for k in 0..n {
        let mut pivot = k;
        let mut best = a[k][k].clone();
        for (i, row) in a.iter().enumerate().skip(k + 1) {
            if row[i] > best {
                best = row[i].clone();
                pivot = i;
            }
        }
        if best.is_negative() {
            return None;
        }
        if pivot != k {
            a.swap(k, pivot);
            for row in &mut a {
                row.swap(k, pivot);
            }
            perm.swap(k, pivot);
        }
        let d = a[k][k].clone();
        if d.numer().bits() > 2048 || d.denom().bits() > 2048 {
            return None;
        }
        if d.is_zero() {
            for entry in a[k].iter().skip(k + 1) {
                if !entry.is_zero() {
                    return None;
                }
            }
            continue;
        }
        let mut l_poly = basis[perm[k]].clone();
        let mut col_ratios: Vec<BigRational> = vec![BigRational::zero(); n];
        for j in (k + 1)..n {
            if !a[k][j].is_zero() {
                let r = &a[k][j] / &d;
                col_ratios[j] = r.clone();
                l_poly = l_poly.add(&basis[perm[j]].scale(&r), limits).ok()?;
            }
        }
        terms.push((d.clone(), l_poly));
        for i in (k + 1)..n {
            if col_ratios[i].is_zero() {
                continue;
            }
            let a_ki = a[k][i].clone();
            for j in i..n {
                if col_ratios[j].is_zero() {
                    continue;
                }
                let delta = &a_ki * &col_ratios[j];
                a[i][j] -= &delta;
                if a[i][j].numer().bits() > 2048 || a[i][j].denom().bits() > 2048 {
                    return None;
                }
                if i != j {
                    a[j][i] = a[i][j].clone();
                }
            }
        }
    }
    Some(terms)
}

/// Pivoted exact rational LDL^T decomposition of a symmetric matrix `q` (n x n).
/// Handles zero eigenvalues on the PSD boundary natively without square roots.
fn rational_ldlt(
    q: &[Vec<BigRational>],
    basis: &[Monomial],
    limits: PolyLimits,
) -> Option<Vec<(BigRational, Poly)>> {
    let poly_basis: Vec<Poly> = basis
        .iter()
        .map(|m| monomial_to_poly(m, limits))
        .collect::<Option<Vec<_>>>()?;
    rational_ldlt_polys(q, &poly_basis, limits)
}

/// Evaluate polynomial `p` at the all-ones point `(1, 1, ..., 1)`.
fn eval_poly_at_ones(p: &Poly) -> BigRational {
    p.terms()
        .values()
        .fold(BigRational::zero(), |acc, c| acc + c)
}

fn monomial_to_poly(m: &Monomial, limits: PolyLimits) -> Option<Poly> {
    let mut p = Poly::one();
    for (v, &e) in m.powers() {
        let vp = Poly::var(v).pow(e, limits).ok()?;
        p = p.mul(&vp, limits).ok()?;
    }
    Some(p)
}

/// Reduce `poly` modulo any single-monomial equality constraint `c1 * M + c0 = 0` (`deg(M) >= 2`, `c0 != 0`),
/// e.g. `a*b*c - 1 = 0` or `a*b*c*d - 1 = 0`.
/// Returns `(reduced, ideal_terms)` such that `poly - reduced == sum_i q_i * eq_i` EXACTLY!
fn reduce_mod_monomial_eqs(
    poly: &Poly,
    eq_constraints: &[(Poly, usize)],
    limits: PolyLimits,
) -> (Poly, Vec<(Poly, usize)>) {
    let mut cur = poly.clone();
    let mut ideal_terms: Vec<(Poly, usize)> = Vec::new();

    for (eq_p, eq_step) in eq_constraints {
        if eq_p.num_terms() != 2 || eq_p.degree() < 2 {
            continue;
        }
        let Some(c0) = eq_p.terms().get(&Monomial::one()).cloned() else {
            continue;
        };
        if c0.is_zero() {
            continue;
        }
        let Some((m_mon, c1)) = eq_p.terms().iter().find(|(m, _)| **m != Monomial::one()) else {
            continue;
        };
        if c1.is_zero() || m_mon.degree() < 2 {
            continue;
        }
        // `eq_p = c1 * M + c0 = c1 * (M - K)` where `K = -c0 / c1`.
        let k_val = -&c0 / c1;
        let mut quot = Poly::zero();
        let mut changed = true;
        let mut guard = 0usize;
        while changed && guard < 16 {
            changed = false;
            guard += 1;
            let mut next_poly = Poly::zero();
            let mut ok = true;
            for (tm, tc) in cur.terms() {
                if let Some(rem_m) = monomial_div(tm, m_mon) {
                    changed = true;
                    if let Some(rem_p) = monomial_to_poly(&rem_m, limits) {
                        let q_add = rem_p.scale(&(tc / c1));
                        let r_add = rem_p.scale(&(tc * &k_val));
                        if let (Ok(nq), Ok(np)) =
                            (quot.add(&q_add, limits), next_poly.add(&r_add, limits))
                        {
                            quot = nq;
                            next_poly = np;
                        } else {
                            ok = false;
                            break;
                        }
                    } else {
                        ok = false;
                        break;
                    }
                } else if let Some(tp) = monomial_to_poly(tm, limits) {
                    if let Ok(np) = next_poly.add(&tp.scale(tc), limits) {
                        next_poly = np;
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                return (poly.clone(), Vec::new());
            }
            if changed {
                cur = next_poly;
            }
        }
        if !quot.is_zero() {
            ideal_terms.push((quot, *eq_step));
        }
    }
    (cur, ideal_terms)
}

/// Exact monomial division `a / b`, returning `Some(a / b)` if `b` divides `a`.
fn monomial_div(a: &Monomial, b: &Monomial) -> Option<Monomial> {
    let mut out = a.powers().clone();
    for (v, &eb) in b.powers() {
        let ea = *out.get(v)?;
        if ea < eb {
            return None;
        }
        if ea == eb {
            out.remove(v);
        } else {
            out.insert(v.clone(), ea - eb);
        }
    }
    Some(Monomial::from_powers(out))
}

/// Detect a homogeneous positive sum/product equality constraint `S = K` (`K > 0`) of degree `d_eq` in {1, 2, 3}
/// (e.g. `a + b + c = 1`, `a^2 + b^2 + c^2 = 3`, `a*b + b*c + c*a = 1`, `a*b*c = 1`).
/// Returns `(S, d_eq, K, eq_step, sign)` where `eq_poly = sign * (S - K)`.
fn detect_homog_sum_eq(
    eq_constraints: &[(Poly, usize)],
    limits: PolyLimits,
) -> Option<(Poly, u32, BigRational, usize, BigRational)> {
    for target_deg in [1u32, 2u32, 3u32] {
        for (eq_p, eq_step) in eq_constraints {
            if eq_p.degree() != target_deg {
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
            let (sign, norm_p, k_val) = if const_c.is_negative() {
                (BigRational::one(), eq_p.clone(), -const_c)
            } else {
                (-BigRational::one(), eq_p.neg(), const_c)
            };
            let s_poly = norm_p.add(&Poly::constant(k_val.clone()), limits).ok()?;
            if s_poly.is_homogeneous() == Some(target_deg)
                && s_poly.terms().values().all(Signed::is_positive)
            {
                return Some((s_poly, target_deg, k_val, *eq_step, sign));
            }
        }
    }
    None
}

/// Homogenize `target` using `S = K` (degree `d_eq` in {1, 2}, where `eq_poly = sign * (S - K) = 0`),
/// returning `(homog_target, ideal_quotient)` such that
/// `target - homog_target == ideal_quotient * eq_poly` EXACTLY!
fn homogenize_with_homog_eq(
    target: &Poly,
    s_poly: &Poly,
    d_eq: u32,
    k_val: &BigRational,
    eq_sign: &BigRational,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    let max_d = target.degree();
    if max_d == 0 || target.is_homogeneous().is_some() {
        return None;
    }
    for m in target.terms().keys() {
        if !(max_d - m.degree()).is_multiple_of(d_eq) {
            return None;
        }
    }
    let u_poly = s_poly.scale(&k_val.recip());
    let mut homog = Poly::zero();
    let mut quotient = Poly::zero();
    let inv_k_signed = eq_sign / k_val;

    for (m, c) in target.terms() {
        let d = m.degree();
        let term_p = monomial_to_poly(m, limits)?.scale(c);
        if d == max_d {
            homog = homog.add(&term_p, limits).ok()?;
            continue;
        }
        let steps = (max_d - d) / d_eq;
        let u_pow = u_poly.pow(steps, limits).ok()?;
        homog = homog.add(&term_p.mul(&u_pow, limits).ok()?, limits).ok()?;

        let mut geom = Poly::one();
        let mut cur_u = Poly::one();
        for _ in 1..steps {
            cur_u = cur_u.mul(&u_poly, limits).ok()?;
            geom = geom.add(&cur_u, limits).ok()?;
        }
        let q_contrib = term_p
            .mul(&geom, limits)
            .ok()?
            .scale(&(-inv_k_signed.clone()));
        quotient = quotient.add(&q_contrib, limits).ok()?;
    }
    Some((homog, quotient))
}

/// Solve a pure-L0 weighted SOS problem using `clarabel` SDP + exact rational repair +
/// pivoted rational LDL^T, returning `(weighted_sos_terms, eq_multipliers)` where
/// `target == sum_k w_k * (sum_r d_{kr} l_{kr}^2) + sum_e h_e * eq_e`.
#[allow(clippy::type_complexity)]
fn solve_weighted_sos(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    // Normalize badly-scaled targets (`||target||_inf > 4` or `< 1/4`) to `||target||_inf = 1`
    // so Clarabel SDP and rational snapping operate at optimal numerical conditioning,
    // then scale the exact rational SOS weights back by `max_abs` (100% exact!).
    let max_abs = target
        .terms()
        .values()
        .map(Signed::abs)
        .max()
        .unwrap_or_else(BigRational::one);
    if !max_abs.is_zero()
        && (max_abs > BigRational::from_integer(BigInt::from(4))
            || max_abs < BigRational::new(BigInt::from(1), BigInt::from(4)))
    {
        let norm_target = target.scale(&max_abs.recip());
        let (blocks, eqs) = solve_weighted_sos_unscaled(
            &norm_target,
            sos_deg,
            weights,
            eq_constraints,
            vars,
            limits,
        )
        .or_else(|| {
            if weights.len() > 1
                && weights[0].step_id.is_none()
                && sos_deg <= 6
                && sos_deg.is_multiple_of(2)
            {
                solve_weighted_sos_unscaled(
                    &norm_target,
                    sos_deg,
                    &weights[0..1],
                    eq_constraints,
                    vars,
                    limits,
                )
            } else {
                None
            }
        })
        .or_else(|| {
            if weights.len() == 2
                && weights[0].step_id.is_none()
                && sos_deg == 6
                && weights[1].poly.degree() >= 3
            {
                let mut trunc_w = weights.to_vec();
                trunc_w[0].basis.retain(|m| m.degree() <= 2);
                if !trunc_w[0].basis.is_empty() {
                    solve_weighted_sos_unscaled(
                        &norm_target,
                        sos_deg,
                        &trunc_w,
                        eq_constraints,
                        vars,
                        limits,
                    )
                    .or_else(|| {
                        solve_weighted_sos_dynamic_facial(
                            &norm_target,
                            sos_deg,
                            &trunc_w,
                            eq_constraints,
                            vars,
                            limits,
                        )
                    })
                } else {
                    None
                }
            } else {
                None
            }
        })
        .or_else(|| {
            if (2..=4).contains(&vars.len()) && sos_deg <= 8 {
                solve_weighted_sos_dynamic_facial(
                    &norm_target,
                    sos_deg,
                    weights,
                    eq_constraints,
                    vars,
                    limits,
                )
            } else {
                None
            }
        })?;
        let scaled_blocks = blocks
            .into_iter()
            .map(|(st, pairs)| {
                (
                    st,
                    pairs.into_iter().map(|(c, p)| (c * &max_abs, p)).collect(),
                )
            })
            .collect();
        let scaled_eqs = eqs
            .into_iter()
            .map(|(h, s)| (h.scale(&max_abs), s))
            .collect();
        return Some((scaled_blocks, scaled_eqs));
    }
    let res = solve_weighted_sos_unscaled(target, sos_deg, weights, eq_constraints, vars, limits);
    if res.is_some() {
        return res;
    }
    // Pure fallback 1: if `weights.len() > 1` (e.g., unused positive-orthant `a, b, c` blocks on a
    // globally-SOS polynomial like `(a^2+2)(b^2+2)(c^2+2) - 9*(ab+bc+ca)`), try `1`-only pure SOS!
    if weights.len() > 1
        && weights[0].step_id.is_none()
        && sos_deg <= 6
        && sos_deg.is_multiple_of(2)
        && let Some(res) = solve_weighted_sos_unscaled(
            target,
            sos_deg,
            &weights[0..1],
            eq_constraints,
            vars,
            limits,
        )
    {
        return Some(res);
    }
    // Pure fallback 1b: if `weights.len() == 2` with `sos_deg == 6` and a high-degree weight
    // `w_1` (`deg >= 3`, e.g. `(a^2-1)*(b^2-1)`), try truncating the `1`-block basis to degree `<= 2`
    // so unused degree-3 rows don't cause rank-deficiency in Clarabel!
    if weights.len() == 2
        && weights[0].step_id.is_none()
        && sos_deg == 6
        && weights[1].poly.degree() >= 3
    {
        let mut trunc_w = weights.to_vec();
        trunc_w[0].basis.retain(|m| m.degree() <= 2);
        if !trunc_w[0].basis.is_empty()
            && let Some(res) =
                solve_weighted_sos_unscaled(target, sos_deg, &trunc_w, eq_constraints, vars, limits)
        {
            return Some(res);
        }
    }
    // Pure fallback 2 (0% regression risk, 0ms cost on already-solved items):
    // Dynamically discover exact rational zeros (including asymmetric zeros like `(2, 4, 8)`,
    // `(4/5, 1/5, 0)`, `(1/6, 1/6, 2/3)`, `(1, 1, 1)`) and run exact rational Facial Reduction!
    if (2..=4).contains(&vars.len()) && sos_deg <= 8 {
        return solve_weighted_sos_dynamic_facial(
            target,
            sos_deg,
            weights,
            eq_constraints,
            vars,
            limits,
        );
    }
    None
}

#[allow(clippy::type_complexity)]
fn solve_weighted_sos_unscaled(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    // Exact Facial Reduction at any rational symmetric point `(c, ..., c)` (`c > 0`):
    // Handles homogeneous (`c = 1`), `sum x_i = 1` (`c = 1/n`), `sum x_i = K` (`c = K/n`),
    // AND per-block reduction when some weight blocks vanish at `(c, ..., c)` (e.g. WLOG `a - b >= 0`).
    let n_i = vars.len().max(1) as i64;
    let mut trial_cs: Vec<BigRational> = vec![
        BigRational::one(),
        BigRational::new(BigInt::from(1), BigInt::from(n_i)),
        BigRational::new(BigInt::from(2), BigInt::from(n_i)),
        BigRational::new(BigInt::from(3), BigInt::from(n_i)),
        BigRational::new(BigInt::from(1), BigInt::from(2)),
        BigRational::from_integer(BigInt::from(2)),
    ];
    trial_cs.dedup();
    for pt_c in &trial_cs {
        let target_zero = eval_poly_at_const(target, pt_c).is_zero();
        if !target_zero {
            continue;
        }
        let eqs_zero = eq_constraints
            .iter()
            .all(|(p, _)| eval_poly_at_const(p, pt_c).is_zero());
        if !eqs_zero {
            continue;
        }
        let mut all_nonneg = true;
        let mut reduce_block = Vec::with_capacity(weights.len());
        let mut any_reduced = false;
        for wb in weights {
            let val = eval_poly_at_const(&wb.poly, pt_c);
            if val.is_negative() {
                all_nonneg = false;
                break;
            }
            let do_reduce = val.is_positive();
            if do_reduce && wb.basis.len() >= 2 {
                any_reduced = true;
            }
            reduce_block.push(do_reduce);
        }
        if all_nonneg
            && any_reduced
            && let Some(res) = solve_weighted_sos_facial(
                target,
                sos_deg,
                weights,
                eq_constraints,
                vars,
                pt_c,
                &reduce_block,
                limits,
            )
        {
            return Some(res);
        }
    }

    // Multi-point Exact Rational Facial Reduction at boundary/pair-symmetric zeros
    // (e.g., `(1,1,0)` on `x^2+y^2+z^2=2`, `(2,2,-1)` on `a^2+b^2+c^2=9`, `(1/2,1/2,0)` on `x+y+z=1`).
    if vars.len() == 3
        && sos_deg <= 6
        && let Some(res) = solve_weighted_sos_multipoint_facial(
            target,
            sos_deg,
            weights,
            eq_constraints,
            vars,
            limits,
        )
    {
        return Some(res);
    }

    let is_homog = target.is_homogeneous().is_some();

    let mut eq_bases: Vec<Vec<Monomial>> = Vec::new();
    for (eq_p, _) in eq_constraints {
        let eq_deg = eq_p.degree();
        if eq_deg <= sos_deg {
            let max_m_deg = (sos_deg - eq_deg).min(if vars.len() <= 4 { 4 } else { 3 });
            let basis = gen_monomials(vars, 0, max_m_deg);
            eq_bases.push(basis);
        } else {
            eq_bases.push(Vec::new());
        }
    }

    let mut all_monoms: BTreeSet<Monomial> = target.terms().keys().cloned().collect();
    for wb in weights {
        for wm in wb.poly.terms().keys() {
            for (i, mi) in wb.basis.iter().enumerate() {
                for mj in &wb.basis[i..] {
                    if let Ok(m1) = mi.mul(mj, limits)
                        && let Ok(m2) = m1.mul(wm, limits)
                    {
                        all_monoms.insert(m2);
                    }
                }
            }
        }
    }
    for ((eq_p, _), basis) in eq_constraints.iter().zip(&eq_bases) {
        for em in eq_p.terms().keys() {
            for bm in basis {
                if let Ok(m) = em.mul(bm, limits) {
                    all_monoms.insert(m);
                }
            }
        }
    }
    let monom_list: Vec<Monomial> = all_monoms.into_iter().collect();
    let monom_idx: BTreeMap<Monomial, usize> = monom_list
        .iter()
        .enumerate()
        .map(|(i, m)| (m.clone(), i))
        .collect();
    let n_eq_rows = monom_list.len();

    let mut block_offsets = Vec::with_capacity(weights.len());
    let mut total_vars = 0usize;
    for wb in weights {
        let m = wb.basis.len();
        block_offsets.push((total_vars, m));
        total_vars += m * (m + 1) / 2;
    }
    let mut eq_var_offsets = Vec::with_capacity(eq_bases.len());
    for basis in &eq_bases {
        eq_var_offsets.push((total_vars, basis.len()));
        total_vars += basis.len();
    }
    if total_vars == 0 || total_vars > 1600 {
        return None;
    }

    let mut col_entries: Vec<Vec<(usize, f64)>> = vec![Vec::new(); total_vars];
    let mut b = vec![0.0f64; n_eq_rows];
    for (m, c) in target.terms() {
        if let Some(&row) = monom_idx.get(m) {
            b[row] = c.to_f64()?;
        }
    }

    let sqrt2 = std::f64::consts::SQRT_2;
    let mut cones: Vec<SupportedConeT<f64>> = vec![SupportedConeT::ZeroConeT(n_eq_rows)];
    let mut cur_row = n_eq_rows;

    for (bk, wb) in weights.iter().enumerate() {
        let (offset, m) = block_offsets[bk];
        if m == 0 {
            continue;
        }
        let svec_len = m * (m + 1) / 2;
        cones.push(SupportedConeT::PSDTriangleConeT(m));
        let mut idx_in_block = 0usize;
        for col in 0..m {
            for row in 0..=col {
                let var_id = offset + idx_in_block;
                let mult = if row == col { 1.0 } else { 2.0 };
                let svec_scale = if row == col { 1.0 } else { sqrt2 };
                col_entries[var_id].push((cur_row + idx_in_block, -svec_scale));
                if let Ok(b_prod) = wb.basis[row].mul(&wb.basis[col], limits) {
                    for (wm, wc) in wb.poly.terms() {
                        if let Ok(full_m) = b_prod.mul(wm, limits)
                            && let Some(&eq_row) = monom_idx.get(&full_m)
                        {
                            let val = wc.to_f64()? * mult;
                            col_entries[var_id].push((eq_row, val));
                        }
                    }
                }
                idx_in_block += 1;
            }
        }
        cur_row += svec_len;
        b.resize(cur_row, 0.0);
    }

    for (ei, ((eq_p, _), basis)) in eq_constraints.iter().zip(&eq_bases).enumerate() {
        let (offset, len) = eq_var_offsets[ei];
        for (bi, bm) in basis.iter().enumerate().take(len) {
            let var_id = offset + bi;
            for (em, ec) in eq_p.terms() {
                if let Ok(full_m) = bm.mul(em, limits)
                    && let Some(&eq_row) = monom_idx.get(&full_m)
                {
                    col_entries[var_id].push((eq_row, ec.to_f64()?));
                }
            }
        }
    }

    let mut colptr = Vec::with_capacity(total_vars + 1);
    let mut rowval = Vec::new();
    let mut nzval = Vec::new();
    colptr.push(0);
    for entries in &mut col_entries {
        entries.sort_by_key(|(r, _)| *r);
        let mut merged: Vec<(usize, f64)> = Vec::new();
        for &(r, v) in entries.iter() {
            if let Some(last) = merged.last_mut()
                && last.0 == r
            {
                last.1 += v;
                continue;
            }
            merged.push((r, v));
        }
        for (r, v) in merged {
            if v.abs() > 1e-15 {
                rowval.push(r);
                nzval.push(v);
            }
        }
        colptr.push(rowval.len());
    }

    let p_mat = CscMatrix::zeros((total_vars, total_vars));
    let q_vec = vec![0.0f64; total_vars];
    let a_mat = CscMatrix::new(cur_row, total_vars, colptr, rowval, nzval);
    let settings = DefaultSettings {
        verbose: false,
        max_iter: 100,
        time_limit: 1.5,
        tol_gap_abs: 1e-9,
        tol_gap_rel: 1e-9,
        tol_feas: 1e-9,
        ..Default::default()
    };
    let mut solver = DefaultSolver::new(&p_mat, &q_vec, &a_mat, &b, &cones, settings).ok()?;
    solver.solve();
    if !matches!(
        solver.solution.status,
        SolverStatus::Solved | SolverStatus::AlmostSolved
    ) {
        return None;
    }

    let sol = &solver.solution.x;
    // Try clean dyadic (power-of-2) snapping first so all Gram entries share a single
    // denominator `2^k` (eliminating prime-factor explosion in exact rational LDL^T!),
    // then fall back to continued-fraction `snap_rational`.
    for max_denom in [-8i64, -12, -16, 120, 2_520, 10_000] {
        if let Some(res) = extract_exact_rational_sos(
            target,
            weights,
            eq_constraints,
            &eq_bases,
            &block_offsets,
            &eq_var_offsets,
            sol,
            max_denom,
            is_homog,
            limits,
        ) {
            return Some(res);
        }
    }
    None
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn extract_exact_rational_sos(
    target: &Poly,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    eq_bases: &[Vec<Monomial>],
    block_offsets: &[(usize, usize)],
    eq_var_offsets: &[(usize, usize)],
    sol: &[f64],
    max_denom: i64,
    _is_homog: bool,
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let mut q_mats: Vec<Vec<Vec<BigRational>>> = Vec::with_capacity(weights.len());
    for (bk, _) in weights.iter().enumerate() {
        let (offset, m) = block_offsets[bk];
        let mut q = vec![vec![BigRational::zero(); m]; m];
        let mut idx = 0usize;
        for col in 0..m {
            for row in 0..=col {
                let raw = sol[offset + idx];
                let val = if raw.abs() < 1e-7 {
                    BigRational::zero()
                } else {
                    snap_gram_entry(raw, max_denom)?
                };
                q[row][col] = val.clone();
                q[col][row] = val;
                idx += 1;
            }
        }
        q_mats.push(q);
    }

    let mut eq_mults: Vec<(Poly, usize)> = Vec::new();
    for (ei, ((_, eq_step), basis)) in eq_constraints.iter().zip(eq_bases).enumerate() {
        let (offset, len) = eq_var_offsets[ei];
        let mut h = Poly::zero();
        for (bi, bm) in basis.iter().enumerate().take(len) {
            let raw = sol[offset + bi];
            if raw.abs() >= 1e-7 {
                let c = snap_gram_entry(raw, max_denom)?;
                let mp = monomial_to_poly(bm, limits)?;
                h = h.add(&mp.scale(&c), limits).ok()?;
            }
        }
        if !h.is_zero() {
            eq_mults.push((h, *eq_step));
        }
    }

    let mut approx = Poly::zero();
    for (bk, wb) in weights.iter().enumerate() {
        let m = wb.basis.len();
        let mut quad = Poly::zero();
        for i in 0..m {
            for j in i..m {
                let c = &q_mats[bk][i][j];
                if c.is_zero() {
                    continue;
                }
                let coeff = if i == j {
                    c.clone()
                } else {
                    c * BigRational::from_integer(BigInt::from(2))
                };
                let prod = wb.basis[i].mul(&wb.basis[j], limits).ok()?;
                let p = monomial_to_poly(&prod, limits)?;
                quad = quad.add(&p.scale(&coeff), limits).ok()?;
            }
        }
        let weighted = wb.poly.mul(&quad, limits).ok()?;
        approx = approx.add(&weighted, limits).ok()?;
    }
    for (h, eq_step) in &eq_mults {
        if let Some((eq_p, _)) = eq_constraints.iter().find(|(_, s)| s == eq_step) {
            let prod = h.mul(eq_p, limits).ok()?;
            approx = approx.add(&prod, limits).ok()?;
        }
    }

    let residual = target.sub(&approx, limits).ok()?;
    if !residual.is_zero() {
        let mut rem_res = residual;
        let res_terms: Vec<(Monomial, BigRational)> = rem_res
            .terms()
            .iter()
            .map(|(m, c)| (m.clone(), c.clone()))
            .collect();
        for (rm, rc) in res_terms {
            let mut repaired = false;
            'search_diag: for (bk, wb) in weights.iter().enumerate() {
                if wb.poly.num_terms() != 1 {
                    continue;
                }
                let Some((wm, wc)) = wb.poly.terms().iter().next() else {
                    continue;
                };
                for (i, mi) in wb.basis.iter().enumerate() {
                    if let Ok(sq) = mi.mul(mi, limits)
                        && let Ok(full) = sq.mul(wm, limits)
                        && full == rm
                    {
                        let delta = &rc / wc;
                        q_mats[bk][i][i] += delta;
                        repaired = true;
                        break 'search_diag;
                    }
                }
            }
            if !repaired {
                'search_off: for (bk, wb) in weights.iter().enumerate() {
                    if wb.poly.num_terms() != 1 {
                        continue;
                    }
                    let Some((wm, wc)) = wb.poly.terms().iter().next() else {
                        continue;
                    };
                    for (i, mi) in wb.basis.iter().enumerate() {
                        for (j, mj) in wb.basis.iter().enumerate().skip(i + 1) {
                            if let Ok(pr) = mi.mul(mj, limits)
                                && let Ok(full) = pr.mul(wm, limits)
                                && full == rm
                            {
                                let two = BigRational::from_integer(BigInt::from(2));
                                let delta = &rc / (wc * two);
                                q_mats[bk][i][j] += &delta;
                                q_mats[bk][j][i] += delta;
                                repaired = true;
                                break 'search_off;
                            }
                        }
                    }
                }
            }
            if repaired {
                let p = monomial_to_poly(&rm, limits)?;
                rem_res = rem_res.sub(&p.scale(&rc), limits).ok()?;
            }
        }
        if !rem_res.is_zero() {
            let poly_bases: Vec<Vec<Poly>> = weights
                .iter()
                .map(|wb| {
                    wb.basis
                        .iter()
                        .map(|m| monomial_to_poly(m, limits))
                        .collect::<Option<Vec<_>>>()
                })
                .collect::<Option<Vec<_>>>()?;
            if !exact_linear_repair_residual(
                &rem_res,
                weights,
                &poly_bases,
                eq_constraints,
                eq_bases,
                &mut q_mats,
                &mut eq_mults,
                limits,
            ) {
                return None;
            }
        }
    }

    let mut out_blocks = Vec::new();
    for (bk, wb) in weights.iter().enumerate() {
        let ldlt = rational_ldlt(&q_mats[bk], &wb.basis, limits)?;
        if !ldlt.is_empty() {
            out_blocks.push((wb.step_id, ldlt));
        }
    }
    Some((out_blocks, eq_mults))
}

/// Exact Rational Linear Projection (Peyrl-Parrilo repair):
/// Solves `A * delta = rem_res` in exact `BigRational` arithmetic via pivoted Gaussian elimination
/// with a 512-bit `BigInt` guard, prioritizing free equality multipliers `h_e` first, then
/// strictly positive diagonal Gram entries `Q[i][i] > 0`, then interior off-diagonal entries.
#[allow(clippy::too_many_arguments)]
fn exact_linear_repair_residual(
    rem_res: &Poly,
    weights: &[WeightBlock],
    poly_bases: &[Vec<Poly>],
    eq_constraints: &[(Poly, usize)],
    eq_bases: &[Vec<Monomial>],
    q_mats: &mut [Vec<Vec<BigRational>>],
    eq_mults: &mut Vec<(Poly, usize)>,
    limits: PolyLimits,
) -> bool {
    enum ColKind {
        Eq(usize, Monomial),
        Diag(usize, usize),
        OffDiag(usize, usize, usize),
    }

    let mut cols: Vec<(ColKind, Poly)> = Vec::new();
    const MAX_COLS: usize = 512;
    const MAX_ROWS: usize = 120;

    // Priority 1: Free equality multiplier columns (zero PSD risk!).
    'eq_loop: for (ei, ((eq_p, _), basis)) in eq_constraints.iter().zip(eq_bases).enumerate() {
        for bm in basis {
            if cols.len() >= MAX_COLS {
                break 'eq_loop;
            }
            if let Some(bp) = monomial_to_poly(bm, limits)
                && let Ok(prod) = bp.mul(eq_p, limits)
            {
                cols.push((ColKind::Eq(ei, bm.clone()), prod));
            }
        }
    }

    // Priority 2: Strictly positive diagonal entries `Q_k[i][i] > 0`.
    'diag_loop: for (bk, wb) in weights.iter().enumerate() {
        let m = poly_bases[bk].len();
        for i in 0..m {
            if cols.len() >= MAX_COLS {
                break 'diag_loop;
            }
            if q_mats[bk][i][i].is_positive()
                && let Ok(sq) = poly_bases[bk][i].mul(&poly_bases[bk][i], limits)
                && let Ok(prod) = wb.poly.mul(&sq, limits)
            {
                cols.push((ColKind::Diag(bk, i), prod));
            }
        }
    }

    // Priority 3: Interior off-diagonal entries `Q_k[i][j]` with `Q_k[i][i] > 0 && Q_k[j][j] > 0`.
    let two = BigRational::from_integer(BigInt::from(2));
    'off_loop: for (bk, wb) in weights.iter().enumerate() {
        let m = poly_bases[bk].len();
        for i in 0..m {
            if !q_mats[bk][i][i].is_positive() {
                continue;
            }
            for j in (i + 1)..m {
                if cols.len() >= MAX_COLS {
                    break 'off_loop;
                }
                if q_mats[bk][j][j].is_positive()
                    && let Ok(pr) = poly_bases[bk][i].mul(&poly_bases[bk][j], limits)
                    && let Ok(prod) = wb.poly.mul(&pr, limits)
                {
                    cols.push((ColKind::OffDiag(bk, i, j), prod.scale(&two)));
                }
            }
        }
    }

    if cols.is_empty() {
        return false;
    }

    // Collect all monomials appearing in `rem_res` or candidate columns.
    let mut all_monoms: BTreeSet<Monomial> = rem_res.terms().keys().cloned().collect();
    for (_, cp) in &cols {
        for m in cp.terms().keys() {
            all_monoms.insert(m.clone());
        }
    }
    if all_monoms.len() > MAX_ROWS {
        return false;
    }
    let monom_list: Vec<Monomial> = all_monoms.into_iter().collect();
    let monom_idx: BTreeMap<Monomial, usize> = monom_list
        .iter()
        .enumerate()
        .map(|(i, m)| (m.clone(), i))
        .collect();
    let n_rows = monom_list.len();
    let n_cols = cols.len();

    // Augmented matrix `[A | r]` of size `n_rows x (n_cols + 1)`.
    let mut mat: Vec<Vec<BigRational>> = vec![vec![BigRational::zero(); n_cols + 1]; n_rows];
    for (ci, (_, cp)) in cols.iter().enumerate() {
        for (m, c) in cp.terms() {
            if let Some(&ri) = monom_idx.get(m) {
                mat[ri][ci] = c.clone();
            }
        }
    }
    for (m, c) in rem_res.terms() {
        if let Some(&ri) = monom_idx.get(m) {
            mat[ri][n_cols] = c.clone();
        }
    }

    // Exact rational RREF with 512-bit BigInt guard.
    let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
    let mut cur_row = 0usize;
    for col in 0..n_cols {
        if cur_row >= n_rows {
            break;
        }
        let Some(piv_r) = (cur_row..n_rows).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(cur_row, piv_r);
        let piv_val = mat[cur_row][col].clone();
        for cell in &mut mat[cur_row][col..=n_cols] {
            if !cell.is_zero() {
                *cell /= &piv_val;
                if cell.numer().bits() > 2048 || cell.denom().bits() > 2048 {
                    return false;
                }
            }
        }
        for r in 0..n_rows {
            if r == cur_row || mat[r][col].is_zero() {
                continue;
            }
            let factor = mat[r][col].clone();
            for c in col..=n_cols {
                let sub = &factor * &mat[cur_row][c];
                if !sub.is_zero() {
                    mat[r][c] -= sub;
                    if mat[r][c].numer().bits() > 2048 || mat[r][c].denom().bits() > 2048 {
                        return false;
                    }
                }
            }
        }
        pivot_cols.push((cur_row, col));
        cur_row += 1;
    }

    // Verify consistency: every non-pivot row must have 0 RHS.
    for row in mat.iter().skip(cur_row) {
        if !row[n_cols].is_zero() {
            return false;
        }
    }

    // Apply the sparse exact rational adjustment `delta` to `eq_mults` and `q_mats`.
    for (pr, pc) in pivot_cols {
        let delta = &mat[pr][n_cols];
        if delta.is_zero() {
            continue;
        }
        match &cols[pc].0 {
            ColKind::Eq(ei, bm) => {
                let eq_step = eq_constraints[*ei].1;
                let Some(bp) = monomial_to_poly(bm, limits) else {
                    return false;
                };
                let add_p = bp.scale(delta);
                if let Some((existing_h, _)) = eq_mults.iter_mut().find(|(_, s)| *s == eq_step) {
                    let Ok(nh) = existing_h.add(&add_p, limits) else {
                        return false;
                    };
                    *existing_h = nh;
                } else {
                    eq_mults.push((add_p, eq_step));
                }
            }
            ColKind::Diag(bk, i) => {
                q_mats[*bk][*i][*i] += delta;
            }
            ColKind::OffDiag(bk, i, j) => {
                q_mats[*bk][*i][*j] += delta;
                q_mats[*bk][*j][*i] += delta;
            }
        }
    }
    true
}

/// Exact Facial Reduction at `(1, ..., 1)`:
fn eval_poly_at_const(p: &Poly, c: &BigRational) -> BigRational {
    if c.is_one() {
        return eval_poly_at_ones(p);
    }
    let mut sum = BigRational::zero();
    for (m, coeff) in p.terms() {
        let deg = m.degree() as i32;
        sum += coeff * c.pow(deg);
    }
    sum
}

fn rat_pow_signed(c: &BigRational, exp: i32) -> BigRational {
    if exp == 0 || c.is_one() {
        BigRational::one()
    } else {
        c.pow(exp)
    }
}

/// Exact Facial Reduction at `(c, ..., c)` (`c > 0`), applied per-block when `reduce_block[bk]` is true:
/// replaces `[m_0, ..., m_{k-1}]` with `w_i = m_i - c^(deg(m_i) - deg(m_{k-1})) * m_{k-1}`.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn solve_weighted_sos_facial(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    pt_c: &BigRational,
    reduce_block: &[bool],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let mut eq_bases: Vec<Vec<Monomial>> = Vec::new();
    for (eq_p, _) in eq_constraints {
        let eq_deg = eq_p.degree();
        if eq_deg <= sos_deg {
            let max_m_deg = (sos_deg - eq_deg).min(if vars.len() <= 4 { 4 } else { 3 });
            eq_bases.push(gen_monomials(vars, 0, max_m_deg));
        } else {
            eq_bases.push(Vec::new());
        }
    }

    let mut all_monoms: BTreeSet<Monomial> = target.terms().keys().cloned().collect();
    for (bk, wb) in weights.iter().enumerate() {
        if reduce_block[bk] && wb.basis.len() < 2 {
            continue;
        }
        for wm in wb.poly.terms().keys() {
            for (i, mi) in wb.basis.iter().enumerate() {
                for mj in &wb.basis[i..] {
                    if let Ok(m1) = mi.mul(mj, limits)
                        && let Ok(m2) = m1.mul(wm, limits)
                    {
                        all_monoms.insert(m2);
                    }
                }
            }
        }
    }
    for ((eq_p, _), basis) in eq_constraints.iter().zip(&eq_bases) {
        for em in eq_p.terms().keys() {
            for bm in basis {
                if let Ok(m) = em.mul(bm, limits) {
                    all_monoms.insert(m);
                }
            }
        }
    }
    let monom_list: Vec<Monomial> = all_monoms.into_iter().collect();
    let monom_idx: BTreeMap<Monomial, usize> = monom_list
        .iter()
        .enumerate()
        .map(|(i, m)| (m.clone(), i))
        .collect();
    let n_eq_rows = monom_list.len();

    let mut block_offsets = Vec::with_capacity(weights.len());
    let mut total_vars = 0usize;
    for (bk, wb) in weights.iter().enumerate() {
        let rm = if reduce_block[bk] {
            wb.basis.len().saturating_sub(1)
        } else {
            wb.basis.len()
        };
        block_offsets.push((total_vars, rm));
        total_vars += rm * (rm + 1) / 2;
    }
    let mut eq_var_offsets = Vec::with_capacity(eq_bases.len());
    for basis in &eq_bases {
        eq_var_offsets.push((total_vars, basis.len()));
        total_vars += basis.len();
    }
    if total_vars == 0 || total_vars > 1600 {
        return None;
    }

    let mut col_entries: Vec<Vec<(usize, f64)>> = vec![Vec::new(); total_vars];
    let mut b = vec![0.0f64; n_eq_rows];
    for (m, c) in target.terms() {
        if let Some(&row) = monom_idx.get(m) {
            b[row] = c.to_f64()?;
        }
    }

    let sqrt2 = std::f64::consts::SQRT_2;
    let mut cones: Vec<SupportedConeT<f64>> = vec![SupportedConeT::ZeroConeT(n_eq_rows)];
    let mut cur_row = n_eq_rows;

    for (bk, wb) in weights.iter().enumerate() {
        let (offset, rm) = block_offsets[bk];
        if rm == 0 {
            continue;
        }
        let svec_len = rm * (rm + 1) / 2;
        cones.push(SupportedConeT::PSDTriangleConeT(rm));
        let mut idx_in_block = 0usize;
        if reduce_block[bk] {
            let m_last = &wb.basis[rm];
            let deg_last = m_last.degree() as i32;
            let ratios: Vec<f64> = wb.basis[..rm]
                .iter()
                .map(|m| rat_pow_signed(pt_c, m.degree() as i32 - deg_last).to_f64())
                .collect::<Option<Vec<_>>>()?;
            for col in 0..rm {
                for row in 0..=col {
                    let var_id = offset + idx_in_block;
                    let mult = if row == col { 1.0 } else { 2.0 };
                    let svec_scale = if row == col { 1.0 } else { sqrt2 };
                    col_entries[var_id].push((cur_row + idx_in_block, -svec_scale));
                    let r_row = ratios[row];
                    let r_col = ratios[col];
                    let pairs = [
                        (1.0, &wb.basis[row], &wb.basis[col]),
                        (-r_col, &wb.basis[row], m_last),
                        (-r_row, &wb.basis[col], m_last),
                        (r_row * r_col, m_last, m_last),
                    ];
                    for (sgn, ma, mb) in pairs {
                        if let Ok(b_prod) = ma.mul(mb, limits) {
                            for (wm, wc) in wb.poly.terms() {
                                if let Ok(full_m) = b_prod.mul(wm, limits)
                                    && let Some(&eq_row) = monom_idx.get(&full_m)
                                {
                                    col_entries[var_id].push((eq_row, wc.to_f64()? * mult * sgn));
                                }
                            }
                        }
                    }
                    idx_in_block += 1;
                }
            }
        } else {
            for col in 0..rm {
                for row in 0..=col {
                    let var_id = offset + idx_in_block;
                    let mult = if row == col { 1.0 } else { 2.0 };
                    let svec_scale = if row == col { 1.0 } else { sqrt2 };
                    col_entries[var_id].push((cur_row + idx_in_block, -svec_scale));
                    if let Ok(b_prod) = wb.basis[row].mul(&wb.basis[col], limits) {
                        for (wm, wc) in wb.poly.terms() {
                            if let Ok(full_m) = b_prod.mul(wm, limits)
                                && let Some(&eq_row) = monom_idx.get(&full_m)
                            {
                                col_entries[var_id].push((eq_row, wc.to_f64()? * mult));
                            }
                        }
                    }
                    idx_in_block += 1;
                }
            }
        }
        cur_row += svec_len;
        b.resize(cur_row, 0.0);
    }

    for (ei, ((eq_p, _), basis)) in eq_constraints.iter().zip(&eq_bases).enumerate() {
        let (offset, len) = eq_var_offsets[ei];
        for (bi, bm) in basis.iter().enumerate().take(len) {
            let var_id = offset + bi;
            for (em, ec) in eq_p.terms() {
                if let Ok(full_m) = bm.mul(em, limits)
                    && let Some(&eq_row) = monom_idx.get(&full_m)
                {
                    col_entries[var_id].push((eq_row, ec.to_f64()?));
                }
            }
        }
    }

    let mut colptr = Vec::with_capacity(total_vars + 1);
    let mut rowval = Vec::new();
    let mut nzval = Vec::new();
    colptr.push(0);
    for entries in &mut col_entries {
        entries.sort_by_key(|(r, _)| *r);
        let mut merged: Vec<(usize, f64)> = Vec::new();
        for &(r, v) in entries.iter() {
            if let Some(last) = merged.last_mut()
                && last.0 == r
            {
                last.1 += v;
                continue;
            }
            merged.push((r, v));
        }
        for (r, v) in merged {
            if v.abs() > 1e-15 {
                rowval.push(r);
                nzval.push(v);
            }
        }
        colptr.push(rowval.len());
    }

    let p_mat = CscMatrix::zeros((total_vars, total_vars));
    let q_vec = vec![0.0f64; total_vars];
    let a_mat = CscMatrix::new(cur_row, total_vars, colptr, rowval, nzval);
    let settings = DefaultSettings {
        verbose: false,
        max_iter: 100,
        time_limit: 1.5,
        tol_gap_abs: 1e-9,
        tol_gap_rel: 1e-9,
        tol_feas: 1e-9,
        ..Default::default()
    };
    let mut solver = DefaultSolver::new(&p_mat, &q_vec, &a_mat, &b, &cones, settings).ok()?;
    solver.solve();
    if !matches!(
        solver.solution.status,
        SolverStatus::Solved | SolverStatus::AlmostSolved
    ) {
        return None;
    }

    let sol = &solver.solution.x;
    // Try clean dyadic (power-of-2) snapping first so all Gram entries share a single
    // denominator `2^k` (eliminating prime-factor explosion in exact rational LDL^T!),
    // then fall back to continued-fraction `snap_rational`.
    for max_denom in [-8i64, -12, -16, 120, 2_520, 10_000] {
        if let Some(res) = extract_exact_rational_sos_facial(
            target,
            weights,
            eq_constraints,
            &eq_bases,
            &block_offsets,
            &eq_var_offsets,
            pt_c,
            reduce_block,
            sol,
            max_denom,
            limits,
        ) {
            return Some(res);
        }
    }
    None
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn extract_exact_rational_sos_facial(
    target: &Poly,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    eq_bases: &[Vec<Monomial>],
    block_offsets: &[(usize, usize)],
    eq_var_offsets: &[(usize, usize)],
    pt_c: &BigRational,
    reduce_block: &[bool],
    sol: &[f64],
    max_denom: i64,
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let mut r_mats: Vec<Vec<Vec<BigRational>>> = Vec::with_capacity(weights.len());
    let mut poly_bases: Vec<Vec<Poly>> = Vec::with_capacity(weights.len());
    for (bk, wb) in weights.iter().enumerate() {
        let (offset, rm) = block_offsets[bk];
        let mut r = vec![vec![BigRational::zero(); rm]; rm];
        let mut idx = 0usize;
        for col in 0..rm {
            for row in 0..=col {
                let raw = sol[offset + idx];
                let val = if raw.abs() < 1e-7 {
                    BigRational::zero()
                } else {
                    snap_gram_entry(raw, max_denom)?
                };
                r[row][col] = val.clone();
                r[col][row] = val;
                idx += 1;
            }
        }
        r_mats.push(r);
        if rm == 0 {
            poly_bases.push(Vec::new());
        } else if reduce_block[bk] {
            let m_last = &wb.basis[rm];
            let deg_last = m_last.degree() as i32;
            let p_last = monomial_to_poly(m_last, limits)?;
            let mut pb = Vec::with_capacity(rm);
            for m in &wb.basis[..rm] {
                let pm = monomial_to_poly(m, limits)?;
                let ratio = rat_pow_signed(pt_c, m.degree() as i32 - deg_last);
                pb.push(pm.sub(&p_last.scale(&ratio), limits).ok()?);
            }
            poly_bases.push(pb);
        } else {
            let mut pb = Vec::with_capacity(rm);
            for m in &wb.basis[..rm] {
                pb.push(monomial_to_poly(m, limits)?);
            }
            poly_bases.push(pb);
        }
    }

    let mut eq_mults: Vec<(Poly, usize)> = Vec::new();
    for (ei, ((_, eq_step), basis)) in eq_constraints.iter().zip(eq_bases).enumerate() {
        let (offset, len) = eq_var_offsets[ei];
        let mut h = Poly::zero();
        for (bi, bm) in basis.iter().enumerate().take(len) {
            let raw = sol[offset + bi];
            if raw.abs() >= 1e-7 {
                let c = snap_gram_entry(raw, max_denom)?;
                let mp = monomial_to_poly(bm, limits)?;
                h = h.add(&mp.scale(&c), limits).ok()?;
            }
        }
        if !h.is_zero() {
            eq_mults.push((h, *eq_step));
        }
    }

    let mut approx = Poly::zero();
    for (bk, wb) in weights.iter().enumerate() {
        let rm = poly_bases[bk].len();
        let mut quad = Poly::zero();
        for i in 0..rm {
            for j in i..rm {
                let c = &r_mats[bk][i][j];
                if c.is_zero() {
                    continue;
                }
                let coeff = if i == j {
                    c.clone()
                } else {
                    c * BigRational::from_integer(BigInt::from(2))
                };
                let prod = poly_bases[bk][i].mul(&poly_bases[bk][j], limits).ok()?;
                quad = quad.add(&prod.scale(&coeff), limits).ok()?;
            }
        }
        let weighted = wb.poly.mul(&quad, limits).ok()?;
        approx = approx.add(&weighted, limits).ok()?;
    }
    for (h, eq_step) in &eq_mults {
        if let Some((eq_p, _)) = eq_constraints.iter().find(|(_, s)| s == eq_step) {
            let prod = h.mul(eq_p, limits).ok()?;
            approx = approx.add(&prod, limits).ok()?;
        }
    }

    let mut rem_res = target.sub(&approx, limits).ok()?;
    if !rem_res.is_zero() {
        let two = BigRational::from_integer(BigInt::from(2));
        // Facial-preserving residual repair: adjusting `R[i][j]` preserves `Q * 1 = 0` identically.
        let mut guard = 0usize;
        while !rem_res.is_zero() && guard < 64 {
            guard += 1;
            let terms: Vec<(Monomial, BigRational)> = rem_res
                .terms()
                .iter()
                .map(|(m, c)| (m.clone(), c.clone()))
                .collect();
            let mut any_repaired = false;
            for (rm_mon, rc) in terms {
                let cur_c = rem_res
                    .terms()
                    .get(&rm_mon)
                    .cloned()
                    .unwrap_or_else(BigRational::zero);
                if cur_c.is_zero() {
                    continue;
                }
                let _ = rc;
                let mut repaired = false;
                'diag: for (bk, wb) in weights.iter().enumerate() {
                    let rm = poly_bases[bk].len();
                    if rm == 0 || wb.poly.num_terms() != 1 {
                        continue;
                    }
                    let Some((wm, wc)) = wb.poly.terms().iter().next() else {
                        continue;
                    };
                    for i in 0..rm {
                        if let Ok(sq) = wb.basis[i].mul(&wb.basis[i], limits)
                            && let Ok(full) = sq.mul(wm, limits)
                            && full == rm_mon
                        {
                            let delta = &cur_c / wc;
                            r_mats[bk][i][i] += &delta;
                            let w_sq = poly_bases[bk][i].mul(&poly_bases[bk][i], limits).ok()?;
                            let contrib = wb.poly.mul(&w_sq, limits).ok()?.scale(&delta);
                            rem_res = rem_res.sub(&contrib, limits).ok()?;
                            repaired = true;
                            any_repaired = true;
                            break 'diag;
                        }
                    }
                }
                if !repaired {
                    'off: for (bk, wb) in weights.iter().enumerate() {
                        let rm = poly_bases[bk].len();
                        if rm < 2 || wb.poly.num_terms() != 1 {
                            continue;
                        }
                        let Some((wm, wc)) = wb.poly.terms().iter().next() else {
                            continue;
                        };
                        for i in 0..rm {
                            for j in (i + 1)..rm {
                                if let Ok(pr) = wb.basis[i].mul(&wb.basis[j], limits)
                                    && let Ok(full) = pr.mul(wm, limits)
                                    && full == rm_mon
                                {
                                    let delta = &cur_c / (wc * &two);
                                    r_mats[bk][i][j] += &delta;
                                    r_mats[bk][j][i] += &delta;
                                    let w_pr =
                                        poly_bases[bk][i].mul(&poly_bases[bk][j], limits).ok()?;
                                    let contrib =
                                        wb.poly.mul(&w_pr, limits).ok()?.scale(&(&delta * &two));
                                    rem_res = rem_res.sub(&contrib, limits).ok()?;
                                    any_repaired = true;
                                    break 'off;
                                }
                            }
                        }
                    }
                }
            }
            if !any_repaired {
                break;
            }
        }
        if !rem_res.is_zero()
            && !exact_linear_repair_residual(
                &rem_res,
                weights,
                &poly_bases,
                eq_constraints,
                eq_bases,
                &mut r_mats,
                &mut eq_mults,
                limits,
            )
        {
            return None;
        }
    }

    let mut out_blocks = Vec::new();
    for (bk, wb) in weights.iter().enumerate() {
        if poly_bases[bk].is_empty() {
            continue;
        }
        let ldlt = rational_ldlt_polys(&r_mats[bk], &poly_bases[bk], limits)?;
        if !ldlt.is_empty() {
            out_blocks.push((wb.step_id, ldlt));
        }
    }
    Some((out_blocks, eq_mults))
}

fn eval_monom_at_pt(m: &Monomial, vars: &[String], pt: &[BigRational]) -> BigRational {
    let mut acc = BigRational::one();
    for (v, &e) in m.powers() {
        if let Some(pos) = vars.iter().position(|x| x == v) {
            if pt[pos].is_zero() {
                if e > 0 {
                    return BigRational::zero();
                }
            } else {
                acc *= pt[pos].pow(e as i32);
            }
        }
    }
    acc
}

fn eval_poly_at_pt(p: &Poly, vars: &[String], pt: &[BigRational]) -> BigRational {
    let mut sum = BigRational::zero();
    for (m, c) in p.terms() {
        sum += c * eval_monom_at_pt(m, vars, pt);
    }
    sum
}

/// Compute an exact rational basis for the right nullspace `{v : M * v = 0}` via RREF.
fn rational_nullspace_basis(
    mut mat: Vec<Vec<BigRational>>,
    n_cols: usize,
) -> Vec<Vec<BigRational>> {
    let n_rows = mat.len();
    let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
    let mut row = 0usize;
    for col in 0..n_cols {
        if row >= n_rows {
            break;
        }
        let Some(piv) = (row..n_rows).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(row, piv);
        let pv = mat[row][col].clone();
        for cell in mat[row].iter_mut().take(n_cols).skip(col) {
            *cell = &*cell / &pv;
        }
        for r in 0..n_rows {
            if r != row && !mat[r][col].is_zero() {
                let factor = mat[r][col].clone();
                for c in col..n_cols {
                    let sub = &factor * &mat[row][c];
                    mat[r][c] -= sub;
                }
            }
        }
        pivot_cols.push((row, col));
        row += 1;
    }

    let pivot_set: BTreeSet<usize> = pivot_cols.iter().map(|&(_, c)| c).collect();
    let mut basis = Vec::new();
    for fc in 0..n_cols {
        if pivot_set.contains(&fc) {
            continue;
        }
        let mut v = vec![BigRational::zero(); n_cols];
        v[fc] = BigRational::one();
        for &(pr, pc) in &pivot_cols {
            if !mat[pr][fc].is_zero() {
                v[pc] = -mat[pr][fc].clone();
            }
        }
        basis.push(v);
    }
    basis
}

/// Multi-point Exact Rational Facial Reduction at exact rational boundary/pair-symmetric zeros.
#[allow(clippy::type_complexity)]
fn solve_weighted_sos_multipoint_facial(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let nv = vars.len();
    if nv != 3 {
        return None;
    }
    let rat = |n: i64, d: i64| BigRational::new(BigInt::from(n), BigInt::from(d));
    let mut cand_pts: Vec<Vec<BigRational>> = Vec::new();
    let push_perms =
        |pts: &mut Vec<Vec<BigRational>>, a: BigRational, b: BigRational, c: BigRational| {
            for p in [
                vec![a.clone(), b.clone(), c.clone()],
                vec![a.clone(), c.clone(), b.clone()],
                vec![b.clone(), a.clone(), c.clone()],
                vec![b.clone(), c.clone(), a.clone()],
                vec![c.clone(), a.clone(), b.clone()],
                vec![c, b, a],
            ] {
                if !pts.contains(&p) {
                    pts.push(p);
                }
            }
        };
    for (n, d) in [(1, 1), (1, 2), (3, 2), (2, 1)] {
        push_perms(&mut cand_pts, rat(n, d), rat(n, d), rat(0, 1));
    }
    for n in [1, 2, 3] {
        push_perms(&mut cand_pts, rat(n, 1), rat(0, 1), rat(0, 1));
    }
    push_perms(&mut cand_pts, rat(2, 1), rat(2, 1), rat(-1, 1));
    push_perms(&mut cand_pts, rat(1, 1), rat(1, 1), rat(-1, 1));
    push_perms(&mut cand_pts, rat(1, 1), rat(1, 1), rat(-2, 1));
    push_perms(&mut cand_pts, rat(1, 1), rat(-1, 1), rat(0, 1));

    let mut active_pts: Vec<Vec<BigRational>> = Vec::new();
    for pt in cand_pts {
        if !eval_poly_at_pt(target, vars, &pt).is_zero() {
            continue;
        }
        if !eq_constraints
            .iter()
            .all(|(p, _)| eval_poly_at_pt(p, vars, &pt).is_zero())
        {
            continue;
        }
        if !weights
            .iter()
            .all(|wb| !eval_poly_at_pt(&wb.poly, vars, &pt).is_negative())
        {
            continue;
        }
        active_pts.push(pt);
    }
    if active_pts.is_empty() {
        return None;
    }
    solve_weighted_sos_facial_at_points(
        target,
        sos_deg,
        weights,
        eq_constraints,
        vars,
        &active_pts,
        limits,
    )
}

/// Pure fallback: dynamically discover exact rational zeros (asymmetric, boundary, or symmetric)
/// of `target` on `{ eq_constraints == 0, weights >= 0 }` and run exact rational Facial Reduction!
#[allow(clippy::type_complexity)]
fn solve_weighted_sos_dynamic_facial(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let nv = vars.len();
    let eval_f64 = |p: &Poly, x: &[f64]| -> f64 {
        let mut s = 0.0;
        for (m, c) in p.terms() {
            let mut t = c.to_f64().unwrap_or(0.0);
            for (i, v) in vars.iter().enumerate() {
                let e = m.powers().get(v).copied().unwrap_or(0);
                if e > 0 {
                    t *= x[i].powi(e as i32);
                }
            }
            s += t;
        }
        s
    };

    let obj = |x: &[f64]| -> f64 {
        let tv = eval_f64(target, x);
        let mut pen = tv * tv;
        for (eq_p, _) in eq_constraints {
            let ev = eval_f64(eq_p, x);
            pen += 100.0 * ev * ev;
        }
        for wb in weights {
            if wb.step_id.is_some() {
                let wv = eval_f64(&wb.poly, x);
                if wv < 0.0 {
                    pen += 1000.0 * wv * wv;
                }
            }
        }
        pen
    };

    let mut active_pts: Vec<Vec<BigRational>> = Vec::new();
    let mut try_add_pt = |pt: Vec<BigRational>| {
        if active_pts.len() >= 12 || active_pts.contains(&pt) {
            return;
        }
        if !eval_poly_at_pt(target, vars, &pt).is_zero() {
            return;
        }
        if !eq_constraints
            .iter()
            .all(|(p, _)| eval_poly_at_pt(p, vars, &pt).is_zero())
        {
            return;
        }
        if !weights
            .iter()
            .all(|wb| !eval_poly_at_pt(&wb.poly, vars, &pt).is_negative())
        {
            return;
        }
        active_pts.push(pt);
    };

    // Include `(c, ..., c)` for common rational `c` (`1, 1/2, 1/3, 2`).
    for (num, den) in [(1i64, 1i64), (1, 2), (1, 3), (2, 1)] {
        let r = BigRational::new(BigInt::from(num), BigInt::from(den));
        try_add_pt(vec![r; nv]);
    }
    // For 3-variable problems (e.g., sphere `a^2+b^2+c^2 = 9` with zeros `(-1, 2, 2)`),
    // scan the tiny `[-2..=2]^3` integer lattice (125 points, < 0.1 ms)!
    if nv == 3 {
        for a in -2..=2i64 {
            for b in -2..=2i64 {
                for c in -2..=2i64 {
                    try_add_pt(vec![
                        BigRational::from_integer(BigInt::from(a)),
                        BigRational::from_integer(BigInt::from(b)),
                        BigRational::from_integer(BigInt::from(c)),
                    ]);
                }
            }
        }
    }

    // Fast numerical minimization from 16 deterministic starts to discover asymmetric rational zeros
    // (e.g., `(2, 4, 8)`, `(4/5, 1/5, 0)`, `(1/6, 1/6, 2/3)`).
    let mut seed: u64 = 0x9E37_79B9_7F4A_7C15 ^ (nv as u64);
    let mut next_u = || -> f64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed as f64) / (u64::MAX as f64)
    };
    for start in 0..16 {
        let mut x: Vec<f64> = (0..nv)
            .map(|i| {
                let u = next_u();
                if start == 0 {
                    (i + 1) as f64 * 2.0
                } else if start < 8 {
                    0.1 + 9.0 * u
                } else {
                    (u - 0.2) * 3.0
                }
            })
            .collect();
        let mut cur = obj(&x);
        let mut step = 1.0;
        for _ in 0..70 {
            let mut improved = false;
            for d in 0..nv {
                for dir in [-1.0, 1.0] {
                    let mut cand = x.clone();
                    cand[d] += dir * step;
                    let v = obj(&cand);
                    if v < cur - 1e-14 {
                        x = cand;
                        cur = v;
                        improved = true;
                    }
                }
            }
            if !improved {
                step *= 0.5;
                if step < 1e-7 {
                    break;
                }
            }
        }
        if cur < 1e-6 {
            let mut snapped = Vec::with_capacity(nv);
            let mut ok = true;
            for &xi in &x {
                if let Some(r) = snap_f64_rational(xi, 16) {
                    snapped.push(r);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                try_add_pt(snapped);
            }
        }
    }

    if active_pts.is_empty() {
        return None;
    }
    solve_weighted_sos_facial_at_points(
        target,
        sos_deg,
        weights,
        eq_constraints,
        vars,
        &active_pts,
        limits,
    )
}

fn snap_f64_rational(x: f64, max_den: i64) -> Option<BigRational> {
    if !x.is_finite() {
        return None;
    }
    let mut best: Option<(f64, i64, i64)> = None;
    for d in 1..=max_den {
        let n = (x * (d as f64)).round() as i64;
        let err = ((n as f64) / (d as f64) - x).abs();
        if err < 1e-3 && best.as_ref().is_none_or(|(be, _, _)| err < *be) {
            best = Some((err, n, d));
        }
    }
    let (_, n, d) = best?;
    Some(BigRational::new(BigInt::from(n), BigInt::from(d)))
}

#[allow(clippy::type_complexity)]
fn solve_weighted_sos_facial_at_points(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    active_pts: &[Vec<BigRational>],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    // Build exact rational nullspace polynomial basis for each weight block.
    let mut poly_bases: Vec<Vec<Poly>> = Vec::with_capacity(weights.len());
    let mut any_reduced = false;
    for wb in weights {
        let block_pts: Vec<&Vec<BigRational>> = active_pts
            .iter()
            .filter(|pt| eval_poly_at_pt(&wb.poly, vars, pt).is_positive())
            .collect();
        if block_pts.is_empty() {
            let mut pb = Vec::with_capacity(wb.basis.len());
            for m in &wb.basis {
                pb.push(monomial_to_poly(m, limits)?);
            }
            poly_bases.push(pb);
        } else {
            let mat: Vec<Vec<BigRational>> = block_pts
                .iter()
                .map(|pt| {
                    wb.basis
                        .iter()
                        .map(|m| eval_monom_at_pt(m, vars, pt))
                        .collect()
                })
                .collect();
            let null_vecs = rational_nullspace_basis(mat, wb.basis.len());
            if null_vecs.len() < wb.basis.len() {
                any_reduced = true;
            }
            let mut pb = Vec::with_capacity(null_vecs.len());
            for nv in null_vecs {
                let mut p = Poly::zero();
                for (ci, coeff) in nv.iter().enumerate() {
                    if !coeff.is_zero() {
                        let mp = monomial_to_poly(&wb.basis[ci], limits)?;
                        p = p.add(&mp.scale(coeff), limits).ok()?;
                    }
                }
                pb.push(p);
            }
            poly_bases.push(pb);
        }
    }
    if !any_reduced {
        return None;
    }

    let is_homog = target.is_homogeneous().is_some();
    let mut eq_bases: Vec<Vec<Monomial>> = Vec::new();
    for (eq_p, _) in eq_constraints {
        let eq_deg = eq_p.degree();
        if eq_deg <= sos_deg {
            let max_m_deg = (sos_deg - eq_deg).min(4);
            eq_bases.push(gen_monomials(vars, 0, max_m_deg));
        } else {
            eq_bases.push(Vec::new());
        }
    }

    let min_t_deg = if is_homog { sos_deg } else { 0 };
    let all_monoms = gen_monomials(vars, min_t_deg, sos_deg);
    let monom_idx: BTreeMap<Monomial, usize> = all_monoms
        .iter()
        .enumerate()
        .map(|(i, m)| (m.clone(), i))
        .collect();
    let n_eq_rows = all_monoms.len();

    let mut total_vars = 0usize;
    let mut block_offsets: Vec<(usize, usize)> = Vec::new();
    for pb in &poly_bases {
        let rm = pb.len();
        block_offsets.push((total_vars, rm));
        total_vars += rm * (rm + 1) / 2;
    }
    let mut eq_var_offsets: Vec<(usize, usize)> = Vec::new();
    for basis in &eq_bases {
        eq_var_offsets.push((total_vars, basis.len()));
        total_vars += basis.len();
    }
    if total_vars == 0 || total_vars > 1600 {
        return None;
    }

    let mut col_entries: Vec<Vec<(usize, f64)>> = vec![Vec::new(); total_vars];
    let mut b = vec![0.0f64; n_eq_rows];
    for (m, c) in target.terms() {
        if let Some(&row) = monom_idx.get(m) {
            b[row] = c.to_f64()?;
        }
    }

    let sqrt2 = std::f64::consts::SQRT_2;
    let mut cones: Vec<SupportedConeT<f64>> = vec![SupportedConeT::ZeroConeT(n_eq_rows)];
    let mut cur_row = n_eq_rows;

    for (bk, wb) in weights.iter().enumerate() {
        let (offset, rm) = block_offsets[bk];
        if rm == 0 {
            continue;
        }
        let svec_len = rm * (rm + 1) / 2;
        cones.push(SupportedConeT::PSDTriangleConeT(rm));
        let mut idx_in_block = 0usize;
        for col in 0..rm {
            for row in 0..=col {
                let var_id = offset + idx_in_block;
                let mult = if row == col { 1.0 } else { 2.0 };
                let svec_scale = if row == col { 1.0 } else { sqrt2 };
                col_entries[var_id].push((cur_row + idx_in_block, -svec_scale));
                let prod = poly_bases[bk][row]
                    .mul(&poly_bases[bk][col], limits)
                    .ok()?
                    .mul(&wb.poly, limits)
                    .ok()?;
                for (pm, pc) in prod.terms() {
                    if let Some(&r) = monom_idx.get(pm) {
                        let v = pc.to_f64()? * mult;
                        if v != 0.0 {
                            col_entries[var_id].push((r, v));
                        }
                    }
                }
                idx_in_block += 1;
            }
        }
        cur_row += svec_len;
    }

    for (ei, ((eq_p, _), basis)) in eq_constraints.iter().zip(&eq_bases).enumerate() {
        let (offset, len) = eq_var_offsets[ei];
        for (bi, bm) in basis.iter().enumerate().take(len) {
            let var_id = offset + bi;
            for (em, ec) in eq_p.terms() {
                if let Ok(prod_m) = bm.mul(em, limits)
                    && let Some(&r) = monom_idx.get(&prod_m)
                {
                    let v = -ec.to_f64()?;
                    if v != 0.0 {
                        col_entries[var_id].push((r, v));
                    }
                }
            }
        }
    }

    let total_rows = cur_row;
    let mut full_b = vec![0.0f64; total_rows];
    full_b[..n_eq_rows].copy_from_slice(&b);

    let mut colptr = Vec::with_capacity(total_vars + 1);
    let mut rowval = Vec::new();
    let mut nzval = Vec::new();
    colptr.push(0usize);
    for entries in &mut col_entries {
        entries.sort_by_key(|&(r, _)| r);
        let mut merged: Vec<(usize, f64)> = Vec::new();
        for (r, v) in entries.drain(..) {
            if let Some(last) = merged.last_mut()
                && last.0 == r
            {
                last.1 += v;
                continue;
            }
            merged.push((r, v));
        }
        for (r, v) in merged {
            if v != 0.0 {
                rowval.push(r);
                nzval.push(v);
            }
        }
        colptr.push(rowval.len());
    }

    let a_mat = CscMatrix::new(total_rows, total_vars, colptr, rowval, nzval);
    let p_mat = CscMatrix::zeros((total_vars, total_vars));
    let mut q_obj = vec![0.0f64; total_vars];
    for &(offset, rm) in &block_offsets {
        if rm == 0 {
            continue;
        }
        let mut idx_in_block = 0usize;
        for col in 0..rm {
            for row in 0..=col {
                if row == col {
                    q_obj[offset + idx_in_block] = 1e-3;
                }
                idx_in_block += 1;
            }
        }
    }

    let settings = DefaultSettings {
        verbose: false,
        max_iter: 150,
        time_limit: 1.5,
        tol_gap_abs: 1e-9,
        tol_gap_rel: 1e-9,
        tol_feas: 1e-9,
        ..Default::default()
    };
    let mut solver = DefaultSolver::new(&p_mat, &q_obj, &a_mat, &full_b, &cones, settings).ok()?;
    solver.solve();
    if !matches!(
        solver.solution.status,
        SolverStatus::Solved | SolverStatus::AlmostSolved
    ) {
        return None;
    }

    let sol = &solver.solution.x;
    for max_denom in [120i64, 1000, 10000] {
        let mut r_mats: Vec<Vec<Vec<BigRational>>> = Vec::with_capacity(weights.len());
        let mut snap_ok = true;
        for &(offset, rm) in &block_offsets {
            let mut r = vec![vec![BigRational::zero(); rm]; rm];
            let mut idx = 0usize;
            for col in 0..rm {
                for row in 0..=col {
                    let raw = sol[offset + idx];
                    let val = if raw.abs() < 1e-7 {
                        BigRational::zero()
                    } else if let Some(v) = snap_gram_entry(raw, max_denom) {
                        v
                    } else {
                        snap_ok = false;
                        break;
                    };
                    r[row][col] = val.clone();
                    r[col][row] = val;
                    idx += 1;
                }
                if !snap_ok {
                    break;
                }
            }
            if !snap_ok {
                break;
            }
            r_mats.push(r);
        }
        if !snap_ok {
            continue;
        }

        let mut eq_mults: Vec<(Poly, usize)> = Vec::new();
        for (ei, ((_, eq_step), basis)) in eq_constraints.iter().zip(&eq_bases).enumerate() {
            let (offset, len) = eq_var_offsets[ei];
            let mut h = Poly::zero();
            for (bi, bm) in basis.iter().enumerate().take(len) {
                let raw = sol[offset + bi];
                if raw.abs() >= 1e-7 {
                    let Some(c) = snap_gram_entry(raw, max_denom) else {
                        snap_ok = false;
                        break;
                    };
                    let Some(mp) = monomial_to_poly(bm, limits) else {
                        snap_ok = false;
                        break;
                    };
                    let Ok(nh) = h.add(&mp.scale(&c), limits) else {
                        snap_ok = false;
                        break;
                    };
                    h = nh;
                }
            }
            if !snap_ok {
                break;
            }
            if !h.is_zero() {
                eq_mults.push((h, *eq_step));
            }
        }
        if !snap_ok {
            continue;
        }

        let mut approx = Poly::zero();
        for (bk, wb) in weights.iter().enumerate() {
            let rm = poly_bases[bk].len();
            let mut quad = Poly::zero();
            for i in 0..rm {
                for j in i..rm {
                    let c = &r_mats[bk][i][j];
                    if c.is_zero() {
                        continue;
                    }
                    let coeff = if i == j { c.clone() } else { c + c };
                    let Ok(pij) = poly_bases[bk][i].mul(&poly_bases[bk][j], limits) else {
                        snap_ok = false;
                        break;
                    };
                    let Ok(nq) = quad.add(&pij.scale(&coeff), limits) else {
                        snap_ok = false;
                        break;
                    };
                    quad = nq;
                }
                if !snap_ok {
                    break;
                }
            }
            if !snap_ok {
                break;
            }
            if !quad.is_zero() {
                let Ok(wquad) = quad.mul(&wb.poly, limits) else {
                    snap_ok = false;
                    break;
                };
                let Ok(na) = approx.add(&wquad, limits) else {
                    snap_ok = false;
                    break;
                };
                approx = na;
            }
        }
        if !snap_ok {
            continue;
        }
        for (h, eq_step) in &eq_mults {
            if let Some((eq_p, _)) = eq_constraints.iter().find(|(_, s)| s == eq_step) {
                let Ok(prod) = h.mul(eq_p, limits) else {
                    snap_ok = false;
                    break;
                };
                let Ok(na) = approx.sub(&prod, limits) else {
                    snap_ok = false;
                    break;
                };
                approx = na;
            }
        }
        if !snap_ok {
            continue;
        }

        let Ok(residual) = target.sub(&approx, limits) else {
            continue;
        };
        if !residual.is_zero()
            && !exact_linear_repair_residual(
                &residual,
                weights,
                &poly_bases,
                eq_constraints,
                &eq_bases,
                &mut r_mats,
                &mut eq_mults,
                limits,
            )
        {
            continue;
        }

        let mut out_blocks = Vec::new();
        let mut ldlt_ok = true;
        for (bk, wb) in weights.iter().enumerate() {
            if poly_bases[bk].is_empty() {
                continue;
            }
            if let Some(ldlt) = rational_ldlt_polys(&r_mats[bk], &poly_bases[bk], limits) {
                if !ldlt.is_empty() {
                    out_blocks.push((wb.step_id, ldlt));
                }
            } else {
                ldlt_ok = false;
                break;
            }
        }
        if ldlt_ok {
            return Some((out_blocks, eq_mults));
        }
    }
    None
}

/// Build weight blocks for polynomial `boosted` up to degree `sos_deg`.
/// Returns `(weights, local_steps, strict_steps)`.
fn build_weight_blocks(
    boosted: &Poly,
    sos_deg: u32,
    all_vars: &[String],
    base_nonneg: &[(Poly, usize)],
    base_strict: &BTreeSet<usize>,
    base_step_len: usize,
    limits: PolyLimits,
) -> (Vec<WeightBlock>, Vec<L0Rule>, BTreeSet<usize>) {
    let is_homog = boosted.is_homogeneous().is_some() && sos_deg == boosted.degree();
    let mut weights: Vec<WeightBlock> = Vec::new();
    let mut local_steps: Vec<L0Rule> = Vec::new();
    let mut strict_set: BTreeSet<usize> = base_strict.clone();

    if !is_homog || sos_deg.is_multiple_of(2) {
        let half = sos_deg / 2;
        let min_d = if is_homog { half } else { 0 };
        weights.push(WeightBlock {
            poly: Poly::one(),
            step_id: None,
            basis: gen_monomials(all_vars, min_d, half),
        });
    }

    for (gp, gs) in base_nonneg {
        let gd = gp.degree();
        if gd > sos_deg {
            continue;
        }
        let rem = sos_deg - gd;
        if is_homog && !rem.is_multiple_of(2) {
            continue;
        }
        let half = rem / 2;
        let min_d = if is_homog { half } else { 0 };
        let basis = gen_monomials(all_vars, min_d, half);
        if !basis.is_empty() {
            weights.push(WeightBlock {
                poly: gp.clone(),
                step_id: Some(*gs),
                basis,
            });
        }
    }

    if base_nonneg.len() <= 4 || (base_nonneg.len() <= 6 && sos_deg <= 4) {
        for i in 0..base_nonneg.len() {
            for j in (i + 1)..base_nonneg.len() {
                let Ok(prod) = base_nonneg[i].0.mul(&base_nonneg[j].0, limits) else {
                    continue;
                };
                let gd = prod.degree();
                if gd > sos_deg {
                    continue;
                }
                let rem = sos_deg - gd;
                if is_homog && !rem.is_multiple_of(2) {
                    continue;
                }
                let half = rem / 2;
                let min_d = if is_homog { half } else { 0 };
                let basis = gen_monomials(all_vars, min_d, half);
                if !basis.is_empty() {
                    let prod_step = base_step_len + local_steps.len();
                    if base_strict.contains(&base_nonneg[i].1)
                        && base_strict.contains(&base_nonneg[j].1)
                    {
                        local_steps.push(L0Rule::MulPos(base_nonneg[i].1, base_nonneg[j].1));
                        strict_set.insert(prod_step);
                    } else {
                        local_steps.push(L0Rule::MulNonNeg(base_nonneg[i].1, base_nonneg[j].1));
                    }
                    weights.push(WeightBlock {
                        poly: prod,
                        step_id: Some(prod_step),
                        basis,
                    });
                }
            }
        }
    }

    // Triple product weight `v_0 * v_1 * v_2 >= 0` when 3 single-variable nonneg generators exist
    // (even when extra higher-degree inequality assumptions are present, e.g. `a^4+b^4+c^4 <= 2*(a^2b^2+...)`).
    let single_var_nonneg: Vec<&(Poly, usize)> = base_nonneg
        .iter()
        .filter(|(p, _)| p.degree() == 1 && p.num_terms() == 1)
        .collect();
    if single_var_nonneg.len() == 3
        && let Ok(p01) = single_var_nonneg[0].0.mul(&single_var_nonneg[1].0, limits)
        && let Ok(p012) = p01.mul(&single_var_nonneg[2].0, limits)
    {
        let gd = p012.degree();
        if gd <= sos_deg {
            let rem = sos_deg - gd;
            if !is_homog || rem.is_multiple_of(2) {
                let half = rem / 2;
                let min_d = if is_homog { half } else { 0 };
                let basis = gen_monomials(all_vars, min_d, half);
                if !basis.is_empty() {
                    let s01 = base_step_len + local_steps.len();
                    let strict_01 = base_strict.contains(&single_var_nonneg[0].1)
                        && base_strict.contains(&single_var_nonneg[1].1);
                    if strict_01 {
                        local_steps.push(L0Rule::MulPos(
                            single_var_nonneg[0].1,
                            single_var_nonneg[1].1,
                        ));
                        strict_set.insert(s01);
                    } else {
                        local_steps.push(L0Rule::MulNonNeg(
                            single_var_nonneg[0].1,
                            single_var_nonneg[1].1,
                        ));
                    }
                    let s012 = base_step_len + local_steps.len();
                    if strict_01 && base_strict.contains(&single_var_nonneg[2].1) {
                        local_steps.push(L0Rule::MulPos(s01, single_var_nonneg[2].1));
                        strict_set.insert(s012);
                    } else {
                        local_steps.push(L0Rule::MulNonNeg(s01, single_var_nonneg[2].1));
                    }
                    weights.push(WeightBlock {
                        poly: p012,
                        step_id: Some(s012),
                        basis,
                    });
                }
            }
        }
    }

    // For 3 positive variables + 1 compound inequality assumption `g >= 0` (e.g. `xyz >= xy+yz+zx`),
    // add `g * e_2` and `g * (v0*v1*v2)` weight blocks so degree-6 proofs like `xyz*(xyz - 3(x+y+z))`
    // can multiply `g` by symmetric positive forms!
    if base_nonneg.len() == 4 {
        let single_vars: Vec<(Poly, usize)> = base_nonneg
            .iter()
            .filter(|(p, _)| p.num_terms() == 1 && p.degree() == 1)
            .cloned()
            .collect();
        let compound: Vec<(Poly, usize)> = base_nonneg
            .iter()
            .filter(|(p, _)| p.num_terms() > 1)
            .cloned()
            .collect();
        if single_vars.len() == 3 && compound.len() == 1 {
            let (ref v0, s0) = single_vars[0];
            let (ref v1, s1) = single_vars[1];
            let (ref v2, s2) = single_vars[2];
            let (ref gp, gs) = compound[0];
            if let (Ok(p01), Ok(p12), Ok(p20)) =
                (v0.mul(v1, limits), v1.mul(v2, limits), v2.mul(v0, limits))
            {
                if let Ok(e2) = p01.add(&p12, limits).and_then(|s| s.add(&p20, limits))
                    && let Ok(ge2) = gp.mul(&e2, limits)
                    && ge2.degree() <= sos_deg
                {
                    let rem = sos_deg - ge2.degree();
                    if !is_homog || rem.is_multiple_of(2) {
                        let half = rem / 2;
                        let min_d = if is_homog { half } else { 0 };
                        let basis = gen_monomials(all_vars, min_d, half);
                        if !basis.is_empty() {
                            let m01 = base_step_len + local_steps.len();
                            local_steps.push(L0Rule::MulNonNeg(s0, s1));
                            let m12 = base_step_len + local_steps.len();
                            local_steps.push(L0Rule::MulNonNeg(s1, s2));
                            let m20 = base_step_len + local_steps.len();
                            local_steps.push(L0Rule::MulNonNeg(s2, s0));
                            let a1 = base_step_len + local_steps.len();
                            local_steps.push(L0Rule::AddNonNeg(m01, m12));
                            let a2 = base_step_len + local_steps.len();
                            local_steps.push(L0Rule::AddNonNeg(a1, m20));
                            let g_e2_s = base_step_len + local_steps.len();
                            local_steps.push(L0Rule::MulNonNeg(gs, a2));
                            weights.push(WeightBlock {
                                poly: ge2,
                                step_id: Some(g_e2_s),
                                basis,
                            });
                        }
                    }
                }
                if let Ok(p012) = p01.mul(v2, limits)
                    && let Ok(gp012) = gp.mul(&p012, limits)
                    && gp012.degree() <= sos_deg
                {
                    let rem = sos_deg - gp012.degree();
                    if !is_homog || rem.is_multiple_of(2) {
                        let half = rem / 2;
                        let min_d = if is_homog { half } else { 0 };
                        let basis = gen_monomials(all_vars, min_d, half);
                        if !basis.is_empty() {
                            let m01 = base_step_len + local_steps.len();
                            local_steps.push(L0Rule::MulNonNeg(s0, s1));
                            let m012 = base_step_len + local_steps.len();
                            local_steps.push(L0Rule::MulNonNeg(m01, s2));
                            let g_p_s = base_step_len + local_steps.len();
                            local_steps.push(L0Rule::MulNonNeg(gs, m012));
                            weights.push(WeightBlock {
                                poly: gp012,
                                step_id: Some(g_p_s),
                                basis,
                            });
                        }
                    }
                }
            }
        }
    }

    (weights, local_steps, strict_set)
}

/// Emit L0 DAG steps for a solved weighted SOS decomposition, returning the step ID for `boosted >= 0` (or `> 0`).
fn emit_sos_steps(
    cert_steps: &mut Vec<L0Rule>,
    boosted: &Poly,
    sos_blocks: SosBlocks,
    eq_mults: Vec<(Poly, usize)>,
    strict_steps: &BTreeSet<usize>,
) -> usize {
    let mut acc_step: Option<usize> = None;
    for (w_step, terms) in sos_blocks {
        let mut block_acc: Option<usize> = None;
        let mut block_is_strict = false;
        for (d_coeff, l_poly) in terms {
            let term_id = if let Some(c) = l_poly.as_constant()
                && !c.is_zero()
            {
                let c_id = cert_steps.len();
                cert_steps.push(L0Rule::ConstPos(&d_coeff * &c * &c));
                block_is_strict = true;
                c_id
            } else {
                let sq_id = cert_steps.len();
                cert_steps.push(L0Rule::SquareNonNeg(l_poly.to_expr()));
                if d_coeff.is_one() {
                    sq_id
                } else {
                    let c_id = cert_steps.len();
                    cert_steps.push(L0Rule::ConstPos(d_coeff));
                    let m_id = cert_steps.len();
                    cert_steps.push(L0Rule::MulNonNeg(c_id, sq_id));
                    m_id
                }
            };
            block_acc = Some(match block_acc {
                None => term_id,
                Some(prev) => {
                    let s_id = cert_steps.len();
                    cert_steps.push(L0Rule::AddNonNeg(prev, term_id));
                    s_id
                }
            });
        }
        if let Some(b_id) = block_acc {
            let weighted_id = match w_step {
                None => b_id,
                Some(ws) => {
                    let m_id = cert_steps.len();
                    if block_is_strict && strict_steps.contains(&ws) {
                        cert_steps.push(L0Rule::MulPos(ws, b_id));
                    } else {
                        cert_steps.push(L0Rule::MulNonNeg(ws, b_id));
                    }
                    m_id
                }
            };
            acc_step = Some(match acc_step {
                None => weighted_id,
                Some(prev) => {
                    let s_id = cert_steps.len();
                    cert_steps.push(L0Rule::AddNonNeg(prev, weighted_id));
                    s_id
                }
            });
        }
    }

    let base_id = match acc_step {
        Some(id) => id,
        None => {
            let id = cert_steps.len();
            cert_steps.push(L0Rule::SquareNonNeg(Expr::int(0)));
            id
        }
    };

    let ideal_terms: Vec<(Expr, usize)> = eq_mults
        .into_iter()
        .map(|(h, eq_s)| (h.to_expr(), eq_s))
        .collect();
    let boosted_id = cert_steps.len();
    cert_steps.push(L0Rule::PolyIdentity {
        target: boosted.to_expr(),
        base: Some(base_id),
        ideal_terms,
    });
    boosted_id
}

/// Attempt to prove an inequality `problem` via pure-L0 SOS (including radical lifting +
/// conjugate positive multipliers, denominator clearing with strict sign guards,
/// automatic homogenization for `sum(x_i) = k` and non-strict `HomogUnit`,
/// positive-orthant product weights, and uniform multipliers `(sum x_i)^k`).
pub fn prove_inequality_sos(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    prove_inequality_sos_inner(
        problem,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
        true,
    )
}

/// Same as `prove_inequality_sos`, but disables automatic `HomogUnit` homogenization so that
/// the resulting `ProofCert` can be inlined into inhomogeneous parent proofs (e.g., `AddLemma` cut).
pub fn prove_inequality_sos_no_homog(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    prove_inequality_sos_inner(
        problem,
        max_mult_deg,
        max_sos_deg,
        max_sos_vars,
        limits,
        false,
    )
}

fn prove_inequality_sos_inner(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
    allow_homog: bool,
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

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Handle square-root and fractional-power (`^(1/3)`, `^(2/3)`, `^(3/2)`, `^(1/4)`) lifting
    // across BOTH `problem.goal` AND `problem.assumptions` (e.g., `a+b+sqrt(a^2+b^2) <= 10`).
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    let mut all_vars = problem.variables.clone();

    let mut radicands: Vec<(Expr, u32)> = lifted_lhs
        .sqrt_radicands()
        .into_iter()
        .chain(lifted_rhs.sqrt_radicands())
        .map(|r| (r, 2u32))
        .collect();
    radicands.extend(lifted_lhs.frac_power_radicands());
    radicands.extend(lifted_rhs.frac_power_radicands());
    let mut has_assump_radicals = false;
    for a in &problem.assumptions {
        if a.lhs.has_radicals() || a.rhs.has_radicals() {
            has_assump_radicals = true;
            radicands.extend(a.lhs.sqrt_radicands().into_iter().map(|r| (r, 2u32)));
            radicands.extend(a.rhs.sqrt_radicands().into_iter().map(|r| (r, 2u32)));
            radicands.extend(a.lhs.frac_power_radicands());
            radicands.extend(a.rhs.frac_power_radicands());
        }
    }

    let mut seen_rad: BTreeSet<(Expr, u32)> = BTreeSet::new();
    let mut lift_idx = 0usize;
    let mut lifted_any_radical = false;
    for (rad, deg) in radicands {
        if !seen_rad.insert((rad.clone(), deg)) {
            continue;
        }
        // Guard denominators inside `rad` (e.g., `sqrt((a^2+b^2)/2)` or `sqrt(a/b)`).
        if !builder.guard_all_denominators(&rad) {
            return None;
        }
        let (rad_n, rad_d) = Poly::rational_from_expr(&rad, limits).ok()?;
        let rad_n_expr = rad_n.to_expr();
        let (nonneg_step, is_strict_pos) = if let Some(ps) = builder.prove_pos(&rad_n_expr) {
            (ps, true)
        } else {
            (builder.prove_nonneg(&rad_n_expr)?, false)
        };
        let fresh_var = format!("__r{lift_idx}");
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
        if let Ok(r_pow) = Poly::var(&fresh_var).pow(deg, limits)
            && let Ok(dr_pow) = rad_d.mul(&r_pow, limits)
            && let Ok(eq_p) = dr_pow.sub(&rad_n, limits)
        {
            builder.eq_steps.insert(eq_p, r_eq);
        }
        lifted_lhs = lifted_lhs.replace_frac_power(&rad, deg, &fresh_var);
        lifted_rhs = lifted_rhs.replace_frac_power(&rad, deg, &fresh_var);
        all_vars.push(fresh_var);
        lift_idx += 1;
        lifted_any_radical = true;
    }

    // Now seed any assumptions that contained radicals (using the lifted variables `__r{i}`)!
    if has_assump_radicals {
        for (i, rel) in problem.assumptions.iter().enumerate() {
            if !rel.lhs.has_radicals() && !rel.rhs.has_radicals() {
                continue;
            }
            let mut al = rel.lhs.clone();
            let mut ar = rel.rhs.clone();
            for lift in &builder.radical_lifts {
                al = al.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
                ar = ar.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            }
            if al.has_radicals() || ar.has_radicals() {
                continue;
            }
            if !builder.guard_all_denominators(&al) || !builder.guard_all_denominators(&ar) {
                continue;
            }
            let (Ok((n1, d1)), Ok((n2, d2))) = (
                Poly::rational_from_expr(&al, limits),
                Poly::rational_from_expr(&ar, limits),
            ) else {
                continue;
            };
            let Ok(diff) = n1
                .mul(&d2, limits)
                .and_then(|a| n2.mul(&d1, limits).and_then(|b| a.sub(&b, limits)))
            else {
                continue;
            };
            let step_id = builder.push_step(L0Rule::Assume(i));
            match rel.op {
                RelOp::Eq => {
                    builder.eq_steps.insert(diff, step_id);
                }
                RelOp::Ge => {
                    builder.nonneg_steps.insert(diff, step_id);
                }
                RelOp::Gt => {
                    builder.pos_steps.insert(diff.clone(), step_id);
                    builder.nonneg_steps.insert(diff, step_id);
                }
                RelOp::Le => {
                    builder.nonneg_steps.insert(diff.neg(), step_id);
                }
                RelOp::Lt => {
                    let neg = diff.neg();
                    builder.pos_steps.insert(neg.clone(), step_id);
                    builder.nonneg_steps.insert(neg, step_id);
                }
                RelOp::Ne => {}
            }
        }
    }

    if all_vars.len() > max_sos_vars {
        return None;
    }
    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }

    // Guard all denominators strictly (`Q > 0` or `Q < 0`).
    // If a polynomial denominator (e.g., `b^2 - 2*b + 3` or `1 - x*y` under `x+y+z=1`) fails
    // structural `prove_pos`, try a fast 1-level recursive SOS proof of `Q > 0`!
    for side in [&lifted_lhs, &lifted_rhs] {
        for d in side.denominators() {
            if builder.prove_pos(&d).is_none()
                && !d.has_radicals()
                && d.denominators().is_empty()
                && let Ok(dp) = Poly::from_expr(&d, limits)
                && dp.degree() <= 3
                && !problem.goal.lhs.denominators().is_empty()
                && problem.goal.op != RelOp::Eq
            {
                let d_prob = Problem {
                    variables: problem.variables.clone(),
                    assumptions: problem.assumptions.clone(),
                    goal: expr::Relation {
                        lhs: d.clone(),
                        op: RelOp::Gt,
                        rhs: Expr::int(0),
                    },
                };
                if let Some(d_cert) = prove_inequality_sos(&d_prob, 1, 4, max_sos_vars, limits)
                    && d_cert.homogenization.is_none()
                    && d_cert.radical_lifts.is_empty()
                    && d_cert.case_split.is_none()
                {
                    let off = builder.steps.len();
                    for r in &d_cert.steps {
                        builder.push_step(shift_l0_rule(r, off));
                    }
                    let d_step = d_cert.conclusion + off;
                    builder.pos_steps.insert(dp.clone(), d_step);
                    builder.nonneg_steps.insert(dp.clone(), d_step);
                    builder.nz_steps.insert(dp, d_step);
                    builder.denom_guards.push((d.clone(), d_step));
                }
            }
        }
    }
    if !builder.guard_all_denominators(&lifted_lhs) || !builder.guard_all_denominators(&lifted_rhs)
    {
        return None;
    }

    let (n1, d1) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (n2, d2) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let lhs_cleared = n1.mul(&d2, limits).ok()?;
    let rhs_cleared = n2.mul(&d1, limits).ok()?;
    let raw_diff = lhs_cleared.sub(&rhs_cleared, limits).ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };

    if target_poly.is_zero() && matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        let zero_step = builder.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
        let cert = builder.finish(zero_step);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }

    // Check if non-strict homogenization (`HomogUnit` with origin check) applies:
    // useful when variables are `>= 0` (no strict `>`), e.g., Schur deg 3 or `a,b >= 0 |- (a+b)/2 >= sqrt(ab)`.
    let mut homogenization: Option<Homogenization> = None;
    let all_nonneg_only = !problem.variables.is_empty()
        && problem
            .variables
            .iter()
            .all(|v| builder.nonneg_steps.contains_key(&Poly::var(v)))
        && problem
            .variables
            .iter()
            .all(|v| !builder.pos_steps.contains_key(&Poly::var(v)))
        && target_poly.is_homogeneous().is_some();

    if allow_homog
        && all_nonneg_only
        && builder
            .eq_steps
            .values()
            .all(|_| !lifted_any_radical || target_poly.is_homogeneous().is_some())
    {
        // Build `scale_sum = x_1 + ... + x_n`.
        let mut scale_expr = Expr::Var(problem.variables[0].clone());
        let mut scale_poly = Poly::var(&problem.variables[0]);
        for v in &problem.variables[1..] {
            scale_expr = Expr::mk_add(scale_expr, Expr::Var(v.clone()));
            scale_poly = scale_poly.add(&Poly::var(v), limits).ok()?;
        }
        let cand_homog = Homogenization {
            scale_sum: scale_expr.clone(),
            pos_sum_step: None,
            check_origin: true,
        };
        // Quick probe: emit `HomogUnit` and `scale_sum > 0` in a trial context; verify_proof will validate origin!
        let h_step = builder.push_step(L0Rule::HomogUnit);
        let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
        let sum_pos = builder.push_step(L0Rule::PolyIdentity {
            target: scale_expr,
            base: Some(one_pos),
            ideal_terms: vec![(Expr::int(1), h_step)],
        });
        builder.pos_steps.insert(scale_poly, sum_pos);
        homogenization = Some(cand_homog);
    } else if allow_homog
        && problem.assumptions.is_empty()
        && !problem.variables.is_empty()
        && problem.variables.len() <= 3
        && !lifted_any_radical
        && matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
        && let Some(d) = target_poly.is_homogeneous()
        && d >= 4
        && d.is_multiple_of(2)
        && let Some(sum_sq_expr) = problem
            .variables
            .iter()
            .map(|v| Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2)))
            .reduce(Expr::mk_add)
    {
        // Unit-sphere homogenization `sum(x_i^2) = 1` (with origin check) for unconstrained
        // homogeneous real polynomials (e.g., Motzkin's non-SOS degree-6 polynomial!).
        homogenization = Some(Homogenization {
            scale_sum: sum_sq_expr.clone(),
            pos_sum_step: None,
            check_origin: true,
        });
        let unit_eq = builder.push_step(L0Rule::HomogUnit);
        let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
        let sum_sq_pos = builder.push_step(L0Rule::PolyIdentity {
            target: sum_sq_expr.clone(),
            base: Some(one_pos),
            ideal_terms: vec![(Expr::int(1), unit_eq)],
        });
        if let Ok(sp) = Poly::from_expr(&sum_sq_expr, limits) {
            builder.pos_steps.insert(sp, sum_sq_pos);
        }
    }

    let base_nonneg: Vec<(Poly, usize)> = builder
        .nonneg_steps
        .iter()
        .filter(|(p, _)| p.degree() >= 1 && p.degree() <= 4)
        .map(|(p, &s)| (p.clone(), s))
        .collect();
    let eq_constraints: Vec<(Poly, usize)> = builder
        .eq_steps
        .iter()
        .map(|(p, &s)| (p.clone(), s))
        .collect();

    // --- UPGRADE -1: Exact Positive Monomial GCD Stripping ---
    // If every term of `target_poly` is divisible by `v_i^{e_i}` where `v_i > 0` is proved,
    // strip `M_gcd = prod v_i^{e_i} > 0` to cut polynomial degree (often by -3 to -6!) before SOS,
    // then multiply back via `MulNonNeg` / `MulPos` + `PolyIdentity`.
    let raw_goal_target_poly = target_poly.clone();
    let (target_poly, stripped_monom_pos): (Poly, Option<usize>) = {
        let mut min_exps: BTreeMap<String, u32> = BTreeMap::new();
        let mut first = true;
        for m in target_poly.terms().keys() {
            if first {
                for (v, &e) in m.powers() {
                    if builder.pos_steps.contains_key(&Poly::var(v)) && e > 0 {
                        min_exps.insert(v.clone(), e);
                    }
                }
                first = false;
            } else {
                min_exps.retain(|v, cur_e| {
                    let e = m.powers().get(v).copied().unwrap_or(0);
                    if e == 0 {
                        false
                    } else {
                        *cur_e = (*cur_e).min(e);
                        true
                    }
                });
            }
            if min_exps.is_empty() {
                break;
            }
        }
        if min_exps.is_empty() || target_poly.terms().is_empty() {
            (target_poly, None)
        } else {
            let mut stripped = Poly::zero();
            let mut strip_ok = true;
            for (m, c) in target_poly.terms() {
                let mut new_exps = m.powers().clone();
                for (v, &de) in &min_exps {
                    if let Some(cur) = new_exps.get_mut(v) {
                        *cur -= de;
                        if *cur == 0 {
                            new_exps.remove(v);
                        }
                    }
                }
                let sm = Monomial::from_powers(new_exps);
                if let Some(mp) = monomial_to_poly(&sm, limits)
                    && let Ok(next) = stripped.add(&mp.scale(c), limits)
                {
                    stripped = next;
                } else {
                    strip_ok = false;
                    break;
                }
            }
            if !strip_ok {
                (target_poly, None)
            } else {
                let mut m_pos: Option<usize> = None;
                for (v, &e) in &min_exps {
                    let vp = builder.pos_steps[&Poly::var(v)];
                    for _ in 0..e {
                        m_pos = Some(match m_pos {
                            None => vp,
                            Some(prev) => builder.push_step(L0Rule::MulPos(prev, vp)),
                        });
                    }
                }
                (stripped, m_pos)
            }
        }
    };

    // --- UPGRADE 0: Exact Modulo-Monomial Reduction (e.g. `a*b*c = 1`, `a*b*c*d = 1`) ---
    // Only collapse when `orig_target_poly` exceeds `max_sos_deg`, so homogeneity of low-degree
    // polynomials is never destroyed!
    let orig_target_poly = target_poly.clone();
    let (reduced_target, mod_ideal_terms) = if target_poly.degree() > max_sos_deg {
        reduce_mod_monomial_eqs(&target_poly, &eq_constraints, limits)
    } else {
        (target_poly.clone(), Vec::new())
    };
    let target_poly =
        if !mod_ideal_terms.is_empty() && reduced_target.degree() < target_poly.degree() {
            reduced_target
        } else {
            target_poly
        };
    let active_mod_ideal: Vec<(Expr, usize)> = if target_poly != orig_target_poly {
        mod_ideal_terms
            .into_iter()
            .map(|(q, s)| (q.to_expr(), s))
            .collect()
    } else {
        Vec::new()
    };

    let is_strict_goal = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let wrap_with_mod_ideal = |cert_steps: &mut Vec<L0Rule>, mut concl: usize| -> usize {
        if !active_mod_ideal.is_empty() {
            let final_id = cert_steps.len();
            cert_steps.push(L0Rule::PolyIdentity {
                target: orig_target_poly.to_expr(),
                base: Some(concl),
                ideal_terms: active_mod_ideal.clone(),
            });
            concl = final_id;
        }
        if let Some(m_pos) = stripped_monom_pos {
            let mul_id = cert_steps.len();
            if is_strict_goal {
                cert_steps.push(L0Rule::MulPos(concl, m_pos));
            } else {
                cert_steps.push(L0Rule::MulNonNeg(concl, m_pos));
            }
            let id_step = cert_steps.len();
            cert_steps.push(L0Rule::PolyIdentity {
                target: raw_goal_target_poly.to_expr(),
                base: Some(mul_id),
                ideal_terms: vec![],
            });
            concl = id_step;
        }
        concl
    };

    // --- UPGRADE A: Automatic Homogenization for deg-1/deg-2 positive sum constraints `S = K` ---
    if !lifted_any_radical
        && let Some((s_poly, d_eq, k_val, eq_step, eq_sign)) =
            detect_homog_sum_eq(&eq_constraints, limits)
        && let Some((homog_target, homog_quot)) =
            homogenize_with_homog_eq(&target_poly, &s_poly, d_eq, &k_val, &eq_sign, limits)
    {
        // Try solving the homogenized target (often much smaller & cleaner!) with multipliers `1`, `S`, `S^2`.
        let s_pos_step = builder.prove_pos(&s_poly.to_expr()).or_else(|| {
            let k_pos = builder.push_step(L0Rule::ConstPos(k_val.clone()));
            // S - K = eq_sign * eq_poly => S = K + eq_sign * eq_poly
            let id = builder.push_step(L0Rule::PolyIdentity {
                target: s_poly.to_expr(),
                base: Some(k_pos),
                ideal_terms: vec![(Expr::Num(eq_sign.clone()), eq_step)],
            });
            builder.pos_steps.insert(s_poly.clone(), id);
            Some(id)
        });
        let mut h_mults: Vec<(Poly, Option<usize>)> = vec![(Poly::one(), None)];
        if max_mult_deg >= 1
            && let Some(sp) = s_pos_step
        {
            h_mults.push((s_poly.clone(), Some(sp)));
            if max_mult_deg >= 2
                && let Ok(s2) = s_poly.mul(&s_poly, limits)
            {
                let s2_step = builder.push_step(L0Rule::MulPos(sp, sp));
                h_mults.push((s2, Some(s2_step)));
            }
        }
        let eff_max_deg = if all_vars.len() <= 3 {
            max_sos_deg.max(12)
        } else {
            max_sos_deg
        };
        for (mp, ms) in h_mults {
            let Ok(boosted) = homog_target.mul(&mp, limits) else {
                continue;
            };
            let deg = boosted.degree();
            if deg > eff_max_deg {
                continue;
            }
            let base_strict: BTreeSet<usize> = builder.pos_steps.values().copied().collect();
            let (weights, local_steps, strict_steps) = build_weight_blocks(
                &boosted,
                deg,
                &all_vars,
                &base_nonneg,
                &base_strict,
                builder.steps.len(),
                limits,
            );
            if let Some((sos_blocks, eq_mults)) =
                solve_weighted_sos(&boosted, deg, &weights, &[], &all_vars, limits)
            {
                let mut cert_steps = builder.steps.clone();
                cert_steps.extend(local_steps);
                let boosted_id = emit_sos_steps(
                    &mut cert_steps,
                    &boosted,
                    sos_blocks,
                    eq_mults,
                    &strict_steps,
                );
                let homog_id = match ms {
                    None => boosted_id,
                    Some(m_step) => {
                        let d_id = cert_steps.len();
                        cert_steps.push(L0Rule::DivPosFactor {
                            product_step: boosted_id,
                            pos_factor_step: m_step,
                            quotient: homog_target.to_expr(),
                        });
                        d_id
                    }
                };
                // Link back: target_poly - homog_target == homog_quot * eq_poly.
                let mut concl = cert_steps.len();
                cert_steps.push(L0Rule::PolyIdentity {
                    target: target_poly.to_expr(),
                    base: Some(homog_id),
                    ideal_terms: vec![(homog_quot.to_expr(), eq_step)],
                });
                concl = wrap_with_mod_ideal(&mut cert_steps, concl);
                let cert = ProofCert {
                    radical_lifts: builder.radical_lifts.clone(),
                    homogenization: homogenization.clone(),
                    case_split: None,
                    steps: cert_steps,
                    denom_guards: builder.denom_guards.clone(),
                    conclusion: concl,
                };
                if verify_proof(problem, &cert, limits).is_ok() {
                    return Some(cert);
                }
            }
        }
    }

    // --- Build candidate positive multipliers `M(x)` ---
    let mut multipliers: Vec<(Poly, Option<usize>)> = vec![(Poly::one(), None)];

    // UPGRADE B: For radical inequalities `L >= R` (or `L <= R`), try conjugate positive multiplier `L + R > 0`!
    if lifted_any_radical {
        let conj_poly = lhs_cleared.add(&rhs_cleared, limits).ok();
        if let Some(cp) = conj_poly
            && !cp.is_zero()
            && cp.degree() <= 3
            && let Some(cp_step) = builder.prove_pos(&cp.to_expr())
        {
            multipliers.insert(0, (cp, Some(cp_step)));
        }
    }

    // UPGRADE B2: For product-constrained inequalities (e.g. `abc = 1 |- a+b+c >= 3`)
    // OR cube-root lifted inequalities (e.g. `a+b+c >= 3*(abc)^(1/3)`),
    // try cubic conjugate multiplier `L^2 + L*R + R^2 > 0` (pure L0 via DivPosFactor!).
    let has_prod_eq = eq_constraints
        .iter()
        .any(|(p, _)| p.num_terms() == 2 && p.degree() >= 2);
    let has_cube_root = builder.radical_lifts.iter().any(|l| l.degree == 3);
    if (has_prod_eq || has_cube_root)
        && (!lifted_any_radical || has_cube_root)
        && lhs_cleared.degree() <= 2
        && rhs_cleared.degree() <= 2
        && let (Some(lp_step), Some(rp_step)) = (
            builder.prove_pos(&lhs_cleared.to_expr()),
            builder.prove_pos(&rhs_cleared.to_expr()),
        )
        && let (Ok(l2), Ok(lr), Ok(r2)) = (
            lhs_cleared.mul(&lhs_cleared, limits),
            lhs_cleared.mul(&rhs_cleared, limits),
            rhs_cleared.mul(&rhs_cleared, limits),
        )
        && let Ok(cubic_m) = l2.add(&lr, limits).and_then(|s| s.add(&r2, limits))
    {
        let s_l2 = builder.push_step(L0Rule::MulPos(lp_step, lp_step));
        let s_lr = builder.push_step(L0Rule::MulPos(lp_step, rp_step));
        let s_r2 = builder.push_step(L0Rule::MulPos(rp_step, rp_step));
        let s_12 = builder.push_step(L0Rule::AddNonNeg(s_l2, s_lr));
        let s_all = builder.push_step(L0Rule::AddNonNeg(s_12, s_r2));
        multipliers.push((cubic_m, Some(s_all)));
    }

    if max_mult_deg >= 1 {
        let pos_vars: Vec<(String, usize)> = problem
            .variables
            .iter()
            .filter_map(|v| {
                let p = Poly::var(v);
                builder.pos_steps.get(&p).map(|&s| (v.clone(), s))
            })
            .collect();
        if !pos_vars.is_empty() {
            let mut sum_poly = Poly::var(&pos_vars[0].0);
            let mut sum_step = pos_vars[0].1;
            for (v, s) in &pos_vars[1..] {
                sum_poly = sum_poly.add(&Poly::var(v), limits).ok()?;
                sum_step = builder.push_step(L0Rule::AddNonNeg(sum_step, *s));
            }
            multipliers.push((sum_poly.clone(), Some(sum_step)));
            if max_mult_deg >= 2 {
                let sq_poly = sum_poly.mul(&sum_poly, limits).ok()?;
                let sq_step = builder.push_step(L0Rule::MulPos(sum_step, sum_step));
                multipliers.push((sq_poly, Some(sq_step)));
                // Also try `e_2 = a*b + b*c + c*a > 0` for 3 positive variables!
                if pos_vars.len() == 3 {
                    let (v0, s0) = (&pos_vars[0].0, pos_vars[0].1);
                    let (v1, s1) = (&pos_vars[1].0, pos_vars[1].1);
                    let (v2, s2) = (&pos_vars[2].0, pos_vars[2].1);
                    if let (Ok(p01), Ok(p12), Ok(p20)) = (
                        Poly::var(v0).mul(&Poly::var(v1), limits),
                        Poly::var(v1).mul(&Poly::var(v2), limits),
                        Poly::var(v2).mul(&Poly::var(v0), limits),
                    ) && let Ok(e2) = p01.add(&p12, limits).and_then(|s| s.add(&p20, limits))
                    {
                        let m01 = builder.push_step(L0Rule::MulPos(s0, s1));
                        let m12 = builder.push_step(L0Rule::MulPos(s1, s2));
                        let m20 = builder.push_step(L0Rule::MulPos(s2, s0));
                        let a1 = builder.push_step(L0Rule::AddNonNeg(m01, m12));
                        let a2 = builder.push_step(L0Rule::AddNonNeg(a1, m20));
                        multipliers.push((e2, Some(a2)));
                    }
                    // Also try Artin `p_2 = a^2 + b^2 + c^2 > 0` multiplier!
                    if let (Ok(q0), Ok(q1), Ok(q2)) = (
                        Poly::var(v0).pow(2, limits),
                        Poly::var(v1).pow(2, limits),
                        Poly::var(v2).pow(2, limits),
                    ) && let Ok(p2) = q0.add(&q1, limits).and_then(|s| s.add(&q2, limits))
                    {
                        let m0 = builder.push_step(L0Rule::MulPos(s0, s0));
                        let m1 = builder.push_step(L0Rule::MulPos(s1, s1));
                        let m2 = builder.push_step(L0Rule::MulPos(s2, s2));
                        let a1 = builder.push_step(L0Rule::AddNonNeg(m0, m1));
                        let a2 = builder.push_step(L0Rule::AddNonNeg(a1, m2));
                        multipliers.push((p2, Some(a2)));
                    }
                    // When non-variable inequality or equality constraints exist (e.g. `xyz >= xy+yz+zx`
                    // or `1/x + 1/y + 1/z = 1`), also try `a*b*c > 0` multiplier!
                    if ((!eq_constraints.is_empty() && target_poly.degree() <= 4)
                        || base_nonneg.iter().any(|(g, _)| g.num_terms() > 1))
                        && let Ok(p01) = Poly::var(v0).mul(&Poly::var(v1), limits)
                        && let Ok(p012) = p01.mul(&Poly::var(v2), limits)
                    {
                        let m01 = builder.push_step(L0Rule::MulPos(s0, s1));
                        let m012 = builder.push_step(L0Rule::MulPos(m01, s2));
                        multipliers.push((p012, Some(m012)));
                    }
                }
            }
        } else if let Some(ref h) = homogenization
            && let Ok(sp) = Poly::from_expr(&h.scale_sum, limits)
            && let Some(&ss) = builder.pos_steps.get(&sp)
        {
            multipliers.push((sp.clone(), Some(ss)));
            if max_mult_deg >= 2
                && let Ok(s2) = sp.mul(&sp, limits)
            {
                let s2_step = builder.push_step(L0Rule::MulPos(ss, ss));
                multipliers.push((s2, Some(s2_step)));
            }
        }
    }
    // For 2-variable problems with an inequality assumption `small <= big` where `small > 0`
    // and `big` is linear (e.g. `x^3 + y^3 <= x - y` => `x - y > 0`), add `big` as a derived
    // positive multiplier!
    if all_vars.len() == 2 {
        for (a_idx, a) in problem.assumptions.iter().enumerate() {
            if !matches!(a.op, RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt)
                || a.lhs.has_radicals()
                || a.rhs.has_radicals()
            {
                continue;
            }
            let (big_e, small_e) = match a.op {
                RelOp::Le | RelOp::Lt => (&a.rhs, &a.lhs),
                RelOp::Ge | RelOp::Gt => (&a.lhs, &a.rhs),
                _ => continue,
            };
            if let Ok(big_p) = Poly::from_expr(big_e, limits)
                && big_p.degree() == 1
                && big_p.num_terms() >= 2
                && let Some(small_pos) = builder.prove_pos(small_e)
            {
                let a_step = builder.push_step(L0Rule::Assume(a_idx));
                let sum_s = builder.push_step(L0Rule::AddNonNeg(a_step, small_pos));
                let big_pos = builder.push_step(L0Rule::PolyIdentity {
                    target: big_p.to_expr(),
                    base: Some(sum_s),
                    ideal_terms: vec![],
                });
                multipliers.push((big_p, Some(big_pos)));
            }
        }
    }

    // Min SOS degree should be at least `min_eq_deg` when equality constraints exist (e.g. `r^2 - ab = 0` or `abc - 1 = 0`).
    let min_eq_deg = eq_constraints
        .iter()
        .map(|(p, _)| p.degree())
        .min()
        .unwrap_or(0);

    // Strict inequality handling (`>` / `<`): prove `target_poly - eps * M > 0` by finding
    // `Ge(target_poly - eps * M)` + `Gt(eps * M)` => `Gt(target_poly)` via `AddNonNeg`!
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    if is_strict {
        let mut margin_candidates: Vec<(Poly, usize)> = Vec::new();
        if target_poly.is_homogeneous().is_none() {
            let one_gt = builder.push_step(L0Rule::ConstPos(BigRational::one()));
            margin_candidates.push((Poly::one(), one_gt));
            // Also include any non-variable strict `Gt` assumption (e.g. `ab+bc+ca - (a+b+c) > 0`)!
            for (p, &s) in &builder.pos_steps {
                if p.num_terms() > 1 && p.degree() <= 3 {
                    margin_candidates.push((p.clone(), s));
                }
            }
        } else if let Some(deg) = target_poly.is_homogeneous()
            && deg <= max_sos_deg
        {
            // Homogeneous margin `(sum pos_vars)^deg > 0`.
            let pos_vars: Vec<(String, usize)> = problem
                .variables
                .iter()
                .filter_map(|v| {
                    let p = Poly::var(v);
                    builder.pos_steps.get(&p).map(|&s| (v.clone(), s))
                })
                .collect();
            if !pos_vars.is_empty() {
                let mut sum_p = Poly::var(&pos_vars[0].0);
                let mut sum_s = pos_vars[0].1;
                for (v, s) in &pos_vars[1..] {
                    if let Ok(next_p) = sum_p.add(&Poly::var(v), limits) {
                        sum_p = next_p;
                        sum_s = builder.push_step(L0Rule::AddNonNeg(sum_s, *s));
                    }
                }
                if deg == 0 {
                    let one_gt = builder.push_step(L0Rule::ConstPos(BigRational::one()));
                    margin_candidates.push((Poly::one(), one_gt));
                } else {
                    // First try `prod(pos_vars) * (sum pos_vars)^(deg - n)` when `deg >= n`,
                    // because it vanishes on coordinate axes while staying strictly positive on `x_i > 0`!
                    let n_pos = pos_vars.len() as u32;
                    if deg >= n_pos {
                        let mut prod_p = Poly::var(&pos_vars[0].0);
                        let mut prod_s = pos_vars[0].1;
                        let mut ok_prod = true;
                        for (v, s) in &pos_vars[1..] {
                            if let Ok(next_p) = prod_p.mul(&Poly::var(v), limits) {
                                prod_p = next_p;
                                prod_s = builder.push_step(L0Rule::MulPos(prod_s, *s));
                            } else {
                                ok_prod = false;
                                break;
                            }
                        }
                        if ok_prod {
                            let rem = deg - n_pos;
                            if rem == 0 {
                                margin_candidates.push((prod_p, prod_s));
                            } else if let Ok(sum_rem) = sum_p.pow(rem, limits)
                                && let Ok(full_p) = prod_p.mul(&sum_rem, limits)
                            {
                                let mut full_s = prod_s;
                                for _ in 0..rem {
                                    full_s = builder.push_step(L0Rule::MulPos(full_s, sum_s));
                                }
                                margin_candidates.push((full_p, full_s));
                            }
                        }
                    }
                    if let Ok(pow_p) = sum_p.pow(deg, limits) {
                        let mut pow_s = sum_s;
                        for _ in 1..deg {
                            pow_s = builder.push_step(L0Rule::MulPos(pow_s, sum_s));
                        }
                        margin_candidates.push((pow_p, pow_s));
                    }
                }
            }
        }
        for (m_poly, m_step) in margin_candidates {
            for eps_den in [10i64, 100, 1000] {
                let eps = BigRational::new(BigInt::from(1), BigInt::from(eps_den));
                let eps_m = m_poly.scale(&eps);
                let Ok(shifted) = target_poly.sub(&eps_m, limits) else {
                    continue;
                };
                let deg = shifted.degree().max(min_eq_deg);
                if deg > max_sos_deg {
                    continue;
                }
                let base_strict: BTreeSet<usize> = builder.pos_steps.values().copied().collect();
                let (weights, local_steps, strict_steps) = build_weight_blocks(
                    &shifted,
                    deg,
                    &all_vars,
                    &base_nonneg,
                    &base_strict,
                    builder.steps.len(),
                    limits,
                );
                if let Some((sos_blocks, eq_mults)) =
                    solve_weighted_sos(&shifted, deg, &weights, &eq_constraints, &all_vars, limits)
                {
                    let mut cert_steps = builder.steps.clone();
                    cert_steps.extend(local_steps);
                    let shifted_ge = emit_sos_steps(
                        &mut cert_steps,
                        &shifted,
                        sos_blocks,
                        eq_mults,
                        &strict_steps,
                    );
                    let eps_pos = cert_steps.len();
                    cert_steps.push(L0Rule::ConstPos(eps));
                    let eps_m_gt = cert_steps.len();
                    cert_steps.push(L0Rule::MulPos(eps_pos, m_step));
                    let sum_gt = cert_steps.len();
                    cert_steps.push(L0Rule::AddNonNeg(shifted_ge, eps_m_gt));
                    let mut concl = cert_steps.len();
                    cert_steps.push(L0Rule::PolyIdentity {
                        target: target_poly.to_expr(),
                        base: Some(sum_gt),
                        ideal_terms: vec![],
                    });
                    concl = wrap_with_mod_ideal(&mut cert_steps, concl);
                    let cert = ProofCert {
                        radical_lifts: builder.radical_lifts.clone(),
                        homogenization: homogenization.clone(),
                        case_split: None,
                        steps: cert_steps,
                        denom_guards: builder.denom_guards.clone(),
                        conclusion: concl,
                    };
                    if verify_proof(problem, &cert, limits).is_ok() {
                        return Some(cert);
                    }
                }
            }
        }
        // Fall through to the main SOS loop: if the decomposition has a strictly positive constant
        // on a strictly positive weight block (via `ConstPos` + `MulPos`), `verify_proof` accepts it!
    }

    let eff_max_sos_deg = if all_vars.len() <= 2 {
        max_sos_deg.max(12)
    } else {
        max_sos_deg
    };
    for (mult_poly, mult_step) in multipliers {
        let boosted = target_poly.mul(&mult_poly, limits).ok()?;
        let base_deg = boosted.degree();
        // For 3-variable homogeneous polynomials with no equality constraints, Clarabel solves up to deg 12 cleanly!
        let local_max_deg = if all_vars.len() == 3
            && eq_constraints.is_empty()
            && boosted.is_homogeneous().is_some()
        {
            eff_max_sos_deg.max(12)
        } else {
            eff_max_sos_deg
        };
        let mut try_degs = vec![base_deg];
        // For non-homogeneous odd-degree polynomials (e.g. deg 3), lifting SOS degree to `base_deg + 1`
        // (e.g. deg 4) enables quadratic squares in the `1` block.
        if boosted.is_homogeneous().is_none()
            && !base_deg.is_multiple_of(2)
            && base_deg < local_max_deg.min(6)
            && !try_degs.contains(&(base_deg + 1))
        {
            try_degs.push(base_deg + 1);
        }
        // Under equality/inequality constraints (or inhomogeneous positive-orthant problems),
        // allow Putinar lifts up to even degree 6 for 3 vars (e.g. deg-3 polynomials on a sphere
        // `x^2+y^2+z^2 = R^2` need even `sos_deg = 6`, not odd `5`!) and up to deg 8 for <= 2 vars.
        let putinar_cap = if all_vars.len() <= 2 {
            local_max_deg.min(8)
        } else {
            max_sos_deg.min(6)
        };
        if (!eq_constraints.is_empty()
            || (all_vars.len() <= 3
                && !base_nonneg.is_empty()
                && boosted.is_homogeneous().is_none()))
            && all_vars.len() <= 3
            && mult_step.is_none()
        {
            let next_even = if base_deg.is_multiple_of(2) {
                base_deg + 2
            } else {
                base_deg + 3
            };
            if base_deg + 2 <= putinar_cap && !try_degs.contains(&(base_deg + 2)) {
                try_degs.push(base_deg + 2);
            }
            if next_even <= putinar_cap && !try_degs.contains(&next_even) {
                try_degs.push(next_even);
            }
        }
        let max_nonneg_deg = base_nonneg
            .iter()
            .map(|(p, _)| p.degree())
            .max()
            .unwrap_or(0);
        if min_eq_deg > base_deg && min_eq_deg <= local_max_deg && !try_degs.contains(&min_eq_deg) {
            try_degs.push(min_eq_deg);
        }
        if max_nonneg_deg > base_deg
            && max_nonneg_deg <= putinar_cap
            && !try_degs.contains(&max_nonneg_deg)
        {
            try_degs.push(max_nonneg_deg);
        }
        if max_nonneg_deg >= 2
            && max_nonneg_deg + 2 <= putinar_cap
            && !try_degs.contains(&(max_nonneg_deg + 2))
        {
            try_degs.push(max_nonneg_deg + 2);
        }
        for sos_deg in try_degs {
            if sos_deg > local_max_deg {
                continue;
            }
            let base_strict: BTreeSet<usize> = builder.pos_steps.values().copied().collect();
            let (weights, local_steps, strict_steps) = build_weight_blocks(
                &boosted,
                sos_deg,
                &all_vars,
                &base_nonneg,
                &base_strict,
                builder.steps.len(),
                limits,
            );
            if let Some((sos_blocks, eq_mults)) = solve_weighted_sos(
                &boosted,
                sos_deg,
                &weights,
                &eq_constraints,
                &all_vars,
                limits,
            ) {
                let mut cert_steps = builder.steps.clone();
                cert_steps.extend(local_steps);
                let boosted_id = emit_sos_steps(
                    &mut cert_steps,
                    &boosted,
                    sos_blocks,
                    eq_mults,
                    &strict_steps,
                );

                let conclusion = match mult_step {
                    None => boosted_id,
                    Some(ms) => {
                        let div_id = cert_steps.len();
                        cert_steps.push(L0Rule::DivPosFactor {
                            product_step: boosted_id,
                            pos_factor_step: ms,
                            quotient: target_poly.to_expr(),
                        });
                        div_id
                    }
                };

                let conclusion = wrap_with_mod_ideal(&mut cert_steps, conclusion);

                let cert = ProofCert {
                    radical_lifts: builder.radical_lifts.clone(),
                    homogenization: homogenization.clone(),
                    case_split: None,
                    steps: cert_steps,
                    denom_guards: builder.denom_guards.clone(),
                    conclusion,
                };
                if verify_proof(problem, &cert, limits).is_ok() {
                    return Some(cert);
                }
            }
        }
    }

    None
}

/// Snap a float64 Gram matrix entry:
/// - `mode < 0`: dyadic snapping `round(raw * 2^k) / 2^k` where `k = (-mode) as u32` (common denominator!).
/// - `mode > 0`: continued-fraction `snap_rational(raw, mode)`.
fn snap_gram_entry(raw: f64, mode: i64) -> Option<BigRational> {
    if !raw.is_finite() {
        return None;
    }
    if mode < 0 {
        let shift = (-mode) as u32;
        let scale = (1u64 << shift) as f64;
        let scaled = raw * scale;
        if !scaled.is_finite() || scaled.abs() > (i64::MAX as f64) * 0.5 {
            return None;
        }
        let num = scaled.round() as i64;
        Some(BigRational::new(
            BigInt::from(num),
            BigInt::from(1u64 << shift),
        ))
    } else {
        snap_rational(raw, mode)
    }
}

fn shift_l0_rule(rule: &L0Rule, offset: usize) -> L0Rule {
    match rule {
        L0Rule::Assume(i) => L0Rule::Assume(*i),
        L0Rule::ConstPos(c) => L0Rule::ConstPos(c.clone()),
        L0Rule::ConstZero => L0Rule::ConstZero,
        L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.clone()),
        L0Rule::AddNonNeg(a, b) => L0Rule::AddNonNeg(a + offset, b + offset),
        L0Rule::MulNonNeg(a, b) => L0Rule::MulNonNeg(a + offset, b + offset),
        L0Rule::MulPos(a, b) => L0Rule::MulPos(a + offset, b + offset),
        L0Rule::WeakenGtToGe(a) => L0Rule::WeakenGtToGe(a + offset),
        L0Rule::PolyIdentity {
            target,
            base,
            ideal_terms,
        } => L0Rule::PolyIdentity {
            target: target.clone(),
            base: base.map(|b| b + offset),
            ideal_terms: ideal_terms
                .iter()
                .map(|(h, id)| (h.clone(), id + offset))
                .collect(),
        },
        L0Rule::InvertPos(a) => L0Rule::InvertPos(a + offset),
        L0Rule::InvertNeg(a) => L0Rule::InvertNeg(a + offset),
        L0Rule::DivPosFactor {
            product_step,
            pos_factor_step,
            quotient,
        } => L0Rule::DivPosFactor {
            product_step: product_step + offset,
            pos_factor_step: pos_factor_step + offset,
            quotient: quotient.clone(),
        },
        L0Rule::NonNegSquareDiff {
            lhs_nonneg,
            rhs_nonneg,
            sq_diff,
        } => L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_nonneg + offset,
            rhs_nonneg: rhs_nonneg + offset,
            sq_diff: sq_diff + offset,
        },
        L0Rule::RadicalNonNeg(i) => L0Rule::RadicalNonNeg(*i),
        L0Rule::RadicalEq(i) => L0Rule::RadicalEq(*i),
        L0Rule::HomogUnit => L0Rule::HomogUnit,
    }
}
