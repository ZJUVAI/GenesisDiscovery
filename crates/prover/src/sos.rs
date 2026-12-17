//! Pure-L0 exact rational SOS prover backed by untrusted `clarabel` SDP +
//! exact rational projection + pivoted square-root-free rational LDL^T decomposition +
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
use verify::{L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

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

/// Pivoted exact rational LDL^T decomposition of a symmetric matrix `q` (n x n).
/// Handles zero eigenvalues on the PSD boundary natively without square roots!
/// Returns `Some(Vec<(d_k > 0, linear_poly_k)>)` if `q` is PSD, or `None` if indefinite.
fn rational_ldlt(
    q: &[Vec<BigRational>],
    basis: &[Monomial],
    limits: PolyLimits,
) -> Option<Vec<(BigRational, Poly)>> {
    let n = q.len();
    let mut a: Vec<Vec<BigRational>> = q.to_vec();
    let mut perm: Vec<usize> = (0..n).collect();
    let mut terms = Vec::new();

    for k in 0..n {
        // Find pivot with largest diagonal among k..n.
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
        if d.is_zero() {
            // PSD boundary: all remaining entries in row/col k MUST be exactly zero.
            for entry in a[k].iter().skip(k + 1) {
                if !entry.is_zero() {
                    return None;
                }
            }
            continue;
        }
        // Build linear form l_k(x) = v[perm[k]] + sum_{j>k} (a[k][j] / d) * v[perm[j]].
        let mut l_poly = monomial_to_poly(&basis[perm[k]], limits)?;
        let mut col_ratios: Vec<BigRational> = vec![BigRational::zero(); n];
        for j in (k + 1)..n {
            if !a[k][j].is_zero() {
                let r = &a[k][j] / &d;
                col_ratios[j] = r.clone();
                let mj = monomial_to_poly(&basis[perm[j]], limits)?;
                l_poly = l_poly.add(&mj.scale(&r), limits).ok()?;
            }
        }
        terms.push((d.clone(), l_poly));
        // Schur complement update: a[i][j] -= a[k][i] * a[k][j] / d.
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
                if i != j {
                    a[j][i] = a[i][j].clone();
                }
            }
        }
    }
    Some(terms)
}

fn monomial_to_poly(m: &Monomial, limits: PolyLimits) -> Option<Poly> {
    let mut p = Poly::one();
    for (v, &e) in m.powers() {
        let vp = Poly::var(v).pow(e, limits).ok()?;
        p = p.mul(&vp, limits).ok()?;
    }
    Some(p)
}

/// Solve a pure-L0 weighted SOS problem using `clarabel` SDP + exact rational repair +
/// pivoted rational LDL^T, returning `(weighted_sos_terms, eq_multipliers)` where
/// `target == sum_k w_k * (sum_r d_{kr} l_{kr}^2) + sum_e h_e * eq_e`.
#[allow(clippy::type_complexity)]
fn solve_weighted_sos(
    target: &Poly,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let target_deg = target.degree();
    let is_homog = target.is_homogeneous().is_some();

    // Free polynomial multipliers for equality constraints `eq_e = 0`.
    let mut eq_bases: Vec<Vec<Monomial>> = Vec::new();
    for (eq_p, _) in eq_constraints {
        let eq_deg = eq_p.degree();
        if eq_deg <= target_deg {
            let max_m_deg = target_deg - eq_deg;
            let basis = gen_monomials(vars, 0, max_m_deg.min(3));
            eq_bases.push(basis);
        } else {
            eq_bases.push(Vec::new());
        }
    }

    // Collect all monomials that can appear in the identity.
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

    // Variable layout in Clarabel:
    // For each weight block k with basis size m_k: upper-triangular PSD entries (m_k*(m_k+1)/2).
    // Plus free scalar variables for each equality multiplier monomial.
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
    if total_vars == 0 || total_vars > 1500 {
        return None;
    }

    // Build A matrix in triplet form:
    // Rows 0..n_eq_rows: ZeroConeT(n_eq_rows) for polynomial coefficient matching: A_eq * x = b_eq
    // (Clarabel: A*x + s = b, s in ZeroCone => A*x = b).
    // Followed by one PSDTriangleConeT(m_k) per weight block: -svec(Q_k) + s_k = 0 => s_k = svec(Q_k) >= 0!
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

    // Populate weight blocks.
    // Clarabel PSDTriangleConeT(m) uses COLUMN-major upper triangle:
    // (0,0), (0,1), (1,1), (0,2), (1,2), (2,2), ... with sqrt(2) on off-diagonals!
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
                // PSD cone row: -svec_scale * x[var_id] + s = 0 => s = svec_scale * x[var_id].
                col_entries[var_id].push((cur_row + idx_in_block, -svec_scale));
                // Polynomial equality rows: w_k * basis[row] * basis[col] * mult.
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

    // Populate equality multiplier columns.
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

    // Convert col_entries into CscMatrix (merging duplicate rows per column and sorting by row).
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
        max_iter: 200,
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

    // Reconstruct exact rational Q_k and equality multipliers from Clarabel's solution,
    // trying multiple snapping denominators (clean small denominators first!).
    let sol = &solver.solution.x;
    for max_denom in [120i64, 10_000, 1_000_000] {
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
                    snap_rational(raw, max_denom)?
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
                let c = snap_rational(raw, max_denom)?;
                let mp = monomial_to_poly(bm, limits)?;
                h = h.add(&mp.scale(&c), limits).ok()?;
            }
        }
        if !h.is_zero() {
            eq_mults.push((h, *eq_step));
        }
    }

    // Compute exact rational residual R = target - sum w_k v_k^T Q_k v_k - sum h_e eq_e.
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
    for ((h, _), (eq_p, _)) in eq_mults.iter().zip(eq_constraints) {
        let prod = h.mul(eq_p, limits).ok()?;
        approx = approx.add(&prod, limits).ok()?;
    }

    let residual = target.sub(&approx, limits).ok()?;
    if !residual.is_zero() {
        // Exact rational repair: absorb small residual into matching entries of Q_k
        // (preferring diagonal entries first, then off-diagonals).
        let mut rem_res = residual;
        let res_terms: Vec<(Monomial, BigRational)> = rem_res
            .terms()
            .iter()
            .map(|(m, c)| (m.clone(), c.clone()))
            .collect();
        for (rm, rc) in res_terms {
            // Find a single-term weight block entry (bk, i, j) whose product equals `rm`.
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
            return None;
        }
    }

    // Run exact pivoted rational LDL^T on every Q_k!
    let mut out_blocks = Vec::new();
    for (bk, wb) in weights.iter().enumerate() {
        let ldlt = rational_ldlt(&q_mats[bk], &wb.basis, limits)?;
        if !ldlt.is_empty() {
            out_blocks.push((wb.step_id, ldlt));
        }
    }
    Some((out_blocks, eq_mults))
}

/// Attempt to prove an inequality `problem` via pure-L0 SOS (including radical lifting,
/// denominator clearing with strict sign guards, positive-orthant product weights,
/// and uniform multipliers `(sum x_i)^k`).
pub fn prove_inequality_sos(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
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

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    // Handle square-root radical lifting: for each `sqrt(A)`, prove `A >= 0` and lift to `r >= 0, r^2 - A = 0`.
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    let mut all_vars = problem.variables.clone();

    let mut radicands: Vec<Expr> = lifted_lhs.sqrt_radicands();
    radicands.extend(lifted_rhs.sqrt_radicands());
    let mut seen_rad = BTreeSet::new();
    let mut lift_idx = 0usize;
    for rad in radicands {
        if !seen_rad.insert(rad.clone()) {
            continue;
        }
        let nonneg_step = builder.prove_nonneg(&rad)?;
        let fresh_var = format!("__r{lift_idx}");
        let lift_id = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: fresh_var.clone(),
            radicand: rad.clone(),
            nonneg_step,
        });
        let r_nonneg = builder.push_step(L0Rule::RadicalNonNeg(lift_id));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lift_id));
        builder.nonneg_steps.insert(Poly::var(&fresh_var), r_nonneg);
        if let Ok(rad_poly) = Poly::from_expr(&rad, limits)
            && let Ok(r_sq) = Poly::var(&fresh_var).pow(2, limits)
            && let Ok(eq_p) = r_sq.sub(&rad_poly, limits)
        {
            builder.eq_steps.insert(eq_p, r_eq);
        }
        let sqrt_expr = Expr::Call("sqrt".to_string(), vec![rad]);
        lifted_lhs = lifted_lhs.replace_subtree(&sqrt_expr, &Expr::Var(fresh_var.clone()));
        lifted_rhs = lifted_rhs.replace_subtree(&sqrt_expr, &Expr::Var(fresh_var.clone()));
        all_vars.push(fresh_var);
        lift_idx += 1;
    }

    if all_vars.len() > max_sos_vars {
        return None;
    }
    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }

    // Guard all denominators strictly (`Q > 0` or `Q < 0`).
    if !builder.guard_all_denominators(&lifted_lhs) || !builder.guard_all_denominators(&lifted_rhs)
    {
        return None;
    }

    let (n1, d1) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (n2, d2) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let raw_diff = n1
        .mul(&d2, limits)
        .ok()?
        .sub(&n2.mul(&d1, limits).ok()?, limits)
        .ok()?;
    let target_poly = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw_diff,
        RelOp::Le | RelOp::Lt => raw_diff.neg(),
        _ => return None,
    };

    if target_poly.is_zero() && matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        let zero_step = builder.push_step(L0Rule::ConstZero);
        let cert = builder.finish(zero_step);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }

    // Collect non-negative generator assumptions `g_i >= 0` (degree <= 2).
    let base_nonneg: Vec<(Poly, usize)> = builder
        .nonneg_steps
        .iter()
        .filter(|(p, _)| p.degree() >= 1 && p.degree() <= 2)
        .map(|(p, &s)| (p.clone(), s))
        .collect();
    let eq_constraints: Vec<(Poly, usize)> = builder
        .eq_steps
        .iter()
        .map(|(p, &s)| (p.clone(), s))
        .collect();

    // Candidate positive multipliers `M(x)`:
    // 1. M = 1 (no multiplier)
    // 2. M = sum of strictly positive variables (e.g. a + b + c > 0)
    // 3. M = (sum of strictly positive variables)^2
    let mut multipliers: Vec<(Poly, Option<usize>)> = vec![(Poly::one(), None)];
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
            }
        }
    }

    for (mult_poly, mult_step) in multipliers {
        let boosted = target_poly.mul(&mult_poly, limits).ok()?;
        let deg = boosted.degree();
        if deg > max_sos_deg {
            continue;
        }
        let is_homog = boosted.is_homogeneous().is_some();
        let mut weights: Vec<WeightBlock> = Vec::new();

        // Weight 0: global SOS (`w_0 = 1`).
        if !is_homog || deg.is_multiple_of(2) {
            let half = deg / 2;
            let min_d = if is_homog { half } else { 0 };
            weights.push(WeightBlock {
                poly: Poly::one(),
                step_id: None,
                basis: gen_monomials(&all_vars, min_d, half),
            });
        }

        // Weight 1: single positive-orthant factors `g_i >= 0`.
        let mut local_builder_steps: Vec<L0Rule> = Vec::new();
        let base_len = builder.steps.len();
        for (gp, gs) in &base_nonneg {
            let gd = gp.degree();
            if gd > deg {
                continue;
            }
            let rem = deg - gd;
            if is_homog && !rem.is_multiple_of(2) {
                continue;
            }
            let half = rem / 2;
            let min_d = if is_homog { half } else { 0 };
            let basis = gen_monomials(&all_vars, min_d, half);
            if !basis.is_empty() {
                weights.push(WeightBlock {
                    poly: gp.clone(),
                    step_id: Some(*gs),
                    basis,
                });
            }
        }

        // Weight 2: pairwise products `g_i * g_j >= 0` (when <= 4 generators and degree allows).
        if base_nonneg.len() <= 4 {
            for i in 0..base_nonneg.len() {
                for j in (i + 1)..base_nonneg.len() {
                    let Ok(prod) = base_nonneg[i].0.mul(&base_nonneg[j].0, limits) else {
                        continue;
                    };
                    let gd = prod.degree();
                    if gd > deg {
                        continue;
                    }
                    let rem = deg - gd;
                    if is_homog && !rem.is_multiple_of(2) {
                        continue;
                    }
                    let half = rem / 2;
                    let min_d = if is_homog { half } else { 0 };
                    let basis = gen_monomials(&all_vars, min_d, half);
                    if !basis.is_empty() {
                        let prod_step = base_len + local_builder_steps.len();
                        local_builder_steps
                            .push(L0Rule::MulNonNeg(base_nonneg[i].1, base_nonneg[j].1));
                        weights.push(WeightBlock {
                            poly: prod,
                            step_id: Some(prod_step),
                            basis,
                        });
                    }
                }
            }
        }

        if let Some((sos_blocks, eq_mults)) =
            solve_weighted_sos(&boosted, &weights, &eq_constraints, &all_vars, limits)
        {
            // Assemble exact L0 DAG steps!
            let mut cert_steps = builder.steps.clone();
            cert_steps.extend(local_builder_steps);

            let mut acc_step: Option<usize> = None;
            for (w_step, terms) in sos_blocks {
                let mut block_acc: Option<usize> = None;
                for (d_coeff, l_poly) in terms {
                    let sq_id = cert_steps.len();
                    cert_steps.push(L0Rule::SquareNonNeg(l_poly.to_expr()));
                    let term_id = if d_coeff.is_one() {
                        sq_id
                    } else {
                        let c_id = cert_steps.len();
                        cert_steps.push(L0Rule::ConstPos(d_coeff));
                        let m_id = cert_steps.len();
                        cert_steps.push(L0Rule::MulNonNeg(c_id, sq_id));
                        m_id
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
                            cert_steps.push(L0Rule::MulNonNeg(ws, b_id));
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

            let cert = ProofCert {
                radical_lifts: builder.radical_lifts.clone(),
                homogenization: None,
                steps: cert_steps,
                denom_guards: builder.denom_guards.clone(),
                conclusion,
            };
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }

    None
}
