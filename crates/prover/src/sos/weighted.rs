use super::*;

/// Solve a pure-L0 weighted SOS problem using `clarabel` SDP + exact rational repair +
/// pivoted rational LDL^T, returning `(weighted_sos_terms, eq_multipliers)` where
/// `target == sum_k w_k * (sum_r d_{kr} l_{kr}^2) + sum_e h_e * eq_e`.
#[allow(clippy::type_complexity)]
pub(crate) fn solve_weighted_sos(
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
    if crate::search::deadline_exceeded() {
        return None;
    }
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
            let facial_cap = if vars.len() <= 2 {
                10
            } else if vars.len() == 3 && norm_target.is_homogeneous().is_some() {
                12
            } else if vars.len() == 4 && norm_target.is_homogeneous().is_some() {
                10
            } else {
                8
            };
            if (2..=4).contains(&vars.len())
                && sos_deg <= facial_cap
                && let Some(res) = solve_weighted_sos_irrational_facial(
                    &norm_target,
                    sos_deg,
                    weights,
                    eq_constraints,
                    vars,
                    true,
                    limits,
                )
            {
                return Some(res);
            }
            if (1..=4).contains(&vars.len())
                && sos_deg <= facial_cap
                && let Some(res) = solve_weighted_sos_dynamic_facial(
                    &norm_target,
                    sos_deg,
                    weights,
                    eq_constraints,
                    vars,
                    limits,
                )
            {
                return Some(res);
            }
            if (2..=4).contains(&vars.len()) && sos_deg <= facial_cap {
                solve_weighted_sos_irrational_facial(
                    &norm_target,
                    sos_deg,
                    weights,
                    eq_constraints,
                    vars,
                    false,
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
    let facial_cap = if vars.len() <= 2 {
        10
    } else if vars.len() == 3 && target.is_homogeneous().is_some() {
        12
    } else if vars.len() == 4 && target.is_homogeneous().is_some() {
        10
    } else {
        8
    };
    if (2..=4).contains(&vars.len())
        && sos_deg <= facial_cap
        && let Some(res) = solve_weighted_sos_irrational_facial(
            target,
            sos_deg,
            weights,
            eq_constraints,
            vars,
            true,
            limits,
        )
    {
        return Some(res);
    }
    if (1..=4).contains(&vars.len())
        && sos_deg <= facial_cap
        && let Some(res) = solve_weighted_sos_dynamic_facial(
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
    if (2..=4).contains(&vars.len()) && sos_deg <= facial_cap {
        return solve_weighted_sos_irrational_facial(
            target,
            sos_deg,
            weights,
            eq_constraints,
            vars,
            false,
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
    if crate::search::deadline_exceeded() {
        return None;
    }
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
        BigRational::new(BigInt::from(1), BigInt::from(3)),
        BigRational::new(BigInt::from(2), BigInt::from(3)),
        BigRational::new(BigInt::from(1), BigInt::from(4)),
        BigRational::new(BigInt::from(3), BigInt::from(4)),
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

    // Exact Facial Reduction at the origin `(0, ..., 0)` for non-homogeneous polynomials:
    // Any weight block `wb` with `wb(0) > 0` must vanish at `0`, so drop the constant monomial `1`.
    if target.is_homogeneous().is_none()
        && eval_poly_at_const(target, &BigRational::zero()).is_zero()
        && eq_constraints
            .iter()
            .all(|(p, _)| eval_poly_at_const(p, &BigRational::zero()).is_zero())
    {
        let mut all_nonneg = true;
        let mut any_dropped = false;
        let mut poly_bases: Vec<Vec<Poly>> = Vec::with_capacity(weights.len());
        for wb in weights {
            let val = eval_poly_at_const(&wb.poly, &BigRational::zero());
            if val.is_negative() {
                all_nonneg = false;
                break;
            }
            let drop_const = val.is_positive();
            let mut pb = Vec::with_capacity(wb.basis.len());
            for m in &wb.basis {
                if drop_const && m.degree() == 0 {
                    any_dropped = true;
                    continue;
                }
                pb.push(Poly::from_terms(BTreeMap::from([(
                    m.clone(),
                    BigRational::one(),
                )])));
            }
            poly_bases.push(pb);
        }
        if all_nonneg
            && any_dropped
            && let Some(res) = multipoint::solve_weighted_sos_with_poly_bases(
                target,
                sos_deg,
                weights,
                &poly_bases,
                eq_constraints,
                vars,
                false,
                limits,
            )
        {
            return Some(res);
        }
    }

    // Multi-point Exact Rational Facial Reduction at boundary/pair-symmetric zeros
    // (e.g., `(1,1,0)` on `x^2+y^2+z^2=2`, `(2,2,-1)` on `a^2+b^2+c^2=9`, `(3,1,1)` on `567_neq_P90`).
    if vars.len() == 3
        && sos_deg <= 8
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
        // If full product weight blocks exceeded 1600 SDP vars, retry with `[1]` + linear
        // weights only for compact unconstrained problems so Clarabel runtime stays fast.
        if vars.len() <= 3 && eq_constraints.is_empty() && sos_deg <= 6 && total_vars <= 2800 {
            let linear_only: Vec<WeightBlock> = weights
                .iter()
                .filter(|wb| wb.step_id.is_none() || wb.poly.degree() <= 1)
                .cloned()
                .collect();
            if linear_only.len() < weights.len() && !linear_only.is_empty() {
                return solve_weighted_sos_unscaled(
                    target,
                    sos_deg,
                    &linear_only,
                    eq_constraints,
                    vars,
                    limits,
                );
            }
        }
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

    let sol = &solve_sdp(col_entries, &b, &cones, &vec![0.0; total_vars], 100, 1e-15)?;
    // Try clean dyadic (power-of-2) snapping first so all Gram entries share a single
    // denominator `2^k` (eliminating prime-factor explosion in exact rational LDL^T!),
    // then fall back to continued-fraction `snap_rational`.
    for max_denom in repair_modes(sol, false) {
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
    if let Some(res) = solve_weighted_sos_rref_nullspace_facial(
        target,
        sos_deg,
        weights,
        eq_constraints,
        &block_offsets,
        sol,
        vars,
        limits,
    ) {
        return Some(res);
    }
    crate::diagnostics::record(|e| e.exact_reconstruction_failure += 1);
    None
}
