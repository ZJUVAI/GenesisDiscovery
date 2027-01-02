use super::*;

/// Exact Facial Reduction at `(1, ..., 1)`:
pub(super) fn eval_poly_at_const(p: &Poly, c: &BigRational) -> BigRational {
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
pub(super) fn solve_weighted_sos_facial(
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

    let sol = &solve_sdp(col_entries, &b, &cones, &vec![0.0; total_vars], 100, 1e-15)?;
    // Try clean dyadic (power-of-2) snapping first so all Gram entries share a single
    // denominator `2^k` (eliminating prime-factor explosion in exact rational LDL^T!),
    // then fall back to continued-fraction `snap_rational`.
    for max_denom in repair_modes(sol, false) {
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
    // Secondary RREF nullspace refinement on the `(pt_c,...,pt_c)`-reduced polynomial basis:
    // handles simultaneous interior + boundary/asymmetric zeros (e.g. `(1,1,1)` + `(2,1/2,1/2)`).
    let max_sol = if vars.len() <= 3 { 200 } else { 130 };
    if sol.len() <= max_sol {
        let mut poly_bases: Vec<Vec<Poly>> = Vec::with_capacity(weights.len());
        let mut basis_ok = true;
        for (bk, wb) in weights.iter().enumerate() {
            let k = wb.basis.len();
            if reduce_block[bk] && k >= 2 {
                let last_m = &wb.basis[k - 1];
                let Some(last_p) = monomial_to_poly(last_m, limits) else {
                    basis_ok = false;
                    break;
                };
                let last_deg = last_m.degree() as i32;
                let mut pb = Vec::with_capacity(k - 1);
                for mi in &wb.basis[..(k - 1)] {
                    let Some(mp) = monomial_to_poly(mi, limits) else {
                        basis_ok = false;
                        break;
                    };
                    let sc = rat_pow_signed(pt_c, mi.degree() as i32 - last_deg);
                    let Ok(diff) = mp.sub(&last_p.scale(&sc), limits) else {
                        basis_ok = false;
                        break;
                    };
                    pb.push(diff);
                }
                if !basis_ok {
                    break;
                }
                poly_bases.push(pb);
            } else {
                let mut pb = Vec::with_capacity(k);
                for mi in &wb.basis {
                    let Some(mp) = monomial_to_poly(mi, limits) else {
                        basis_ok = false;
                        break;
                    };
                    pb.push(mp);
                }
                if !basis_ok {
                    break;
                }
                poly_bases.push(pb);
            }
        }
        if basis_ok
            && let Some(res) = refine_poly_bases_via_rref(
                target,
                sos_deg,
                weights,
                &poly_bases,
                eq_constraints,
                &block_offsets,
                sol,
                vars,
                limits,
            )
        {
            return Some(res);
        }
    }
    crate::diagnostics::record(|e| e.exact_reconstruction_failure += 1);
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
