use super::*;

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(crate) fn extract_exact_rational_sos(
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
pub(super) fn exact_linear_repair_residual(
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

/// Snap a float64 Gram matrix entry:
/// - `mode < 0`: dyadic snapping `round(raw * 2^k) / 2^k` where `k = (-mode) as u32` (common denominator!).
/// - `mode > 0`: continued-fraction `snap_rational(raw, mode)`.
pub(super) fn snap_gram_entry(raw: f64, mode: i64) -> Option<BigRational> {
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
