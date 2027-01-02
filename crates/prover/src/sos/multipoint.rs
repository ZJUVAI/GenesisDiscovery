use super::*;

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

/// Multi-point Exact Rational Facial Reduction at exact rational boundary/pair-symmetric zeros.
#[allow(clippy::type_complexity)]
pub(super) fn solve_weighted_sos_multipoint_facial(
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
    // Asymmetric boundary edge rays (e.g. `(4, 1, 0)` on `a^4*b+b^4*c+c^4*a <= 256/3125`):
    for (p, q) in [(2, 1), (3, 1), (4, 1), (5, 1), (3, 2)] {
        push_perms(&mut cand_pts, rat(p, 1), rat(q, 1), rat(0, 1));
        push_perms(&mut cand_pts, rat(p, p + q), rat(q, p + q), rat(0, 1));
    }
    // Pair-equal interior rays (e.g. `(3, 1, 1)` on `567_neq_P90`, `(2, 1, 1)`, `(1, 1, 1)`):
    push_perms(&mut cand_pts, rat(1, 1), rat(1, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(2, 1), rat(1, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(3, 1), rat(1, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(4, 1), rat(1, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(2, 1), rat(2, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(3, 1), rat(3, 1), rat(1, 1));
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
pub(super) fn solve_weighted_sos_dynamic_facial(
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

    // Include `(c, ..., c)` for common rational `c` (`1, 1/2, 1/3, 2`, plus `0` for
    // inhomogeneous polynomials where `(0, ..., 0)` is a nontrivial zero!).
    if target.is_homogeneous().is_none() {
        try_add_pt(vec![BigRational::zero(); nv]);
    }
    for (num, den) in [(1i64, 1i64), (1, 2), (1, 3), (2, 1)] {
        let r = BigRational::new(BigInt::from(num), BigInt::from(den));
        try_add_pt(vec![r; nv]);
    }
    // For 2-variable inhomogeneous problems (e.g., orthant polynomials vanishing at `(0, 0)`
    // or small integer lattice points), scan `[-2..=2]^2` (25 points, < 0.02 ms).
    if nv == 2 && target.is_homogeneous().is_none() {
        for a in -2..=2i64 {
            for b in -2..=2i64 {
                try_add_pt(vec![
                    BigRational::from_integer(BigInt::from(a)),
                    BigRational::from_integer(BigInt::from(b)),
                ]);
            }
        }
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
            let null_vecs = rational_nullspace_basis(mat, wb.basis.len())?;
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

    let sol = &solve_sdp(col_entries, &full_b, &cones, &q_obj, 150, 0.0)?;
    for max_denom in repair_modes(sol, true) {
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
    crate::diagnostics::record(|e| e.exact_reconstruction_failure += 1);
    None
}
