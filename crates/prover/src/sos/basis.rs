use super::*;

/// Generate all monomials in `vars` with total degree in `min_deg..=max_deg`.
pub(crate) fn gen_monomials(vars: &[String], min_deg: u32, max_deg: u32) -> Vec<Monomial> {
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
/// Handles zero eigenvalues on the PSD boundary natively without square roots.
pub(crate) fn rational_ldlt(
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
pub(super) fn eval_poly_at_ones(p: &Poly) -> BigRational {
    p.terms()
        .values()
        .fold(BigRational::zero(), |acc, c| acc + c)
}

pub(super) fn monomial_to_poly(m: &Monomial, limits: PolyLimits) -> Option<Poly> {
    let mut p = Poly::one();
    for (v, &e) in m.powers() {
        let vp = Poly::var(v).pow(e, limits).ok()?;
        p = p.mul(&vp, limits).ok()?;
    }
    Some(p)
}

/// Build weight blocks for polynomial `boosted` up to degree `sos_deg`.
/// Returns `(weights, local_steps, strict_steps)`.
pub(super) fn build_weight_blocks(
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
    // Triple products `g_i * g_j * g_k >= 0` for 2-var bounded simplex/box domains (e.g. `x>=0, y>=0, 1-x-y>=0`)
    // and 3-generator linear cones (`base_nonneg.len() == 3`, all deg 1, when not covered by `single_var_nonneg`).
    if (all_vars.len() == 2 && (3..=4).contains(&base_nonneg.len()))
        || (base_nonneg.len() == 3 && single_var_nonneg.len() < 3)
    {
        for i in 0..base_nonneg.len() {
            for j in (i + 1)..base_nonneg.len() {
                for k in (j + 1)..base_nonneg.len() {
                    let Ok(p01) = base_nonneg[i].0.mul(&base_nonneg[j].0, limits) else {
                        continue;
                    };
                    let Ok(p012) = p01.mul(&base_nonneg[k].0, limits) else {
                        continue;
                    };
                    let gd = p012.degree();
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
                        let s01 = base_step_len + local_steps.len();
                        let strict_01 = base_strict.contains(&base_nonneg[i].1)
                            && base_strict.contains(&base_nonneg[j].1);
                        if strict_01 {
                            local_steps.push(L0Rule::MulPos(base_nonneg[i].1, base_nonneg[j].1));
                            strict_set.insert(s01);
                        } else {
                            local_steps.push(L0Rule::MulNonNeg(base_nonneg[i].1, base_nonneg[j].1));
                        }
                        let s012 = base_step_len + local_steps.len();
                        if strict_01 && base_strict.contains(&base_nonneg[k].1) {
                            local_steps.push(L0Rule::MulPos(s01, base_nonneg[k].1));
                            strict_set.insert(s012);
                        } else {
                            local_steps.push(L0Rule::MulNonNeg(s01, base_nonneg[k].1));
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
    }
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

/// Exact Reznick Newton-polytope basis pruning for positive-monomial weighted SOS blocks
/// (`eq_constraints` must be empty). Every weight `wb.poly` must be a single monomial with a
/// positive rational coefficient; any basis monomial `u` for which `e(wb.poly) + 2*e(u)` lies
/// outside `conv(supp(target))` MUST have zero diagonal entry in every PSD Gram matrix and can
/// be removed without losing any exact SOS representation (while eliminating forced zero rows
/// that cause singular Gram matrices in SDP / rational snapping!).
pub(crate) fn prune_monomial_weights_newton(
    target: &Poly,
    all_vars: &[String],
    weights: &mut Vec<WeightBlock>,
) {
    let nv = all_vars.len();
    if nv == 0 || target.is_zero() || weights.is_empty() {
        return;
    }
    // Every weight block must be a single monomial with strictly positive coefficient.
    let mut weight_exps: Vec<Vec<i64>> = Vec::with_capacity(weights.len());
    for wb in weights.iter() {
        if wb.poly.num_terms() != 1 {
            return;
        }
        let Some((wm, wc)) = wb.poly.terms().iter().next() else {
            return;
        };
        if !wc.is_positive() {
            return;
        }
        let w_exp: Vec<i64> = all_vars
            .iter()
            .map(|v| wm.powers().get(v).copied().unwrap_or(0) as i64)
            .collect();
        weight_exps.push(w_exp);
    }

    let supp: Vec<Vec<i64>> = target
        .terms()
        .keys()
        .map(|m| {
            all_vars
                .iter()
                .map(|v| m.powers().get(v).copied().unwrap_or(0) as i64)
                .collect()
        })
        .collect();
    if supp.is_empty() {
        return;
    }

    // 1. Coordinate box `[min_e[i], max_e[i]]` and total-degree `[min_deg, max_deg]`.
    let mut min_e = vec![i64::MAX; nv];
    let mut max_e = vec![i64::MIN; nv];
    let mut min_deg = i64::MAX;
    let mut max_deg = i64::MIN;
    for e in &supp {
        let mut s = 0i64;
        for i in 0..nv {
            if e[i] < min_e[i] {
                min_e[i] = e[i];
            }
            if e[i] > max_e[i] {
                max_e[i] = e[i];
            }
            s += e[i];
        }
        if s < min_deg {
            min_deg = s;
        }
        if s > max_deg {
            max_deg = s;
        }
    }

    // 2. Exact 2D convex hull for `nv == 2` or 3-variable homogeneous (`e_2 = deg - e_0 - e_1`),
    //    or symmetry-invariant supporting hyperplanes `c in {-1, 0, 1}^nv` for `nv in {3, 4}`.
    let is_homog_3 = nv == 3 && target.is_homogeneous().is_some();
    let hull_2d: Option<Vec<(i64, i64)>> = if nv == 2 || is_homog_3 {
        let mut pts: Vec<(i64, i64)> = supp.iter().map(|e| (e[0], e[1])).collect();
        pts.sort_unstable();
        pts.dedup();
        if pts.len() <= 2 {
            Some(pts)
        } else {
            let cross = |o: (i64, i64), a: (i64, i64), b: (i64, i64)| -> i64 {
                (a.0 - o.0) * (b.1 - o.1) - (a.1 - o.1) * (b.0 - o.0)
            };
            let mut lower: Vec<(i64, i64)> = Vec::new();
            for &p in &pts {
                while lower.len() >= 2
                    && cross(lower[lower.len() - 2], lower[lower.len() - 1], p) <= 0
                {
                    lower.pop();
                }
                lower.push(p);
            }
            let mut upper: Vec<(i64, i64)> = Vec::new();
            for &p in pts.iter().rev() {
                while upper.len() >= 2
                    && cross(upper[upper.len() - 2], upper[upper.len() - 1], p) <= 0
                {
                    upper.pop();
                }
                upper.push(p);
            }
            lower.pop();
            upper.pop();
            lower.extend(upper);
            Some(lower)
        }
    } else {
        None
    };

    let dirs: Vec<(Vec<i64>, i64, i64)> = if hull_2d.is_none() && (3..=4).contains(&nv) {
        let mut list = Vec::new();
        let total = 3usize.pow(nv as u32);
        for code in 0..total {
            let mut c = Vec::with_capacity(nv);
            let mut tmp = code;
            let mut nnz = 0usize;
            for _ in 0..nv {
                let d = (tmp % 3) as i64 - 1;
                tmp /= 3;
                if d != 0 {
                    nnz += 1;
                }
                c.push(d);
            }
            if nnz < 2 {
                continue;
            }
            let mut lo = i64::MAX;
            let mut hi = i64::MIN;
            for e in &supp {
                let dot: i64 = (0..nv).map(|i| c[i] * e[i]).sum();
                if dot < lo {
                    lo = dot;
                }
                if dot > hi {
                    hi = dot;
                }
            }
            list.push((c, lo, hi));
        }
        list
    } else {
        Vec::new()
    };

    let in_hull_2d = |hull: &[(i64, i64)], pt: (i64, i64)| -> bool {
        let k = hull.len();
        if k == 0 {
            return false;
        }
        if k == 1 {
            return hull[0] == pt;
        }
        if k == 2 {
            let (a, b) = (hull[0], hull[1]);
            let cr = (b.0 - a.0) * (pt.1 - a.1) - (b.1 - a.1) * (pt.0 - a.0);
            if cr != 0 {
                return false;
            }
            return pt.0 >= a.0.min(b.0)
                && pt.0 <= a.0.max(b.0)
                && pt.1 >= a.1.min(b.1)
                && pt.1 <= a.1.max(b.1);
        }
        for i in 0..k {
            let a = hull[i];
            let b = hull[(i + 1) % k];
            let cr = (b.0 - a.0) * (pt.1 - a.1) - (b.1 - a.1) * (pt.0 - a.0);
            if cr < 0 {
                return false;
            }
        }
        true
    };

    for (wb, w_exp) in weights.iter_mut().zip(&weight_exps) {
        wb.basis.retain(|m| {
            let mut pt = Vec::with_capacity(nv);
            let mut deg_sum = 0i64;
            for i in 0..nv {
                let ei = w_exp[i] + 2 * (m.powers().get(&all_vars[i]).copied().unwrap_or(0) as i64);
                if ei < min_e[i] || ei > max_e[i] {
                    return false;
                }
                deg_sum += ei;
                pt.push(ei);
            }
            if deg_sum < min_deg || deg_sum > max_deg {
                return false;
            }
            if let Some(ref hull) = hull_2d
                && !in_hull_2d(hull, (pt[0], pt[1]))
            {
                return false;
            }
            for (c, lo, hi) in &dirs {
                let dot: i64 = (0..nv).map(|i| c[i] * pt[i]).sum();
                if dot < *lo || dot > *hi {
                    return false;
                }
            }
            true
        });
    }
    weights.retain(|wb| !wb.basis.is_empty());
}
