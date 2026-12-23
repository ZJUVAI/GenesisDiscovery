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
