use super::*;

/// Sparse Newton-polytope / half-exponent SOS prover for unconstrained (or orthant-nonneg)
/// high-degree sparse polynomials (e.g. degree 8–16 polynomials with `<= 64` terms like
/// `4*x^4*y^6 + x^2 - x*y^2 + y^2` or `x^4*y^4 - 2*x^5*y^3*z^2 + x^6*y^2*z^4 + ...`).
/// By Reznick's Theorem, any SOS basis monomial `b` satisfies `2*b in conv(supp(P))`.
pub fn prove_via_sparse_newton_sos(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    if problem.variables.is_empty() || problem.variables.len() > 10 {
        return None;
    }
    let mut builder = proof::CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.eq_steps.is_empty() {
        return None;
    }
    let mut guard_budget = 6usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut guard_budget, limits)
    };
    if !guard_all_denominators_nested(
        &mut builder,
        problem,
        &problem.goal.lhs,
        &mut guard_helper,
        limits,
    ) || !guard_all_denominators_nested(
        &mut builder,
        problem,
        &problem.goal.rhs,
        &mut guard_helper,
        limits,
    ) {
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
    let raw_target = if (problem.goal.op == RelOp::Le) ^ neg_denom {
        raw_diff.neg()
    } else {
        raw_diff
    };
    let (target, stripped_pos) = strip_lcm_excess_factor(
        &mut builder,
        &problem.goal.lhs,
        &problem.goal.rhs,
        &d1,
        &d2,
        &raw_target,
        limits,
    );
    let deg = target.degree();
    if deg < 4 || !deg.is_multiple_of(2) || deg > 18 || target.num_terms() > 80 {
        return None;
    }
    // Collect half-exponents of all even positive terms in `target` plus cross-term witnesses.
    let mut basis_set: BTreeSet<Monomial> = BTreeSet::new();
    let mut max_half_var: BTreeMap<String, u32> = BTreeMap::new();
    for (m, c) in target.terms() {
        if c.is_positive() && m.powers().values().all(|&e| e.is_multiple_of(2)) {
            let mut half_p = BTreeMap::new();
            for (v, &e) in m.powers() {
                let he = e / 2;
                if he > 0 {
                    half_p.insert(v.clone(), he);
                    let entry = max_half_var.entry(v.clone()).or_insert(0);
                    if he > *entry {
                        *entry = he;
                    }
                }
            }
            basis_set.insert(Monomial::from_powers(half_p));
        }
    }
    if basis_set.is_empty() || basis_set.len() > 28 {
        return None;
    }
    // Add any monomial `b` such that `b * h` equals a term in `target` for some `h` in `basis_set`
    // and `b` stays within the per-variable half-exponent bounding box.
    let seeds: Vec<Monomial> = basis_set.iter().cloned().collect();
    for tm in target.terms().keys() {
        for h in &seeds {
            if let Some(b) = reduction::monomial_div_pub(tm, h) {
                let within_box = b.degree() <= deg / 2
                    && b.powers()
                        .iter()
                        .all(|(v, &e)| e <= max_half_var.get(v).copied().unwrap_or(0));
                if within_box {
                    basis_set.insert(b);
                }
            }
        }
    }
    if basis_set.len() > 36 {
        return None;
    }
    let basis: Vec<Monomial> = basis_set.into_iter().collect();
    let weights = vec![WeightBlock {
        poly: Poly::one(),
        step_id: None,
        basis,
    }];
    let (sos_blocks, eq_mults) =
        solve_weighted_sos(&target, deg, &weights, &[], &problem.variables, limits)?;
    let strict_set = BTreeSet::new();
    let mut concl = emit_sos_steps(
        &mut builder.steps,
        &target,
        sos_blocks,
        eq_mults,
        &strict_set,
    );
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

/// Pure-L0 Scalar-Conic Linear-Generator Product LP (`sum c_k * P_k + sum h_e * eq_e == target`
/// with `c_k >= 0`), where each `P_k` is a linear assumption `g_i >= 0`, pairwise product
/// `g_i * g_j >= 0`, or triple product `g_i * g_j * g_k >= 0` (`deg <= 4`, up to 16 variables).
/// Solves rearrangement, Chebyshev, ordered-variable, box-product, and Diaz–Metcalf inequalities
/// in `< 2 ms` without any PSD cone!
pub fn prove_via_conic_product_lp(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    if problem.variables.len() < 2 || problem.variables.len() > 16 {
        return None;
    }
    let mut builder = proof::CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let lin_nonneg: Vec<(Poly, usize)> = builder
        .nonneg_steps
        .iter()
        .filter(|(p, _)| p.degree() == 1)
        .map(|(p, &s)| (p.clone(), s))
        .collect();
    // Only invoke when there are at least 2 linear assumptions (including non-variable ones like `a - b >= 0` or `M - x >= 0`).
    let has_compound_lin = lin_nonneg.iter().any(|(p, _)| p.num_terms() >= 2);
    if lin_nonneg.len() < 2 || !has_compound_lin {
        return None;
    }

    let mut guard_budget = 6usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut guard_budget, limits)
    };
    if !guard_all_denominators_nested(
        &mut builder,
        problem,
        &problem.goal.lhs,
        &mut guard_helper,
        limits,
    ) || !guard_all_denominators_nested(
        &mut builder,
        problem,
        &problem.goal.rhs,
        &mut guard_helper,
        limits,
    ) {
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
    let raw_target = if (problem.goal.op == RelOp::Le) ^ neg_denom {
        raw_diff.neg()
    } else {
        raw_diff
    };
    let (target, stripped_pos) = strip_lcm_excess_factor(
        &mut builder,
        &problem.goal.lhs,
        &problem.goal.rhs,
        &d1,
        &d2,
        &raw_target,
        limits,
    );
    let deg = target.degree();
    if !(1..=4).contains(&deg) || target.is_zero() || target.num_terms() > 160 {
        return None;
    }

    // Build candidate conic generators `(poly, step_recipe)` up to degree `deg`,
    // tracking `MulNonNeg` step recipes lazily so unused products emit zero L0 steps!
    #[derive(Clone)]
    enum ProdRecipe {
        Single(usize),
        Pair(usize, usize),
        Triple(usize, usize, usize),
    }

    let mut prods: Vec<(Poly, ProdRecipe)> = Vec::new();
    let mut seen: BTreeSet<Poly> = BTreeSet::new();
    let is_homog = target.is_homogeneous() == Some(deg);

    // 1. Degree-1 linear generators (only if inhomogeneous or deg == 1).
    if !is_homog || deg == 1 {
        for (p, s) in &lin_nonneg {
            if seen.insert(p.clone()) {
                prods.push((p.clone(), ProdRecipe::Single(*s)));
            }
        }
    }
    // 2. Degree-2 pairwise products `g_i * g_j`.
    if deg >= 2 && (!is_homog || deg == 2) {
        let cap = if lin_nonneg.len() <= 20 {
            lin_nonneg.len()
        } else {
            20
        };
        for i in 0..cap {
            for j in (i + 1)..cap {
                if prods.len() >= 260 {
                    break;
                }
                let (ref pi, si) = lin_nonneg[i];
                let (ref pj, sj) = lin_nonneg[j];
                // For large variable counts (> 6), only pair generators sharing a variable
                // OR pairs of compound differences (rearrangement / Diaz-Metcalf).
                if problem.variables.len() > 6 && pi.num_terms() == 1 && pj.num_terms() == 1 {
                    continue;
                }
                if let Ok(prod) = pi.mul(pj, limits)
                    && prod.degree() <= deg
                    && (!is_homog || prod.is_homogeneous() == Some(deg))
                    && seen.insert(prod.clone())
                {
                    prods.push((prod, ProdRecipe::Pair(si, sj)));
                }
            }
        }
    }
    // 3. Degree-3 triple products `g_i * g_j * g_k` (key for cleared rational rearrangement like `x/a + y/b + z/c`!).
    if deg == 3 && lin_nonneg.len() <= 12 {
        let singles: Vec<(Poly, usize)> = lin_nonneg
            .iter()
            .filter(|(p, _)| p.num_terms() == 1)
            .cloned()
            .collect();
        let compounds: Vec<(Poly, usize)> = lin_nonneg
            .iter()
            .filter(|(p, _)| p.num_terms() >= 2)
            .cloned()
            .collect();
        // `var * diff1 * diff2` and `diff1 * diff2 * diff3`
        for (vs, s_v) in &singles {
            for i in 0..compounds.len() {
                for j in (i + 1)..compounds.len() {
                    if prods.len() >= 320 {
                        break;
                    }
                    if let Ok(p12) = compounds[i].0.mul(&compounds[j].0, limits)
                        && let Ok(p123) = vs.mul(&p12, limits)
                        && (!is_homog || p123.is_homogeneous() == Some(deg))
                        && seen.insert(p123.clone())
                    {
                        prods.push((
                            p123,
                            ProdRecipe::Triple(*s_v, compounds[i].1, compounds[j].1),
                        ));
                    }
                }
            }
        }
        // Also `var1 * var2 * diff` (for e.g. `a*b*(z - y)`).
        for i in 0..singles.len() {
            for j in (i + 1)..singles.len() {
                for (cp, sc) in &compounds {
                    if prods.len() >= 360 {
                        break;
                    }
                    if let Ok(p12) = singles[i].0.mul(&singles[j].0, limits)
                        && let Ok(p123) = p12.mul(cp, limits)
                        && (!is_homog || p123.is_homogeneous() == Some(deg))
                        && seen.insert(p123.clone())
                    {
                        prods.push((p123, ProdRecipe::Triple(singles[i].1, singles[j].1, *sc)));
                    }
                }
            }
        }
    }
    if prods.is_empty() {
        return None;
    }

    // Optional linear equality multipliers `h_e * eq_e` (e.g. `a + b + c = x + y + z`).
    let eq_constraints: Vec<(Poly, usize)> = builder
        .eq_steps
        .iter()
        .filter(|(p, _)| p.degree() <= deg && p.degree() >= 1)
        .map(|(p, &s)| (p.clone(), s))
        .collect();
    let mut eq_bases: Vec<Vec<Monomial>> = Vec::with_capacity(eq_constraints.len());
    for (eq_p, _) in &eq_constraints {
        let rem_d = (deg - eq_p.degree()).min(2);
        let min_d = if is_homog && eq_p.is_homogeneous().is_some() {
            rem_d
        } else {
            0
        };
        let b = gen_monomials(&problem.variables, min_d, rem_d);
        if b.len() <= 64 {
            eq_bases.push(b);
        } else {
            eq_bases.push(Vec::new());
        }
    }

    let mut all_monoms: BTreeSet<Monomial> = target.terms().keys().cloned().collect();
    for (p, _) in &prods {
        for m in p.terms().keys() {
            all_monoms.insert(m.clone());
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
    let n_prods = prods.len();
    let mut eq_offsets = Vec::with_capacity(eq_bases.len());
    let mut total_vars = n_prods;
    for basis in &eq_bases {
        eq_offsets.push((total_vars, basis.len()));
        total_vars += basis.len();
    }
    if total_vars == 0 || total_vars > 600 {
        return None;
    }

    let mut col_entries: Vec<Vec<(usize, f64)>> = vec![Vec::new(); total_vars];
    let mut b = vec![0.0f64; n_eq_rows + n_prods];
    for (m, c) in target.terms() {
        if let Some(&row) = monom_idx.get(m) {
            b[row] = c.to_f64()?;
        }
    }
    for (k, (p, _)) in prods.iter().enumerate() {
        // `-x_k + s_k = 0, s_k >= 0` => `x_k >= 0`
        col_entries[k].push((n_eq_rows + k, -1.0));
        for (m, c) in p.terms() {
            if let Some(&row) = monom_idx.get(m) {
                col_entries[k].push((row, c.to_f64()?));
            }
        }
    }
    for (ei, ((eq_p, _), basis)) in eq_constraints.iter().zip(&eq_bases).enumerate() {
        let (off, _) = eq_offsets[ei];
        for (bi, bm) in basis.iter().enumerate() {
            for (em, ec) in eq_p.terms() {
                if let Ok(full_m) = bm.mul(em, limits)
                    && let Some(&row) = monom_idx.get(&full_m)
                {
                    col_entries[off + bi].push((row, ec.to_f64()?));
                }
            }
        }
    }

    let cones = vec![
        SupportedConeT::ZeroConeT(n_eq_rows),
        SupportedConeT::NonnegativeConeT(n_prods),
    ];
    // Minimize `sum x_k` slightly to prefer sparse exact solutions!
    let mut q_obj = vec![0.0f64; total_vars];
    for slot in q_obj.iter_mut().take(n_prods) {
        *slot = 1e-3;
    }
    let sol = solve_sdp(col_entries, &b, &cones, &q_obj, 100, 1e-15)?;

    for max_denom in [12i64, 120, 2520] {
        let mut active_prods: Vec<(BigRational, usize)> = Vec::new();
        let mut recon = Poly::zero();
        let mut ok = true;
        for (k, (p, _)) in prods.iter().enumerate() {
            if sol[k] <= 1e-7 {
                continue;
            }
            let Some(c) = snap_rational(sol[k], max_denom) else {
                ok = false;
                break;
            };
            if c.is_positive() {
                let Ok(next) = recon.add(&p.scale(&c), limits) else {
                    ok = false;
                    break;
                };
                recon = next;
                active_prods.push((c, k));
            }
        }
        if !ok || active_prods.is_empty() {
            continue;
        }
        let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
        for (ei, ((eq_p, eq_step), basis)) in eq_constraints.iter().zip(&eq_bases).enumerate() {
            let (off, _) = eq_offsets[ei];
            let mut h = Poly::zero();
            for (bi, bm) in basis.iter().enumerate() {
                if sol[off + bi].abs() <= 1e-7 {
                    continue;
                }
                if let Some(c) = snap_rational(sol[off + bi], max_denom)
                    && !c.is_zero()
                    && let Some(mp) = monomial_to_poly(bm, limits)
                    && let Ok(nh) = h.add(&mp.scale(&c), limits)
                {
                    h = nh;
                }
            }
            if !h.is_zero() {
                if let Ok(he) = h.mul(eq_p, limits)
                    && let Ok(next) = recon.add(&he, limits)
                {
                    recon = next;
                    ideal_terms.push((h.to_expr(), *eq_step));
                } else {
                    ok = false;
                    break;
                }
            }
        }
        if !ok || recon != target {
            continue;
        }

        // Emit pure-L0 steps ONLY for the active positive products!
        let mut sum_step: Option<usize> = None;
        for (c, k) in active_prods {
            let prod_step = match prods[k].1 {
                ProdRecipe::Single(s) => s,
                ProdRecipe::Pair(s1, s2) => builder.push_step(L0Rule::MulNonNeg(s1, s2)),
                ProdRecipe::Triple(s1, s2, s3) => {
                    let s12 = builder.push_step(L0Rule::MulNonNeg(s1, s2));
                    builder.push_step(L0Rule::MulNonNeg(s12, s3))
                }
            };
            let scaled = if c.is_one() {
                prod_step
            } else {
                let cs = builder.push_step(L0Rule::ConstPos(c));
                builder.push_step(L0Rule::MulNonNeg(cs, prod_step))
            };
            sum_step = Some(match sum_step {
                None => scaled,
                Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, scaled)),
            });
        }
        let Some(base_s) = sum_step else {
            continue;
        };
        let mut concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(base_s),
            ideal_terms,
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
    }
    None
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
        true,
    )
}

/// Exact rational Gaussian elimination solving `A * x = b` (`rows` equations, `cols` unknowns).
fn solve_linear_rat_exact(mut mat: Vec<Vec<BigRational>>, cols: usize) -> Option<Vec<BigRational>> {
    let rows = mat.len();
    let mut pivots: Vec<(usize, usize)> = Vec::new();
    let mut cur = 0usize;
    for col in 0..cols {
        if cur >= rows {
            break;
        }
        let Some(piv) = (cur..rows).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(cur, piv);
        let inv = mat[cur][col].recip();
        for cell in &mut mat[cur][col..=cols] {
            *cell = &*cell * &inv;
        }
        for r in 0..rows {
            if r == cur || mat[r][col].is_zero() {
                continue;
            }
            let factor = mat[r][col].clone();
            let piv_row = mat[cur][col..=cols].to_vec();
            for (off, pv) in piv_row.into_iter().enumerate() {
                mat[r][col + off] = &mat[r][col + off] - &factor * &pv;
            }
        }
        pivots.push((cur, col));
        cur += 1;
    }
    for row in &mat[cur..] {
        if !row[cols].is_zero() {
            return None;
        }
    }
    let mut sol = vec![BigRational::zero(); cols];
    for (r, c) in pivots {
        sol[c] = mat[r][cols].clone();
    }
    Some(sol)
}

/// Linear Farkas Cone Positivity & Nonnegativity Helper:
/// Expresses a linear polynomial `target` (`deg <= 1`) as an exact nonnegative linear combination
/// `target == c0 + sum_i lambda_i * a_i + sum_j mu_j * e_j` (`c0 >= 0, lambda_i >= 0`, strict if
/// `c0 > 0` or some `lambda_i > 0` on a strict `Gt` fact `a_i > 0`) over linear facts in `builder`,
/// and emits pure-L0 steps (`ConstPos`, `MulNonNeg`/`MulPos`, `AddNonNeg`, `PolyIdentity`).
pub(crate) fn try_prove_linear_farkas_in_builder(
    builder: &mut proof::CertBuilder,
    target: &Poly,
    strict: bool,
    limits: PolyLimits,
) -> Option<usize> {
    if target.degree() > 1 {
        return None;
    }
    if let Some(c) = target.as_constant() {
        if c.is_positive() {
            return Some(builder.push_step(L0Rule::ConstPos(c)));
        }
        if !strict && c.is_zero() {
            return Some(builder.push_step(L0Rule::SquareNonNeg(Expr::int(0))));
        }
        return None;
    }

    // Collect linear nonneg/pos facts `(poly, step_id, is_strict)` and linear eq facts.
    let mut ineqs: Vec<(Poly, usize, bool)> = Vec::new();
    for (p, &s) in &builder.pos_steps {
        if p.degree() == 1 {
            ineqs.push((p.clone(), s, true));
        }
    }
    for (p, &s) in &builder.nonneg_steps {
        if p.degree() == 1 && !builder.pos_steps.contains_key(p) {
            ineqs.push((p.clone(), s, false));
        }
    }
    let eqs: Vec<(Poly, usize)> = builder
        .eq_steps
        .iter()
        .filter(|(p, _)| p.degree() == 1)
        .map(|(p, &s)| (p.clone(), s))
        .collect();
    if ineqs.is_empty() && eqs.is_empty() {
        return None;
    }
    if ineqs.len() > 28 {
        ineqs.truncate(28);
    }

    // Collect active variables across `target`, `ineqs`, and `eqs`.
    let mut var_set: BTreeSet<String> = BTreeSet::new();
    for m in target.terms().keys() {
        for v in m.powers().keys() {
            var_set.insert(v.clone());
        }
    }
    for (p, _, _) in &ineqs {
        for m in p.terms().keys() {
            for v in m.powers().keys() {
                var_set.insert(v.clone());
            }
        }
    }
    for (p, _) in &eqs {
        for m in p.terms().keys() {
            for v in m.powers().keys() {
                var_set.insert(v.clone());
            }
        }
    }
    let vars: Vec<String> = var_set.into_iter().collect();
    if vars.is_empty() || vars.len() > 14 {
        return None;
    }

    let poly_vec = |p: &Poly| -> Vec<BigRational> {
        let mut out = vec![BigRational::zero(); vars.len() + 1];
        out[0] = p
            .terms()
            .get(&Monomial::one())
            .cloned()
            .unwrap_or_else(BigRational::zero);
        for (i, v) in vars.iter().enumerate() {
            let mut m = BTreeMap::new();
            m.insert(v.clone(), 1u32);
            if let Some(c) = p.terms().get(&Monomial::from_powers(m)) {
                out[i + 1] = c.clone();
            }
        }
        out
    };

    let t_vec = poly_vec(target);
    let ineq_vecs: Vec<Vec<BigRational>> = ineqs.iter().map(|(p, _, _)| poly_vec(p)).collect();
    let eq_vecs: Vec<Vec<BigRational>> = eqs.iter().map(|(p, _)| poly_vec(p)).collect();

    // Helper: emit L0 proof once exact `(c0, lambdas, mus)` are verified.
    let emit_farkas = |b: &mut proof::CertBuilder,
                       c0: BigRational,
                       lambdas: &[(usize, BigRational)],
                       mus: &[(usize, BigRational)]|
     -> Option<usize> {
        if c0.is_negative() || lambdas.iter().any(|(_, l)| l.is_negative()) {
            return None;
        }
        let any_strict = c0.is_positive()
            || lambdas
                .iter()
                .any(|&(idx, ref l)| l.is_positive() && ineqs[idx].2);
        if strict && !any_strict {
            return None;
        }
        // Double-check exact polynomial identity `target == c0 + sum l_i * a_i + sum m_j * e_j`.
        let mut check = Poly::constant(c0.clone());
        for &(idx, ref l) in lambdas {
            if !l.is_zero() {
                check = check.add(&ineqs[idx].0.scale(l), limits).ok()?;
            }
        }
        for &(idx, ref mu) in mus {
            if !mu.is_zero() {
                check = check.add(&eqs[idx].0.scale(mu), limits).ok()?;
            }
        }
        if check != *target {
            return None;
        }

        let mut acc: Option<usize> = None;
        if c0.is_positive() {
            acc = Some(b.push_step(L0Rule::ConstPos(c0)));
        }
        for &(idx, ref l) in lambdas {
            if l.is_zero() {
                continue;
            }
            let (_, step_id, is_s) = ineqs[idx];
            let term_s = if l.is_one() {
                step_id
            } else {
                let lp = b.push_step(L0Rule::ConstPos(l.clone()));
                if is_s {
                    b.push_step(L0Rule::MulPos(lp, step_id))
                } else {
                    b.push_step(L0Rule::MulNonNeg(lp, step_id))
                }
            };
            acc = Some(match acc {
                None => term_s,
                Some(prev) => b.push_step(L0Rule::AddNonNeg(prev, term_s)),
            });
        }
        let base_s = match acc {
            Some(s) => s,
            None => {
                if strict {
                    return None;
                }
                b.push_step(L0Rule::SquareNonNeg(Expr::int(0)))
            }
        };
        let ideal_terms: Vec<(Expr, usize)> = mus
            .iter()
            .filter(|(_, mu)| !mu.is_zero())
            .map(|&(idx, ref mu)| (Expr::Num(mu.clone()), eqs[idx].1))
            .collect();
        let id = b.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(base_s),
            ideal_terms,
        });
        if strict {
            b.pos_steps.entry(target.clone()).or_insert(id);
        }
        b.nonneg_steps.entry(target.clone()).or_insert(id);
        Some(id)
    };

    // Fast Path 1: single generator `target == c0 + lambda * a_i` (`< 0.005 ms`).
    let first_nz = (1..=vars.len()).find(|&k| !t_vec[k].is_zero())?;
    for (i, iv) in ineq_vecs.iter().enumerate() {
        if iv[first_nz].is_zero() {
            continue;
        }
        let lam = &t_vec[first_nz] / &iv[first_nz];
        if !lam.is_positive() {
            continue;
        }
        if (1..=vars.len()).all(|k| &lam * &iv[k] == t_vec[k]) {
            let c0 = &t_vec[0] - &lam * &iv[0];
            if let Some(id) = emit_farkas(builder, c0, &[(i, lam)], &[]) {
                return Some(id);
            }
        }
    }

    // General Path: tiny Clarabel LP (`c0 >= 0, lambda_i >= 0, mu_j free`) + exact rational support solve.
    let m = ineqs.len();
    let e = eqs.len();
    let n_vars_lp = 1 + m + e; // col 0 = c0, cols 1..=m = lambda_i, cols 1+m.. = mu_j
    let n_eq = vars.len() + 1;
    let n_nn = 1 + m;
    let mut col_entries: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n_vars_lp];
    let mut b_rhs = vec![0.0f64; n_eq + n_nn];
    for r in 0..n_eq {
        b_rhs[r] = t_vec[r].to_f64()?;
    }
    // c0 column: matches constant row 0 and has nonneg constraint row `n_eq`.
    col_entries[0].push((0, 1.0));
    col_entries[0].push((n_eq, -1.0));
    for i in 0..m {
        for (r, val) in ineq_vecs[i].iter().enumerate().take(n_eq) {
            let v = val.to_f64()?;
            if v != 0.0 {
                col_entries[1 + i].push((r, v));
            }
        }
        col_entries[1 + i].push((n_eq + 1 + i, -1.0));
    }
    for j in 0..e {
        for (r, val) in eq_vecs[j].iter().enumerate().take(n_eq) {
            let v = val.to_f64()?;
            if v != 0.0 {
                col_entries[1 + m + j].push((r, v));
            }
        }
    }
    // Objective: minimize `sum lambda_i` (and slightly reward strictness when `strict == true`).
    let mut q_obj = vec![0.0f64; n_vars_lp];
    q_obj[0] = if strict { -1e-2 } else { 1e-3 };
    for i in 0..m {
        q_obj[1 + i] = if strict && ineqs[i].2 { 0.5 } else { 1.0 };
    }
    let cones = vec![
        SupportedConeT::ZeroConeT(n_eq),
        SupportedConeT::NonnegativeConeT(n_nn),
    ];
    let sol = solve_sdp(col_entries, &b_rhs, &cones, &q_obj, 80, 0.0)?;

    // Attempt 1: exact rational solve on the active support `{ c : |sol[c]| > 1e-6 }`!
    let mut active_cols: Vec<usize> = Vec::new();
    for (c, &v) in sol.iter().enumerate() {
        if c <= m {
            if v > 1e-6 {
                active_cols.push(c);
            }
        } else if v.abs() > 1e-6 {
            active_cols.push(c);
        }
    }
    if !active_cols.is_empty() && active_cols.len() <= n_eq + 4 {
        let mut mat = vec![vec![BigRational::zero(); active_cols.len() + 1]; n_eq];
        for (ci, &col) in active_cols.iter().enumerate() {
            if col == 0 {
                mat[0][ci] = BigRational::one();
            } else if col <= m {
                for r in 0..n_eq {
                    mat[r][ci] = ineq_vecs[col - 1][r].clone();
                }
            } else {
                for r in 0..n_eq {
                    mat[r][ci] = eq_vecs[col - 1 - m][r].clone();
                }
            }
        }
        for r in 0..n_eq {
            mat[r][active_cols.len()] = t_vec[r].clone();
        }
        if let Some(exact_x) = solve_linear_rat_exact(mat, active_cols.len()) {
            let mut c0 = BigRational::zero();
            let mut lambdas = Vec::new();
            let mut mus = Vec::new();
            for (&col, val) in active_cols.iter().zip(exact_x) {
                if col == 0 {
                    c0 = val;
                } else if col <= m {
                    lambdas.push((col - 1, val));
                } else {
                    mus.push((col - 1 - m, val));
                }
            }
            if let Some(id) = emit_farkas(builder, c0, &lambdas, &mus) {
                return Some(id);
            }
        }
    }

    // Attempt 2: snap LP solution to small rationals and verify exact identity.
    for max_d in [120i64, 2520] {
        let mut lambdas = Vec::new();
        let mut mus = Vec::new();
        let mut ok = true;
        for i in 0..m {
            let raw = sol[1 + i];
            if raw > 1e-6 {
                let Some(r) = snap_rational(raw, max_d) else {
                    ok = false;
                    break;
                };
                if r.is_positive() {
                    lambdas.push((i, r));
                }
            }
        }
        if !ok {
            continue;
        }
        for j in 0..e {
            let raw = sol[1 + m + j];
            if raw.abs() > 1e-6 {
                let Some(r) = snap_rational(raw, max_d) else {
                    ok = false;
                    break;
                };
                if !r.is_zero() {
                    mus.push((j, r));
                }
            }
        }
        if !ok {
            continue;
        }
        let mut lin_sum = Poly::zero();
        for &(idx, ref l) in &lambdas {
            let Ok(next) = lin_sum.add(&ineqs[idx].0.scale(l), limits) else {
                ok = false;
                break;
            };
            lin_sum = next;
        }
        for &(idx, ref mu) in &mus {
            let Ok(next) = lin_sum.add(&eqs[idx].0.scale(mu), limits) else {
                ok = false;
                break;
            };
            lin_sum = next;
        }
        if !ok {
            continue;
        }
        if let Ok(rem) = target.sub(&lin_sum, limits)
            && let Some(c0) = rem.as_constant()
            && let Some(id) = emit_farkas(builder, c0, &lambdas, &mus)
        {
            return Some(id);
        }
    }
    None
}

/// Standalone Linear Farkas Cone prover for `DomainObligation` (`gp > 0` or `gp >= 0`, `deg(gp) <= 1`).
fn prove_linear_farkas_l0(prob: &Problem, gp: &Poly, limits: PolyLimits) -> Option<ProofCert> {
    if gp.degree() > 1 || prob.goal.rhs != Expr::int(0) {
        return None;
    }
    let strict = match prob.goal.op {
        RelOp::Gt => true,
        RelOp::Ge => false,
        _ => return None,
    };
    let mut builder = proof::CertBuilder::new(limits);
    builder.seed_assumptions(prob);
    let step = try_prove_linear_farkas_in_builder(&mut builder, gp, strict, limits)?;
    let cert = builder.finish(step);
    if verify_proof(prob, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 algebraic positivity prover for nonneg-orthant domain obligations (e.g.
/// `a, b, c >= 0, a*b + b*c + c*a > 0` or `a + b > 0, b + c > 0, c + a > 0`, or 4-var
/// `a, b, c, d >= 0, a + b + c > 0, ...`). Derives strict positivity of denominators like
/// `a + b`, `b^2 + c^2`, `a^2 + b^2 + c^2`, `a^3 + b^3 + c^3`, `a^2 + b*c`, `2*a^2 + b*c`,
/// `a^3 + (b + c)^3`, `a*b^2 + b*c^2 + c*a^2`, `a^2*b + b^2*c + c^2*a`, and any positive
/// linear combination + nonneg remainder / product thereof in < 0.1 ms without SDP.
fn prove_orthant_domain_pos_l0(prob: &Problem, gp: &Poly, limits: PolyLimits) -> Option<ProofCert> {
    if prob.goal.op != RelOp::Gt || prob.goal.rhs != Expr::int(0) || gp.is_zero() {
        return None;
    }
    let mut builder = proof::CertBuilder::new(limits);
    builder.seed_assumptions(prob);
    if let Some(s) = builder.prove_pos(&gp.to_expr()) {
        let cert = builder.finish(s);
        if verify_proof(prob, &cert, limits).is_ok() {
            return Some(cert);
        }
    }

    // Collect nonnegative variables `v_i >= 0` (also works when extra variables like `k` are present).
    let nonneg_vars: Vec<(String, usize)> = prob
        .variables
        .iter()
        .filter_map(|v| {
            let vp = Poly::var(v);
            builder.nonneg_steps.get(&vp).map(|&s| (v.clone(), s))
        })
        .collect();
    if !(2..=4).contains(&nonneg_vars.len()) {
        return None;
    }

    // Helper: record a derived strictly positive polynomial `p > 0` in `builder`.
    let register_pos = |b: &mut proof::CertBuilder, p: Poly, s: usize| {
        b.pos_steps.entry(p.clone()).or_insert(s);
        b.nonneg_steps.entry(p).or_insert(s);
    };

    // 0. Seed `P > 0` from equality assumptions `P = K` (or `K = P`) where `K > 0` is a positive
    //    rational constant (e.g. `a*b + b*c + c*a = 1`, `a^2 + b^2 + c^2 = 3`, `a + b + c = 1`).
    for (idx, a) in prob.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let (Ok((nl, dl)), Ok((nr, dr))) = (
            Poly::rational_from_expr(&a.lhs, limits),
            Poly::rational_from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        if dl != Poly::one() || dr != Poly::one() {
            continue;
        }
        let eq_p = match nl.sub(&nr, limits) {
            Ok(p) => p,
            Err(_) => continue,
        };
        if let Some(c) = nr.as_constant()
            && c.is_positive()
            && !nl.is_zero()
            && !builder.pos_steps.contains_key(&nl)
        {
            let eq_s = builder.push_step(L0Rule::Assume(idx));
            let c_pos = builder.push_step(L0Rule::ConstPos(c));
            let p_pos = builder.push_step(L0Rule::PolyIdentity {
                target: nl.to_expr(),
                base: Some(c_pos),
                ideal_terms: vec![(Expr::int(1), eq_s)],
            });
            register_pos(&mut builder, nl, p_pos);
            let _ = eq_p;
        } else if let Some(c) = nl.as_constant()
            && c.is_positive()
            && !nr.is_zero()
            && !builder.pos_steps.contains_key(&nr)
        {
            let eq_s = builder.push_step(L0Rule::Assume(idx));
            let c_pos = builder.push_step(L0Rule::ConstPos(c));
            let p_pos = builder.push_step(L0Rule::PolyIdentity {
                target: nr.to_expr(),
                base: Some(c_pos),
                ideal_terms: vec![(Expr::int(-1), eq_s)],
            });
            register_pos(&mut builder, nr, p_pos);
            let _ = eq_p;
        }
    }

    // Helper: prove `p > 0` from `p >= 0` and `p^2 > 0` via `NonNegSquareDiff(p, 0, p^2)`.
    let derive_pos_from_sq =
        |b: &mut proof::CertBuilder, p: &Poly, sq_pos: usize| -> Option<usize> {
            let p_nn = b.prove_nonneg(&p.to_expr())?;
            let zero_nn = b.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
            let diff_gt = b.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: p_nn,
                rhs_nonneg: zero_nn,
                sq_diff: sq_pos,
            });
            let id = b.push_step(L0Rule::PolyIdentity {
                target: p.to_expr(),
                base: Some(diff_gt),
                ideal_terms: vec![],
            });
            register_pos(b, p.clone(), id);
            Some(id)
        };

    // Helper: try proving `target > 0` as `t * base + rem` where `base > 0` is already known
    // and `rem` has all nonneg coefficients on `v_i >= 0`.
    let try_pos_plus_nonneg = |b: &mut proof::CertBuilder, target: &Poly| -> Option<usize> {
        if let Some(s) = b.prove_pos(&target.to_expr()) {
            return Some(s);
        }
        let known_pos: Vec<(Poly, usize)> = b
            .pos_steps
            .iter()
            .filter(|(p, _)| !p.is_zero() && p.degree() <= target.degree())
            .map(|(p, &s)| (p.clone(), s))
            .collect();
        for (bp, bs) in known_pos {
            let mut min_ratio: Option<BigRational> = None;
            let mut ok = true;
            for (m, bc) in bp.terms() {
                if !bc.is_positive() {
                    ok = false;
                    break;
                }
                let Some(tc) = target.terms().get(m) else {
                    ok = false;
                    break;
                };
                if !tc.is_positive() {
                    ok = false;
                    break;
                }
                let ratio = tc / bc;
                min_ratio = Some(match min_ratio {
                    None => ratio,
                    Some(prev) => prev.min(ratio),
                });
            }
            if ok
                && let Some(t) = min_ratio
                && t.is_positive()
                && let Ok(rem) = target.sub(&bp.scale(&t), limits)
                && let Some(rem_nn) = b.prove_nonneg(&rem.to_expr())
            {
                let t_pos = b.push_step(L0Rule::ConstPos(t));
                let scaled = b.push_step(L0Rule::MulPos(t_pos, bs));
                let sum_s = b.push_step(L0Rule::AddNonNeg(scaled, rem_nn));
                let id = b.push_step(L0Rule::PolyIdentity {
                    target: target.to_expr(),
                    base: Some(sum_s),
                    ideal_terms: vec![],
                });
                register_pos(b, target.clone(), id);
                return Some(id);
            }
        }
        None
    };

    if nonneg_vars.len() == 3 {
        let (a_n, a_nn) = (nonneg_vars[0].0.clone(), nonneg_vars[0].1);
        let (b_n, b_nn) = (nonneg_vars[1].0.clone(), nonneg_vars[1].1);
        let (c_n, c_nn) = (nonneg_vars[2].0.clone(), nonneg_vars[2].1);
        let (va, vb, vc) = (Poly::var(&a_n), Poly::var(&b_n), Poly::var(&c_n));
        let sum_abc = va.add(&vb, limits).ok()?.add(&vc, limits).ok()?;
        let e2 = va
            .mul(&vb, limits)
            .ok()?
            .add(&vb.mul(&vc, limits).ok()?, limits)
            .ok()?
            .add(&vc.mul(&va, limits).ok()?, limits)
            .ok()?;

        // 1. From `ab + bc + ca > 0`: derive `a + b + c > 0` and `a + b, b + c, c + a > 0`.
        if let Some(&e2_pos) = builder.pos_steps.get(&e2) {
            if !builder.pos_steps.contains_key(&sum_abc)
                && let Ok(s2) = sum_abc.mul(&sum_abc, limits)
                && let Some(s2_pos) = try_pos_plus_nonneg(&mut builder, &s2)
            {
                let _ = derive_pos_from_sq(&mut builder, &sum_abc, s2_pos);
            }
            if let Some(&sum_pos) = builder.pos_steps.get(&sum_abc) {
                for (x, y) in [(&va, &vb), (&vb, &vc), (&vc, &va)] {
                    if let Ok(pair) = x.add(y, limits)
                        && !builder.pos_steps.contains_key(&pair)
                        && let Ok(prod) = pair.mul(&sum_abc, limits)
                        && let Some(prod_pos) = try_pos_plus_nonneg(&mut builder, &prod)
                    {
                        let p_pos = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_pos,
                            pos_factor_step: sum_pos,
                            quotient: pair.to_expr(),
                        });
                        register_pos(&mut builder, pair, p_pos);
                    }
                }
            }
            let _ = e2_pos;
        }

        // 2. From `a + b > 0, b + c > 0, c + a > 0`: derive `a + b + c > 0` and `ab + bc + ca > 0`.
        let p_ab = va.add(&vb, limits).ok()?;
        let p_bc = vb.add(&vc, limits).ok()?;
        let p_ca = vc.add(&va, limits).ok()?;
        if let (Some(&s_ab), Some(&s_bc), Some(&s_ca)) = (
            builder.pos_steps.get(&p_ab),
            builder.pos_steps.get(&p_bc),
            builder.pos_steps.get(&p_ca),
        ) {
            if !builder.pos_steps.contains_key(&sum_abc) {
                let ab_plus_c = builder.push_step(L0Rule::AddNonNeg(s_ab, c_nn));
                let s_abc = builder.push_step(L0Rule::PolyIdentity {
                    target: sum_abc.to_expr(),
                    base: Some(ab_plus_c),
                    ideal_terms: vec![],
                });
                register_pos(&mut builder, sum_abc.clone(), s_abc);
            }
            if !builder.pos_steps.contains_key(&e2)
                && let Some(&sum_pos) = builder.pos_steps.get(&sum_abc)
                && let Ok(prod) = sum_abc.mul(&e2, limits)
            {
                // `(a+b+c)*(ab+bc+ca) = (a+b)*(b+c)*(c+a) + a*b*c > 0`!
                let p1 = builder.push_step(L0Rule::MulPos(s_ab, s_bc));
                let p2 = builder.push_step(L0Rule::MulPos(p1, s_ca));
                let ab_nn = builder.push_step(L0Rule::MulNonNeg(a_nn, b_nn));
                let abc_nn = builder.push_step(L0Rule::MulNonNeg(ab_nn, c_nn));
                let rhs_pos = builder.push_step(L0Rule::AddNonNeg(p2, abc_nn));
                let prod_pos = builder.push_step(L0Rule::PolyIdentity {
                    target: prod.to_expr(),
                    base: Some(rhs_pos),
                    ideal_terms: vec![],
                });
                let e2_pos = builder.push_step(L0Rule::DivPosFactor {
                    product_step: prod_pos,
                    pos_factor_step: sum_pos,
                    quotient: e2.to_expr(),
                });
                register_pos(&mut builder, e2.clone(), e2_pos);
            }
        }

        // 3. From `a + b + c > 0`: derive `a^2 + b^2 + c^2 > 0`, `a^3 + b^3 + c^3 > 0`,
        //    and `a^3 + (b + c)^3 > 0` (and cyclic shifts).
        if let Some(&sum_pos) = builder.pos_steps.get(&sum_abc) {
            let sq_sum = va
                .pow(2, limits)
                .ok()?
                .add(&vb.pow(2, limits).ok()?, limits)
                .ok()?
                .add(&vc.pow(2, limits).ok()?, limits)
                .ok()?;
            if !builder.pos_steps.contains_key(&sq_sum) {
                // `3*(a^2 + b^2 + c^2) = (a + b + c)^2 + (a - b)^2 + (b - c)^2 + (c - a)^2 > 0`
                let s2 = builder.push_step(L0Rule::MulPos(sum_pos, sum_pos));
                let d1 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::Var(a_n.clone()),
                    Expr::Var(b_n.clone()),
                )));
                let d2 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::Var(b_n.clone()),
                    Expr::Var(c_n.clone()),
                )));
                let d3 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::Var(c_n.clone()),
                    Expr::Var(a_n.clone()),
                )));
                let t1 = builder.push_step(L0Rule::AddNonNeg(s2, d1));
                let t2 = builder.push_step(L0Rule::AddNonNeg(t1, d2));
                let t3 = builder.push_step(L0Rule::AddNonNeg(t2, d3));
                let three_sq = sq_sum.scale(&BigRational::from_integer(3.into()));
                let three_sq_pos = builder.push_step(L0Rule::PolyIdentity {
                    target: three_sq.to_expr(),
                    base: Some(t3),
                    ideal_terms: vec![],
                });
                let c3 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(3.into())));
                let sq_pos = builder.push_step(L0Rule::DivPosFactor {
                    product_step: three_sq_pos,
                    pos_factor_step: c3,
                    quotient: sq_sum.to_expr(),
                });
                register_pos(&mut builder, sq_sum.clone(), sq_pos);
            }
            if let Some(&sq_pos) = builder.pos_steps.get(&sq_sum) {
                let cube_sum = va
                    .pow(3, limits)
                    .ok()?
                    .add(&vb.pow(3, limits).ok()?, limits)
                    .ok()?
                    .add(&vc.pow(3, limits).ok()?, limits)
                    .ok()?;
                if !builder.pos_steps.contains_key(&cube_sum) {
                    // `3*(a^3+b^3+c^3) = (a+b+c)*(a^2+b^2+c^2) + (a+b)*(a-b)^2 + (b+c)*(b-c)^2 + (c+a)*(c-a)^2 > 0`
                    let base = builder.push_step(L0Rule::MulPos(sum_pos, sq_pos));
                    let mut acc = base;
                    for ((xn, x_nn), (yn, y_nn)) in [
                        ((&a_n, a_nn), (&b_n, b_nn)),
                        ((&b_n, b_nn), (&c_n, c_nn)),
                        ((&c_n, c_nn), (&a_n, a_nn)),
                    ] {
                        let xy_nn = builder.push_step(L0Rule::AddNonNeg(x_nn, y_nn));
                        let diff_sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                            Expr::Var(xn.clone()),
                            Expr::Var(yn.clone()),
                        )));
                        let term = builder.push_step(L0Rule::MulNonNeg(xy_nn, diff_sq));
                        acc = builder.push_step(L0Rule::AddNonNeg(acc, term));
                    }
                    let three_c = cube_sum.scale(&BigRational::from_integer(3.into()));
                    let three_c_pos = builder.push_step(L0Rule::PolyIdentity {
                        target: three_c.to_expr(),
                        base: Some(acc),
                        ideal_terms: vec![],
                    });
                    let c3 =
                        builder.push_step(L0Rule::ConstPos(BigRational::from_integer(3.into())));
                    let c_pos = builder.push_step(L0Rule::DivPosFactor {
                        product_step: three_c_pos,
                        pos_factor_step: c3,
                        quotient: cube_sum.to_expr(),
                    });
                    register_pos(&mut builder, cube_sum, c_pos);
                }
            }
            // `4*(x^3 + (y+z)^3) = (x+y+z)^3 + 3*(x+y+z)*(x - y - z)^2 > 0`!
            for ((xn, xp), (yn, yp), (zn, zp)) in [
                ((&a_n, &va), (&b_n, &vb), (&c_n, &vc)),
                ((&b_n, &vb), (&c_n, &vc), (&a_n, &va)),
                ((&c_n, &vc), (&a_n, &va), (&b_n, &vb)),
            ] {
                if let Ok(yz) = yp.add(zp, limits)
                    && let Ok(yz3) = yz.pow(3, limits)
                    && let Ok(x3) = xp.pow(3, limits)
                    && let Ok(target_c) = x3.add(&yz3, limits)
                    && !builder.pos_steps.contains_key(&target_c)
                {
                    let s2 = builder.push_step(L0Rule::MulPos(sum_pos, sum_pos));
                    let s3 = builder.push_step(L0Rule::MulPos(s2, sum_pos));
                    let d_sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                        Expr::Var(xn.clone()),
                        Expr::mk_add(Expr::Var(yn.clone()), Expr::Var(zn.clone())),
                    )));
                    let c3 =
                        builder.push_step(L0Rule::ConstPos(BigRational::from_integer(3.into())));
                    let s_d = builder.push_step(L0Rule::MulNonNeg(sum_pos, d_sq));
                    let t_d = builder.push_step(L0Rule::MulNonNeg(c3, s_d));
                    let sum4 = builder.push_step(L0Rule::AddNonNeg(s3, t_d));
                    let four_t = target_c.scale(&BigRational::from_integer(4.into()));
                    let four_pos = builder.push_step(L0Rule::PolyIdentity {
                        target: four_t.to_expr(),
                        base: Some(sum4),
                        ideal_terms: vec![],
                    });
                    let c4 =
                        builder.push_step(L0Rule::ConstPos(BigRational::from_integer(4.into())));
                    let tc_pos = builder.push_step(L0Rule::DivPosFactor {
                        product_step: four_pos,
                        pos_factor_step: c4,
                        quotient: target_c.to_expr(),
                    });
                    register_pos(&mut builder, target_c, tc_pos);
                }
            }
        }

        // 4. From `x + y > 0`: derive `x^2 + y^2 > 0` (`2*(x^2+y^2) = (x+y)^2 + (x-y)^2 > 0`).
        for ((xn, xp), (yn, yp)) in [
            ((&a_n, &va), (&b_n, &vb)),
            ((&b_n, &vb), (&c_n, &vc)),
            ((&c_n, &vc), (&a_n, &va)),
        ] {
            if let Ok(pair) = xp.add(yp, limits)
                && let Some(&pair_pos) = builder.pos_steps.get(&pair)
                && let Ok(sq_pair) = xp
                    .pow(2, limits)
                    .and_then(|x2| yp.pow(2, limits).and_then(|y2| x2.add(&y2, limits)))
                && !builder.pos_steps.contains_key(&sq_pair)
            {
                let p2 = builder.push_step(L0Rule::MulPos(pair_pos, pair_pos));
                let diff2 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::Var(xn.clone()),
                    Expr::Var(yn.clone()),
                )));
                let sum2 = builder.push_step(L0Rule::AddNonNeg(p2, diff2));
                let two_sq = sq_pair.scale(&BigRational::from_integer(2.into()));
                let two_pos = builder.push_step(L0Rule::PolyIdentity {
                    target: two_sq.to_expr(),
                    base: Some(sum2),
                    ideal_terms: vec![],
                });
                let c2 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
                let sq_pos = builder.push_step(L0Rule::DivPosFactor {
                    product_step: two_pos,
                    pos_factor_step: c2,
                    quotient: sq_pair.to_expr(),
                });
                register_pos(&mut builder, sq_pair, sq_pos);
            }
        }

        // 5. From `x + y > 0, x + z > 0` and `x^2 + y^2 + z^2 > 0`:
        //    derive `x^2 + y*z > 0` via the exact pure-L0 4-term SOS identity:
        //    `4*(x^2 + y*z)*(x^2 + y^2 + z^2) = (x+y)^2*(x+z)^2 + x^4 + x^2*y^2 + x^2*z^2
        //       + x^2*(x-y)^2 + x^2*(x-z)^2 + y^2*(x-z)^2 + z^2*(x-y)^2 + 4*y*z*(y-z)^2 + 5*y^2*z^2 > 0`!
        let sq_sum = va
            .pow(2, limits)
            .ok()?
            .add(&vb.pow(2, limits).ok()?, limits)
            .ok()?
            .add(&vc.pow(2, limits).ok()?, limits)
            .ok()?;
        if let Some(&sq_sum_pos) = builder.pos_steps.get(&sq_sum) {
            for ((xn, xp), (yn, yp, y_nn), (zn, zp, z_nn)) in [
                ((&a_n, &va), (&b_n, &vb, b_nn), (&c_n, &vc, c_nn)),
                ((&b_n, &vb), (&c_n, &vc, c_nn), (&a_n, &va, a_nn)),
                ((&c_n, &vc), (&a_n, &va, a_nn), (&b_n, &vb, b_nn)),
            ] {
                if let (Ok(xy), Ok(xz), Ok(x2_yz)) = (
                    xp.add(yp, limits),
                    xp.add(zp, limits),
                    xp.pow(2, limits)
                        .and_then(|x2| yp.mul(zp, limits).and_then(|yz| x2.add(&yz, limits))),
                ) && !builder.pos_steps.contains_key(&x2_yz)
                    && let (Some(&xy_pos), Some(&xz_pos)) =
                        (builder.pos_steps.get(&xy), builder.pos_steps.get(&xz))
                {
                    let xy2 = builder.push_step(L0Rule::MulPos(xy_pos, xy_pos));
                    let xz2 = builder.push_step(L0Rule::MulPos(xz_pos, xz_pos));
                    let mut acc = builder.push_step(L0Rule::MulPos(xy2, xz2));
                    let sq_x = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(xn.clone())));
                    let sq_y = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(yn.clone())));
                    let sq_z = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(zn.clone())));
                    let x4 = builder.push_step(L0Rule::MulNonNeg(sq_x, sq_x));
                    let x2y2 = builder.push_step(L0Rule::MulNonNeg(sq_x, sq_y));
                    let x2z2 = builder.push_step(L0Rule::MulNonNeg(sq_x, sq_z));
                    let d_xy = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                        Expr::Var(xn.clone()),
                        Expr::Var(yn.clone()),
                    )));
                    let d_xz = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                        Expr::Var(xn.clone()),
                        Expr::Var(zn.clone()),
                    )));
                    let d_yz = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                        Expr::Var(yn.clone()),
                        Expr::Var(zn.clone()),
                    )));
                    let t1 = builder.push_step(L0Rule::MulNonNeg(sq_x, d_xy));
                    let t2 = builder.push_step(L0Rule::MulNonNeg(sq_x, d_xz));
                    let t3 = builder.push_step(L0Rule::MulNonNeg(sq_y, d_xz));
                    let t4 = builder.push_step(L0Rule::MulNonNeg(sq_z, d_xy));
                    let yz_nn = builder.push_step(L0Rule::MulNonNeg(y_nn, z_nn));
                    let yz_dyz = builder.push_step(L0Rule::MulNonNeg(yz_nn, d_yz));
                    let c4 =
                        builder.push_step(L0Rule::ConstPos(BigRational::from_integer(4.into())));
                    let t5 = builder.push_step(L0Rule::MulNonNeg(c4, yz_dyz));
                    let y2z2 = builder.push_step(L0Rule::MulNonNeg(sq_y, sq_z));
                    let c5 =
                        builder.push_step(L0Rule::ConstPos(BigRational::from_integer(5.into())));
                    let t6 = builder.push_step(L0Rule::MulNonNeg(c5, y2z2));
                    for extra in [x4, x2y2, x2z2, t1, t2, t3, t4, t5, t6] {
                        acc = builder.push_step(L0Rule::AddNonNeg(acc, extra));
                    }
                    if let Ok(lhs_p) = x2_yz
                        .mul(&sq_sum, limits)
                        .map(|p| p.scale(&BigRational::from_integer(4.into())))
                    {
                        let prod_pos = builder.push_step(L0Rule::PolyIdentity {
                            target: lhs_p.to_expr(),
                            base: Some(acc),
                            ideal_terms: vec![],
                        });
                        let den_pos = builder.push_step(L0Rule::MulPos(c4, sq_sum_pos));
                        let res_pos = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_pos,
                            pos_factor_step: den_pos,
                            quotient: x2_yz.to_expr(),
                        });
                        register_pos(&mut builder, x2_yz, res_pos);
                    }
                }
            }
        }
    }

    // 6. Check if `gp` itself is now provable as `t * base + nonneg` or structurally `> 0`
    //    (handles `2*a^2 + b*c`, `2*a^2 + a*b + b*c`, `(a^2 + b*c)*(b + c)^2`, etc.)!
    if let Some(s) = try_pos_plus_nonneg(&mut builder, gp) {
        let cert = builder.finish(s);
        if verify_proof(prob, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Guard all syntactic denominators in `e` — including nested rational denominators like
/// `1/a + 1/b`, `1 + x + 1/y`, `((a+b+c)/2)^2 + a*b*c/((a+b+c)/2)`, `1/a^2 + 1/b^2 + 1/c^2`,
/// and `3 + (a+b)/c + (a+c)/b` — by guarding inner denominators first and then proving strict
/// signs for both numerator `dn` and denominator `dd` of each outer rational denominator `d = dn/dd`.
pub(crate) fn guard_all_denominators_nested<F>(
    builder: &mut proof::CertBuilder,
    parent: &Problem,
    e: &Expr,
    helper: &mut F,
    limits: PolyLimits,
) -> bool
where
    F: FnMut(&proof::DomainObligation) -> Option<ProofCert>,
{
    if builder.guard_all_denominators_with(parent, e, helper) {
        return true;
    }
    let mut denoms = e.denominators();
    denoms.sort_by_key(|d| d.to_string().len());
    denoms.dedup();
    for d in denoms {
        if builder.guard_denominator(&d).is_some() {
            continue;
        }
        if d.denominators().is_empty() {
            let step = builder
                .resolve_sign_with(parent, &d, proof::Sign::Positive, helper)
                .or_else(|| builder.resolve_sign_with(parent, &d, proof::Sign::Negative, helper))
                .or_else(|| builder.resolve_sign_with(parent, &d, proof::Sign::Nonzero, helper));
            let Some(step) = step else {
                return false;
            };
            if !builder.denom_guards.iter().any(|(ex, _)| ex == &d) {
                builder.denom_guards.push((d, step));
            }
            continue;
        }
        if d.has_radicals() || d.has_abs() {
            return false;
        }
        if !guard_all_denominators_nested(builder, parent, &d, helper, limits) {
            return false;
        }
        let Ok((dn, dd)) = Poly::rational_from_expr(&d, limits) else {
            return false;
        };
        if dd != Poly::one() {
            let dd_expr = dd.to_expr();
            if builder.guard_denominator(&dd_expr).is_none() {
                let dd_step = builder
                    .resolve_sign_with(parent, &dd_expr, proof::Sign::Positive, helper)
                    .or_else(|| {
                        builder.resolve_sign_with(parent, &dd_expr, proof::Sign::Negative, helper)
                    });
                let Some(dd_step) = dd_step else {
                    return false;
                };
                if !builder.denom_guards.iter().any(|(ex, _)| ex == &dd_expr) {
                    builder.denom_guards.push((dd_expr, dd_step));
                }
            }
        }
        let dn_expr = dn.to_expr();
        let dn_step = builder
            .resolve_sign_with(parent, &dn_expr, proof::Sign::Positive, helper)
            .or_else(|| builder.resolve_sign_with(parent, &dn_expr, proof::Sign::Negative, helper));
        let Some(dn_step) = dn_step else {
            return false;
        };
        if !builder.denom_guards.iter().any(|(ex, _)| ex == &d) {
            builder.denom_guards.push((d, dn_step));
        }
    }
    true
}

/// Depth-1 bounded helper for `proof::DomainObligation` escalation.
/// Disables homogenization, case splitting, and nested escalation.
pub(crate) fn prove_domain_obligation(
    obligation: &proof::DomainObligation,
    budget: &mut usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    let prob = &obligation.problem;
    if !matches!(prob.goal.op, RelOp::Gt | RelOp::Ge) || prob.goal.rhs != Expr::int(0) {
        return None;
    }
    // Support rational domain obligations like `1/a + 1/b > 0` or `1 + x + 1/y > 0`
    // (occurring as inner denominators of nested fractions `1/(1/a + 1/b)`).
    if !prob.goal.lhs.denominators().is_empty() && !prob.goal.lhs.has_radicals() {
        let (gn, gd) = Poly::rational_from_expr(&prob.goal.lhs, limits).ok()?;
        let mut rb = proof::CertBuilder::new(limits);
        rb.seed_assumptions(prob);
        if rb.guard_all_denominators(&prob.goal.lhs) && rb.prove_pos(&gd.to_expr()).is_some() {
            let gn_step = if prob.goal.op == RelOp::Gt {
                rb.prove_pos(&gn.to_expr())
            } else {
                rb.prove_nonneg(&gn.to_expr())
            };
            if let Some(s) = gn_step {
                let cert = rb.finish(s);
                if verify_proof(prob, &cert, limits).is_ok() {
                    return Some(cert);
                }
            }
        }
        return None;
    }
    let gp = Poly::from_expr(&prob.goal.lhs, limits).ok()?;
    if gp.degree() <= 1
        && prob.variables.len() <= 14
        && let Some(cert) = prove_linear_farkas_l0(prob, &gp, limits)
    {
        return Some(cert);
    }
    if prob.variables.len() > 4 {
        return None;
    }
    if gp.degree() > 6 || gp.num_terms() > 64 {
        return None;
    }
    if prob.goal.op == RelOp::Gt
        && let Some(cert) = prove_orthant_domain_pos_l0(prob, &gp, limits)
            .or_else(|| prove_orthant_dominated_pos_l0(prob, &gp, limits))
    {
        return Some(cert);
    }
    if gp.degree() > 4 {
        return None;
    }
    prove_inequality_sos_inner(prob, 1, 4, 4, limits, false, false)
}

/// Pure-L0 Positive-Orthant Dominance Positivity Prover for `DomainObligation` (`Q > 0`):
/// On `v_i >= 0` with a strictly positive polynomial assumption `H > 0` (e.g., `ab+bc+ca > 0`,
/// `a^2*b+b^2*c+c^2*a > 0`, `b+c+d > 0`), proves `Q > 0` for any nonnegative-coefficient
/// polynomial `Q` (`deg Q <= 3`) by either:
/// 1. `k * Q >= H^2 > 0` via Cauchy-Schwarz (`n * sum x_i^2 - (sum x_i)^2 = sum_{i<j}(x_i-x_j)^2 >= 0`), or
/// 2. `c * Q * M >= H^p > 0` (`p in {1, 2}`) with a nonnegative-coefficient multiplier `M > 0`
///    (from `sum x_i`, `sum x_i^2 + sum_{i<j} x_i*x_j`, etc.) followed by `DivPosFactor`!
fn prove_orthant_dominated_pos_l0(
    prob: &Problem,
    gp: &Poly,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if gp.is_zero()
        || gp.degree() == 0
        || gp.degree() > 3
        || !gp.terms().values().all(|c| c.is_positive())
    {
        return None;
    }
    let mut b = proof::CertBuilder::new(limits);
    b.seed_assumptions(prob);
    let mut nonneg_vars: Vec<(String, usize)> = Vec::new();
    for v in &prob.variables {
        let s = b.prove_nonneg(&Expr::Var(v.clone()))?;
        nonneg_vars.push((v.clone(), s));
    }

    // Collect strictly positive polynomial assumptions `H > 0` (`deg H in 1..=3`, all positive coeffs).
    let mut strict_assumps: Vec<(usize, Poly)> = Vec::new();
    for (idx, a) in prob.assumptions.iter().enumerate() {
        if !matches!(a.op, RelOp::Gt | RelOp::Lt)
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
            || !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
        {
            continue;
        }
        let (Ok(pl), Ok(pr)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        let Ok(hp) = (if a.op == RelOp::Gt {
            pl.sub(&pr, limits)
        } else {
            pr.sub(&pl, limits)
        }) else {
            continue;
        };
        if (1..=3).contains(&hp.degree()) && hp.terms().values().all(|c| c.is_positive()) {
            strict_assumps.push((idx, hp));
        }
    }
    if strict_assumps.is_empty() {
        return None;
    }

    // Helper: certify a polynomial `p` with all positive coefficients on `v_i >= 0` is `>= 0`.
    let emit_nonneg_orthant_poly = |b: &mut proof::CertBuilder, p: &Poly| -> Option<usize> {
        if p.is_zero() {
            return Some(b.push_step(L0Rule::SquareNonNeg(Expr::int(0))));
        }
        let mut acc: Option<usize> = None;
        for (m, c) in p.terms() {
            if !c.is_positive() {
                return None;
            }
            let mut ts = b.push_step(L0Rule::ConstPos(c.clone()));
            for (v, &e) in m.powers() {
                let &vs = &nonneg_vars.iter().find(|(vn, _)| vn == v)?.1;
                for _ in 0..e {
                    ts = b.push_step(L0Rule::MulNonNeg(ts, vs));
                }
            }
            acc = Some(match acc {
                None => ts,
                Some(prev) => b.push_step(L0Rule::AddNonNeg(prev, ts)),
            });
        }
        acc
    };

    // Helper: find `c > 0` such that `c * lhs - rhs` has all nonnegative coefficients.
    let find_dom_scale = |lhs: &Poly, rhs: &Poly| -> Option<BigRational> {
        let mut scale = BigRational::zero();
        for (m, rc) in rhs.terms() {
            if !rc.is_positive() {
                continue;
            }
            let lc = lhs.terms().get(m)?;
            if !lc.is_positive() {
                return None;
            }
            let ratio = rc / lc;
            if ratio > scale {
                scale = ratio;
            }
        }
        if scale.is_positive() {
            Some(scale)
        } else {
            None
        }
    };

    // 1. Direct dominance: `c * Q - H >= 0` => `Q > 0`.
    for &(h_idx, ref hp) in &strict_assumps {
        if let Some(c) = find_dom_scale(gp, hp) {
            let rem = gp.scale(&c).sub(hp, limits).ok()?;
            let h_s = b.push_step(L0Rule::Assume(h_idx));
            let rem_s = emit_nonneg_orthant_poly(&mut b, &rem)?;
            let sum_s = b.push_step(L0Rule::AddNonNeg(h_s, rem_s));
            let c_pos = b.push_step(L0Rule::ConstPos(c.clone()));
            let scaled = b.push_step(L0Rule::PolyIdentity {
                target: gp.scale(&c).to_expr(),
                base: Some(sum_s),
                ideal_terms: vec![],
            });
            let concl = b.push_step(L0Rule::DivPosFactor {
                product_step: scaled,
                pos_factor_step: c_pos,
                quotient: gp.to_expr(),
            });
            let cert = b.finish(concl);
            if verify_proof(prob, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }

    // 2. Cauchy-Schwarz `k * Q >= H^2 > 0` for linear `H = sum c_i x_i > 0` and quadratic `Q`
    //    (e.g. `b + c + d > 0 |- b^2 + c^2 + d^2 > 0`).
    if gp.degree() == 2 {
        for &(h_idx, ref hp) in &strict_assumps {
            if hp.degree() != 1 {
                continue;
            }
            let h_vars: Vec<(String, BigRational)> = hp
                .terms()
                .iter()
                .filter_map(|(m, c)| {
                    if m.degree() == 1 {
                        let (v, _) = m.powers().iter().next()?;
                        Some((v.clone(), c.clone()))
                    } else {
                        None
                    }
                })
                .collect();
            let k = h_vars.len();
            if k < 2 {
                continue;
            }
            // Build `sum_sq = sum_i (c_i * x_i)^2` and verify `k * sum_sq - H^2 = sum_{i<j} (c_i*x_i - c_j*x_j)^2`.
            let mut sum_sq = Poly::zero();
            for (v, c) in &h_vars {
                let term = Poly::var(v).scale(c).pow(2, limits).ok()?;
                sum_sq = sum_sq.add(&term, limits).ok()?;
            }
            if let Some(scale) = find_dom_scale(gp, &sum_sq) {
                let k_rat = BigRational::from_integer((k as i64).into());
                let total_scale = &k_rat * &scale;
                let h_s = b.push_step(L0Rule::Assume(h_idx));
                let h2_s = b.push_step(L0Rule::MulPos(h_s, h_s));
                let mut acc = h2_s;
                for i in 0..k {
                    for j in (i + 1)..k {
                        let diff = Poly::var(&h_vars[i].0)
                            .scale(&h_vars[i].1)
                            .sub(&Poly::var(&h_vars[j].0).scale(&h_vars[j].1), limits)
                            .ok()?;
                        let sq = b.push_step(L0Rule::SquareNonNeg(diff.to_expr()));
                        acc = b.push_step(L0Rule::AddNonNeg(acc, sq));
                    }
                }
                let rem = gp.scale(&scale).sub(&sum_sq, limits).ok()?;
                let rem_s = emit_nonneg_orthant_poly(&mut b, &rem)?;
                let k_pos = b.push_step(L0Rule::ConstPos(k_rat));
                let k_rem = b.push_step(L0Rule::MulNonNeg(k_pos, rem_s));
                let comb = b.push_step(L0Rule::AddNonNeg(acc, k_rem));
                let scaled = b.push_step(L0Rule::PolyIdentity {
                    target: gp.scale(&total_scale).to_expr(),
                    base: Some(comb),
                    ideal_terms: vec![],
                });
                let ts_pos = b.push_step(L0Rule::ConstPos(total_scale));
                let concl = b.push_step(L0Rule::DivPosFactor {
                    product_step: scaled,
                    pos_factor_step: ts_pos,
                    quotient: gp.to_expr(),
                });
                let cert = b.finish(concl);
                if verify_proof(prob, &cert, limits).is_ok() {
                    return Some(cert);
                }
            }
        }
    }

    // 3. Multiplier dominance: `c * Q * M >= H^p > 0` (`p in {1, 2}`), where `M > 0` is built from
    //    `S = sum_{v in vars} v > 0` (certified from `(S)^d >= c_s * H > 0` via `NonNegSquareDiff`).
    let mut sum_v = Poly::zero();
    for (v, _) in &nonneg_vars {
        sum_v = sum_v.add(&Poly::var(v), limits).ok()?;
    }
    let sum_v2 = sum_v.pow(2, limits).ok()?;
    for &(h_idx, ref hp) in &strict_assumps {
        let d = hp.degree();
        if !(2..=3).contains(&d) {
            continue;
        }
        let s_pow = sum_v.pow(d, limits).ok()?;
        let Some(c_s) = find_dom_scale(&s_pow, hp) else {
            continue;
        };
        // Candidate positive multipliers `M` of degree 1 (`sum_v`) or 2 (`sum_v^2`).
        let mult_cands: [(Poly, u32); 2] = [(sum_v.clone(), 1), (sum_v2.clone(), 2)];
        for (m_poly, m_deg) in &mult_cands {
            let Ok(qm) = gp.mul(m_poly, limits) else {
                continue;
            };
            for p_exp in [1u32, 2u32] {
                if qm.degree() < p_exp * d {
                    continue;
                }
                let Ok(h_pow) = hp.pow(p_exp, limits) else {
                    continue;
                };
                let Some(c_dom) = find_dom_scale(&qm, &h_pow) else {
                    continue;
                };
                let Ok(rem) = qm.scale(&c_dom).sub(&h_pow, limits) else {
                    continue;
                };
                // Build certificate: first prove `sum_v > 0` via `NonNegSquareDiff` on `sum_v^d >= H/c_s > 0`!
                let mut lb = proof::CertBuilder::new(limits);
                lb.seed_assumptions(prob);
                let mut lv_nn = Vec::with_capacity(prob.variables.len());
                let mut lv_ok = true;
                for v in &prob.variables {
                    if let Some(s) = lb.prove_nonneg(&Expr::Var(v.clone())) {
                        lv_nn.push((v.clone(), s));
                    } else {
                        lv_ok = false;
                        break;
                    }
                }
                if !lv_ok {
                    continue;
                }
                let mut s_nn = lv_nn[0].1;
                for &(_, vs) in &lv_nn[1..] {
                    s_nn = lb.push_step(L0Rule::AddNonNeg(s_nn, vs));
                }
                let s_nn = lb.push_step(L0Rule::PolyIdentity {
                    target: sum_v.to_expr(),
                    base: Some(s_nn),
                    ideal_terms: vec![],
                });
                let zero_nn = lb.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
                let h_s = lb.push_step(L0Rule::Assume(h_idx));
                let Ok(s_rem) = s_pow.scale(&c_s).sub(hp, limits) else {
                    continue;
                };
                let emit_nn = |lb: &mut proof::CertBuilder, p: &Poly| -> Option<usize> {
                    if p.is_zero() {
                        return Some(lb.push_step(L0Rule::SquareNonNeg(Expr::int(0))));
                    }
                    let mut acc: Option<usize> = None;
                    for (m, c) in p.terms() {
                        if !c.is_positive() {
                            return None;
                        }
                        let mut ts = lb.push_step(L0Rule::ConstPos(c.clone()));
                        for (v, &e) in m.powers() {
                            let vs = lv_nn.iter().find(|(vn, _)| vn == v)?.1;
                            for _ in 0..e {
                                ts = lb.push_step(L0Rule::MulNonNeg(ts, vs));
                            }
                        }
                        acc = Some(match acc {
                            None => ts,
                            Some(prev) => lb.push_step(L0Rule::AddNonNeg(prev, ts)),
                        });
                    }
                    acc
                };
                let Some(s_rem_s) = emit_nn(&mut lb, &s_rem) else {
                    continue;
                };
                let sp_scaled = lb.push_step(L0Rule::AddNonNeg(h_s, s_rem_s));
                let sp_aligned = lb.push_step(L0Rule::PolyIdentity {
                    target: s_pow.scale(&c_s).to_expr(),
                    base: Some(sp_scaled),
                    ideal_terms: vec![],
                });
                let cs_pos = lb.push_step(L0Rule::ConstPos(c_s.clone()));
                let sp_pos = lb.push_step(L0Rule::DivPosFactor {
                    product_step: sp_aligned,
                    pos_factor_step: cs_pos,
                    quotient: s_pow.to_expr(),
                });
                // `sum_v^d - 0^d > 0` (`d in {2, 3}`) => `sum_v > 0`!
                let s_pos = lb.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: s_nn,
                    rhs_nonneg: zero_nn,
                    sq_diff: sp_pos,
                });
                let m_pos = if *m_deg == 1 {
                    s_pos
                } else {
                    let s2 = lb.push_step(L0Rule::MulPos(s_pos, s_pos));
                    lb.push_step(L0Rule::PolyIdentity {
                        target: m_poly.to_expr(),
                        base: Some(s2),
                        ideal_terms: vec![],
                    })
                };
                let hp_pos = if p_exp == 1 {
                    h_s
                } else {
                    lb.push_step(L0Rule::MulPos(h_s, h_s))
                };
                let Some(rem_s) = emit_nn(&mut lb, &rem) else {
                    continue;
                };
                let comb = lb.push_step(L0Rule::AddNonNeg(hp_pos, rem_s));
                let scaled_qm = lb.push_step(L0Rule::PolyIdentity {
                    target: qm.scale(&c_dom).to_expr(),
                    base: Some(comb),
                    ideal_terms: vec![],
                });
                let cdom_pos = lb.push_step(L0Rule::ConstPos(c_dom));
                let c_m_pos = lb.push_step(L0Rule::MulPos(cdom_pos, m_pos));
                let concl = lb.push_step(L0Rule::DivPosFactor {
                    product_step: scaled_qm,
                    pos_factor_step: c_m_pos,
                    quotient: gp.to_expr(),
                });
                let cert = lb.finish(concl);
                if verify_proof(prob, &cert, limits).is_ok() {
                    return Some(cert);
                }
            }
        }
    }
    None
}

fn prove_inequality_sos_inner(
    problem: &Problem,
    max_mult_deg: u32,
    max_sos_deg: u32,
    max_sos_vars: usize,
    limits: PolyLimits,
    allow_homog: bool,
    allow_escalation: bool,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let _sos_guard =
        crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(2200));
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    let mut guard_budget = if allow_escalation { 8usize } else { 0usize };
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut guard_budget, limits)
    };
    let (mut builder, lifted_lhs, lifted_rhs) =
        proof::lift_roots_with(problem, limits, true, &mut guard_helper)?;
    let lifted_any_radical = !builder.radical_lifts.is_empty();
    let mut all_vars = problem.variables.clone();
    all_vars.extend(builder.radical_lifts.iter().map(|r| r.var.clone()));

    if all_vars.len() > max_sos_vars {
        crate::diagnostics::record(|e| e.size_limit += 1);
        return None;
    }
    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }

    // Guard all syntactic denominators strictly (`Q > 0` or `Q < 0`), including nested rational
    // denominators (`1/(1/a + 1/b)`, `1/(1 + x + 1/y)`), escalating polynomial denominators to
    // depth-1 bounded SOS when structural/linear rules cannot establish `Q != 0`.
    if !guard_all_denominators_nested(
        &mut builder,
        problem,
        &lifted_lhs,
        &mut guard_helper,
        limits,
    ) || !guard_all_denominators_nested(
        &mut builder,
        problem,
        &lifted_rhs,
        &mut guard_helper,
        limits,
    ) {
        crate::diagnostics::record(|e| e.missing_guard += 1);
        return None;
    }

    let (n1, d1) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (n2, d2) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    // Flip target only when the denominator product is proved negative; expanded products of
    // individually-positive syntactic denominators stay positive and are re-verified by `verify`.
    let negative_denom = builder.negative_product(&d1, &d2).unwrap_or(false);
    let lhs_cleared = n1.mul(&d2, limits).ok()?;
    let rhs_cleared = n2.mul(&d1, limits).ok()?;
    let raw_diff = lhs_cleared.sub(&rhs_cleared, limits).ok()?;
    let target_poly = if matches!(problem.goal.op, RelOp::Le | RelOp::Lt) ^ negative_denom {
        raw_diff.neg()
    } else {
        raw_diff
    };

    if target_poly.is_zero() && matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        let zero_step = builder.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
        let cert = builder.finish(zero_step);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    if target_poly.degree() <= 1
        && let Some(farkas_s) = try_prove_linear_farkas_in_builder(
            &mut builder,
            &target_poly,
            matches!(problem.goal.op, RelOp::Gt | RelOp::Lt),
            limits,
        )
    {
        let cert = builder.finish(farkas_s);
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
        && problem.variables.len() <= 4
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
        // homogeneous real polynomials (`n <= 4`, e.g., Motzkin, Robinson, Choi–Lam!).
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

    // --- UPGRADE -2: Exact Factor-Multiset LCM Denominator Stripping ---
    // Strip redundant polynomial denominator factors introduced by naive binary `rational_from_expr`
    // clearing (e.g. `(a+b)*(b+c)*(c+a)` repeated twice in cyclic rational sums), cutting total
    // degree before SOS and multiplying back via `MulNonNeg` / `MulPos` + `PolyIdentity`.
    let raw_goal_target_poly = target_poly.clone();
    let (target_poly, lcm_stripped_pos) = strip_lcm_excess_factor(
        &mut builder,
        &lifted_lhs,
        &lifted_rhs,
        &d1,
        &d2,
        &target_poly,
        limits,
    );

    // --- UPGRADE -1: Exact Positive Monomial GCD Stripping ---
    // If every term of `target_poly` is divisible by `v_i^{e_i}` where `v_i > 0` is proved,
    // strip `M_gcd = prod v_i^{e_i} > 0` to cut polynomial degree (often by -3 to -6!) before SOS,
    // then multiply back via `MulNonNeg` / `MulPos` + `PolyIdentity`.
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
    let stripped_monom_pos = match (lcm_stripped_pos, stripped_monom_pos) {
        (Some(a), Some(b)) => Some(builder.push_step(L0Rule::MulPos(a, b))),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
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
        } else if problem.assumptions.is_empty()
            && !lifted_any_radical
            && !problem.variables.is_empty()
            && problem.variables.len() <= 4
            && target_poly.is_homogeneous().is_none()
            && matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
        {
            // Inhomogeneous Artin SOS multipliers `(1 + sum x_i^2)^k` (`k in {1, 2}`),
            // strictly positive unconditionally (`ConstPos(1) + sum SquareNonNeg(x_i)`),
            // cancelled via pure-L0 `DivPosFactor`.
            let mut artin_poly = Poly::one();
            let mut artin_step = builder.push_step(L0Rule::ConstPos(BigRational::one()));
            let mut artin_ok = true;
            for v in &problem.variables {
                if let Ok(v2) = Poly::var(v).pow(2, limits)
                    && let Ok(next) = artin_poly.add(&v2, limits)
                {
                    let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone())));
                    artin_poly = next;
                    artin_step = builder.push_step(L0Rule::AddNonNeg(artin_step, sq));
                } else {
                    artin_ok = false;
                    break;
                }
            }
            if artin_ok {
                multipliers.push((artin_poly.clone(), Some(artin_step)));
                if max_mult_deg >= 2
                    && ((all_vars.len() <= 3 && target_poly.degree() <= 6)
                        || target_poly.degree() <= 4)
                    && let Ok(artin2) = artin_poly.mul(&artin_poly, limits)
                {
                    let artin2_step = builder.push_step(L0Rule::MulPos(artin_step, artin_step));
                    multipliers.push((artin2, Some(artin2_step)));
                }
            }
        } else if !lifted_any_radical
            && !problem.variables.is_empty()
            && problem.variables.len() <= 3
            && target_poly.is_homogeneous().is_none()
            && matches!(problem.goal.op, RelOp::Ge | RelOp::Le)
        {
            // For non-strict orthant inhomogeneous polynomials (e.g. after even-power halving
            // or odd-orthant CaseSplit), `1 + sum v_i > 0` and `1 + sum v_i^2 > 0` are
            // unconditionally strictly positive and cancel via pure-L0 `DivPosFactor`.
            let nonneg_vars: Vec<(String, usize)> = problem
                .variables
                .iter()
                .filter_map(|v| {
                    let p = Poly::var(v);
                    builder.nonneg_steps.get(&p).map(|&s| (v.clone(), s))
                })
                .collect();
            if nonneg_vars.len() == problem.variables.len() {
                let mut lin_p = Poly::one();
                let mut lin_s = builder.push_step(L0Rule::ConstPos(BigRational::one()));
                let mut lin_ok = true;
                for (v, vs) in &nonneg_vars {
                    if let Ok(next) = lin_p.add(&Poly::var(v), limits) {
                        lin_p = next;
                        lin_s = builder.push_step(L0Rule::AddNonNeg(lin_s, *vs));
                    } else {
                        lin_ok = false;
                        break;
                    }
                }
                if lin_ok {
                    multipliers.push((lin_p, Some(lin_s)));
                }
                let mut sq_p = Poly::one();
                let mut sq_s = builder.push_step(L0Rule::ConstPos(BigRational::one()));
                let mut sq_ok = true;
                for (v, _) in &nonneg_vars {
                    if let Ok(v2) = Poly::var(v).pow(2, limits)
                        && let Ok(next) = sq_p.add(&v2, limits)
                    {
                        let vsq = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone())));
                        sq_p = next;
                        sq_s = builder.push_step(L0Rule::AddNonNeg(sq_s, vsq));
                    } else {
                        sq_ok = false;
                        break;
                    }
                }
                if sq_ok {
                    multipliers.push((sq_p, Some(sq_s)));
                }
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

    let eff_max_sos_deg = if all_vars.len() <= 2 {
        max_sos_deg.max(12)
    } else {
        max_sos_deg
    };
    let strict_max_deg = if all_vars.len() <= 2 {
        eff_max_sos_deg.max(12)
    } else if all_vars.len() == 3
        && eq_constraints.is_empty()
        && (target_poly.is_homogeneous().is_some() || problem.assumptions.is_empty())
    {
        eff_max_sos_deg.max(10)
    } else if all_vars.len() == 4
        && eq_constraints.is_empty()
        && target_poly.is_homogeneous().is_some()
    {
        eff_max_sos_deg.max(8)
    } else {
        eff_max_sos_deg
    };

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
            && deg <= strict_max_deg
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
            if crate::search::deadline_exceeded() {
                return None;
            }
            for eps_den in [10i64, 100, 1000] {
                if crate::search::deadline_exceeded() {
                    return None;
                }
                let eps = BigRational::new(BigInt::from(1), BigInt::from(eps_den));
                let eps_m = m_poly.scale(&eps);
                let Ok(shifted) = target_poly.sub(&eps_m, limits) else {
                    continue;
                };
                let deg = shifted.degree().max(min_eq_deg);
                if deg > strict_max_deg {
                    continue;
                }
                let base_strict: BTreeSet<usize> = builder.pos_steps.values().copied().collect();
                let (mut weights, local_steps, strict_steps) = build_weight_blocks(
                    &shifted,
                    deg,
                    &all_vars,
                    &base_nonneg,
                    &base_strict,
                    builder.steps.len(),
                    limits,
                );
                if eq_constraints.is_empty() {
                    prune_monomial_weights_newton(&shifted, &all_vars, &mut weights);
                }
                if weights.is_empty() {
                    continue;
                }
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

    for (mult_poly, mult_step) in multipliers {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let boosted = target_poly.mul(&mult_poly, limits).ok()?;
        let base_deg = boosted.degree();
        // For 3-variable homogeneous polynomials with no equality constraints, Clarabel solves up to deg 12 cleanly;
        // for unconstrained (0-assumption) 3-var polynomials allow up to deg 10, and for 4-var homogeneous
        // polynomials allow up to deg 8.
        let local_max_deg = if all_vars.len() == 3
            && eq_constraints.is_empty()
            && boosted.is_homogeneous().is_some()
        {
            eff_max_sos_deg.max(12)
        } else if all_vars.len() == 3 && problem.assumptions.is_empty() && eq_constraints.is_empty()
        {
            eff_max_sos_deg.max(10)
        } else if eq_constraints.is_empty()
            && ((all_vars.len() == 4 && boosted.is_homogeneous().is_some())
                || (all_vars.len() <= 3 && base_nonneg.is_empty() && mult_step.is_some()))
        {
            eff_max_sos_deg.max(8)
        } else {
            eff_max_sos_deg
        };
        // Under equality/inequality constraints (or inhomogeneous positive-orthant problems),
        // allow Putinar lifts up to degree 10 for <= 2 vars and degree 6 for 3+ vars (keeping
        // dense 3-var SDP fast so downstream tactics like rad_env and constraint_homog never starve).
        let putinar_cap = if all_vars.len() <= 2 {
            local_max_deg.min(10)
        } else {
            max_sos_deg.min(6)
        };
        let mut try_degs = vec![base_deg];
        // For non-homogeneous odd-degree polynomials (e.g. deg 3, 5, 7), lifting SOS degree to
        // `base_deg + 1` enables even-degree squares in the `1` block.
        if boosted.is_homogeneous().is_none()
            && !base_deg.is_multiple_of(2)
            && base_deg < putinar_cap
            && !try_degs.contains(&(base_deg + 1))
        {
            try_degs.push(base_deg + 1);
        }
        if (!eq_constraints.is_empty()
            || (all_vars.len() <= 3
                && !base_nonneg.is_empty()
                && boosted.is_homogeneous().is_none()))
            && all_vars.len() <= 3
            && (mult_step.is_none() || (all_vars.len() <= 2 && base_deg <= 6))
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
            if crate::search::deadline_exceeded() {
                return None;
            }
            if sos_deg > local_max_deg {
                crate::diagnostics::record(|e| e.size_limit += 1);
                continue;
            }
            let base_strict: BTreeSet<usize> = builder.pos_steps.values().copied().collect();
            let (mut weights, local_steps, strict_steps) = build_weight_blocks(
                &boosted,
                sos_deg,
                &all_vars,
                &base_nonneg,
                &base_strict,
                builder.steps.len(),
                limits,
            );
            if eq_constraints.is_empty()
                && (weights.len() > 1
                    || all_vars.len() <= 3
                    || (all_vars.len() == 4 && boosted.degree() >= 8))
            {
                prune_monomial_weights_newton(&boosted, &all_vars, &mut weights);
            }
            if weights.is_empty() {
                continue;
            }
            let _sdp_pass_guard = crate::search::DeadlineGuard::enter_duration(
                std::time::Duration::from_millis(1200),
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
