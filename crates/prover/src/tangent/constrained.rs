use super::*;

/// Exact partial derivative of a multivariate polynomial `p` with respect to `var`.
fn poly_partial_deriv(p: &Poly, var: &str, limits: PolyLimits) -> Option<Poly> {
    let mut out = Poly::zero();
    for (m, c) in p.terms() {
        let e = m.powers().get(var).copied().unwrap_or(0);
        if e == 0 {
            continue;
        }
        let mut term = Poly::constant(c * BigRational::from_integer(BigInt::from(e)));
        for (v, &pw) in m.powers() {
            let np = if v == var { pw - 1 } else { pw };
            if np > 0 {
                term = term.mul(&Poly::var(v).pow(np, limits).ok()?, limits).ok()?;
            }
        }
        out = out.add(&term, limits).ok()?;
    }
    Some(out)
}

/// Evaluate a polynomial `p` at `var -> val` for all variables in `env`.
fn poly_eval_rational(p: &Poly, env: &BTreeMap<String, BigRational>) -> Option<BigRational> {
    let mut acc = BigRational::zero();
    for (m, c) in p.terms() {
        let mut t = c.clone();
        for (v, &e) in m.powers() {
            let val = env.get(v)?;
            for _ in 0..e {
                t *= val;
            }
        }
        acc += t;
    }
    Some(acc)
}

/// Constrained 2-variable cyclic pairwise tangent engine (pure L0):
/// For `n in 3..=6`, `x_i > 0` (or `>= 0`), constraint `sum x_i^p = K` (`p in {1, 2}` with
/// rational symmetric point `t0 = (K / n)^(1/p)`), and cyclic rational sum
/// `sum_{i=0}^{n-1} f(x_i, x_{i+1}) >= C` (or `<= C`):
/// Computes the exact 2-var tangent plane in `(u^p, v^p)` at `(t0, t0)`:
/// `T(u, v) = (alpha / (p * t0^(p-1))) * (u^p - t0^p) + (beta / (p * t0^(p-1))) * (v^p - t0^p)`,
/// proves `h(u, v) >= T(u, v)` in 2 variables via pure-L0 SOS, and sums cyclically with
/// `sum T(x_i, x_{i+1}) == ((alpha + beta) / (p * t0^(p-1))) * (sum x_i^p - K) == 0`!
pub fn prove_via_constrained_pairwise_tangent(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let vars = &problem.variables;
    let n = vars.len();
    if !(3..=6).contains(&n) {
        return None;
    }

    let mut base_builder = CertBuilder::new(limits);
    base_builder.seed_assumptions(problem);
    let mut all_pos = true;
    for v in vars {
        if !base_builder.nonneg_steps.contains_key(&Poly::var(v)) {
            return None;
        }
        if !base_builder.pos_steps.contains_key(&Poly::var(v)) {
            all_pos = false;
        }
    }

    // Detect `sum x_i^p = K` (`p in {1, 2}`) with rational `t0 = (K / n)^(1/p)`.
    let mut found_constraint: Option<(u32, BigRational, BigRational, Poly, BigRational, usize)> =
        None;
    for p_deg in [1u32, 2u32] {
        let mut s_poly = Poly::zero();
        for v in vars {
            s_poly = s_poly
                .add(&Poly::var(v).pow(p_deg, limits).ok()?, limits)
                .ok()?;
        }
        for (eq_p, &eq_step) in &base_builder.eq_steps {
            // Check `eq_p == ±(s_poly - K)`!
            let c0 = eq_p
                .terms()
                .get(&expr::Monomial::one())
                .cloned()
                .unwrap_or_else(BigRational::zero);
            if c0.is_zero() {
                continue;
            }
            let (norm_s, k_val, eq_sign) = if c0.is_negative() {
                (
                    eq_p.add(&Poly::constant(-&c0), limits).ok()?,
                    -&c0,
                    BigRational::one(),
                )
            } else {
                (
                    eq_p.neg().add(&Poly::constant(c0.clone()), limits).ok()?,
                    c0,
                    -BigRational::one(),
                )
            };
            if norm_s != s_poly || !k_val.is_positive() {
                continue;
            }
            let ratio = &k_val / BigRational::from_integer(BigInt::from(n as i64));
            let t0 = if p_deg == 1 {
                ratio.clone()
            } else {
                // Exact rational square root of `ratio = num / den`.
                let num_sqrt = ratio.numer().sqrt();
                let den_sqrt = ratio.denom().sqrt();
                if &num_sqrt * &num_sqrt != *ratio.numer()
                    || &den_sqrt * &den_sqrt != *ratio.denom()
                {
                    continue;
                }
                BigRational::new(num_sqrt, den_sqrt)
            };
            found_constraint = Some((p_deg, k_val, t0, eq_p.clone(), eq_sign, eq_step));
            break;
        }
        if found_constraint.is_some() {
            break;
        }
    }
    let (p_deg, _k_val, t0, _eq_poly, eq_sign, eq_step) = found_constraint?;

    // Check `sum_{cyc} f(x_i, x_{i+step}) >= C` or `<= C` (with constant RHS/LHS).
    let (sum_expr, const_val, is_ge_sum) = match problem.goal.op {
        RelOp::Ge => {
            if let Ok(cp) = Poly::from_expr(&problem.goal.rhs, limits)
                && let Some(c) = cp.as_constant()
            {
                (&problem.goal.lhs, c, true)
            } else if let Ok(cp) = Poly::from_expr(&problem.goal.lhs, limits)
                && let Some(c) = cp.as_constant()
            {
                (&problem.goal.rhs, c, false)
            } else {
                return None;
            }
        }
        RelOp::Le => {
            if let Ok(cp) = Poly::from_expr(&problem.goal.rhs, limits)
                && let Some(c) = cp.as_constant()
            {
                (&problem.goal.lhs, c, false)
            } else if let Ok(cp) = Poly::from_expr(&problem.goal.lhs, limits)
                && let Some(c) = cp.as_constant()
            {
                (&problem.goal.rhs, c, true)
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let mut terms = Vec::new();
    flatten_add(sum_expr, &mut terms);
    if terms.len() != n {
        return None;
    }

    // Match cyclic 2-var template `f(u, v)` with `step_dir in [1, n - 1]`.
    let n_rat = BigRational::from_integer(BigInt::from(n as i64));
    let c_per_term = &const_val / &n_rat;
    for step_dir in [1usize, n - 1] {
        // Canonicalize `terms[0]` by mapping `vars[0] -> u`, `vars[step_dir] -> v`.
        let mut canon_map = BTreeMap::new();
        canon_map.insert(vars[0].clone(), Expr::Var("__tu".to_string()));
        canon_map.insert(vars[step_dir].clone(), Expr::Var("__tv".to_string()));
        let f_uv = terms[0].substitute(&canon_map);
        let Ok((fn_p, fd_p)) = Poly::rational_from_expr(&f_uv, limits) else {
            continue;
        };
        // Ensure `f_uv` only mentions `__tu` and `__tv`.
        let only_uv = |p: &Poly| {
            p.terms()
                .keys()
                .all(|m| m.powers().keys().all(|k| k == "__tu" || k == "__tv"))
        };
        if !only_uv(&fn_p) || !only_uv(&fd_p) {
            continue;
        }
        // Verify all `n` terms match `f(vars[i], vars[(i + step_dir) % n])` (as exact rational functions)!
        let mut all_match = true;
        let mut matched_terms = vec![false; n];
        for i in 0..n {
            let j = (i + step_dir) % n;
            let mut sub = BTreeMap::new();
            sub.insert("__tu".to_string(), Expr::Var(vars[i].clone()));
            sub.insert("__tv".to_string(), Expr::Var(vars[j].clone()));
            let expected_i = f_uv.substitute(&sub);
            let Ok((en, ed)) = Poly::rational_from_expr(&expected_i, limits) else {
                all_match = false;
                break;
            };
            let mut found_slot = false;
            for (ti, t_expr) in terms.iter().enumerate() {
                if matched_terms[ti] {
                    continue;
                }
                if let Ok((tn, td)) = Poly::rational_from_expr(t_expr, limits)
                    && let (Ok(lhs_c), Ok(rhs_c)) = (tn.mul(&ed, limits), en.mul(&td, limits))
                    && lhs_c == rhs_c
                {
                    matched_terms[ti] = true;
                    found_slot = true;
                    break;
                }
            }
            if !found_slot {
                all_match = false;
                break;
            }
        }
        if !all_match {
            continue;
        }

        // Build `h(u, v) = (f(u, v) - c_per_term)` if `is_ge_sum` else `(c_per_term - f(u, v))`.
        let h_num = if is_ge_sum {
            fn_p.sub(&fd_p.scale(&c_per_term), limits).ok()?
        } else {
            fd_p.scale(&c_per_term).sub(&fn_p, limits).ok()?
        };
        let mut eq_env = BTreeMap::new();
        eq_env.insert("__tu".to_string(), t0.clone());
        eq_env.insert("__tv".to_string(), t0.clone());
        let h_val = poly_eval_rational(&h_num, &eq_env)?;
        let d_val = poly_eval_rational(&fd_p, &eq_env)?;
        if !h_val.is_zero() || d_val.is_zero() {
            continue;
        }

        // Exact partial derivatives of `h = h_num / fd_p` at `(t0, t0)` (since `h_num(t0, t0) == 0`,
        // `dh/du = (dh_num/du) / fd_p` and `dh/dv = (dh_num/dv) / fd_p`!).
        let dh_du =
            poly_eval_rational(&poly_partial_deriv(&h_num, "__tu", limits)?, &eq_env)? / &d_val;
        let dh_dv =
            poly_eval_rational(&poly_partial_deriv(&h_num, "__tv", limits)?, &eq_env)? / &d_val;
        let p_denom = if p_deg == 1 {
            BigRational::one()
        } else {
            BigRational::from_integer(BigInt::from(2)) * &t0
        };
        let coeff_u = &dh_du / &p_denom;
        let coeff_v = &dh_dv / &p_denom;
        let t0_p = if p_deg == 1 { t0.clone() } else { &t0 * &t0 };

        // Tangent plane: `T(u, v) = coeff_u * (u^p - t0^p) + coeff_v * (v^p - t0^p)`.
        let up_minus = Poly::var("__tu")
            .pow(p_deg, limits)
            .ok()?
            .sub(&Poly::constant(t0_p.clone()), limits)
            .ok()?;
        let vp_minus = Poly::var("__tv")
            .pow(p_deg, limits)
            .ok()?
            .sub(&Poly::constant(t0_p), limits)
            .ok()?;
        let tang_poly = up_minus
            .scale(&coeff_u)
            .add(&vp_minus.scale(&coeff_v), limits)
            .ok()?;

        // Check `h_num(u, v) - fd_p(u, v) * tang_poly(u, v) >= 0` on `u, v > 0` (or `>= 0`)!
        let leaf_poly = h_num
            .sub(&fd_p.mul(&tang_poly, limits).ok()?, limits)
            .ok()?;
        if leaf_poly.degree() > 8 {
            continue;
        }
        let var_op = if all_pos { RelOp::Gt } else { RelOp::Ge };
        let pair_prob = Problem {
            variables: vec!["__tu".to_string(), "__tv".to_string()],
            assumptions: vec![
                Relation {
                    lhs: Expr::Var("__tu".to_string()),
                    op: var_op,
                    rhs: Expr::int(0),
                },
                Relation {
                    lhs: Expr::Var("__tv".to_string()),
                    op: var_op,
                    rhs: Expr::int(0),
                },
            ],
            goal: Relation {
                lhs: leaf_poly.to_expr(),
                op: RelOp::Ge,
                rhs: Expr::int(0),
            },
        };
        let Some(pair_cert) = prove_inequality_sos(&pair_prob, 2, 8, 2, limits) else {
            continue;
        };
        if pair_cert.homogenization.is_some()
            || !pair_cert.radical_lifts.is_empty()
            || pair_cert.case_split.is_some()
        {
            continue;
        }

        // Assemble pure-L0 proof on `problem`:
        let mut cert_builder = CertBuilder::new(limits);
        cert_builder.seed_assumptions(problem);
        if !cert_builder.guard_all_denominators(&problem.goal.lhs)
            || !cert_builder.guard_all_denominators(&problem.goal.rhs)
        {
            continue;
        }
        let mut v_steps = Vec::with_capacity(n);
        for v in vars {
            let s = if all_pos {
                *cert_builder.pos_steps.get(&Poly::var(v))?
            } else {
                *cert_builder.nonneg_steps.get(&Poly::var(v))?
            };
            v_steps.push(s);
        }

        let mut inst_concls = Vec::with_capacity(n);
        let mut inst_den_steps = Vec::with_capacity(n);
        let mut d_all = Poly::one();
        let mut splice_ok = true;
        for i in 0..n {
            let j = (i + step_dir) % n;
            let mut sub_map = BTreeMap::new();
            sub_map.insert("__tu".to_string(), Expr::Var(vars[i].clone()));
            sub_map.insert("__tv".to_string(), Expr::Var(vars[j].clone()));
            let mut step_remap = Vec::with_capacity(pair_cert.steps.len());
            for rule in &pair_cert.steps {
                let Some(new_id) = (match rule {
                    L0Rule::Assume(0) => Some(v_steps[i]),
                    L0Rule::Assume(1) => Some(v_steps[j]),
                    L0Rule::Assume(_) => None,
                    L0Rule::ConstPos(c) => {
                        Some(cert_builder.push_step(L0Rule::ConstPos(c.clone())))
                    }
                    L0Rule::ConstZero => Some(cert_builder.push_step(L0Rule::ConstZero)),
                    L0Rule::SquareNonNeg(e) => {
                        Some(cert_builder.push_step(L0Rule::SquareNonNeg(e.substitute(&sub_map))))
                    }
                    L0Rule::AddNonNeg(a, b) => Some(
                        cert_builder.push_step(L0Rule::AddNonNeg(step_remap[*a], step_remap[*b])),
                    ),
                    L0Rule::MulNonNeg(a, b) => Some(
                        cert_builder.push_step(L0Rule::MulNonNeg(step_remap[*a], step_remap[*b])),
                    ),
                    L0Rule::MulPos(a, b) => {
                        Some(cert_builder.push_step(L0Rule::MulPos(step_remap[*a], step_remap[*b])))
                    }
                    L0Rule::WeakenGtToGe(a) => {
                        Some(cert_builder.push_step(L0Rule::WeakenGtToGe(step_remap[*a])))
                    }
                    L0Rule::PolyIdentity {
                        target,
                        base,
                        ideal_terms,
                    } => Some(
                        cert_builder.push_step(L0Rule::PolyIdentity {
                            target: target.substitute(&sub_map),
                            base: base.map(|b| step_remap[b]),
                            ideal_terms: ideal_terms
                                .iter()
                                .map(|(h, id)| (h.substitute(&sub_map), step_remap[*id]))
                                .collect(),
                        }),
                    ),
                    L0Rule::DivPosFactor {
                        product_step,
                        pos_factor_step,
                        quotient,
                    } => Some(cert_builder.push_step(L0Rule::DivPosFactor {
                        product_step: step_remap[*product_step],
                        pos_factor_step: step_remap[*pos_factor_step],
                        quotient: quotient.substitute(&sub_map),
                    })),
                    _ => None,
                }) else {
                    splice_ok = false;
                    break;
                };
                step_remap.push(new_id);
            }
            if !splice_ok {
                break;
            }
            let d_i_expr = fd_p.to_expr().substitute(&sub_map);
            let Some(d_i_step) = cert_builder.prove_pos(&d_i_expr) else {
                splice_ok = false;
                break;
            };
            let Ok(d_i_poly) = Poly::from_expr(&d_i_expr, limits) else {
                splice_ok = false;
                break;
            };
            let Ok(nd) = d_all.mul(&d_i_poly, limits) else {
                splice_ok = false;
                break;
            };
            d_all = nd;
            inst_concls.push(step_remap[pair_cert.conclusion]);
            inst_den_steps.push(d_i_step);
        }
        if !splice_ok {
            continue;
        }

        // Sum `leaf_poly(x_i, x_j) * prod_{k != i} fd_p(x_k, x_{k+1}) >= 0`:
        let mut sum_step: Option<usize> = None;
        for (i, &ic) in inst_concls.iter().enumerate() {
            let mut t = ic;
            for (j, &dj_s) in inst_den_steps.iter().enumerate() {
                if i != j {
                    t = cert_builder.push_step(L0Rule::MulNonNeg(t, dj_s));
                }
            }
            sum_step = Some(match sum_step {
                None => t,
                Some(prev) => cert_builder.push_step(L0Rule::AddNonNeg(prev, t)),
            });
        }
        let Some(acc_step) = sum_step else {
            continue;
        };

        // Notice `sum_i (h_num_i - fd_i * T_i) * prod_{k != i} fd_k = D_all * (sum h_i - sum T_i)`
        // and `sum T_i = (coeff_u + coeff_v) * (sum x_i^p - K) = (coeff_u + coeff_v) * eq_sign * eq_poly`!
        let (Ok((gln, gld)), Ok((grn, grd))) = (
            Poly::rational_from_expr(&problem.goal.lhs, limits),
            Poly::rational_from_expr(&problem.goal.rhs, limits),
        ) else {
            continue;
        };
        let Ok(raw_diff) = gln
            .mul(&grd, limits)
            .and_then(|a| grn.mul(&gld, limits).and_then(|b| a.sub(&b, limits)))
        else {
            continue;
        };
        let target_poly = match problem.goal.op {
            RelOp::Ge => raw_diff,
            RelOp::Le => raw_diff.neg(),
            _ => continue,
        };
        let Ok(d_goal) = gld.mul(&grd, limits) else {
            continue;
        };
        let scale_ratio = if d_all == d_goal {
            BigRational::one()
        } else if let (Some((m1, c1)), Some((m2, c2))) =
            (d_all.terms().iter().next(), d_goal.terms().iter().next())
            && m1 == m2
            && !c2.is_zero()
            && (c1 / c2).is_positive()
            && d_goal.scale(&(c1 / c2)) == d_all
        {
            c2 / c1
        } else {
            continue;
        };
        let base_step = if scale_ratio.is_one() {
            acc_step
        } else {
            let cp = cert_builder.push_step(L0Rule::ConstPos(scale_ratio.clone()));
            cert_builder.push_step(L0Rule::MulNonNeg(cp, acc_step))
        };
        // `target_poly == base_poly + (coeff_u + coeff_v) * eq_sign * d_goal * eq_poly`!
        let total_tang_coeff = (&coeff_u + &coeff_v) * &eq_sign;
        let ideal_terms = if total_tang_coeff.is_zero() {
            vec![]
        } else {
            vec![(d_goal.scale(&total_tang_coeff).to_expr(), eq_step)]
        };
        let concl = cert_builder.push_step(L0Rule::PolyIdentity {
            target: target_poly.to_expr(),
            base: Some(base_step),
            ideal_terms,
        });
        let cert = cert_builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}
