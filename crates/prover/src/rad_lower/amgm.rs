use super::*;

/// Pure-L0 3-Term Radical AM-GM Engine (`T_1 + T_2 + T_3 >= R`):
///
/// Uses the exact pure-L0 polynomial identity
///   `(T_1 + T_2 + T_3)^3 - 27*T_1*T_2*T_3 = (1/2)*(T_1+T_2+T_3)*sum(T_i-T_j)^2 + 3*sum T_i*(T_j-T_k)^2 >= 0`
/// and squares both sides to reduce to the radical-free inequality
///   `729 * (T_1^2 * T_2^2 * T_3^2) >= R^6`!
///
/// Solves `sum sqrt((a+b)/c) >= 3*sqrt(2)`, `sum sqrt(1/a-1)*sqrt(1/b-1) >= 6` (`a+b+c=1`),
/// `sum sqrt(a(b+c)) >= 3*sqrt(2abc)` (`a+b+c=3`), etc., with full `CaseSplitCert` lifting!
pub fn prove_radical_sum_via_amgm(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let (sum_side, rhs_side) = match problem.goal.op {
        RelOp::Ge if problem.goal.lhs.has_radicals() => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le if problem.goal.rhs.has_radicals() => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != 3 || !terms.iter().all(|t| t.has_radicals()) {
        return None;
    }

    // Extract radical-free squares `T_i^2 = N_i / D_i` and `R^2 = NR / DR`.
    let mut sq_terms = Vec::with_capacity(3);
    for t in &terms {
        sq_terms.push(extract_expr_square(t, limits)?);
    }
    let (nr, dr) = extract_expr_square(rhs_side, limits)?;

    // Build reduced radical-free inequality: `729 * N_1 * N_2 * N_3 * DR^3 >= NR^3 * D_1 * D_2 * D_3`!
    let n_prod = sq_terms[0]
        .0
        .mul(&sq_terms[1].0, limits)
        .ok()?
        .mul(&sq_terms[2].0, limits)
        .ok()?;
    let d_prod = sq_terms[0]
        .1
        .mul(&sq_terms[1].1, limits)
        .ok()?
        .mul(&sq_terms[2].1, limits)
        .ok()?;
    let lhs_red = n_prod
        .mul(&dr.pow(3, limits).ok()?, limits)
        .ok()?
        .scale(&BigRational::from_integer(BigInt::from(729)));
    let rhs_red = nr.pow(3, limits).ok()?.mul(&d_prod, limits).ok()?;
    if lhs_red.degree() > 14 || rhs_red.degree() > 14 {
        return None;
    }

    let red_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: lhs_red.to_expr(),
            op: RelOp::Ge,
            rhs: rhs_red.to_expr(),
        },
    };
    let mut sub_cfg = config.clone();
    sub_cfg.max_multistep_depth = 0;
    let red_cert = if let Some(bc) = crate::buffalo::prove_via_buffalo_way(&red_prob, false, limits)
    {
        bc
    } else if let SolveOutcome::Proved(sc) = strategy.solve(&red_prob, &sub_cfg) {
        sc
    } else {
        return None;
    };
    if !red_cert.radical_lifts.is_empty() {
        return None;
    }

    lift_case_split_cert(problem, &red_cert, limits, &|leaf_prob, leaf_cert| {
        if leaf_cert.homogenization.is_some() {
            return None;
        }
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(leaf_prob);

        // Collect all unique `sqrt(...)` radicands across `sum_side` and `rhs_side`.
        let mut rads: Vec<Expr> = Vec::new();
        for rad in sum_side
            .sqrt_radicands()
            .into_iter()
            .chain(rhs_side.sqrt_radicands())
        {
            if !rads.contains(&rad) {
                rads.push(rad);
            }
        }
        if rads.is_empty() || rads.len() > 6 {
            return None;
        }

        // Guard denominators inside radicands and lift every `sqrt(rad_i) -> __ram{i}`!
        // Note: only handle radicands with constant denominator (`rd == const`) so `r_eq` divides cleanly,
        // OR if `rad = A / B` with variable `B`, lift `r_i^2 * B - A = 0` directly and clear `B`!
        let mut r_eqs: Vec<(Poly, Poly, usize)> = Vec::new(); // (eq_p, rd_poly, eq_step)
        let mut lifted_terms: Vec<Expr> = terms.iter().map(|t| (*t).clone()).collect();
        let mut lifted_rhs = rhs_side.clone();
        for (ri, rad) in rads.iter().enumerate() {
            if !builder.guard_all_denominators(rad) {
                return None;
            }
            let (rn, rd) = Poly::rational_from_expr(rad, limits).ok()?;
            let (nn_step, is_pos) = if let Some(ps) = builder.prove_pos(&rn.to_expr()) {
                (ps, true)
            } else {
                (builder.prove_nonneg(&rn.to_expr())?, false)
            };
            let rv = format!("__ram{ri}");
            let lidx = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: rv.clone(),
                radicand: rad.clone(),
                nonneg_step: nn_step,
                degree: 2,
            });
            let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
            let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
            builder.nonneg_steps.insert(Poly::var(&rv), r_nn);
            if is_pos {
                builder.pos_steps.insert(Poly::var(&rv), r_nn);
            }
            let eq_p = rd
                .mul(&Poly::var(&rv).pow(2, limits).ok()?, limits)
                .ok()?
                .sub(&rn, limits)
                .ok()?;
            r_eqs.push((eq_p, rd, r_eq));
            for lt in &mut lifted_terms {
                *lt = lt.replace_frac_power(rad, 2, &rv);
            }
            lifted_rhs = lifted_rhs.replace_frac_power(rad, 2, &rv);
        }

        if lifted_terms.iter().any(|t| t.has_radicals()) || lifted_rhs.has_radicals() {
            return None;
        }
        let mut lifted_sum = lifted_terms[0].clone();
        for lt in &lifted_terms[1..] {
            lifted_sum = Expr::mk_add(lifted_sum, lt.clone());
        }
        if !builder.guard_all_denominators(&lifted_sum)
            || !builder.guard_all_denominators(&lifted_rhs)
        {
            return None;
        }

        // Convert lifted `T_1, T_2, T_3` to common denominator `D_t` -> `T_i = tn_i / D_t`!
        let mut t_rats = Vec::with_capacity(3);
        for lt in &lifted_terms {
            t_rats.push(Poly::rational_from_expr(lt, limits).ok()?);
        }
        let (rn_r, rd_r) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
        let t0 = t_rats[0]
            .0
            .mul(&t_rats[1].1, limits)
            .ok()?
            .mul(&t_rats[2].1, limits)
            .ok()?
            .mul(&rd_r, limits)
            .ok()?;
        let t1 = t_rats[1]
            .0
            .mul(&t_rats[0].1, limits)
            .ok()?
            .mul(&t_rats[2].1, limits)
            .ok()?
            .mul(&rd_r, limits)
            .ok()?;
        let t2 = t_rats[2]
            .0
            .mul(&t_rats[0].1, limits)
            .ok()?
            .mul(&t_rats[1].1, limits)
            .ok()?
            .mul(&rd_r, limits)
            .ok()?;
        let d_common = t_rats[0]
            .1
            .mul(&t_rats[1].1, limits)
            .ok()?
            .mul(&t_rats[2].1, limits)
            .ok()?;
        let r_scaled = rn_r.mul(&d_common, limits).ok()?;

        // Prove `t0, t1, t2, r_scaled >= 0`!
        let t0_nn = builder.prove_nonneg(&t0.to_expr())?;
        let t1_nn = builder.prove_nonneg(&t1.to_expr())?;
        let t2_nn = builder.prove_nonneg(&t2.to_expr())?;
        let r_nn = builder.prove_nonneg(&r_scaled.to_expr())?;
        let s_poly = t0.add(&t1, limits).ok()?.add(&t2, limits).ok()?;
        let t01_nn = builder.push_step(L0Rule::AddNonNeg(t0_nn, t1_nn));
        let s_nn = builder.push_step(L0Rule::AddNonNeg(t01_nn, t2_nn));

        // Pure-L0 3-term AM-GM:
        // `(t0+t1+t2)^3 - 27*t0*t1*t2 = (1/2)*(t0+t1+t2)*((t0-t1)^2+(t1-t2)^2+(t2-t0)^2) + 3*(t0*(t1-t2)^2+t1*(t2-t0)^2+t2*(t0-t1)^2) >= 0`!
        let sq01 = builder.push_step(L0Rule::SquareNonNeg(t0.sub(&t1, limits).ok()?.to_expr()));
        let sq12 = builder.push_step(L0Rule::SquareNonNeg(t1.sub(&t2, limits).ok()?.to_expr()));
        let sq20 = builder.push_step(L0Rule::SquareNonNeg(t2.sub(&t0, limits).ok()?.to_expr()));
        let sq012 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
        let sum_sq = builder.push_step(L0Rule::AddNonNeg(sq012, sq20));
        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(2),
        )));
        let half_s_nn = builder.push_step(L0Rule::MulNonNeg(half, s_nn));
        let part1 = builder.push_step(L0Rule::MulNonNeg(half_s_nn, sum_sq));
        let three = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(3))));
        let w0 = builder.push_step(L0Rule::MulNonNeg(t0_nn, sq12));
        let w1 = builder.push_step(L0Rule::MulNonNeg(t1_nn, sq20));
        let w2 = builder.push_step(L0Rule::MulNonNeg(t2_nn, sq01));
        let w01 = builder.push_step(L0Rule::AddNonNeg(w0, w1));
        let wsum = builder.push_step(L0Rule::AddNonNeg(w01, w2));
        let part2 = builder.push_step(L0Rule::MulNonNeg(three, wsum));
        let amgm_raw = builder.push_step(L0Rule::AddNonNeg(part1, part2));

        let s3 = s_poly.pow(3, limits).ok()?;
        let prod27 = t0
            .mul(&t1, limits)
            .ok()?
            .mul(&t2, limits)
            .ok()?
            .scale(&BigRational::from_integer(BigInt::from(27)));
        let s3_m_p = s3.sub(&prod27, limits).ok()?;
        let amgm3_step = builder.push_step(L0Rule::PolyIdentity {
            target: s3_m_p.to_expr(),
            base: Some(amgm_raw),
            ideal_terms: vec![],
        });

        // Square: `s^6 - 729*(t0*t1*t2)^2 = (s^3 - 27*t0*t1*t2) * (s^3 + 27*t0*t1*t2) >= 0`!
        let s2_nn = builder.push_step(L0Rule::MulNonNeg(s_nn, s_nn));
        let s3_nn = builder.push_step(L0Rule::MulNonNeg(s2_nn, s_nn));
        let c27 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(
            27,
        ))));
        let t01_p = builder.push_step(L0Rule::MulNonNeg(t0_nn, t1_nn));
        let t012_p = builder.push_step(L0Rule::MulNonNeg(t01_p, t2_nn));
        let prod27_nn = builder.push_step(L0Rule::MulNonNeg(c27, t012_p));
        let s3_plus_p = builder.push_step(L0Rule::AddNonNeg(s3_nn, prod27_nn));
        let amgm6_step = builder.push_step(L0Rule::MulNonNeg(amgm3_step, s3_plus_p));

        // Splice `leaf_cert` (proves `lhs_red - rhs_red >= 0`).
        let mut remap = Vec::with_capacity(leaf_cert.steps.len());
        for rule in &leaf_cert.steps {
            let nid = match rule {
                L0Rule::Assume(idx) => builder.push_step(L0Rule::Assume(*idx)),
                L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
                L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
                L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
                L0Rule::AddNonNeg(x, y) => {
                    builder.push_step(L0Rule::AddNonNeg(remap[*x], remap[*y]))
                }
                L0Rule::MulNonNeg(x, y) => {
                    builder.push_step(L0Rule::MulNonNeg(remap[*x], remap[*y]))
                }
                L0Rule::MulPos(x, y) => builder.push_step(L0Rule::MulPos(remap[*x], remap[*y])),
                L0Rule::WeakenGtToGe(x) => builder.push_step(L0Rule::WeakenGtToGe(remap[*x])),
                L0Rule::PolyIdentity {
                    target,
                    base,
                    ideal_terms,
                } => builder.push_step(L0Rule::PolyIdentity {
                    target: target.clone(),
                    base: base.map(|b| remap[b]),
                    ideal_terms: ideal_terms
                        .iter()
                        .map(|(h, id)| (h.clone(), remap[*id]))
                        .collect(),
                }),
                L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step,
                    quotient,
                } => builder.push_step(L0Rule::DivPosFactor {
                    product_step: remap[*product_step],
                    pos_factor_step: remap[*pos_factor_step],
                    quotient: quotient.clone(),
                }),
                _ => return None,
            };
            remap.push(nid);
        }
        let red_s = remap[leaf_cert.conclusion];

        // Scale `red_s` so its positive polynomial matches `729*(t0*t1*t2)^2 - r_scaled^6` modulo `r_eqs`!
        // Note: `729*(t0*t1*t2)^2 - r_scaled^6` reduced by `r_i^2 = rn_i / rd_i` equals
        // `scale_fac * (lhs_red - rhs_red)`! Compute `prod(rd_i^2)` multiplier cleanly!
        let mut mul_p = Poly::one();
        let mut mul_s =
            builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(1))));
        for (_, rd_i, _) in &r_eqs {
            if *rd_i != Poly::one() {
                let rdi_pos = builder.prove_pos(&rd_i.to_expr())?;
                mul_p = mul_p.mul(rd_i, limits).ok()?.mul(rd_i, limits).ok()?;
                let tmp_m = builder.push_step(L0Rule::MulPos(mul_s, rdi_pos));
                mul_s = builder.push_step(L0Rule::MulPos(tmp_m, rdi_pos));
            }
        }
        // Check `s^6 - r_scaled^6`:
        let s6_m_r6 = s_poly
            .pow(6, limits)
            .ok()?
            .sub(&r_scaled.pow(6, limits).ok()?, limits)
            .ok()?;
        let p729 = prod27.pow(2, limits).ok()?;
        let r6 = r_scaled.pow(6, limits).ok()?;
        let gap_raw = p729.sub(&r6, limits).ok()?;

        // Reduce `gap_raw * mul_p` modulo `r_eqs` to eliminate all `r_i^2`!
        let mut scaled_gap = gap_raw.mul(&mul_p, limits).ok()?;
        let mut ideal_terms: Vec<(Expr, usize)> = Vec::new();
        for (ri, (eq_p, rd_i, eq_step)) in r_eqs.iter().enumerate() {
            let rv = &builder.radical_lifts[ri].var;
            if let Some((q, rem)) = div_rem_by_r_sq_rad(&scaled_gap, eq_p, rv, limits) {
                if !q.is_zero() {
                    ideal_terms.push((q.to_expr(), *eq_step));
                }
                scaled_gap = rem;
            } else {
                // `rd_i` is a non-constant polynomial: divide `scaled_gap` by `rd_i * r^2 - rn_i` by multiplying
                // or extracting `r^2` terms divisible by `rd_i`!
                let _ = rd_i;
                return None;
            }
        }
        // Now `scaled_gap` is radical-free and should equal `m_fac * red_diff` for a positive monomial/constant `m_fac`!
        let red_diff = lhs_red.sub(&rhs_red, limits).ok()?;
        let scaled_red_step = if scaled_gap == red_diff {
            red_s
        } else {
            // Find candidate single-term factor `m_fac` using variable-wise minimum exponents
            // (since multiplying by a monomial can change BTreeMap iteration order!).
            let min_exps = |p: &Poly| -> std::collections::BTreeMap<String, u32> {
                let mut vars = std::collections::BTreeSet::new();
                for m in p.terms().keys() {
                    for v in m.powers().keys() {
                        vars.insert(v.clone());
                    }
                }
                let mut res = std::collections::BTreeMap::new();
                for v in vars {
                    let me = p
                        .terms()
                        .keys()
                        .map(|m| m.powers().get(&v).copied().unwrap_or(0))
                        .min()
                        .unwrap_or(0);
                    if me > 0 {
                        res.insert(v, me);
                    }
                }
                res
            };
            let min0 = min_exps(&red_diff);
            let min1 = min_exps(&scaled_gap);
            let mut m_fac_pows = std::collections::BTreeMap::new();
            for (v, &e1) in &min1 {
                let e0 = min0.get(v).copied().unwrap_or(0);
                if e1 < e0 {
                    return None;
                }
                if e1 > e0 {
                    m_fac_pows.insert(v.clone(), e1 - e0);
                }
            }
            let (m0, c0) = red_diff.terms().iter().next()?;
            let mut target_m_pows = m0.powers().clone();
            for (v, &de) in &m_fac_pows {
                *target_m_pows.entry(v.clone()).or_insert(0) += de;
            }
            let target_m = expr::Monomial::from_powers(target_m_pows);
            let c1 = scaled_gap.terms().get(&target_m)?;
            let ratio = c1 / c0;
            if !ratio.is_positive() {
                return None;
            }
            let mut m_fac = Poly::constant(ratio);
            for (v, &de) in &m_fac_pows {
                m_fac = m_fac
                    .mul(&Poly::var(v).pow(de, limits).ok()?, limits)
                    .ok()?;
            }
            if red_diff.mul(&m_fac, limits).ok()? != scaled_gap {
                return None;
            }
            let fac_pos = builder.prove_pos(&m_fac.to_expr())?;
            builder.push_step(L0Rule::MulNonNeg(fac_pos, red_s))
        };

        // Combine: `mul_p * (s^6 - r_scaled^6) = mul_p * (s^6 - 729*(t0*t1*t2)^2) + scaled_red_step + sum q_i * eq_i`!
        let scaled_amgm6 = builder.push_step(L0Rule::MulNonNeg(mul_s, amgm6_step));
        let sum6 = builder.push_step(L0Rule::AddNonNeg(scaled_amgm6, scaled_red_step));
        let s6_r6_scaled = builder.push_step(L0Rule::PolyIdentity {
            target: mul_p.mul(&s6_m_r6, limits).ok()?.to_expr(),
            base: Some(sum6),
            ideal_terms,
        });
        let s6_r6_step = if mul_p == Poly::one() {
            s6_r6_scaled
        } else {
            builder.push_step(L0Rule::DivPosFactor {
                product_step: s6_r6_scaled,
                pos_factor_step: mul_s,
                quotient: s6_m_r6.to_expr(),
            })
        };

        // `s^6 - r^6 >= 0` -> `NonNegSquareDiff` -> `s^3 - r^3 >= 0`!
        let r2_nn = builder.push_step(L0Rule::MulNonNeg(r_nn, r_nn));
        let r3_nn = builder.push_step(L0Rule::MulNonNeg(r2_nn, r_nn));
        let s3_r3_step = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: s3_nn,
            rhs_nonneg: r3_nn,
            sq_diff: s6_r6_step,
        });

        // `s^3 - r^3 = (s - r) * (s^2 + s*r + r^2) >= 0` -> `DivPosFactor` on `s^2 + s*r + r^2 > 0`!
        let geom2 = s_poly
            .pow(2, limits)
            .ok()?
            .add(&s_poly.mul(&r_scaled, limits).ok()?, limits)
            .ok()?
            .add(&r_scaled.pow(2, limits).ok()?, limits)
            .ok()?;
        let geom2_pos = builder.prove_pos(&geom2.to_expr())?;
        let s_m_r = s_poly.sub(&r_scaled, limits).ok()?;
        let geom_prod_s = builder.push_step(L0Rule::PolyIdentity {
            target: geom2.mul(&s_m_r, limits).ok()?.to_expr(),
            base: Some(s3_r3_step),
            ideal_terms: vec![],
        });
        let s_ge_r = builder.push_step(L0Rule::DivPosFactor {
            product_step: geom_prod_s,
            pos_factor_step: geom2_pos,
            quotient: s_m_r.to_expr(),
        });

        // Match exact cleared goal polynomial of `leaf_prob`!
        let mut gl = leaf_prob.goal.lhs.clone();
        let mut gr = leaf_prob.goal.rhs.clone();
        for lift in &builder.radical_lifts {
            gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        }
        let (gnl, gdl) = Poly::rational_from_expr(&gl, limits).ok()?;
        let (gnr, gdr) = Poly::rational_from_expr(&gr, limits).ok()?;
        let raw = gnl
            .mul(&gdr, limits)
            .ok()?
            .sub(&gnr.mul(&gdl, limits).ok()?, limits)
            .ok()?;
        let goal_target = match leaf_prob.goal.op {
            RelOp::Ge => raw,
            RelOp::Le => raw.neg(),
            _ => return None,
        };
        let concl = if s_m_r == goal_target {
            s_ge_r
        } else {
            builder.push_step(L0Rule::PolyIdentity {
                target: goal_target.to_expr(),
                base: Some(s_ge_r),
                ideal_terms: vec![],
            })
        };
        let cert = builder.finish(concl);
        if verify_proof(leaf_prob, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    })
}
