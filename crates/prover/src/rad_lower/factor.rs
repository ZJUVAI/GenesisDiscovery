use super::*;

/// Pure-L0 `xy + yz + zx = 1` Quadratic-Radical Factoring Engine (`prove_via_e2_sqrt_factor`):
///
/// Under `x*y + y*z + z*x = 1` (`x, y, z > 0`), `x^2 + 1 = x^2 + xy + yz + zx = (x + y)*(x + z)`.
/// Applies exact pure-L0 AM-GM upper bounds on every `sqrt(x_i^2 + 1)`:
/// 1. Direct form (`sqrt(x_i^2 + 1)` on the `<=` side): `sqrt(x_i^2 + 1) <= (2*x_i + x_j + x_k) / 2`
///    (L0 proof: `((2*x_i+x_j+x_k)/2)^2 - r_i^2 = (x_j - x_k)^2 / 4 - (r_i^2 - (x_i^2+1)) + (e2 - 1) >= 0`).
/// 2. Reciprocal form (`P_i / sqrt(x_i^2 + 1)` on the `<=` side):
///    `P_i / sqrt(x_i^2 + 1) <= (P_i / 2) * (1/(x_i+x_j) + 1/(x_i+x_k))`
///    (L0 proof: `((2*x_i+x_j+x_k)*r_i)^2 - (2*(x_i+x_j)*(x_i+x_k))^2 = (x_i+x_j)*(x_i+x_k)*(x_j-x_k)^2 >= 0` mod `r_i^2 = x_i^2+1, e2 = 1`).
///
/// Combined with `multistep.rs::prove_via_general_recip_subst` (`a+b+c = abc -> xy+yz+zx = 1`),
/// solves `sum 1/sqrt(1+a^2) <= 3/2` and `ab+bc+ca >= 3 + sum sqrt(a^2+1)` in < 5ms!
pub fn prove_via_e2_sqrt_factor(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Le | RelOp::Ge) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }

    // Find either `e2 = x*y + y*z + z*x - 1 = 0` OR `s3 = x + y + z - x*y*z = 0` assumption!
    let v0 = &problem.variables[0];
    let v1 = &problem.variables[1];
    let v2 = &problem.variables[2];
    let p0 = Poly::var(v0);
    let p1 = Poly::var(v1);
    let p2 = Poly::var(v2);
    let e2_target = p0
        .mul(&p1, limits)
        .ok()?
        .add(&p1.mul(&p2, limits).ok()?, limits)
        .ok()?
        .add(&p2.mul(&p0, limits).ok()?, limits)
        .ok()?
        .sub(&Poly::one(), limits)
        .ok()?;
    let s3_target = p0
        .add(&p1, limits)
        .ok()?
        .add(&p2, limits)
        .ok()?
        .sub(&p0.mul(&p1, limits).ok()?.mul(&p2, limits).ok()?, limits)
        .ok()?;
    let (e2_idx, e2_sign, is_s3) =
        problem
            .assumptions
            .iter()
            .enumerate()
            .find_map(|(idx, a)| {
                if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                    return None;
                }
                let (num, den) =
                    Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                        .ok()?;
                if den != Poly::one() {
                    return None;
                }
                if num == e2_target {
                    Some((idx, 1i64, false))
                } else if num == e2_target.neg() {
                    Some((idx, -1i64, false))
                } else if num == s3_target {
                    Some((idx, 1i64, true))
                } else if num == s3_target.neg() {
                    Some((idx, -1i64, true))
                } else {
                    None
                }
            })?;

    let (upper_side, lower_side, upper_on_lhs) = match problem.goal.op {
        RelOp::Le if problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() => {
            (&problem.goal.lhs, &problem.goal.rhs, true)
        }
        RelOp::Ge if problem.goal.rhs.has_radicals() && !problem.goal.lhs.has_radicals() => {
            (&problem.goal.rhs, &problem.goal.lhs, false)
        }
        _ => return None,
    };

    let mut terms = Vec::new();
    flatten_add(upper_side, &mut terms);
    if terms.is_empty() {
        return None;
    }

    // Helper: identify if `rad` equals `v_i^2 + 1` for some `i in 0..3`.
    let match_v2_plus_1 = |rad: &Expr| -> Option<usize> {
        let rp = Poly::from_expr(rad, limits).ok()?;
        for (i, pv) in [&p0, &p1, &p2].iter().enumerate() {
            let target = pv.pow(2, limits).ok()?.add(&Poly::one(), limits).ok()?;
            if rp == target {
                return Some(i);
            }
        }
        None
    };

    enum E2Term {
        Plain(Expr),
        // `coeff_expr * sqrt(v_i^2 + 1)` where `coeff_expr` is rational (possibly `1 / v_i`).
        Direct(Expr, Expr, usize),
        // `numer_expr / sqrt(v_i^2 + 1)` where `numer_expr` is polynomial/rational.
        Recip(Expr, Expr, usize),
    }

    let mut parsed: Vec<E2Term> = Vec::with_capacity(terms.len());
    let mut has_e2_rad = false;
    for t in &terms {
        if !t.has_radicals() {
            parsed.push(E2Term::Plain((*t).clone()));
            continue;
        }
        // Check `sqrt(v_i^2 + 1)` directly, `c * sqrt(...)`, `sqrt(...) / d`, or `p / sqrt(...)`.
        if let Expr::Call(name, args) = t
            && name == "sqrt"
            && args.len() == 1
            && let Some(vi) = match_v2_plus_1(&args[0])
        {
            parsed.push(E2Term::Direct(Expr::int(1), args[0].clone(), vi));
            has_e2_rad = true;
        } else if let Expr::Div(num, den) = t
            && !num.has_radicals()
            && let Expr::Call(name, args) = den.as_ref()
            && name == "sqrt"
            && args.len() == 1
            && let Some(vi) = match_v2_plus_1(&args[0])
        {
            parsed.push(E2Term::Recip(num.as_ref().clone(), args[0].clone(), vi));
            has_e2_rad = true;
        } else if let Expr::Div(num, den) = t
            && !den.has_radicals()
            && let Expr::Call(name, args) = num.as_ref()
            && name == "sqrt"
            && args.len() == 1
            && let Some(vi) = match_v2_plus_1(&args[0])
        {
            parsed.push(E2Term::Direct(
                Expr::mk_div(Expr::int(1), den.as_ref().clone()),
                args[0].clone(),
                vi,
            ));
            has_e2_rad = true;
        } else if let Expr::Mul(a, b) = t {
            if !a.has_radicals()
                && let Expr::Call(name, args) = b.as_ref()
                && name == "sqrt"
                && args.len() == 1
                && let Some(vi) = match_v2_plus_1(&args[0])
            {
                parsed.push(E2Term::Direct(a.as_ref().clone(), args[0].clone(), vi));
                has_e2_rad = true;
            } else if !b.has_radicals()
                && let Expr::Call(name, args) = a.as_ref()
                && name == "sqrt"
                && args.len() == 1
                && let Some(vi) = match_v2_plus_1(&args[0])
            {
                parsed.push(E2Term::Direct(b.as_ref().clone(), args[0].clone(), vi));
                has_e2_rad = true;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    if !has_e2_rad {
        return None;
    }

    // Build upper-bound expression for each term.
    let v_exprs = [
        Expr::Var(v0.clone()),
        Expr::Var(v1.clone()),
        Expr::Var(v2.clone()),
    ];
    let mut bound_terms: Vec<Expr> = Vec::with_capacity(parsed.len());
    for pt in &parsed {
        match pt {
            E2Term::Plain(e) => bound_terms.push(e.clone()),
            E2Term::Direct(coeff, _, vi) => {
                let vj = &v_exprs[(vi + 1) % 3];
                let vk = &v_exprs[(vi + 2) % 3];
                let vi_e = &v_exprs[*vi];
                let ub = if !is_s3 {
                    // Under `xy+yz+zx=1`: `sqrt(x_i^2+1) <= (2*x_i + x_j + x_k) / 2`
                    Expr::mk_div(
                        Expr::mk_add(
                            Expr::mk_mul(Expr::int(2), vi_e.clone()),
                            Expr::mk_add(vj.clone(), vk.clone()),
                        ),
                        Expr::int(2),
                    )
                } else {
                    // Under `x+y+z=xyz`: `sqrt(x_i^2+1) <= (x_i*(x_j+x_k) + 2*x_j*x_k) / (2*x_j*x_k)`
                    let num = Expr::mk_add(
                        Expr::mk_mul(vi_e.clone(), Expr::mk_add(vj.clone(), vk.clone())),
                        Expr::mk_mul(Expr::int(2), Expr::mk_mul(vj.clone(), vk.clone())),
                    );
                    let den = Expr::mk_mul(Expr::int(2), Expr::mk_mul(vj.clone(), vk.clone()));
                    Expr::mk_div(num, den)
                };
                bound_terms.push(Expr::mk_mul(coeff.clone(), ub));
            }
            E2Term::Recip(numer, _, vi) => {
                let vj = &v_exprs[(vi + 1) % 3];
                let vk = &v_exprs[(vi + 2) % 3];
                let vi_e = &v_exprs[*vi];
                let sum_pair = if !is_s3 {
                    // Under `xy+yz+zx=1`: `1/(x_i+x_j) + 1/(x_i+x_k)`
                    let s1 = Expr::mk_div(Expr::int(1), Expr::mk_add(vi_e.clone(), vj.clone()));
                    let s2 = Expr::mk_div(Expr::int(1), Expr::mk_add(vi_e.clone(), vk.clone()));
                    Expr::mk_add(s1, s2)
                } else {
                    // Under `x+y+z=xyz`: `x_j/(x_i+x_j) + x_k/(x_i+x_k)`
                    let s1 = Expr::mk_div(vj.clone(), Expr::mk_add(vi_e.clone(), vj.clone()));
                    let s2 = Expr::mk_div(vk.clone(), Expr::mk_add(vi_e.clone(), vk.clone()));
                    Expr::mk_add(s1, s2)
                };
                bound_terms.push(Expr::mk_mul(
                    Expr::mk_div(numer.clone(), Expr::int(2)),
                    sum_pair,
                ));
            }
        }
    }
    let reduced_upper = bound_terms.into_iter().reduce(Expr::mk_add)?;
    let red_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: if upper_on_lhs {
            Relation {
                lhs: reduced_upper.clone(),
                op: RelOp::Le,
                rhs: lower_side.clone(),
            }
        } else {
            Relation {
                lhs: lower_side.clone(),
                op: RelOp::Ge,
                rhs: reduced_upper.clone(),
            }
        },
    };
    let mut sub_cfg = config.clone();
    sub_cfg.max_multistep_depth = if is_s3 { 1 } else { 0 };
    let red_cert = if let SolveOutcome::Proved(rc) = strategy.solve(&red_prob, &sub_cfg) {
        rc
    } else if is_s3 {
        // Direct pure-L0 proof via `a+b+c = abc |- ab+bc+ca >= 9`:
        // `(ab+bc+ca)*(ab+bc+ca - 9) = (1/2)*sum(ab-bc)^2 + (3/2)*sum(a-b)^2 - 3*(a+b+c)*(a+b+c - abc) >= 0`.
        let mut rb = CertBuilder::new(limits);
        rb.seed_assumptions(&red_prob);
        if !rb.guard_all_denominators(&red_prob.goal.lhs)
            || !rb.guard_all_denominators(&red_prob.goal.rhs)
        {
            return None;
        }
        let (rnl, rdl) = Poly::rational_from_expr(&red_prob.goal.lhs, limits).ok()?;
        let (rnr, rdr) = Poly::rational_from_expr(&red_prob.goal.rhs, limits).ok()?;
        let r_raw = rnl
            .mul(&rdr, limits)
            .ok()?
            .sub(&rnr.mul(&rdl, limits).ok()?, limits)
            .ok()?;
        let r_target = match red_prob.goal.op {
            RelOp::Ge => r_raw,
            RelOp::Le => r_raw.neg(),
            _ => return None,
        };
        let ab = p0.mul(&p1, limits).ok()?;
        let bc = p1.mul(&p2, limits).ok()?;
        let ca = p2.mul(&p0, limits).ok()?;
        let e2_p = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
        let s_p = p0.add(&p1, limits).ok()?.add(&p2, limits).ok()?;
        let abc_p = ab.mul(&p2, limits).ok()?;
        let s3_step = rb.push_step(L0Rule::Assume(e2_idx));

        let sq_e1 = rb.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
        let sq_e2 = rb.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
        let sq_e3 = rb.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
        let sq_e12 = rb.push_step(L0Rule::AddNonNeg(sq_e1, sq_e2));
        let sq_e_all = rb.push_step(L0Rule::AddNonNeg(sq_e12, sq_e3));
        let half_c = rb.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(2),
        )));
        let part_e = rb.push_step(L0Rule::MulNonNeg(half_c, sq_e_all));

        let sq_v1 = rb.push_step(L0Rule::SquareNonNeg(p0.sub(&p1, limits).ok()?.to_expr()));
        let sq_v2 = rb.push_step(L0Rule::SquareNonNeg(p1.sub(&p2, limits).ok()?.to_expr()));
        let sq_v3 = rb.push_step(L0Rule::SquareNonNeg(p2.sub(&p0, limits).ok()?.to_expr()));
        let sq_v12 = rb.push_step(L0Rule::AddNonNeg(sq_v1, sq_v2));
        let sq_v_all = rb.push_step(L0Rule::AddNonNeg(sq_v12, sq_v3));
        let three_half = rb.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(3),
            BigInt::from(2),
        )));
        let part_v = rb.push_step(L0Rule::MulNonNeg(three_half, sq_v_all));
        let base_e2 = rb.push_step(L0Rule::AddNonNeg(part_e, part_v));

        let e2_m_9 = e2_p
            .sub(
                &Poly::constant(BigRational::from_integer(BigInt::from(9))),
                limits,
            )
            .ok()?;
        let neg3_s = s_p.scale(&BigRational::from_integer(BigInt::from(-3 * e2_sign)));
        let prod_e2 = rb.push_step(L0Rule::PolyIdentity {
            target: e2_p.mul(&e2_m_9, limits).ok()?.to_expr(),
            base: Some(base_e2),
            ideal_terms: vec![(neg3_s.to_expr(), s3_step)],
        });
        let e2_pos = rb.prove_pos(&e2_p.to_expr())?;
        let e2_ge_9 = rb.push_step(L0Rule::DivPosFactor {
            product_step: prod_e2,
            pos_factor_step: e2_pos,
            quotient: e2_m_9.to_expr(),
        });

        // Match `r_target == k_fac * (abc * (e2 - 9) - e2 * (a+b+c - abc))` where `k_fac = (rdl * rdr) / (2*abc)`!
        let r_den = rdl.mul(&rdr, limits).ok()?;
        if r_den.num_terms() != 1 {
            return None;
        }
        let (dm, dc) = r_den.terms().iter().next()?;
        let mut k_fac = Poly::constant(dc / BigRational::from_integer(BigInt::from(2)));
        for (v, &e) in dm.powers() {
            let need = if v == v0 || v == v1 || v == v2 { 1 } else { 0 };
            if e < need {
                return None;
            }
            if e > need {
                k_fac = k_fac
                    .mul(&Poly::var(v).pow(e - need, limits).ok()?, limits)
                    .ok()?;
            }
        }
        let k_abc = k_fac.mul(&abc_p, limits).ok()?;
        let k_abc_pos = rb.prove_pos(&k_abc.to_expr())?;
        let main_s = rb.push_step(L0Rule::MulNonNeg(k_abc_pos, e2_ge_9));
        let ideal_q = k_fac
            .mul(&e2_p, limits)
            .ok()?
            .scale(&BigRational::from_integer(BigInt::from(-e2_sign)));
        let r_concl = rb.push_step(L0Rule::PolyIdentity {
            target: r_target.to_expr(),
            base: Some(main_s),
            ideal_terms: vec![(ideal_q.to_expr(), s3_step)],
        });
        let rc = rb.finish(r_concl);
        if verify_proof(&red_prob, &rc, limits).is_ok() {
            rc
        } else {
            return None;
        }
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

        // Lift each distinct `sqrt(v_i^2 + 1) -> __e2r{i}`!
        let mut lift_map: std::collections::BTreeMap<usize, (String, usize, usize)> =
            std::collections::BTreeMap::new();
        for pt in &parsed {
            let (rad, vi) = match pt {
                E2Term::Direct(_, rad, vi) | E2Term::Recip(_, rad, vi) => (rad, *vi),
                E2Term::Plain(_) => continue,
            };
            if lift_map.contains_key(&vi) {
                continue;
            }
            let pos_s = builder.prove_pos(rad)?;
            let rv = format!("__e2r{vi}");
            let lidx = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: rv.clone(),
                radicand: rad.clone(),
                nonneg_step: pos_s,
                degree: 2,
            });
            let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
            let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
            builder.pos_steps.insert(Poly::var(&rv), r_pos);
            builder.nonneg_steps.insert(Poly::var(&rv), r_pos);
            builder
                .denom_guards
                .push((Expr::Call("sqrt".into(), vec![rad.clone()]), r_pos));
            builder.denom_guards.push((Expr::Var(rv.clone()), r_pos));
            lift_map.insert(vi, (rv, r_pos, r_eq));
        }

        // Guard denominators after lifting!
        let mut gl = leaf_prob.goal.lhs.clone();
        let mut gr = leaf_prob.goal.rhs.clone();
        for lift in &builder.radical_lifts {
            gl = gl.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            gr = gr.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
        }
        if !builder.guard_all_denominators(&gl) || !builder.guard_all_denominators(&gr) {
            return None;
        }

        // Splice `leaf_cert` (proves `D_red * (lower_side - reduced_upper) >= 0`).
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
        let e2_step = builder.push_step(L0Rule::Assume(e2_idx));

        // Prove each term's local upper bound `U_k - T_k >= 0` cleared by its denominator `D_k > 0`!
        // Collect `(num_diff_poly, den_poly, den_pos_step, diff_step)` for each radical term.
        let mut local_bounds: Vec<(Poly, Poly, usize, usize)> = Vec::new();
        let pv = [&p0, &p1, &p2];
        for pt in &parsed {
            match pt {
                E2Term::Plain(_) => {}
                E2Term::Direct(coeff, _, vi) => {
                    let (rv, r_pos, r_eq) = &lift_map[vi];
                    let (cn, cd) = Poly::rational_from_expr(coeff, limits).ok()?;
                    let cn_nn = builder.prove_nonneg(&cn.to_expr())?;
                    let cd_pos = builder.prove_pos(&cd.to_expr())?;
                    let pi = pv[*vi];
                    let pj = pv[(vi + 1) % 3];
                    let pk = pv[(vi + 2) % 3];
                    let r_p = Poly::var(rv);
                    if !is_s3 {
                        // `L = 2*x_i + x_j + x_k > 0`, `L^2 - 4*r^2 = (x_j - x_k)^2 - 4*(r^2 - (x_i^2+1)) + 4*(e2 - 1) >= 0`!
                        let lin = pi
                            .scale(&BigRational::from_integer(BigInt::from(2)))
                            .add(pj, limits)
                            .ok()?
                            .add(pk, limits)
                            .ok()?;
                        let lin_pos = builder.prove_pos(&lin.to_expr())?;
                        let two_c = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                            BigInt::from(2),
                        )));
                        let two_r_pos = builder.push_step(L0Rule::MulPos(two_c, *r_pos));
                        let conj_pos = builder.push_step(L0Rule::AddNonNeg(lin_pos, two_r_pos));
                        let sq_jk = builder
                            .push_step(L0Rule::SquareNonNeg(pj.sub(pk, limits).ok()?.to_expr()));
                        let l_m_2r = lin
                            .sub(
                                &r_p.scale(&BigRational::from_integer(BigInt::from(2))),
                                limits,
                            )
                            .ok()?;
                        let l_p_2r = lin
                            .add(
                                &r_p.scale(&BigRational::from_integer(BigInt::from(2))),
                                limits,
                            )
                            .ok()?;
                        let prod_step = builder.push_step(L0Rule::PolyIdentity {
                            target: l_p_2r.mul(&l_m_2r, limits).ok()?.to_expr(),
                            base: Some(sq_jk),
                            ideal_terms: vec![
                                (Expr::int(-4), *r_eq),
                                (Expr::int(4 * e2_sign), e2_step),
                            ],
                        });
                        let diff_base = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_step,
                            pos_factor_step: conj_pos,
                            quotient: l_m_2r.to_expr(),
                        });
                        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                            BigInt::from(1),
                            BigInt::from(2),
                        )));
                        let cn_half = builder.push_step(L0Rule::MulNonNeg(cn_nn, half));
                        let term_s = builder.push_step(L0Rule::MulNonNeg(cn_half, diff_base));
                        let num_p = cn
                            .mul(&l_m_2r, limits)
                            .ok()?
                            .scale(&BigRational::new(BigInt::from(1), BigInt::from(2)));
                        local_bounds.push((num_p, cd.clone(), cd_pos, term_s));
                    } else {
                        let pjk = pj.mul(pk, limits).ok()?;
                        let pjk_pos = builder.prove_pos(&pjk.to_expr())?;
                        let u_num = pi
                            .mul(&pj.add(pk, limits).ok()?, limits)
                            .ok()?
                            .add(
                                &pjk.scale(&BigRational::from_integer(BigInt::from(2))),
                                limits,
                            )
                            .ok()?;
                        let u_num_pos = builder.prove_pos(&u_num.to_expr())?;
                        let two_jk_r = pjk
                            .mul(&r_p, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(BigInt::from(2)));
                        let two_c = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                            BigInt::from(2),
                        )));
                        let two_jk_pos = builder.push_step(L0Rule::MulPos(two_c, pjk_pos));
                        let two_jk_r_pos = builder.push_step(L0Rule::MulPos(two_jk_pos, *r_pos));
                        let conj_pos =
                            builder.push_step(L0Rule::AddNonNeg(u_num_pos, two_jk_r_pos));
                        let sq_term = builder.push_step(L0Rule::SquareNonNeg(
                            pi.mul(&pj.sub(pk, limits).ok()?, limits).ok()?.to_expr(),
                        ));
                        let diff_p = u_num.sub(&two_jk_r, limits).ok()?;
                        let conj_p = u_num.add(&two_jk_r, limits).ok()?;
                        let neg4_jk2 = pjk
                            .pow(2, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(BigInt::from(-4)));
                        let s3_mult = pi
                            .mul(&pjk, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(BigInt::from(4 * e2_sign)));
                        let prod_step = builder.push_step(L0Rule::PolyIdentity {
                            target: conj_p.mul(&diff_p, limits).ok()?.to_expr(),
                            base: Some(sq_term),
                            ideal_terms: vec![
                                (neg4_jk2.to_expr(), *r_eq),
                                (s3_mult.to_expr(), e2_step),
                            ],
                        });
                        let diff_base = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_step,
                            pos_factor_step: conj_pos,
                            quotient: diff_p.to_expr(),
                        });
                        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                            BigInt::from(1),
                            BigInt::from(2),
                        )));
                        let cn_half = builder.push_step(L0Rule::MulNonNeg(cn_nn, half));
                        let term_s = builder.push_step(L0Rule::MulNonNeg(cn_half, diff_base));
                        let num_p = cn
                            .mul(&diff_p, limits)
                            .ok()?
                            .scale(&BigRational::new(BigInt::from(1), BigInt::from(2)));
                        let den_p = cd.mul(&pjk, limits).ok()?;
                        let den_pos = builder.push_step(L0Rule::MulPos(cd_pos, pjk_pos));
                        local_bounds.push((num_p, den_p, den_pos, term_s));
                    }
                }
                E2Term::Recip(numer, _, vi) => {
                    let (rv, r_pos, r_eq) = &lift_map[vi];
                    let (nn, nd) = Poly::rational_from_expr(numer, limits).ok()?;
                    let nn_nn = builder.prove_nonneg(&nn.to_expr())?;
                    let nd_pos = builder.prove_pos(&nd.to_expr())?;
                    let pi = pv[*vi];
                    let pj = pv[(vi + 1) % 3];
                    let pk = pv[(vi + 2) % 3];
                    let r_p = Poly::var(rv);
                    let sum_ij = pi.add(pj, limits).ok()?;
                    let sum_ik = pi.add(pk, limits).ok()?;
                    let sum_ij_pos = builder.prove_pos(&sum_ij.to_expr())?;
                    let sum_ik_pos = builder.prove_pos(&sum_ik.to_expr())?;
                    let prod_ijk = sum_ij.mul(&sum_ik, limits).ok()?;
                    let prod_ijk_pos = builder.push_step(L0Rule::MulPos(sum_ij_pos, sum_ik_pos));
                    if !is_s3 {
                        let lin = sum_ij.add(&sum_ik, limits).ok()?;
                        let lin_pos = builder.push_step(L0Rule::AddNonNeg(sum_ij_pos, sum_ik_pos));
                        let sq_jk = builder
                            .push_step(L0Rule::SquareNonNeg(pj.sub(pk, limits).ok()?.to_expr()));
                        let base_s = builder.push_step(L0Rule::MulNonNeg(prod_ijk_pos, sq_jk));
                        let lin_r = lin.mul(&r_p, limits).ok()?;
                        let two_prod = prod_ijk.scale(&BigRational::from_integer(BigInt::from(2)));
                        let diff_p = lin_r.sub(&two_prod, limits).ok()?;
                        let conj_p = lin_r.add(&two_prod, limits).ok()?;
                        let lin_r_pos = builder.push_step(L0Rule::MulPos(lin_pos, *r_pos));
                        let two_s = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                            BigInt::from(2),
                        )));
                        let two_prod_pos = builder.push_step(L0Rule::MulPos(two_s, prod_ijk_pos));
                        let conj_pos =
                            builder.push_step(L0Rule::AddNonNeg(lin_r_pos, two_prod_pos));
                        let lin2 = lin.pow(2, limits).ok()?;
                        let prod_step = builder.push_step(L0Rule::PolyIdentity {
                            target: conj_p.mul(&diff_p, limits).ok()?.to_expr(),
                            base: Some(base_s),
                            ideal_terms: vec![
                                (lin2.to_expr(), *r_eq),
                                (
                                    lin2.scale(&BigRational::from_integer(BigInt::from(-e2_sign)))
                                        .to_expr(),
                                    e2_step,
                                ),
                            ],
                        });
                        let diff_s = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_step,
                            pos_factor_step: conj_pos,
                            quotient: diff_p.to_expr(),
                        });
                        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                            BigInt::from(1),
                            BigInt::from(2),
                        )));
                        let nn_half = builder.push_step(L0Rule::MulNonNeg(nn_nn, half));
                        let term_s = builder.push_step(L0Rule::MulNonNeg(nn_half, diff_s));
                        let num_p = nn
                            .mul(&diff_p, limits)
                            .ok()?
                            .scale(&BigRational::new(BigInt::from(1), BigInt::from(2)));
                        let den_p = nd.mul(&r_p, limits).ok()?.mul(&prod_ijk, limits).ok()?;
                        let nd_r_pos = builder.push_step(L0Rule::MulPos(nd_pos, *r_pos));
                        let den_pos = builder.push_step(L0Rule::MulPos(nd_r_pos, prod_ijk_pos));
                        local_bounds.push((num_p, den_p, den_pos, term_s));
                    } else {
                        let pjk = pj.mul(pk, limits).ok()?;
                        let pjk_pos = builder.prove_pos(&pjk.to_expr())?;
                        let u_num = pi
                            .mul(&pj.add(pk, limits).ok()?, limits)
                            .ok()?
                            .add(
                                &pjk.scale(&BigRational::from_integer(BigInt::from(2))),
                                limits,
                            )
                            .ok()?;
                        let u_num_pos = builder.prove_pos(&u_num.to_expr())?;
                        let sq_term = builder.push_step(L0Rule::SquareNonNeg(
                            pi.mul(&pj.sub(pk, limits).ok()?, limits).ok()?.to_expr(),
                        ));
                        let base_s = builder.push_step(L0Rule::MulNonNeg(prod_ijk_pos, sq_term));
                        let ur = u_num.mul(&r_p, limits).ok()?;
                        let two_prod = prod_ijk.scale(&BigRational::from_integer(BigInt::from(2)));
                        let diff_p = ur.sub(&two_prod, limits).ok()?;
                        let conj_p = ur.add(&two_prod, limits).ok()?;
                        let ur_pos = builder.push_step(L0Rule::MulPos(u_num_pos, *r_pos));
                        let two_s = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                            BigInt::from(2),
                        )));
                        let two_prod_pos = builder.push_step(L0Rule::MulPos(two_s, prod_ijk_pos));
                        let conj_pos = builder.push_step(L0Rule::AddNonNeg(ur_pos, two_prod_pos));
                        let u2 = u_num.pow(2, limits).ok()?;
                        let eq_r_mult = pjk.mul(&u2, limits).ok()?;
                        let eq_s3_mult = pi
                            .mul(&u2, limits)
                            .ok()?
                            .scale(&BigRational::from_integer(BigInt::from(-e2_sign)));
                        let full_fac = pjk.mul(&conj_p, limits).ok()?;
                        let full_fac_pos = builder.push_step(L0Rule::MulPos(pjk_pos, conj_pos));
                        let prod_step = builder.push_step(L0Rule::PolyIdentity {
                            target: full_fac.mul(&diff_p, limits).ok()?.to_expr(),
                            base: Some(base_s),
                            ideal_terms: vec![
                                (eq_r_mult.to_expr(), *r_eq),
                                (eq_s3_mult.to_expr(), e2_step),
                            ],
                        });
                        let diff_s = builder.push_step(L0Rule::DivPosFactor {
                            product_step: prod_step,
                            pos_factor_step: full_fac_pos,
                            quotient: diff_p.to_expr(),
                        });
                        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                            BigInt::from(1),
                            BigInt::from(2),
                        )));
                        let nn_half = builder.push_step(L0Rule::MulNonNeg(nn_nn, half));
                        let term_s = builder.push_step(L0Rule::MulNonNeg(nn_half, diff_s));
                        let num_p = nn
                            .mul(&diff_p, limits)
                            .ok()?
                            .scale(&BigRational::new(BigInt::from(1), BigInt::from(2)));
                        let den_p = nd.mul(&r_p, limits).ok()?.mul(&prod_ijk, limits).ok()?;
                        let nd_r_pos = builder.push_step(L0Rule::MulPos(nd_pos, *r_pos));
                        let den_pos = builder.push_step(L0Rule::MulPos(nd_r_pos, prod_ijk_pos));
                        local_bounds.push((num_p, den_p, den_pos, term_s));
                    }
                }
            }
        }

        // Combine `red_s` (whose cleared denominator is `d_red * d_low`) and all `local_bounds`!
        let (_, d_red) = Poly::rational_from_expr(&reduced_upper, limits).ok()?;
        let (_, d_low) = Poly::rational_from_expr(lower_side, limits).ok()?;
        let d_red_pos = builder.prove_pos(&d_red.to_expr())?;
        let d_low_pos = builder.prove_pos(&d_low.to_expr())?;
        let mut common_den = d_red.mul(&d_low, limits).ok()?;
        let mut common_pos = builder.push_step(L0Rule::MulPos(d_red_pos, d_low_pos));

        // Add each local bound `(num_k / den_k)` to `red_s / (d_red * d_low)`!
        let mut cur_step = red_s;
        for (_, den_k, den_k_pos, step_k) in &local_bounds {
            let t1 = builder.push_step(L0Rule::MulNonNeg(cur_step, *den_k_pos));
            let t2 = builder.push_step(L0Rule::MulNonNeg(*step_k, common_pos));
            cur_step = builder.push_step(L0Rule::AddNonNeg(t1, t2));
            common_den = common_den.mul(den_k, limits).ok()?;
            common_pos = builder.push_step(L0Rule::MulPos(common_pos, *den_k_pos));
        }

        // Target cleared polynomial of `leaf_prob`:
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
        let goal_den = gdl.mul(&gdr, limits).ok()?;
        // `cur_step` proves `(common_den / goal_den) * goal_target >= 0`, or multiply by `goal_den` and divide by `common_den`!
        let goal_den_pos = builder.prove_pos(&goal_den.to_expr())?;
        let scaled_cur = builder.push_step(L0Rule::MulNonNeg(cur_step, goal_den_pos));
        let expected = common_den.mul(&goal_target, limits).ok()?;
        let pid = builder.push_step(L0Rule::PolyIdentity {
            target: expected.to_expr(),
            base: Some(scaled_cur),
            ideal_terms: vec![],
        });
        let concl = builder.push_step(L0Rule::DivPosFactor {
            product_step: pid,
            pos_factor_step: common_pos,
            quotient: goal_target.to_expr(),
        });
        let cert = builder.finish(concl);
        if verify_proof(leaf_prob, &cert, limits).is_ok() {
            return Some(cert);
        }
        None
    })
}
