use super::*;

/// Factor a polynomial `p` into `(leading_coeff, {monic_factor -> multiplicity})`,
/// extracting monomial GCDs and simple 2/3-variable linear factors (`u + v`, `u - v`, `u + 1`, `u - 1`).
fn canonicalize_poly_factors(
    p: &Poly,
    limits: PolyLimits,
) -> Option<(BigRational, BTreeMap<Poly, u32>)> {
    if p.is_zero() {
        return None;
    }
    let mut factors: BTreeMap<Poly, u32> = BTreeMap::new();

    // Strip monomial GCD across all terms of `p`.
    let mut min_exps: BTreeMap<String, u32> = BTreeMap::new();
    let mut first = true;
    for m in p.terms().keys() {
        if first {
            for (v, &e) in m.powers() {
                if e > 0 {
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

    let mut rem = if min_exps.is_empty() {
        p.clone()
    } else {
        let mut stripped = Poly::zero();
        for (m, c) in p.terms() {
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
            let mp = monomial_to_poly(&sm, limits)?;
            stripped = stripped.add(&mp.scale(c), limits).ok()?;
        }
        for (v, e) in min_exps {
            *factors.entry(Poly::var(&v)).or_insert(0) += e;
        }
        stripped
    };

    if let Some(c) = rem.as_constant() {
        if c.is_zero() {
            return None;
        }
        return Some((c, factors));
    }

    // Extract leading coefficient to make `rem` monic.
    let (_, lc) = rem.terms().iter().next_back()?;
    if lc.is_zero() {
        return None;
    }
    let scale = lc.clone();
    rem = rem.scale(&scale.recip());

    // Quick factorization of degree 2-3 polynomials in <= 3 vars by linear factors `u ± v` or `u ± 1`
    // (e.g., `a^2 + a*b + a*c + b*c = (a + b)*(a + c)`).
    if (2..=3).contains(&rem.degree()) && rem.num_terms() >= 3 {
        let vars: Vec<String> = rem.to_expr().free_vars().into_iter().collect();
        if vars.len() <= 3 {
            let mut lin_cands: Vec<Poly> = Vec::new();
            for i in 0..vars.len() {
                if let Ok(vp1) = Poly::var(&vars[i]).add(&Poly::one(), limits) {
                    lin_cands.push(vp1);
                }
                if let Ok(vm1) = Poly::var(&vars[i]).sub(&Poly::one(), limits) {
                    lin_cands.push(vm1);
                }
                for j in (i + 1)..vars.len() {
                    if let Ok(sum) = Poly::var(&vars[i]).add(&Poly::var(&vars[j]), limits) {
                        lin_cands.push(sum);
                    }
                    if let Ok(diff) = Poly::var(&vars[i]).sub(&Poly::var(&vars[j]), limits) {
                        lin_cands.push(diff);
                    }
                }
            }
            for cand in lin_cands {
                while rem.degree() >= 2
                    && let Some(q) = crate::constraint_homog::exact_poly_div(&rem, &cand, limits)
                {
                    let (_, clc) = cand.terms().iter().next_back()?;
                    let c_monic = cand.scale(&clc.recip());
                    *factors.entry(c_monic).or_insert(0) += 1;
                    rem = q.scale(clc);
                }
            }
            if let Some(c) = rem.as_constant() {
                return if c.is_zero() {
                    None
                } else {
                    Some((scale * c, factors))
                };
            }
            let (_, rlc) = rem.terms().iter().next_back()?;
            let total_scale = scale * rlc;
            let monic_rem = rem.scale(&rlc.recip());
            *factors.entry(monic_rem).or_insert(0) += 1;
            return Some((total_scale, factors));
        }
    }

    *factors.entry(rem).or_insert(0) += 1;
    Some((scale, factors))
}

/// Syntactically factor a denominator-free polynomial expression into `(scale, factor_multiset)`.
fn factor_poly_expr(expr: &Expr, limits: PolyLimits) -> Option<(BigRational, BTreeMap<Poly, u32>)> {
    match expr {
        Expr::Mul(a, b) => {
            let (sa, mut fa) = factor_poly_expr(a, limits)?;
            let (sb, fb) = factor_poly_expr(b, limits)?;
            for (k, v) in fb {
                *fa.entry(k).or_insert(0) += v;
            }
            Some((sa * sb, fa))
        }
        Expr::Neg(inner) => {
            let (s, f) = factor_poly_expr(inner, limits)?;
            Some((-s, f))
        }
        Expr::Pow(base, exp) => {
            let ep = Poly::from_expr(exp, limits).ok()?;
            let c = ep.as_constant()?;
            if !c.is_integer() || c.is_negative() {
                return None;
            }
            let e = c.numer().to_u32()?;
            if e == 0 {
                return Some((BigRational::one(), BTreeMap::new()));
            }
            let (s, f) = factor_poly_expr(base, limits)?;
            let ei = i32::try_from(e).ok()?;
            let s_pow = s.pow(ei);
            let mut out = BTreeMap::new();
            for (k, v) in f {
                out.insert(k, v.checked_mul(e)?);
            }
            Some((s_pow, out))
        }
        _ => {
            let p = Poly::from_expr(expr, limits).ok()?;
            canonicalize_poly_factors(&p, limits)
        }
    }
}

#[derive(Clone)]
struct FactoredRational {
    num: Poly,
    den_factors: BTreeMap<Poly, u32>,
}

fn poly_from_factors(factors: &BTreeMap<Poly, u32>, limits: PolyLimits) -> Option<Poly> {
    let mut acc = Poly::one();
    for (f, &e) in factors {
        if e > 0 {
            let fp = f.pow(e, limits).ok()?;
            acc = acc.mul(&fp, limits).ok()?;
        }
    }
    Some(acc)
}

/// Convert a rational expression into `(num, den_factor_multiset)` using exact factor-multiset LCM
/// across additive branches so repeated denominator factors never blow up polynomial degree.
fn factored_rational_from_expr(expr: &Expr, limits: PolyLimits) -> Option<FactoredRational> {
    match expr {
        Expr::Num(r) => Some(FactoredRational {
            num: Poly::constant(r.clone()),
            den_factors: BTreeMap::new(),
        }),
        Expr::Var(v) => Some(FactoredRational {
            num: Poly::var(v),
            den_factors: BTreeMap::new(),
        }),
        Expr::Neg(inner) => {
            let mut fr = factored_rational_from_expr(inner, limits)?;
            fr.num = fr.num.neg();
            Some(fr)
        }
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let fr1 = factored_rational_from_expr(a, limits)?;
            let fr2 = factored_rational_from_expr(b, limits)?;
            let mut lcm = fr1.den_factors.clone();
            for (f, &e) in &fr2.den_factors {
                let entry = lcm.entry(f.clone()).or_insert(0);
                if e > *entry {
                    *entry = e;
                }
            }
            let mut diff1 = BTreeMap::new();
            let mut diff2 = BTreeMap::new();
            for (f, &le) in &lcm {
                let e1 = fr1.den_factors.get(f).copied().unwrap_or(0);
                let e2 = fr2.den_factors.get(f).copied().unwrap_or(0);
                if le > e1 {
                    diff1.insert(f.clone(), le - e1);
                }
                if le > e2 {
                    diff2.insert(f.clone(), le - e2);
                }
            }
            let m1 = poly_from_factors(&diff1, limits)?;
            let m2 = poly_from_factors(&diff2, limits)?;
            let lhs = fr1.num.mul(&m1, limits).ok()?;
            let rhs = fr2.num.mul(&m2, limits).ok()?;
            let num = if matches!(expr, Expr::Add(_, _)) {
                lhs.add(&rhs, limits).ok()?
            } else {
                lhs.sub(&rhs, limits).ok()?
            };
            Some(FactoredRational {
                num,
                den_factors: lcm,
            })
        }
        Expr::Mul(a, b) => {
            let fr1 = factored_rational_from_expr(a, limits)?;
            let mut fr2 = factored_rational_from_expr(b, limits)?;
            let num = fr1.num.mul(&fr2.num, limits).ok()?;
            for (f, e) in fr1.den_factors {
                *fr2.den_factors.entry(f).or_insert(0) += e;
            }
            Some(FactoredRational {
                num,
                den_factors: fr2.den_factors,
            })
        }
        Expr::Div(a, b) => {
            let fr1 = factored_rational_from_expr(a, limits)?;
            if b.denominators().is_empty() {
                let (scale, bf) = factor_poly_expr(b, limits)?;
                if scale.is_zero() {
                    return None;
                }
                let mut den_factors = fr1.den_factors;
                for (f, e) in bf {
                    *den_factors.entry(f).or_insert(0) += e;
                }
                return Some(FactoredRational {
                    num: fr1.num.scale(&scale.recip()),
                    den_factors,
                });
            }
            let fr2 = factored_rational_from_expr(b, limits)?;
            let (scale, n2f) = canonicalize_poly_factors(&fr2.num, limits)?;
            if scale.is_zero() {
                return None;
            }
            let mut num = fr1.num.scale(&scale.recip());
            let mut den_factors = fr1.den_factors;
            for (f, e) in n2f {
                *den_factors.entry(f).or_insert(0) += e;
            }
            // Multiply numerator by `fr2.den_factors`, canceling any shared factors with `den_factors`.
            let mut extra_num = BTreeMap::new();
            for (f, e) in fr2.den_factors {
                if let Some(de) = den_factors.get_mut(&f) {
                    let cancel = (*de).min(e);
                    *de -= cancel;
                    if *de == 0 {
                        den_factors.remove(&f);
                    }
                    if e > cancel {
                        extra_num.insert(f, e - cancel);
                    }
                } else {
                    extra_num.insert(f, e);
                }
            }
            let mul_num = poly_from_factors(&extra_num, limits)?;
            num = num.mul(&mul_num, limits).ok()?;
            Some(FactoredRational { num, den_factors })
        }
        Expr::Pow(base, exp) => {
            let ep = Poly::from_expr(exp, limits).ok()?;
            let c = ep.as_constant()?;
            if !c.is_integer() {
                return None;
            }
            let abs_e = c.numer().abs().to_u32()?;
            let fr = factored_rational_from_expr(base, limits)?;
            if c.is_negative() {
                let (scale, nf) = canonicalize_poly_factors(&fr.num, limits)?;
                if scale.is_zero() {
                    return None;
                }
                let ei = i32::try_from(abs_e).ok()?;
                let den_num = poly_from_factors(&fr.den_factors, limits)?
                    .pow(abs_e, limits)
                    .ok()?;
                let mut den_factors = BTreeMap::new();
                for (f, e) in nf {
                    den_factors.insert(f, e.checked_mul(abs_e)?);
                }
                Some(FactoredRational {
                    num: den_num.scale(&scale.pow(ei).recip()),
                    den_factors,
                })
            } else {
                let num = fr.num.pow(abs_e, limits).ok()?;
                let mut den_factors = BTreeMap::new();
                for (f, e) in fr.den_factors {
                    den_factors.insert(f, e.checked_mul(abs_e)?);
                }
                Some(FactoredRational { num, den_factors })
            }
        }
        Expr::Call(_, _) => None,
    }
}

/// Prove strict positivity of `p` or `-p` in `builder`, including monic rescalings of known
/// `builder.pos_steps`. Returns `Some((pos_poly, step_id, negated))` where `pos_poly > 0`.
fn prove_strict_factor_sign(
    builder: &mut proof::CertBuilder,
    p: &Poly,
    limits: PolyLimits,
) -> Option<(Poly, usize, bool)> {
    if let Some(s) = builder.prove_pos(&p.to_expr()) {
        return Some((p.clone(), s, false));
    }
    let neg_p = p.neg();
    if let Some(s) = builder.prove_pos(&neg_p.to_expr()) {
        return Some((neg_p, s, true));
    }
    // Check if any already-proved positive polynomial is a nonzero scalar multiple of `p`.
    let (_, plc) = p.terms().iter().next_back()?;
    let existing: Vec<(Poly, usize)> = builder
        .pos_steps
        .iter()
        .map(|(q, &s)| (q.clone(), s))
        .collect();
    for (q, q_step) in existing {
        if q.num_terms() != p.num_terms() || q.degree() != p.degree() {
            continue;
        }
        let Some((_, qlc)) = q.terms().iter().next_back() else {
            continue;
        };
        let ratio = qlc / plc;
        if ratio.is_zero() {
            continue;
        }
        if p.scale(&ratio) == q {
            let abs_inv = ratio.abs().recip();
            let c_step = builder.push_step(L0Rule::ConstPos(abs_inv));
            let mul_step = builder.push_step(L0Rule::MulPos(c_step, q_step));
            let target = if ratio.is_positive() {
                p.clone()
            } else {
                neg_p.clone()
            };
            let id_step = builder.push_step(L0Rule::PolyIdentity {
                target: target.to_expr(),
                base: Some(mul_step),
                ideal_terms: vec![],
            });
            let _ = limits;
            builder.pos_steps.insert(target.clone(), id_step);
            return Some((target, id_step, ratio.is_negative()));
        }
    }
    None
}

/// Strip redundant polynomial denominator factors produced by naive `Poly::rational_from_expr`
/// clearing (using exact factor-multiset LCM across `lifted_lhs` and `lifted_rhs`), returning
/// `(reduced_target, Some(pos_factor_step))` such that `raw_target == pos_factor * reduced_target`
/// with `pos_factor > 0` certified in pure L0.
pub(crate) fn strip_lcm_excess_factor(
    builder: &mut proof::CertBuilder,
    lifted_lhs: &Expr,
    lifted_rhs: &Expr,
    d1: &Poly,
    d2: &Poly,
    raw_target: &Poly,
    limits: PolyLimits,
) -> (Poly, Option<usize>) {
    let Ok(d_naive) = d1.mul(d2, limits) else {
        return (raw_target.clone(), None);
    };
    if d_naive.degree() <= 1 {
        return (raw_target.clone(), None);
    }
    let Some(fr_l) = factored_rational_from_expr(lifted_lhs, limits) else {
        return (raw_target.clone(), None);
    };
    let Some(fr_r) = factored_rational_from_expr(lifted_rhs, limits) else {
        return (raw_target.clone(), None);
    };
    let mut lcm_factors = fr_l.den_factors.clone();
    for (f, &e) in &fr_r.den_factors {
        let entry = lcm_factors.entry(f.clone()).or_insert(0);
        if e > *entry {
            *entry = e;
        }
    }
    let Some(den_lcm) = poly_from_factors(&lcm_factors, limits) else {
        return (raw_target.clone(), None);
    };
    if den_lcm.degree() >= d_naive.degree() {
        return (raw_target.clone(), None);
    }
    let Some(excess) = crate::constraint_homog::exact_poly_div(&d_naive, &den_lcm, limits) else {
        return (raw_target.clone(), None);
    };
    let Some(target_lcm) = crate::constraint_homog::exact_poly_div(raw_target, &excess, limits)
    else {
        return (raw_target.clone(), None);
    };

    // Collect candidate signed factors from both sides' denominators and known positive polynomials.
    let mut cand_polys: BTreeSet<Poly> = BTreeSet::new();
    for f in fr_l
        .den_factors
        .keys()
        .chain(fr_r.den_factors.keys())
        .chain(builder.pos_steps.keys())
    {
        if f.degree() >= 1 {
            cand_polys.insert(f.clone());
        }
    }
    for v in excess.to_expr().free_vars() {
        cand_polys.insert(Poly::var(&v));
    }

    // Factor `excess` completely over strictly-signed factors in `cand_polys`.
    let mut rem = excess.clone();
    let mut used_steps: Vec<(Poly, usize)> = Vec::new();
    let mut excess_is_neg = false;
    let mut signed_cands: Vec<(Poly, Poly, usize, bool)> = Vec::new();
    for f in cand_polys {
        if let Some((pos_f, step, neg)) = prove_strict_factor_sign(builder, &f, limits) {
            signed_cands.push((f, pos_f, step, neg));
        }
    }
    // Prefer higher-degree factors first so composite guarded factors match cleanly.
    signed_cands.sort_by_key(|a| std::cmp::Reverse(a.0.degree()));

    for (f, pos_f, step, is_neg) in &signed_cands {
        while rem.degree() >= f.degree()
            && let Some(q) = crate::constraint_homog::exact_poly_div(&rem, f, limits)
        {
            rem = q;
            used_steps.push((pos_f.clone(), *step));
            if *is_neg {
                excess_is_neg = !excess_is_neg;
            }
        }
        if rem.degree() == 0 {
            break;
        }
    }
    let Some(c_rem) = rem.as_constant() else {
        return (raw_target.clone(), None);
    };
    if c_rem.is_zero() {
        return (raw_target.clone(), None);
    }
    let c_abs = if c_rem.is_negative() {
        excess_is_neg = !excess_is_neg;
        -c_rem
    } else {
        c_rem
    };

    let mut pos_poly = Poly::one();
    let mut pos_step: Option<usize> = None;
    for (pf, ps) in used_steps {
        let Ok(next_p) = pos_poly.mul(&pf, limits) else {
            return (raw_target.clone(), None);
        };
        pos_poly = next_p;
        pos_step = Some(match pos_step {
            None => ps,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, ps)),
        });
    }
    if !c_abs.is_one() {
        let c_step = builder.push_step(L0Rule::ConstPos(c_abs.clone()));
        pos_poly = pos_poly.scale(&c_abs);
        pos_step = Some(match pos_step {
            None => c_step,
            Some(prev) => builder.push_step(L0Rule::MulPos(prev, c_step)),
        });
    }

    let signed_target = if excess_is_neg {
        target_lcm.neg()
    } else {
        target_lcm
    };
    // Exact verification that `pos_poly * signed_target == raw_target`.
    if pos_poly.mul(&signed_target, limits).ok().as_ref() != Some(raw_target) {
        return (raw_target.clone(), None);
    }
    (signed_target, pos_step)
}

/// Reduce `poly` modulo any single-monomial equality constraint `c1 * M + c0 = 0` (`deg(M) >= 2`, `c0 != 0`),
/// e.g. `a*b*c - 1 = 0` or `a*b*c*d - 1 = 0`.
/// Returns `(reduced, ideal_terms)` such that `poly - reduced == sum_i q_i * eq_i` EXACTLY!
pub(super) fn reduce_mod_monomial_eqs(
    poly: &Poly,
    eq_constraints: &[(Poly, usize)],
    limits: PolyLimits,
) -> (Poly, Vec<(Poly, usize)>) {
    let mut cur = poly.clone();
    let mut ideal_terms: Vec<(Poly, usize)> = Vec::new();

    for (eq_p, eq_step) in eq_constraints {
        if eq_p.num_terms() != 2 || eq_p.degree() < 2 {
            continue;
        }
        let Some(c0) = eq_p.terms().get(&Monomial::one()).cloned() else {
            continue;
        };
        if c0.is_zero() {
            continue;
        }
        let Some((m_mon, c1)) = eq_p.terms().iter().find(|(m, _)| **m != Monomial::one()) else {
            continue;
        };
        if c1.is_zero() || m_mon.degree() < 2 {
            continue;
        }
        // `eq_p = c1 * M + c0 = c1 * (M - K)` where `K = -c0 / c1`.
        let k_val = -&c0 / c1;
        let mut quot = Poly::zero();
        let mut changed = true;
        let mut guard = 0usize;
        while changed && guard < 16 {
            changed = false;
            guard += 1;
            let mut next_poly = Poly::zero();
            let mut ok = true;
            for (tm, tc) in cur.terms() {
                if let Some(rem_m) = monomial_div(tm, m_mon) {
                    changed = true;
                    if let Some(rem_p) = monomial_to_poly(&rem_m, limits) {
                        let q_add = rem_p.scale(&(tc / c1));
                        let r_add = rem_p.scale(&(tc * &k_val));
                        if let (Ok(nq), Ok(np)) =
                            (quot.add(&q_add, limits), next_poly.add(&r_add, limits))
                        {
                            quot = nq;
                            next_poly = np;
                        } else {
                            ok = false;
                            break;
                        }
                    } else {
                        ok = false;
                        break;
                    }
                } else if let Some(tp) = monomial_to_poly(tm, limits) {
                    if let Ok(np) = next_poly.add(&tp.scale(tc), limits) {
                        next_poly = np;
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                return (poly.clone(), Vec::new());
            }
            if changed {
                cur = next_poly;
            }
        }
        if !quot.is_zero() {
            ideal_terms.push((quot, *eq_step));
        }
    }
    (cur, ideal_terms)
}

/// Exact monomial division `a / b`, returning `Some(a / b)` if `b` divides `a`.
pub(super) fn monomial_div_pub(a: &Monomial, b: &Monomial) -> Option<Monomial> {
    monomial_div(a, b)
}

/// Exact monomial division `a / b`, returning `Some(a / b)` if `b` divides `a`.
fn monomial_div(a: &Monomial, b: &Monomial) -> Option<Monomial> {
    let mut out = a.powers().clone();
    for (v, &eb) in b.powers() {
        let ea = *out.get(v)?;
        if ea < eb {
            return None;
        }
        if ea == eb {
            out.remove(v);
        } else {
            out.insert(v.clone(), ea - eb);
        }
    }
    Some(Monomial::from_powers(out))
}

/// Detect a homogeneous positive sum/product equality constraint `S = K` (`K > 0`) of degree `d_eq` in {1, 2, 3}
/// (e.g. `a + b + c = 1`, `a^2 + b^2 + c^2 = 3`, `a*b + b*c + c*a = 1`, `a*b*c = 1`).
/// Returns `(S, d_eq, K, eq_step, sign)` where `eq_poly = sign * (S - K)`.
pub(super) fn detect_homog_sum_eq(
    eq_constraints: &[(Poly, usize)],
    limits: PolyLimits,
) -> Option<(Poly, u32, BigRational, usize, BigRational)> {
    for target_deg in [1u32, 2u32, 3u32] {
        for (eq_p, eq_step) in eq_constraints {
            if eq_p.degree() != target_deg {
                continue;
            }
            let const_c = eq_p
                .terms()
                .get(&Monomial::one())
                .cloned()
                .unwrap_or_else(BigRational::zero);
            if const_c.is_zero() {
                continue;
            }
            let (sign, norm_p, k_val) = if const_c.is_negative() {
                (BigRational::one(), eq_p.clone(), -const_c)
            } else {
                (-BigRational::one(), eq_p.neg(), const_c)
            };
            let s_poly = norm_p.add(&Poly::constant(k_val.clone()), limits).ok()?;
            if s_poly.is_homogeneous() == Some(target_deg)
                && s_poly.terms().values().all(Signed::is_positive)
            {
                return Some((s_poly, target_deg, k_val, *eq_step, sign));
            }
        }
    }
    None
}

/// Homogenize `target` using `S = K` (degree `d_eq` in {1, 2}, where `eq_poly = sign * (S - K) = 0`),
/// returning `(homog_target, ideal_quotient)` such that
/// `target - homog_target == ideal_quotient * eq_poly` EXACTLY!
pub(super) fn homogenize_with_homog_eq(
    target: &Poly,
    s_poly: &Poly,
    d_eq: u32,
    k_val: &BigRational,
    eq_sign: &BigRational,
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    let max_d = target.degree();
    if max_d == 0 || target.is_homogeneous().is_some() {
        return None;
    }
    for m in target.terms().keys() {
        if !(max_d - m.degree()).is_multiple_of(d_eq) {
            return None;
        }
    }
    let u_poly = s_poly.scale(&k_val.recip());
    let mut homog = Poly::zero();
    let mut quotient = Poly::zero();
    let inv_k_signed = eq_sign / k_val;

    for (m, c) in target.terms() {
        let d = m.degree();
        let term_p = monomial_to_poly(m, limits)?.scale(c);
        if d == max_d {
            homog = homog.add(&term_p, limits).ok()?;
            continue;
        }
        let steps = (max_d - d) / d_eq;
        let u_pow = u_poly.pow(steps, limits).ok()?;
        homog = homog.add(&term_p.mul(&u_pow, limits).ok()?, limits).ok()?;

        let mut geom = Poly::one();
        let mut cur_u = Poly::one();
        for _ in 1..steps {
            cur_u = cur_u.mul(&u_poly, limits).ok()?;
            geom = geom.add(&cur_u, limits).ok()?;
        }
        let q_contrib = term_p
            .mul(&geom, limits)
            .ok()?
            .scale(&(-inv_k_signed.clone()));
        quotient = quotient.add(&q_contrib, limits).ok()?;
    }
    Some((homog, quotient))
}
