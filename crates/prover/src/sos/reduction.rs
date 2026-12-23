use super::*;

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
