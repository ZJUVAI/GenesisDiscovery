use super::*;

pub(super) fn flatten_mul(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Mul(a, b) => {
            flatten_mul(a, out);
            flatten_mul(b, out);
        }
        _ => out.push(e.clone()),
    }
}

/// If `rad_expr` is a product of factors and one factor equals `divisor`, return the product of the remaining factors.
pub(super) fn exact_mul_quotient(
    rad_expr: &Expr,
    divisor: &Poly,
    limits: PolyLimits,
) -> Option<Poly> {
    let mut factors = Vec::new();
    flatten_mul(rad_expr, &mut factors);
    if factors.len() < 2 {
        return None;
    }
    let mut removed = false;
    let mut quot = Poly::one();
    for f in &factors {
        let fp = Poly::from_expr(f, limits).ok()?;
        if !removed && fp == *divisor {
            removed = true;
        } else {
            quot = quot.mul(&fp, limits).ok()?;
        }
    }
    if removed { Some(quot) } else { None }
}

/// Extract `(P, raw_rad_expr, A, B)` from `P * sqrt(A / B)` where `P, A, B` are polynomials (`B > 0`).
pub(super) fn extract_poly_sqrt_term(
    e: &Expr,
    limits: PolyLimits,
) -> Option<(Poly, Expr, Poly, Poly)> {
    match e {
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() => {
            let (a, b) = Poly::rational_from_expr(&args[0], limits).ok()?;
            Some((Poly::one(), args[0].clone(), a, b))
        }
        Expr::Mul(a, b) => {
            if !a.has_radicals()
                && a.denominators().iter().all(|d| d.free_vars().is_empty())
                && let Some((p, rad, na, nb)) = extract_poly_sqrt_term(b, limits)
            {
                let pa = Poly::from_expr(a, limits).ok()?;
                return Some((pa.mul(&p, limits).ok()?, rad, na, nb));
            }
            if !b.has_radicals()
                && b.denominators().iter().all(|d| d.free_vars().is_empty())
                && let Some((p, rad, na, nb)) = extract_poly_sqrt_term(a, limits)
            {
                let pb = Poly::from_expr(b, limits).ok()?;
                return Some((pb.mul(&p, limits).ok()?, rad, na, nb));
            }
            None
        }
        Expr::Div(num, den) => {
            if !den.has_radicals()
                && let Ok(c) = den.eval_rational(&BTreeMap::new())
                && c.is_positive()
                && let Some((p, rad, na, nb)) = extract_poly_sqrt_term(num, limits)
            {
                return Some((p.scale(&(BigRational::one() / c)), rad, na, nb));
            }
            None
        }
        _ => None,
    }
}

/// Exact square root of a single-term polynomial `c * m^2` (e.g., `1`, `4`, `a^2`, `9*x^2*y^4`).
pub(super) fn exact_poly_sqrt(p: &Poly, limits: PolyLimits) -> Option<Poly> {
    if p.num_terms() != 1 {
        return None;
    }
    let (m, c) = p.terms().iter().next()?;
    if !c.is_positive() {
        return None;
    }
    let rn = c.numer().sqrt();
    let rd = c.denom().sqrt();
    if &rn * &rn != *c.numer() || &rd * &rd != *c.denom() {
        return None;
    }
    let root_c = BigRational::new(rn, rd);
    let mut root_p = Poly::constant(root_c);
    for (v, &e) in m.powers() {
        if !e.is_multiple_of(2) {
            return None;
        }
        let vp = Poly::var(v).pow(e / 2, limits).ok()?;
        root_p = root_p.mul(&vp, limits).ok()?;
    }
    Some(root_p)
}

/// For a single positive monomial `N = c * prod v_j^{e_j}` where `c = s^2 > 0`,
/// return `(P, extra)` with `extra = prod_{e_j odd} v_j` and `P^2 == N * extra`.
pub(super) fn minimal_monomial_square_factor(p: &Poly, limits: PolyLimits) -> Option<(Poly, Poly)> {
    if p.num_terms() != 1 {
        return None;
    }
    let (m, c) = p.terms().iter().next()?;
    if !c.is_positive() {
        return None;
    }
    let rn = c.numer().sqrt();
    let rd = c.denom().sqrt();
    if &rn * &rn != *c.numer() || &rd * &rd != *c.denom() {
        return None;
    }
    let s = BigRational::new(rn, rd);
    let mut root_p = Poly::constant(s);
    let mut extra_p = Poly::one();
    for (v, &e) in m.powers() {
        let half_ceil = e.div_ceil(2);
        let vp = Poly::var(v).pow(half_ceil, limits).ok()?;
        root_p = root_p.mul(&vp, limits).ok()?;
        if e % 2 == 1 {
            extra_p = extra_p.mul(&Poly::var(v), limits).ok()?;
        }
    }
    Some((root_p, extra_p))
}
