//! High-arity pure-L0 algebraic reductions for `n >= 2` inequalities:
//! 1. **Radon / Titu / Milne** (`sum a_i^p / x_i^{p-1} >= (sum a_i)^p / (sum x_i)^{p-1}`,
//!    `(sum(a_i+b_i))*(sum a_i*b_i/(a_i+b_i)) <= (sum a_i)*(sum b_i)`).
//! 2. **Hölder & Cyclic Power AM-GM** (`(sum a_i^p)*(sum b_i^p)^{p-1} >= (sum a_i b_i^{p-1})^p`
//!    for `p in {2, 3, 4}`, and `sum x_i^k >= sum x_i^{k-1} x_{i+1}`).
//! 3. **Minkowski L2 & Radical Cauchy–Schwarz** (`sqrt(sum(a_i+b_i)^2) <= sqrt(sum a_i^2)+sqrt(sum b_i^2)`,
//!    `sum a_i b_i <= sqrt(sum a_i^2)*sqrt(sum b_i^2)`, `(sum sqrt(x_i y_i))^2 <= (sum x_i)*(sum y_i)`).
//! 4. **Box-Separable Inequalities** (Kantorovich, Pólya–Szegő, Grüss) on arbitrary `n`
//!    box-bounded variables `m_i <= v_i <= M_i`.
//!
//! Every emitted proof is 100% pure L0 and independently verified by `verify::verify_proof`.

use super::extract_box_bounds;
use crate::terms::summands as flatten_add;
use expr::{Expr, Monomial, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive};
use proof::CertBuilder;
use std::collections::BTreeMap;
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

fn sum_exprs(items: &[Expr]) -> Option<Expr> {
    items.iter().cloned().reduce(Expr::mk_add)
}

fn prod_exprs(items: &[Expr]) -> Option<Expr> {
    items.iter().cloned().reduce(Expr::mk_mul)
}

fn build_pow_step(builder: &mut CertBuilder, base_step: usize, exp: u32, strict: bool) -> usize {
    let mut acc = base_step;
    for _ in 1..exp {
        acc = if strict {
            builder.push_step(L0Rule::MulPos(acc, base_step))
        } else {
            builder.push_step(L0Rule::MulNonNeg(acc, base_step))
        };
    }
    acc
}

fn sum_steps(builder: &mut CertBuilder, steps: &[usize]) -> Option<usize> {
    let mut iter = steps.iter().copied();
    let first = iter.next()?;
    Some(iter.fold(first, |acc, s| builder.push_step(L0Rule::AddNonNeg(acc, s))))
}

fn prod_steps(builder: &mut CertBuilder, steps: &[usize], strict: bool) -> Option<usize> {
    let mut iter = steps.iter().copied();
    let first = iter.next()?;
    Some(iter.fold(first, |acc, s| {
        if strict {
            builder.push_step(L0Rule::MulPos(acc, s))
        } else {
            builder.push_step(L0Rule::MulNonNeg(acc, s))
        }
    }))
}

fn extract_pow_u32(e: &Expr, limits: PolyLimits) -> Option<(Expr, u32)> {
    if let Expr::Pow(base, exp) = e
        && let Ok(ep) = Poly::from_expr(exp, limits)
        && let Some(c) = ep.as_constant()
        && c.is_integer()
        && c.is_positive()
        && let Some(k) = c.numer().to_u32()
    {
        return Some((base.as_ref().clone(), k));
    }
    Some((e.clone(), 1))
}

/// Pure-L0 Radon / Titu / Milne prover for arbitrary `n >= 2` and integer `p in 2..=6`.
pub fn prove_via_radon_titu_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    // Path 1: Radon / Titu: `sum_{i=1}^n a_i^p / x_i^{p-1} >= (sum a_i)^p / (sum x_i)^{p-1}`.
    if let Some(cert) = prove_radon_exact(problem, ge_side, le_side, limits) {
        return Some(cert);
    }

    // Path 2: Milne: `(sum(a_i+b_i)) * (sum a_i*b_i/(a_i+b_i)) <= (sum a_i) * (sum b_i)`.
    if let Some(cert) = prove_milne_exact(problem, ge_side, le_side, limits) {
        return Some(cert);
    }

    None
}

fn prove_radon_exact(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let mut raw_terms = Vec::new();
    flatten_add(ge_side, &mut raw_terms);
    let n = raw_terms.len();
    if !(2..=16).contains(&n) {
        return None;
    }
    let mut a_exprs: Vec<Expr> = Vec::with_capacity(n);
    let mut x_exprs: Vec<Expr> = Vec::with_capacity(n);
    let mut p_deg: Option<u32> = None;
    for t in raw_terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let (a_base, pa) = extract_pow_u32(num, limits)?;
        let (x_base, px) = extract_pow_u32(den, limits)?;
        if !(2..=6).contains(&pa) || px + 1 != pa {
            return None;
        }
        match p_deg {
            None => p_deg = Some(pa),
            Some(prev) if prev != pa => return None,
            Some(_) => {}
        }
        a_exprs.push(a_base);
        x_exprs.push(x_base);
    }
    let p = p_deg?;

    let sum_a = sum_exprs(&a_exprs)?;
    let sum_x = sum_exprs(&x_exprs)?;
    let expected_le = Expr::mk_div(
        Expr::mk_pow(sum_a.clone(), Expr::int(p as i64)),
        if p == 2 {
            sum_x.clone()
        } else {
            Expr::mk_pow(sum_x.clone(), Expr::int((p - 1) as i64))
        },
    );
    let (le_n, le_d) = Poly::rational_from_expr(le_side, limits).ok()?;
    let (exp_n, exp_d) = Poly::rational_from_expr(&expected_le, limits).ok()?;
    // Check `le_side == scale * expected_le` with `0 < scale <= 1` (exact for `scale == 1`).
    let lhs_cross = le_n.mul(&exp_d, limits).ok()?;
    let rhs_cross = exp_n.mul(&le_d, limits).ok()?;
    let scale_rat = if lhs_cross == rhs_cross {
        BigRational::one()
    } else {
        let (_, l_lc) = lhs_cross.terms().iter().next_back()?;
        let (_, r_lc) = rhs_cross.terms().iter().next_back()?;
        let ratio = l_lc / r_lc;
        if !ratio.is_positive()
            || ratio > BigRational::one()
            || rhs_cross.scale(&ratio) != lhs_cross
        {
            return None;
        }
        ratio
    };

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let mut x_pos_steps = Vec::with_capacity(n);
    let mut x_pow_pos_steps = Vec::with_capacity(n);
    for xe in &x_exprs {
        let xs = builder.prove_pos(xe)?;
        x_pos_steps.push(xs);
        x_pow_pos_steps.push(build_pow_step(&mut builder, xs, p - 1, true));
    }
    let sum_x_pos = sum_steps(&mut builder, &x_pos_steps)?;

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let orig_diff = match problem.goal.op {
        RelOp::Ge => nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => nr
            .mul(&dl, limits)
            .ok()?
            .sub(&nl.mul(&dr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };

    // Build pure-L0 proof of `(sum a_i^p/x_i^{p-1}) * X^{p-1} * prod(x_j^{p-1}) - A^p * prod(x_j^{p-1}) >= 0`.
    let core_step = if p == 2 {
        // Exact Cauchy/Titu identity: `sum_{i<j} (prod_{k != i,j} x_k) * (a_i * x_j - a_j * x_i)^2 >= 0`.
        let mut pair_steps = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                let diff = Expr::mk_sub(
                    Expr::mk_mul(a_exprs[i].clone(), x_exprs[j].clone()),
                    Expr::mk_mul(a_exprs[j].clone(), x_exprs[i].clone()),
                );
                let sq = builder.push_step(L0Rule::SquareNonNeg(diff));
                let mut rest_x = Vec::new();
                for (k, &xs) in x_pos_steps.iter().enumerate() {
                    if k != i && k != j {
                        rest_x.push(xs);
                    }
                }
                let term = if let Some(rx) = prod_steps(&mut builder, &rest_x, true) {
                    builder.push_step(L0Rule::MulNonNeg(rx, sq))
                } else {
                    sq
                };
                pair_steps.push(term);
            }
        }
        sum_steps(&mut builder, &pair_steps)?
    } else {
        // Radon for `p >= 3`: requires `a_i >= 0`.
        let mut a_nn_steps = Vec::with_capacity(n);
        for ae in &a_exprs {
            let s = builder.prove_pos(ae).or_else(|| builder.prove_nonneg(ae))?;
            a_nn_steps.push(s);
        }
        let sum_a_nn = sum_steps(&mut builder, &a_nn_steps)?;
        let mut term_steps = Vec::with_capacity(n);
        for i in 0..n {
            // `u = a_i * X >= 0`, `v = A * x_i >= 0`
            let u_expr = Expr::mk_mul(a_exprs[i].clone(), sum_x.clone());
            let v_expr = Expr::mk_mul(sum_a.clone(), x_exprs[i].clone());
            let u_nn = builder.push_step(L0Rule::MulNonNeg(a_nn_steps[i], sum_x_pos));
            let v_nn = builder.push_step(L0Rule::MulNonNeg(sum_a_nn, x_pos_steps[i]));
            let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(u_expr, v_expr)));
            // `poly_factor = sum_{k=0}^{p-2} (k+1) * u^{p-2-k} * v^k >= 0`
            let mut f_parts = Vec::new();
            for k in 0..=(p - 2) {
                let c_step = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                    BigInt::from(k + 1),
                )));
                let mut cur = c_step;
                let eu = p - 2 - k;
                if eu > 0 {
                    let up = build_pow_step(&mut builder, u_nn, eu, false);
                    cur = builder.push_step(L0Rule::MulNonNeg(cur, up));
                }
                if k > 0 {
                    let vp = build_pow_step(&mut builder, v_nn, k, false);
                    cur = builder.push_step(L0Rule::MulNonNeg(cur, vp));
                }
                f_parts.push(cur);
            }
            let f_sum = sum_steps(&mut builder, &f_parts)?;
            let ti = builder.push_step(L0Rule::MulNonNeg(sq, f_sum));
            let mut other_x = Vec::new();
            for (j, &xp) in x_pow_pos_steps.iter().enumerate() {
                if j != i {
                    other_x.push(xp);
                }
            }
            let scaled_ti = if let Some(ox) = prod_steps(&mut builder, &other_x, true) {
                builder.push_step(L0Rule::MulNonNeg(ox, ti))
            } else {
                ti
            };
            term_steps.push(scaled_ti);
        }
        let total = sum_steps(&mut builder, &term_steps)?;
        // `total == X * radon_core` -> cancel `X > 0` via `DivPosFactor`!
        let (gn, gd) = Poly::rational_from_expr(ge_side, limits).ok()?;
        let radon_core = gn
            .mul(&exp_d, limits)
            .ok()?
            .sub(&exp_n.mul(&gd, limits).ok()?, limits)
            .ok()?;
        let sum_x_poly = Poly::from_expr(&sum_x, limits).ok()?;
        let expected_prod = sum_x_poly.mul(&radon_core, limits).ok()?;
        let aligned = builder.push_step(L0Rule::PolyIdentity {
            target: expected_prod.to_expr(),
            base: Some(total),
            ideal_terms: vec![],
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: aligned,
            pos_factor_step: sum_x_pos,
            quotient: radon_core.to_expr(),
        })
    };

    // Account for `scale_rat < 1` or constant denominator scaling between `expected_le` and `le_side`.
    let base_concl = if scale_rat == BigRational::one() {
        core_step
    } else {
        let gap = BigRational::one() - &scale_rat;
        let gap_c = builder.push_step(L0Rule::ConstPos(gap));
        let sum_a_p = if p.is_multiple_of(2) {
            let half = p / 2;
            let base_e = if half == 1 {
                sum_a.clone()
            } else {
                Expr::mk_pow(sum_a.clone(), Expr::int(half as i64))
            };
            builder.push_step(L0Rule::SquareNonNeg(base_e))
        } else {
            let mut a_nn_steps = Vec::with_capacity(n);
            for ae in &a_exprs {
                a_nn_steps.push(builder.prove_pos(ae).or_else(|| builder.prove_nonneg(ae))?);
            }
            let sa = sum_steps(&mut builder, &a_nn_steps)?;
            build_pow_step(&mut builder, sa, p, false)
        };
        let prod_xp = prod_steps(&mut builder, &x_pow_pos_steps, true)?;
        let extra1 = builder.push_step(L0Rule::MulNonNeg(gap_c, sum_a_p));
        let extra = builder.push_step(L0Rule::MulNonNeg(extra1, prod_xp));
        builder.push_step(L0Rule::AddNonNeg(core_step, extra))
    };

    // Check constant positive rescaling between `radon_poly` and `orig_diff` (e.g. from `1/3` denominator).
    let (gn, gd) = Poly::rational_from_expr(ge_side, limits).ok()?;
    let core_poly = gn
        .mul(&exp_d, limits)
        .ok()?
        .sub(&exp_n.scale(&scale_rat).mul(&gd, limits).ok()?, limits)
        .ok()?;
    let final_step = if core_poly == orig_diff {
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_diff.to_expr(),
            base: Some(base_concl),
            ideal_terms: vec![],
        })
    } else {
        let (_, c_lc) = core_poly.terms().iter().next_back()?;
        let (_, o_lc) = orig_diff.terms().iter().next_back()?;
        let ratio = o_lc / c_lc;
        if !ratio.is_positive() || core_poly.scale(&ratio) != orig_diff {
            return None;
        }
        let r_pos = builder.push_step(L0Rule::ConstPos(ratio));
        let scaled = builder.push_step(L0Rule::MulNonNeg(r_pos, base_concl));
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_diff.to_expr(),
            base: Some(scaled),
            ideal_terms: vec![],
        })
    };

    let cert = builder.finish(final_step);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Milne inequality: `(sum (a_i+b_i)) * (sum a_i*b_i/(a_i+b_i)) <= (sum a_i)*(sum b_i)`.
fn prove_milne_exact(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let Expr::Mul(m1, m2) = le_side else {
        return None;
    };
    let (sum_ab_expr, frac_sum_expr) = if m2.denominators().is_empty() {
        (m2.as_ref(), m1.as_ref())
    } else if m1.denominators().is_empty() {
        (m1.as_ref(), m2.as_ref())
    } else {
        return None;
    };
    let mut frac_terms = Vec::new();
    flatten_add(frac_sum_expr, &mut frac_terms);
    let n = frac_terms.len();
    if !(2..=12).contains(&n) {
        return None;
    }
    let mut a_exprs = Vec::with_capacity(n);
    let mut b_exprs = Vec::with_capacity(n);
    let mut ab_sums = Vec::with_capacity(n);
    for t in frac_terms {
        let Expr::Div(num, den) = t else {
            return None;
        };
        let Expr::Mul(a, b) = num.as_ref() else {
            return None;
        };
        let den_p = Poly::from_expr(den, limits).ok()?;
        let ap = Poly::from_expr(a, limits).ok()?;
        let bp = Poly::from_expr(b, limits).ok()?;
        if ap.add(&bp, limits).ok()? != den_p {
            return None;
        }
        a_exprs.push(a.as_ref().clone());
        b_exprs.push(b.as_ref().clone());
        ab_sums.push(den.as_ref().clone());
    }
    // Check `sum_ab_expr == sum (a_i + b_i)` and `ge_side == (sum a_i) * (sum b_i)`.
    let expected_sum_ab = sum_exprs(&ab_sums)?;
    if Poly::from_expr(sum_ab_expr, limits).ok()?
        != Poly::from_expr(&expected_sum_ab, limits).ok()?
    {
        return None;
    }
    let expected_ge = Expr::mk_mul(sum_exprs(&a_exprs)?, sum_exprs(&b_exprs)?);
    if Poly::from_expr(ge_side, limits).ok()? != Poly::from_expr(&expected_ge, limits).ok()? {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let mut ab_pos = Vec::with_capacity(n);
    for s in &ab_sums {
        ab_pos.push(builder.prove_pos(s)?);
    }
    let mut pair_steps = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            let diff = Expr::mk_sub(
                Expr::mk_mul(a_exprs[i].clone(), b_exprs[j].clone()),
                Expr::mk_mul(a_exprs[j].clone(), b_exprs[i].clone()),
            );
            let sq = builder.push_step(L0Rule::SquareNonNeg(diff));
            let mut rest = Vec::new();
            for (k, &sp) in ab_pos.iter().enumerate() {
                if k != i && k != j {
                    rest.push(sp);
                }
            }
            let term = if let Some(r_step) = prod_steps(&mut builder, &rest, true) {
                builder.push_step(L0Rule::MulNonNeg(r_step, sq))
            } else {
                sq
            };
            pair_steps.push(term);
        }
    }
    let sum_s = sum_steps(&mut builder, &pair_steps)?;
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let orig_diff = match problem.goal.op {
        RelOp::Ge => nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => nr
            .mul(&dl, limits)
            .ok()?
            .sub(&nl.mul(&dr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: orig_diff.to_expr(),
        base: Some(sum_s),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Hölder (`p in {2, 3, 4}`) and Cyclic Power AM-GM (`sum x_i^k >= sum x_i^{k-1} x_{i+1}`)
/// prover for arbitrary `n >= 2` with zero SDP and zero division.
pub fn prove_via_holder_power_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || !problem.goal.lhs.denominators().is_empty()
        || !problem.goal.rhs.denominators().is_empty()
    {
        return None;
    }
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    if let Some(cert) = prove_holder_exact(problem, ge_side, le_side, limits) {
        return Some(cert);
    }
    if let Some(cert) = prove_cyclic_power_amgm_exact(problem, ge_side, le_side, limits) {
        return Some(cert);
    }
    None
}

fn prove_holder_exact(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    // Parse `le_side = (sum a_i * b_i^{p-1})^p` (with `p in 2..=4`).
    let (le_inner, p) = extract_pow_u32(le_side, limits)?;
    if !(2..=4).contains(&p) {
        return None;
    }
    let mut inner_terms = Vec::new();
    flatten_add(&le_inner, &mut inner_terms);
    let n = inner_terms.len();
    if !(2..=10).contains(&n) || (p == 4 && n > 6) {
        return None;
    }
    let mut a_exprs = Vec::with_capacity(n);
    let mut b_exprs = Vec::with_capacity(n);
    for t in inner_terms {
        let Expr::Mul(x, y) = t else {
            return None;
        };
        let (xb, xe) = extract_pow_u32(x, limits)?;
        let (yb, ye) = extract_pow_u32(y, limits)?;
        if xe == 1 && ye + 1 == p {
            a_exprs.push(xb);
            b_exprs.push(yb);
        } else if ye == 1 && xe + 1 == p {
            a_exprs.push(yb);
            b_exprs.push(xb);
        } else {
            return None;
        }
    }
    // Check `ge_side == (sum a_i^p) * (sum b_i^p)^{p-1}`.
    let sum_ap = sum_exprs(
        &a_exprs
            .iter()
            .map(|a| Expr::mk_pow(a.clone(), Expr::int(p as i64)))
            .collect::<Vec<_>>(),
    )?;
    let sum_bp = sum_exprs(
        &b_exprs
            .iter()
            .map(|b| Expr::mk_pow(b.clone(), Expr::int(p as i64)))
            .collect::<Vec<_>>(),
    )?;
    let expected_ge = Expr::mk_mul(
        sum_ap,
        if p == 2 {
            sum_bp
        } else {
            Expr::mk_pow(sum_bp, Expr::int((p - 1) as i64))
        },
    );
    let ge_poly = Poly::from_expr(ge_side, limits).ok()?;
    let exp_poly = Poly::from_expr(&expected_ge, limits).ok()?;
    if ge_poly != exp_poly {
        return None;
    }
    let le_poly = Poly::from_expr(le_side, limits).ok()?;
    let orig_diff = ge_poly.sub(&le_poly, limits).ok()?;

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let sum_step = match p {
        2 => {
            let mut terms = Vec::new();
            for i in 0..n {
                for j in (i + 1)..n {
                    let d = Expr::mk_sub(
                        Expr::mk_mul(a_exprs[i].clone(), b_exprs[j].clone()),
                        Expr::mk_mul(a_exprs[j].clone(), b_exprs[i].clone()),
                    );
                    terms.push(builder.push_step(L0Rule::SquareNonNeg(d)));
                }
            }
            sum_steps(&mut builder, &terms)?
        }
        3 => {
            let mut a_nn = Vec::with_capacity(n);
            let mut b_nn = Vec::with_capacity(n);
            for i in 0..n {
                a_nn.push(
                    builder
                        .prove_pos(&a_exprs[i])
                        .or_else(|| builder.prove_nonneg(&a_exprs[i]))?,
                );
                b_nn.push(
                    builder
                        .prove_pos(&b_exprs[i])
                        .or_else(|| builder.prove_nonneg(&b_exprs[i]))?,
                );
            }
            let half = builder.push_step(L0Rule::ConstPos(BigRational::new(1.into(), 2.into())));
            let mut terms = Vec::new();
            for i in 0..n {
                for j in i..n {
                    for k in j..n {
                        if i == j && j == k {
                            continue;
                        }
                        let weight_num: i64 = if i < j && j < k { 2 } else { 1 };
                        let u_e = prod_exprs(&[
                            a_exprs[i].clone(),
                            b_exprs[j].clone(),
                            b_exprs[k].clone(),
                        ])?;
                        let v_e = prod_exprs(&[
                            a_exprs[j].clone(),
                            b_exprs[k].clone(),
                            b_exprs[i].clone(),
                        ])?;
                        let w_e = prod_exprs(&[
                            a_exprs[k].clone(),
                            b_exprs[i].clone(),
                            b_exprs[j].clone(),
                        ])?;
                        let u_nn = prod_steps(&mut builder, &[a_nn[i], b_nn[j], b_nn[k]], false)?;
                        let v_nn = prod_steps(&mut builder, &[a_nn[j], b_nn[k], b_nn[i]], false)?;
                        let w_nn = prod_steps(&mut builder, &[a_nn[k], b_nn[i], b_nn[j]], false)?;
                        let uvw = sum_steps(&mut builder, &[u_nn, v_nn, w_nn])?;
                        let s1 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                            u_e.clone(),
                            v_e.clone(),
                        )));
                        let s2 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                            v_e.clone(),
                            w_e.clone(),
                        )));
                        let s3 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(w_e, u_e)));
                        let sq_sum = sum_steps(&mut builder, &[s1, s2, s3])?;
                        let prod = builder.push_step(L0Rule::MulNonNeg(uvw, sq_sum));
                        let scaled = if weight_num == 1 {
                            builder.push_step(L0Rule::MulNonNeg(half, prod))
                        } else {
                            // `2 * (1/2) == 1`
                            prod
                        };
                        terms.push(scaled);
                    }
                }
            }
            sum_steps(&mut builder, &terms)?
        }
        4 => {
            let c2 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
            let mut terms = Vec::new();
            for i in 0..n {
                for j in i..n {
                    for k in j..n {
                        for l in k..n {
                            if i == j && j == k && k == l {
                                continue;
                            }
                            let mut counts = BTreeMap::new();
                            for idx in [i, j, k, l] {
                                *counts.entry(idx).or_insert(0usize) += 1;
                            }
                            let denom_fact: i64 = counts
                                .values()
                                .map(|&c| match c {
                                    1 => 1,
                                    2 => 2,
                                    3 => 6,
                                    _ => 24,
                                })
                                .product();
                            let mult =
                                BigRational::new(BigInt::from(24), BigInt::from(4 * denom_fact));
                            let u1 = prod_exprs(&[
                                a_exprs[i].clone(),
                                b_exprs[j].clone(),
                                b_exprs[k].clone(),
                                b_exprs[l].clone(),
                            ])?;
                            let u2 = prod_exprs(&[
                                a_exprs[j].clone(),
                                b_exprs[k].clone(),
                                b_exprs[l].clone(),
                                b_exprs[i].clone(),
                            ])?;
                            let u3 = prod_exprs(&[
                                a_exprs[k].clone(),
                                b_exprs[l].clone(),
                                b_exprs[i].clone(),
                                b_exprs[j].clone(),
                            ])?;
                            let u4 = prod_exprs(&[
                                a_exprs[l].clone(),
                                b_exprs[i].clone(),
                                b_exprs[j].clone(),
                                b_exprs[k].clone(),
                            ])?;
                            let s1 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                                Expr::mk_pow(u1.clone(), Expr::int(2)),
                                Expr::mk_pow(u2.clone(), Expr::int(2)),
                            )));
                            let s2 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                                Expr::mk_pow(u3.clone(), Expr::int(2)),
                                Expr::mk_pow(u4.clone(), Expr::int(2)),
                            )));
                            let s3 = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                                Expr::mk_mul(u1, u2),
                                Expr::mk_mul(u3, u4),
                            )));
                            let s3_2 = builder.push_step(L0Rule::MulNonNeg(c2, s3));
                            let core = sum_steps(&mut builder, &[s1, s2, s3_2])?;
                            let weighted = if mult.is_one() {
                                core
                            } else {
                                let mc = builder.push_step(L0Rule::ConstPos(mult));
                                builder.push_step(L0Rule::MulNonNeg(mc, core))
                            };
                            terms.push(weighted);
                        }
                    }
                }
            }
            sum_steps(&mut builder, &terms)?
        }
        _ => return None,
    };

    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: orig_diff.to_expr(),
        base: Some(sum_step),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 cyclic power AM-GM: `sum x_i^k >= sum x_i^{k-1} x_{pi(i)}` for ANY `k >= 2, n >= 2`,
/// using `(k-1)*u^k + v^k - k*u^{k-1}*v = (u - v)^2 * sum_{j=0}^{k-2} (k-1-j)*u^{k-2-j}*v^j >= 0`.
fn prove_cyclic_power_amgm_exact(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let ge_poly = Poly::from_expr(ge_side, limits).ok()?;
    let le_poly = Poly::from_expr(le_side, limits).ok()?;
    let k = ge_poly.is_homogeneous()?;
    if !(3..=16).contains(&k) || le_poly.is_homogeneous() != Some(k) {
        return None;
    }
    let vars = &problem.variables;
    let n = vars.len();
    if !(2..=12).contains(&n) || ge_poly.num_terms() != n || le_poly.num_terms() != n {
        return None;
    }
    // Check `ge_poly == c * sum v_i^k` (`c > 0`).
    let mut coeff_c: Option<BigRational> = None;
    for v in vars {
        let mut m_map = BTreeMap::new();
        m_map.insert(v.clone(), k);
        let c = ge_poly.terms().get(&Monomial::from_powers(m_map))?;
        if !c.is_positive() {
            return None;
        }
        match &coeff_c {
            None => coeff_c = Some(c.clone()),
            Some(prev) if prev != c => return None,
            Some(_) => {}
        }
    }
    let coeff_c = coeff_c?;
    // Check `le_poly == c * sum v_i^{k-1} * v_{pi(i)}` for a permutation `pi` of `vars`.
    let mut pairs: Vec<(String, String)> = Vec::with_capacity(n);
    let mut used_target = vec![false; n];
    for (m, c) in le_poly.terms() {
        if c != &coeff_c || m.powers().len() != 2 {
            return None;
        }
        let mut u_var: Option<String> = None;
        let mut v_var: Option<String> = None;
        for (vn, &e) in m.powers() {
            if e == k - 1 && u_var.is_none() {
                u_var = Some(vn.clone());
            } else if e == 1 && v_var.is_none() {
                v_var = Some(vn.clone());
            } else {
                return None;
            }
        }
        let (u, v) = (u_var?, v_var?);
        let pos = vars.iter().position(|x| x == &v)?;
        if used_target[pos] {
            return None;
        }
        used_target[pos] = true;
        pairs.push((u, v));
    }
    if pairs.len() != n {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut var_nn: BTreeMap<String, usize> = BTreeMap::new();
    for v in vars {
        let s = builder
            .prove_pos(&Expr::Var(v.clone()))
            .or_else(|| builder.prove_nonneg(&Expr::Var(v.clone())))?;
        var_nn.insert(v.clone(), s);
    }

    let mut term_steps = Vec::with_capacity(n);
    for (u, v) in pairs {
        let u_s = var_nn[&u];
        let v_s = var_nn[&v];
        let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::Var(u.clone()),
            Expr::Var(v.clone()),
        )));
        let mut poly_parts = Vec::new();
        for j in 0..=(k - 2) {
            let weight = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(
                BigInt::from(k - 1 - j),
            )));
            let mut cur = weight;
            let eu = k - 2 - j;
            if eu > 0 {
                let up = build_pow_step(&mut builder, u_s, eu, false);
                cur = builder.push_step(L0Rule::MulNonNeg(cur, up));
            }
            if j > 0 {
                let vp = build_pow_step(&mut builder, v_s, j, false);
                cur = builder.push_step(L0Rule::MulNonNeg(cur, vp));
            }
            poly_parts.push(cur);
        }
        let f_sum = sum_steps(&mut builder, &poly_parts)?;
        term_steps.push(builder.push_step(L0Rule::MulNonNeg(sq, f_sum)));
    }
    let total = sum_steps(&mut builder, &term_steps)?;
    let scale = &coeff_c / BigRational::from_integer(BigInt::from(k));
    let scale_pos = builder.push_step(L0Rule::ConstPos(scale));
    let scaled = builder.push_step(L0Rule::MulNonNeg(scale_pos, total));
    let orig_diff = ge_poly.sub(&le_poly, limits).ok()?;
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: orig_diff.to_expr(),
        base: Some(scaled),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Minkowski L2 (`sqrt(sum (a_i+b_i)^2) <= sqrt(sum a_i^2) + sqrt(sum b_i^2)`) and
/// Radical Cauchy–Schwarz (`sum a_i b_i <= sqrt(sum a_i^2)*sqrt(sum b_i^2)` and
/// `(sum sqrt(x_i*y_i))^2 <= (sum x_i)*(sum y_i)`) for arbitrary `n >= 2`.
pub fn prove_via_minkowski_cauchy_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || !problem.goal.lhs.denominators().is_empty()
        || !problem.goal.rhs.denominators().is_empty()
    {
        return None;
    }
    if !problem.goal.lhs.has_radicals() && !problem.goal.rhs.has_radicals() {
        return None;
    }
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    if let Some(cert) = prove_minkowski_l2_exact(problem, ge_side, le_side, limits) {
        return Some(cert);
    }
    if let Some(cert) = prove_radical_cs_exact(problem, ge_side, le_side, limits) {
        return Some(cert);
    }
    None
}

fn is_sqrt_arg(e: &Expr) -> Option<&Expr> {
    if let Expr::Call(name, args) = e
        && name == "sqrt"
        && args.len() == 1
        && !args[0].has_radicals()
    {
        return Some(&args[0]);
    }
    None
}

fn extract_sum_of_squares(e: &Expr, limits: PolyLimits) -> Option<Vec<Expr>> {
    let mut terms = Vec::new();
    flatten_add(e, &mut terms);
    if terms.len() < 2 || terms.len() > 16 {
        return None;
    }
    let mut bases = Vec::with_capacity(terms.len());
    for t in terms {
        let (base, p) = extract_pow_u32(t, limits)?;
        if p != 2 {
            return None;
        }
        bases.push(base);
    }
    Some(bases)
}

fn prove_minkowski_l2_exact(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    // Pattern A: `sqrt(sum(a_i+b_i)^2) <= sqrt(sum a_i^2) + sqrt(sum b_i^2)`
    if let (Expr::Add(ra_e, rb_e), Some(rad_ab)) = (ge_side, is_sqrt_arg(le_side))
        && let (Some(rad_a), Some(rad_b)) = (is_sqrt_arg(ra_e), is_sqrt_arg(rb_e))
        && let (Some(as_v), Some(bs_v)) = (
            extract_sum_of_squares(rad_a, limits),
            extract_sum_of_squares(rad_b, limits),
        )
        && as_v.len() == bs_v.len()
    {
        let n = as_v.len();
        let expected_ab = sum_exprs(
            &as_v
                .iter()
                .zip(&bs_v)
                .map(|(a, b)| Expr::mk_pow(Expr::mk_add(a.clone(), b.clone()), Expr::int(2)))
                .collect::<Vec<_>>(),
        )?;
        let expected_ab_p = Poly::from_expr(&expected_ab, limits).ok()?;
        let actual_ab_p = Poly::from_expr(rad_ab, limits).ok()?;
        if actual_ab_p != expected_ab_p {
            return None;
        }
        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        // Prove `rad_a >= 0`, `rad_b >= 0`, `rad_ab >= 0` as sums of squares!
        let mut sq_a_steps = Vec::with_capacity(n);
        let mut sq_b_steps = Vec::with_capacity(n);
        let mut sq_ab_steps = Vec::with_capacity(n);
        for i in 0..n {
            sq_a_steps.push(builder.push_step(L0Rule::SquareNonNeg(as_v[i].clone())));
            sq_b_steps.push(builder.push_step(L0Rule::SquareNonNeg(bs_v[i].clone())));
            sq_ab_steps.push(builder.push_step(L0Rule::SquareNonNeg(Expr::mk_add(
                as_v[i].clone(),
                bs_v[i].clone(),
            ))));
        }
        let rad_a_nn = {
            let s = sum_steps(&mut builder, &sq_a_steps)?;
            builder.push_step(L0Rule::PolyIdentity {
                target: rad_a.clone(),
                base: Some(s),
                ideal_terms: vec![],
            })
        };
        let rad_b_nn = {
            let s = sum_steps(&mut builder, &sq_b_steps)?;
            builder.push_step(L0Rule::PolyIdentity {
                target: rad_b.clone(),
                base: Some(s),
                ideal_terms: vec![],
            })
        };
        let rad_ab_nn = {
            let s = sum_steps(&mut builder, &sq_ab_steps)?;
            builder.push_step(L0Rule::PolyIdentity {
                target: rad_ab.clone(),
                base: Some(s),
                ideal_terms: vec![],
            })
        };
        let lift_a = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: "__mk_a".into(),
            radicand: rad_a.clone(),
            nonneg_step: rad_a_nn,
            degree: 2,
        });
        let lift_b = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: "__mk_b".into(),
            radicand: rad_b.clone(),
            nonneg_step: rad_b_nn,
            degree: 2,
        });
        let lift_ab = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: "__mk_ab".into(),
            radicand: rad_ab.clone(),
            nonneg_step: rad_ab_nn,
            degree: 2,
        });
        let ra_nn = builder.push_step(L0Rule::RadicalNonNeg(lift_a));
        let ra_eq = builder.push_step(L0Rule::RadicalEq(lift_a));
        let rb_nn = builder.push_step(L0Rule::RadicalNonNeg(lift_b));
        let rb_eq = builder.push_step(L0Rule::RadicalEq(lift_b));
        let rab_nn = builder.push_step(L0Rule::RadicalNonNeg(lift_ab));
        let rab_eq = builder.push_step(L0Rule::RadicalEq(lift_ab));
        let ra_rb_nn = builder.push_step(L0Rule::MulNonNeg(ra_nn, rb_nn));

        // Prove `r_a * r_b >= sum a_i * b_i`:
        let dot_expr = sum_exprs(
            &as_v
                .iter()
                .zip(&bs_v)
                .map(|(a, b)| Expr::mk_mul(a.clone(), b.clone()))
                .collect::<Vec<_>>(),
        )?;
        let dot_nn = builder
            .prove_pos(&dot_expr)
            .or_else(|| builder.prove_nonneg(&dot_expr));
        let d_nn = dot_nn?;
        let ra_rb_ge_dot = {
            // `r_a^2 * r_b^2 - dot^2 = sum_{i<j} (a_i b_j - a_j b_i)^2 + r_b^2 * (r_a^2 - rad_a) + rad_a * (r_b^2 - rad_b)`
            let mut cs_terms = Vec::new();
            for i in 0..n {
                for j in (i + 1)..n {
                    cs_terms.push(builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                        Expr::mk_mul(as_v[i].clone(), bs_v[j].clone()),
                        Expr::mk_mul(as_v[j].clone(), bs_v[i].clone()),
                    ))));
                }
            }
            let cs_sum = sum_steps(&mut builder, &cs_terms)?;
            let sq_diff_target = Expr::mk_sub(
                Expr::mk_pow(
                    Expr::mk_mul(Expr::Var("__mk_a".into()), Expr::Var("__mk_b".into())),
                    Expr::int(2),
                ),
                Expr::mk_pow(dot_expr.clone(), Expr::int(2)),
            );
            let sq_diff = builder.push_step(L0Rule::PolyIdentity {
                target: sq_diff_target,
                base: Some(cs_sum),
                ideal_terms: vec![
                    (
                        Expr::mk_pow(Expr::Var("__mk_b".into()), Expr::int(2)),
                        ra_eq,
                    ),
                    (rad_a.clone(), rb_eq),
                ],
            });
            builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: ra_rb_nn,
                rhs_nonneg: d_nn,
                sq_diff,
            })
        };

        let c2 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
        let two_gap = builder.push_step(L0Rule::MulNonNeg(c2, ra_rb_ge_dot));
        let ra_plus_rb = builder.push_step(L0Rule::AddNonNeg(ra_nn, rb_nn));
        let sq_diff_main = builder.push_step(L0Rule::PolyIdentity {
            target: Expr::mk_sub(
                Expr::mk_pow(
                    Expr::mk_add(Expr::Var("__mk_a".into()), Expr::Var("__mk_b".into())),
                    Expr::int(2),
                ),
                Expr::mk_pow(Expr::Var("__mk_ab".into()), Expr::int(2)),
            ),
            base: Some(two_gap),
            ideal_terms: vec![
                (Expr::int(1), ra_eq),
                (Expr::int(1), rb_eq),
                (Expr::int(-1), rab_eq),
            ],
        });
        let main_ge = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: ra_plus_rb,
            rhs_nonneg: rab_nn,
            sq_diff: sq_diff_main,
        });
        let target_diff = Expr::mk_sub(
            Expr::mk_add(Expr::Var("__mk_a".into()), Expr::Var("__mk_b".into())),
            Expr::Var("__mk_ab".into()),
        );
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target_diff,
            base: Some(main_ge),
            ideal_terms: vec![],
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }

    // Pattern B: `sum a_i*b_i <= sqrt(sum a_i^2) * sqrt(sum b_i^2)` (arbitrary `n`, arbitrary real `a_i, b_i` via CaseSplit on dot sign!)
    if let Expr::Mul(ra_e, rb_e) = ge_side
        && let (Some(rad_a), Some(rad_b)) = (is_sqrt_arg(ra_e), is_sqrt_arg(rb_e))
        && let (Some(as_v), Some(bs_v)) = (
            extract_sum_of_squares(rad_a, limits),
            extract_sum_of_squares(rad_b, limits),
        )
        && as_v.len() == bs_v.len()
    {
        let n = as_v.len();
        let dot_expr = sum_exprs(
            &as_v
                .iter()
                .zip(&bs_v)
                .map(|(a, b)| Expr::mk_mul(a.clone(), b.clone()))
                .collect::<Vec<_>>(),
        )?;
        if Poly::from_expr(le_side, limits).ok()? != Poly::from_expr(&dot_expr, limits).ok()? {
            return None;
        }
        // Build leaf proof for `dot >= 0` (uses `NonNegSquareDiff`) and `-dot >= 0` (trivial `AddNonNeg`)!
        let build_cs_leaf = |leaf_prob: &Problem, dot_is_nonneg: bool| -> Option<ProofCert> {
            let mut builder = CertBuilder::new(limits);
            builder.seed_assumptions(leaf_prob);
            let mut sq_a = Vec::with_capacity(n);
            let mut sq_b = Vec::with_capacity(n);
            for i in 0..n {
                sq_a.push(builder.push_step(L0Rule::SquareNonNeg(as_v[i].clone())));
                sq_b.push(builder.push_step(L0Rule::SquareNonNeg(bs_v[i].clone())));
            }
            let rad_a_nn = {
                let s = sum_steps(&mut builder, &sq_a)?;
                builder.push_step(L0Rule::PolyIdentity {
                    target: rad_a.clone(),
                    base: Some(s),
                    ideal_terms: vec![],
                })
            };
            let rad_b_nn = {
                let s = sum_steps(&mut builder, &sq_b)?;
                builder.push_step(L0Rule::PolyIdentity {
                    target: rad_b.clone(),
                    base: Some(s),
                    ideal_terms: vec![],
                })
            };
            let la = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: "__cs_a".into(),
                radicand: rad_a.clone(),
                nonneg_step: rad_a_nn,
                degree: 2,
            });
            let lb = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: "__cs_b".into(),
                radicand: rad_b.clone(),
                nonneg_step: rad_b_nn,
                degree: 2,
            });
            let ra_nn = builder.push_step(L0Rule::RadicalNonNeg(la));
            let ra_eq = builder.push_step(L0Rule::RadicalEq(la));
            let rb_nn = builder.push_step(L0Rule::RadicalNonNeg(lb));
            let rb_eq = builder.push_step(L0Rule::RadicalEq(lb));
            let ra_rb = builder.push_step(L0Rule::MulNonNeg(ra_nn, rb_nn));
            let extra_idx = leaf_prob.assumptions.len().checked_sub(1)?;
            let extra_step = builder.push_step(L0Rule::Assume(extra_idx));
            let concl = if dot_is_nonneg {
                let mut cs_terms = Vec::new();
                for i in 0..n {
                    for j in (i + 1)..n {
                        cs_terms.push(builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                            Expr::mk_mul(as_v[i].clone(), bs_v[j].clone()),
                            Expr::mk_mul(as_v[j].clone(), bs_v[i].clone()),
                        ))));
                    }
                }
                let cs_sum = sum_steps(&mut builder, &cs_terms)?;
                let sq_diff = builder.push_step(L0Rule::PolyIdentity {
                    target: Expr::mk_sub(
                        Expr::mk_pow(
                            Expr::mk_mul(Expr::Var("__cs_a".into()), Expr::Var("__cs_b".into())),
                            Expr::int(2),
                        ),
                        Expr::mk_pow(dot_expr.clone(), Expr::int(2)),
                    ),
                    base: Some(cs_sum),
                    ideal_terms: vec![
                        (
                            Expr::mk_pow(Expr::Var("__cs_b".into()), Expr::int(2)),
                            ra_eq,
                        ),
                        (rad_a.clone(), rb_eq),
                    ],
                });
                let ge_s = builder.push_step(L0Rule::NonNegSquareDiff {
                    lhs_nonneg: ra_rb,
                    rhs_nonneg: extra_step,
                    sq_diff,
                });
                builder.push_step(L0Rule::PolyIdentity {
                    target: Expr::mk_sub(
                        Expr::mk_mul(Expr::Var("__cs_a".into()), Expr::Var("__cs_b".into())),
                        le_side.clone(),
                    ),
                    base: Some(ge_s),
                    ideal_terms: vec![],
                })
            } else {
                let add_s = builder.push_step(L0Rule::AddNonNeg(ra_rb, extra_step));
                builder.push_step(L0Rule::PolyIdentity {
                    target: Expr::mk_sub(
                        Expr::mk_mul(Expr::Var("__cs_a".into()), Expr::Var("__cs_b".into())),
                        le_side.clone(),
                    ),
                    base: Some(add_s),
                    ideal_terms: vec![],
                })
            };
            let cert = builder.finish(concl);
            verify_proof(leaf_prob, &cert, limits).ok()?;
            Some(cert)
        };
        let mut p_pos = problem.clone();
        p_pos.assumptions.push(expr::Relation {
            lhs: dot_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut p_neg = problem.clone();
        p_neg.assumptions.push(expr::Relation {
            lhs: Expr::mk_neg(dot_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let cert_pos = build_cs_leaf(&p_pos, true)?;
        let cert_neg = build_cs_leaf(&p_neg, false)?;
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(verify::CaseSplitCert {
                split_expr: dot_expr,
                nonneg_branch: Box::new(cert_pos),
                nonpos_branch: Box::new(cert_neg),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 `(sum sqrt(x_i * y_i))^2 <= (sum x_i) * (sum y_i)` via pairwise `NonNegSquareDiff`.
fn prove_radical_cs_exact(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let (le_inner, p) = extract_pow_u32(le_side, limits)?;
    if p != 2 {
        return None;
    }
    let mut rad_terms = Vec::new();
    flatten_add(&le_inner, &mut rad_terms);
    let n = rad_terms.len();
    if !(2..=10).contains(&n) {
        return None;
    }
    let mut x_exprs = Vec::with_capacity(n);
    let mut y_exprs = Vec::with_capacity(n);
    let mut rads = Vec::with_capacity(n);
    for t in rad_terms {
        let rad = is_sqrt_arg(t)?;
        let Expr::Mul(x, y) = rad else {
            return None;
        };
        x_exprs.push(x.as_ref().clone());
        y_exprs.push(y.as_ref().clone());
        rads.push(rad.clone());
    }
    let expected_ge = Expr::mk_mul(sum_exprs(&x_exprs)?, sum_exprs(&y_exprs)?);
    if Poly::from_expr(ge_side, limits).ok()? != Poly::from_expr(&expected_ge, limits).ok()? {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut x_nn = Vec::with_capacity(n);
    let mut y_nn = Vec::with_capacity(n);
    let mut r_nn = Vec::with_capacity(n);
    let mut r_eq = Vec::with_capacity(n);
    let mut r_vars = Vec::with_capacity(n);
    for i in 0..n {
        let xn = builder
            .prove_pos(&x_exprs[i])
            .or_else(|| builder.prove_nonneg(&x_exprs[i]))?;
        let yn = builder
            .prove_pos(&y_exprs[i])
            .or_else(|| builder.prove_nonneg(&y_exprs[i]))?;
        let xy_nn = builder.push_step(L0Rule::MulNonNeg(xn, yn));
        let rv = format!("__rcs{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rads[i].clone(),
            nonneg_step: xy_nn,
            degree: 2,
        });
        let rn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let re = builder.push_step(L0Rule::RadicalEq(lidx));
        x_nn.push(xn);
        y_nn.push(yn);
        r_nn.push(rn);
        r_eq.push(re);
        r_vars.push(rv);
    }
    let c2 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
    let mut pair_steps = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            // `x_i*y_j + x_j*y_i >= 2*r_i*r_j` via `NonNegSquareDiff`:
            // `(x_i*y_j + x_j*y_i)^2 - (2*r_i*r_j)^2 = (x_i*y_j - x_j*y_i)^2 - 4*r_j^2*(r_i^2 - x_i*y_i) - 4*x_i*y_i*(r_j^2 - x_j*y_j)`
            let p1 = builder.push_step(L0Rule::MulNonNeg(x_nn[i], y_nn[j]));
            let p2 = builder.push_step(L0Rule::MulNonNeg(x_nn[j], y_nn[i]));
            let lhs_nn = builder.push_step(L0Rule::AddNonNeg(p1, p2));
            let r_prod = builder.push_step(L0Rule::MulNonNeg(r_nn[i], r_nn[j]));
            let rhs_nn = builder.push_step(L0Rule::MulNonNeg(c2, r_prod));
            let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::mk_mul(x_exprs[i].clone(), y_exprs[j].clone()),
                Expr::mk_mul(x_exprs[j].clone(), y_exprs[i].clone()),
            )));
            let lhs_e = Expr::mk_add(
                Expr::mk_mul(x_exprs[i].clone(), y_exprs[j].clone()),
                Expr::mk_mul(x_exprs[j].clone(), y_exprs[i].clone()),
            );
            let rhs_e = Expr::mk_mul(
                Expr::int(2),
                Expr::mk_mul(Expr::Var(r_vars[i].clone()), Expr::Var(r_vars[j].clone())),
            );
            let sq_diff = builder.push_step(L0Rule::PolyIdentity {
                target: Expr::mk_sub(
                    Expr::mk_pow(lhs_e, Expr::int(2)),
                    Expr::mk_pow(rhs_e, Expr::int(2)),
                ),
                base: Some(sq),
                ideal_terms: vec![
                    (
                        Expr::mk_mul(
                            Expr::int(-4),
                            Expr::mk_pow(Expr::Var(r_vars[j].clone()), Expr::int(2)),
                        ),
                        r_eq[i],
                    ),
                    (
                        Expr::mk_mul(
                            Expr::int(-4),
                            Expr::mk_mul(x_exprs[i].clone(), y_exprs[i].clone()),
                        ),
                        r_eq[j],
                    ),
                ],
            });
            pair_steps.push(builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: lhs_nn,
                rhs_nonneg: rhs_nn,
                sq_diff,
            }));
        }
    }
    let sum_pairs = sum_steps(&mut builder, &pair_steps)?;
    let sum_r_e = sum_exprs(
        &r_vars
            .iter()
            .map(|v| Expr::Var(v.clone()))
            .collect::<Vec<_>>(),
    )?;
    let target_diff = Expr::mk_sub(ge_side.clone(), Expr::mk_pow(sum_r_e, Expr::int(2)));
    let ideal_diag: Vec<(Expr, usize)> = r_eq.iter().map(|&re| (Expr::int(-1), re)).collect();
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target_diff,
        base: Some(sum_pairs),
        ideal_terms: ideal_diag,
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Box-Separable Inequalities for arbitrary `n` box-bounded variables `m_i <= v_i <= M_i`:
/// 1. Kantorovich: `(sum x_i) * (sum 1/x_i) <= C` (`C >= n^2*(m+M)^2/(4*m*M)`).
/// 2. Pólya–Szegő: `(sum a_i^2) * (sum b_i^2) <= C * (sum a_i*b_i)^2`.
/// 3. Grüss: `((sum a_i*b_i)/n - (sum a_i)/n * (sum b_i)/n)^2 <= C`.
pub fn prove_via_box_separable_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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
    let boxes = extract_box_bounds(problem);
    if boxes.len() != problem.variables.len() || problem.variables.len() < 2 {
        return None;
    }
    let (ge_side, le_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    if let Some(cert) = prove_kantorovich_exact(problem, &boxes, ge_side, le_side, limits) {
        return Some(cert);
    }
    if let Some(cert) = prove_polya_szego_exact(problem, &boxes, ge_side, le_side, limits) {
        return Some(cert);
    }
    if let Some(cert) = prove_gruss_exact(problem, &boxes, ge_side, le_side, limits) {
        return Some(cert);
    }
    None
}

fn prove_kantorovich_exact(
    problem: &Problem,
    boxes: &BTreeMap<String, (BigRational, usize, BigRational, usize)>,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let c_val = ge_side.eval_rational(&BTreeMap::new()).ok()?;
    let n = problem.variables.len();
    if !(2..=12).contains(&n) || le_side.denominators().is_empty() {
        return None;
    }
    // Require uniform positive box `[m, M]` (`0 < m < M`) across all `n` variables.
    let first_b = boxes.get(&problem.variables[0])?;
    let (m_lo, m_hi) = (first_b.0.clone(), first_b.2.clone());
    if !m_lo.is_positive() || m_hi <= m_lo {
        return None;
    }
    for v in &problem.variables[1..] {
        let b = boxes.get(v)?;
        if b.0 != m_lo || b.2 != m_hi {
            return None;
        }
    }
    let n_rat = BigRational::from_integer(BigInt::from(n));
    let m_sum = &m_lo + &m_hi;
    let four_prod = BigRational::from_integer(4.into()) * &m_lo * &m_hi;
    let sharp_c = &n_rat * &n_rat * &m_sum * &m_sum / &four_prod;
    if c_val < sharp_c {
        return None;
    }

    // Check `le_side == (sum x_i) * (sum 1/x_i)`.
    let sum_x_e = sum_exprs(
        &problem
            .variables
            .iter()
            .map(|v| Expr::Var(v.clone()))
            .collect::<Vec<_>>(),
    )?;
    let sum_inv_e = sum_exprs(
        &problem
            .variables
            .iter()
            .map(|v| Expr::mk_div(Expr::int(1), Expr::Var(v.clone())))
            .collect::<Vec<_>>(),
    )?;
    let expected_le = Expr::mk_mul(sum_x_e.clone(), sum_inv_e);
    let (ln, ld) = Poly::rational_from_expr(le_side, limits).ok()?;
    let (en, ed) = Poly::rational_from_expr(&expected_le, limits).ok()?;
    if ln.mul(&ed, limits).ok()? != en.mul(&ld, limits).ok()? {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    // Prove every `x_i > 0` from `x_i >= m > 0`!
    let m_pos = builder.push_step(L0Rule::ConstPos(m_lo.clone()));
    let mut x_pos = Vec::with_capacity(n);
    let mut box_prod = Vec::with_capacity(n);
    for v in &problem.variables {
        let (_, lo_idx, _, hi_idx) = boxes.get(v)?;
        let a_lo = builder.push_step(L0Rule::Assume(*lo_idx)); // `x_i - m >= 0`
        let a_hi = builder.push_step(L0Rule::Assume(*hi_idx)); // `M - x_i >= 0`
        let xp_raw = builder.push_step(L0Rule::AddNonNeg(a_lo, m_pos));
        let xp = builder.push_step(L0Rule::PolyIdentity {
            target: Expr::Var(v.clone()),
            base: Some(xp_raw),
            ideal_terms: vec![],
        });
        builder.pos_steps.insert(Poly::var(v), xp);
        builder.denom_guards.push((Expr::Var(v.clone()), xp));
        x_pos.push(xp);
        box_prod.push(builder.push_step(L0Rule::MulNonNeg(a_lo, a_hi)));
    }
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let sum_x_pos = sum_steps(&mut builder, &x_pos)?;
    let prod_x_pos = prod_steps(&mut builder, &x_pos, true)?;

    // Part 1: `S * sum_i (x_i - m)*(M - x_i) * prod_{j!=i} x_j >= 0`
    let mut p1_terms = Vec::with_capacity(n);
    for (i, &bp) in box_prod.iter().enumerate().take(n) {
        let mut rest = Vec::with_capacity(n - 1);
        for (j, &xp) in x_pos.iter().enumerate() {
            if j != i {
                rest.push(xp);
            }
        }
        let rx = prod_steps(&mut builder, &rest, true)?;
        let t1 = builder.push_step(L0Rule::MulNonNeg(bp, rx));
        p1_terms.push(builder.push_step(L0Rule::MulNonNeg(sum_x_pos, t1)));
    }
    let part1 = sum_steps(&mut builder, &p1_terms)?;

    // Part 2: `(1/4) * (2*S - n*(m+M))^2 * prod x_j >= 0`
    let sq_diff = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
        Expr::mk_mul(Expr::int(2), sum_x_e),
        Expr::Num(&n_rat * &m_sum),
    )));
    let quarter = builder.push_step(L0Rule::ConstPos(BigRational::new(1.into(), 4.into())));
    let q_sq = builder.push_step(L0Rule::MulNonNeg(quarter, sq_diff));
    let part2 = builder.push_step(L0Rule::MulNonNeg(q_sq, prod_x_pos));

    let mut total_scaled = builder.push_step(L0Rule::AddNonNeg(part1, part2));
    // Add surplus `(c_val - sharp_c) * m * M * prod x_j >= 0` if `c_val > sharp_c`.
    let surplus = &c_val - &sharp_c;
    if surplus.is_positive() {
        let sc = builder.push_step(L0Rule::ConstPos(&surplus * &m_lo * &m_hi));
        let sp = builder.push_step(L0Rule::MulNonNeg(sc, prod_x_pos));
        total_scaled = builder.push_step(L0Rule::AddNonNeg(total_scaled, sp));
    }

    // Divide by `m * M > 0` (via `ConstPos(1 / (m*M))`!) and align with `orig_diff`.
    let inv_prod = builder.push_step(L0Rule::ConstPos((&m_lo * &m_hi).recip()));
    let base_ge = builder.push_step(L0Rule::MulNonNeg(inv_prod, total_scaled));

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let orig_diff = match problem.goal.op {
        RelOp::Ge => nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => nr
            .mul(&dl, limits)
            .ok()?
            .sub(&nl.mul(&dr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };
    // Account for constant denominator of `c_val` (e.g. `225/8` has `dr = 8`!).
    let base_poly = {
        let prod_x_p = problem
            .variables
            .iter()
            .try_fold(Poly::one(), |acc, v| acc.mul(&Poly::var(v), limits))
            .ok()?;
        prod_x_p.scale(&c_val).sub(&en, limits).ok()?
    };
    let final_step = if base_poly == orig_diff {
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_diff.to_expr(),
            base: Some(base_ge),
            ideal_terms: vec![],
        })
    } else {
        let (_, blc) = base_poly.terms().iter().next_back()?;
        let (_, olc) = orig_diff.terms().iter().next_back()?;
        let ratio = olc / blc;
        if !ratio.is_positive() || base_poly.scale(&ratio) != orig_diff {
            return None;
        }
        let r_pos = builder.push_step(L0Rule::ConstPos(ratio));
        let scaled = builder.push_step(L0Rule::MulNonNeg(r_pos, base_ge));
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_diff.to_expr(),
            base: Some(scaled),
            ideal_terms: vec![],
        })
    };
    let cert = builder.finish(final_step);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Split `2*k` box-bounded variables into paired blocks `(a_1..a_k, b_1..b_k)` when `a_i in [ma, Ma]`
/// and `b_i in [mb, Mb]`.
#[allow(clippy::type_complexity)]
fn split_paired_box_vars(
    problem: &Problem,
    boxes: &BTreeMap<String, (BigRational, usize, BigRational, usize)>,
) -> Option<(
    Vec<String>,
    BigRational,
    BigRational,
    Vec<String>,
    BigRational,
    BigRational,
)> {
    let total = problem.variables.len();
    if total < 4 || !total.is_multiple_of(2) || total > 16 {
        return None;
    }
    let k = total / 2;
    let a_vars: Vec<String> = problem.variables[..k].to_vec();
    let b_vars: Vec<String> = problem.variables[k..].to_vec();
    let (ma, _, hi_a, _) = boxes.get(&a_vars[0])?;
    let (mb, _, hi_b, _) = boxes.get(&b_vars[0])?;
    for v in &a_vars[1..] {
        let b = boxes.get(v)?;
        if &b.0 != ma || &b.2 != hi_a {
            return None;
        }
    }
    for v in &b_vars[1..] {
        let b = boxes.get(v)?;
        if &b.0 != mb || &b.2 != hi_b {
            return None;
        }
    }
    Some((
        a_vars,
        ma.clone(),
        hi_a.clone(),
        b_vars,
        mb.clone(),
        hi_b.clone(),
    ))
}

fn prove_polya_szego_exact(
    problem: &Problem,
    boxes: &BTreeMap<String, (BigRational, usize, BigRational, usize)>,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if ge_side
        .denominators()
        .iter()
        .any(|d| !d.free_vars().is_empty())
        || le_side
            .denominators()
            .iter()
            .any(|d| !d.free_vars().is_empty())
    {
        return None;
    }
    let (a_vars, ma, hi_a, b_vars, mb, hi_b) = split_paired_box_vars(problem, boxes)?;
    if !ma.is_positive() || !mb.is_positive() || hi_a <= ma || hi_b <= mb {
        return None;
    }
    let k = a_vars.len();
    let sum_a2_e = sum_exprs(
        &a_vars
            .iter()
            .map(|v| Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2)))
            .collect::<Vec<_>>(),
    )?;
    let sum_b2_e = sum_exprs(
        &b_vars
            .iter()
            .map(|v| Expr::mk_pow(Expr::Var(v.clone()), Expr::int(2)))
            .collect::<Vec<_>>(),
    )?;
    let dot_e = sum_exprs(
        &a_vars
            .iter()
            .zip(&b_vars)
            .map(|(a, b)| Expr::mk_mul(Expr::Var(a.clone()), Expr::Var(b.clone())))
            .collect::<Vec<_>>(),
    )?;
    let a2_b2_p =
        Poly::from_expr(&Expr::mk_mul(sum_a2_e.clone(), sum_b2_e.clone()), limits).ok()?;
    let dot2_p = Poly::from_expr(&Expr::mk_pow(dot_e.clone(), Expr::int(2)), limits).ok()?;
    let le_p = Poly::from_expr(le_side, limits).ok()?;
    let ge_p = Poly::from_expr(ge_side, limits).ok()?;
    if le_p != a2_b2_p {
        return None;
    }
    let (_, glc) = ge_p.terms().iter().next_back()?;
    let (_, dlc) = dot2_p.terms().iter().next_back()?;
    let c_val = glc / dlc;
    if !c_val.is_positive() || dot2_p.scale(&c_val) != ge_p {
        return None;
    }
    // Ratio bounds `m_lo = mb / hi_a <= b_i / a_i <= hi_b / ma = m_hi`.
    let m_lo = &mb / &hi_a;
    let m_hi = &hi_b / &ma;
    let m_sum = &m_lo + &m_hi;
    let four_prod = BigRational::from_integer(4.into()) * &m_lo * &m_hi;
    let sharp_c = &m_sum * &m_sum / &four_prod;
    if c_val < sharp_c {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let c_hi = builder.push_step(L0Rule::ConstPos(m_hi.clone()));
    let c_lo = builder.push_step(L0Rule::ConstPos(m_lo.clone()));
    let mut d_steps = Vec::with_capacity(k);
    let mut a2_steps = Vec::with_capacity(k);
    let mut b2_steps = Vec::with_capacity(k);
    let mut ab_steps = Vec::with_capacity(k);
    let ma_pos = builder.push_step(L0Rule::ConstPos(ma.clone()));
    let mb_pos = builder.push_step(L0Rule::ConstPos(mb.clone()));
    for i in 0..k {
        let (_, alo_i, _, ahi_i) = boxes.get(&a_vars[i])?;
        let (_, blo_i, _, bhi_i) = boxes.get(&b_vars[i])?;
        let a_lo = builder.push_step(L0Rule::Assume(*alo_i)); // `a_i - ma >= 0`
        let a_hi = builder.push_step(L0Rule::Assume(*ahi_i)); // `hi_a - a_i >= 0`
        let b_lo = builder.push_step(L0Rule::Assume(*blo_i)); // `b_i - mb >= 0`
        let b_hi = builder.push_step(L0Rule::Assume(*bhi_i)); // `hi_b - b_i >= 0`
        // `m_hi*a_i - b_i = m_hi*(a_i - ma) + (hi_b - b_i) >= 0`
        let t1 = builder.push_step(L0Rule::MulNonNeg(c_hi, a_lo));
        let f1 = builder.push_step(L0Rule::AddNonNeg(t1, b_hi));
        // `b_i - m_lo*a_i = (b_i - mb) + m_lo*(hi_a - a_i) >= 0`
        let t2 = builder.push_step(L0Rule::MulNonNeg(c_lo, a_hi));
        let f2 = builder.push_step(L0Rule::AddNonNeg(b_lo, t2));
        d_steps.push(builder.push_step(L0Rule::MulNonNeg(f1, f2)));

        let ai_pos = builder.push_step(L0Rule::AddNonNeg(a_lo, ma_pos));
        let bi_pos = builder.push_step(L0Rule::AddNonNeg(b_lo, mb_pos));
        a2_steps.push(builder.push_step(L0Rule::SquareNonNeg(Expr::Var(a_vars[i].clone()))));
        b2_steps.push(builder.push_step(L0Rule::SquareNonNeg(Expr::Var(b_vars[i].clone()))));
        ab_steps.push(builder.push_step(L0Rule::MulNonNeg(ai_pos, bi_pos)));
    }
    // `sum_d = (m_lo+m_hi)*S - (B + m_lo*m_hi*A) >= 0`
    let sum_d = sum_steps(&mut builder, &d_steps)?;
    let sum_a2_nn = sum_steps(&mut builder, &a2_steps)?;
    let sum_b2_nn = sum_steps(&mut builder, &b2_steps)?;
    let sum_ab_nn = sum_steps(&mut builder, &ab_steps)?;
    let prod_pos = builder.push_step(L0Rule::ConstPos(&m_lo * &m_hi));
    let sum_pos = builder.push_step(L0Rule::ConstPos(m_sum));
    let prod_a = builder.push_step(L0Rule::MulNonNeg(prod_pos, sum_a2_nn));
    let b_plus_pa = builder.push_step(L0Rule::AddNonNeg(sum_b2_nn, prod_a));
    let sum_s = builder.push_step(L0Rule::MulNonNeg(sum_pos, sum_ab_nn));
    let conj_nn = builder.push_step(L0Rule::AddNonNeg(sum_s, b_plus_pa));
    // `((m_lo+m_hi)*S)^2 - (B + m_lo*m_hi*A)^2 >= 0`
    let sq_diff = builder.push_step(L0Rule::MulNonNeg(sum_d, conj_nn));
    // `+ (B - m_lo*m_hi*A)^2 >= 0` => `(m_lo+m_hi)^2 * S^2 - 4*m_lo*m_hi*A*B >= 0`
    let b_minus_pa_sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
        sum_b2_e,
        Expr::mk_mul(Expr::Num(&m_lo * &m_hi), sum_a2_e),
    )));
    let four_core = builder.push_step(L0Rule::AddNonNeg(sq_diff, b_minus_pa_sq));
    let inv_four = builder.push_step(L0Rule::ConstPos(four_prod.recip()));
    let mut main_ge = builder.push_step(L0Rule::MulNonNeg(inv_four, four_core));
    let surplus = &c_val - &sharp_c;
    if surplus.is_positive() {
        let sc = builder.push_step(L0Rule::ConstPos(surplus));
        let dot_sq = builder.push_step(L0Rule::SquareNonNeg(dot_e));
        let extra = builder.push_step(L0Rule::MulNonNeg(sc, dot_sq));
        main_ge = builder.push_step(L0Rule::AddNonNeg(main_ge, extra));
    }
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if dl.degree() != 0 || dr.degree() != 0 {
        return None;
    }
    let orig_diff = match problem.goal.op {
        RelOp::Ge => nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => nr
            .mul(&dl, limits)
            .ok()?
            .sub(&nl.mul(&dr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };
    let base_poly = ge_p.sub(&le_p, limits).ok()?;
    let concl = if base_poly == orig_diff {
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_diff.to_expr(),
            base: Some(main_ge),
            ideal_terms: vec![],
        })
    } else {
        let (_, blc) = base_poly.terms().iter().next_back()?;
        let (_, olc) = orig_diff.terms().iter().next_back()?;
        let ratio = olc / blc;
        if !ratio.is_positive() || base_poly.scale(&ratio) != orig_diff {
            return None;
        }
        let r_pos = builder.push_step(L0Rule::ConstPos(ratio));
        let scaled = builder.push_step(L0Rule::MulNonNeg(r_pos, main_ge));
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_diff.to_expr(),
            base: Some(scaled),
            ideal_terms: vec![],
        })
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn prove_gruss_exact(
    problem: &Problem,
    boxes: &BTreeMap<String, (BigRational, usize, BigRational, usize)>,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if ge_side
        .denominators()
        .iter()
        .any(|d| !d.free_vars().is_empty())
        || le_side
            .denominators()
            .iter()
            .any(|d| !d.free_vars().is_empty())
    {
        return None;
    }
    let c_val = ge_side.eval_rational(&BTreeMap::new()).ok()?;
    let (a_vars, ma, hi_a, b_vars, mb, hi_b) = split_paired_box_vars(problem, boxes)?;
    if hi_a <= ma || hi_b <= mb {
        return None;
    }
    let k = a_vars.len();
    let k_rat = BigRational::from_integer(BigInt::from(k));
    let span_a = &hi_a - &ma;
    let span_b = &hi_b - &mb;
    let sharp_c = &span_a * &span_a * &span_b * &span_b / BigRational::from_integer(16.into());
    if c_val < sharp_c {
        return None;
    }
    // Check `le_side == ((sum a_i b_i)/k - (sum a_i)/k * (sum b_i)/k)^2`.
    let mu_a_e = Expr::mk_div(
        sum_exprs(
            &a_vars
                .iter()
                .map(|v| Expr::Var(v.clone()))
                .collect::<Vec<_>>(),
        )?,
        Expr::int(k as i64),
    );
    let mu_b_e = Expr::mk_div(
        sum_exprs(
            &b_vars
                .iter()
                .map(|v| Expr::Var(v.clone()))
                .collect::<Vec<_>>(),
        )?,
        Expr::int(k as i64),
    );
    let dot_avg_e = Expr::mk_div(
        sum_exprs(
            &a_vars
                .iter()
                .zip(&b_vars)
                .map(|(a, b)| Expr::mk_mul(Expr::Var(a.clone()), Expr::Var(b.clone())))
                .collect::<Vec<_>>(),
        )?,
        Expr::int(k as i64),
    );
    let cov_e = Expr::mk_sub(dot_avg_e, Expr::mk_mul(mu_a_e.clone(), mu_b_e.clone()));
    let expected_le_p = Poly::from_expr(&Expr::mk_pow(cov_e, Expr::int(2)), limits).ok()?;
    let le_p = Poly::from_expr(le_side, limits).ok()?;
    if le_p != expected_le_p {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let inv_k = builder.push_step(L0Rule::ConstPos(k_rat.recip()));
    let quarter = builder.push_step(L0Rule::ConstPos(BigRational::new(1.into(), 4.into())));

    // `B_a = (1/4)*(Ma - ma)^2 - Var(a) = (1/4)*(2*mu_a - ma - Ma)^2 + (1/k)*sum (Ma-a_i)(a_i-ma) >= 0`
    let mut box_a = Vec::with_capacity(k);
    let mut box_b = Vec::with_capacity(k);
    let mut va_terms = Vec::with_capacity(k);
    for i in 0..k {
        let (_, alo_i, _, ahi_i) = boxes.get(&a_vars[i])?;
        let (_, blo_i, _, bhi_i) = boxes.get(&b_vars[i])?;
        let al = builder.push_step(L0Rule::Assume(*alo_i));
        let ah = builder.push_step(L0Rule::Assume(*ahi_i));
        let bl = builder.push_step(L0Rule::Assume(*blo_i));
        let bh = builder.push_step(L0Rule::Assume(*bhi_i));
        box_a.push(builder.push_step(L0Rule::MulNonNeg(al, ah)));
        box_b.push(builder.push_step(L0Rule::MulNonNeg(bl, bh)));
        va_terms.push(builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            Expr::Var(a_vars[i].clone()),
            mu_a_e.clone(),
        ))));
    }
    let avg_box_a = {
        let s = sum_steps(&mut builder, &box_a)?;
        builder.push_step(L0Rule::MulNonNeg(inv_k, s))
    };
    let avg_box_b = {
        let s = sum_steps(&mut builder, &box_b)?;
        builder.push_step(L0Rule::MulNonNeg(inv_k, s))
    };
    let sq_ma = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
        Expr::mk_mul(Expr::int(2), mu_a_e.clone()),
        Expr::Num(&ma + &hi_a),
    )));
    let q_ma = builder.push_step(L0Rule::MulNonNeg(quarter, sq_ma));
    let ba_nn = builder.push_step(L0Rule::AddNonNeg(q_ma, avg_box_a));

    let sq_mb = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
        Expr::mk_mul(Expr::int(2), mu_b_e.clone()),
        Expr::Num(&mb + &hi_b),
    )));
    let q_mb = builder.push_step(L0Rule::MulNonNeg(quarter, sq_mb));
    let bb_nn = builder.push_step(L0Rule::AddNonNeg(q_mb, avg_box_b));

    let va_nn = {
        let s = sum_steps(&mut builder, &va_terms)?;
        builder.push_step(L0Rule::MulNonNeg(inv_k, s))
    };

    // `CS = Var(a)*Var(b) - Cov^2 = (1/k^2) * sum_{i<j} ((a_i - mu_a)*(b_j - mu_b) - (a_j - mu_a)*(b_i - mu_b))^2 >= 0`
    let mut cs_terms = Vec::new();
    for i in 0..k {
        for j in (i + 1)..k {
            let da_i = Expr::mk_sub(Expr::Var(a_vars[i].clone()), mu_a_e.clone());
            let db_j = Expr::mk_sub(Expr::Var(b_vars[j].clone()), mu_b_e.clone());
            let da_j = Expr::mk_sub(Expr::Var(a_vars[j].clone()), mu_a_e.clone());
            let db_i = Expr::mk_sub(Expr::Var(b_vars[i].clone()), mu_b_e.clone());
            cs_terms.push(builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::mk_mul(da_i, db_j),
                Expr::mk_mul(da_j, db_i),
            ))));
        }
    }
    let cs_sum = sum_steps(&mut builder, &cs_terms)?;
    let inv_k2 = builder.push_step(L0Rule::ConstPos((&k_rat * &k_rat).recip()));
    let cs_nn = builder.push_step(L0Rule::MulNonNeg(inv_k2, cs_sum));

    // Combine: `((Mb-mb)^2/4) * B_a + Var(a) * B_b + CS (+ surplus) == c_val - Cov^2`
    let vb_max = builder.push_step(L0Rule::ConstPos(
        &span_b * &span_b / BigRational::from_integer(4.into()),
    ));
    let p1 = builder.push_step(L0Rule::MulNonNeg(vb_max, ba_nn));
    let p2 = builder.push_step(L0Rule::MulNonNeg(va_nn, bb_nn));
    let p12 = builder.push_step(L0Rule::AddNonNeg(p1, p2));
    let mut total = builder.push_step(L0Rule::AddNonNeg(p12, cs_nn));
    let surplus = &c_val - &sharp_c;
    if surplus.is_positive() {
        let sc = builder.push_step(L0Rule::ConstPos(surplus));
        total = builder.push_step(L0Rule::AddNonNeg(total, sc));
    }

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if dl.degree() != 0 || dr.degree() != 0 {
        return None;
    }
    let orig_diff = match problem.goal.op {
        RelOp::Ge => nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => nr
            .mul(&dl, limits)
            .ok()?
            .sub(&nl.mul(&dr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };
    let base_poly = Poly::constant(c_val).sub(&le_p, limits).ok()?;
    let concl = if base_poly == orig_diff {
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_diff.to_expr(),
            base: Some(total),
            ideal_terms: vec![],
        })
    } else {
        let (_, blc) = base_poly.terms().iter().next_back()?;
        let (_, olc) = orig_diff.terms().iter().next_back()?;
        let ratio = olc / blc;
        if !ratio.is_positive() || base_poly.scale(&ratio) != orig_diff {
            return None;
        }
        let r_pos = builder.push_step(L0Rule::ConstPos(ratio));
        let scaled = builder.push_step(L0Rule::MulNonNeg(r_pos, total));
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_diff.to_expr(),
            base: Some(scaled),
            ideal_terms: vec![],
        })
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 general Schur's inequality for arbitrary integer degree `r in 1..=20`:
/// `c * (a^r*(a-b)*(a-c) + b^r*(b-a)*(b-c) + c^r*(c-a)*(c-b)) >= 0`
/// for any `r >= 1` when `a, b, c >= 0`, and for any even `r >= 2` on unconstrained real `a, b, c`.
/// Proved via a depth-3/4 WLOG `CaseSplitCert` over the 6 total orderings of `(a, b, c)`.
pub fn prove_via_schur_even_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem
        .goal
        .lhs
        .denominators()
        .iter()
        .any(|d| !d.free_vars().is_empty())
        || problem
            .goal
            .rhs
            .denominators()
            .iter()
            .any(|d| !d.free_vars().is_empty())
    {
        return None;
    }
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if dl.degree() != 0 || dr.degree() != 0 {
        return None;
    }
    let orig_diff = match problem.goal.op {
        RelOp::Ge => nl
            .mul(&dr, limits)
            .ok()?
            .sub(&nr.mul(&dl, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => nr
            .mul(&dl, limits)
            .ok()?
            .sub(&nl.mul(&dr, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };
    let deg = orig_diff.is_homogeneous()?;
    if !(3..=22).contains(&deg) {
        return None;
    }
    let r = deg - 2;

    let mut probe_builder = CertBuilder::new(limits);
    probe_builder.seed_assumptions(problem);
    let all_nonneg = problem
        .variables
        .iter()
        .all(|v| probe_builder.nonneg_steps.contains_key(&Poly::var(v)));
    if !all_nonneg && !r.is_multiple_of(2) {
        return None;
    }

    let a = &problem.variables[0];
    let b = &problem.variables[1];
    let c = &problem.variables[2];
    let ea = Expr::Var(a.clone());
    let eb = Expr::Var(b.clone());
    let ec = Expr::Var(c.clone());
    let schur_expr = Expr::mk_add(
        Expr::mk_add(
            Expr::mk_mul(
                Expr::mk_pow(ea.clone(), Expr::int(r as i64)),
                Expr::mk_mul(
                    Expr::mk_sub(ea.clone(), eb.clone()),
                    Expr::mk_sub(ea.clone(), ec.clone()),
                ),
            ),
            Expr::mk_mul(
                Expr::mk_pow(eb.clone(), Expr::int(r as i64)),
                Expr::mk_mul(
                    Expr::mk_sub(eb.clone(), ea.clone()),
                    Expr::mk_sub(eb.clone(), ec.clone()),
                ),
            ),
        ),
        Expr::mk_mul(
            Expr::mk_pow(ec.clone(), Expr::int(r as i64)),
            Expr::mk_mul(
                Expr::mk_sub(ec.clone(), ea.clone()),
                Expr::mk_sub(ec.clone(), eb.clone()),
            ),
        ),
    );
    let schur_p = Poly::from_expr(&schur_expr, limits).ok()?;
    let (_, slc) = schur_p.terms().iter().next_back()?;
    let (_, olc) = orig_diff.terms().iter().next_back()?;
    let ratio = olc / slc;
    if !ratio.is_positive() || schur_p.scale(&ratio) != orig_diff {
        return None;
    }

    let cert = build_schur_ordering_tree(
        problem,
        [a, b, c],
        r,
        &ratio,
        &orig_diff,
        all_nonneg,
        limits,
    )?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn split_problem_pair(problem: &Problem, split_expr: &Expr) -> (Problem, Problem) {
    let mut nonneg_prob = problem.clone();
    nonneg_prob.assumptions.push(Relation {
        lhs: split_expr.clone(),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let mut nonpos_prob = problem.clone();
    nonpos_prob.assumptions.push(Relation {
        lhs: Expr::mk_neg(split_expr.clone()),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    (nonneg_prob, nonpos_prob)
}

fn wrap_case_split(split_expr: Expr, nonneg: ProofCert, nonpos: ProofCert) -> ProofCert {
    ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr,
            nonneg_branch: Box::new(nonneg),
            nonpos_branch: Box::new(nonpos),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    }
}

fn build_schur_ordering_tree(
    problem: &Problem,
    vars: [&str; 3],
    r: u32,
    ratio: &BigRational,
    orig_diff: &Poly,
    all_nonneg: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let [a, b, c] = vars;
    let i0 = problem.assumptions.len();
    let ab_expr = Expr::mk_sub(Expr::Var(a.to_string()), Expr::Var(b.to_string()));
    let (p_ab, p_ba) = split_problem_pair(problem, &ab_expr);

    // Branch 1: `a >= b` (`i0: a - b >= 0`)
    let i1 = i0 + 1;
    let bc_expr = Expr::mk_sub(Expr::Var(b.to_string()), Expr::Var(c.to_string()));
    let (p_abc, p_ab_cb) = split_problem_pair(&p_ab, &bc_expr);
    let cert_abc = build_schur_ordered(
        &p_abc,
        [a, b, c],
        i0,
        i1,
        r,
        ratio,
        orig_diff,
        all_nonneg,
        limits,
    )?;

    let i2 = i1 + 1;
    let ac_expr = Expr::mk_sub(Expr::Var(a.to_string()), Expr::Var(c.to_string()));
    let (p_acb, p_cab) = split_problem_pair(&p_ab_cb, &ac_expr);
    let cert_acb = build_schur_ordered(
        &p_acb,
        [a, c, b],
        i2,
        i1,
        r,
        ratio,
        orig_diff,
        all_nonneg,
        limits,
    )?;
    let cert_cab = build_schur_ordered(
        &p_cab,
        [c, a, b],
        i2,
        i0,
        r,
        ratio,
        orig_diff,
        all_nonneg,
        limits,
    )?;
    let cert_ab_cb = wrap_case_split(ac_expr.clone(), cert_acb, cert_cab);
    let cert_ab = wrap_case_split(bc_expr.clone(), cert_abc, cert_ab_cb);

    // Branch 2: `b >= a` (`i0: -(a - b) = b - a >= 0`)
    let (p_bac, p_ba_ca) = split_problem_pair(&p_ba, &ac_expr);
    let cert_bac = build_schur_ordered(
        &p_bac,
        [b, a, c],
        i0,
        i1,
        r,
        ratio,
        orig_diff,
        all_nonneg,
        limits,
    )?;
    let (p_bca, p_cba) = split_problem_pair(&p_ba_ca, &bc_expr);
    let cert_bca = build_schur_ordered(
        &p_bca,
        [b, c, a],
        i2,
        i1,
        r,
        ratio,
        orig_diff,
        all_nonneg,
        limits,
    )?;
    let cert_cba = build_schur_ordered(
        &p_cba,
        [c, b, a],
        i2,
        i0,
        r,
        ratio,
        orig_diff,
        all_nonneg,
        limits,
    )?;
    let cert_ba_ca = wrap_case_split(bc_expr, cert_bca, cert_cba);
    let cert_ba = wrap_case_split(ac_expr, cert_bac, cert_ba_ca);

    Some(wrap_case_split(ab_expr, cert_ab, cert_ba))
}

#[allow(clippy::too_many_arguments)]
fn build_schur_ordered(
    problem: &Problem,
    ordered: [&str; 3],
    x_ge_y_idx: usize,
    y_ge_z_idx: usize,
    r: u32,
    ratio: &BigRational,
    orig_diff: &Poly,
    all_nonneg: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if all_nonneg {
        return build_schur_leaf(
            problem, ordered, x_ge_y_idx, y_ge_z_idx, r, ratio, orig_diff, None, limits,
        );
    }
    let y_idx = problem.assumptions.len();
    let y_expr = Expr::Var(ordered[1].to_string());
    let (p_y_pos, p_y_neg) = split_problem_pair(problem, &y_expr);
    let cert_pos = build_schur_leaf(
        &p_y_pos,
        ordered,
        x_ge_y_idx,
        y_ge_z_idx,
        r,
        ratio,
        orig_diff,
        Some((true, y_idx)),
        limits,
    )?;
    let cert_neg = build_schur_leaf(
        &p_y_neg,
        ordered,
        x_ge_y_idx,
        y_ge_z_idx,
        r,
        ratio,
        orig_diff,
        Some((false, y_idx)),
        limits,
    )?;
    Some(wrap_case_split(y_expr, cert_pos, cert_neg))
}

fn build_pow_table(builder: &mut CertBuilder, base_step: usize, max_exp: u32) -> Vec<usize> {
    let mut pows = Vec::with_capacity(max_exp as usize + 1);
    pows.push(builder.push_step(L0Rule::ConstPos(BigRational::one())));
    if max_exp >= 1 {
        pows.push(base_step);
        for _ in 2..=max_exp {
            let prev = pows[pows.len() - 1];
            pows.push(builder.push_step(L0Rule::MulNonNeg(prev, base_step)));
        }
    }
    pows
}

#[allow(clippy::too_many_arguments)]
fn build_schur_leaf(
    problem: &Problem,
    ordered: [&str; 3],
    x_ge_y_idx: usize,
    y_ge_z_idx: usize,
    r: u32,
    ratio: &BigRational,
    orig_diff: &Poly,
    y_sign: Option<(bool, usize)>,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let [x, y, z] = ordered;
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    let x_ge_y = builder.push_step(L0Rule::Assume(x_ge_y_idx));
    let y_ge_z = builder.push_step(L0Rule::Assume(y_ge_z_idx));
    let x_ge_z = builder.push_step(L0Rule::AddNonNeg(x_ge_y, y_ge_z));

    let schur_ge = match y_sign {
        None | Some((true, _)) => {
            let (x_nn, y_nn, z_pow_r) = match y_sign {
                None => {
                    let xn = *builder.nonneg_steps.get(&Poly::var(x))?;
                    let yn = *builder.nonneg_steps.get(&Poly::var(y))?;
                    let zn = *builder.nonneg_steps.get(&Poly::var(z))?;
                    let zp = build_pow_step(&mut builder, zn, r, false);
                    (xn, yn, zp)
                }
                Some((true, y_idx)) => {
                    let yn = builder.push_step(L0Rule::Assume(y_idx));
                    let xn = builder.push_step(L0Rule::AddNonNeg(x_ge_y, yn));
                    let half = (r / 2) as i64;
                    let zp = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_pow(
                        Expr::Var(z.to_string()),
                        Expr::int(half),
                    )));
                    (xn, yn, zp)
                }
                _ => return None,
            };
            let x_pows = build_pow_table(&mut builder, x_nn, r);
            let y_pows = build_pow_table(&mut builder, y_nn, r - 1);
            let mut sum_terms = Vec::with_capacity(r as usize);
            for j in 0..r {
                sum_terms.push(builder.push_step(L0Rule::MulNonNeg(
                    x_pows[(r - 1 - j) as usize],
                    y_pows[j as usize],
                )));
            }
            let geom_sum = sum_steps(&mut builder, &sum_terms)?;
            let xr_minus_yr = builder.push_step(L0Rule::MulNonNeg(x_ge_y, geom_sum));
            let t1a = builder.push_step(L0Rule::MulNonNeg(x_pows[r as usize], x_ge_y));
            let t1b = builder.push_step(L0Rule::MulNonNeg(xr_minus_yr, y_ge_z));
            let bracket = builder.push_step(L0Rule::AddNonNeg(t1a, t1b));
            let part1 = builder.push_step(L0Rule::MulNonNeg(x_ge_y, bracket));
            let xz_yz = builder.push_step(L0Rule::MulNonNeg(x_ge_z, y_ge_z));
            let part2 = builder.push_step(L0Rule::MulNonNeg(z_pow_r, xz_yz));
            builder.push_step(L0Rule::AddNonNeg(part1, part2))
        }
        Some((false, neg_y_idx)) => {
            let v_nn = builder.push_step(L0Rule::Assume(neg_y_idx)); // `-y >= 0`
            let u_nn = builder.push_step(L0Rule::AddNonNeg(y_ge_z, v_nn)); // `-z >= 0`
            let half = (r / 2) as i64;
            let x_pow_r = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_pow(
                Expr::Var(x.to_string()),
                Expr::int(half),
            )));
            let z_pow_r = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_pow(
                Expr::Var(z.to_string()),
                Expr::int(half),
            )));
            let u_pows = build_pow_table(&mut builder, u_nn, r - 1);
            let v_pows = build_pow_table(&mut builder, v_nn, r - 1);
            let mut sum_terms = Vec::with_capacity(r as usize);
            for j in 0..r {
                sum_terms.push(builder.push_step(L0Rule::MulNonNeg(
                    u_pows[(r - 1 - j) as usize],
                    v_pows[j as usize],
                )));
            }
            let geom_sum = sum_steps(&mut builder, &sum_terms)?;
            let zr_minus_yr = builder.push_step(L0Rule::MulNonNeg(y_ge_z, geom_sum));
            let t2a = builder.push_step(L0Rule::MulNonNeg(z_pow_r, y_ge_z));
            let t2b = builder.push_step(L0Rule::MulNonNeg(zr_minus_yr, x_ge_y));
            let bracket = builder.push_step(L0Rule::AddNonNeg(t2a, t2b));
            let part2 = builder.push_step(L0Rule::MulNonNeg(y_ge_z, bracket));
            let xy_xz = builder.push_step(L0Rule::MulNonNeg(x_ge_y, x_ge_z));
            let part1 = builder.push_step(L0Rule::MulNonNeg(x_pow_r, xy_xz));
            builder.push_step(L0Rule::AddNonNeg(part1, part2))
        }
    };

    let scaled = if ratio.is_one() {
        schur_ge
    } else {
        let r_pos = builder.push_step(L0Rule::ConstPos(ratio.clone()));
        builder.push_step(L0Rule::MulNonNeg(r_pos, schur_ge))
    };
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: orig_diff.to_expr(),
        base: Some(scaled),
        ideal_terms: vec![],
    });
    Some(builder.finish(concl))
}
