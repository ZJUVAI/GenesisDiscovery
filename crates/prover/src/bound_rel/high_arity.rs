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

/// Extract `(f_i, g_i_expr)` from a term `f_i / sqrt(g_i)` (or `(c * f_i) / (k * sqrt(g_i))`),
/// where `f_i` and `g_i` are radical-free polynomials.
fn extract_rad_frac_term(e: &Expr, limits: PolyLimits) -> Option<(Poly, Expr)> {
    match e {
        Expr::Div(num, den) => {
            if num.has_radicals() {
                return None;
            }
            if let Expr::Call(name, args) = den.as_ref()
                && name == "sqrt"
                && args.len() == 1
                && !args[0].has_radicals()
            {
                let f = Poly::from_expr(num, limits).ok()?;
                return Some((f, args[0].clone()));
            }
            if let Expr::Mul(a, b) = den.as_ref() {
                for (c_expr, rad_expr) in [(a.as_ref(), b.as_ref()), (b.as_ref(), a.as_ref())] {
                    if let Ok(c) = c_expr.eval_rational(&BTreeMap::new())
                        && c.is_positive()
                        && let Expr::Call(name, args) = rad_expr
                        && name == "sqrt"
                        && args.len() == 1
                        && !args[0].has_radicals()
                    {
                        let f = Poly::from_expr(num, limits)
                            .ok()?
                            .scale(&(BigRational::one() / c));
                        return Some((f, args[0].clone()));
                    }
                }
            }
            None
        }
        Expr::Mul(a, b) => {
            if !a.has_radicals()
                && let Some((f, g)) = extract_rad_frac_term(b, limits)
            {
                let fa = Poly::from_expr(a, limits).ok()?;
                return Some((fa.mul(&f, limits).ok()?, g));
            }
            if !b.has_radicals()
                && let Some((f, g)) = extract_rad_frac_term(a, limits)
            {
                let fb = Poly::from_expr(b, limits).ok()?;
                return Some((fb.mul(&f, limits).ok()?, g));
            }
            None
        }
        _ => None,
    }
}

/// Square a product/quotient expression eliminating `sqrt(...)`, returning radical-free `C^2`.
fn square_rhs_elim_sqrt(e: &Expr) -> Option<Expr> {
    if !e.has_radicals() {
        return Some(Expr::mk_pow(e.clone(), Expr::int(2)));
    }
    match e {
        Expr::Neg(a) => square_rhs_elim_sqrt(a),
        Expr::Call(name, args) if name == "sqrt" && args.len() == 1 && !args[0].has_radicals() => {
            Some(args[0].clone())
        }
        Expr::Mul(a, b) => Some(Expr::mk_mul(
            square_rhs_elim_sqrt(a)?,
            square_rhs_elim_sqrt(b)?,
        )),
        Expr::Div(a, b) => Some(Expr::mk_div(
            square_rhs_elim_sqrt(a)?,
            square_rhs_elim_sqrt(b)?,
        )),
        _ => None,
    }
}

/// Prove `poly > 0` using `builder.prove_pos`, with fallback to `NonNegSquareDiff` on `poly^2 > 0`
/// (handles e.g. `a, b, c >= 0, a*b + b*c + c*a > 0 |- b + c + 7*a > 0`) and bounded SOS escalation.
fn prove_pos_escalated(
    builder: &mut CertBuilder,
    problem: &Problem,
    poly: &Poly,
    budget: &mut usize,
    limits: PolyLimits,
) -> Option<usize> {
    let expr = poly.to_expr();
    if let Some(s) = builder.prove_pos(&expr) {
        return Some(s);
    }
    // Try `poly >= 0` + `poly^2 > 0` via `NonNegSquareDiff` (e.g. `ab+bc+ca > 0 |- c1*a+c2*b+c3*c > 0`).
    if let Some(nn) = builder.prove_nonneg(&expr)
        && let Ok(sq) = poly.mul(poly, limits)
        && let Some(sq_pos) = builder.prove_pos(&sq.to_expr()).or_else(|| {
            // Check if `sq = sum (c_k * p_k) + nonneg` against strict positive assumptions of degree 2.
            if sq.degree() == 2 {
                let pos_deg2: Vec<(Poly, usize)> = builder
                    .pos_steps
                    .iter()
                    .filter(|(p, _)| p.degree() == 2)
                    .map(|(p, &s)| (p.clone(), s))
                    .collect();
                for (gp, gs) in pos_deg2 {
                    // Find maximum positive rational `t` such that `sq - t * gp` has all nonneg coeffs.
                    let mut min_ratio: Option<BigRational> = None;
                    let mut ok = true;
                    for (m, gc) in gp.terms() {
                        if !gc.is_positive() {
                            ok = false;
                            break;
                        }
                        let Some(sc) = sq.terms().get(m) else {
                            ok = false;
                            break;
                        };
                        if !sc.is_positive() {
                            ok = false;
                            break;
                        }
                        let ratio = sc / gc;
                        min_ratio = Some(match min_ratio {
                            None => ratio,
                            Some(prev) => prev.min(ratio),
                        });
                    }
                    if ok
                        && let Some(t) = min_ratio
                        && t.is_positive()
                        && let Ok(rem) = sq.sub(&gp.scale(&t), limits)
                        && let Some(rem_nn) = builder.prove_nonneg(&rem.to_expr())
                    {
                        let t_pos = builder.push_step(L0Rule::ConstPos(t));
                        let scaled_g = builder.push_step(L0Rule::MulPos(t_pos, gs));
                        let sum_s = builder.push_step(L0Rule::AddNonNeg(scaled_g, rem_nn));
                        let sq_id = builder.push_step(L0Rule::PolyIdentity {
                            target: sq.to_expr(),
                            base: Some(sum_s),
                            ideal_terms: vec![],
                        });
                        return Some(sq_id);
                    }
                }
            }
            None
        })
    {
        let zero_nn = builder.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
        let diff_gt = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: nn,
            rhs_nonneg: zero_nn,
            sq_diff: sq_pos,
        });
        let id = builder.push_step(L0Rule::PolyIdentity {
            target: expr,
            base: Some(diff_gt),
            ideal_terms: vec![],
        });
        builder.pos_steps.insert(poly.clone(), id);
        builder.nonneg_steps.insert(poly.clone(), id);
        return Some(id);
    }
    if *budget > 0 && poly.degree() <= 4 && poly.num_terms() <= 48 {
        let ob = proof::DomainObligation {
            problem: Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: poly.to_expr(),
                    op: RelOp::Gt,
                    rhs: Expr::int(0),
                },
            },
            required_sign: proof::Sign::Positive,
        };
        if let Some(cert) = crate::sos::prove_domain_obligation(&ob, budget, limits)
            && cert.radical_lifts.is_empty()
            && cert.homogenization.is_none()
            && cert.case_split.is_none()
            && cert.denom_guards.is_empty()
        {
            let offset = builder.steps.len();
            for r in &cert.steps {
                builder.push_step(proof::relocate::shift_rule(r, offset));
            }
            let id = offset + cert.conclusion;
            builder.pos_steps.insert(poly.clone(), id);
            builder.nonneg_steps.insert(poly.clone(), id);
            return Some(id);
        }
    }
    None
}

/// Sample feasible `f64` points on `problem` (for fast search-only candidate weight screening).
fn sample_feasible_points_f64(problem: &Problem, max_pts: usize) -> Vec<BTreeMap<String, f64>> {
    let n = problem.variables.len();
    let mut pts: Vec<BTreeMap<String, f64>> = Vec::with_capacity(max_pts);
    let mut state: u64 = 0x5EED_CAFE_1234_5679 ^ (n as u64);
    let mut next_f64 = || -> f64 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state as f64) / (u64::MAX as f64)
    };
    let eq_assumps: Vec<&Relation> = problem
        .assumptions
        .iter()
        .filter(|a| a.op == RelOp::Eq)
        .collect();
    // Deterministic corner / near-boundary + random points.
    let mut seeds: Vec<Vec<f64>> = vec![vec![1.0; n]];
    if n >= 2 {
        for i in 0..n {
            let mut v = vec![0.2; n];
            v[i] = 2.5;
            seeds.push(v);
            let mut v2 = vec![1.0; n];
            v2[i] = 0.05;
            seeds.push(v2);
        }
    }
    for _ in 0..160 {
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(10.0_f64.powf(next_f64() * 2.2 - 1.1));
        }
        seeds.push(v);
    }
    for mut v in seeds {
        if pts.len() >= max_pts {
            break;
        }
        // Simple radial projection if there is 1 homogeneous-like equality constraint.
        if eq_assumps.len() == 1 {
            let eq = eq_assumps[0];
            let eval_t = |t: f64| -> Option<f64> {
                let env: BTreeMap<String, f64> = problem
                    .variables
                    .iter()
                    .cloned()
                    .zip(v.iter().map(|x| x * t))
                    .collect();
                Some(eq.lhs.eval_f64(&env)? - eq.rhs.eval_f64(&env)?)
            };
            let mut lo = 1e-3f64;
            let mut hi = 1e2f64;
            if let (Some(mut flo), Some(fhi)) = (eval_t(lo), eval_t(hi))
                && flo.is_finite()
                && fhi.is_finite()
                && flo * fhi <= 0.0
            {
                for _ in 0..32 {
                    let mid = (lo * hi).sqrt();
                    let Some(fm) = eval_t(mid) else {
                        break;
                    };
                    if !fm.is_finite() {
                        break;
                    }
                    if flo * fm <= 0.0 {
                        hi = mid;
                    } else {
                        lo = mid;
                        flo = fm;
                    }
                }
                let t = (lo * hi).sqrt();
                for x in &mut v {
                    *x *= t;
                }
            }
        }
        let env: BTreeMap<String, f64> = problem.variables.iter().cloned().zip(v).collect();
        let feasible = problem.assumptions.iter().all(|a| {
            let (Some(lv), Some(rv)) = (a.lhs.eval_f64(&env), a.rhs.eval_f64(&env)) else {
                return false;
            };
            if !lv.is_finite() || !rv.is_finite() {
                return false;
            }
            match a.op {
                RelOp::Eq => (lv - rv).abs() <= 1e-5 * (1.0 + lv.abs() + rv.abs()),
                RelOp::Ge => lv >= rv - 1e-7,
                RelOp::Gt => lv > rv,
                RelOp::Le => lv <= rv + 1e-7,
                RelOp::Lt => lv < rv,
                RelOp::Ne => (lv - rv).abs() > 1e-7,
            }
        });
        if feasible {
            pts.push(env);
        }
    }
    pts
}

/// Pure-L0 Weighted Radical-Fraction `(3/2, 3)` Hölder Prover:
/// For `sum_{i=1}^n f_i / sqrt(g_i) >= C` (or `> C`, where `C` is a positive rational,
/// `c0 / sqrt(d)`, `c0 * sqrt(d)`, or `sqrt(P / Q)` with `C^2 = C_num / C_den`),
/// certifies in pure L0 (`RadicalLift` `r_i = sqrt(g_i) > 0`, `r_i^2 = g_i`, zero cube roots):
///   `(sum f_i / sqrt(g_i))^2 * (sum f_i * g_i * w_i^3) >= (sum f_i * w_i)^3`
/// across candidate nonnegative weights `w_i in {1, v_i, v_i + beta*v_{(i+2)%n},
/// v_i + alpha*v_{(i+1)%n} + beta*v_{(i+2)%n}}` (`alpha, beta in {0, 1, 2, 1/2, 3}`)
/// and discharges `C_den * (sum f_i * w_i)^3 >= C_num * (sum f_i * g_i * w_i^3)` via
/// Buffalo Way / Symmetry SOS / Sparse Newton SOS / SOS.
pub fn prove_via_weighted_radical_holder_l0(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (sum_side, other_side) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut raw_terms = Vec::new();
    flatten_add(sum_side, &mut raw_terms);
    let k = raw_terms.len();
    if !(2..=4).contains(&k) {
        return None;
    }

    let mut terms: Vec<(Poly, Expr, Poly)> = Vec::with_capacity(k);
    let mut all_rad_frac = true;
    for t in &raw_terms {
        if let Some((f, g_expr)) = extract_rad_frac_term(t, limits)
            && !f.is_zero()
            && let Ok(g_poly) = Poly::from_expr(&g_expr, limits)
            && !g_poly.is_zero()
        {
            terms.push((f, g_expr, g_poly));
        } else {
            all_rad_frac = false;
            break;
        }
    }
    if !all_rad_frac {
        return prove_via_weighted_sqrt_quot_holder_l0(
            problem, &raw_terms, other_side, is_strict, limits,
        );
    }

    let r_sq_expr = square_rhs_elim_sqrt(other_side)?;
    if r_sq_expr.has_radicals() {
        return None;
    }
    let (c_num, c_den) = Poly::rational_from_expr(&r_sq_expr, limits).ok()?;
    if c_num.is_zero() || c_den.is_zero() {
        return None;
    }

    // Build candidate weight tuples `w_i`.
    let n = problem.variables.len();
    let mut weight_sets: Vec<Vec<Poly>> = vec![vec![Poly::one(); k]];
    if n == k {
        // Align term `i` with its primary variable (if `f_i` is a power/multiple of a single var,
        // else fall back to `problem.variables[i]`).
        let mut aligned_vars: Vec<String> = Vec::with_capacity(k);
        for (i, (f, _, _)) in terms.iter().enumerate() {
            let fv = f.to_expr().free_vars();
            if fv.len() == 1
                && let Some(v) = fv.iter().next()
                && problem.variables.contains(v)
            {
                aligned_vars.push(v.clone());
            } else {
                aligned_vars.push(problem.variables[i].clone());
            }
        }
        let unique_aligned: std::collections::BTreeSet<&String> = aligned_vars.iter().collect();
        let cycle_vars = if unique_aligned.len() == k {
            aligned_vars
        } else {
            problem.variables.clone()
        };

        let coeff_vals: [BigRational; 5] = [
            BigRational::from_integer(BigInt::from(0)),
            BigRational::from_integer(BigInt::from(1)),
            BigRational::from_integer(BigInt::from(2)),
            BigRational::new(BigInt::from(1), BigInt::from(2)),
            BigRational::from_integer(BigInt::from(3)),
        ];
        // `w_i = v_i`
        weight_sets.push(cycle_vars.iter().map(Poly::var).collect());
        if k >= 3 {
            // `w_i = v_i + beta * v_{(i+2)%k}` for `beta != 0`
            for beta in &coeff_vals[1..] {
                let mut ws = Vec::with_capacity(k);
                let mut ok = true;
                for i in 0..k {
                    let v0 = Poly::var(&cycle_vars[i]);
                    let v2 = Poly::var(&cycle_vars[(i + 2) % k]).scale(beta);
                    if let Ok(sum) = v0.add(&v2, limits) {
                        ws.push(sum);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    weight_sets.push(ws);
                }
            }
            // `w_i = v_i + alpha * v_{(i+1)%k} + beta * v_{(i+2)%k}` for `alpha != 0`
            for alpha in &coeff_vals[1..] {
                for beta in &coeff_vals {
                    let mut ws = Vec::with_capacity(k);
                    let mut ok = true;
                    for i in 0..k {
                        let v0 = Poly::var(&cycle_vars[i]);
                        let v1 = Poly::var(&cycle_vars[(i + 1) % k]).scale(alpha);
                        let v2 = Poly::var(&cycle_vars[(i + 2) % k]).scale(beta);
                        if let Ok(s1) = v0.add(&v1, limits)
                            && let Ok(s2) = s1.add(&v2, limits)
                        {
                            ws.push(s2);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        weight_sets.push(ws);
                    }
                }
            }
        } else if k == 2 {
            for alpha in &coeff_vals[1..] {
                let mut ws = Vec::with_capacity(2);
                let mut ok = true;
                for i in 0..2 {
                    let v0 = Poly::var(&cycle_vars[i]);
                    let v1 = Poly::var(&cycle_vars[(i + 1) % 2]).scale(alpha);
                    if let Ok(s1) = v0.add(&v1, limits) {
                        ws.push(s1);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    weight_sets.push(ws);
                }
            }
        }
    }

    // Fast `f64` counterexample screening over sampled feasible points (search only!).
    let sample_pts = sample_feasible_points_f64(problem, 48);
    let c_num_expr = c_num.to_expr();
    let c_den_expr = c_den.to_expr();
    let c_ratios: Vec<Option<f64>> = sample_pts
        .iter()
        .map(|env| {
            let cn = c_num_expr.eval_f64(env)?;
            let cd = c_den_expr.eval_f64(env)?;
            if !cn.is_finite() || !cd.is_finite() || cd.abs() < 1e-12 {
                return None;
            }
            Some(cn / cd)
        })
        .collect();

    let mut surviving: Vec<(Vec<Poly>, Poly, Poly, usize)> = Vec::new();
    for ws in weight_sets {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let mut s_poly = Poly::zero();
        let mut m_poly = Poly::zero();
        let mut ok = true;
        for (i, (f_i, _, g_i)) in terms.iter().enumerate() {
            let w_i = &ws[i];
            let Ok(fw) = f_i.mul(w_i, limits) else {
                ok = false;
                break;
            };
            let Ok(w2) = w_i.pow(2, limits) else {
                ok = false;
                break;
            };
            let Ok(fw3g) = fw.mul(&w2, limits).and_then(|x| x.mul(g_i, limits)) else {
                ok = false;
                break;
            };
            let Ok(ns) = s_poly.add(&fw, limits) else {
                ok = false;
                break;
            };
            let Ok(nm) = m_poly.add(&fw3g, limits) else {
                ok = false;
                break;
            };
            s_poly = ns;
            m_poly = nm;
        }
        if !ok || s_poly.is_zero() || m_poly.is_zero() {
            continue;
        }
        let deg_lhs = 3u32
            .saturating_mul(s_poly.degree())
            .saturating_add(c_den.degree());
        let deg_rhs = c_num.degree().saturating_add(m_poly.degree());
        if deg_lhs.max(deg_rhs) > 12 {
            continue;
        }
        // Numerical feasibility screening (`S^3 >= (C_num/C_den) * M` on all sample points).
        if !sample_pts.is_empty() {
            let s_e = s_poly.to_expr();
            let m_e = m_poly.to_expr();
            let mut valid = true;
            for (pt, ratio_opt) in sample_pts.iter().zip(&c_ratios) {
                let Some(cr) = ratio_opt else {
                    continue;
                };
                let (Some(sv), Some(mv)) = (s_e.eval_f64(pt), m_e.eval_f64(pt)) else {
                    continue;
                };
                if !sv.is_finite() || !mv.is_finite() {
                    continue;
                }
                let lhs_v = sv * sv * sv;
                let rhs_v = cr * mv;
                let tol = 1e-7 * (1.0 + lhs_v.abs() + rhs_v.abs());
                if lhs_v + tol < rhs_v {
                    valid = false;
                    break;
                }
            }
            if !valid {
                continue;
            }
        }
        let complexity = s_poly.num_terms() + m_poly.num_terms();
        surviving.push((ws, s_poly, m_poly, complexity));
    }
    surviving.sort_by_key(|x| x.3);
    surviving.truncate(6);

    for (weights, s_poly, m_poly, _) in surviving {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let Ok(s3_poly) = s_poly.pow(3, limits) else {
            continue;
        };
        let Ok(red_lhs_poly) = c_den.mul(&s3_poly, limits) else {
            continue;
        };
        let Ok(red_rhs_poly) = c_num.mul(&m_poly, limits) else {
            continue;
        };
        let reduced_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: red_lhs_poly.to_expr(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: red_rhs_poly.to_expr(),
            },
        };
        let reduced_cert = {
            let _g =
                crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(800));
            crate::buffalo::prove_via_buffalo_way(&reduced_prob, false, limits)
                .or_else(|| crate::sos::prove_via_sparse_newton_sos(&reduced_prob, limits))
                .or_else(|| crate::sparse_sos::prove_via_symmetry_sos(&reduced_prob, limits))
                .or_else(|| {
                    let max_d = if n <= 3 { 10 } else { 8 };
                    crate::sos::prove_inequality_sos(&reduced_prob, 2, max_d, n.max(4), limits)
                })
                .or_else(|| crate::buffalo::prove_via_buffalo_way(&reduced_prob, true, limits))
        };
        let Some(reduced_cert) = reduced_cert else {
            continue;
        };
        if !reduced_cert.radical_lifts.is_empty() {
            continue;
        }
        if let Some(cert) = proof::branches::lift_case_split_cert(
            problem,
            &reduced_cert,
            limits,
            &|leaf_prob, leaf_cert| {
                assemble_weighted_holder_cert(
                    leaf_prob, &terms, &weights, other_side, &c_num, &c_den, &s_poly, &m_poly,
                    is_strict, leaf_cert, limits,
                )
            },
        ) {
            return Some(cert);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn assemble_weighted_holder_cert(
    problem: &Problem,
    terms: &[(Poly, Expr, Poly)],
    weights: &[Poly],
    other_side: &Expr,
    c_num: &Poly,
    c_den: &Poly,
    s_poly: &Poly,
    m_poly: &Poly,
    is_strict: bool,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut esc_budget = 8usize;

    let mut r_vars: Vec<String> = Vec::with_capacity(k);
    let mut r_pos_steps: Vec<usize> = Vec::with_capacity(k);
    let mut r_eq_steps: Vec<usize> = Vec::with_capacity(k);

    for (i, (_, g_expr, g_poly)) in terms.iter().enumerate() {
        let g_pos = prove_pos_escalated(&mut builder, problem, g_poly, &mut esc_budget, limits)?;
        let rv = format!("__whr{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: g_expr.clone(),
            nonneg_step: g_pos,
            degree: 2,
        });
        let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.pos_steps.insert(Poly::var(&rv), r_pos);
        builder.nonneg_steps.insert(Poly::var(&rv), r_pos);
        builder
            .denom_guards
            .push((Expr::Call("sqrt".into(), vec![g_expr.clone()]), r_pos));
        builder.denom_guards.push((Expr::Var(rv.clone()), r_pos));
        r_vars.push(rv);
        r_pos_steps.push(r_pos);
        r_eq_steps.push(r_eq);
    }

    // Lift any radicals appearing in `other_side` (e.g. `c0/sqrt(d)`, `c0*sqrt(d)`, `sqrt(P/Q)`).
    let mut lifted_other = other_side.clone();
    let mut other_r_eqs: Vec<(Poly, usize)> = Vec::new();
    for (ri, rad) in other_side.sqrt_radicands().into_iter().enumerate() {
        for d_expr in rad.denominators() {
            if let Ok(dp) = Poly::from_expr(&d_expr, limits)
                && let Some(ds) =
                    prove_pos_escalated(&mut builder, problem, &dp, &mut esc_budget, limits)
            {
                builder.denom_guards.push((d_expr, ds));
            }
        }
        let mut g_helper = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut esc_budget, limits)
        };
        if !builder.guard_all_denominators_with(problem, &rad, &mut g_helper) {
            return None;
        }
        let (rn, rd) = Poly::rational_from_expr(&rad, limits).ok()?;
        let rn_expr = rn.to_expr();
        let (nn_step, strict_p) = if let Some(ps) =
            prove_pos_escalated(&mut builder, problem, &rn, &mut esc_budget, limits)
        {
            (ps, true)
        } else {
            (builder.prove_nonneg(&rn_expr)?, false)
        };
        let rv = format!("__whro{ri}");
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
        if strict_p {
            builder.pos_steps.insert(Poly::var(&rv), r_nn);
        }
        let eq_p = rd
            .mul(&Poly::var(&rv).pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&rn, limits)
            .ok()?;
        other_r_eqs.push((eq_p, r_eq));
        lifted_other = lifted_other.replace_frac_power(&rad, 2, &rv);
    }

    {
        let mut g_helper = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut esc_budget, limits)
        };
        if !builder.guard_all_denominators_with(problem, &lifted_other, &mut g_helper) {
            return None;
        }
    }

    // Prove `w_i > 0`, `f_i >= 0`, `r_i' = w_i * r_i > 0`.
    // Keep `P = prod_j r_j` (minimal degree `k`!) and `N_L = sum_i f_i * prod_{j!=i} r_j`,
    // instead of inflating `P` by `prod w_j`, so the pure-L0 Hölder identity stays compact and <= deg 24!
    let mut f_nn_steps: Vec<usize> = Vec::with_capacity(k);
    let mut r_prime_polys: Vec<Poly> = Vec::with_capacity(k);
    let mut r_prime_pos: Vec<usize> = Vec::with_capacity(k);
    for i in 0..k {
        let w_pos =
            prove_pos_escalated(&mut builder, problem, &weights[i], &mut esc_budget, limits)?;
        let f_nn = builder.prove_nonneg(&terms[i].0.to_expr())?;
        let rp_poly = weights[i].mul(&Poly::var(&r_vars[i]), limits).ok()?;
        let rp_pos = if weights[i] == Poly::one() {
            r_pos_steps[i]
        } else {
            builder.push_step(L0Rule::MulPos(w_pos, r_pos_steps[i]))
        };
        f_nn_steps.push(f_nn);
        r_prime_polys.push(rp_poly);
        r_prime_pos.push(rp_pos);
    }

    let s_pos = prove_pos_escalated(&mut builder, problem, s_poly, &mut esc_budget, limits)?;
    let m_pos = prove_pos_escalated(&mut builder, problem, m_poly, &mut esc_budget, limits)?;

    // Compute `P = prod r_j` (`Gt`), `prod_except[i] = prod_{j!=i} r_j` (`Gt`), and `N_L = sum f_i * prod_except[i]`.
    let r_polys: Vec<Poly> = r_vars.iter().map(Poly::var).collect();
    let mut prod_r = r_polys[0].clone();
    let mut prod_r_pos = r_pos_steps[0];
    for i in 1..k {
        prod_r = prod_r.mul(&r_polys[i], limits).ok()?;
        prod_r_pos = builder.push_step(L0Rule::MulPos(prod_r_pos, r_pos_steps[i]));
    }

    let mut prod_except_pos: Vec<usize> = Vec::with_capacity(k);
    let mut nl_poly = Poly::zero();
    for (i, (f_poly, _, _)) in terms.iter().enumerate() {
        let mut pe = Poly::one();
        let mut pe_pos: Option<usize> = None;
        for (j, (rj, &rpos_j)) in r_polys.iter().zip(&r_pos_steps).enumerate() {
            if j == i {
                continue;
            }
            pe = pe.mul(rj, limits).ok()?;
            pe_pos = Some(match pe_pos {
                None => rpos_j,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, rpos_j)),
            });
        }
        let pep = pe_pos?;
        let term_poly = f_poly.mul(&pe, limits).ok()?;
        nl_poly = nl_poly.add(&term_poly, limits).ok()?;
        prod_except_pos.push(pep);
    }

    // Prove `N_L > 0` in pure L0 from `S = sum f_i*w_i > 0`, `P > 0`, `r_i' = w_i*r_i > 0`, `f_i >= 0`:
    // `N_L * (sum_m r_m') == S * P + sum_{i} sum_{m != i} f_i * prod_except[i] * r_m' > 0`.
    let sp_pos = builder.push_step(L0Rule::MulPos(s_pos, prod_r_pos));
    let mut sum_rp_poly = r_prime_polys[0].clone();
    let mut sum_rp_pos = r_prime_pos[0];
    for i in 1..k {
        sum_rp_poly = sum_rp_poly.add(&r_prime_polys[i], limits).ok()?;
        sum_rp_pos = builder.push_step(L0Rule::AddNonNeg(sum_rp_pos, r_prime_pos[i]));
    }
    let mut nl_sum_acc = sp_pos;
    for (i, (&f_nn, &pe_pos)) in f_nn_steps.iter().zip(&prod_except_pos).enumerate() {
        let term_i = builder.push_step(L0Rule::MulNonNeg(f_nn, pe_pos));
        for (m, &rpos_m) in r_prime_pos.iter().enumerate() {
            if m == i {
                continue;
            }
            let cross = builder.push_step(L0Rule::MulNonNeg(term_i, rpos_m));
            nl_sum_acc = builder.push_step(L0Rule::AddNonNeg(nl_sum_acc, cross));
        }
    }
    let nl_times_sum_rp = nl_poly.mul(&sum_rp_poly, limits).ok()?;
    let nl_times_sum_pos = builder.push_step(L0Rule::PolyIdentity {
        target: nl_times_sum_rp.to_expr(),
        base: Some(nl_sum_acc),
        ideal_terms: vec![],
    });
    let nl_pos = builder.push_step(L0Rule::DivPosFactor {
        product_step: nl_times_sum_pos,
        pos_factor_step: sum_rp_pos,
        quotient: nl_poly.to_expr(),
    });

    // Pure-L0 Hölder identity:
    // `sum_i f_i * prod_except[i] * (N_L * r_i' + 2 * S * P) * (N_L * r_i' - S * P)^2 == (N_L * P) * (N_L^2 * M_r - S^3 * P^2) >= 0`,
    // where `r_i' = w_i * r_i` and `M_r = sum_i f_i * w_i^3 * r_i^2`.
    let sp_poly = s_poly.mul(&prod_r, limits).ok()?;
    let two_pos = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(BigInt::from(2))));
    let two_sp_pos = builder.push_step(L0Rule::MulPos(two_pos, sp_pos));
    let mut holder_sum: Option<usize> = None;
    for i in 0..k {
        let nl_ri = nl_poly.mul(&r_prime_polys[i], limits).ok()?;
        let nl_ri_pos = builder.push_step(L0Rule::MulPos(nl_pos, r_prime_pos[i]));
        let lin_pos = builder.push_step(L0Rule::AddNonNeg(nl_ri_pos, two_sp_pos));
        let diff_sq = builder.push_step(L0Rule::SquareNonNeg(
            nl_ri.sub(&sp_poly, limits).ok()?.to_expr(),
        ));
        let t1 = builder.push_step(L0Rule::MulNonNeg(f_nn_steps[i], prod_except_pos[i]));
        let t2 = builder.push_step(L0Rule::MulNonNeg(t1, lin_pos));
        let t3 = builder.push_step(L0Rule::MulNonNeg(t2, diff_sq));
        holder_sum = Some(match holder_sum {
            None => t3,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, t3)),
        });
    }
    let holder_sum = holder_sum?;

    let mut m_r = Poly::zero();
    for i in 0..k {
        let w3 = weights[i].pow(3, limits).ok()?;
        let r2 = r_polys[i].pow(2, limits).ok()?;
        let term_mr = terms[i].0.mul(&w3, limits).ok()?.mul(&r2, limits).ok()?;
        m_r = m_r.add(&term_mr, limits).ok()?;
    }
    let nl_p = nl_poly.mul(&prod_r, limits).ok()?;
    let nl_p_pos = builder.push_step(L0Rule::MulPos(nl_pos, prod_r_pos));
    let nl2 = nl_poly.pow(2, limits).ok()?;
    let p2 = prod_r.pow(2, limits).ok()?;
    let s3 = s_poly.pow(3, limits).ok()?;
    let holder_core_r = nl2
        .mul(&m_r, limits)
        .ok()?
        .sub(&s3.mul(&p2, limits).ok()?, limits)
        .ok()?;
    let holder_id = builder.push_step(L0Rule::PolyIdentity {
        target: nl_p.mul(&holder_core_r, limits).ok()?.to_expr(),
        base: Some(holder_sum),
        ideal_terms: vec![],
    });
    let holder_core_r_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: holder_id,
        pos_factor_step: nl_p_pos,
        quotient: holder_core_r.to_expr(),
    });

    // Replace `M_r` with `M` via `r_i^2 - g_i = 0`.
    let mut ideal_m: Vec<(Expr, usize)> = Vec::with_capacity(k);
    for i in 0..k {
        let w3 = weights[i].pow(3, limits).ok()?;
        let coeff = nl2
            .mul(&terms[i].0, limits)
            .ok()?
            .mul(&w3, limits)
            .ok()?
            .neg();
        ideal_m.push((coeff.to_expr(), r_eq_steps[i]));
    }
    let holder_core_m = nl2
        .mul(m_poly, limits)
        .ok()?
        .sub(&s3.mul(&p2, limits).ok()?, limits)
        .ok()?;
    let holder_core_m_step = builder.push_step(L0Rule::PolyIdentity {
        target: holder_core_m.to_expr(),
        base: Some(holder_core_r_step),
        ideal_terms: ideal_m,
    });

    // Splice `reduced_cert` (`c_den * S^3 - c_num * M >= 0` or `> 0`)!
    let offset = builder.steps.len();
    let homogenization = reduced_cert
        .homogenization
        .as_ref()
        .map(|h| verify::Homogenization {
            scale_sum: h.scale_sum.clone(),
            pos_sum_step: h.pos_sum_step.map(|s| s + offset),
            check_origin: h.check_origin,
        });
    for (de, sid) in &reduced_cert.denom_guards {
        builder.denom_guards.push((de.clone(), sid + offset));
    }
    for rule in &reduced_cert.steps {
        builder.push_step(proof::relocate::shift_rule(rule, offset));
    }
    let reduced_concl = reduced_cert.conclusion + offset;

    // Combine: `c_den * (N_L^2 * M - S^3 * P^2) + P^2 * (c_den * S^3 - c_num * M) == M * (c_den * N_L^2 - c_num * P^2)`.
    let c_den_pos = prove_pos_escalated(&mut builder, problem, c_den, &mut esc_budget, limits)?;
    let p2_pos = builder.push_step(L0Rule::MulPos(prod_r_pos, prod_r_pos));
    let part1 = builder.push_step(L0Rule::MulNonNeg(c_den_pos, holder_core_m_step));
    let part2 = if is_strict {
        builder.push_step(L0Rule::MulPos(p2_pos, reduced_concl))
    } else {
        builder.push_step(L0Rule::MulNonNeg(p2_pos, reduced_concl))
    };
    let comb = builder.push_step(L0Rule::AddNonNeg(part1, part2));
    let sq_diff_c = c_den
        .mul(&nl2, limits)
        .ok()?
        .sub(&c_num.mul(&p2, limits).ok()?, limits)
        .ok()?;
    let m_times_sq = m_poly.mul(&sq_diff_c, limits).ok()?;
    let comb_id = builder.push_step(L0Rule::PolyIdentity {
        target: m_times_sq.to_expr(),
        base: Some(comb),
        ideal_terms: vec![],
    });
    let sq_diff_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: comb_id,
        pos_factor_step: m_pos,
        quotient: sq_diff_c.to_expr(),
    });

    // Extract `(nr, dr)` of `lifted_other` (`C = nr / dr`, `dr > 0`, `nr >= 0`).
    let (nr, dr) = Poly::rational_from_expr(&lifted_other, limits).ok()?;
    let dr_pos = if dr == Poly::one() {
        builder.push_step(L0Rule::ConstPos(BigRational::one()))
    } else {
        prove_pos_escalated(&mut builder, problem, &dr, &mut esc_budget, limits)?
    };
    let nr_nn = builder.prove_nonneg(&nr.to_expr())?;
    let a_poly = nl_poly.mul(&dr, limits).ok()?;
    let b_poly = prod_r.mul(&nr, limits).ok()?;
    let a_pos = builder.push_step(L0Rule::MulPos(nl_pos, dr_pos));
    let b_nn = builder.push_step(L0Rule::MulNonNeg(prod_r_pos, nr_nn));

    // Align `(A^2 - B^2) * c_den` with `dr^2 * sq_diff_c` modulo `other_r_eqs` (since `nr^2 / dr^2 == c_num / c_den`)!
    let dr2_pos = builder.push_step(L0Rule::MulPos(dr_pos, dr_pos));
    let dr2_poly = dr.pow(2, limits).ok()?;
    let scaled_sq_step = if is_strict {
        builder.push_step(L0Rule::MulPos(dr2_pos, sq_diff_step))
    } else {
        builder.push_step(L0Rule::MulNonNeg(dr2_pos, sq_diff_step))
    };
    let a2_minus_b2 = a_poly
        .pow(2, limits)
        .ok()?
        .sub(&b_poly.pow(2, limits).ok()?, limits)
        .ok()?;
    let wanted_scaled = c_den.mul(&a2_minus_b2, limits).ok()?;
    let have_scaled = dr2_poly.mul(&sq_diff_c, limits).ok()?;
    let rem_diff = wanted_scaled.sub(&have_scaled, limits).ok()?;

    let mut eq_ideal: Vec<(Expr, usize)> = Vec::new();
    let mut rem_cur = rem_diff;
    for (eq_p, eq_s) in &other_r_eqs {
        if rem_cur.is_zero() {
            break;
        }
        if let Some(q) = crate::constraint_homog::exact_poly_div(&rem_cur, eq_p, limits) {
            eq_ideal.push((q.to_expr(), *eq_s));
            rem_cur = Poly::zero();
            break;
        }
    }
    if !rem_cur.is_zero() {
        return None;
    }
    let aligned_scaled = builder.push_step(L0Rule::PolyIdentity {
        target: wanted_scaled.to_expr(),
        base: Some(scaled_sq_step),
        ideal_terms: eq_ideal,
    });
    let a2_b2_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: aligned_scaled,
        pos_factor_step: c_den_pos,
        quotient: a2_minus_b2.to_expr(),
    });
    let ab_diff_step = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: a_pos,
        rhs_nonneg: b_nn,
        sq_diff: a2_b2_step,
    });

    // Map `A - B = N_L * dr - P * nr` to the exact cleared goal polynomial of `problem`!
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();
    for rl in &builder.radical_lifts {
        lifted_lhs = lifted_lhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        lifted_rhs = lifted_rhs.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }
    let (gn1, gd1) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (gn2, gd2) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let goal_raw = gn1
        .mul(&gd2, limits)
        .ok()?
        .sub(&gn2.mul(&gd1, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => goal_raw,
        RelOp::Le | RelOp::Lt => goal_raw.neg(),
        _ => return None,
    };

    // Since `A - B = (prod_i w_i) * (r_1 * ... * r_k * dr) * (sum f_i / r_i - nr / dr)`,
    // divide out `prod_i w_i` (or link directly if `A - B` is a positive multiple of `goal_target`).
    let ab_poly = a_poly.sub(&b_poly, limits).ok()?;
    let concl = if ab_poly == goal_target {
        ab_diff_step
    } else if let Some(q_pos_poly) =
        crate::constraint_homog::exact_poly_div(&ab_poly, &goal_target, limits)
        && let Some(q_pos) =
            prove_pos_escalated(&mut builder, problem, &q_pos_poly, &mut esc_budget, limits)
    {
        builder.push_step(L0Rule::DivPosFactor {
            product_step: ab_diff_step,
            pos_factor_step: q_pos,
            quotient: goal_target.to_expr(),
        })
    } else if let Some(q_pos_poly) =
        crate::constraint_homog::exact_poly_div(&goal_target, &ab_poly, limits)
        && let Some(q_pos) =
            prove_pos_escalated(&mut builder, problem, &q_pos_poly, &mut esc_budget, limits)
    {
        let mul_s = if is_strict {
            builder.push_step(L0Rule::MulPos(ab_diff_step, q_pos))
        } else {
            builder.push_step(L0Rule::MulNonNeg(ab_diff_step, q_pos))
        };
        builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(mul_s),
            ideal_terms: vec![],
        })
    } else {
        // Fallback: `goal_den * (A - B) == ab_den * goal_target` where `ab_den = P * dr`.
        let goal_den = gd1.mul(&gd2, limits).ok()?;
        let goal_den_pos =
            prove_pos_escalated(&mut builder, problem, &goal_den, &mut esc_budget, limits)?;
        let ab_den = prod_r.mul(&dr, limits).ok()?;
        let ab_den_pos = builder.push_step(L0Rule::MulPos(prod_r_pos, dr_pos));
        let lhs_scaled = if is_strict {
            builder.push_step(L0Rule::MulPos(goal_den_pos, ab_diff_step))
        } else {
            builder.push_step(L0Rule::MulNonNeg(goal_den_pos, ab_diff_step))
        };
        let aligned = builder.push_step(L0Rule::PolyIdentity {
            target: ab_den.mul(&goal_target, limits).ok()?.to_expr(),
            base: Some(lhs_scaled),
            ideal_terms: vec![],
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: aligned,
            pos_factor_step: ab_den_pos,
            quotient: goal_target.to_expr(),
        })
    };

    let mut cert = builder.finish(concl);
    cert.homogenization = homogenization;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Weighted `(3/2, 3)` Radical Hölder for `sum_{i=1}^k sqrt(p_i / q_i) >= C` (or `<= C` flipped),
/// including boundary zeros `p_i >= 0` (e.g. `567_pdf_P115`: `sum sqrt(a/(b+2*c+d)) >= sqrt(2)`).
/// Uses the zero-denominator, zero-cube-root exact L0 identity (`r_i = sqrt(p_i/q_i) >= 0`, `q_i*r_i^2 = p_i`):
///   `sum_i r_i * (S - X * q_i * r_i * w_i)^2 * (2*S + X * q_i * r_i * w_i) == X * (X^2 * M - S^3) >= 0`
/// where `X = sum r_i > 0`, `S = sum p_i * w_i > 0`, `M = sum p_i^2 * q_i * w_i^3 > 0`,
/// yielding `X^2 * M >= S^3`, and discharges `C_den * S^3 >= C_num * M` via Buffalo Way / Symmetry SOS / SOS!
fn prove_via_weighted_sqrt_quot_holder_l0(
    problem: &Problem,
    raw_terms: &[&Expr],
    other_side: &Expr,
    is_strict: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let k = raw_terms.len();
    if !(2..=4).contains(&k) {
        return None;
    }
    let mut terms: Vec<(Poly, Poly, Expr)> = Vec::with_capacity(k);
    for &t in raw_terms {
        let Expr::Call(name, args) = t else {
            return None;
        };
        if name != "sqrt" || args.len() != 1 || args[0].has_radicals() {
            return None;
        }
        let (p, q) = Poly::rational_from_expr(&args[0], limits).ok()?;
        if p.is_zero() || q.is_zero() || q.as_constant().is_some() {
            return None;
        }
        terms.push((p, q, args[0].clone()));
    }

    let r_sq_expr = square_rhs_elim_sqrt(other_side)?;
    if r_sq_expr.has_radicals() {
        return None;
    }
    let (c_num, c_den) = Poly::rational_from_expr(&r_sq_expr, limits).ok()?;
    if c_num.is_zero() || c_den.is_zero() {
        return None;
    }

    let n = problem.variables.len();
    let mut weight_sets: Vec<Vec<Poly>> = vec![vec![Poly::one(); k]];
    if n == k {
        let mut aligned: Vec<String> = Vec::with_capacity(k);
        for (i, (p, _, _)) in terms.iter().enumerate() {
            let fv = p.to_expr().free_vars();
            if fv.len() == 1
                && let Some(v) = fv.iter().next()
                && problem.variables.contains(v)
            {
                aligned.push(v.clone());
            } else {
                aligned.push(problem.variables[i].clone());
            }
        }
        let cycle_vars: Vec<String> = {
            let uniq: std::collections::BTreeSet<&String> = aligned.iter().collect();
            if uniq.len() == k {
                aligned
            } else {
                problem.variables.clone()
            }
        };
        weight_sets.push(cycle_vars.iter().map(Poly::var).collect());
        if k >= 3 {
            let coeff_vals: Vec<BigRational> = vec![
                BigRational::from_integer(1.into()),
                BigRational::from_integer(2.into()),
                BigRational::new(BigInt::from(1), BigInt::from(2)),
            ];
            for alpha in &coeff_vals {
                let mut ws = Vec::with_capacity(k);
                let mut ok = true;
                for i in 0..k {
                    if let Ok(s) = Poly::var(&cycle_vars[i])
                        .add(&Poly::var(&cycle_vars[(i + 1) % k]).scale(alpha), limits)
                    {
                        ws.push(s);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    weight_sets.push(ws);
                }
            }
            for beta in &coeff_vals {
                let mut ws = Vec::with_capacity(k);
                let mut ok = true;
                for i in 0..k {
                    if let Ok(s) = Poly::var(&cycle_vars[i])
                        .add(&Poly::var(&cycle_vars[(i + 2) % k]).scale(beta), limits)
                    {
                        ws.push(s);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    weight_sets.push(ws);
                }
            }
        }
    }

    let sample_pts = sample_feasible_points_f64(problem, 48);
    let c_num_e = c_num.to_expr();
    let c_den_e = c_den.to_expr();
    let c_ratios: Vec<Option<f64>> = sample_pts
        .iter()
        .map(|env| {
            let cn = c_num_e.eval_f64(env)?;
            let cd = c_den_e.eval_f64(env)?;
            if !cn.is_finite() || !cd.is_finite() || cd.abs() < 1e-12 {
                return None;
            }
            Some(cn / cd)
        })
        .collect();
    let p_exprs: Vec<Expr> = terms.iter().map(|(p, _, _)| p.to_expr()).collect();
    let q_exprs: Vec<Expr> = terms.iter().map(|(_, q, _)| q.to_expr()).collect();

    let mut tried_sdp = 0usize;
    for ws in weight_sets {
        if crate::search::deadline_exceeded() || tried_sdp >= 5 {
            break;
        }
        let w_exprs: Vec<Expr> = ws.iter().map(Poly::to_expr).collect();
        let mut num_ok = true;
        for (env, cr_opt) in sample_pts.iter().zip(&c_ratios) {
            let Some(cr) = cr_opt else {
                continue;
            };
            let mut s_v = 0.0f64;
            let mut m_v = 0.0f64;
            let mut pt_ok = true;
            for i in 0..k {
                let (Some(pv), Some(qv), Some(wv)) = (
                    p_exprs[i].eval_f64(env),
                    q_exprs[i].eval_f64(env),
                    w_exprs[i].eval_f64(env),
                ) else {
                    pt_ok = false;
                    break;
                };
                if !pv.is_finite() || !qv.is_finite() || !wv.is_finite() || wv < -1e-9 {
                    pt_ok = false;
                    break;
                }
                s_v += pv * wv;
                m_v += pv * pv * qv * wv * wv * wv;
            }
            if !pt_ok {
                continue;
            }
            if s_v < 0.0 || s_v * s_v * s_v < cr * m_v - 1e-7 * (1.0 + s_v.abs().powi(3)) {
                num_ok = false;
                break;
            }
        }
        if !num_ok {
            continue;
        }

        let mut s_poly = Poly::zero();
        let mut m_poly = Poly::zero();
        let mut poly_ok = true;
        for i in 0..k {
            let Ok(pw) = terms[i].0.mul(&ws[i], limits) else {
                poly_ok = false;
                break;
            };
            let Ok(w3) = ws[i].pow(3, limits) else {
                poly_ok = false;
                break;
            };
            let Ok(p2) = terms[i].0.pow(2, limits) else {
                poly_ok = false;
                break;
            };
            let Ok(p2q) = p2.mul(&terms[i].1, limits) else {
                poly_ok = false;
                break;
            };
            let Ok(p2qw3) = p2q.mul(&w3, limits) else {
                poly_ok = false;
                break;
            };
            let (Ok(ns), Ok(nm)) = (s_poly.add(&pw, limits), m_poly.add(&p2qw3, limits)) else {
                poly_ok = false;
                break;
            };
            s_poly = ns;
            m_poly = nm;
        }
        if !poly_ok {
            continue;
        }
        let Ok(s3) = s_poly.pow(3, limits) else {
            continue;
        };
        let Ok(lhs_p) = c_den.mul(&s3, limits) else {
            continue;
        };
        let Ok(rhs_p) = c_num.mul(&m_poly, limits) else {
            continue;
        };
        let Ok(poly_diff) = lhs_p.sub(&rhs_p, limits) else {
            continue;
        };
        if poly_diff.degree() > 10 || poly_diff.num_terms() > 180 {
            continue;
        }
        let sub_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: poly_diff.to_expr(),
                op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                rhs: Expr::int(0),
            },
        };
        if crate::find_counterexample(&sub_prob, 256).is_some() {
            continue;
        }
        tried_sdp += 1;
        let poly_cert = {
            let _sg =
                crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(900));
            crate::buffalo::prove_via_buffalo_way(&sub_prob, false, limits)
                .or_else(|| crate::sos::prove_via_sparse_newton_sos(&sub_prob, limits))
                .or_else(|| crate::sparse_sos::prove_via_symmetry_sos(&sub_prob, limits))
                .or_else(|| {
                    crate::sos::prove_inequality_sos_no_homog(
                        &sub_prob,
                        2,
                        poly_diff.degree().clamp(4, 10),
                        problem.variables.len().max(4),
                        limits,
                    )
                })
                .or_else(|| crate::buffalo::prove_via_buffalo_way(&sub_prob, true, limits))
        };
        let Some(p_cert) = poly_cert else {
            continue;
        };
        if !p_cert.radical_lifts.is_empty() || p_cert.homogenization.is_some() {
            continue;
        }
        if let Some(full) =
            proof::branches::lift_case_split_cert(problem, &p_cert, limits, &|leaf_prob, leaf_c| {
                assemble_weighted_sqrt_quot_holder_leaf(
                    leaf_prob, &terms, &ws, other_side, &c_num, &c_den, &s_poly, &m_poly, leaf_c,
                    is_strict, limits,
                )
            })
        {
            return Some(full);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn assemble_weighted_sqrt_quot_holder_leaf(
    problem: &Problem,
    terms: &[(Poly, Poly, Expr)],
    weights: &[Poly],
    other_side: &Expr,
    c_num: &Poly,
    c_den: &Poly,
    s_poly: &Poly,
    m_poly: &Poly,
    poly_cert: &ProofCert,
    is_strict: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mut esc_budget = 16usize;

    let mut r_vars: Vec<String> = Vec::with_capacity(k);
    let mut r_nn_steps: Vec<usize> = Vec::with_capacity(k);
    let mut r_eq_steps: Vec<usize> = Vec::with_capacity(k);
    for (i, (p, q, rad_expr)) in terms.iter().enumerate() {
        {
            let mut gh = |ob: &proof::DomainObligation| {
                crate::sos::prove_domain_obligation(ob, &mut esc_budget, limits)
            };
            if !builder.guard_all_denominators_with(problem, rad_expr, &mut gh) {
                return None;
            }
        }
        let p_nn = builder.prove_nonneg(&p.to_expr())?;
        let q_pos = prove_pos_escalated(&mut builder, problem, q, &mut esc_budget, limits)?;
        builder.denom_guards.push((q.to_expr(), q_pos));
        let rv = format!("__wsq{i}");
        let lidx = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: rv.clone(),
            radicand: rad_expr.clone(),
            nonneg_step: p_nn,
            degree: 2,
        });
        let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
        builder.nonneg_steps.insert(Poly::var(&rv), r_nn);
        r_vars.push(rv);
        r_nn_steps.push(r_nn);
        r_eq_steps.push(r_eq);
    }

    let mut lifted_other = other_side.clone();
    let mut other_r_eqs: Vec<(Poly, usize)> = Vec::new();
    for (ri, rad) in other_side.sqrt_radicands().into_iter().enumerate() {
        {
            let mut gh = |ob: &proof::DomainObligation| {
                crate::sos::prove_domain_obligation(ob, &mut esc_budget, limits)
            };
            if !builder.guard_all_denominators_with(problem, &rad, &mut gh) {
                return None;
            }
        }
        let (rn, rd) = Poly::rational_from_expr(&rad, limits).ok()?;
        let rn_expr = rn.to_expr();
        let (nn_step, strict_p) = if let Some(ps) =
            prove_pos_escalated(&mut builder, problem, &rn, &mut esc_budget, limits)
        {
            (ps, true)
        } else {
            (builder.prove_nonneg(&rn_expr)?, false)
        };
        let rv = format!("__wsqo{ri}");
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
        if strict_p {
            builder.pos_steps.insert(Poly::var(&rv), r_nn);
        }
        let eq_p = rd
            .mul(&Poly::var(&rv).pow(2, limits).ok()?, limits)
            .ok()?
            .sub(&rn, limits)
            .ok()?;
        other_r_eqs.push((eq_p, r_eq));
        lifted_other = lifted_other.replace_frac_power(&rad, 2, &rv);
    }
    {
        let mut gh = |ob: &proof::DomainObligation| {
            crate::sos::prove_domain_obligation(ob, &mut esc_budget, limits)
        };
        if !builder.guard_all_denominators_with(problem, &lifted_other, &mut gh) {
            return None;
        }
    }

    let s_pos = prove_pos_escalated(&mut builder, problem, s_poly, &mut esc_budget, limits)?;
    let mut w_nn_steps: Vec<usize> = Vec::with_capacity(k);
    let mut q_pos_steps: Vec<usize> = Vec::with_capacity(k);
    for i in 0..k {
        w_nn_steps.push(builder.prove_nonneg(&weights[i].to_expr())?);
        q_pos_steps.push(prove_pos_escalated(
            &mut builder,
            problem,
            &terms[i].1,
            &mut esc_budget,
            limits,
        )?);
    }

    // Prove `X = sum r_i > 0` via `X * (1 + sum q_i * w_i * r_i) = X + S + cross > 0`!
    let mut x_poly = Poly::zero();
    let mut x_nn_opt: Option<usize> = None;
    for (i, rv) in r_vars.iter().enumerate() {
        x_poly = x_poly.add(&Poly::var(rv), limits).ok()?;
        x_nn_opt = Some(match x_nn_opt {
            None => r_nn_steps[i],
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, r_nn_steps[i])),
        });
    }
    let x_nn = x_nn_opt?;
    let mut aux_poly = Poly::one();
    let mut aux_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
    let mut aux_ideal: Vec<(Expr, usize)> = Vec::new();
    let mut x_aux_acc = builder.push_step(L0Rule::AddNonNeg(x_nn, s_pos));
    let mut qwr_nn: Vec<usize> = Vec::with_capacity(k);
    for i in 0..k {
        let qw_nn = builder.push_step(L0Rule::MulNonNeg(q_pos_steps[i], w_nn_steps[i]));
        let qwr_i = builder.push_step(L0Rule::MulNonNeg(qw_nn, r_nn_steps[i]));
        qwr_nn.push(qwr_i);
        let qwr_p = terms[i]
            .1
            .mul(&weights[i], limits)
            .ok()?
            .mul(&Poly::var(&r_vars[i]), limits)
            .ok()?;
        aux_poly = aux_poly.add(&qwr_p, limits).ok()?;
        aux_pos = builder.push_step(L0Rule::AddNonNeg(aux_pos, qwr_i));
        aux_ideal.push((weights[i].to_expr(), r_eq_steps[i]));
    }
    for (i, &r_i_nn) in r_nn_steps.iter().enumerate() {
        for (j, &qwr_j) in qwr_nn.iter().enumerate() {
            if i == j {
                continue;
            }
            let cross = builder.push_step(L0Rule::MulNonNeg(r_i_nn, qwr_j));
            x_aux_acc = builder.push_step(L0Rule::AddNonNeg(x_aux_acc, cross));
        }
    }
    let x_times_aux = x_poly.mul(&aux_poly, limits).ok()?;
    let x_aux_pos = builder.push_step(L0Rule::PolyIdentity {
        target: x_times_aux.to_expr(),
        base: Some(x_aux_acc),
        ideal_terms: aux_ideal,
    });
    let x_pos = builder.push_step(L0Rule::DivPosFactor {
        product_step: x_aux_pos,
        pos_factor_step: aux_pos,
        quotient: x_poly.to_expr(),
    });

    // Zero-denominator pure-L0 Hölder identity:
    // `sum_i r_i * (S - X * q_i * r_i * w_i)^2 * (2*S + X * q_i * r_i * w_i) == X * (X^2 * M - S^3)`
    let c2 = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(2.into())));
    let two_s_pos = builder.push_step(L0Rule::MulPos(c2, s_pos));
    let mut holder_acc: Option<usize> = None;
    let mut holder_ideal: Vec<(Expr, usize)> = Vec::new();
    let x3 = x_poly.pow(3, limits).ok()?;
    let s2 = s_poly.pow(2, limits).ok()?;
    for i in 0..k {
        let b_i_poly = x_poly
            .mul(&terms[i].1, limits)
            .ok()?
            .mul(&Poly::var(&r_vars[i]), limits)
            .ok()?
            .mul(&weights[i], limits)
            .ok()?;
        let b_i_nn = builder.push_step(L0Rule::MulNonNeg(x_nn, qwr_nn[i]));
        let diff_sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
            s_poly.to_expr(),
            b_i_poly.to_expr(),
        )));
        let sum_pos = builder.push_step(L0Rule::AddNonNeg(two_s_pos, b_i_nn));
        let prod1 = builder.push_step(L0Rule::MulNonNeg(diff_sq, sum_pos));
        let term_i = builder.push_step(L0Rule::MulNonNeg(r_nn_steps[i], prod1));
        holder_acc = Some(match holder_acc {
            None => term_i,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, term_i)),
        });
        let qr2_plus_p = terms[i]
            .1
            .mul(&Poly::var(&r_vars[i]).pow(2, limits).ok()?, limits)
            .ok()?
            .add(&terms[i].0, limits)
            .ok()?;
        let w3 = weights[i].pow(3, limits).ok()?;
        let part1 = s2
            .mul(&x_poly, limits)
            .ok()?
            .mul(&weights[i], limits)
            .ok()?
            .scale(&BigRational::from_integer(3.into()));
        let part2 = x3
            .mul(&terms[i].1, limits)
            .ok()?
            .mul(&w3, limits)
            .ok()?
            .mul(&qr2_plus_p, limits)
            .ok()?;
        let h_i = part1.sub(&part2, limits).ok()?;
        holder_ideal.push((h_i.to_expr(), r_eq_steps[i]));
    }
    let holder_sum = holder_acc?;
    let x2m_minus_s3 = x_poly
        .pow(2, limits)
        .ok()?
        .mul(m_poly, limits)
        .ok()?
        .sub(&s_poly.pow(3, limits).ok()?, limits)
        .ok()?;
    let x_times_holder = x_poly.mul(&x2m_minus_s3, limits).ok()?;
    let x_holder_nn = builder.push_step(L0Rule::PolyIdentity {
        target: x_times_holder.to_expr(),
        base: Some(holder_sum),
        ideal_terms: holder_ideal,
    });
    let holder_ge = builder.push_step(L0Rule::DivPosFactor {
        product_step: x_holder_nn,
        pos_factor_step: x_pos,
        quotient: x2m_minus_s3.to_expr(),
    });
    // Derive `M > 0` unconditionally in pure L0 from `X^2 * M = (X^2 * M - S^3) + S^3 > 0` and `X^2 > 0`!
    let s2_pos = builder.push_step(L0Rule::MulPos(s_pos, s_pos));
    let s3_pos = builder.push_step(L0Rule::MulPos(s2_pos, s_pos));
    let x2m_sum = builder.push_step(L0Rule::AddNonNeg(holder_ge, s3_pos));
    let x2_poly = x_poly.pow(2, limits).ok()?;
    let x2m_poly = x2_poly.mul(m_poly, limits).ok()?;
    let x2m_pos = builder.push_step(L0Rule::PolyIdentity {
        target: x2m_poly.to_expr(),
        base: Some(x2m_sum),
        ideal_terms: vec![],
    });
    let x2_pos = builder.push_step(L0Rule::MulPos(x_pos, x_pos));
    let m_pos = builder.push_step(L0Rule::DivPosFactor {
        product_step: x2m_pos,
        pos_factor_step: x2_pos,
        quotient: m_poly.to_expr(),
    });

    // Splice polynomial cert `C_den * S^3 - C_num * M >= 0` (or `> 0`).
    let offset = builder.steps.len();
    for rule in &poly_cert.steps {
        builder.push_step(proof::relocate::shift_rule(rule, offset));
    }
    for (g_e, g_s) in &poly_cert.denom_guards {
        builder.denom_guards.push((g_e.clone(), g_s + offset));
    }
    let poly_ge = poly_cert.conclusion + offset;

    let c_den_pos = prove_pos_escalated(&mut builder, problem, c_den, &mut esc_budget, limits)?;
    let scaled_holder = builder.push_step(L0Rule::MulNonNeg(c_den_pos, holder_ge));
    let combined = builder.push_step(L0Rule::AddNonNeg(scaled_holder, poly_ge));
    let sq_diff_target = c_den
        .mul(&x_poly.pow(2, limits).ok()?, limits)
        .ok()?
        .sub(c_num, limits)
        .ok()?;
    let m_times_sq = m_poly.mul(&sq_diff_target, limits).ok()?;
    let m_sq_step = builder.push_step(L0Rule::PolyIdentity {
        target: m_times_sq.to_expr(),
        base: Some(combined),
        ideal_terms: vec![],
    });
    let sq_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: m_sq_step,
        pos_factor_step: m_pos,
        quotient: sq_diff_target.to_expr(),
    });

    // Link `C_den * X^2 - C_num >= 0` to `X * rd - rn >= 0` via `NonNegSquareDiff`:
    // `c_den * ((X * rd)^2 - rn^2) == rd^2 * (c_den * X^2 - c_num) (mod other_r_eqs)`!
    let (rn, rd) = Poly::rational_from_expr(&lifted_other, limits).ok()?;
    let rd_pos = prove_pos_escalated(&mut builder, problem, &rd, &mut esc_budget, limits)?;
    let rn_nn = builder.prove_nonneg(&rn.to_expr())?;
    let x_rd_poly = x_poly.mul(&rd, limits).ok()?;
    let x_rd_nn = builder.push_step(L0Rule::MulPos(x_pos, rd_pos));
    let rd2_pos = builder.push_step(L0Rule::MulPos(rd_pos, rd_pos));
    let rd2_poly = rd.pow(2, limits).ok()?;
    let scaled_sq_step = if is_strict {
        builder.push_step(L0Rule::MulPos(rd2_pos, sq_step))
    } else {
        builder.push_step(L0Rule::MulNonNeg(rd2_pos, sq_step))
    };
    let xrd2_minus_rn2 = x_rd_poly
        .pow(2, limits)
        .ok()?
        .sub(&rn.pow(2, limits).ok()?, limits)
        .ok()?;
    let wanted_scaled = c_den.mul(&xrd2_minus_rn2, limits).ok()?;
    let have_scaled = rd2_poly.mul(&sq_diff_target, limits).ok()?;
    let mut rem_cur = wanted_scaled.sub(&have_scaled, limits).ok()?;
    let mut eq_ideal: Vec<(Expr, usize)> = Vec::new();
    for (eq_p, eq_s) in &other_r_eqs {
        if rem_cur.is_zero() {
            break;
        }
        if let Some(q) = crate::constraint_homog::exact_poly_div(&rem_cur, eq_p, limits) {
            eq_ideal.push((q.to_expr(), *eq_s));
            rem_cur = Poly::zero();
            break;
        }
    }
    if !rem_cur.is_zero() {
        return None;
    }
    let aligned_scaled = builder.push_step(L0Rule::PolyIdentity {
        target: wanted_scaled.to_expr(),
        base: Some(scaled_sq_step),
        ideal_terms: eq_ideal,
    });
    let a2_b2_step = builder.push_step(L0Rule::DivPosFactor {
        product_step: aligned_scaled,
        pos_factor_step: c_den_pos,
        quotient: xrd2_minus_rn2.to_expr(),
    });
    let diff_step = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: x_rd_nn,
        rhs_nonneg: rn_nn,
        sq_diff: a2_b2_step,
    });
    let goal_target = x_rd_poly.sub(&rn, limits).ok()?;
    let goal_step = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(diff_step),
        ideal_terms: vec![],
    });
    let cert = builder.finish(goal_step);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Extract a Lorentz-cone assumption `v0^2 - (v1^2 + ... + vk^2) >= 0` (up to positive scalar `c`),
/// returning `(v0, vec![v1, ..., vk], assump_idx)`.
fn extract_lorentz_assump(
    problem: &Problem,
    limits: PolyLimits,
) -> Vec<(String, Vec<String>, usize)> {
    let mut out = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if !matches!(a.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
            || !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
        {
            continue;
        }
        let (Ok(lp), Ok(rp)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        let Ok(raw) = lp.sub(&rp, limits) else {
            continue;
        };
        let p = match a.op {
            RelOp::Ge | RelOp::Gt => raw,
            RelOp::Le | RelOp::Lt => raw.neg(),
            _ => continue,
        };
        if p.degree() != 2 || p.num_terms() < 2 {
            continue;
        }
        let mut pos_var: Option<(String, BigRational)> = None;
        let mut neg_vars: Vec<String> = Vec::new();
        let mut ok = true;
        for (m, c) in p.terms() {
            if m.degree() != 2 || m.powers().len() != 1 {
                ok = false;
                break;
            }
            let Some((v, &e)) = m.powers().iter().next() else {
                ok = false;
                break;
            };
            if e != 2 {
                ok = false;
                break;
            }
            if c.is_positive() {
                if pos_var.is_some() {
                    ok = false;
                    break;
                }
                pos_var = Some((v.clone(), c.clone()));
            } else if c.is_negative() {
                neg_vars.push(v.clone());
            } else {
                ok = false;
                break;
            }
        }
        if !ok || neg_vars.is_empty() {
            continue;
        }
        let Some((v0, c0)) = pos_var else {
            continue;
        };
        // Require uniform magnitude `|c_i| == c0`.
        let all_match = p.terms().values().all(|c| c.abs() == c0);
        if all_match {
            out.push((v0, neg_vars, idx));
        }
    }
    out
}

/// Pure-L0 Aczél Inequality Prover for arbitrary arity `k >= 1`:
/// `(a0*b0 - sum_{i=1}^k a_i*b_i)^2 >= (a0^2 - sum a_i^2) * (b0^2 - sum b_i^2)`
/// under `a0^2 >= sum a_i^2` (and optionally `b0^2 >= sum b_i^2`, `a0 >= 0`, `b0 >= 0`).
/// Uses auxiliary `RadicalLift` `r_A = sqrt(A)`, `r_B = sqrt(B)` + `NonNegSquareDiff` +
/// exact degree-4 identity `(a0*b0 - S)^2 - (a0^2 - A)*(b0^2 - B) ==
/// (r_A*r_B - S)*((a0*b0 - S) + (a0*b0 - r_A*r_B)) + (a0*r_B - b0*r_A)^2 (mod r_A^2-A, r_B^2-B)`
/// with a single `CaseSplit` on `S = sum a_i*b_i` (zero `A = 0` singularity!).
pub fn prove_via_aczel_l0(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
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
    let lorentz = extract_lorentz_assump(problem, limits);
    if lorentz.is_empty() {
        return None;
    }
    let lp = Poly::from_expr(&problem.goal.lhs, limits).ok()?;
    let rp = Poly::from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = lp.sub(&rp, limits).ok()?;
    let orig_diff = match problem.goal.op {
        RelOp::Ge => raw_diff,
        RelOp::Le => raw_diff.neg(),
        _ => return None,
    };
    if orig_diff.degree() != 4 {
        return None;
    }

    // Match two disjoint Lorentz vectors `(a0, a_vec)` and `(b0, b_vec)` of equal length `k`.
    #[allow(clippy::type_complexity)]
    let mut candidate_pairs: Vec<(String, Vec<String>, String, Vec<String>, Option<usize>)> =
        Vec::new();
    for i in 0..lorentz.len() {
        for j in (i + 1)..lorentz.len() {
            let (ref a0, ref a_vec, _) = lorentz[i];
            let (ref b0, ref b_vec, b_idx) = lorentz[j];
            if a_vec.len() == b_vec.len() && a0 != b0 {
                let a_set: std::collections::BTreeSet<&String> =
                    std::iter::once(a0).chain(a_vec.iter()).collect();
                let b_set: std::collections::BTreeSet<&String> =
                    std::iter::once(b0).chain(b_vec.iter()).collect();
                if a_set.is_disjoint(&b_set) {
                    candidate_pairs.push((
                        a0.clone(),
                        a_vec.clone(),
                        b0.clone(),
                        b_vec.clone(),
                        Some(b_idx),
                    ));
                }
            }
        }
    }
    // Also support single Lorentz assumption `a0^2 - A >= 0` by inferring `(b0, b_vec)` from the
    // remaining problem variables (paired via the `-2*a0*b0*a_i*b_i` cross-terms in `orig_diff`).
    if candidate_pairs.is_empty() && lorentz.len() == 1 {
        let (ref a0, ref a_vec, _) = lorentz[0];
        let k = a_vec.len();
        let a_set: std::collections::BTreeSet<&String> =
            std::iter::once(a0).chain(a_vec.iter()).collect();
        let rem: Vec<String> = problem
            .variables
            .iter()
            .filter(|v| !a_set.contains(v))
            .cloned()
            .collect();
        if rem.len() == k + 1 {
            // Find `b0` as the unique remaining var appearing in a `a0^2 * b_i^2` absence / `a0*b0*a1*b1` term.
            for b0_cand in &rem {
                let b_rest: Vec<String> = rem.iter().filter(|v| *v != b0_cand).cloned().collect();
                candidate_pairs.push((a0.clone(), a_vec.clone(), b0_cand.clone(), b_rest, None));
            }
        }
    }

    for (a0, a_vec, b0, b_vec_raw, b_assump_opt) in candidate_pairs {
        let k = a_vec.len();
        // Align `b_vec` to `a_vec` using the cross-term `-2 * c * a0 * b0 * a_i * b_j` in `orig_diff`!
        let mut b_vec: Vec<String> = Vec::with_capacity(k);
        let mut used_b: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        let mut align_ok = true;
        for ai in &a_vec {
            let mut found = None;
            for bj in &b_vec_raw {
                if used_b.contains(bj) {
                    continue;
                }
                let mut m_map = BTreeMap::new();
                m_map.insert(a0.clone(), 1u32);
                m_map.insert(b0.clone(), 1u32);
                m_map.insert(ai.clone(), 1u32);
                m_map.insert(bj.clone(), 1u32);
                let mon = Monomial::from_powers(m_map);
                if orig_diff.terms().get(&mon).is_some_and(|c| c.is_negative()) {
                    found = Some(bj.clone());
                    break;
                }
            }
            if let Some(bj) = found {
                used_b.insert(bj.clone());
                b_vec.push(bj);
            } else {
                align_ok = false;
                break;
            }
        }
        if !align_ok || b_vec.len() != k {
            continue;
        }

        // Check exact Aczél polynomial identity: `orig_diff == scale * ((a0*b0 - S)^2 - (a0^2 - A)*(b0^2 - B))`.
        let a0_p = Poly::var(&a0);
        let b0_p = Poly::var(&b0);
        let a0_sq = a0_p.pow(2, limits).ok()?;
        let b0_sq = b0_p.pow(2, limits).ok()?;
        let mut a_sum = Poly::zero();
        let mut b_sum = Poly::zero();
        let mut s_poly = Poly::zero();
        for i in 0..k {
            let ai = Poly::var(&a_vec[i]);
            let bi = Poly::var(&b_vec[i]);
            a_sum = a_sum.add(&ai.pow(2, limits).ok()?, limits).ok()?;
            b_sum = b_sum.add(&bi.pow(2, limits).ok()?, limits).ok()?;
            s_poly = s_poly.add(&ai.mul(&bi, limits).ok()?, limits).ok()?;
        }
        let ab_minus_s = a0_p.mul(&b0_p, limits).ok()?.sub(&s_poly, limits).ok()?;
        let expected = ab_minus_s
            .pow(2, limits)
            .ok()?
            .sub(
                &a0_sq
                    .sub(&a_sum, limits)
                    .ok()?
                    .mul(&b0_sq.sub(&b_sum, limits).ok()?, limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        if expected.is_zero() || orig_diff.num_terms() != expected.num_terms() {
            continue;
        }
        let Some((first_m, first_ec)) = expected.terms().iter().next() else {
            continue;
        };
        let Some(first_oc) = orig_diff.terms().get(first_m) else {
            continue;
        };
        let scale = first_oc / first_ec;
        if !scale.is_positive() || expected.scale(&scale) != orig_diff {
            continue;
        }

        // Build the pure-L0 Aczél certificate!
        let cert = build_aczel_cert(
            problem,
            &a0,
            &a_vec,
            &b0,
            &b_vec,
            &a_sum,
            &b_sum,
            &s_poly,
            &orig_diff,
            &scale,
            b_assump_opt.is_some(),
            limits,
        );
        if let Some(c) = cert
            && verify_proof(problem, &c, limits).is_ok()
        {
            return Some(c);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn build_aczel_cert(
    problem: &Problem,
    a0: &str,
    a_vec: &[String],
    b0: &str,
    b_vec: &[String],
    a_sum: &Poly,
    b_sum: &Poly,
    s_poly: &Poly,
    orig_diff: &Poly,
    scale: &BigRational,
    has_b_lorentz: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !has_b_lorentz {
        // CaseSplit on `b0^2 - B`: on `-(b0^2 - B) >= 0`, `(a0*b0 - S)^2 + (a0^2 - A)*(-(b0^2 - B)) >= 0`!
        let split_expr = Poly::var(b0)
            .pow(2, limits)
            .ok()?
            .sub(b_sum, limits)
            .ok()?
            .to_expr();
        let mut pos_prob = problem.clone();
        pos_prob.assumptions.push(Relation {
            lhs: split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let pos_branch = build_aczel_cert(
            &pos_prob, a0, a_vec, b0, b_vec, a_sum, b_sum, s_poly, orig_diff, scale, true, limits,
        )?;
        let mut neg_prob = problem.clone();
        let neg_split = Expr::mk_neg(split_expr.clone());
        neg_prob.assumptions.push(Relation {
            lhs: neg_split,
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut nb = CertBuilder::new(limits);
        nb.seed_assumptions(&neg_prob);
        let a_lor = nb.prove_nonneg(
            &Poly::var(a0)
                .pow(2, limits)
                .ok()?
                .sub(a_sum, limits)
                .ok()?
                .to_expr(),
        )?;
        let neg_b_lor = nb.push_step(L0Rule::Assume(problem.assumptions.len()));
        let sq = nb.push_step(L0Rule::SquareNonNeg(
            Poly::var(a0)
                .mul(&Poly::var(b0), limits)
                .ok()?
                .sub(s_poly, limits)
                .ok()?
                .to_expr(),
        ));
        let prod = nb.push_step(L0Rule::MulNonNeg(a_lor, neg_b_lor));
        let sum = nb.push_step(L0Rule::AddNonNeg(sq, prod));
        let scaled = if scale.is_one() {
            sum
        } else {
            let sc = nb.push_step(L0Rule::ConstPos(scale.clone()));
            nb.push_step(L0Rule::MulNonNeg(sc, sum))
        };
        let concl = nb.push_step(L0Rule::PolyIdentity {
            target: orig_diff.to_expr(),
            base: Some(scaled),
            ideal_terms: vec![],
        });
        let neg_branch = nb.finish(concl);
        return Some(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr,
                nonneg_branch: Box::new(pos_branch),
                nonpos_branch: Box::new(neg_branch),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }

    // Check if `a0 >= 0` and `b0 >= 0` (or `-a0 >= 0`, `-b0 >= 0`) are known; if not, CaseSplit.
    let mut probe = CertBuilder::new(limits);
    probe.seed_assumptions(problem);
    let a0_sign = if probe.prove_nonneg(&Expr::Var(a0.to_string())).is_some() {
        Some(true)
    } else if probe
        .prove_nonneg(&Expr::mk_neg(Expr::Var(a0.to_string())))
        .is_some()
    {
        Some(false)
    } else {
        None
    };
    if a0_sign.is_none() {
        let split_expr = Expr::Var(a0.to_string());
        let mut p1 = problem.clone();
        p1.assumptions.push(Relation {
            lhs: split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut p2 = problem.clone();
        p2.assumptions.push(Relation {
            lhs: Expr::mk_neg(split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let b1 = build_aczel_cert(
            &p1, a0, a_vec, b0, b_vec, a_sum, b_sum, s_poly, orig_diff, scale, true, limits,
        )?;
        let b2 = build_aczel_cert(
            &p2, a0, a_vec, b0, b_vec, a_sum, b_sum, s_poly, orig_diff, scale, true, limits,
        )?;
        return Some(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr,
                nonneg_branch: Box::new(b1),
                nonpos_branch: Box::new(b2),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }
    let b0_sign = if probe.prove_nonneg(&Expr::Var(b0.to_string())).is_some() {
        Some(true)
    } else if probe
        .prove_nonneg(&Expr::mk_neg(Expr::Var(b0.to_string())))
        .is_some()
    {
        Some(false)
    } else {
        None
    };
    if b0_sign.is_none() {
        let split_expr = Expr::Var(b0.to_string());
        let mut p1 = problem.clone();
        p1.assumptions.push(Relation {
            lhs: split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let mut p2 = problem.clone();
        p2.assumptions.push(Relation {
            lhs: Expr::mk_neg(split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let b1 = build_aczel_cert(
            &p1, a0, a_vec, b0, b_vec, a_sum, b_sum, s_poly, orig_diff, scale, true, limits,
        )?;
        let b2 = build_aczel_cert(
            &p2, a0, a_vec, b0, b_vec, a_sum, b_sum, s_poly, orig_diff, scale, true, limits,
        )?;
        return Some(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr,
                nonneg_branch: Box::new(b1),
                nonpos_branch: Box::new(b2),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }

    let a_pos_sign = a0_sign?;
    let b_pos_sign = b0_sign?;
    // Effective nonneg scalars `a0_eff = +-a0 >= 0`, `b0_eff = +-b0 >= 0`, and signed inner product `s_eff`:
    // `(a0*b0 - S)^2 == (a0_eff*b0_eff - s_eff)^2` where `s_eff = (a_sign*b_sign) * S`.
    let same_sign = a_pos_sign == b_pos_sign;
    let s_eff = if same_sign {
        s_poly.clone()
    } else {
        s_poly.neg()
    };
    let split_s_expr = s_eff.to_expr();
    let mut s_nonneg_prob = problem.clone();
    s_nonneg_prob.assumptions.push(Relation {
        lhs: split_s_expr.clone(),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });
    let mut s_nonpos_prob = problem.clone();
    s_nonpos_prob.assumptions.push(Relation {
        lhs: Expr::mk_neg(split_s_expr.clone()),
        op: RelOp::Ge,
        rhs: Expr::int(0),
    });

    let b_nonneg = build_aczel_leaf(
        &s_nonneg_prob,
        a0,
        a_pos_sign,
        a_vec,
        b0,
        b_pos_sign,
        b_vec,
        a_sum,
        b_sum,
        &s_eff,
        true,
        problem.assumptions.len(),
        orig_diff,
        scale,
        limits,
    )?;
    let b_nonpos = build_aczel_leaf(
        &s_nonpos_prob,
        a0,
        a_pos_sign,
        a_vec,
        b0,
        b_pos_sign,
        b_vec,
        a_sum,
        b_sum,
        &s_eff,
        false,
        problem.assumptions.len(),
        orig_diff,
        scale,
        limits,
    )?;
    Some(ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr: split_s_expr,
            nonneg_branch: Box::new(b_nonneg),
            nonpos_branch: Box::new(b_nonpos),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    })
}

#[allow(clippy::too_many_arguments)]
fn build_aczel_leaf(
    problem: &Problem,
    a0: &str,
    a_pos_sign: bool,
    a_vec: &[String],
    b0: &str,
    b_pos_sign: bool,
    b_vec: &[String],
    a_sum: &Poly,
    b_sum: &Poly,
    s_eff: &Poly,
    s_is_nonneg: bool,
    s_assump_idx: usize,
    orig_diff: &Poly,
    scale: &BigRational,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let k = a_vec.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let a0_eff_p = if a_pos_sign {
        Poly::var(a0)
    } else {
        Poly::var(a0).neg()
    };
    let b0_eff_p = if b_pos_sign {
        Poly::var(b0)
    } else {
        Poly::var(b0).neg()
    };
    let a0_nn = builder.prove_nonneg(&a0_eff_p.to_expr())?;
    let b0_nn = builder.prove_nonneg(&b0_eff_p.to_expr())?;

    let a_lor_p = a0_eff_p.pow(2, limits).ok()?.sub(a_sum, limits).ok()?;
    let b_lor_p = b0_eff_p.pow(2, limits).ok()?.sub(b_sum, limits).ok()?;
    let a_lor_nn = builder.prove_nonneg(&a_lor_p.to_expr())?;
    let b_lor_nn = builder.prove_nonneg(&b_lor_p.to_expr())?;

    // Prove `A = sum a_i^2 >= 0` and `B = sum b_i^2 >= 0` via `SquareNonNeg`.
    let a_sq_steps: Vec<usize> = a_vec
        .iter()
        .map(|v| builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone()))))
        .collect();
    let a_nn_raw = sum_steps(&mut builder, &a_sq_steps)?;
    let a_nn = builder.push_step(L0Rule::PolyIdentity {
        target: a_sum.to_expr(),
        base: Some(a_nn_raw),
        ideal_terms: vec![],
    });
    let b_sq_steps: Vec<usize> = b_vec
        .iter()
        .map(|v| builder.push_step(L0Rule::SquareNonNeg(Expr::Var(v.clone()))))
        .collect();
    let b_nn_raw = sum_steps(&mut builder, &b_sq_steps)?;
    let b_nn = builder.push_step(L0Rule::PolyIdentity {
        target: b_sum.to_expr(),
        base: Some(b_nn_raw),
        ideal_terms: vec![],
    });

    // Lift auxiliary square roots `r_A = sqrt(A) >= 0`, `r_B = sqrt(B) >= 0`.
    let ra_var = "__acz_ra".to_string();
    let rb_var = "__acz_rb".to_string();
    let ra_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: ra_var.clone(),
        radicand: a_sum.to_expr(),
        nonneg_step: a_nn,
        degree: 2,
    });
    let rb_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: rb_var.clone(),
        radicand: b_sum.to_expr(),
        nonneg_step: b_nn,
        degree: 2,
    });
    let ra_nn = builder.push_step(L0Rule::RadicalNonNeg(ra_idx));
    let ra_eq = builder.push_step(L0Rule::RadicalEq(ra_idx)); // `r_A^2 - A = 0`
    let rb_nn = builder.push_step(L0Rule::RadicalNonNeg(rb_idx));
    let rb_eq = builder.push_step(L0Rule::RadicalEq(rb_idx)); // `r_B^2 - B = 0`

    let ra_p = Poly::var(&ra_var);
    let rb_p = Poly::var(&rb_var);
    let ra2_p = ra_p.pow(2, limits).ok()?;
    let rb2_p = rb_p.pow(2, limits).ok()?;

    // 1. `a0_eff - r_A >= 0` via `NonNegSquareDiff`.
    let a02_minus_ra2 = a0_eff_p.pow(2, limits).ok()?.sub(&ra2_p, limits).ok()?;
    let a02_ra2_nn = builder.push_step(L0Rule::PolyIdentity {
        target: a02_minus_ra2.to_expr(),
        base: Some(a_lor_nn),
        ideal_terms: vec![(Expr::int(-1), ra_eq)],
    });
    let a0_minus_ra = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: a0_nn,
        rhs_nonneg: ra_nn,
        sq_diff: a02_ra2_nn,
    });

    // 2. `b0_eff - r_B >= 0` via `NonNegSquareDiff`.
    let b02_minus_rb2 = b0_eff_p.pow(2, limits).ok()?.sub(&rb2_p, limits).ok()?;
    let b02_rb2_nn = builder.push_step(L0Rule::PolyIdentity {
        target: b02_minus_rb2.to_expr(),
        base: Some(b_lor_nn),
        ideal_terms: vec![(Expr::int(-1), rb_eq)],
    });
    let b0_minus_rb = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: b0_nn,
        rhs_nonneg: rb_nn,
        sq_diff: b02_rb2_nn,
    });

    // 3. `r_A * r_B - s_eff >= 0`!
    let rarb_nn = builder.push_step(L0Rule::MulNonNeg(ra_nn, rb_nn));
    let s_assump = builder.push_step(L0Rule::Assume(s_assump_idx));
    let rarb_minus_s = if s_is_nonneg {
        // Lagrange identity: `A*B - S^2 == sum_{i<j} (a_i*b_j - a_j*b_i)^2 >= 0`.
        let mut lag_steps = Vec::new();
        for i in 0..k {
            for j in (i + 1)..k {
                let d = Expr::mk_sub(
                    Expr::mk_mul(Expr::Var(a_vec[i].clone()), Expr::Var(b_vec[j].clone())),
                    Expr::mk_mul(Expr::Var(a_vec[j].clone()), Expr::Var(b_vec[i].clone())),
                );
                lag_steps.push(builder.push_step(L0Rule::SquareNonNeg(d)));
            }
        }
        let lag_nn = if lag_steps.is_empty() {
            builder.push_step(L0Rule::SquareNonNeg(Expr::int(0)))
        } else {
            sum_steps(&mut builder, &lag_steps)?
        };
        let rarb_sq_minus_s2 = ra2_p
            .mul(&rb2_p, limits)
            .ok()?
            .sub(&s_eff.pow(2, limits).ok()?, limits)
            .ok()?;
        let sq_diff_s = builder.push_step(L0Rule::PolyIdentity {
            target: rarb_sq_minus_s2.to_expr(),
            base: Some(lag_nn),
            ideal_terms: vec![(b_sum.to_expr(), ra_eq), (ra2_p.to_expr(), rb_eq)],
        });
        builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: rarb_nn,
            rhs_nonneg: s_assump,
            sq_diff: sq_diff_s,
        })
    } else {
        // `-s_eff >= 0`, so `r_A*r_B + (-s_eff) >= 0` directly!
        let sum_s = builder.push_step(L0Rule::AddNonNeg(rarb_nn, s_assump));
        let target_p = ra_p.mul(&rb_p, limits).ok()?.sub(s_eff, limits).ok()?;
        builder.push_step(L0Rule::PolyIdentity {
            target: target_p.to_expr(),
            base: Some(sum_s),
            ideal_terms: vec![],
        })
    };

    // 4. `a0_eff*b0_eff - r_A*r_B = (a0_eff - r_A)*b0_eff + r_A*(b0_eff - r_B) >= 0`.
    let t1 = builder.push_step(L0Rule::MulNonNeg(a0_minus_ra, b0_nn));
    let t2 = builder.push_step(L0Rule::MulNonNeg(ra_nn, b0_minus_rb));
    let ab_minus_rarb = builder.push_step(L0Rule::AddNonNeg(t1, t2));
    // `a0_eff*b0_eff - s_eff = (a0_eff*b0_eff - r_A*r_B) + (r_A*r_B - s_eff) >= 0`.
    let ab_minus_s = builder.push_step(L0Rule::AddNonNeg(ab_minus_rarb, rarb_minus_s));
    let sum_ab = builder.push_step(L0Rule::AddNonNeg(ab_minus_s, ab_minus_rarb));
    let part1 = builder.push_step(L0Rule::MulNonNeg(rarb_minus_s, sum_ab));

    // 5. `(a0_eff*r_B - b0_eff*r_A)^2 >= 0`.
    let cross_expr = a0_eff_p
        .mul(&rb_p, limits)
        .ok()?
        .sub(&b0_eff_p.mul(&ra_p, limits).ok()?, limits)
        .ok()?
        .to_expr();
    let part2 = builder.push_step(L0Rule::SquareNonNeg(cross_expr));
    let core = builder.push_step(L0Rule::AddNonNeg(part1, part2));

    // 6. Link to `orig_diff` modulo `r_A^2 - A = 0` and `r_B^2 - B = 0`:
    // `target - core == -(b0^2 - B)*(r_A^2 - A) - (a0^2 - r_A^2)*(r_B^2 - B)`.
    let scaled_core = if scale.is_one() {
        core
    } else {
        let sc = builder.push_step(L0Rule::ConstPos(scale.clone()));
        builder.push_step(L0Rule::MulNonNeg(sc, core))
    };
    let h_ra = b_lor_p.neg().scale(scale);
    let h_rb = a02_minus_ra2.neg().scale(scale);
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: orig_diff.to_expr(),
        base: Some(scaled_core),
        ideal_terms: vec![(h_ra.to_expr(), ra_eq), (h_rb.to_expr(), rb_eq)],
    });
    Some(builder.finish(concl))
}

// ===========================================================================
// Wave 2.5: Pure-L0 Young's Polynomial Identity Engine
// (Arbitrary-Arity Power Mean, Popoviciu Hyperbolic Holder, Stengle Forms)
// ===========================================================================

/// Emit pure-L0 proof of the exact Young polynomial identity for integers `p > q >= 1`:
///   `q * u^p + (p - q) * v^p - p * u^q * v^(p - q) == (u - v)^2 * sum_{k=0}^{p-2} c_k * u^(p-2-k) * v^k >= 0`
/// where `c_k = q*(k+1)` for `k < p - q` and `(p - q)*(p - 1 - k)` for `k >= p - q`.
/// Requires `u_nn` proving `u >= 0` and `v_nn` proving `v >= 0`.
fn emit_young_poly_nonneg(
    builder: &mut CertBuilder,
    u_expr: &Expr,
    u_nn: usize,
    v_expr: &Expr,
    v_nn: usize,
    p: u32,
    q: u32,
) -> Option<usize> {
    if q == 0 || q >= p {
        return None;
    }
    let r = p - q;
    let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
        u_expr.clone(),
        v_expr.clone(),
    )));
    let max_pow = (p - 2) as usize;
    let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
    let mut u_pows = Vec::with_capacity(max_pow + 1);
    let mut v_pows = Vec::with_capacity(max_pow + 1);
    u_pows.push(one_pos);
    v_pows.push(one_pos);
    for m in 1..=max_pow {
        let up = if m == 1 {
            u_nn
        } else {
            builder.push_step(L0Rule::MulNonNeg(u_pows[m - 1], u_nn))
        };
        let vp = if m == 1 {
            v_nn
        } else {
            builder.push_step(L0Rule::MulNonNeg(v_pows[m - 1], v_nn))
        };
        u_pows.push(up);
        v_pows.push(vp);
    }
    let mut q_terms = Vec::with_capacity(max_pow + 1);
    for (k, &vk) in v_pows.iter().enumerate().take(max_pow + 1) {
        let k_u = k as u32;
        let coeff = if k_u < r {
            (q as i64) * ((k_u + 1) as i64)
        } else {
            (r as i64) * ((p - 1 - k_u) as i64)
        };
        let c_pos = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(coeff.into())));
        let u_idx = max_pow - k;
        let mon = if u_idx == 0 && k == 0 {
            c_pos
        } else if u_idx == 0 {
            builder.push_step(L0Rule::MulNonNeg(c_pos, vk))
        } else if k == 0 {
            builder.push_step(L0Rule::MulNonNeg(c_pos, u_pows[u_idx]))
        } else {
            let uv = builder.push_step(L0Rule::MulNonNeg(u_pows[u_idx], vk));
            builder.push_step(L0Rule::MulNonNeg(c_pos, uv))
        };
        q_terms.push(mon);
    }
    let q_sum = sum_steps(builder, &q_terms)?;
    Some(builder.push_step(L0Rule::MulNonNeg(sq, q_sum)))
}

/// Emit `A^m - B^m >= 0` from `a_nn` (`A >= 0`), `b_nn` (`B >= 0`), and `diff_nn` (`A - B >= 0`)
/// via telescoping `A^m - B^m == (A - B) * sum_{j=0}^{m-1} A^(m-1-j) * B^j >= 0`.
fn emit_pow_diff_nonneg(
    builder: &mut CertBuilder,
    a_nn: usize,
    b_nn: usize,
    diff_nn: usize,
    m: u32,
) -> Option<usize> {
    if m == 0 {
        return None;
    }
    if m == 1 {
        return Some(diff_nn);
    }
    let one_pos = builder.push_step(L0Rule::ConstPos(BigRational::one()));
    let max_p = (m - 1) as usize;
    let mut a_pows = Vec::with_capacity(max_p + 1);
    let mut b_pows = Vec::with_capacity(max_p + 1);
    a_pows.push(one_pos);
    b_pows.push(one_pos);
    for j in 1..=max_p {
        let ap = if j == 1 {
            a_nn
        } else {
            builder.push_step(L0Rule::MulNonNeg(a_pows[j - 1], a_nn))
        };
        let bp = if j == 1 {
            b_nn
        } else {
            builder.push_step(L0Rule::MulNonNeg(b_pows[j - 1], b_nn))
        };
        a_pows.push(ap);
        b_pows.push(bp);
    }
    let mut terms = Vec::with_capacity(max_p + 1);
    for (j, &bj) in b_pows.iter().enumerate().take(max_p + 1) {
        let ai = max_p - j;
        let t = if ai == 0 {
            bj
        } else if j == 0 {
            a_pows[ai]
        } else {
            builder.push_step(L0Rule::MulNonNeg(a_pows[ai], bj))
        };
        terms.push(t);
    }
    let factor = sum_steps(builder, &terms)?;
    Some(builder.push_step(L0Rule::MulNonNeg(diff_nn, factor)))
}

/// Pure-L0 dispatch for exact Young-identity families:
/// 1. Power Mean: `((sum x_i^p)/n)^q >= ((sum x_i^q)/n)^p` (`p > q >= 1`, `p*q <= max_degree`)
/// 2. Popoviciu Hyperbolic Hölder (`p in {3, 4}`): `(a0^p - sum a_i^p)*(b0^p - sum b_i^p)^(p-1) <= (a0*b0^(p-1) - sum a_i*b_i^(p-1))^p`
/// 3. Stengle 1974 forms (`deg <= 22`): `x^(2k+1)*z^(2k+1) + (y^2*z^(2k-1) - x^(2k+1) - x*z^(2k))^2 >= 0`
pub fn prove_via_young_power_popoviciu_stengle_l0(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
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
    if let Some(c) = prove_power_mean_young_l0(problem, ge_side, le_side, limits) {
        return Some(c);
    }
    if let Some(c) = prove_popoviciu_hyperbolic_l0(problem, ge_side, le_side, limits) {
        return Some(c);
    }
    if let Some(c) = prove_stengle_case_young_l0(problem, ge_side, le_side, limits) {
        return Some(c);
    }
    if let Some(c) = prove_maclaurin_newton_l0(problem, ge_side, le_side, limits) {
        return Some(c);
    }
    None
}

/// Pure-L0 Power Mean `((sum x_i^p)/n)^q >= ((sum x_i^q)/n)^p` for any `n >= 2` and `p > q >= 1`
/// with `p * q <= limits.max_degree` via 1 `RadicalLift(r = root(sum x_i^q / n, q))` + Young's identity.
fn prove_power_mean_young_l0(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let (ge_base, q) = extract_pow_u32(ge_side, limits)?;
    let (le_base, p) = extract_pow_u32(le_side, limits)?;
    if q < 1 || p <= q || p.saturating_mul(q) > limits.max_degree {
        return None;
    }
    // Extract `(sum x_i^p) / n` from `ge_base` and `(sum x_i^q) / n` from `le_base`.
    let extract_avg_pows = |e: &Expr, exp: u32| -> Option<(Vec<Expr>, usize)> {
        let Expr::Div(num, den) = e else {
            return None;
        };
        let n_rat = den.eval_rational(&BTreeMap::new()).ok()?;
        if !n_rat.is_integer() || !n_rat.is_positive() {
            return None;
        }
        let n = n_rat.numer().to_usize()?;
        let mut raw = Vec::new();
        flatten_add(num, &mut raw);
        if raw.len() != n || !(2..=12).contains(&n) {
            return None;
        }
        let mut bases = Vec::with_capacity(n);
        for t in raw {
            let (b, e_i) = extract_pow_u32(t, limits)?;
            if e_i != exp {
                return None;
            }
            bases.push(b);
        }
        Some((bases, n))
    };
    let (xs_p, n) = extract_avg_pows(&ge_base, p)?;
    let (xs_q, n2) = extract_avg_pows(&le_base, q)?;
    if n != n2 || xs_p != xs_q {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let mut x_nn = Vec::with_capacity(n);
    for x in &xs_p {
        let s = builder.prove_pos(x).or_else(|| builder.prove_nonneg(x))?;
        x_nn.push(s);
    }

    let sum_xp_expr = sum_exprs(
        &xs_p
            .iter()
            .map(|x| Expr::mk_pow(x.clone(), Expr::int(p as i64)))
            .collect::<Vec<_>>(),
    )?;
    let sum_xq_expr = sum_exprs(
        &xs_p
            .iter()
            .map(|x| {
                if q == 1 {
                    x.clone()
                } else {
                    Expr::mk_pow(x.clone(), Expr::int(q as i64))
                }
            })
            .collect::<Vec<_>>(),
    )?;
    let sum_xp_poly = Poly::from_expr(&sum_xp_expr, limits).ok()?;
    let sum_xq_poly = Poly::from_expr(&sum_xq_expr, limits).ok()?;
    let sum_xp_nn = builder.prove_nonneg(&sum_xp_expr)?;
    let sum_xq_nn = builder.prove_nonneg(&sum_xq_expr)?;

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let orig_raw = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let orig_target = if problem.goal.op == RelOp::Ge {
        orig_raw
    } else {
        orig_raw.neg()
    };

    if q == 1 {
        // `n^(p-1) * sum x_i^p >= (sum x_i)^p`: apply Young's identity to `u = n * x_i`, `v = sum x_j`!
        let n_rat = BigRational::from_integer(BigInt::from(n));
        let n_pos = builder.push_step(L0Rule::ConstPos(n_rat.clone()));
        let mut y_terms = Vec::with_capacity(n);
        for i in 0..n {
            let nx_e = Expr::mk_mul(Expr::Num(n_rat.clone()), xs_p[i].clone());
            let nx_nn = builder.push_step(L0Rule::MulNonNeg(n_pos, x_nn[i]));
            y_terms.push(emit_young_poly_nonneg(
                &mut builder,
                &nx_e,
                nx_nn,
                &sum_xq_expr,
                sum_xq_nn,
                p,
                1,
            )?);
        }
        let y_sum = sum_steps(&mut builder, &y_terms)?;
        // `sum_i [ (n*x_i)^p + (p-1)*S^p - p*(n*x_i)*S^(p-1) ] = n^p * sum x_i^p - n * S^p = n * (n^(p-1)*sum x_i^p - S^p)`.
        let diff_p = sum_xp_poly
            .scale(&n_rat.pow((p - 1) as i32))
            .sub(&sum_xq_poly.pow(p, limits).ok()?, limits)
            .ok()?;
        let scaled_p = diff_p.scale(&n_rat);
        let scaled_s = builder.push_step(L0Rule::PolyIdentity {
            target: scaled_p.to_expr(),
            base: Some(y_sum),
            ideal_terms: vec![],
        });
        let diff_s = builder.push_step(L0Rule::DivPosFactor {
            product_step: scaled_s,
            pos_factor_step: n_pos,
            quotient: diff_p.to_expr(),
        });
        let scale_c = orig_target
            .terms()
            .values()
            .next()
            .and_then(|oc| diff_p.terms().values().next().map(|dc| oc / dc))?;
        let final_s = if scale_c.is_one() {
            builder.push_step(L0Rule::PolyIdentity {
                target: orig_target.to_expr(),
                base: Some(diff_s),
                ideal_terms: vec![],
            })
        } else if scale_c.is_positive() {
            let sc = builder.push_step(L0Rule::ConstPos(scale_c));
            let ms = builder.push_step(L0Rule::MulNonNeg(sc, diff_s));
            builder.push_step(L0Rule::PolyIdentity {
                target: orig_target.to_expr(),
                base: Some(ms),
                ideal_terms: vec![],
            })
        } else {
            return None;
        };
        let cert = builder.finish(final_s);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    // `q >= 2`: lift auxiliary root `r = root(sum x_i^q / n, q) >= 0` (`n * r^q - sum x_i^q = 0`).
    let n_rat = BigRational::from_integer(BigInt::from(n));
    let n_pos = builder.push_step(L0Rule::ConstPos(n_rat.clone()));
    let rad_expr = Expr::mk_div(sum_xq_expr.clone(), Expr::Num(n_rat.clone()));
    builder.denom_guards.push((Expr::Num(n_rat.clone()), n_pos));
    let r_var = "__pmr0".to_string();
    let lidx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: r_var.clone(),
        radicand: rad_expr,
        nonneg_step: sum_xq_nn,
        degree: q,
    });
    let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
    let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
    let r_expr = Expr::Var(r_var.clone());
    let r_poly = Poly::var(&r_var);

    // Sum Young's identity over `i = 0..n`:
    // `sum_i [ q*x_i^p + (p-q)*r^p - p*x_i^q*r^(p-q) ]`
    // `== q*(sum x_i^p - n*r^p) + p*r^(p-q)*(n*r^q - sum x_i^q)`!
    let mut y_terms = Vec::with_capacity(n);
    for i in 0..n {
        y_terms.push(emit_young_poly_nonneg(
            &mut builder,
            &xs_p[i],
            x_nn[i],
            &r_expr,
            r_nn,
            p,
            q,
        )?);
    }
    let y_sum = sum_steps(&mut builder, &y_terms)?;
    let n_rp = r_poly.pow(p, limits).ok()?.scale(&n_rat);
    let inner_diff = sum_xp_poly.sub(&n_rp, limits).ok()?;
    let q_rat = BigRational::from_integer(BigInt::from(q));
    let q_inner = inner_diff.scale(&q_rat);
    // `target - base = -p * r^(p-q) * (n * r^q - sum x_i^q)`!
    let h_young = r_poly
        .pow(p - q, limits)
        .ok()?
        .scale(&BigRational::from_integer(-BigInt::from(p)));
    let q_inner_s = builder.push_step(L0Rule::PolyIdentity {
        target: q_inner.to_expr(),
        base: Some(y_sum),
        ideal_terms: vec![(h_young.to_expr(), r_eq)],
    });
    let q_pos = builder.push_step(L0Rule::ConstPos(q_rat));
    let inner_s = builder.push_step(L0Rule::DivPosFactor {
        product_step: q_inner_s,
        pos_factor_step: q_pos,
        quotient: inner_diff.to_expr(),
    });

    // Raise `sum x_i^p >= n * r^p` to the `q`-th power:
    // `(sum x_i^p)^q - (n * r^p)^q >= 0`, then multiply by `n^(p - q) > 0`:
    // `n^(p - q)*(sum x_i^p)^q - (n * r^q)^p >= 0`!
    let mut rp_nn = r_nn;
    for _ in 1..p {
        rp_nn = builder.push_step(L0Rule::MulNonNeg(rp_nn, r_nn));
    }
    let n_rp_nn = builder.push_step(L0Rule::MulNonNeg(n_pos, rp_nn));
    let pow_q_s = emit_pow_diff_nonneg(&mut builder, sum_xp_nn, n_rp_nn, inner_s, q)?;

    let scale_n = n_rat.pow((p - q) as i32);
    let scale_n_pos = builder.push_step(L0Rule::ConstPos(scale_n.clone()));
    let scaled_pow = builder.push_step(L0Rule::MulNonNeg(scale_n_pos, pow_q_s));

    // Bridge `(n * r^q)^p` to `(sum x_i^q)^p` via closed-form ideal multiplier:
    // `(n * r^q)^p - (sum x_i^q)^p == (n * r^q - sum x_i^q) * sum_{j=0}^{p-1} (n*r^q)^(p-1-j) * (sum x_i^q)^j`!
    let nrq_poly = r_poly.pow(q, limits).ok()?.scale(&n_rat);
    let mut h_pow = Poly::zero();
    for j in 0..p {
        let a_part = nrq_poly.pow(p - 1 - j, limits).ok()?;
        let b_part = sum_xq_poly.pow(j, limits).ok()?;
        h_pow = h_pow.add(&a_part.mul(&b_part, limits).ok()?, limits).ok()?;
    }
    // `target = n^(p-q)*(sum x_i^p)^q - (sum x_i^q)^p`, `base = n^(p-q)*(sum x_i^p)^q - (n*r^q)^p`,
    // so `target - base = +(n*r^q)^p - (sum x_i^q)^p = +h_pow * (n*r^q - sum x_i^q)`.
    let clean_diff = sum_xp_poly
        .pow(q, limits)
        .ok()?
        .scale(&scale_n)
        .sub(&sum_xq_poly.pow(p, limits).ok()?, limits)
        .ok()?;
    let clean_s = builder.push_step(L0Rule::PolyIdentity {
        target: clean_diff.to_expr(),
        base: Some(scaled_pow),
        ideal_terms: vec![(h_pow.to_expr(), r_eq)],
    });

    // Align scalar multiple to `orig_target` (from `Poly::rational_from_expr` clearing `n^q * n^p`).
    let first_m = clean_diff.terms().keys().next()?;
    let oc = orig_target.terms().get(first_m)?;
    let cc = clean_diff.terms().get(first_m)?;
    let ratio = oc / cc;
    if !ratio.is_positive() {
        return None;
    }
    let concl = if ratio.is_one() {
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_target.to_expr(),
            base: Some(clean_s),
            ideal_terms: vec![],
        })
    } else {
        let rc = builder.push_step(L0Rule::ConstPos(ratio));
        let ms = builder.push_step(L0Rule::MulNonNeg(rc, clean_s));
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_target.to_expr(),
            base: Some(ms),
            ideal_terms: vec![],
        })
    };
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Popoviciu Hyperbolic Hölder (`p in {3, 4}`, `k >= 1`):
/// Under `a0^p >= sum_{i=1}^k a_i^p` and `b0^p >= sum_{i=1}^k b_i^p` (`a_i, b_i >= 0`), proves:
///   `(a0^p - sum a_i^p) * (b0^p - sum b_i^p)^(p-1) <= (a0*b0^(p-1) - sum a_i*b_i^(p-1))^p`
/// with ZERO division and ZERO `CaseSplit`, via 2 `RadicalLift`s + zero-division Hölder + `NonNegSquareDiff`!
fn prove_popoviciu_hyperbolic_l0(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !ge_side.denominators().is_empty() || !le_side.denominators().is_empty() {
        return None;
    }
    let (ge_inner, p) = extract_pow_u32(ge_side, limits)?;
    if p != 3 && p != 4 {
        return None;
    }
    // Extract `a0^p >= sum_{i=1}^k a_i^p` cone assumptions from `problem.assumptions`.
    let mut cones: Vec<(String, Vec<String>, Poly, usize)> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if !matches!(a.op, RelOp::Ge | RelOp::Le) || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        let Ok(lp) = Poly::from_expr(&a.lhs, limits) else {
            continue;
        };
        let Ok(rp) = Poly::from_expr(&a.rhs, limits) else {
            continue;
        };
        let Ok(raw) = lp.sub(&rp, limits) else {
            continue;
        };
        let cone_p = if a.op == RelOp::Ge { raw } else { raw.neg() };
        if cone_p.degree() != p || cone_p.num_terms() < 2 {
            continue;
        }
        let mut pos_var: Option<String> = None;
        let mut neg_vars: Vec<String> = Vec::new();
        let mut ok = true;
        for (m, c) in cone_p.terms() {
            if m.degree() != p || m.powers().len() != 1 {
                ok = false;
                break;
            }
            let Some((v, &e)) = m.powers().iter().next() else {
                ok = false;
                break;
            };
            if e != p {
                ok = false;
                break;
            }
            if c.is_one() && pos_var.is_none() {
                pos_var = Some(v.clone());
            } else if *c == -BigRational::one() {
                neg_vars.push(v.clone());
            } else {
                ok = false;
                break;
            }
        }
        if ok
            && let Some(v0) = pos_var
            && !neg_vars.is_empty()
            && neg_vars.len() <= 5
        {
            cones.push((v0, neg_vars, cone_p, idx));
        }
    }
    if cones.len() < 2 {
        return None;
    }

    let ge_poly = Poly::from_expr(ge_side, limits).ok()?;
    let le_poly = Poly::from_expr(le_side, limits).ok()?;
    let ge_inner_poly = Poly::from_expr(&ge_inner, limits).ok()?;
    let orig_diff = ge_poly.sub(&le_poly, limits).ok()?;

    // Match an ordered pair `(A_cone, B_cone)` of equal length `k` where:
    // `le_poly == A_cone * B_cone^(p-1)` and `ge_inner_poly == a0*b0^(p-1) - sum a_i*b_i^(p-1)`.
    let mut matched: Option<(usize, usize, Vec<usize>)> = None;
    'outer: for i in 0..cones.len() {
        for j in 0..cones.len() {
            if i == j || cones[i].1.len() != cones[j].1.len() || cones[i].0 == cones[j].0 {
                continue;
            }
            let Ok(b_pow) = cones[j].2.pow(p - 1, limits) else {
                continue;
            };
            let Ok(cand_le) = cones[i].2.mul(&b_pow, limits) else {
                continue;
            };
            if cand_le != le_poly {
                continue;
            }
            // Match each `a_m` with `b_{perm[m]}` by checking `a0*b0^(p-1) - ge_inner_poly == sum a_m * b_{perm[m]}^{p-1}`.
            let a0_b0 = Poly::var(&cones[i].0)
                .mul(&Poly::var(&cones[j].0).pow(p - 1, limits).ok()?, limits)
                .ok()?;
            let Ok(rem) = a0_b0.sub(&ge_inner_poly, limits) else {
                continue;
            };
            let k = cones[i].1.len();
            if rem.num_terms() != k {
                continue;
            }
            let mut perm: Vec<usize> = Vec::with_capacity(k);
            let mut used = vec![false; k];
            let mut ok = true;
            for am in &cones[i].1 {
                let mut found_b = None;
                for (bi_idx, bm) in cones[j].1.iter().enumerate() {
                    if used[bi_idx] {
                        continue;
                    }
                    let Ok(term_p) =
                        Poly::var(am).mul(&Poly::var(bm).pow(p - 1, limits).ok()?, limits)
                    else {
                        continue;
                    };
                    if let Some((tm, _)) = term_p.terms().iter().next()
                        && rem.terms().get(tm) == Some(&BigRational::one())
                    {
                        found_b = Some(bi_idx);
                        break;
                    }
                }
                if let Some(bi) = found_b {
                    used[bi] = true;
                    perm.push(bi);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                matched = Some((i, j, perm));
                break 'outer;
            }
        }
    }
    let (ci, cj, perm) = matched?;
    let (ref a0, ref a_vec, ref a_cone_p, a_idx) = cones[ci];
    let (ref b0, ref b_vec, ref b_cone_p, b_idx) = cones[cj];
    let k = a_vec.len();

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let a_cone_step = builder.push_step(L0Rule::Assume(a_idx));
    let b_cone_step = builder.push_step(L0Rule::Assume(b_idx));
    let a0_nn = builder.prove_nonneg(&Expr::Var(a0.clone()))?;
    let b0_nn = builder.prove_nonneg(&Expr::Var(b0.clone()))?;

    // Lift `u0 = root(a_cone_p, p) >= 0` (`u0^p - a_cone_p = 0`) and `v0 = root(b_cone_p, p) >= 0`.
    let u0_var = "__popu0".to_string();
    let v0_var = "__popv0".to_string();
    let u_lidx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: u0_var.clone(),
        radicand: a_cone_p.to_expr(),
        nonneg_step: a_cone_step,
        degree: p,
    });
    let v_lidx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: v0_var.clone(),
        radicand: b_cone_p.to_expr(),
        nonneg_step: b_cone_step,
        degree: p,
    });
    let u0_nn = builder.push_step(L0Rule::RadicalNonNeg(u_lidx));
    let u0_eq = builder.push_step(L0Rule::RadicalEq(u_lidx));
    let v0_nn = builder.push_step(L0Rule::RadicalNonNeg(v_lidx));
    let v0_eq = builder.push_step(L0Rule::RadicalEq(v_lidx));

    // Build extended vectors `A = [u0, a1..ak]`, `B = [v0, b_{perm[0]}..b_{perm[k-1]}]`.
    let n = k + 1;
    let mut a_exprs = Vec::with_capacity(n);
    let mut b_exprs = Vec::with_capacity(n);
    let mut a_nns = Vec::with_capacity(n);
    let mut b_nns = Vec::with_capacity(n);
    a_exprs.push(Expr::Var(u0_var.clone()));
    b_exprs.push(Expr::Var(v0_var.clone()));
    a_nns.push(u0_nn);
    b_nns.push(v0_nn);
    for m in 0..k {
        let ae = Expr::Var(a_vec[m].clone());
        let be = Expr::Var(b_vec[perm[m]].clone());
        a_nns.push(builder.prove_nonneg(&ae)?);
        b_nns.push(builder.prove_nonneg(&be)?);
        a_exprs.push(ae);
        b_exprs.push(be);
    }

    // Emit zero-division Hölder `H = (sum A_i^p)*(sum B_i^p)^(p-1) - (sum A_i*B_i^(p-1))^p >= 0`!
    let holder_sum = match p {
        3 => {
            let half = builder.push_step(L0Rule::ConstPos(BigRational::new(1.into(), 2.into())));
            let mut terms = Vec::new();
            for i in 0..n {
                for j in i..n {
                    for l in j..n {
                        if i == j && j == l {
                            continue;
                        }
                        let weight_num: i64 = if i < j && j < l { 2 } else { 1 };
                        let u_e = prod_exprs(&[
                            a_exprs[i].clone(),
                            b_exprs[j].clone(),
                            b_exprs[l].clone(),
                        ])?;
                        let v_e = prod_exprs(&[
                            a_exprs[j].clone(),
                            b_exprs[l].clone(),
                            b_exprs[i].clone(),
                        ])?;
                        let w_e = prod_exprs(&[
                            a_exprs[l].clone(),
                            b_exprs[i].clone(),
                            b_exprs[j].clone(),
                        ])?;
                        let u_nn =
                            prod_steps(&mut builder, &[a_nns[i], b_nns[j], b_nns[l]], false)?;
                        let v_nn =
                            prod_steps(&mut builder, &[a_nns[j], b_nns[l], b_nns[i]], false)?;
                        let w_nn =
                            prod_steps(&mut builder, &[a_nns[l], b_nns[i], b_nns[j]], false)?;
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
                    for l in j..n {
                        for m in l..n {
                            if i == j && j == l && l == m {
                                continue;
                            }
                            let mut counts = BTreeMap::new();
                            for idx in [i, j, l, m] {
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
                                b_exprs[l].clone(),
                                b_exprs[m].clone(),
                            ])?;
                            let u2 = prod_exprs(&[
                                a_exprs[j].clone(),
                                b_exprs[l].clone(),
                                b_exprs[m].clone(),
                                b_exprs[i].clone(),
                            ])?;
                            let u3 = prod_exprs(&[
                                a_exprs[l].clone(),
                                b_exprs[m].clone(),
                                b_exprs[i].clone(),
                                b_exprs[j].clone(),
                            ])?;
                            let u4 = prod_exprs(&[
                                a_exprs[m].clone(),
                                b_exprs[i].clone(),
                                b_exprs[j].clone(),
                                b_exprs[l].clone(),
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

    // Bridge `(u0^p + sum a_i^p)*(v0^p + sum b_i^p)^(p-1)` to `a0^p * (b0^p)^(p-1) = (a0*b0^(p-1))^p`
    // modulo `E_u = u0^p - a_cone_p` and `E_v = v0^p - b_cone_p`!
    // Notice `sum A_i^p = a0^p + E_u` and `sum B_i^p = b0^p + E_v`!
    // So `(a0^p + E_u)*(b0^p + E_v)^(p-1) - a0^p * (b0^p)^(p-1)`
    // `= E_u * (b0^p + E_v)^(p-1) + a0^p * ((b0^p + E_v)^(p-1) - (b0^p)^(p-1))`!
    let a0_p = Poly::var(a0).pow(p, limits).ok()?;
    let b0_p = Poly::var(b0).pow(p, limits).ok()?;
    let sum_ap = Poly::var(&u0_var)
        .pow(p, limits)
        .ok()?
        .add(&a0_p.sub(a_cone_p, limits).ok()?, limits)
        .ok()?;
    let sum_bp = Poly::var(&v0_var)
        .pow(p, limits)
        .ok()?
        .add(&b0_p.sub(b_cone_p, limits).ok()?, limits)
        .ok()?;
    let _ = sum_ap;
    // Target is `(a0*b0^(p-1))^p - W^p`, Base is `(a0^p + E_u)*(sum_bp)^(p-1) - W^p`,
    // so `target - base = -E_u * sum_bp^(p-1) - a0^p * (sum_bp^(p-1) - b0_p^(p-1))`!
    let h_u1 = sum_bp.pow(p - 1, limits).ok()?.neg();
    let mut sum_bp_telesc = Poly::zero();
    for j in 0..(p - 1) {
        let t1 = sum_bp.pow(p - 2 - j, limits).ok()?;
        let t2 = b0_p.pow(j, limits).ok()?;
        sum_bp_telesc = sum_bp_telesc.add(&t1.mul(&t2, limits).ok()?, limits).ok()?;
    }
    let h_v1 = a0_p.mul(&sum_bp_telesc, limits).ok()?.neg();

    let lhs_ab = Poly::var(a0)
        .mul(&Poly::var(b0).pow(p - 1, limits).ok()?, limits)
        .ok()?;
    let mut w_poly = Poly::zero();
    let mut w_terms_nn = Vec::with_capacity(n);
    for i in 0..n {
        let bi_pm1 = Poly::from_expr(&b_exprs[i], limits)
            .ok()?
            .pow(p - 1, limits)
            .ok()?;
        let ai_p = Poly::from_expr(&a_exprs[i], limits).ok()?;
        w_poly = w_poly.add(&ai_p.mul(&bi_pm1, limits).ok()?, limits).ok()?;
        let mut t_nn = a_nns[i];
        for _ in 0..(p - 1) {
            t_nn = builder.push_step(L0Rule::MulNonNeg(t_nn, b_nns[i]));
        }
        w_terms_nn.push(t_nn);
    }
    let w_nn = sum_steps(&mut builder, &w_terms_nn)?;
    let mut lhs_ab_nn = a0_nn;
    for _ in 0..(p - 1) {
        lhs_ab_nn = builder.push_step(L0Rule::MulNonNeg(lhs_ab_nn, b0_nn));
    }

    let pow_diff_target = lhs_ab
        .pow(p, limits)
        .ok()?
        .sub(&w_poly.pow(p, limits).ok()?, limits)
        .ok()?;
    let pow_diff_s = builder.push_step(L0Rule::PolyIdentity {
        target: pow_diff_target.to_expr(),
        base: Some(holder_sum),
        ideal_terms: vec![(h_u1.to_expr(), u0_eq), (h_v1.to_expr(), v0_eq)],
    });

    // Extract `lhs_ab - W >= 0` via `NonNegSquareDiff`:
    // `p = 3`: 1 cube-diff step; `p = 4`: 2 square-diff steps!
    let linear_diff_s = if p == 3 {
        builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_ab_nn,
            rhs_nonneg: w_nn,
            sq_diff: pow_diff_s,
        })
    } else {
        let lhs2_nn = builder.push_step(L0Rule::MulNonNeg(lhs_ab_nn, lhs_ab_nn));
        let w2_nn = builder.push_step(L0Rule::MulNonNeg(w_nn, w_nn));
        let sq2_s = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs2_nn,
            rhs_nonneg: w2_nn,
            sq_diff: pow_diff_s,
        });
        builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_ab_nn,
            rhs_nonneg: w_nn,
            sq_diff: sq2_s,
        })
    };

    // Now `ge_inner - u0*v0^(p-1) = lhs_ab - W >= 0`, and `ge_inner = (lhs_ab - W) + u0*v0^(p-1) >= 0`!
    let u0v_nn = w_terms_nn[0];
    let ge_inner_nn = builder.push_step(L0Rule::AddNonNeg(linear_diff_s, u0v_nn));
    let u0v_poly = Poly::var(&u0_var)
        .mul(&Poly::var(&v0_var).pow(p - 1, limits).ok()?, limits)
        .ok()?;
    let ge_minus_u0v = ge_inner_poly.sub(&u0v_poly, limits).ok()?;
    let diff_aligned = builder.push_step(L0Rule::PolyIdentity {
        target: ge_minus_u0v.to_expr(),
        base: Some(linear_diff_s),
        ideal_terms: vec![],
    });
    let ge_aligned = builder.push_step(L0Rule::PolyIdentity {
        target: ge_inner_poly.to_expr(),
        base: Some(ge_inner_nn),
        ideal_terms: vec![],
    });
    let raised_s = emit_pow_diff_nonneg(&mut builder, ge_aligned, u0v_nn, diff_aligned, p)?;

    // Bridge `u0^p * (v0^p)^(p-1)` to `a_cone_p * b_cone_p^(p-1)` modulo `E_u = u0^p - a_cone_p`, `E_v = v0^p - b_cone_p`!
    // `target - base = u0^p*(v0^p)^(p-1) - a_cone_p*b_cone_p^(p-1)`
    // `= E_u * (v0^p)^(p-1) + a_cone_p * ((v0^p)^(p-1) - b_cone_p^(p-1))`!
    let v0_p = Poly::var(&v0_var).pow(p, limits).ok()?;
    let h_u2 = v0_p.pow(p - 1, limits).ok()?;
    let mut v0_telesc = Poly::zero();
    for j in 0..(p - 1) {
        let t1 = v0_p.pow(p - 2 - j, limits).ok()?;
        let t2 = b_cone_p.pow(j, limits).ok()?;
        v0_telesc = v0_telesc.add(&t1.mul(&t2, limits).ok()?, limits).ok()?;
    }
    let h_v2 = a_cone_p.mul(&v0_telesc, limits).ok()?;
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: orig_diff.to_expr(),
        base: Some(raised_s),
        ideal_terms: vec![(h_u2.to_expr(), u0_eq), (h_v2.to_expr(), v0_eq)],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 proof for Stengle 1974 family (`deg = 4k + 2 <= 22`):
///   `x^(2k+1)*z^(2k+1) + (y^2*z^(2k-1) - x^(2k+1) - x*z^(2k))^2 >= 0`
/// via `CaseSplit` on `x * z` (`x*z >= 0` trivial; on `-x*z >= 0`, exact Young identity on
/// `(2k-1)*x^(4k) + (2k+1)*z^(4k) + 4k*x^(2k-1)*z^(2k+1) = (x+z)^2 * Q_{4k, 2k-1}(x, -z) >= 0`).
fn prove_stengle_case_young_l0(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !problem.assumptions.is_empty()
        || problem.variables.len() != 3
        || !ge_side.denominators().is_empty()
        || !le_side.denominators().is_empty()
    {
        return None;
    }
    let target = Poly::from_expr(ge_side, limits)
        .ok()?
        .sub(&Poly::from_expr(le_side, limits).ok()?, limits)
        .ok()?;
    let deg = target.degree();
    if target.is_homogeneous() != Some(deg) || deg < 6 || (deg - 2) % 4 != 0 || deg > 22 {
        return None;
    }
    let k = (deg - 2) / 4;
    // Identify `(x, y, z)` among the 3 variables by checking the exact Stengle polynomial.
    let vs = &problem.variables;
    let perms = [
        (0, 1, 2),
        (0, 2, 1),
        (1, 0, 2),
        (1, 2, 0),
        (2, 0, 1),
        (2, 1, 0),
    ];
    let mut matched: Option<(String, String, String, Expr)> = None;
    for (ix, iy, iz) in perms {
        let (x, y, z) = (&vs[ix], &vs[iy], &vs[iz]);
        let xe = Expr::Var(x.clone());
        let ye = Expr::Var(y.clone());
        let ze = Expr::Var(z.clone());
        let sq_base = Expr::mk_sub(
            Expr::mk_sub(
                Expr::mk_mul(
                    Expr::mk_pow(ye.clone(), Expr::int(2)),
                    Expr::mk_pow(ze.clone(), Expr::int((2 * k - 1) as i64)),
                ),
                Expr::mk_pow(xe.clone(), Expr::int((2 * k + 1) as i64)),
            ),
            Expr::mk_mul(
                xe.clone(),
                Expr::mk_pow(ze.clone(), Expr::int((2 * k) as i64)),
            ),
        );
        let cand_e = Expr::mk_add(
            Expr::mk_mul(
                Expr::mk_pow(xe.clone(), Expr::int((2 * k + 1) as i64)),
                Expr::mk_pow(ze.clone(), Expr::int((2 * k + 1) as i64)),
            ),
            Expr::mk_pow(sq_base.clone(), Expr::int(2)),
        );
        if let Ok(cp) = Poly::from_expr(&cand_e, limits)
            && cp == target
        {
            matched = Some((x.clone(), y.clone(), z.clone(), sq_base));
            break;
        }
    }
    let (x, y, z, sq_base) = matched?;
    let xe = Expr::Var(x);
    let ye = Expr::Var(y);
    let ze = Expr::Var(z);
    let split_e = Expr::mk_mul(xe.clone(), ze.clone());

    // Branch 1 (`x * z >= 0`): `(x*z)^(2k+1) + sq_base^2 >= 0`!
    let pos_branch = {
        let mut bp = CertBuilder::new(limits);
        let xz_nn = bp.push_step(L0Rule::Assume(0));
        let mut pow_s = xz_nn;
        for _ in 1..(2 * k + 1) {
            pow_s = bp.push_step(L0Rule::MulNonNeg(pow_s, xz_nn));
        }
        let sq_s = bp.push_step(L0Rule::SquareNonNeg(sq_base.clone()));
        let sum_s = bp.push_step(L0Rule::AddNonNeg(pow_s, sq_s));
        let concl = bp.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(sum_s),
            ideal_terms: vec![],
        });
        bp.finish(concl)
    };

    // Branch 2 (`-x * z >= 0`):
    // `4k * target = 4k*(y^2*z^(2k-1))^2 + 8k*y^2*(-x*z)*z^(2k-2)*(x^(2k)+z^(2k))`
    // `            + 8k*x^(2k+2)*z^(2k) + (2k+1)*x^(4k+2) + (2k-1)*x^2*z^(4k)`
    // `            + x^2*(x + z)^2 * Q_{4k, 2k-1}(x, -z) >= 0`!
    let neg_branch = {
        let mut bn = CertBuilder::new(limits);
        let neg_xz = bn.push_step(L0Rule::Assume(0));
        let p = 4 * k;
        let q = 2 * k - 1;
        let r = 2 * k + 1;
        let c_4k = bn.push_step(L0Rule::ConstPos(BigRational::from_integer(p.into())));
        let c_8k = bn.push_step(L0Rule::ConstPos(BigRational::from_integer((8 * k).into())));
        let c_r = bn.push_step(L0Rule::ConstPos(BigRational::from_integer(r.into())));
        let c_q = bn.push_step(L0Rule::ConstPos(BigRational::from_integer(q.into())));

        let t_y4 = {
            let base = Expr::mk_mul(
                Expr::mk_pow(ye.clone(), Expr::int(2)),
                Expr::mk_pow(ze.clone(), Expr::int((2 * k - 1) as i64)),
            );
            let sq = bn.push_step(L0Rule::SquareNonNeg(base));
            bn.push_step(L0Rule::MulNonNeg(c_4k, sq))
        };
        let t_cross = {
            let yz_sq = bn.push_step(L0Rule::SquareNonNeg(if k == 1 {
                ye.clone()
            } else {
                Expr::mk_mul(
                    ye.clone(),
                    Expr::mk_pow(ze.clone(), Expr::int((k - 1) as i64)),
                )
            }));
            let x2k = bn.push_step(L0Rule::SquareNonNeg(Expr::mk_pow(
                xe.clone(),
                Expr::int(k as i64),
            )));
            let z2k = bn.push_step(L0Rule::SquareNonNeg(Expr::mk_pow(
                ze.clone(),
                Expr::int(k as i64),
            )));
            let sum_xz = bn.push_step(L0Rule::AddNonNeg(x2k, z2k));
            let p1 = bn.push_step(L0Rule::MulNonNeg(yz_sq, neg_xz));
            let p2 = bn.push_step(L0Rule::MulNonNeg(p1, sum_xz));
            bn.push_step(L0Rule::MulNonNeg(c_8k, p2))
        };
        let t_mid = {
            let sq = bn.push_step(L0Rule::SquareNonNeg(Expr::mk_mul(
                Expr::mk_pow(xe.clone(), Expr::int((k + 1) as i64)),
                Expr::mk_pow(ze.clone(), Expr::int(k as i64)),
            )));
            bn.push_step(L0Rule::MulNonNeg(c_8k, sq))
        };
        let t_xtop = {
            let sq = bn.push_step(L0Rule::SquareNonNeg(Expr::mk_pow(
                xe.clone(),
                Expr::int((2 * k + 1) as i64),
            )));
            bn.push_step(L0Rule::MulNonNeg(c_r, sq))
        };
        let t_ztop = {
            let sq = bn.push_step(L0Rule::SquareNonNeg(Expr::mk_mul(
                xe.clone(),
                Expr::mk_pow(ze.clone(), Expr::int((2 * k) as i64)),
            )));
            bn.push_step(L0Rule::MulNonNeg(c_q, sq))
        };

        // `x^2 * (x + z)^2 * Q_{4k, 2k-1}(x, -z)`
        let x_xz_sq = bn.push_step(L0Rule::SquareNonNeg(Expr::mk_mul(
            xe.clone(),
            Expr::mk_add(xe.clone(), ze.clone()),
        )));
        let max_j = (p - 2) as usize;
        let mut q_terms = Vec::with_capacity(max_j + 1);
        for j in 0..=max_j {
            let ju = j as u32;
            let coeff = if ju < r {
                (q as i64) * ((ju + 1) as i64)
            } else {
                (r as i64) * ((p - 1 - ju) as i64)
            };
            let cc = bn.push_step(L0Rule::ConstPos(BigRational::from_integer(coeff.into())));
            let a_exp = (max_j - j) as u32;
            let b_exp = ju;
            // `x^a_exp * (-z)^b_exp` where `a_exp + b_exp = 4k - 2` is even!
            let mon_s = if a_exp.is_multiple_of(2) {
                let ha = a_exp / 2;
                let hb = b_exp / 2;
                let root_e = match (ha, hb) {
                    (0, 0) => Expr::int(1),
                    (a, 0) => Expr::mk_pow(xe.clone(), Expr::int(a as i64)),
                    (0, b) => Expr::mk_pow(ze.clone(), Expr::int(b as i64)),
                    (a, b) => Expr::mk_mul(
                        Expr::mk_pow(xe.clone(), Expr::int(a as i64)),
                        Expr::mk_pow(ze.clone(), Expr::int(b as i64)),
                    ),
                };
                let sq = bn.push_step(L0Rule::SquareNonNeg(root_e));
                bn.push_step(L0Rule::MulNonNeg(cc, sq))
            } else {
                // Both `a_exp, b_exp` odd: `(-x*z) * (x^((a-1)/2) * z^((b-1)/2))^2 >= 0`!
                let ha = (a_exp - 1) / 2;
                let hb = (b_exp - 1) / 2;
                let root_e = match (ha, hb) {
                    (0, 0) => Expr::int(1),
                    (a, 0) => Expr::mk_pow(xe.clone(), Expr::int(a as i64)),
                    (0, b) => Expr::mk_pow(ze.clone(), Expr::int(b as i64)),
                    (a, b) => Expr::mk_mul(
                        Expr::mk_pow(xe.clone(), Expr::int(a as i64)),
                        Expr::mk_pow(ze.clone(), Expr::int(b as i64)),
                    ),
                };
                let sq = bn.push_step(L0Rule::SquareNonNeg(root_e));
                let p1 = bn.push_step(L0Rule::MulNonNeg(neg_xz, sq));
                bn.push_step(L0Rule::MulNonNeg(cc, p1))
            };
            q_terms.push(mon_s);
        }
        let q_sum = sum_steps(&mut bn, &q_terms)?;
        let t_young = bn.push_step(L0Rule::MulNonNeg(x_xz_sq, q_sum));
        let all_sum = sum_steps(&mut bn, &[t_y4, t_cross, t_mid, t_xtop, t_ztop, t_young])?;
        let scaled_target = target.scale(&BigRational::from_integer(p.into()));
        let aligned = bn.push_step(L0Rule::PolyIdentity {
            target: scaled_target.to_expr(),
            base: Some(all_sum),
            ideal_terms: vec![],
        });
        let concl = bn.push_step(L0Rule::DivPosFactor {
            product_step: aligned,
            pos_factor_step: c_4k,
            quotient: target.to_expr(),
        });
        bn.finish(concl)
    };

    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(verify::CaseSplitCert {
            split_expr: split_e,
            nonneg_branch: Box::new(pos_branch),
            nonpos_branch: Box::new(neg_branch),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    };
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

fn binom_usize(n: usize, k: usize) -> usize {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut r = 1usize;
    for i in 0..k {
        r = r * (n - i) / (i + 1);
    }
    r
}

fn norm_elem_sym_poly(vars: &[String], k: usize, limits: PolyLimits) -> Option<Poly> {
    let n = vars.len();
    if k == 0 {
        return Some(Poly::one());
    }
    if k > n {
        return Some(Poly::zero());
    }
    let mut acc = Poly::zero();
    let mut comb: Vec<usize> = (0..k).collect();
    loop {
        let mut prod = Poly::one();
        for &idx in &comb {
            prod = prod.mul(&Poly::var(&vars[idx]), limits).ok()?;
        }
        acc = acc.add(&prod, limits).ok()?;
        let mut advanced = false;
        for pos in (0..k).rev() {
            if comb[pos] < n - k + pos {
                comb[pos] += 1;
                for j in (pos + 1)..k {
                    comb[j] = comb[j - 1] + 1;
                }
                advanced = true;
                break;
            }
        }
        if !advanced {
            let c = BigRational::new(BigInt::from(1), BigInt::from(binom_usize(n, k)));
            return Some(acc.scale(&c));
        }
    }
}

fn emit_norm_elem_sym_nonneg(
    builder: &mut CertBuilder,
    vars: &[String],
    var_nn: &[usize],
    k: usize,
) -> Option<usize> {
    let n = vars.len();
    if k == 0 {
        return Some(builder.push_step(L0Rule::ConstPos(BigRational::one())));
    }
    if k > n {
        return None;
    }
    let mut terms = Vec::new();
    let mut comb: Vec<usize> = (0..k).collect();
    loop {
        let mut cur = var_nn[comb[0]];
        for &idx in &comb[1..] {
            cur = builder.push_step(L0Rule::MulNonNeg(cur, var_nn[idx]));
        }
        terms.push(cur);
        let mut advanced = false;
        for pos in (0..k).rev() {
            if comb[pos] < n - k + pos {
                comb[pos] += 1;
                for j in (pos + 1)..k {
                    comb[j] = comb[j - 1] + 1;
                }
                advanced = true;
                break;
            }
        }
        if !advanced {
            let sum_s = sum_steps(builder, &terms)?;
            let scale = builder.push_step(L0Rule::ConstPos(BigRational::new(
                BigInt::from(1),
                BigInt::from(binom_usize(n, k)),
            )));
            return Some(builder.push_step(L0Rule::MulNonNeg(scale, sum_s)));
        }
    }
}

fn emit_maclaurin_gap2_l0(
    builder: &mut CertBuilder,
    vars: &[String],
    var_nn: &[usize],
    j: usize,
    limits: PolyLimits,
) -> Option<usize> {
    let m = vars.len();
    let target = norm_elem_sym_poly(vars, j - 1, limits)?
        .mul(&norm_elem_sym_poly(vars, j, limits)?, limits)
        .ok()?
        .sub(
            &norm_elem_sym_poly(vars, j - 2, limits)?
                .mul(&norm_elem_sym_poly(vars, j + 1, limits)?, limits)
                .ok()?,
            limits,
        )
        .ok()?;
    let mut terms = Vec::new();
    if j == 2 && m >= 3 {
        let c = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(2),
            BigInt::from(m * m * (m - 1) * (m - 2)),
        )));
        for p in 0..m {
            for q in (p + 1)..m {
                let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::Var(vars[p].clone()),
                    Expr::Var(vars[q].clone()),
                )));
                let others: Vec<usize> = (0..m)
                    .filter(|&r| r != p && r != q)
                    .map(|r| var_nn[r])
                    .collect();
                let o_sum = sum_steps(builder, &others)?;
                let prod = builder.push_step(L0Rule::MulNonNeg(sq, o_sum));
                terms.push(builder.push_step(L0Rule::MulNonNeg(c, prod)));
            }
        }
    } else if m == 4 && j == 3 {
        let c = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(48),
        )));
        for p in 0..4 {
            for q in (p + 1)..4 {
                let others: Vec<usize> = (0..4).filter(|&r| r != p && r != q).collect();
                let (r, s) = (others[0], others[1]);
                let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::Var(vars[p].clone()),
                    Expr::Var(vars[q].clone()),
                )));
                let rs = builder.push_step(L0Rule::MulNonNeg(var_nn[r], var_nn[s]));
                let r_plus_s = builder.push_step(L0Rule::AddNonNeg(var_nn[r], var_nn[s]));
                let w = builder.push_step(L0Rule::MulNonNeg(rs, r_plus_s));
                let prod = builder.push_step(L0Rule::MulNonNeg(sq, w));
                terms.push(builder.push_step(L0Rule::MulNonNeg(c, prod)));
            }
        }
    } else if m == 5 && j == 3 {
        let c1 = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(400),
        )));
        let c2 = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(200),
        )));
        for (p, vp) in vars.iter().enumerate() {
            let xp2 = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(vp.clone())));
            for (t, &vt_nn) in var_nn.iter().enumerate() {
                if t == p {
                    continue;
                }
                let w = builder.push_step(L0Rule::MulNonNeg(vt_nn, xp2));
                let rem: Vec<usize> = (0..5).filter(|&i| i != p && i != t).collect();
                for a in 0..rem.len() {
                    for b in (a + 1)..rem.len() {
                        let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                            Expr::Var(vars[rem[a]].clone()),
                            Expr::Var(vars[rem[b]].clone()),
                        )));
                        let prod = builder.push_step(L0Rule::MulNonNeg(w, sq));
                        terms.push(builder.push_step(L0Rule::MulNonNeg(c1, prod)));
                    }
                }
            }
        }
        for p in 0..5 {
            for q in (p + 1)..5 {
                let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::Var(vars[p].clone()),
                    Expr::Var(vars[q].clone()),
                )));
                let others: Vec<usize> = (0..5).filter(|&i| i != p && i != q).collect();
                let m1 = builder.push_step(L0Rule::MulNonNeg(var_nn[others[0]], var_nn[others[1]]));
                let m2 = builder.push_step(L0Rule::MulNonNeg(m1, var_nn[others[2]]));
                let prod = builder.push_step(L0Rule::MulNonNeg(sq, m2));
                terms.push(builder.push_step(L0Rule::MulNonNeg(c2, prod)));
            }
        }
    } else {
        return None;
    }
    let s = sum_steps(builder, &terms)?;
    Some(builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(s),
        ideal_terms: vec![],
    }))
}

fn emit_newton_l0(
    builder: &mut CertBuilder,
    vars: &[String],
    var_nn: &[usize],
    j: usize,
    limits: PolyLimits,
) -> Option<usize> {
    let m = vars.len();
    if j == 0 || j >= m || m > 6 {
        return None;
    }
    let target = norm_elem_sym_poly(vars, j, limits)?
        .pow(2, limits)
        .ok()?
        .sub(
            &norm_elem_sym_poly(vars, j - 1, limits)?
                .mul(&norm_elem_sym_poly(vars, j + 1, limits)?, limits)
                .ok()?,
            limits,
        )
        .ok()?;
    if j == 1 {
        let c = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(m * m * (m - 1)),
        )));
        let mut terms = Vec::new();
        for p in 0..m {
            for q in (p + 1)..m {
                let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                    Expr::Var(vars[p].clone()),
                    Expr::Var(vars[q].clone()),
                )));
                terms.push(builder.push_step(L0Rule::MulNonNeg(c, sq)));
            }
        }
        let s = sum_steps(builder, &terms)?;
        return Some(builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(s),
            ideal_terms: vec![],
        }));
    }
    if j == m - 1 {
        let c = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(m * m * (m - 1)),
        )));
        let mut terms = Vec::new();
        for p in 0..m {
            for q in (p + 1)..m {
                let mut prod_e = Expr::int(1);
                for (r, vr) in vars.iter().enumerate() {
                    if r != p && r != q {
                        prod_e = Expr::mk_mul(prod_e, Expr::Var(vr.clone()));
                    }
                }
                let root_e = Expr::mk_mul(
                    prod_e,
                    Expr::mk_sub(Expr::Var(vars[p].clone()), Expr::Var(vars[q].clone())),
                );
                let sq = builder.push_step(L0Rule::SquareNonNeg(root_e));
                terms.push(builder.push_step(L0Rule::MulNonNeg(c, sq)));
            }
        }
        let s = sum_steps(builder, &terms)?;
        return Some(builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(s),
            ideal_terms: vec![],
        }));
    }
    let sub_vars = &vars[..m - 1];
    let sub_nn = &var_nn[..m - 1];
    let xn_e = Expr::Var(vars[m - 1].clone());
    let xn_nn = var_nn[m - 1];
    let ej_p = norm_elem_sym_poly(sub_vars, j, limits)?;
    let ejm1_p = norm_elem_sym_poly(sub_vars, j - 1, limits)?;
    let sq_term = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
        ej_p.to_expr(),
        Expr::mk_mul(xn_e.clone(), ejm1_p.to_expr()),
    )));
    let d_j = emit_newton_l0(builder, sub_vars, sub_nn, j, limits)?;
    let d_jm1 = emit_newton_l0(builder, sub_vars, sub_nn, j - 1, limits)?;
    let gap2 = emit_maclaurin_gap2_l0(builder, sub_vars, sub_nn, j, limits)?;
    let mut parts = vec![sq_term];
    let c1 = (m - j) * (m - j) - 1;
    if c1 > 0 {
        let cs = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(c1.into())));
        parts.push(builder.push_step(L0Rule::MulNonNeg(cs, d_j)));
    }
    let c2 = j * j - 1;
    if c2 > 0 {
        let cs = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(c2.into())));
        let xn2 = builder.push_step(L0Rule::SquareNonNeg(xn_e));
        let t1 = builder.push_step(L0Rule::MulNonNeg(cs, d_jm1));
        parts.push(builder.push_step(L0Rule::MulNonNeg(t1, xn2)));
    }
    let c3 = (j - 1) * (m - j - 1);
    if c3 > 0 {
        let cs = builder.push_step(L0Rule::ConstPos(BigRational::from_integer(c3.into())));
        let t1 = builder.push_step(L0Rule::MulNonNeg(cs, gap2));
        parts.push(builder.push_step(L0Rule::MulNonNeg(t1, xn_nn)));
    }
    let sum_p = sum_steps(builder, &parts)?;
    let inv_m2 = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(m * m),
    )));
    let scaled = builder.push_step(L0Rule::MulNonNeg(inv_m2, sum_p));
    Some(builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(scaled),
        ideal_terms: vec![],
    }))
}

fn emit_elem_sym_drop_l0(
    builder: &mut CertBuilder,
    vars: &[String],
    var_nn: &[usize],
    j: usize,
    limits: PolyLimits,
) -> Option<usize> {
    let n = vars.len();
    let ej = norm_elem_sym_poly(vars, j, limits)?;
    let e1 = norm_elem_sym_poly(vars, 1, limits)?;
    let ejp1 = norm_elem_sym_poly(vars, j + 1, limits)?;
    let c_drop = BigRational::new(BigInt::from(n - j), BigInt::from(n));
    let target = ej
        .mul(&e1, limits)
        .ok()?
        .sub(&ejp1.scale(&c_drop), limits)
        .ok()?;
    let scale_c = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(n * binom_usize(n, j)),
    )));
    let mut terms = Vec::new();
    for (p, vp) in vars.iter().enumerate() {
        let xp2 = builder.push_step(L0Rule::SquareNonNeg(Expr::Var(vp.clone())));
        let others: Vec<usize> = (0..n).filter(|&i| i != p).collect();
        if j == 1 {
            terms.push(builder.push_step(L0Rule::MulNonNeg(scale_c, xp2)));
        } else {
            let r_sz = j - 1;
            let mut comb: Vec<usize> = (0..r_sz).collect();
            loop {
                let mut cur = xp2;
                for &ci in &comb {
                    cur = builder.push_step(L0Rule::MulNonNeg(cur, var_nn[others[ci]]));
                }
                terms.push(builder.push_step(L0Rule::MulNonNeg(scale_c, cur)));
                let mut advanced = false;
                for pos in (0..r_sz).rev() {
                    if comb[pos] < others.len() - r_sz + pos {
                        comb[pos] += 1;
                        for r in (pos + 1)..r_sz {
                            comb[r] = comb[r - 1] + 1;
                        }
                        advanced = true;
                        break;
                    }
                }
                if !advanced {
                    break;
                }
            }
        }
    }
    let s = sum_steps(builder, &terms)?;
    Some(builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(s),
        ideal_terms: vec![],
    }))
}

/// Emit `A - B >= 0` from `A^d - B^d >= 0` (`A >= 0, B >= 0`) where `d in {2, 3, 4}` via `NonNegSquareDiff`.
fn emit_root_diff_234(
    builder: &mut CertBuilder,
    a_nn: usize,
    b_nn: usize,
    pow_diff: usize,
    d: usize,
) -> Option<usize> {
    match d {
        1 => Some(pow_diff),
        2 | 3 => Some(builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: a_nn,
            rhs_nonneg: b_nn,
            sq_diff: pow_diff,
        })),
        4 => {
            let a2 = builder.push_step(L0Rule::MulNonNeg(a_nn, a_nn));
            let b2 = builder.push_step(L0Rule::MulNonNeg(b_nn, b_nn));
            let sq = builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: a2,
                rhs_nonneg: b2,
                sq_diff: pow_diff,
            });
            Some(builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: a_nn,
                rhs_nonneg: b_nn,
                sq_diff: sq,
            }))
        }
        _ => None,
    }
}

fn emit_pow_step(builder: &mut CertBuilder, base_nn: usize, exp: usize) -> usize {
    if exp == 0 {
        return builder.push_step(L0Rule::ConstPos(BigRational::one()));
    }
    let mut cur = base_nn;
    for _ in 1..exp {
        cur = builder.push_step(L0Rule::MulNonNeg(cur, base_nn));
    }
    cur
}

/// Pure-L0 Maclaurin inequality `E_k(x_1..x_n)^(k+1) >= E_{k+1}(x_1..x_n)^k` (`2 <= k <= 4`,
/// `k + 1 <= n <= 6`, `k*(k+1) <= max_degree`) via Rosset's exact Newton induction + `RadicalLift`
/// `t_j = E_j^(1/j)` + zero-division `CaseSplit(E_j^(j+1) - E_{j+1}^j)`.
fn prove_maclaurin_newton_l0(
    problem: &Problem,
    ge_side: &Expr,
    le_side: &Expr,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let n = problem.variables.len();
    if !(3..=6).contains(&n) {
        return None;
    }
    let (ge_base, p_exp) = extract_pow_u32(ge_side, limits)?;
    let (le_base, q_exp) = extract_pow_u32(le_side, limits)?;
    if p_exp != q_exp + 1 || !(2..=4).contains(&q_exp) {
        return None;
    }
    let k = q_exp as usize;
    if k + 1 > n || (k * (k + 1)) as u32 > limits.max_degree {
        return None;
    }
    let mut e_polys: Vec<Poly> = Vec::with_capacity(k + 2);
    for j in 0..=(k + 1) {
        e_polys.push(norm_elem_sym_poly(&problem.variables, j, limits)?);
    }
    let ge_poly = Poly::from_expr(&ge_base, limits).ok()?;
    let le_poly = Poly::from_expr(&le_base, limits).ok()?;
    if ge_poly != e_polys[k] || le_poly != e_polys[k + 1] {
        return None;
    }

    let mut check_b = CertBuilder::new(limits);
    check_b.seed_assumptions(problem);
    for v in &problem.variables {
        check_b.nonneg_steps.get(&Poly::var(v))?;
    }

    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw_diff = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw_diff,
        RelOp::Le => raw_diff.neg(),
        _ => return None,
    };
    let canon_diff = e_polys[k]
        .pow((k + 1) as u32, limits)
        .ok()?
        .sub(&e_polys[k + 1].pow(k as u32, limits).ok()?, limits)
        .ok()?;
    let goal_scale = {
        let (m0, c0) = canon_diff.terms().iter().next()?;
        let g0 = goal_target.terms().get(m0)?;
        let r = g0 / c0;
        if !r.is_positive() || canon_diff.scale(&r) != goal_target {
            return None;
        }
        r
    };

    // Precompute split polynomials `S_j = E_j^(j+1) - E_{j+1}^j` for `j = 2..=k`.
    let mut split_polys: Vec<Poly> = vec![Poly::zero(); k + 1];
    for j in 2..=k {
        split_polys[j] = e_polys[j]
            .pow((j + 1) as u32, limits)
            .ok()?
            .sub(&e_polys[j + 1].pow(j as u32, limits).ok()?, limits)
            .ok()?;
    }

    // Build leaf proof for a given branch pattern `nonneg_flags[j-2]`:
    // `true` means `S_j = E_j^(j+1) - E_{j+1}^j >= 0` is assumed at index `extra_start + (j-2)`;
    // `false` means `-S_j = E_{j+1}^j - E_j^(j+1) >= 0` is assumed at index `extra_start + (j-2)`,
    // in which case we prove `S_j >= 0` in pure L0 (zero division!) from `S_{j-1} >= 0` + Newton!
    let extra_start = problem.assumptions.len();
    let build_leaf = |branch_prob: &Problem, nonneg_flags: &[bool]| -> Option<ProofCert> {
        let mut b = CertBuilder::new(limits);
        b.seed_assumptions(branch_prob);
        if !b.guard_all_denominators(&problem.goal.lhs)
            || !b.guard_all_denominators(&problem.goal.rhs)
        {
            return None;
        }
        let mut var_nn = Vec::with_capacity(n);
        for v in &problem.variables {
            var_nn.push(*b.nonneg_steps.get(&Poly::var(v))?);
        }
        let e1_nn = emit_norm_elem_sym_nonneg(&mut b, &problem.variables, &var_nn, 1)?;
        let mut t_polys: Vec<Poly> = vec![Poly::one(), e_polys[1].clone()];
        let mut t_nn: Vec<usize> = vec![0, e1_nn];
        let mut t_eq: Vec<usize> = vec![0, 0];
        for (j, ej_p) in e_polys.iter().enumerate().take(k + 2).skip(2) {
            let ej_nn = emit_norm_elem_sym_nonneg(&mut b, &problem.variables, &var_nn, j)?;
            let tv = format!("__mac_t{j}");
            let lidx = b.radical_lifts.len();
            b.radical_lifts.push(RadicalLift {
                var: tv.clone(),
                radicand: ej_p.to_expr(),
                nonneg_step: ej_nn,
                degree: j as u32,
            });
            let r_nn = b.push_step(L0Rule::RadicalNonNeg(lidx));
            let r_eq = b.push_step(L0Rule::RadicalEq(lidx));
            t_polys.push(Poly::var(&tv));
            t_nn.push(r_nn);
            t_eq.push(r_eq);
        }

        // Helper: convert `E_a^b - E_b^a` <-> `t_a^(a*b) - t_b^(a*b)` modulo `t_a^a - E_a` and `t_b^b - E_b`!
        let ideal_for_pow = |idx: usize, power: usize, sign_pos: bool| -> Option<(Expr, usize)> {
            if idx <= 1 {
                return None;
            }
            let ti_i = t_polys[idx].pow(idx as u32, limits).ok()?;
            let mut q = Poly::zero();
            for m in 0..power {
                let term = ti_i
                    .pow((power - 1 - m) as u32, limits)
                    .ok()?
                    .mul(&e_polys[idx].pow(m as u32, limits).ok()?, limits)
                    .ok()?;
                q = q.add(&term, limits).ok()?;
            }
            if !sign_pos {
                q = q.neg();
            }
            Some((q.to_expr(), t_eq[idx]))
        };

        // `prev_sj` proves `E_{j-1}^j - E_j^(j-1) >= 0`. Start at `j = 2`: `E_1^2 - E_2 >= 0` (Newton `j=1`).
        let mut prev_sj = emit_newton_l0(&mut b, &problem.variables, &var_nn, 1, limits)?;
        for j in 2..=k {
            let assump_idx = extra_start + (j - 2);
            if nonneg_flags[j - 2] {
                prev_sj = b.push_step(L0Rule::Assume(assump_idx));
                continue;
            }
            // Negative branch: `Assume(assump_idx)` gives `E_{j+1}^j - E_j^(j+1) >= 0`.
            // 1. Convert `prev_sj` (`E_{j-1}^j - E_j^(j-1) >= 0`) to `t_{j-1}^(j*(j-1)) - t_j^(j*(j-1)) >= 0`,
            //    then extract `E_{j-1} - t_j^(j-1) = t_{j-1}^(j-1) - t_j^(j-1) >= 0` via `emit_root_diff_234(..., j)`.
            let prev_t_target = t_polys[j - 1]
                .pow((j * (j - 1)) as u32, limits)
                .ok()?
                .sub(&t_polys[j].pow((j * (j - 1)) as u32, limits).ok()?, limits)
                .ok()?;
            let mut prev_ideal = Vec::new();
            if let Some(it) = ideal_for_pow(j - 1, j, true) {
                prev_ideal.push(it);
            }
            if let Some(it) = ideal_for_pow(j, j - 1, false) {
                prev_ideal.push(it);
            }
            let prev_t_pow = b.push_step(L0Rule::PolyIdentity {
                target: prev_t_target.to_expr(),
                base: Some(prev_sj),
                ideal_terms: prev_ideal,
            });
            let tjm1_pow = emit_pow_step(&mut b, t_nn[j - 1], j - 1);
            let tj_pow_jm1 = emit_pow_step(&mut b, t_nn[j], j - 1);
            let prev_diff_jm1 = emit_root_diff_234(&mut b, tjm1_pow, tj_pow_jm1, prev_t_pow, j)?;

            // 2. Convert `Assume(assump_idx)` (`E_{j+1}^j - E_j^(j+1) >= 0`) to `t_{j+1}^(j*(j+1)) - t_j^(j*(j+1)) >= 0`,
            //    then extract `v = t_{j+1}^(j+1) - t_j^(j+1) >= 0` via `emit_root_diff_234(..., j)`.
            let rev_s = b.push_step(L0Rule::Assume(assump_idx));
            let rev_t_target = t_polys[j + 1]
                .pow((j * (j + 1)) as u32, limits)
                .ok()?
                .sub(&t_polys[j].pow((j * (j + 1)) as u32, limits).ok()?, limits)
                .ok()?;
            let mut rev_ideal = Vec::new();
            if let Some(it) = ideal_for_pow(j + 1, j, true) {
                rev_ideal.push(it);
            }
            if let Some(it) = ideal_for_pow(j, j + 1, false) {
                rev_ideal.push(it);
            }
            let rev_t_pow = b.push_step(L0Rule::PolyIdentity {
                target: rev_t_target.to_expr(),
                base: Some(rev_s),
                ideal_terms: rev_ideal,
            });
            let tj1_pow_jp1 = emit_pow_step(&mut b, t_nn[j + 1], j + 1);
            let tj_pow_jp1 = emit_pow_step(&mut b, t_nn[j], j + 1);
            let v_nn = emit_root_diff_234(&mut b, tj1_pow_jp1, tj_pow_jp1, rev_t_pow, j)?;

            // 3. Newton `E_j^2 - E_{j-1}*E_{j+1} >= 0` -> `t_j^(2j) - t_{j-1}^(j-1)*t_{j+1}^(j+1) >= 0`,
            //    add `(t_{j-1}^(j-1) - t_j^(j-1))*t_{j+1}^(j+1) >= 0` -> `t_j^(j-1)*(t_j^(j+1) - t_{j+1}^(j+1)) >= 0`.
            let nj = emit_newton_l0(&mut b, &problem.variables, &var_nn, j, limits)?;
            let mut newt_ideal = vec![(
                t_polys[j]
                    .pow(j as u32, limits)
                    .ok()?
                    .add(&e_polys[j], limits)
                    .ok()?
                    .to_expr(),
                t_eq[j],
            )];
            if j > 2 {
                newt_ideal.push((e_polys[j + 1].neg().to_expr(), t_eq[j - 1]));
                newt_ideal.push((
                    t_polys[j - 1]
                        .pow((j - 1) as u32, limits)
                        .ok()?
                        .neg()
                        .to_expr(),
                    t_eq[j + 1],
                ));
            } else {
                newt_ideal.push((e_polys[1].neg().to_expr(), t_eq[j + 1]));
            }
            let tj_2j_diff = t_polys[j]
                .pow((2 * j) as u32, limits)
                .ok()?
                .sub(
                    &t_polys[j - 1]
                        .pow((j - 1) as u32, limits)
                        .ok()?
                        .mul(&t_polys[j + 1].pow((j + 1) as u32, limits).ok()?, limits)
                        .ok()?,
                    limits,
                )
                .ok()?;
            let newt_t = b.push_step(L0Rule::PolyIdentity {
                target: tj_2j_diff.to_expr(),
                base: Some(nj),
                ideal_terms: newt_ideal,
            });
            let lift_s = b.push_step(L0Rule::MulNonNeg(prev_diff_jm1, tj1_pow_jp1));
            let core_neg_v = b.push_step(L0Rule::AddNonNeg(newt_t, lift_s));
            let tj_e1 = b.push_step(L0Rule::MulNonNeg(t_nn[j], e1_nn));
            let part_a = b.push_step(L0Rule::MulNonNeg(tj_e1, core_neg_v));

            // 4. `E_j*E_1 - c*E_{j+1} >= 0` -> `(t_j^j*E_1 - c*t_{j+1}^(j+1))*v >= 0`.
            let drop_e = emit_elem_sym_drop_l0(&mut b, &problem.variables, &var_nn, j, limits)?;
            let c_drop = BigRational::new(BigInt::from(n - j), BigInt::from(n));
            let drop_t_poly = t_polys[j]
                .pow(j as u32, limits)
                .ok()?
                .mul(&e_polys[1], limits)
                .ok()?
                .sub(
                    &t_polys[j + 1]
                        .pow((j + 1) as u32, limits)
                        .ok()?
                        .scale(&c_drop),
                    limits,
                )
                .ok()?;
            let drop_t = b.push_step(L0Rule::PolyIdentity {
                target: drop_t_poly.to_expr(),
                base: Some(drop_e),
                ideal_terms: vec![
                    (e_polys[1].to_expr(), t_eq[j]),
                    (Poly::constant(c_drop.clone()).neg().to_expr(), t_eq[j + 1]),
                ],
            });
            let part_b = b.push_step(L0Rule::MulNonNeg(drop_t, v_nn));
            let cancel_sum = b.push_step(L0Rule::AddNonNeg(part_a, part_b));
            let inv_c = b.push_step(L0Rule::ConstPos(c_drop.recip()));
            let neg_tj1_v = b.push_step(L0Rule::MulNonNeg(inv_c, cancel_sum));

            // 5. Add `t_j^(j+1) * v >= 0` -> `-v^2 >= 0` -> `NonNegSquareDiff(0, v)` -> `-v = t_j^(j+1) - t_{j+1}^(j+1) >= 0`!
            let tj_v = b.push_step(L0Rule::MulNonNeg(tj_pow_jp1, v_nn));
            let neg_v2_raw = b.push_step(L0Rule::AddNonNeg(neg_tj1_v, tj_v));
            let v_poly = t_polys[j + 1]
                .pow((j + 1) as u32, limits)
                .ok()?
                .sub(&t_polys[j].pow((j + 1) as u32, limits).ok()?, limits)
                .ok()?;
            let neg_v2 = b.push_step(L0Rule::PolyIdentity {
                target: v_poly.pow(2, limits).ok()?.neg().to_expr(),
                base: Some(neg_v2_raw),
                ideal_terms: vec![],
            });
            let zero_nn = b.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
            let neg_v = b.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: zero_nn,
                rhs_nonneg: v_nn,
                sq_diff: neg_v2,
            });

            // 6. Lift `-v = t_j^(j+1) - t_{j+1}^(j+1) >= 0` to `E_j^(j+1) - E_{j+1}^j >= 0`!
            let pos_t_pow = emit_pow_diff_nonneg(&mut b, tj_pow_jp1, tj1_pow_jp1, neg_v, j as u32)?;
            let mut back_ideal = Vec::new();
            if let Some(it) = ideal_for_pow(j, j + 1, false) {
                back_ideal.push(it);
            }
            if let Some(it) = ideal_for_pow(j + 1, j, true) {
                back_ideal.push(it);
            }
            prev_sj = b.push_step(L0Rule::PolyIdentity {
                target: split_polys[j].to_expr(),
                base: Some(pos_t_pow),
                ideal_terms: back_ideal,
            });
        }

        let concl = if goal_scale.is_one() {
            prev_sj
        } else {
            let sc = b.push_step(L0Rule::ConstPos(goal_scale.clone()));
            let mul_s = b.push_step(L0Rule::MulNonNeg(sc, prev_sj));
            b.push_step(L0Rule::PolyIdentity {
                target: goal_target.to_expr(),
                base: Some(mul_s),
                ideal_terms: vec![],
            })
        };
        Some(b.finish(concl))
    };

    fn build_tree(
        cur_prob: &Problem,
        j: usize,
        k: usize,
        flags: &mut Vec<bool>,
        split_polys: &[Poly],
        build_leaf: &dyn Fn(&Problem, &[bool]) -> Option<ProofCert>,
    ) -> Option<ProofCert> {
        if j > k {
            return build_leaf(cur_prob, flags);
        }
        let split_e = split_polys[j].to_expr();
        let mut p_pos = cur_prob.clone();
        p_pos.assumptions.push(Relation {
            lhs: split_e.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        flags.push(true);
        let b_pos = build_tree(&p_pos, j + 1, k, flags, split_polys, build_leaf)?;
        flags.pop();

        let mut p_neg = cur_prob.clone();
        p_neg.assumptions.push(Relation {
            lhs: Expr::mk_neg(split_e.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        flags.push(false);
        let b_neg = build_tree(&p_neg, j + 1, k, flags, split_polys, build_leaf)?;
        flags.pop();

        Some(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(verify::CaseSplitCert {
                split_expr: split_e,
                nonneg_branch: Box::new(b_pos),
                nonpos_branch: Box::new(b_neg),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        })
    }

    let mut flags = Vec::with_capacity(k);
    let cert = build_tree(problem, 2, k, &mut flags, &split_polys, &build_leaf)?;
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
