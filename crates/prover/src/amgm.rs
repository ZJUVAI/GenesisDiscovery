//! Pure-L0 Factorwise Weighted AM-GM Engine (`prove_via_factor_amgm`).
//!
//! Proves positive-orthant inequalities of the form
//!   `prod_{j=1}^m (A_j + B_j) >= C * M`  (or `<=` reversed, and strict `>` / `<`)
//! where each `A_j, B_j` is a positive monomial and `M` is a monomial, by finding exact
//! integer weights `(p_j, q_j)` with `p_j + q_j = L` (`L in 2..=8`) such that:
//!   `(A_j + B_j)^L >= (L^L / (p_j^{p_j} q_j^{q_j})) * A_j^{p_j} * B_j^{q_j}`
//! holds via the exact pure-L0 polynomial identity
//!   `(A_j + B_j)^L - K_j * A_j^{p_j} * B_j^{q_j} = (q_j * A_j - p_j * B_j)^2 * Q_pos(A_j, B_j)`
//! (every coefficient of `Q_pos` is strictly positive!).
//!
//! Runs in < 1 ms with zero SDP. Uses direct power multiplication when `m * L <= 20`, and a
//! low-degree pairwise `RadicalLift` binary tree when `m * L > 20` (staying well within `max_degree = 24`).

use egraph::CertBuilder;
use expr::{Expr, Monomial, Poly, PolyLimits, RelOp};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;
use verify::{L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

#[derive(Clone)]
struct BinomialFactor {
    c1: BigRational,
    m1: Monomial,
    c2: BigRational,
    m2: Monomial,
    poly: Poly,
}

/// Extract numerator and denominator factors from a rational expression (clearing simple binomial sums like `a + 1/b`).
fn extract_factors(e: &Expr, limits: PolyLimits, num: &mut Vec<Poly>, den: &mut Vec<Poly>) -> bool {
    match e {
        Expr::Mul(a, b) => {
            extract_factors(a, limits, num, den) && extract_factors(b, limits, num, den)
        }
        Expr::Div(a, b) => {
            extract_factors(a, limits, num, den) && extract_factors(b, limits, den, num)
        }
        Expr::Pow(base, exp) => {
            if let Ok(r) = exp.eval_rational(&BTreeMap::new())
                && r.denom().is_one()
                && let Ok(k) = i64::try_from(r.numer())
                && (1..=4).contains(&k)
            {
                for _ in 0..k {
                    if !extract_factors(base, limits, num, den) {
                        return false;
                    }
                }
                true
            } else {
                false
            }
        }
        _ => {
            let Ok((p, q)) = Poly::rational_from_expr(e, limits) else {
                return false;
            };
            if p.is_zero() || q.is_zero() {
                return false;
            }
            num.push(p);
            if q != Poly::one() {
                den.push(q);
            }
            true
        }
    }
}

fn pow_bigint(base: u64, exp: u32) -> BigInt {
    BigInt::from(base).pow(exp)
}

fn pow_bigrat(base: &BigRational, exp: u32) -> BigRational {
    let mut acc = BigRational::one();
    for _ in 0..exp {
        acc *= base;
    }
    acc
}

/// Compute the exact univariate quotient `Q(t)` of `(t + 1)^L - K * t^p` divided by `(q*t - p)^2`,
/// where `p + q = L` and `K = L^L / (p^p * q^q)`. Returns coefficients `c_0, ..., c_{L-2}` of `Q(t)`
/// (all strictly positive!).
fn binomial_amgm_quotient(l: u32, p: u32, q: u32) -> Option<Vec<BigRational>> {
    let deg = l as usize;
    // Build `P(t) = (t + 1)^L - K * t^p` as coefficient vector of length `deg + 1`.
    let mut poly = vec![BigRational::zero(); deg + 1];
    let mut binom = BigInt::one();
    for (k, slot) in poly.iter_mut().enumerate() {
        *slot = BigRational::from_integer(binom.clone());
        if k < deg {
            binom = binom * BigInt::from((deg - k) as u64) / BigInt::from((k + 1) as u64);
        }
    }
    let k_const = BigRational::new(
        pow_bigint(l as u64, l),
        pow_bigint(p as u64, p) * pow_bigint(q as u64, q),
    );
    poly[p as usize] -= k_const;

    // Divide `P(t)` twice by `(q * t - p)` using synthetic division from highest degree down.
    let q_r = BigRational::from_integer(BigInt::from(q));
    let p_r = BigRational::from_integer(BigInt::from(p));
    let mut cur = poly;
    for _ in 0..2 {
        let d = cur.len() - 1;
        let mut quot = vec![BigRational::zero(); d];
        let mut rem = cur;
        for i in (1..=d).rev() {
            let lead = &rem[i] / &q_r;
            quot[i - 1] = lead.clone();
            rem[i] = BigRational::zero();
            rem[i - 1] += &lead * &p_r;
        }
        if !rem[0].is_zero() {
            return None;
        }
        cur = quot;
    }
    if cur.iter().any(|c| !c.is_positive()) {
        return None;
    }
    Some(cur)
}

fn monomial_to_poly(m: &Monomial, c: &BigRational, limits: PolyLimits) -> Option<Poly> {
    let mut p = Poly::constant(c.clone());
    for (v, &e) in m.powers() {
        p = p.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
    }
    Some(p)
}

/// Entry point for Pure-L0 Factorwise Weighted AM-GM.
pub fn prove_via_factor_amgm(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    if problem.variables.is_empty() || problem.variables.len() > 6 {
        return None;
    }

    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    let (big_expr, small_expr) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le | RelOp::Lt => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut big_num = Vec::new();
    let mut big_den = Vec::new();
    let mut small_num = Vec::new();
    let mut small_den = Vec::new();
    if !extract_factors(big_expr, limits, &mut big_num, &mut big_den)
        || !extract_factors(small_expr, limits, &mut small_num, &mut small_den)
    {
        return None;
    }

    // Cleared inequality: `prod(big_num) * prod(small_den) >= prod(small_num) * prod(big_den)`.
    let mut lhs_factors = big_num;
    lhs_factors.extend(small_den);
    let mut rhs_factors = small_num;
    rhs_factors.extend(big_den);

    // Separate `lhs_factors` into positive binomials and single monomials; `rhs_factors` must be single monomials.
    let mut binomials: Vec<BinomialFactor> = Vec::new();
    let mut lhs_const = BigRational::one();
    let mut lhs_exp: BTreeMap<String, i64> = BTreeMap::new();
    for f in lhs_factors {
        if f.num_terms() == 1 {
            let (m, c) = f.terms().iter().next()?;
            if !c.is_positive() {
                return None;
            }
            lhs_const *= c;
            for (v, &e) in m.powers() {
                *lhs_exp.entry(v.clone()).or_insert(0) += e as i64;
            }
        } else if f.num_terms() == 2 {
            let mut it = f.terms().iter();
            let (m1, c1) = it.next()?;
            let (m2, c2) = it.next()?;
            if !c1.is_positive() || !c2.is_positive() {
                return None;
            }
            binomials.push(BinomialFactor {
                c1: c1.clone(),
                m1: m1.clone(),
                c2: c2.clone(),
                m2: m2.clone(),
                poly: f,
            });
        } else {
            return None;
        }
    }
    if !(2..=6).contains(&binomials.len()) {
        return None;
    }

    let mut rhs_const = BigRational::one();
    let mut rhs_exp: BTreeMap<String, i64> = BTreeMap::new();
    for f in rhs_factors {
        if f.num_terms() != 1 {
            return None;
        }
        let (m, c) = f.terms().iter().next()?;
        if !c.is_positive() {
            return None;
        }
        rhs_const *= c;
        for (v, &e) in m.powers() {
            *rhs_exp.entry(v.clone()).or_insert(0) += e as i64;
        }
    }

    // Target ratio: `prod_j (A_j + B_j) >= target_c * prod_v v^{target_exp[v]}`.
    let target_c = &rhs_const / &lhs_const;
    let mut vars: Vec<String> = problem.variables.clone();
    vars.sort();
    let target_exp: Vec<i64> = vars
        .iter()
        .map(|v| rhs_exp.get(v).copied().unwrap_or(0) - lhs_exp.get(v).copied().unwrap_or(0))
        .collect();

    // Precompute exponent vectors for each binomial's two terms.
    let m = binomials.len();
    let nv = vars.len();
    let e1: Vec<Vec<i64>> = binomials
        .iter()
        .map(|b| {
            vars.iter()
                .map(|v| b.m1.powers().get(v).copied().unwrap_or(0) as i64)
                .collect()
        })
        .collect();
    let e2: Vec<Vec<i64>> = binomials
        .iter()
        .map(|b| {
            vars.iter()
                .map(|v| b.m2.powers().get(v).copied().unwrap_or(0) as i64)
                .collect()
        })
        .collect();

    // Suffix max/min bounds for fast backtracking pruning.
    let mut found: Option<(u32, Vec<(u32, u32)>)> = None;
    'outer: for l in 2..=8u32 {
        let target_l: Vec<i64> = target_exp.iter().map(|&e| e * l as i64).collect();
        let target_c_l = pow_bigrat(&target_c, l);
        let mut suffix_min = vec![vec![0i64; nv]; m + 1];
        let mut suffix_max = vec![vec![0i64; nv]; m + 1];
        for j in (0..m).rev() {
            for vi in 0..nv {
                let lo = e1[j][vi].min(e2[j][vi]) * l as i64;
                let hi = e1[j][vi].max(e2[j][vi]) * l as i64;
                suffix_min[j][vi] = suffix_min[j + 1][vi] + lo;
                suffix_max[j][vi] = suffix_max[j + 1][vi] + hi;
            }
        }

        let mut cur_exp = vec![0i64; nv];
        let mut chosen = Vec::with_capacity(m);
        #[allow(clippy::too_many_arguments)]
        fn dfs(
            j: usize,
            m: usize,
            nv: usize,
            l: u32,
            e1: &[Vec<i64>],
            e2: &[Vec<i64>],
            suffix_min: &[Vec<i64>],
            suffix_max: &[Vec<i64>],
            target_l: &[i64],
            target_c_l: &BigRational,
            binomials: &[BinomialFactor],
            cur_exp: &mut [i64],
            cur_const: BigRational,
            is_strict: bool,
            chosen: &mut Vec<(u32, u32)>,
        ) -> bool {
            if j == m {
                if cur_exp != target_l {
                    return false;
                }
                return if is_strict {
                    cur_const > *target_c_l
                } else {
                    cur_const >= *target_c_l
                };
            }
            for p in 1..l {
                let q = l - p;
                let mut ok = true;
                for vi in 0..nv {
                    let nv_e = cur_exp[vi] + (p as i64) * e1[j][vi] + (q as i64) * e2[j][vi];
                    if nv_e + suffix_min[j + 1][vi] > target_l[vi]
                        || nv_e + suffix_max[j + 1][vi] < target_l[vi]
                    {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
                for vi in 0..nv {
                    cur_exp[vi] += (p as i64) * e1[j][vi] + (q as i64) * e2[j][vi];
                }
                let k_j = BigRational::new(
                    pow_bigint(l as u64, l),
                    pow_bigint(p as u64, p) * pow_bigint(q as u64, q),
                );
                let factor_c =
                    k_j * pow_bigrat(&binomials[j].c1, p) * pow_bigrat(&binomials[j].c2, q);
                chosen.push((p, q));
                if dfs(
                    j + 1,
                    m,
                    nv,
                    l,
                    e1,
                    e2,
                    suffix_min,
                    suffix_max,
                    target_l,
                    target_c_l,
                    binomials,
                    cur_exp,
                    &cur_const * &factor_c,
                    is_strict,
                    chosen,
                ) {
                    return true;
                }
                chosen.pop();
                for vi in 0..nv {
                    cur_exp[vi] -= (p as i64) * e1[j][vi] + (q as i64) * e2[j][vi];
                }
            }
            false
        }

        if dfs(
            0,
            m,
            nv,
            l,
            &e1,
            &e2,
            &suffix_min,
            &suffix_max,
            &target_l,
            &target_c_l,
            &binomials,
            &mut cur_exp,
            BigRational::one(),
            is_strict,
            &mut chosen,
        ) {
            found = Some((l, chosen));
            break 'outer;
        }
    }

    let (l, weights) = found?;

    // Assemble pure-L0 proof certificate!
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Prove every factor's binomial AM-GM: `(A_j + B_j)^L - K_j * A_j^{p_j} * B_j^{q_j} >= 0`.
    let mut factor_ineqs: Vec<(Poly, Poly, usize)> = Vec::with_capacity(m); // (A_j+B_j, K_j*A_j^p*B_j^q, step)
    for (b, &(p, q)) in binomials.iter().zip(weights.iter()) {
        let a_poly = monomial_to_poly(&b.m1, &b.c1, limits)?;
        let b_poly = monomial_to_poly(&b.m2, &b.c2, limits)?;
        let q_coeffs = binomial_amgm_quotient(l, p, q)?;
        // Evaluate `Q_pos(A, B) = sum_{k=0}^{L-2} q_coeffs[k] * A^k * B^{L-2-k}`.
        let mut q_poly = Poly::zero();
        for (k, coeff) in q_coeffs.iter().enumerate() {
            let term = a_poly
                .pow(k as u32, limits)
                .ok()?
                .mul(&b_poly.pow((l - 2) - k as u32, limits).ok()?, limits)
                .ok()?
                .scale(coeff);
            q_poly = q_poly.add(&term, limits).ok()?;
        }
        let q_pos = builder.prove_pos(&q_poly.to_expr())?;
        let diff = a_poly
            .scale(&BigRational::from_integer(BigInt::from(q)))
            .sub(
                &b_poly.scale(&BigRational::from_integer(BigInt::from(p))),
                limits,
            )
            .ok()?;
        let sq = builder.push_step(L0Rule::SquareNonNeg(diff.to_expr()));
        let prod = builder.push_step(L0Rule::MulNonNeg(sq, q_pos));

        let k_const = BigRational::new(
            pow_bigint(l as u64, l),
            pow_bigint(p as u64, p) * pow_bigint(q as u64, q),
        );
        let rhs_j = a_poly
            .pow(p, limits)
            .ok()?
            .mul(&b_poly.pow(q, limits).ok()?, limits)
            .ok()?
            .scale(&k_const);
        let lhs_j_l = b.poly.pow(l, limits).ok()?;
        let diff_j = lhs_j_l.sub(&rhs_j, limits).ok()?;
        let step_j = builder.push_step(L0Rule::PolyIdentity {
            target: diff_j.to_expr(),
            base: Some(prod),
            ideal_terms: vec![],
        });
        factor_ineqs.push((b.poly.clone(), rhs_j, step_j));
    }

    // Compute exact goal polynomials `X` and `Y` (`X - Y` is the cleared goal polynomial).
    let (nl, dl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let (x_poly, y_poly) = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => (nl.mul(&dr, limits).ok()?, nr.mul(&dl, limits).ok()?),
        RelOp::Le | RelOp::Lt => (nr.mul(&dl, limits).ok()?, nl.mul(&dr, limits).ok()?),
        _ => return None,
    };
    let target_diff = x_poly.sub(&y_poly, limits).ok()?;

    // Compute `lhs_monom_poly = lhs_const * prod v^{lhs_exp[v]}`.
    let mut lhs_monom = Poly::constant(lhs_const.clone());
    for (v, &e) in &lhs_exp {
        if e > 0 {
            lhs_monom = lhs_monom
                .mul(&Poly::var(v).pow(e as u32, limits).ok()?, limits)
                .ok()?;
        }
    }
    let lhs_monom_pos = builder.prove_pos(&lhs_monom.to_expr())?;

    // Check max degree of direct multiplication: `x_poly.degree() * l`.
    let concl = if x_poly.degree() * l <= limits.max_degree.min(20) {
        // Direct power path: prove `prod (A_j + B_j)^L >= prod rhs_j` via chaining `A >= B >= 0, C >= D >= 0 => AC >= BD`.
        let mut cur_lhs = factor_ineqs[0].0.pow(l, limits).ok()?;
        let mut cur_rhs = factor_ineqs[0].1.clone();
        let mut cur_diff_step = factor_ineqs[0].2;
        for (fj, rhs_j, step_j) in &factor_ineqs[1..] {
            let fj_l = fj.pow(l, limits).ok()?;
            let fj_l_pos = builder.prove_pos(&fj_l.to_expr())?;
            let cur_rhs_pos = builder.prove_pos(&cur_rhs.to_expr())?;
            // `cur_lhs * fj_l - cur_rhs * rhs_j = (cur_lhs - cur_rhs) * fj_l + cur_rhs * (fj_l - rhs_j)`.
            let t1 = builder.push_step(L0Rule::MulNonNeg(cur_diff_step, fj_l_pos));
            let t2 = builder.push_step(L0Rule::MulNonNeg(cur_rhs_pos, *step_j));
            let sum = builder.push_step(L0Rule::AddNonNeg(t1, t2));
            cur_lhs = cur_lhs.mul(&fj_l, limits).ok()?;
            cur_rhs = cur_rhs.mul(rhs_j, limits).ok()?;
            let new_diff = cur_lhs.sub(&cur_rhs, limits).ok()?;
            cur_diff_step = builder.push_step(L0Rule::PolyIdentity {
                target: new_diff.to_expr(),
                base: Some(sum),
                ideal_terms: vec![],
            });
        }

        // Scale by `lhs_monom^L > 0` and handle any strict slack `(cur_const - target_c_l) * M^L >= 0`.
        let mut lm_l_pos = lhs_monom_pos;
        for _ in 1..l {
            lm_l_pos = builder.push_step(L0Rule::MulPos(lm_l_pos, lhs_monom_pos));
        }
        let scaled_step = builder.push_step(L0Rule::MulNonNeg(cur_diff_step, lm_l_pos));
        let x_l = x_poly.pow(l, limits).ok()?;
        let y_l = y_poly.pow(l, limits).ok()?;
        let xl_m_yl = x_l.sub(&y_l, limits).ok()?;
        let lm_l = lhs_monom.pow(l, limits).ok()?;
        let cur_rhs_scaled = cur_rhs.mul(&lm_l, limits).ok()?;
        let slack = cur_rhs_scaled.sub(&y_l, limits).ok()?;
        let xl_yl_step = if slack.is_zero() {
            if is_strict {
                return None;
            }
            builder.push_step(L0Rule::PolyIdentity {
                target: xl_m_yl.to_expr(),
                base: Some(scaled_step),
                ideal_terms: vec![],
            })
        } else {
            let slack_step = if is_strict {
                builder.prove_pos(&slack.to_expr())?
            } else {
                builder.prove_nonneg(&slack.to_expr())?
            };
            let total = builder.push_step(L0Rule::AddNonNeg(scaled_step, slack_step));
            builder.push_step(L0Rule::PolyIdentity {
                target: xl_m_yl.to_expr(),
                base: Some(total),
                ideal_terms: vec![],
            })
        };

        // Divide out `sum_{k=0}^{L-1} X^k * Y^{L-1-k} > 0`!
        let geom_p = geom_sum_poly(&x_poly, &y_poly, l, limits)?;
        let geom_pos = prove_geom_sum_pos(&mut builder, &x_poly, &y_poly, l, &geom_p)?;
        let lifted = geom_p.mul(&target_diff, limits).ok()?;
        let pid = builder.push_step(L0Rule::PolyIdentity {
            target: lifted.to_expr(),
            base: Some(xl_yl_step),
            ideal_terms: vec![],
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: pid,
            pos_factor_step: geom_pos,
            quotient: target_diff.to_expr(),
        })
    } else {
        // Low-degree pairwise `RadicalLift` binary tree (handles `m = 4, L = 7` with max deg <= 21!).
        // 1. Lift `t_j = (rhs_j)^(1/L)` (`t_j^L - rhs_j = 0`) and prove `F_j >= t_j` for each `j`!
        let mut rad_nodes: Vec<(Poly, Poly, usize, usize)> = Vec::with_capacity(m); // (t_poly, rhs_j, t_pos, t_eq)
        let mut f_ge_t: Vec<(Poly, Poly, usize)> = Vec::with_capacity(m); // (F_j, t_j, F_j - t_j >= 0)
        for (j, (fj, rhs_j, step_j)) in factor_ineqs.iter().enumerate() {
            let rhs_pos = builder.prove_pos(&rhs_j.to_expr())?;
            let rv = format!("__amgm{j}");
            let lidx = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: rv.clone(),
                radicand: rhs_j.to_expr(),
                nonneg_step: rhs_pos,
                degree: l,
            });
            let r_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
            let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
            let r_poly = Poly::var(&rv);
            builder.pos_steps.insert(r_poly.clone(), r_pos);
            builder.nonneg_steps.insert(r_poly.clone(), r_pos);

            // `F_j^L - r^L = (F_j^L - rhs_j) - (r^L - rhs_j) >= 0`.
            let fl_m_rl = fj
                .pow(l, limits)
                .ok()?
                .sub(&r_poly.pow(l, limits).ok()?, limits)
                .ok()?;
            let fl_rl_step = builder.push_step(L0Rule::PolyIdentity {
                target: fl_m_rl.to_expr(),
                base: Some(*step_j),
                ideal_terms: vec![(Expr::int(-1), r_eq)],
            });
            let geom_p = geom_sum_poly(fj, &r_poly, l, limits)?;
            let geom_pos = prove_geom_sum_pos(&mut builder, fj, &r_poly, l, &geom_p)?;
            let fj_m_r = fj.sub(&r_poly, limits).ok()?;
            let pid = builder.push_step(L0Rule::PolyIdentity {
                target: geom_p.mul(&fj_m_r, limits).ok()?.to_expr(),
                base: Some(fl_rl_step),
                ideal_terms: vec![],
            });
            let ge_step = builder.push_step(L0Rule::DivPosFactor {
                product_step: pid,
                pos_factor_step: geom_pos,
                quotient: fj_m_r.to_expr(),
            });
            rad_nodes.push((r_poly.clone(), rhs_j.clone(), r_pos, r_eq));
            f_ge_t.push((fj.clone(), r_poly, ge_step));
        }

        // 2. Multiply `F_j >= t_j` (degree 1 each!) -> `prod F_j >= prod t_j`!
        let mut prod_f = f_ge_t[0].0.clone();
        let mut prod_t = f_ge_t[0].1.clone();
        let mut prod_ge_step = f_ge_t[0].2;
        for (fj, tj, step_j) in &f_ge_t[1..] {
            let fj_pos = builder.prove_pos(&fj.to_expr())?;
            let pt_pos = builder.prove_pos(&prod_t.to_expr())?;
            let t1 = builder.push_step(L0Rule::MulNonNeg(prod_ge_step, fj_pos));
            let t2 = builder.push_step(L0Rule::MulNonNeg(pt_pos, *step_j));
            let sum = builder.push_step(L0Rule::AddNonNeg(t1, t2));
            prod_f = prod_f.mul(fj, limits).ok()?;
            prod_t = prod_t.mul(tj, limits).ok()?;
            let diff = prod_f.sub(&prod_t, limits).ok()?;
            prod_ge_step = builder.push_step(L0Rule::PolyIdentity {
                target: diff.to_expr(),
                base: Some(sum),
                ideal_terms: vec![],
            });
        }

        // 3. Binary-tree reduce `rad_nodes` by pairing `(a, R_a)` and `(b, R_b)` -> `u = (R_a * R_b)^(1/L)`
        //    proving `a * b >= u` (via `(a*b)^L - u^L = (a^L - R_a)*b^L + R_a*(b^L - R_b) - (u^L - R_a*R_b) = 0`)
        //    until <= 2 nodes remain!
        let mut cur_nodes = rad_nodes;
        let mut tree_id = 0usize;
        // Maintain `prod_t >= prod(cur_nodes)`.
        let mut cur_prod_poly = prod_t.clone();
        let mut cur_prod_ge_step = prod_ge_step; // `prod_f - cur_prod_poly >= 0`
        while cur_nodes.len() > 2 {
            let mut next_nodes = Vec::new();
            let mut next_prod_poly = Poly::one();
            let mut pair_ge_steps: Vec<(Poly, Poly, usize)> = Vec::new(); // (old_pair, new_node, old_pair - new_node >= 0)
            let mut i = 0;
            while i + 1 < cur_nodes.len() {
                let (ref ta, ref ra, _, eq_a) = cur_nodes[i];
                let (ref tb, ref rb, _, eq_b) = cur_nodes[i + 1];
                let rab = ra.mul(rb, limits).ok()?;
                let rab_pos = builder.prove_pos(&rab.to_expr())?;
                let uv = format!("__amgmp{tree_id}");
                tree_id += 1;
                let lidx = builder.radical_lifts.len();
                builder.radical_lifts.push(RadicalLift {
                    var: uv.clone(),
                    radicand: rab.to_expr(),
                    nonneg_step: rab_pos,
                    degree: l,
                });
                let u_pos = builder.push_step(L0Rule::RadicalNonNeg(lidx));
                let u_eq = builder.push_step(L0Rule::RadicalEq(lidx));
                let u_poly = Poly::var(&uv);
                builder.pos_steps.insert(u_poly.clone(), u_pos);
                builder.nonneg_steps.insert(u_poly.clone(), u_pos);

                let ab = ta.mul(tb, limits).ok()?;
                let ab_l_m_u_l = ab
                    .pow(l, limits)
                    .ok()?
                    .sub(&u_poly.pow(l, limits).ok()?, limits)
                    .ok()?;
                let zero_s = builder.push_step(L0Rule::ConstZero);
                let ab_u_l_step = builder.push_step(L0Rule::PolyIdentity {
                    target: ab_l_m_u_l.to_expr(),
                    base: Some(zero_s),
                    ideal_terms: vec![
                        (tb.pow(l, limits).ok()?.to_expr(), eq_a),
                        (ra.to_expr(), eq_b),
                        (Expr::int(-1), u_eq),
                    ],
                });
                let geom_p = geom_sum_poly(&ab, &u_poly, l, limits)?;
                let geom_pos = prove_geom_sum_pos(&mut builder, &ab, &u_poly, l, &geom_p)?;
                let ab_m_u = ab.sub(&u_poly, limits).ok()?;
                let pid = builder.push_step(L0Rule::PolyIdentity {
                    target: geom_p.mul(&ab_m_u, limits).ok()?.to_expr(),
                    base: Some(ab_u_l_step),
                    ideal_terms: vec![],
                });
                let ge_s = builder.push_step(L0Rule::DivPosFactor {
                    product_step: pid,
                    pos_factor_step: geom_pos,
                    quotient: ab_m_u.to_expr(),
                });
                pair_ge_steps.push((ab, u_poly.clone(), ge_s));
                next_prod_poly = next_prod_poly.mul(&u_poly, limits).ok()?;
                next_nodes.push((u_poly, rab, u_pos, u_eq));
                i += 2;
            }
            if i < cur_nodes.len() {
                let (ref t_last, _, _, _) = cur_nodes[i];
                let z = builder.push_step(L0Rule::ConstZero);
                pair_ge_steps.push((t_last.clone(), t_last.clone(), z));
                next_prod_poly = next_prod_poly.mul(t_last, limits).ok()?;
                next_nodes.push(cur_nodes[i].clone());
            }

            // Combine `pair_ge_steps` into `cur_prod_poly - next_prod_poly >= 0`, then add to `cur_prod_ge_step`!
            let mut p_old = pair_ge_steps[0].0.clone();
            let mut p_new = pair_ge_steps[0].1.clone();
            let mut p_step = pair_ge_steps[0].2;
            for (oa, na, sa) in &pair_ge_steps[1..] {
                let oa_pos = builder.prove_pos(&oa.to_expr())?;
                let pn_pos = builder.prove_pos(&p_new.to_expr())?;
                let t1 = builder.push_step(L0Rule::MulNonNeg(p_step, oa_pos));
                let t2 = builder.push_step(L0Rule::MulNonNeg(pn_pos, *sa));
                let sum = builder.push_step(L0Rule::AddNonNeg(t1, t2));
                p_old = p_old.mul(oa, limits).ok()?;
                p_new = p_new.mul(na, limits).ok()?;
                let diff = p_old.sub(&p_new, limits).ok()?;
                p_step = builder.push_step(L0Rule::PolyIdentity {
                    target: diff.to_expr(),
                    base: Some(sum),
                    ideal_terms: vec![],
                });
            }
            let sum_all = builder.push_step(L0Rule::AddNonNeg(cur_prod_ge_step, p_step));
            let new_diff = prod_f.sub(&next_prod_poly, limits).ok()?;
            cur_prod_ge_step = builder.push_step(L0Rule::PolyIdentity {
                target: new_diff.to_expr(),
                base: Some(sum_all),
                ideal_terms: vec![],
            });
            cur_prod_poly = next_prod_poly;
            cur_nodes = next_nodes;
        }

        // 4. Final link: `cur_nodes` has 2 nodes `(u0, R0)` and `(u1, R1)`, and `lhs_monom * (u0 * u1) >= y_poly`!
        if cur_nodes.len() != 2 {
            return None;
        }
        let (_, ref r0, _, eq0) = cur_nodes[0];
        let (ref u1, ref r1, _, eq1) = cur_nodes[1];
        let lhs_u = lhs_monom.mul(&cur_prod_poly, limits).ok()?;
        let lm_l = lhs_monom.pow(l, limits).ok()?;
        let r01 = r0.mul(r1, limits).ok()?;
        let r01_scaled = r01.mul(&lm_l, limits).ok()?;
        let y_l = y_poly.pow(l, limits).ok()?;
        let slack = r01_scaled.sub(&y_l, limits).ok()?;
        let slack_step = if slack.is_zero() {
            if is_strict {
                return None;
            }
            builder.push_step(L0Rule::ConstZero)
        } else if is_strict {
            builder.prove_pos(&slack.to_expr())?
        } else {
            builder.prove_nonneg(&slack.to_expr())?
        };
        let lhs_u_l = lhs_u.pow(l, limits).ok()?;
        let ul_m_yl = lhs_u_l.sub(&y_l, limits).ok()?;
        let ul_yl_step = builder.push_step(L0Rule::PolyIdentity {
            target: ul_m_yl.to_expr(),
            base: Some(slack_step),
            ideal_terms: vec![
                (
                    lm_l.mul(&u1.pow(l, limits).ok()?, limits).ok()?.to_expr(),
                    eq0,
                ),
                (lm_l.mul(r0, limits).ok()?.to_expr(), eq1),
            ],
        });
        let geom_p = geom_sum_poly(&lhs_u, &y_poly, l, limits)?;
        let geom_pos = prove_geom_sum_pos(&mut builder, &lhs_u, &y_poly, l, &geom_p)?;
        let u_m_y = lhs_u.sub(&y_poly, limits).ok()?;
        let pid = builder.push_step(L0Rule::PolyIdentity {
            target: geom_p.mul(&u_m_y, limits).ok()?.to_expr(),
            base: Some(ul_yl_step),
            ideal_terms: vec![],
        });
        let u_ge_y = builder.push_step(L0Rule::DivPosFactor {
            product_step: pid,
            pos_factor_step: geom_pos,
            quotient: u_m_y.to_expr(),
        });

        // Combine `lhs_monom * (prod_f - cur_prod_poly) >= 0` + `(lhs_monom * cur_prod_poly - y_poly) >= 0`!
        let scaled_top = builder.push_step(L0Rule::MulNonNeg(lhs_monom_pos, cur_prod_ge_step));
        let final_sum = builder.push_step(L0Rule::AddNonNeg(scaled_top, u_ge_y));
        builder.push_step(L0Rule::PolyIdentity {
            target: target_diff.to_expr(),
            base: Some(final_sum),
            ideal_terms: vec![],
        })
    };

    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        Some(cert)
    } else {
        None
    }
}

fn geom_sum_poly(x: &Poly, y: &Poly, l: u32, limits: PolyLimits) -> Option<Poly> {
    let mut g = Poly::zero();
    for k in 0..l {
        let t = x
            .pow(k, limits)
            .ok()?
            .mul(&y.pow(l - 1 - k, limits).ok()?, limits)
            .ok()?;
        g = g.add(&t, limits).ok()?;
    }
    Some(g)
}

fn prove_geom_sum_pos(
    builder: &mut CertBuilder,
    x: &Poly,
    y: &Poly,
    l: u32,
    geom_p: &Poly,
) -> Option<usize> {
    let x_pos = builder.prove_pos(&x.to_expr())?;
    let y_pos = builder.prove_pos(&y.to_expr())?;
    let mut acc: Option<usize> = None;
    for k in 0..l {
        let mut term: Option<usize> = None;
        for _ in 0..k {
            term = Some(match term {
                None => x_pos,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, x_pos)),
            });
        }
        for _ in 0..(l - 1 - k) {
            term = Some(match term {
                None => y_pos,
                Some(prev) => builder.push_step(L0Rule::MulPos(prev, y_pos)),
            });
        }
        let ts = term?;
        acc = Some(match acc {
            None => ts,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, ts)),
        });
    }
    Some(builder.push_step(L0Rule::PolyIdentity {
        target: geom_p.to_expr(),
        base: Some(acc?),
        ideal_terms: vec![],
    }))
}
