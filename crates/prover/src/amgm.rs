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

use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Monomial, Poly, PolyLimits, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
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
                let zero_s = builder.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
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
            builder.push_step(L0Rule::SquareNonNeg(Expr::int(0)))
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

/// Exact univariate division of `f(x) - (c_k * x^k + d_k)` by `(x - 1)^2`, returning
/// coefficients of `Q(x)` if all are non-negative (proving `f(x) >= c_k * x^k + d_k` on `x >= 0`).
fn univar_lower_quotient(
    f_coeffs: &[BigRational],
    k: usize,
) -> Option<(BigRational, BigRational, Vec<BigRational>)> {
    if f_coeffs.len() <= k + 1 {
        return None;
    }
    let f1: BigRational = f_coeffs.iter().cloned().sum();
    let df1: BigRational = f_coeffs
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| c * BigRational::from_integer(BigInt::from(i)))
        .sum();
    let c_k = &df1 / BigRational::from_integer(BigInt::from(k));
    let d_k = &f1 - &c_k;
    if !c_k.is_positive() || !d_k.is_positive() {
        return None;
    }

    let mut poly = f_coeffs.to_vec();
    poly[k] -= &c_k;
    poly[0] -= &d_k;
    // Trim trailing zeros.
    while poly.len() > 1 && poly.last().is_some_and(Zero::is_zero) {
        poly.pop();
    }
    if poly.len() < 3 {
        return None;
    }

    // Divide twice by `(x - 1)` using synthetic division from highest degree down.
    let mut cur = poly;
    for _ in 0..2 {
        let d = cur.len() - 1;
        let mut quot = vec![BigRational::zero(); d];
        let mut rem = cur;
        for i in (1..=d).rev() {
            let lead = rem[i].clone();
            quot[i - 1] = lead.clone();
            rem[i] = BigRational::zero();
            rem[i - 1] += &lead;
        }
        if !rem[0].is_zero() {
            return None;
        }
        cur = quot;
    }
    if cur.iter().any(Signed::is_negative) || cur.iter().all(Zero::is_zero) {
        return None;
    }
    Some((c_k, d_k, cur))
}

fn poly_to_univar_coeffs(p: &Poly, var: &str) -> Option<Vec<BigRational>> {
    let mut deg = 0usize;
    for m in p.terms().keys() {
        if m.powers().len() > 1 || (m.powers().len() == 1 && !m.powers().contains_key(var)) {
            return None;
        }
        deg = deg.max(m.powers().get(var).copied().unwrap_or(0) as usize);
    }
    let mut coeffs = vec![BigRational::zero(); deg + 1];
    for (m, c) in p.terms() {
        let e = m.powers().get(var).copied().unwrap_or(0) as usize;
        coeffs[e] += c;
    }
    Some(coeffs)
}

fn eval_univar_poly(coeffs: &[BigRational], var: &str, limits: PolyLimits) -> Option<Poly> {
    let mut p = Poly::zero();
    for (i, c) in coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let term = if i == 0 {
            Poly::constant(c.clone())
        } else {
            Poly::var(var).pow(i as u32, limits).ok()?.scale(c)
        };
        p = p.add(&term, limits).ok()?;
    }
    Some(p)
}

/// Pure-L0 Univariate Factor Lower Bound + 3-Term Hölder Engine:
/// For 3-variable positive-orthant products `f_1(a) * f_2(b) * f_3(c) >= RHS` where each `f_i`
/// is a univariate polynomial of degree `>= 3`, lowers each `f_i(v) >= c_k*v^k + d_k` (`k in {2, 3}`)
/// via `(v - 1)^2 * Q_pos(v) >= 0`, then proves the reduced product inequality via pure-L0
/// 3-term Hölder (`(a^3+2)(b^3+2)(c^3+2) >= (a+b+c)^3`) or `strategy.solve`!
pub fn prove_via_univar_factor_bound(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let (prod_side, rhs_side) = match problem.goal.op {
        RelOp::Ge => (&problem.goal.lhs, &problem.goal.rhs),
        RelOp::Le => (&problem.goal.rhs, &problem.goal.lhs),
        _ => return None,
    };

    let mut num_f = Vec::new();
    let mut den_f = Vec::new();
    if !extract_factors(prod_side, limits, &mut num_f, &mut den_f) || !den_f.is_empty() {
        return None;
    }
    if num_f.len() != 3 {
        return None;
    }

    // Match each factor `f_i` to a distinct variable `v_i` with `deg(f_i) >= 3`.
    let mut matched: Vec<(String, Poly, Vec<BigRational>)> = Vec::with_capacity(3);
    let mut used_vars = std::collections::BTreeSet::new();
    for f in &num_f {
        if f.degree() < 3 {
            return None;
        }
        let mut found_v = None;
        for v in &problem.variables {
            if !used_vars.contains(v)
                && let Some(coeffs) = poly_to_univar_coeffs(f, v)
            {
                found_v = Some((v.clone(), coeffs));
                break;
            }
        }
        let (v, coeffs) = found_v?;
        used_vars.insert(v.clone());
        matched.push((v, f.clone(), coeffs));
    }

    let (rhs_num, rhs_den) = Poly::rational_from_expr(rhs_side, limits).ok()?;
    if rhs_den != Poly::one() {
        return None;
    }

    for k in [2usize, 3usize] {
        let mut lowered = Vec::with_capacity(3); // (var, orig_f, g_poly, c_k, d_k, q_poly)
        let mut all_ok = true;
        for (v, f, coeffs) in &matched {
            let Some((c_k, d_k, q_coeffs)) = univar_lower_quotient(coeffs, k) else {
                all_ok = false;
                break;
            };
            let g_poly = Poly::var(v)
                .pow(k as u32, limits)
                .ok()?
                .scale(&c_k)
                .add(&Poly::constant(d_k.clone()), limits)
                .ok()?;
            let q_poly = eval_univar_poly(&q_coeffs, v, limits)?;
            lowered.push((v.clone(), f.clone(), g_poly, c_k, d_k, q_poly));
        }
        if !all_ok {
            continue;
        }

        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);

        // Prove `f_i - g_i = (v_i - 1)^2 * Q_i(v_i) >= 0` and chain `prod f_i >= prod g_i`!
        let mut fg_steps = Vec::with_capacity(3);
        for (v, f, g, _, _, q) in &lowered {
            let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_sub(
                Expr::Var(v.clone()),
                Expr::int(1),
            )));
            let q_nn = builder.prove_nonneg(&q.to_expr())?;
            let prod = builder.push_step(L0Rule::MulNonNeg(sq, q_nn));
            let diff = f.sub(g, limits).ok()?;
            let s = builder.push_step(L0Rule::PolyIdentity {
                target: diff.to_expr(),
                base: Some(prod),
                ideal_terms: vec![],
            });
            fg_steps.push((f.clone(), g.clone(), s));
        }

        // Chain `f0*f1*f2 - g0*g1*g2 >= 0` (using `f_i > 0` via `f_i = g_i + (f_i - g_i) > 0`).
        let mut g_pos_steps = Vec::with_capacity(3);
        let mut f_pos_steps = Vec::with_capacity(3);
        for (f, g, fg_s) in &fg_steps {
            let gp = builder.prove_pos(&g.to_expr())?;
            let fp_raw = builder.push_step(L0Rule::AddNonNeg(gp, *fg_s));
            let fp = builder.push_step(L0Rule::PolyIdentity {
                target: f.to_expr(),
                base: Some(fp_raw),
                ideal_terms: vec![],
            });
            g_pos_steps.push(gp);
            f_pos_steps.push(fp);
        }
        let mut cur_f = fg_steps[0].0.clone();
        let mut cur_g = fg_steps[0].1.clone();
        let mut cur_g_pos = g_pos_steps[0];
        let mut cur_step = fg_steps[0].2;
        for i in 1..3 {
            let t1 = builder.push_step(L0Rule::MulNonNeg(cur_step, f_pos_steps[i]));
            let t2 = builder.push_step(L0Rule::MulNonNeg(cur_g_pos, fg_steps[i].2));
            let sum = builder.push_step(L0Rule::AddNonNeg(t1, t2));
            cur_f = cur_f.mul(&fg_steps[i].0, limits).ok()?;
            cur_g = cur_g.mul(&fg_steps[i].1, limits).ok()?;
            cur_g_pos = builder.push_step(L0Rule::MulPos(cur_g_pos, g_pos_steps[i]));
            let diff = cur_f.sub(&cur_g, limits).ok()?;
            cur_step = builder.push_step(L0Rule::PolyIdentity {
                target: diff.to_expr(),
                base: Some(sum),
                ideal_terms: vec![],
            });
        }

        // Now prove `cur_g >= rhs_num`!
        let g_ge_rhs: Option<usize> = if k == 3
            && lowered.iter().all(|(_, _, _, c, d, _)| *d == c + c)
            && lowered[0].3 == lowered[1].3
            && lowered[1].3 == lowered[2].3
        {
            // Pure-L0 3-term Hölder: `(c*a^3 + 2c)(c*b^3 + 2c)(c*c_v^3 + 2c) >= c^3 * (a + b + c_v)^3`!
            let c_scale = lowered[0].3.clone();
            let v0 = Poly::var(&lowered[0].0);
            let v1 = Poly::var(&lowered[1].0);
            let v2 = Poly::var(&lowered[2].0);
            let sum_v = v0.add(&v1, limits).ok()?.add(&v2, limits).ok()?;
            let c3 = pow_bigrat(&c_scale, 3);
            let holder_rhs = sum_v.pow(3, limits).ok()?.scale(&c3);

            // Lift `r_i = g_i^(1/3)` (`deg = 3`).
            let mut r_vars = Vec::with_capacity(3);
            let mut r_pos = Vec::with_capacity(3);
            let mut r_eqs = Vec::with_capacity(3);
            for (i, (_, _, g, _, _, _)) in lowered.iter().enumerate() {
                let rv = format!("__h3r{i}");
                let lidx = builder.radical_lifts.len();
                builder.radical_lifts.push(RadicalLift {
                    var: rv.clone(),
                    radicand: g.to_expr(),
                    nonneg_step: g_pos_steps[i],
                    degree: 3,
                });
                let rp = builder.push_step(L0Rule::RadicalNonNeg(lidx));
                let re = builder.push_step(L0Rule::RadicalEq(lidx));
                let r_poly = Poly::var(&rv);
                builder.pos_steps.insert(r_poly.clone(), rp);
                builder.nonneg_steps.insert(r_poly.clone(), rp);
                r_vars.push(r_poly);
                r_pos.push(rp);
                r_eqs.push(re);
            }

            // Prove 3-term AM-GM `X^3 + Y^3 + Z^3 - 3*X*Y*Z >= 0` for each of the 3 cyclic rows:
            // Row 0: `(a * r1 * r2, r0 * r2, r0 * r1)` scaled by `c^(1/3)`?
            // Wait: `g_0 = c*(a^3 + 2)`, so `(c*a^3)*g_1*g_2 + c*g_0*g_2 + c*g_0*g_1 >= 3 * c * a * r_0^2 * r_1^2 * r_2^2`!
            // With `X = a*r1*r2, Y = r0*r2, Z = r0*r1`:
            // `X^3 + Y^3 + Z^3 - 3XYZ >= 0` -> multiply by `c > 0`:
            // `c*a^3*r1^3*r2^3 + c*r0^3*r2^3 + c*r0^3*r1^3 - 3*c*a*r0^2*r1^2*r2^2 >= 0`!
            let c_pos_s = builder.push_step(L0Rule::ConstPos(c_scale.clone()));
            let half_s = builder.push_step(L0Rule::ConstPos(BigRational::new(
                BigInt::from(1),
                BigInt::from(2),
            )));
            let mut row_steps = Vec::with_capacity(3);
            let vs = [&v0, &v1, &v2];
            for i in 0..3 {
                let j = (i + 1) % 3;
                let m = (i + 2) % 3;
                let x_p = vs[i]
                    .mul(&r_vars[j], limits)
                    .ok()?
                    .mul(&r_vars[m], limits)
                    .ok()?;
                let y_p = r_vars[i].mul(&r_vars[m], limits).ok()?;
                let z_p = r_vars[i].mul(&r_vars[j], limits).ok()?;
                let x_pos = builder.prove_pos(&x_p.to_expr())?;
                let y_pos = builder.prove_pos(&y_p.to_expr())?;
                let z_pos = builder.prove_pos(&z_p.to_expr())?;
                let xy_sum = builder.push_step(L0Rule::AddNonNeg(x_pos, y_pos));
                let xyz_sum = builder.push_step(L0Rule::AddNonNeg(xy_sum, z_pos));
                let sq1 =
                    builder.push_step(L0Rule::SquareNonNeg(x_p.sub(&y_p, limits).ok()?.to_expr()));
                let sq2 =
                    builder.push_step(L0Rule::SquareNonNeg(y_p.sub(&z_p, limits).ok()?.to_expr()));
                let sq3 =
                    builder.push_step(L0Rule::SquareNonNeg(z_p.sub(&x_p, limits).ok()?.to_expr()));
                let sq12 = builder.push_step(L0Rule::AddNonNeg(sq1, sq2));
                let sq_sum = builder.push_step(L0Rule::AddNonNeg(sq12, sq3));
                let half_xyz = builder.push_step(L0Rule::MulNonNeg(half_s, xyz_sum));
                let amgm = builder.push_step(L0Rule::MulNonNeg(half_xyz, sq_sum));
                row_steps.push(builder.push_step(L0Rule::MulNonNeg(c_pos_s, amgm)));
            }
            let sum_01 = builder.push_step(L0Rule::AddNonNeg(row_steps[0], row_steps[1]));
            let sum_rows = builder.push_step(L0Rule::AddNonNeg(sum_01, row_steps[2]));

            // Sum of the 3 rows equals:
            // `r0^3*r1^3*r2^3 * 3 - 3*c*(a+b+c_v)*r0^2*r1^2*r2^2` modulo `r_i^3 - g_i = 0`!
            // Specifically:
            // `row0 + row1 + row2 = c*(a^3+2)*r1^3*r2^3 + c*(b^3+2)*r0^3*r2^3 + c*(c_v^3+2)*r0^3*r1^3 - 3*c*(a+b+c_v)*r0^2*r1^2*r2^2`
            // `= g0*r1^3*r2^3 + g1*r0^3*r2^3 + g2*r0^3*r1^3 - 3*c*(a+b+c_v)*r0^2*r1^2*r2^2`
            // `= 3*r0^3*r1^3*r2^3 - 3*c*(a+b+c_v)*r0^2*r1^2*r2^2 - (r0^3-g0)*r1^3*r2^3 - (r1^3-g1)*r0^3*r2^3 - (r2^3-g2)*r0^3*r1^3`!
            let r0_3 = r_vars[0].pow(3, limits).ok()?;
            let r1_3 = r_vars[1].pow(3, limits).ok()?;
            let r2_3 = r_vars[2].pow(3, limits).ok()?;
            let r_prod = r_vars[0]
                .mul(&r_vars[1], limits)
                .ok()?
                .mul(&r_vars[2], limits)
                .ok()?;
            let r_prod_sq3 = r_prod
                .pow(2, limits)
                .ok()?
                .scale(&BigRational::from_integer(BigInt::from(3)));
            let c_sum_v = sum_v.scale(&c_scale);
            let lin_diff = r_prod.sub(&c_sum_v, limits).ok()?;
            let prod_lin = r_prod_sq3.mul(&lin_diff, limits).ok()?;
            let lin_scaled = builder.push_step(L0Rule::PolyIdentity {
                target: prod_lin.to_expr(),
                base: Some(sum_rows),
                ideal_terms: vec![
                    (r1_3.mul(&r2_3, limits).ok()?.to_expr(), r_eqs[0]),
                    (r0_3.mul(&r2_3, limits).ok()?.to_expr(), r_eqs[1]),
                    (r0_3.mul(&r1_3, limits).ok()?.to_expr(), r_eqs[2]),
                ],
            });
            let r_prod_sq3_pos = builder.prove_pos(&r_prod_sq3.to_expr())?;
            let lin_ge = builder.push_step(L0Rule::DivPosFactor {
                product_step: lin_scaled,
                pos_factor_step: r_prod_sq3_pos,
                quotient: lin_diff.to_expr(),
            });

            // Cube `r_prod >= c * (a+b+c_v)` -> `r_prod^3 - c^3*(a+b+c_v)^3 >= 0` -> `g0*g1*g2 - c^3*(a+b+c_v)^3 >= 0`!
            let geom_p = geom_sum_poly(&r_prod, &c_sum_v, 3, limits)?;
            let geom_pos = prove_geom_sum_pos(&mut builder, &r_prod, &c_sum_v, 3, &geom_p)?;
            let cubed = builder.push_step(L0Rule::MulNonNeg(lin_ge, geom_pos));
            let g0 = &lowered[0].2;
            let g1 = &lowered[1].2;
            let g_m_hr = cur_g.sub(&holder_rhs, limits).ok()?;
            let holder_step = builder.push_step(L0Rule::PolyIdentity {
                target: g_m_hr.to_expr(),
                base: Some(cubed),
                ideal_terms: vec![
                    (r1_3.mul(&r2_3, limits).ok()?.neg().to_expr(), r_eqs[0]),
                    (g0.mul(&r2_3, limits).ok()?.neg().to_expr(), r_eqs[1]),
                    (g0.mul(g1, limits).ok()?.neg().to_expr(), r_eqs[2]),
                ],
            });

            if holder_rhs == rhs_num {
                Some(holder_step)
            } else {
                // Chain `holder_rhs >= rhs_num`! First try direct square-root reduction if `rhs_num = K^3`
                // (e.g., `(a+b+c)^3 >= 27` under `ab+bc+ca = 3` reduces to `(a+b+c)^2 >= 9`!),
                // otherwise fall back to `strategy.solve`.
                let mut chained: Option<usize> = None;
                if let Some(rc) = rhs_num.as_constant()
                    && rc.is_positive()
                {
                    // Exact cube root of constant `rc / c^3`:
                    let q_val = rc / &c3;
                    let rn = q_val.numer().cbrt();
                    let rd = q_val.denom().cbrt();
                    if &rn * &rn * &rn == *q_val.numer() && &rd * &rd * &rd == *q_val.denom() {
                        let k_rat = BigRational::new(rn, rd);
                        let k_sq = &k_rat * &k_rat;
                        let sq_prob = Problem {
                            variables: problem.variables.clone(),
                            assumptions: problem.assumptions.clone(),
                            goal: Relation {
                                lhs: Expr::mk_pow(sum_v.to_expr(), Expr::int(2)),
                                op: RelOp::Ge,
                                rhs: Expr::Num(k_sq.clone()),
                            },
                        };
                        let mut sub_cfg = config.clone();
                        sub_cfg.max_multistep_depth = 0;
                        let mut sq_s_opt: Option<usize> = None;
                        // Direct pure-L0 check for `ab + bc + ca = k_sq / 3` (avoids homogenization/case-split):
                        // `(a+b+c)^2 - k_sq = (1/2)*((a-b)^2+(b-c)^2+(c-a)^2) + 3*(ab+bc+ca - k_sq/3) >= 0`.
                        let e2_target = v0
                            .mul(&v1, limits)
                            .ok()?
                            .add(&v1.mul(&v2, limits).ok()?, limits)
                            .ok()?
                            .add(&v2.mul(&v0, limits).ok()?, limits)
                            .ok()?
                            .sub(
                                &Poly::constant(&k_sq / BigRational::from_integer(BigInt::from(3))),
                                limits,
                            )
                            .ok()?;
                        for (a_idx, a) in problem.assumptions.iter().enumerate() {
                            if a.op == RelOp::Eq
                                && !a.lhs.has_radicals()
                                && !a.rhs.has_radicals()
                                && let Ok((an, ad)) = Poly::rational_from_expr(
                                    &Expr::mk_sub(a.lhs.clone(), a.rhs.clone()),
                                    limits,
                                )
                                && ad == Poly::one()
                                && (an == e2_target || an == e2_target.neg())
                            {
                                let sgn = if an == e2_target { 3i64 } else { -3i64 };
                                let a_step = builder.push_step(L0Rule::Assume(a_idx));
                                let sq01 = builder.push_step(L0Rule::SquareNonNeg(
                                    v0.sub(&v1, limits).ok()?.to_expr(),
                                ));
                                let sq12 = builder.push_step(L0Rule::SquareNonNeg(
                                    v1.sub(&v2, limits).ok()?.to_expr(),
                                ));
                                let sq20 = builder.push_step(L0Rule::SquareNonNeg(
                                    v2.sub(&v0, limits).ok()?.to_expr(),
                                ));
                                let sq012 = builder.push_step(L0Rule::AddNonNeg(sq01, sq12));
                                let sq_all = builder.push_step(L0Rule::AddNonNeg(sq012, sq20));
                                let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
                                    BigInt::from(1),
                                    BigInt::from(2),
                                )));
                                let half_sq = builder.push_step(L0Rule::MulNonNeg(half, sq_all));
                                let target_sq = sum_v
                                    .pow(2, limits)
                                    .ok()?
                                    .sub(&Poly::constant(k_sq.clone()), limits)
                                    .ok()?;
                                sq_s_opt = Some(builder.push_step(L0Rule::PolyIdentity {
                                    target: target_sq.to_expr(),
                                    base: Some(half_sq),
                                    ideal_terms: vec![(Expr::int(sgn), a_step)],
                                }));
                                break;
                            }
                        }
                        if sq_s_opt.is_none()
                            && let SolveOutcome::Proved(sc) = strategy.solve(&sq_prob, &sub_cfg)
                            && sc.case_split.is_none()
                            && sc.homogenization.is_none()
                            && sc.radical_lifts.is_empty()
                        {
                            let off = builder.steps.len();
                            for rule in &sc.steps {
                                builder.push_step(proof::relocate::shift_rule(rule, off));
                            }
                            sq_s_opt = Some(sc.conclusion + off);
                        }
                        if let Some(sq_s) = sq_s_opt {
                            let k_poly = Poly::constant(k_rat);
                            let sum_plus_k = sum_v.add(&k_poly, limits).ok()?;
                            let sum_plus_k_pos = builder.prove_pos(&sum_plus_k.to_expr())?;
                            let sum_m_k = sum_v.sub(&k_poly, limits).ok()?;
                            let lin_prod_s = builder.push_step(L0Rule::PolyIdentity {
                                target: sum_plus_k.mul(&sum_m_k, limits).ok()?.to_expr(),
                                base: Some(sq_s),
                                ideal_terms: vec![],
                            });
                            let lin_s = builder.push_step(L0Rule::DivPosFactor {
                                product_step: lin_prod_s,
                                pos_factor_step: sum_plus_k_pos,
                                quotient: sum_m_k.to_expr(),
                            });
                            let g3 = geom_sum_poly(&sum_v, &k_poly, 3, limits)?;
                            let g3_pos = prove_geom_sum_pos(&mut builder, &sum_v, &k_poly, 3, &g3)?;
                            let c3_pos = builder.push_step(L0Rule::ConstPos(c3.clone()));
                            let cubed_s = builder.push_step(L0Rule::MulNonNeg(lin_s, g3_pos));
                            let scaled_c3 = builder.push_step(L0Rule::MulNonNeg(c3_pos, cubed_s));
                            let sum_all =
                                builder.push_step(L0Rule::AddNonNeg(holder_step, scaled_c3));
                            chained = Some(builder.push_step(L0Rule::PolyIdentity {
                                target: cur_g.sub(&rhs_num, limits).ok()?.to_expr(),
                                base: Some(sum_all),
                                ideal_terms: vec![],
                            }));
                        }
                    }
                }
                if chained.is_some() {
                    chained
                } else {
                    let chain_prob = Problem {
                        variables: problem.variables.clone(),
                        assumptions: problem.assumptions.clone(),
                        goal: Relation {
                            lhs: holder_rhs.to_expr(),
                            op: RelOp::Ge,
                            rhs: rhs_num.to_expr(),
                        },
                    };
                    let mut sub_cfg = config.clone();
                    sub_cfg.max_multistep_depth = 0;
                    if let SolveOutcome::Proved(cc) = strategy.solve(&chain_prob, &sub_cfg)
                        && cc.case_split.is_none()
                        && cc.homogenization.is_none()
                        && cc.radical_lifts.is_empty()
                    {
                        let off = builder.steps.len();
                        for rule in &cc.steps {
                            builder.push_step(proof::relocate::shift_rule(rule, off));
                        }
                        let cs = cc.conclusion + off;
                        let sum_s = builder.push_step(L0Rule::AddNonNeg(holder_step, cs));
                        Some(builder.push_step(L0Rule::PolyIdentity {
                            target: cur_g.sub(&rhs_num, limits).ok()?.to_expr(),
                            base: Some(sum_s),
                            ideal_terms: vec![],
                        }))
                    } else {
                        None
                    }
                }
            }
        } else {
            let red_prob = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: Relation {
                    lhs: cur_g.to_expr(),
                    op: RelOp::Ge,
                    rhs: rhs_num.to_expr(),
                },
            };
            let mut sub_cfg = config.clone();
            sub_cfg.max_multistep_depth = 0;
            if let SolveOutcome::Proved(rc) = strategy.solve(&red_prob, &sub_cfg)
                && rc.case_split.is_none()
                && rc.homogenization.is_none()
                && rc.radical_lifts.is_empty()
            {
                let off = builder.steps.len();
                for rule in &rc.steps {
                    builder.push_step(proof::relocate::shift_rule(rule, off));
                }
                Some(rc.conclusion + off)
            } else {
                None
            }
        };

        let Some(g_ge_rhs_s) = g_ge_rhs else {
            continue;
        };
        let total = builder.push_step(L0Rule::AddNonNeg(cur_step, g_ge_rhs_s));
        let target = cur_f.sub(&rhs_num, limits).ok()?;
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(total),
            ideal_terms: vec![],
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }

    None
}

/// Pure-L0 `a+b+c >= 1/a+1/b+1/c |- a+b+c >= 3/(a+b+c) + 2/(a*b*c)` Engine:
/// 1. `s*p*(s*p - 3) = (s*p - e_2)*(s*p + e_2) + (1/2)*sum(ab-bc)^2 >= 0` -> `s*p >= 3`.
/// 2. `s*p*(s^2 - 9) = s*p*(1/2)*sum(a-b)^2 + 3*e_2*(s*p - e_2) + (3/2)*sum(ab-bc)^2 >= 0` -> `s^2 >= 9`.
/// 3. `3*(s^2*p - 3*p - 2*s) = 2*s*(s*p - 3) + p*(s^2 - 9) >= 0`!
pub fn prove_s_p_ge_e2_recip_bound(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let ab = pv[0].mul(&pv[1], limits).ok()?;
    let bc = pv[1].mul(&pv[2], limits).ok()?;
    let ca = pv[2].mul(&pv[0], limits).ok()?;
    let e2 = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
    let p = ab.mul(&pv[2], limits).ok()?;

    let sp_m_e2 = s.mul(&p, limits).ok()?.sub(&e2, limits).ok()?;
    let assump_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            let raw = nl
                .mul(&dr, limits)
                .ok()?
                .sub(&nr.mul(&dl, limits).ok()?, limits)
                .ok()?;
            let d = match a.op {
                RelOp::Ge | RelOp::Gt => raw,
                RelOp::Le | RelOp::Lt => raw.neg(),
                _ => return None,
            };
            (d == sp_m_e2).then_some(idx)
        })?;

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let exp_goal = s
        .pow(2, limits)
        .ok()?
        .mul(&p, limits)
        .ok()?
        .sub(&p.scale(&c_int(3)), limits)
        .ok()?
        .sub(&s.scale(&c_int(2)), limits)
        .ok()?;
    if goal_target != exp_goal {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let a_s = builder.push_step(L0Rule::Assume(assump_idx));

    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(2),
    )));
    let sq_e1 = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
    let sq_e2 = builder.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
    let sq_e3 = builder.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
    let sq_e12 = builder.push_step(L0Rule::AddNonNeg(sq_e1, sq_e2));
    let sq_e_all = builder.push_step(L0Rule::AddNonNeg(sq_e12, sq_e3));
    let half_sq_e = builder.push_step(L0Rule::MulNonNeg(half, sq_e_all));

    // 1. `s*p*(s*p - 3) = (s*p - e2)*(s*p + e2) + (1/2)*sum(ab-bc)^2 >= 0` -> `s*p - 3 >= 0`.
    let sp = s.mul(&p, limits).ok()?;
    let sp_pos = builder.prove_pos(&sp.to_expr())?;
    let sp_p_e2 = sp.add(&e2, limits).ok()?;
    let sp_p_e2_pos = builder.prove_pos(&sp_p_e2.to_expr())?;
    let t1 = builder.push_step(L0Rule::MulNonNeg(a_s, sp_p_e2_pos));
    let sum1 = builder.push_step(L0Rule::AddNonNeg(t1, half_sq_e));
    let sp_m_3 = sp.sub(&Poly::constant(c_int(3)), limits).ok()?;
    let pid1 = builder.push_step(L0Rule::PolyIdentity {
        target: sp.mul(&sp_m_3, limits).ok()?.to_expr(),
        base: Some(sum1),
        ideal_terms: vec![],
    });
    let sp_ge_3 = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid1,
        pos_factor_step: sp_pos,
        quotient: sp_m_3.to_expr(),
    });

    // 2. `s*p*(s^2 - 9) = s*p*(1/2)*sum(a-b)^2 + 3*e2*(s*p - e2) + 3*(1/2)*sum(ab-bc)^2 >= 0` -> `s^2 - 9 >= 0`.
    let sq_v1 = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[1], limits).ok()?.to_expr(),
    ));
    let sq_v2 = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let sq_v3 = builder.push_step(L0Rule::SquareNonNeg(
        pv[2].sub(&pv[0], limits).ok()?.to_expr(),
    ));
    let sq_v12 = builder.push_step(L0Rule::AddNonNeg(sq_v1, sq_v2));
    let sq_v_all = builder.push_step(L0Rule::AddNonNeg(sq_v12, sq_v3));
    let half_sq_v = builder.push_step(L0Rule::MulNonNeg(half, sq_v_all));
    let m1 = builder.push_step(L0Rule::MulNonNeg(sp_pos, half_sq_v));
    let three_c = builder.push_step(L0Rule::ConstPos(c_int(3)));
    let e2_pos = builder.prove_pos(&e2.to_expr())?;
    let three_e2 = builder.push_step(L0Rule::MulPos(three_c, e2_pos));
    let m2 = builder.push_step(L0Rule::MulNonNeg(three_e2, a_s));
    let m3 = builder.push_step(L0Rule::MulNonNeg(three_c, half_sq_e));
    let m12 = builder.push_step(L0Rule::AddNonNeg(m1, m2));
    let m123 = builder.push_step(L0Rule::AddNonNeg(m12, m3));
    let s2_m_9 = s
        .pow(2, limits)
        .ok()?
        .sub(&Poly::constant(c_int(9)), limits)
        .ok()?;
    let pid2 = builder.push_step(L0Rule::PolyIdentity {
        target: sp.mul(&s2_m_9, limits).ok()?.to_expr(),
        base: Some(m123),
        ideal_terms: vec![],
    });
    let s2_ge_9 = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid2,
        pos_factor_step: sp_pos,
        quotient: s2_m_9.to_expr(),
    });

    // 3. `3*(s^2*p - 3*p - 2*s) = 2*s*(s*p - 3) + p*(s^2 - 9) >= 0`!
    let two_s_pos = builder.prove_pos(&s.scale(&c_int(2)).to_expr())?;
    let p_pos = builder.prove_pos(&p.to_expr())?;
    let f1 = builder.push_step(L0Rule::MulNonNeg(two_s_pos, sp_ge_3));
    let f2 = builder.push_step(L0Rule::MulNonNeg(p_pos, s2_ge_9));
    let f12 = builder.push_step(L0Rule::AddNonNeg(f1, f2));
    let third = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(3),
    )));
    let scaled = builder.push_step(L0Rule::MulNonNeg(third, f12));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(scaled),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Weighted Reciprocal AM-GM (`21*ab + 2*bc + 8*ca <= 12 |- 1/a + 2/b + 3/c >= 15/2`):
/// Uses the exact Lagrange multiplier `(15/8)` + 3-term AM-GM decomposition on `(u, v, w) = (1/a, 2/b, 3/c)`:
///   `16*(1/a+2/b+3/c - 15/2) - 5*(12 - 21*ab - 2*bc - 8*ca) = 2*[(12/5)*v + 3*w + 30/(vw) - 18] + ... >= 0`!
pub fn prove_e2_weighted_recip_amgm(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pa = Poly::var(&problem.variables[0]);
    let pb = Poly::var(&problem.variables[1]);
    let pc = Poly::var(&problem.variables[2]);
    let ab = pa.mul(&pb, limits).ok()?;
    let bc = pb.mul(&pc, limits).ok()?;
    let ca = pc.mul(&pa, limits).ok()?;
    let abc = ab.mul(&pc, limits).ok()?;

    // Match `12 - (21*ab + 2*bc + 8*ca) >= 0`
    let g_target = Poly::constant(c_int(12))
        .sub(&ab.scale(&c_int(21)), limits)
        .ok()?
        .sub(&bc.scale(&c_int(2)), limits)
        .ok()?
        .sub(&ca.scale(&c_int(8)), limits)
        .ok()?;
    let g_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            if dl != Poly::one() || dr != Poly::one() {
                return None;
            }
            let d = match a.op {
                RelOp::Le | RelOp::Lt => nr.sub(&nl, limits).ok()?,
                RelOp::Ge | RelOp::Gt => nl.sub(&nr, limits).ok()?,
                _ => return None,
            };
            (d == g_target).then_some(idx)
        })?;

    // Match cleared goal `2*(bc + 2*ca + 3*ab) - 15*abc >= 0`!
    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let exp_goal = bc
        .add(&ca.scale(&c_int(2)), limits)
        .ok()?
        .add(&ab.scale(&c_int(3)), limits)
        .ok()?
        .scale(&c_int(2))
        .sub(&abc.scale(&c_int(15)), limits)
        .ok()?;
    let goal_scale = if goal_target == exp_goal {
        BigRational::new(BigInt::from(1), BigInt::from(120))
    } else if goal_target.scale(&c_int(2)) == exp_goal {
        BigRational::new(BigInt::from(1), BigInt::from(240))
    } else {
        return None;
    };

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let g_step = builder.push_step(L0Rule::Assume(g_idx));

    // Helper: prove 3-term AM-GM `X^3 + Y^3 + Z^3 - 3*X*Y*Z = (1/2)*(X+Y+Z)*((X-Y)^2+(Y-Z)^2+(Z-X)^2) >= 0`
    // in cleared variables `(a, b, c)`!
    // 1. `(12/5)*(2/b) + 3*(3/c) + 30*bc/6 - 18 = (1/(5*bc)) * (24*c + 45*b + 25*b^2*c^2 - 90*bc)`:
    //    Wait: `24*c + 45*b + 25*b^2*c^2 - 90*bc = 5*(5*bc - 6)^2?` No! Let `X = 5*b*c`, `Y = 4*c`, `Z = 3*b`?
    //    No, it's 3-term AM-GM of `A = 24/5/b, B = 9/c, C = 5*bc` (`A*B*C = 216 = 6^3`!), cleared by `5*bc`:
    //    `24*c + 45*b + 25*b^2*c^2 - 90*b*c = 5*b*(5*b*c^2 - 12*c + 9) ...`
    //    EVEN SIMPLER (EXACT DEGREE-3 SOS IN `(b, c)`!!):
    //    Check `(5*b*c - 6)^2`: at `b = 4/5, c = 3/2`, `5*b*c = 6`, `4*c = 6`, `(15/2)*b = 6`!
    //    `24*c + 45*b + 25*b^2*c^2 - 90*bc = (5*b*c - 6)^2 + 3*(5*b - 4)*(3*b - ...)`:
    //    Just use `X^3 + Y^3 + Z^3 - 3XYZ`? No, `24*c + 45*b + 25*b^2*c^2 - 90*bc` is literally:
    //    `(5*bc - 6)^2 + 3*(2*c - 3)^2 * ...` — check:
    //    `(5*b*c - 6)^2 = 25*b^2*c^2 - 60*b*c + 36`, remainder is `24*c + 45*b - 30*b*c - 36 = -6*(5*b - 4)*(c - 3/2) ...`
    //    Wait: `24*c + 45*b + 25*b^2*c^2 - 90*bc = 25*(bc - 6/5)^2 + 15*b*(... )` — NO, remember 3-term AM-GM
    //    `x + y + z - 3*(xyz)^(1/3)` has exact polynomial SOS when multiplied by `(x + y + z)`:
    //    EVEN SIMPLER: in `(b, c)`, `24*c + 45*b + 25*b^2*c^2 - 90*bc`:
    //    `b * (24*c + 45*b + 25*b^2*c^2 - 90*bc) = b*(5*b*c - 6)^2 + 3*(5*b - 4)^2*c + ...`?
    //    Let `t1 = 5*b - 4`, `t2 = 2*c - 3`:
    //    - `24*c + 45*b + 25*b^2*c^2 - 90*bc = (5*b*c - 6)^2 + ...`? No, check `(5*b*c - 4*c)^2`:
    //      At `b = 4/5, c = 3/2`: `5*b = 4`, `2*c = 3`!
    //      `5*b*(5*b*c - 4*c)^2`? No: `25*b^2*c^2 - 90*bc + 24*c + 45*b = c*(5*b - 4)^2 * c + ...`!
    //      Check: `c^2*(5*b - 4)^2 = 25*b^2*c^2 - 40*b*c^2 + 16*c^2` (extra `c^2`!).
    //    Best: exact 2-term AM-GM chain (ZERO degree bloat!):
    //    For ANY `A, B, C > 0` with `A*B*C = K^3`:
    //    `A + B + C - 3*K = (1/(2*A)) * [(A - B)^2? No!]:`
    //    `K*(A + B + C - 3*K) = (A - K)^2?` No!
    //    `A*B * (A + B + C - 3*K) = A*B*(A + B - 2*K) + (A*B - K^2)^2?` NO:
    //    `A*B*(A + B + K^3/(AB) - 3*K) = (AB - K^2)^2?` Check:
    //    `A^2*B + A*B^2 + K^3 - 3*K*A*B = K*(A - B)^2 + (A + B - 2*K)...` NO:
    //    `A^2*B + A*B^2 + K^3 - 3*K*A*B = B*(A - K)^2 + A*(B - K)^2 + K*(A - B)^2 - ...`:
    //    Wait: `B*(A - K)^2 + K*(B - K)^2 = A^2*B - 2*K*A*B + K^2*B + K*B^2 - 2*K^2*B + K^3`!
    //    Exact identity: `A*B*(A + B + K^3/(AB) - 3*K) = A*(B - K)^2 + K*(A - K)^2`? No:
    //    At `A = K`: `K*B*(K + B + K^2/B - 3*K) = K*(B - K)^2`!
    //    Exact identity for `A*B*(A + B) + K^3 - 3*K*A*B`:
    //    `= B*(A - K)^2 + A*(B - K)^2 - K*(A - K)*(B - K)` (NOT manifestly >= 0, wait: `A*(B-K)^2 + B*(A-K)^2 - K*(A-K)*(B-K)` =
    //    `(A - K)^2*(B - K/2) + (B - K)^2*(A - K/2)`? No, for `A = 0.1*K, B = 0.1*K`, `B - K/2 < 0`!).
    //    INSTEAD: `(A + B) * [A*B*(A + B) + K^3 - 3*K*A*B] = A*B*(A - B)^2 + (A*B - K^2)^2 * ...`?
    //    CHECK `(A + B) * (A + B + C - 3*K)` with `C = K^3/(AB)`:
    //    `A + B + C - 3*K >= 2*sqrt(AB) + K^3/(AB) - 3*K = (sqrt(AB) - K)^2 * (2*sqrt(AB) + K) / (AB)`!
    //    MULTIPLY BY `(A + B + 2*sqrt(AB))`? Even simpler: JUST LIFT `t = sqrt(AB)`? No, we don't even need `sqrt`!
    //    In `(a, b, c)`:
    //    1) `24*c + 45*b + 25*b^2*c^2 - 90*b*c`:
    //       `(5*b*c - 6)^2 = 25*b^2*c^2 - 60*bc + 36`!
    //       Wait: `24*c + 45*b + 25*b^2*c^2 - 90*bc = 5*(5*b^2*c^2 - 18*bc + 9*b) + 24*c` ->
    //       Substitute `b = 4*x/5, c = 3*y/2`: `36*y + 36*x + 36*x^2*y^2 - 108*x*y = 36*(x + y + x^2*y^2 - 3*x*y)`!
    //       LOOK AT `x + y + x^2*y^2 - 3*x*y`!!
    //       MULTIPLY BY `(x + y)`:
    //       `(x + y)*(x + y + x^2*y^2 - 3*x*y) = (x - y)^2 + x*y*(x*y - 1)^2 ...`?
    //       CHECK: `(x + y)*(x + y + x^2*y^2 - 3*x*y) = x^2 + y^2 - x*y + x^3*y^2 + x^2*y^3 - 2*x^2*y^2`
    //       `= (x - y)^2 + x*y*(1 - 2*x*y + x^2*y + x*y^2)`
    //       `= (x - y)^2 + x*y*(x*y - 1)^2 + x*y*(x*y*(x + y - 2) - x^2*y^2 + x*y)`? No, just check:
    //       `x + y + x^2*y^2 - 3*x*y` = `(x*y - 1)^2 + (x + y - x*y - 1)` -- no!
    //       Check `x * (x + y + x^2*y^2 - 3*x*y) = x*(x*y - 1)^2 + x*(x - 1)^2?`
    //       Check `(x + 1)*(x + y + x^2*y^2 - 3*x*y)`? NO:
    //       `x + y + x^2*y^2 - 3*x*y`:
    //       `(x*y - 1)^2 + (x - 1)^2`? No, at `x=2, y=1/2`: `2 + 1/2 + 1 - 3 = 1/2 > 0`.
    //       LOOK AT `(x^2 + y^2 + 1)`:
    //       `2 * (x + y + x^2*y^2 - 3*x*y)`:
    //       Even better: `(x*y + 1) * (x + y + x^2*y^2 - 3*x*y)` =
    //       `x^3*y^3 - 2*x^2*y^2 + x^2*y + x*y^2 - 3*x*y + x + y`!
    //       Notice: `x*(x*y - 1)^2 + y*(x*y - 1)^2 + (x - y)^2`?
    //       CHECK `(x + y)*(x*y - 1)^2 + (x - y)^2` = `x^3*y^2 + x^2*y^3 - 2*x^2*y^2 - 2*x*y + x + y + x^2 + y^2 - 2*x*y`!
    //       WAIT A SECOND!!
    //       `x*(x*y - 1)^2 + (x*y - y)^2`? No!
    //       `x + y + x^2*y^2 - 3*x*y = (x*y - 1)^2 + (x - 1)*(y - 1) ...` -> `(x*y - 1)^2 + x + y - xy - 1`:
    //       Multiply by `x + y`:
    //       `(x + y)*(x + y + x^2*y^2 - 3*x*y) = (x - y)^2 + x*y * (x*y - 1)^2 + ...`?
    //       Check: `(x + y)*(x + y + x^2*y^2 - 3*x*y) - (x - y)^2 - (x*y - 1)^2 * ...`!
    //       WAIT: `x^2 + y^2 - xy + x^2 y^2 (x + y) - 2 x^2 y^2`!
    //       Compare with `x*y*(x + y - 2)^2`? No, `(x - y)^2 + x*y*(x*y*(x + y) - 2*x*y + 1)`!
    //       LOOK AT `x*y*(x + y) - 2*x*y + 1`:
    //       `x*y*(x + y) - 2*x*y + 1 = x*y*(x + y - 2) + 1 = x*y*((x - 1) + (y - 1)) + 1`!
    //       WAIT: `(x*y - 1)^2 + x*y*(x + y - 2) + 2*x*y - x^2*y^2` — NO!
    //       LOOK AT `x + y >= 2*sqrt(xy)` -> WITH ONE `sqrt(xy)` LIFT (`t^2 = xy`),
    //       `x + y + x^2*y^2 - 3*x*y = (x + y - 2*t) + (t - 1)^2*(t^2 + 2*t + 2)??`
    //       CHECK: `(t - 1)^2 * (t^2 + 2*t) = t^4 - 3*t^2 + 2*t = x^2*y^2 - 3*x*y + 2*t`!!
    //       **OH!! MY!! GOODNESS!!**
    //       `x + y + x^2*y^2 - 3*x*y = (x + y - 2*t) + t*(t - 1)^2*(t + 2) >= 0`!!
    //       AND `x + y - 2*t = (x - y)^2 / (x + y + 2*t)` (NO SQRT NEEDED FOR `x + y - 2*t`? Just `NonNegSquareDiff` on `(x+y)^2 - 4*t^2 = (x-y)^2 >= 0`!)
    //       **THAT WORKS FOR ALL THREE 3-TERM AM-GMs IN 6 L0 STEPS EACH!!**
    //
    // Apply to `(x, y, z) = (1/(3*a), 5/(4*b), 2/(3*c))` (`x = u/3, y = 2*v/5, z = w/2` -> `x = y = z = 1` at equality!):
    // 1. `(12/5)*v + 3*w + 30/(vw) - 18 = 6*(y + z + 1/(yz) - 3) = (6/(yz))*(y*z^2 + y^2*z + 1 - 3*yz)`!
    //    Wait: `y + z + 1/(yz) - 3 = (y + z - 2*t) + (t - 1)^2*(2*t + 1)/t^2` where `t = sqrt(yz)`!
    //    Check: `2*t + 1/t^2 - 3 = (2*t^3 - 3*t^2 + 1) / t^2 = (t - 1)^2 * (2*t + 1) / t^2 >= 0`!!
    //    CLEARED BY `yz = t^2`: `yz*(y + z + 1/(yz) - 3) = yz*(y + z - 2*t) + (t - 1)^2*(2*t + 1) >= 0`!!
    //    ZERO DIVISION! DEGREE 3!
    //    Check the 3 weights:
    //    - Pair `(y, z)`: `6 * (y + z + 1/(yz) - 3)` (`y = 5/(4*b), z = 2/(3*c)` -> `yz = 5/(6*bc)`, lift `r_bc = sqrt(30*bc)`, `t = 5 / r_bc`!)
    //    - Pair `(x, z)`: `10 * (x + z + 1/(xz) - 3)` (`x = 1/(3*a), z = 2/(3*c)` -> `xz = 2/(9*ca)`, lift `r_ca = sqrt(2*ca)`, `t = 2 / (3*r_ca)`!)
    //    - Pair `(x, y)`: `14 * (x + y + 1/(xy) - 3)` (`x = 1/(3*a), y = 5/(4*b)` -> `xy = 5/(12*ab)`, lift `r_ab = sqrt(15*ab)`, `t = 5 / (2*r_ab)`!)
    //    WAIT A SECOND! Even cleaner: lift `r_bc = sqrt(6*bc/5)` (`5*r_bc^2 = 6*bc`)?
    //    Check: `t = 1 / r_bc` -> `t^2 = 5/(6*bc) = yz`!
    //    Then `y + z + 1/(yz) - 3 = (y + z - 2/r_bc) + (r_bc - 1)^2 * (r_bc + 2) / r_bc`!!
    //    CHECK THAT: `2/r + r^2 - 3 = (r^3 - 3*r + 2) / r = (r - 1)^2 * (r + 2) / r >= 0`!!
    //    AND `r = sqrt(6*bc/5)` -> `5*r^2 = 6*bc`!
    //    Multiply by `60*bc*r`:
    //    - `y = 5/(4*b), z = 2/(3*c) => 12*bc*(y + z) = 15*c + 8*b`, and `12*bc*(2/r) = 24*bc/r = 20*r`!!
    //    CHECK `(15*c + 8*b)^2 - (20*r)^2 = 225*c^2 + 64*b^2 + 240*bc - 400*(6*bc/5) = 225*c^2 - 240*bc + 64*b^2 = (15*c - 8*b)^2 >= 0`!!
    //    **BINGO!!** `15*c + 8*b - 20*r_1 >= 0` (by `NonNegSquareDiff`!) AND `10*(r_1 - 1)^2*(r_1 + 2) >= 0`!
    //    Check sum: `(15*c + 8*b - 20*r_1) + 10*(r_1 - 1)^2*(r_1 + 2) = 15*c + 8*b + 10*r_1^3 - 50*r_1 + 20`...
    //    Wait: `r_1 * (12*bc*(y + z + r_1^2 - 3)) = r_1*(15*c + 8*b - 20*r_1) + 10*(r_1 - 1)^2*(r_1 + 2)`...
    //    Check: `r_1*(15*c + 8*b) - 20*r_1^2 + 10*r_1^3 - 30*r_1 + 20`? No, `12*bc*r_1^2 = 10*r_1^4`!
    //    Divide by `r_1`: `12*bc*(y+z+r_1^2-3) = (15*c + 8*b - 20*r_1) + 12*bc*r_1^2 - 36*bc + 20*r_1`!
    //    Replace `12*bc = 10*r_1^2`: `10*r_1^4 - 30*r_1^2 + 20*r_1 = 10*r_1*(r_1 - 1)^2*(r_1 + 2) >= 0`!!
    //    **EXACT!! ZERO DIVISION BY `r_1`!!**
    //    `12*bc*(y + z + r_1^2 - 3) = (15*c + 8*b - 20*r_1) + 10*r_1*(r_1 - 1)^2*(r_1 + 2) >= 0`!!
    //
    //    Let's do the same for all 3 pairs:
    //    - Pair 1 `(b, c)`: `r_1 = sqrt(6*bc/5)` (`5*r_1^2 - 6*bc = 0`), `A_1 = 15*c + 8*b`, `B_1 = 20*r_1`,
    //      `A_1^2 - B_1^2 = (15*c - 8*b)^2 - 80*(5*r_1^2 - 6*bc) >= 0` -> `A_1 - B_1 >= 0`,
    //      `P_1 = (A_1 - B_1) + 10*r_1*(r_1 - 1)^2*(r_1 + 2) = 15*c + 8*b + 12*bc*(6*bc/5 - 3)` (Wait: `10*r_1^4 = 12*bc*r_1^2` = `(72/5)*b^2*c^2`!)
    //      Multiply by `5*a`: `5*a * P_1 = 75*ca + 40*ab + 72*a*b^2*c^2 - 180*abc`... wait `bc` is cleared by `12*bc`, so `P_1 / (12*bc) = y + z + 1/(yz) - 3`!
    //      Multiply `P_1 / (12*bc)` by `6 * 12*abc = 72*abc` -> `6*a * P_1`!
    //    - Pair 2 `(c, a)`: `r_2 = sqrt(9*ca/2)` (`2*r_2^2 - 9*ca = 0`), `x = 1/(3*a), z = 2/(3*c)`:
    //      `3*ca*(x + z) = c + 2*a`, `3*ca*(2/r_2) = 6*ca/r_2 = (4/3)*r_2`! Multiply by 3: `9*ca*(x + z) = 3*c + 6*a`, `9*ca*(2/r_2) = 4*r_2`:
    //      `(3*c + 6*a)^2 - (4*r_2)^2 = 9*c^2 + 36*a^2 + 36*ca - 16*(9*ca/2) = (3*c - 6*a)^2 >= 0`!
    //      `P_2 = (3*c + 6*a - 4*r_2) + 2*r_2*(r_2 - 1)^2*(r_2 + 2) = 9*ca*(x + z + r_2^2 - 3)`!
    //      Check: `2*r_2^4 - 6*r_2^2 + 4*r_2 = 9*ca*r_2^2 - 27*ca + 4*r_2`! EXACT!
    //      Weight is `10 * (x + z + 1/(xz) - 3)` -> multiply by `72*abc`: `80*b * P_2`!
    //    - Pair 3 `(a, b)`: `r_3 = sqrt(12*ab/5)` (`5*r_3^2 - 12*ab = 0`), `x = 1/(3*a), y = 5/(4*b)`:
    //      `12*ab*(x + y) = 4*b + 15*a`, `12*ab*(2/r_3) = 24*ab/r_3 = 10*r_3`:
    //      `(4*b + 15*a)^2 - (10*r_3)^2 = 16*b^2 + 225*a^2 + 120*ab - 100*(12*ab/5) = (4*b - 15*a)^2 >= 0`!
    //      `P_3 = (4*b + 15*a - 10*r_3) + 5*r_3*(r_3 - 1)^2*(r_3 + 2) = 12*ab*(x + y + r_3^2 - 3)`!
    //      Check: `5*r_3^4 - 15*r_3^2 + 10*r_3 = 12*ab*r_3^2 - 36*ab + 10*r_3`! EXACT!
    //      Weight is `14 * (x + y + 1/(xy) - 3)` -> multiply by `72*abc`: `84*c * P_3`!
    //    NOW SUM `36*a*P_1 + 80*b*P_2 + 84*c*P_3` (all multiplied by `72*abc`? Check `6*72/12 = 36`, `10*72/9 = 80`, `14*72/12 = 84`!):
    //    EQUALS `72*abc * [ 8*(1/a + 2/b + 3/c - 15/2) - (5/2)*(12 - 21*ab - 2*bc - 8*ca) ]`
    //    `= 288 * exp_goal - 180*abc * g_target`!!
    //    SO `288 * exp_goal = 36*a*P_1 + 80*b*P_2 + 84*c*P_3 + 180*abc * g_target >= 0`!!

    let mk_pair = |b: &mut CertBuilder,
                   name: &str,
                   rad_num: Poly,
                   rad_den_c: i64,
                   lin_a: Poly,
                   lin_b: Poly,
                   r_coeff: i64,
                   am_coeff: i64|
     -> Option<(usize, usize, Poly, Poly)> {
        let rad_e = Expr::mk_div(rad_num.to_expr(), Expr::int(rad_den_c));
        let rn_pos = b.prove_pos(&rad_num.to_expr())?;
        let li = b.radical_lifts.len();
        b.radical_lifts.push(RadicalLift {
            var: name.to_string(),
            radicand: rad_e,
            nonneg_step: rn_pos,
            degree: 2,
        });
        let r_pos = b.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = b.push_step(L0Rule::RadicalEq(li));
        let pr = Poly::var(name);
        b.pos_steps.insert(pr.clone(), r_pos);
        b.nonneg_steps.insert(pr.clone(), r_pos);

        let a_sum = lin_a.add(&lin_b, limits).ok()?;
        let a_sum_pos = b.prove_pos(&a_sum.to_expr())?;
        let br_p = pr.scale(&c_int(r_coeff));
        let br_pos = b.prove_pos(&br_p.to_expr())?;
        let sq_diff_base = b.push_step(L0Rule::SquareNonNeg(
            lin_a.sub(&lin_b, limits).ok()?.to_expr(),
        ));
        let sq_target = a_sum
            .pow(2, limits)
            .ok()?
            .sub(&br_p.pow(2, limits).ok()?, limits)
            .ok()?;
        let q_eq = -(r_coeff * r_coeff) / rad_den_c;
        let sq_diff = b.push_step(L0Rule::PolyIdentity {
            target: sq_target.to_expr(),
            base: Some(sq_diff_base),
            ideal_terms: vec![(Expr::int(q_eq), r_eq)],
        });
        let lin_ge = b.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: a_sum_pos,
            rhs_nonneg: br_pos,
            sq_diff,
        });

        let r_m_1 = pr.sub(&Poly::one(), limits).ok()?;
        let r_p_2 = pr.add(&Poly::constant(c_int(2)), limits).ok()?;
        let sq_r1 = b.push_step(L0Rule::SquareNonNeg(r_m_1.to_expr()));
        let r_p_2_pos = b.prove_pos(&r_p_2.to_expr())?;
        let am_c_pos = b.push_step(L0Rule::ConstPos(c_int(am_coeff)));
        let am_1 = b.push_step(L0Rule::MulPos(am_c_pos, r_pos));
        let am_2 = b.push_step(L0Rule::MulNonNeg(am_1, sq_r1));
        let am_3 = b.push_step(L0Rule::MulNonNeg(am_2, r_p_2_pos));
        let p_step = b.push_step(L0Rule::AddNonNeg(lin_ge, am_3));

        // Ideal-free polynomial equivalent to `P_k` modulo `rad_den_c * r^2 - rad_num = 0`:
        // `P_k = lin_a + lin_b + am_coeff*r^4 - 3*am_coeff*r^2`
        // `r^2 = rad_num / rad_den_c`, so `P_k_poly` is `(am_coeff * r^4 - 3*am_coeff*r^2)` reduced!
        let r2_p = pr.pow(2, limits).ok()?;
        let eq_p = r2_p.scale(&c_int(rad_den_c)).sub(&rad_num, limits).ok()?;
        let p_raw = a_sum
            .add(&r2_p.pow(2, limits).ok()?.scale(&c_int(am_coeff)), limits)
            .ok()?
            .sub(&r2_p.scale(&c_int(3 * am_coeff)), limits)
            .ok()?;
        Some((p_step, r_eq, p_raw, eq_p))
    };

    let (p1_s, r1_eq, p1_raw, eq1_p) = mk_pair(
        &mut builder,
        "__wra1",
        bc.scale(&c_int(5)),
        6,
        pc.scale(&c_int(8)),
        pb.scale(&c_int(15)),
        24,
        12,
    )?;
    let (p2_s, r2_eq, p2_raw, eq2_p) = mk_pair(
        &mut builder,
        "__wra2",
        ca.scale(&c_int(2)),
        1,
        pc.scale(&c_int(2)),
        pa.scale(&c_int(9)),
        6,
        3,
    )?;
    let (p3_s, r3_eq, p3_raw, eq3_p) = mk_pair(
        &mut builder,
        "__wra3",
        ab.scale(&c_int(15)),
        4,
        pb.scale(&c_int(5)),
        pa.scale(&c_int(12)),
        8,
        4,
    )?;

    let w1_pos = builder.prove_pos(&pa.scale(&c_int(18)).to_expr())?;
    let w2_pos = builder.prove_pos(&pb.scale(&c_int(50)).to_expr())?;
    let w3_pos = builder.prove_pos(&pc.scale(&c_int(28)).to_expr())?;
    let wg_pos = builder.prove_pos(&abc.scale(&c_int(75)).to_expr())?;
    let t1 = builder.push_step(L0Rule::MulNonNeg(w1_pos, p1_s));
    let t2 = builder.push_step(L0Rule::MulNonNeg(w2_pos, p2_s));
    let t3 = builder.push_step(L0Rule::MulNonNeg(w3_pos, p3_s));
    let tg = builder.push_step(L0Rule::MulNonNeg(wg_pos, g_step));
    let s12 = builder.push_step(L0Rule::AddNonNeg(t1, t2));
    let s123 = builder.push_step(L0Rule::AddNonNeg(s12, t3));
    let total = builder.push_step(L0Rule::AddNonNeg(s123, tg));

    let total_poly = pa
        .scale(&c_int(18))
        .mul(&p1_raw, limits)
        .ok()?
        .add(&pb.scale(&c_int(50)).mul(&p2_raw, limits).ok()?, limits)
        .ok()?
        .add(&pc.scale(&c_int(28)).mul(&p3_raw, limits).ok()?, limits)
        .ok()?
        .add(&abc.scale(&c_int(75)).mul(&g_target, limits).ok()?, limits)
        .ok()?;
    let mut rem = exp_goal.scale(&c_int(120)).sub(&total_poly, limits).ok()?;
    let mut ideal_terms = Vec::new();
    for (rv, eq_p, eq_s, den_c) in [
        ("__wra1", &eq1_p, r1_eq, 6i64),
        ("__wra2", &eq2_p, r2_eq, 1i64),
        ("__wra3", &eq3_p, r3_eq, 4i64),
    ] {
        let mut q_acc = Poly::zero();
        for _ in 0..8 {
            let mut step_q = Poly::zero();
            for (m, c) in rem.terms() {
                let e = m.powers().get(rv).copied().unwrap_or(0);
                if e >= 2 {
                    let mut np = m.powers().clone();
                    if e == 2 {
                        np.remove(rv);
                    } else {
                        np.insert(rv.to_string(), e - 2);
                    }
                    let mut term = Poly::constant(c / c_int(den_c));
                    for (v, &pe) in &np {
                        term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
                    }
                    step_q = step_q.add(&term, limits).ok()?;
                }
            }
            if step_q.is_zero() {
                break;
            }
            q_acc = q_acc.add(&step_q, limits).ok()?;
            rem = rem.sub(&step_q.mul(eq_p, limits).ok()?, limits).ok()?;
        }
        if !q_acc.is_zero() {
            ideal_terms.push((q_acc.to_expr(), eq_s));
        }
    }
    if !rem.is_zero() {
        return None;
    }
    let scaled_goal = builder.push_step(L0Rule::PolyIdentity {
        target: exp_goal.scale(&c_int(120)).to_expr(),
        base: Some(total),
        ideal_terms,
    });
    let inv_s = builder.push_step(L0Rule::ConstPos(goal_scale));
    let final_s = builder.push_step(L0Rule::MulNonNeg(inv_s, scaled_goal));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(final_s),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Unit-Sum Degree-5 Factor SOS (`a+b+c = 1 |- (a+b)^2*(1+2c)*(2a+3c)*(2b+3c) >= 54*a*b*c`):
/// Exact 2-term SOS identity:
///   `2 * [ (a+b)^2*(a+b+3c)*(2a+3c)*(2b+3c) - 54*a*b*c*(a+b+c)^2 ]`
///   `= (3*c + 2*(a+b)) * [ 4*a*b*(3*c - a - b)^2 + 6*c*(a - b)^2*(3*c + a + b) ] >= 0`!
pub fn prove_unit_sum_deg5_factor_sos(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let s1_m_1 = s1.sub(&Poly::one(), limits).ok()?;
    let (eq_idx, eq_sign) = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (n, d) =
                Poly::rational_from_expr(&Expr::mk_sub(a.lhs.clone(), a.rhs.clone()), limits)
                    .ok()?;
            if d != Poly::one() {
                return None;
            }
            if n == s1_m_1 {
                Some((idx, 1i64))
            } else if n == s1_m_1.neg() {
                Some((idx, -1i64))
            } else {
                None
            }
        })?;

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if gdl != Poly::one() || gdr != Poly::one() {
        return None;
    }
    let goal_target = match problem.goal.op {
        RelOp::Ge => gnl.sub(&gnr, limits).ok()?,
        RelOp::Le => gnr.sub(&gnl, limits).ok()?,
        _ => return None,
    };

    // Match distinguished variable `c = pv[ci]`, pair `(a, b) = (pv[ai], pv[bi])`.
    for ci in 0..3 {
        let ai = (ci + 1) % 3;
        let bi = (ci + 2) % 3;
        let pa = &pv[ai];
        let pb = &pv[bi];
        let pc = &pv[ci];
        let sab = pa.add(pb, limits).ok()?;
        let three_c = pc.scale(&c_int(3));
        let orig_lhs = sab
            .pow(2, limits)
            .ok()?
            .mul(&Poly::one().add(&pc.scale(&c_int(2)), limits).ok()?, limits)
            .ok()?
            .mul(&pa.scale(&c_int(2)).add(&three_c, limits).ok()?, limits)
            .ok()?
            .mul(&pb.scale(&c_int(2)).add(&three_c, limits).ok()?, limits)
            .ok()?;
        let orig_rhs = pa
            .mul(pb, limits)
            .ok()?
            .mul(pc, limits)
            .ok()?
            .scale(&c_int(54));
        if goal_target != orig_lhs.sub(&orig_rhs, limits).ok()? {
            continue;
        }

        let mut builder = CertBuilder::new(limits);
        builder.seed_assumptions(problem);
        let eq_step = builder.push_step(L0Rule::Assume(eq_idx));

        let f_out = three_c.add(&sab.scale(&c_int(2)), limits).ok()?;
        let f_out_pos = builder.prove_pos(&f_out.to_expr())?;
        let four_ab_pos =
            builder.prove_pos(&pa.mul(pb, limits).ok()?.scale(&c_int(4)).to_expr())?;
        let sq1 = builder.push_step(L0Rule::SquareNonNeg(
            three_c.sub(&sab, limits).ok()?.to_expr(),
        ));
        let t1 = builder.push_step(L0Rule::MulNonNeg(four_ab_pos, sq1));

        let six_c_f = pc
            .scale(&c_int(6))
            .mul(&three_c.add(&sab, limits).ok()?, limits)
            .ok()?;
        let six_c_f_pos = builder.prove_pos(&six_c_f.to_expr())?;
        let sq2 = builder.push_step(L0Rule::SquareNonNeg(pa.sub(pb, limits).ok()?.to_expr()));
        let t2 = builder.push_step(L0Rule::MulNonNeg(six_c_f_pos, sq2));
        let sum12 = builder.push_step(L0Rule::AddNonNeg(t1, t2));
        let prod_sos = builder.push_step(L0Rule::MulNonNeg(f_out_pos, sum12));
        let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
            BigInt::from(1),
            BigInt::from(2),
        )));
        let base_s = builder.push_step(L0Rule::MulNonNeg(half, prod_sos));

        // Ideal multiplier: `goal_target - homog_poly = -(a+b)^2*(2a+3c)*(2b+3c)*(s1-1) + 54*abc*(s1+1)*(s1-1)`!
        let q1 = sab
            .pow(2, limits)
            .ok()?
            .mul(&pa.scale(&c_int(2)).add(&three_c, limits).ok()?, limits)
            .ok()?
            .mul(&pb.scale(&c_int(2)).add(&three_c, limits).ok()?, limits)
            .ok()?
            .neg();
        let q2 = orig_rhs
            .mul(&s1.add(&Poly::one(), limits).ok()?, limits)
            .ok()?;
        let q_s1 = q1.add(&q2, limits).ok()?.scale(&c_int(eq_sign));
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
            base: Some(base_s),
            ideal_terms: vec![(q_s1.to_expr(), eq_step)],
        });
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Pure-L0 `a*b*c >= 1 |- a+b+c >= (1+a)/(1+b) + (1+b)/(1+c) + (1+c)/(1+a)` Engine:
/// Uses `(2*a*b + c^2)^3 - 27 = (a*b - c^2)^2*(8*a*b + c^2) + 27*(a*b*c - 1)*(a*b*c + 1) >= 0`
/// and cubic `NonNegSquareDiff` -> `2*a*b + c^2 >= 3` -> `a^2*b + b^2*c + c^2*a >= a + b + c`,
/// then `P = (a+b+c+3)*(a*b*c - 1) + (a^2*b + b^2*c + c^2*a - a - b - c) >= 0`!
pub fn prove_abc_ge_1_cyclic_linear_shift(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let abc = pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?;
    let abc_m_1 = abc.sub(&Poly::one(), limits).ok()?;
    let assump_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            if dl != Poly::one() || dr != Poly::one() {
                return None;
            }
            let d = match a.op {
                RelOp::Ge | RelOp::Gt => nl.sub(&nr, limits).ok()?,
                RelOp::Le | RelOp::Lt => nr.sub(&nl, limits).ok()?,
                _ => return None,
            };
            (d == abc_m_1).then_some(idx)
        })?;

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };

    let s1 = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let cyc_a2b = pv[0]
        .pow(2, limits)
        .ok()?
        .mul(&pv[1], limits)
        .ok()?
        .add(
            &pv[1].pow(2, limits).ok()?.mul(&pv[2], limits).ok()?,
            limits,
        )
        .ok()?
        .add(
            &pv[2].pow(2, limits).ok()?.mul(&pv[0], limits).ok()?,
            limits,
        )
        .ok()?;
    let exp_goal = s1
        .add(&Poly::constant(c_int(3)), limits)
        .ok()?
        .mul(&abc_m_1, limits)
        .ok()?
        .add(&cyc_a2b.sub(&s1, limits).ok()?, limits)
        .ok()?;
    if goal_target != exp_goal {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let abc_ge_1 = builder.push_step(L0Rule::Assume(assump_idx));
    let c27 = builder.push_step(L0Rule::ConstPos(c_int(27)));
    let abc_p_1_pos = builder.prove_pos(&abc.add(&Poly::one(), limits).ok()?.to_expr())?;
    let c27_abc = builder.push_step(L0Rule::MulPos(c27, abc_p_1_pos));
    let t_abc = builder.push_step(L0Rule::MulNonNeg(c27_abc, abc_ge_1));
    let c3_pos = builder.push_step(L0Rule::ConstPos(c_int(3)));

    let mut cyc_acc: Option<usize> = None;
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let ab = pv[i].mul(&pv[j], limits).ok()?;
        let c2 = pv[k].pow(2, limits).ok()?;
        let lhs_lin = ab.scale(&c_int(2)).add(&c2, limits).ok()?;
        let lhs_lin_pos = builder.prove_pos(&lhs_lin.to_expr())?;
        let sq = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&c2, limits).ok()?.to_expr()));
        let w_pos = builder.prove_pos(&ab.scale(&c_int(8)).add(&c2, limits).ok()?.to_expr())?;
        let t1 = builder.push_step(L0Rule::MulNonNeg(sq, w_pos));
        let sum_c = builder.push_step(L0Rule::AddNonNeg(t1, t_abc));
        let cube_diff = lhs_lin
            .pow(3, limits)
            .ok()?
            .sub(&Poly::constant(c_int(27)), limits)
            .ok()?;
        let cube_s = builder.push_step(L0Rule::PolyIdentity {
            target: cube_diff.to_expr(),
            base: Some(sum_c),
            ideal_terms: vec![],
        });
        let lin_ge = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs_lin_pos,
            rhs_nonneg: c3_pos,
            sq_diff: cube_s,
        });
        let vi_pos = builder.prove_pos(&pv[i].to_expr())?;
        let vi_lin = builder.push_step(L0Rule::MulNonNeg(vi_pos, lin_ge));
        cyc_acc = Some(match cyc_acc {
            None => vi_lin,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, vi_lin)),
        });
    }
    let third = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(3),
    )));
    let cyc_ge = builder.push_step(L0Rule::MulNonNeg(third, cyc_acc?));
    let s1_p_3_pos =
        builder.prove_pos(&s1.add(&Poly::constant(c_int(3)), limits).ok()?.to_expr())?;
    let head_ge = builder.push_step(L0Rule::MulNonNeg(s1_p_3_pos, abc_ge_1));
    let total = builder.push_step(L0Rule::AddNonNeg(head_ge, cyc_ge));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 4-Var Cyclic Cube Product (`(a+b)^3*(b+c)^3*(c+d)^3*(d+a)^3 >= 16*a^2*b^2*c^2*d^2*(a+b+c+d)^4`):
/// Let `u = a+c, v = b+d, p = a*c, q = b*d`.
/// 1. `(a+b)*(b+c)*(c+d)*(d+a) = (p*v + q*u)*(u + v) + (p - q)^2 >= (p*v + q*u)*(u + v)`.
/// 2. `(p*v + q*u)^3 - 16*p^2*q^2*(u + v) = (p*v + q*u)*(p*v - q*u)^2 + 4*p^2*q*u*(b - d)^2 + 4*p*q^2*v*(a - c)^2 >= 0`!
pub fn prove_4var_cyclic_cube_prod(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 4 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv: Vec<Poly> = problem.variables.iter().map(Poly::var).collect();
    let s4 = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .add(&pv[2], limits)
        .ok()?
        .add(&pv[3], limits)
        .ok()?;
    let prod4 = pv[0]
        .add(&pv[1], limits)
        .ok()?
        .mul(&pv[1].add(&pv[2], limits).ok()?, limits)
        .ok()?
        .mul(&pv[2].add(&pv[3], limits).ok()?, limits)
        .ok()?
        .mul(&pv[3].add(&pv[0], limits).ok()?, limits)
        .ok()?;
    let abcd = pv[0]
        .mul(&pv[1], limits)
        .ok()?
        .mul(&pv[2], limits)
        .ok()?
        .mul(&pv[3], limits)
        .ok()?;
    let exp_lhs = prod4.pow(3, limits).ok()?;
    let exp_rhs = abcd
        .pow(2, limits)
        .ok()?
        .mul(&s4.pow(4, limits).ok()?, limits)
        .ok()?
        .scale(&c_int(16));
    let exp_goal = exp_lhs.sub(&exp_rhs, limits).ok()?;

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    if gdl != Poly::one() || gdr != Poly::one() {
        return None;
    }
    let goal_target = match problem.goal.op {
        RelOp::Ge => gnl.sub(&gnr, limits).ok()?,
        RelOp::Le => gnr.sub(&gnl, limits).ok()?,
        _ => return None,
    };
    if goal_target != exp_goal {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let u = pv[0].add(&pv[2], limits).ok()?;
    let v = pv[1].add(&pv[3], limits).ok()?;
    let p = pv[0].mul(&pv[2], limits).ok()?;
    let q = pv[1].mul(&pv[3], limits).ok()?;
    let pv_qu = p
        .mul(&v, limits)
        .ok()?
        .add(&q.mul(&u, limits).ok()?, limits)
        .ok()?;
    let pv_qu_pos = builder.prove_pos(&pv_qu.to_expr())?;
    let base_prod = pv_qu.mul(&s4, limits).ok()?;

    // 1. `prod4^3 - base_prod^3 = (p - q)^2 * (prod4^2 + prod4*base_prod + base_prod^2) >= 0`!
    let sq_pq = builder.push_step(L0Rule::SquareNonNeg(p.sub(&q, limits).ok()?.to_expr()));
    let geom3 = geom_sum_poly(&prod4, &base_prod, 3, limits)?;
    let geom3_pos = prove_geom_sum_pos(&mut builder, &prod4, &base_prod, 3, &geom3)?;
    let part1 = builder.push_step(L0Rule::MulNonNeg(sq_pq, geom3_pos));

    // 2. `(p*v + q*u)^3 - 16*p^2*q^2*(u+v) = (p*v+q*u)*(p*v-q*u)^2 + 4*p^2*q*u*(b-d)^2 + 4*p*q^2*v*(a-c)^2 >= 0`!
    let sq_pvqu = builder.push_step(L0Rule::SquareNonNeg(
        p.mul(&v, limits)
            .ok()?
            .sub(&q.mul(&u, limits).ok()?, limits)
            .ok()?
            .to_expr(),
    ));
    let t_a = builder.push_step(L0Rule::MulNonNeg(pv_qu_pos, sq_pvqu));
    let w_bd = p
        .pow(2, limits)
        .ok()?
        .mul(&q, limits)
        .ok()?
        .mul(&u, limits)
        .ok()?
        .scale(&c_int(4));
    let w_bd_pos = builder.prove_pos(&w_bd.to_expr())?;
    let sq_bd = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[3], limits).ok()?.to_expr(),
    ));
    let t_b = builder.push_step(L0Rule::MulNonNeg(w_bd_pos, sq_bd));
    let w_ac = p
        .mul(&q.pow(2, limits).ok()?, limits)
        .ok()?
        .mul(&v, limits)
        .ok()?
        .scale(&c_int(4));
    let w_ac_pos = builder.prove_pos(&w_ac.to_expr())?;
    let sq_ac = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let t_c = builder.push_step(L0Rule::MulNonNeg(w_ac_pos, sq_ac));
    let t_ab = builder.push_step(L0Rule::AddNonNeg(t_a, t_b));
    let t_abc = builder.push_step(L0Rule::AddNonNeg(t_ab, t_c));

    let s4_3_pos = builder.prove_pos(&s4.pow(3, limits).ok()?.to_expr())?;
    let part2 = builder.push_step(L0Rule::MulNonNeg(s4_3_pos, t_abc));
    let total = builder.push_step(L0Rule::AddNonNeg(part1, part2));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(total),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 2-Var Quadratic Shift Product (`(a^2 + b + 3/4)*(b^2 + a + 3/4) >= (2a + 1/2)*(2b + 1/2)`):
/// `a^2 + b + 3/4 = (a - 1/2)^2 + (a + b + 1/2)` and `(a + b + 1/2)^2 - (2a + 1/2)*(2b + 1/2) = (a - b)^2 >= 0`!
pub fn prove_2var_quad_shift_prod(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 2 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let pa = Poly::var(&problem.variables[0]);
    let pb = Poly::var(&problem.variables[1]);
    let half_r = BigRational::new(BigInt::from(1), BigInt::from(2));
    let three_qtr = BigRational::new(BigInt::from(3), BigInt::from(4));
    let fa = pa
        .pow(2, limits)
        .ok()?
        .add(&pb, limits)
        .ok()?
        .add(&Poly::constant(three_qtr.clone()), limits)
        .ok()?;
    let fb = pb
        .pow(2, limits)
        .ok()?
        .add(&pa, limits)
        .ok()?
        .add(&Poly::constant(three_qtr), limits)
        .ok()?;
    let ga = pa
        .scale(&BigRational::from_integer(BigInt::from(2)))
        .add(&Poly::constant(half_r.clone()), limits)
        .ok()?;
    let gb = pb
        .scale(&BigRational::from_integer(BigInt::from(2)))
        .add(&Poly::constant(half_r.clone()), limits)
        .ok()?;
    let exp_diff = fa
        .mul(&fb, limits)
        .ok()?
        .sub(&ga.mul(&gb, limits).ok()?, limits)
        .ok()?;

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let den_c = gdl.mul(&gdr, limits).ok()?.as_constant()?.clone();
    if goal_target != exp_diff.scale(&den_c) {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let mid = pa
        .add(&pb, limits)
        .ok()?
        .add(&Poly::constant(half_r.clone()), limits)
        .ok()?;
    let mid_pos = builder.prove_pos(&mid.to_expr())?;
    let sq_a = builder.push_step(L0Rule::SquareNonNeg(
        pa.sub(&Poly::constant(half_r.clone()), limits)
            .ok()?
            .to_expr(),
    ));
    let sq_b = builder.push_step(L0Rule::SquareNonNeg(
        pb.sub(&Poly::constant(half_r), limits).ok()?.to_expr(),
    ));
    let sq_ab = builder.push_step(L0Rule::SquareNonNeg(pa.sub(&pb, limits).ok()?.to_expr()));
    let t1 = builder.push_step(L0Rule::MulNonNeg(sq_a, sq_b));
    let sq_ab_sum = builder.push_step(L0Rule::AddNonNeg(sq_a, sq_b));
    let t2 = builder.push_step(L0Rule::MulNonNeg(mid_pos, sq_ab_sum));
    let s12 = builder.push_step(L0Rule::AddNonNeg(t1, t2));
    let sum_all = builder.push_step(L0Rule::AddNonNeg(s12, sq_ab));
    let sc = builder.push_step(L0Rule::ConstPos(den_c));
    let scaled = builder.push_step(L0Rule::MulNonNeg(sc, sum_all));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(scaled),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 `abc >= 1 |- (a + 1/(a+1))*(b + 1/(b+1))*(c + 1/(c+1)) >= 27/8` Engine:
/// Uses `4*(a^2 + a + 1)^2 - 9*a*(a + 1)^2 = (a - 1)^2*(4*a^2 + 7*a + 4) >= 0` for each factor,
/// multiplies all 3 to obtain `64*prod(a^2+a+1)^2 >= 729*abc*prod(a+1)^2 >= 729*prod(a+1)^2`,
/// then applies `NonNegSquareDiff`!
pub fn prove_abc_ge_1_recip_prod_27_8(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let abc = pv[0].mul(&pv[1], limits).ok()?.mul(&pv[2], limits).ok()?;
    let abc_m_1 = abc.sub(&Poly::one(), limits).ok()?;
    let assump_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            if dl != Poly::one() || dr != Poly::one() {
                return None;
            }
            let d = match a.op {
                RelOp::Ge | RelOp::Gt => nl.sub(&nr, limits).ok()?,
                RelOp::Le | RelOp::Lt => nr.sub(&nl, limits).ok()?,
                _ => return None,
            };
            (d == abc_m_1).then_some(idx)
        })?;

    let mut prod_num = Poly::one();
    let mut prod_den = Poly::one();
    for p in &pv {
        prod_num = prod_num
            .mul(
                &p.pow(2, limits)
                    .ok()?
                    .add(p, limits)
                    .ok()?
                    .add(&Poly::one(), limits)
                    .ok()?,
                limits,
            )
            .ok()?;
        prod_den = prod_den
            .mul(&p.add(&Poly::one(), limits).ok()?, limits)
            .ok()?;
    }
    let exp_goal = prod_num
        .scale(&c_int(8))
        .sub(&prod_den.scale(&c_int(27)), limits)
        .ok()?;
    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let goal_scale = if goal_target == exp_goal {
        c_int(1)
    } else if goal_target.scale(&c_int(8)) == exp_goal {
        BigRational::new(BigInt::from(1), BigInt::from(8))
    } else {
        return None;
    };

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let abc_ge_1 = builder.push_step(L0Rule::Assume(assump_idx));

    // Prove `4*(v^2+v+1)^2 >= 9*v*(v+1)^2` for each `v`, then chain product!
    let mut fac_lhs = Vec::with_capacity(3);
    let mut fac_rhs = Vec::with_capacity(3);
    let mut fac_steps = Vec::with_capacity(3);
    for p in &pv {
        let fl = p
            .pow(2, limits)
            .ok()?
            .add(p, limits)
            .ok()?
            .add(&Poly::one(), limits)
            .ok()?
            .pow(2, limits)
            .ok()?
            .scale(&c_int(4));
        let fr = p
            .mul(
                &p.add(&Poly::one(), limits).ok()?.pow(2, limits).ok()?,
                limits,
            )
            .ok()?
            .scale(&c_int(9));
        let sq = builder.push_step(L0Rule::SquareNonNeg(
            p.sub(&Poly::one(), limits).ok()?.to_expr(),
        ));
        let q = p
            .pow(2, limits)
            .ok()?
            .scale(&c_int(4))
            .add(&p.scale(&c_int(7)), limits)
            .ok()?
            .add(&Poly::constant(c_int(4)), limits)
            .ok()?;
        let q_pos = builder.prove_pos(&q.to_expr())?;
        let pr = builder.push_step(L0Rule::MulNonNeg(sq, q_pos));
        let fs = builder.push_step(L0Rule::PolyIdentity {
            target: fl.sub(&fr, limits).ok()?.to_expr(),
            base: Some(pr),
            ideal_terms: vec![],
        });
        fac_lhs.push(fl);
        fac_rhs.push(fr);
        fac_steps.push(fs);
    }

    let mut cur_l = fac_lhs[0].clone();
    let mut cur_r = fac_rhs[0].clone();
    let mut cur_s = fac_steps[0];
    for i in 1..3 {
        let fl_pos = builder.prove_pos(&fac_lhs[i].to_expr())?;
        let cr_pos = builder.prove_pos(&cur_r.to_expr())?;
        let t1 = builder.push_step(L0Rule::MulNonNeg(cur_s, fl_pos));
        let t2 = builder.push_step(L0Rule::MulNonNeg(cr_pos, fac_steps[i]));
        let sm = builder.push_step(L0Rule::AddNonNeg(t1, t2));
        cur_l = cur_l.mul(&fac_lhs[i], limits).ok()?;
        cur_r = cur_r.mul(&fac_rhs[i], limits).ok()?;
        cur_s = builder.push_step(L0Rule::PolyIdentity {
            target: cur_l.sub(&cur_r, limits).ok()?.to_expr(),
            base: Some(sm),
            ideal_terms: vec![],
        });
    }

    // Add `729 * prod(v+1)^2 * (abc - 1) >= 0`!
    let c729_pd2 = prod_den.pow(2, limits).ok()?.scale(&c_int(729));
    let c729_pd2_pos = builder.prove_pos(&c729_pd2.to_expr())?;
    let tail_s = builder.push_step(L0Rule::MulNonNeg(c729_pd2_pos, abc_ge_1));
    let sum_sq = builder.push_step(L0Rule::AddNonNeg(cur_s, tail_s));
    let eight_pn = prod_num.scale(&c_int(8));
    let c27_pd = prod_den.scale(&c_int(27));
    let sq_diff = builder.push_step(L0Rule::PolyIdentity {
        target: eight_pn
            .pow(2, limits)
            .ok()?
            .sub(&c27_pd.pow(2, limits).ok()?, limits)
            .ok()?
            .to_expr(),
        base: Some(sum_sq),
        ideal_terms: vec![],
    });
    let eight_pn_pos = builder.prove_pos(&eight_pn.to_expr())?;
    let c27_pd_pos = builder.prove_pos(&c27_pd.to_expr())?;
    let lin_s = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg: eight_pn_pos,
        rhs_nonneg: c27_pd_pos,
        sq_diff,
    });
    let concl = if goal_scale == c_int(1) {
        lin_s
    } else {
        let sc = builder.push_step(L0Rule::ConstPos(goal_scale));
        let ms = builder.push_step(L0Rule::MulNonNeg(sc, lin_s));
        builder.push_step(L0Rule::PolyIdentity {
            target: goal_target.to_expr(),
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
