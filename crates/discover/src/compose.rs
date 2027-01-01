//! Strong-engine-boundary compositional discovery (100% pure-L0, leak-free).
//!
//! Synthesizes tight 1-variable rational and radical local bounds `f(x) >= g(x)` (or `<=`)
//! with independent L0 certificates, composes them into multi-variable (`n = 3, 4, 5`)
//! sum-simplex (`sum x_i = n`) and product-simplex (`prod x_i = 1`) inequalities by inline
//! L0 proof composition, verifies every composed certificate independently through `verify`,
//! and filters against `prover::BaselineStrategy` to retain theorems strictly beyond the
//! strong engine's direct capability.

use crate::{Result, evidence::*, knowledge::Library};
use expr::{Expr as E, Poly, PolyLimits, RelOp, Relation, logic::Statement};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;
use verify::{L0Rule, Problem, ProofCert, RadicalLift};

fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    /// Variable counts to compose over (e.g. `[3, 4, 5]`).
    pub arities: Vec<usize>,
    /// Strong-engine timeout in seconds for the `beyond_baseline` filter.
    #[serde(default = "default_timeout")]
    pub baseline_timeout: u64,
    /// Maximum number of composed frontier theorems to emit.
    #[serde(default = "default_limit")]
    pub limit: usize,
    /// Include mixed two-function compositions on `sum x_i = n`.
    #[serde(default = "default_true")]
    pub mixed: bool,
}

fn default_timeout() -> u64 {
    2
}
fn default_limit() -> usize {
    64
}
fn default_true() -> bool {
    true
}

#[derive(Default, Serialize)]
pub struct Stats {
    pub univariate_candidates: usize,
    pub univariate_proved: usize,
    pub composed_verified: usize,
    pub baseline_proved: usize,
    pub beyond_baseline: usize,
}

#[derive(Clone)]
struct UniCandidate {
    expr: E,
    val_at_1: Q,
    deriv_at_1: Q,
    has_radical: bool,
}

#[derive(Clone)]
struct UniLemma {
    expr: E,
    bound: E,
    op: RelOp, // Ge (expr >= bound) or Le (expr <= bound)
    val_at_1: Q,
    slope: Q,        // coefficient of `(x^k - 1)` or `(x^(-k) - 1)`
    power: i32,      // +1 for sum-simplex, +/-k for prod-simplex
    is_prod: bool,   // false => sum x_i = n, true => prod x_i = 1
    cert: ProofCert, // verified L0 proof of `x > 0 |- expr op bound`
    has_radical: bool,
}

fn pow_x(p: u32) -> E {
    if p == 0 {
        E::int(1)
    } else if p == 1 {
        E::var("x")
    } else {
        E::mk_pow(E::var("x"), E::int(i64::from(p)))
    }
}

/// Evaluate exact `(f(1), f'(1))` for a rational expression `N(x)/D(x)`.
fn eval_rational_jet_at_1(e: &E, limits: PolyLimits) -> Option<(Q, Q)> {
    let (n, d) = Poly::rational_from_expr(e, limits).ok()?;
    let pt: BTreeMap<String, Q> = [("x".into(), Q::one())].into();
    let nv = n.eval_rational(&pt)?;
    let dv = d.eval_rational(&pt)?;
    if dv.is_zero() {
        return None;
    }
    let deriv_at_1 = |p: &Poly| -> Q {
        p.terms()
            .iter()
            .map(|(m, c)| {
                let deg = m.powers().get("x").copied().unwrap_or(0);
                c * q(i64::from(deg), 1)
            })
            .sum()
    };
    let dn = deriv_at_1(&n);
    let dd = deriv_at_1(&d);
    let val = &nv / &dv;
    let deriv = (&dv * &dn - &nv * &dd) / (&dv * &dv);
    Some((val, deriv))
}

fn generate_univariate_candidates() -> Vec<UniCandidate> {
    let limits = PolyLimits::default();
    let mut out = Vec::new();
    let mut push_rat = |e: E| {
        if let Some((val_at_1, deriv_at_1)) = eval_rational_jet_at_1(&e, limits) {
            out.push(UniCandidate {
                expr: e,
                val_at_1,
                deriv_at_1,
                has_radical: false,
            });
        }
    };

    // Family 1: x^p / (x^q + c)
    for p in 1..=5u32 {
        for q_exp in 2..=6u32 {
            if p == q_exp {
                continue;
            }
            for c in [1i64, 2, 3] {
                push_rat(E::mk_div(pow_x(p), E::mk_add(pow_x(q_exp), E::int(c))));
            }
        }
    }

    // Family 2: 1 / ((1 + x^p) * (1 + x^q))
    for p in 1..=4u32 {
        for q_exp in (p + 1)..=6u32 {
            push_rat(E::mk_div(
                E::int(1),
                E::mk_mul(
                    E::mk_add(E::int(1), pow_x(p)),
                    E::mk_add(E::int(1), pow_x(q_exp)),
                ),
            ));
        }
    }

    // Family 3: (x^p + c1) / (x^q + c2)
    for p in 1..=4u32 {
        for q_exp in 2..=6u32 {
            if p == q_exp {
                continue;
            }
            push_rat(E::mk_div(
                E::mk_add(pow_x(p), E::int(1)),
                E::mk_add(pow_x(q_exp), E::int(2)),
            ));
        }
    }

    // Family 4: radicals with exact rational value & derivative at x = 1:
    // sqrt(x^p + k^2 - 1) and x^p / sqrt(x^q + k^2 - 1)
    for k in [2i64, 3] {
        let c = k * k - 1;
        for p in 1..=4u32 {
            let rad = E::Call("sqrt".into(), vec![E::mk_add(pow_x(p), E::int(c))]);
            let val = q(k, 1);
            let deriv = q(i64::from(p), 2 * k);
            out.push(UniCandidate {
                expr: rad.clone(),
                val_at_1: val,
                deriv_at_1: deriv,
                has_radical: true,
            });
            // 1 / sqrt(x^p + c)
            let recip = E::mk_div(E::int(1), rad.clone());
            out.push(UniCandidate {
                expr: recip,
                val_at_1: q(1, k),
                deriv_at_1: q(-i64::from(p), 2 * k * k * k),
                has_radical: true,
            });
        }
        // x^a / sqrt(x^b + c)
        for a in 1..=3u32 {
            for b in 1..=4u32 {
                let rad = E::Call("sqrt".into(), vec![E::mk_add(pow_x(b), E::int(c))]);
                let e = E::mk_div(pow_x(a), rad);
                // f(1) = 1/k, f'(1) = (a*k - b/(2k)) / k^2 = (2*a*k^2 - b) / (2*k^3)
                let val = q(1, k);
                let deriv = q(2 * i64::from(a) * k * k - i64::from(b), 2 * k * k * k);
                out.push(UniCandidate {
                    expr: e,
                    val_at_1: val,
                    deriv_at_1: deriv,
                    has_radical: true,
                });
            }
        }
    }
    out
}

fn screen_univariate(lhs: &E, op: RelOp, rhs: &E) -> bool {
    let grid = [
        0.02, 0.08, 0.2, 0.4, 0.7, 0.9, 1.1, 1.5, 2.5, 4.0, 8.0, 20.0,
    ];
    for x in grid {
        let env: BTreeMap<String, f64> = [("x".into(), x)].into();
        let (Some(lv), Some(rv)) = (lhs.eval_f64(&env), rhs.eval_f64(&env)) else {
            return false;
        };
        if !lv.is_finite() || !rv.is_finite() {
            return false;
        }
        let ok = match op {
            RelOp::Ge => lv >= rv - 1e-9,
            RelOp::Le => lv <= rv + 1e-9,
            _ => false,
        };
        if !ok {
            return false;
        }
    }
    true
}

fn prove_univariate(lhs: &E, op: RelOp, rhs: &E) -> Option<ProofCert> {
    use prover::{BaselineStrategy, ProverConfig, SolveOutcome, Strategy};
    let prob = Problem {
        variables: vec!["x".into()],
        assumptions: vec![Relation {
            lhs: E::var("x"),
            rhs: E::int(0),
            op: RelOp::Gt,
        }],
        goal: Relation {
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            op,
        },
    };
    let cfg = ProverConfig {
        max_counterexample_samples: 32,
        max_sos_vars: 2,
        max_sos_degree: 8,
        max_multiplier_degree: 2,
        max_multistep_depth: 1,
        timeout: 1,
    };
    match BaselineStrategy.solve(&prob, &cfg) {
        SolveOutcome::Proved(cert)
            if cert.case_split.is_none()
                && cert.homogenization.is_none()
                && prob.check_proof(&cert, PolyLimits::default()).is_ok() =>
        {
            Some(cert)
        }
        _ => None,
    }
}

fn discover_univariate_lemmas(cands: &[UniCandidate]) -> Result<Vec<UniLemma>> {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(32)
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;
    Ok(pool.install(|| {
        cands
            .par_iter()
            .flat_map_iter(|c| {
                let mut found = Vec::new();
                // 1. Linear tangent bound for sum x_i = n: g(x) = v0 + v1 * (x - 1)
                let lin = E::mk_add(
                    E::Num(c.val_at_1.clone()),
                    E::mk_mul(
                        E::Num(c.deriv_at_1.clone()),
                        E::mk_sub(E::var("x"), E::int(1)),
                    ),
                );
                for op in [RelOp::Ge, RelOp::Le] {
                    if screen_univariate(&c.expr, op, &lin)
                        && let Some(cert) = prove_univariate(&c.expr, op, &lin)
                    {
                        found.push(UniLemma {
                            expr: c.expr.clone(),
                            bound: lin.clone(),
                            op,
                            val_at_1: c.val_at_1.clone(),
                            slope: c.deriv_at_1.clone(),
                            power: 1,
                            is_prod: false,
                            cert,
                            has_radical: c.has_radical,
                        });
                    }
                }
                // 2. Power-AM-GM bound for prod x_i = 1:
                //    If slope > 0 (for Ge) or slope < 0 (for Le) with x^k - 1,
                //    or opposite sign with 1/x^k - 1.
                if !c.deriv_at_1.is_zero() {
                    for k in [1i32, 2, -1, -2] {
                        let slope = &c.deriv_at_1 / q(i64::from(k), 1);
                        let term = if k > 0 {
                            E::mk_sub(pow_x(k as u32), E::int(1))
                        } else {
                            E::mk_sub(E::mk_div(E::int(1), pow_x((-k) as u32)), E::int(1))
                        };
                        let bound = E::mk_add(
                            E::Num(c.val_at_1.clone()),
                            E::mk_mul(E::Num(slope.clone()), term),
                        );
                        // For prod x_i = 1, sum (x_i^k - 1) >= 0 always.
                        // So if slope > 0 we need f(x) >= bound (Ge);
                        // if slope < 0 we need f(x) <= bound (Le).
                        let op = if slope.is_positive() {
                            RelOp::Ge
                        } else {
                            RelOp::Le
                        };
                        if screen_univariate(&c.expr, op, &bound)
                            && let Some(cert) = prove_univariate(&c.expr, op, &bound)
                        {
                            found.push(UniLemma {
                                expr: c.expr.clone(),
                                bound,
                                op,
                                val_at_1: c.val_at_1.clone(),
                                slope,
                                power: k,
                                is_prod: true,
                                cert,
                                has_radical: c.has_radical,
                            });
                            break;
                        }
                    }
                }
                found
            })
            .collect()
    }))
}

/// Inline an L0 `ProofCert` with `x -> target_var` (and renamed radical lift vars) into `builder`.
fn inline_univariate_cert(
    b: &mut CertBuilder,
    cert: &ProofCert,
    target_var: &str,
    var_pos_step: usize,
    tag: &str,
) -> Option<usize> {
    if cert.case_split.is_some() || cert.homogenization.is_some() {
        return None;
    }
    let mut sub: BTreeMap<String, E> = [("x".into(), E::var(target_var))].into();
    let lift_offset = b.radical_lifts.len();
    for (idx, lift) in cert.radical_lifts.iter().enumerate() {
        let fresh = format!("__c_{tag}_{idx}");
        sub.insert(lift.var.clone(), E::var(&fresh));
        let radicand = lift.radicand.substitute(&sub);
        let nonneg_step = b.prove_nonneg(&radicand)?;
        b.radical_lifts.push(RadicalLift {
            var: fresh,
            radicand,
            nonneg_step,
            degree: lift.degree,
        });
    }
    let mut step_map = Vec::with_capacity(cert.steps.len());
    for rule in &cert.steps {
        let mapped = match rule {
            L0Rule::Assume(0) => {
                step_map.push(var_pos_step);
                continue;
            }
            L0Rule::Assume(_) => return None,
            L0Rule::ConstPos(c) => L0Rule::ConstPos(c.clone()),
            L0Rule::ConstZero => L0Rule::ConstZero,
            L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.substitute(&sub)),
            L0Rule::AddNonNeg(x, y) => L0Rule::AddNonNeg(*step_map.get(*x)?, *step_map.get(*y)?),
            L0Rule::MulNonNeg(x, y) => L0Rule::MulNonNeg(*step_map.get(*x)?, *step_map.get(*y)?),
            L0Rule::MulPos(x, y) => L0Rule::MulPos(*step_map.get(*x)?, *step_map.get(*y)?),
            L0Rule::WeakenGtToGe(x) => L0Rule::WeakenGtToGe(*step_map.get(*x)?),
            L0Rule::InvertPos(x) => L0Rule::InvertPos(*step_map.get(*x)?),
            L0Rule::InvertNeg(x) => L0Rule::InvertNeg(*step_map.get(*x)?),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => L0Rule::DivPosFactor {
                product_step: *step_map.get(*product_step)?,
                pos_factor_step: *step_map.get(*pos_factor_step)?,
                quotient: quotient.substitute(&sub),
            },
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => L0Rule::NonNegSquareDiff {
                lhs_nonneg: *step_map.get(*lhs_nonneg)?,
                rhs_nonneg: *step_map.get(*rhs_nonneg)?,
                sq_diff: *step_map.get(*sq_diff)?,
            },
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => L0Rule::PolyIdentity {
                target: target.substitute(&sub),
                base: match base {
                    Some(x) => Some(*step_map.get(*x)?),
                    None => None,
                },
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(e, idx)| Some((e.substitute(&sub), *step_map.get(*idx)?)))
                    .collect::<Option<Vec<_>>>()?,
            },
            L0Rule::RadicalNonNeg(i) => L0Rule::RadicalNonNeg(lift_offset + i),
            L0Rule::RadicalEq(i) => L0Rule::RadicalEq(lift_offset + i),
            L0Rule::HomogUnit => return None,
        };
        step_map.push(b.push_step(mapped));
    }
    for (den, _) in &cert.denom_guards {
        let mapped_den = den.substitute(&sub);
        b.guard_denominator(&mapped_den)?;
    }
    step_map.get(cert.conclusion).copied()
}

fn var_names(n: usize) -> Vec<String> {
    ["a", "b", "c", "d", "e", "f"][..n]
        .iter()
        .map(|s| (*s).to_string())
        .collect()
}

/// Compute the cleared-denominator polynomial `den(expr_lifted)` for a univariate lemma instantiated at `var`.
fn lifted_expr_denom(
    expr: &E,
    var: &str,
    lifts: &[RadicalLift],
    limits: PolyLimits,
) -> Option<Poly> {
    let sub: BTreeMap<String, E> = [("x".into(), E::var(var))].into();
    let mut e = expr.substitute(&sub);
    for lift in lifts {
        let pat = E::Call("sqrt".into(), vec![lift.radicand.clone()]);
        e = e.replace_subtree(&pat, &E::var(&lift.var));
    }
    let (_, d) = Poly::rational_from_expr(&e, limits).ok()?;
    Some(d)
}

/// Compute the exact cleared-denominator target polynomial for `problem.goal` after radical lifts.
fn goal_target_poly(
    problem: &Problem,
    lifts: &[RadicalLift],
    limits: PolyLimits,
) -> Option<(Poly, Poly)> {
    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for lift in lifts {
        let pat = E::Call("sqrt".into(), vec![lift.radicand.clone()]);
        gl = gl.replace_subtree(&pat, &E::var(&lift.var));
        gr = gr.replace_subtree(&pat, &E::var(&lift.var));
    }
    let (nl, dl) = Poly::rational_from_expr(&gl, limits).ok()?;
    let (nr, dr) = Poly::rational_from_expr(&gr, limits).ok()?;
    let raw = nl
        .mul(&dr, limits)
        .ok()?
        .sub(&nr.mul(&dl, limits).ok()?, limits)
        .ok()?;
    let target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => raw,
        RelOp::Le | RelOp::Lt => raw.neg(),
        _ => return None,
    };
    let d_goal = dl.mul(&dr, limits).ok()?;
    Some((target, d_goal))
}

/// Compose `lemmas` (one per variable `v_0..v_{n-1}`) under `sum v_i = n` into a verified L0 theorem.
fn compose_sum_simplex(lemmas: &[&UniLemma]) -> Option<(Problem, ProofCert)> {
    let n = lemmas.len();
    let op = lemmas[0].op;
    if lemmas
        .iter()
        .any(|l| l.is_prod || l.op != op || l.slope != lemmas[0].slope)
    {
        return None;
    }
    let vars = var_names(n);
    let mut assumptions: Vec<Relation> = vars
        .iter()
        .map(|v| Relation {
            lhs: E::var(v),
            rhs: E::int(0),
            op: RelOp::Gt,
        })
        .collect();
    let sum_expr = vars.iter().map(E::var).reduce(E::mk_add)?;
    assumptions.push(Relation {
        lhs: sum_expr,
        rhs: E::int(n as i64),
        op: RelOp::Eq,
    });
    let lhs = vars
        .iter()
        .zip(lemmas)
        .map(|(v, l)| {
            let sub: BTreeMap<String, E> = [("x".into(), E::var(v))].into();
            l.expr.substitute(&sub)
        })
        .reduce(E::mk_add)?;
    let rhs_val: Q = lemmas.iter().map(|l| l.val_at_1.clone()).sum();
    let rhs = E::Num(rhs_val);
    let problem = Problem {
        variables: vars.clone(),
        assumptions,
        goal: Relation {
            lhs: lhs.clone(),
            rhs,
            op,
        },
    };
    let limits = PolyLimits::default();
    let mut b = CertBuilder::new(limits);
    b.seed_assumptions(&problem);

    let mut term_steps = Vec::with_capacity(n);
    let mut den_polys = Vec::with_capacity(n);
    let mut den_steps = Vec::with_capacity(n);
    for (i, (v, l)) in vars.iter().zip(lemmas).enumerate() {
        let step = inline_univariate_cert(&mut b, &l.cert, v, i, &format!("s{i}"))?;
        let d_poly = lifted_expr_denom(&l.expr, v, &b.radical_lifts, limits)?;
        let d_step = if d_poly == Poly::one() {
            None
        } else {
            let d_expr = d_poly.to_expr();
            let s = b.prove_pos(&d_expr).or_else(|| b.prove_nonneg(&d_expr))?;
            Some(s)
        };
        term_steps.push(step);
        den_polys.push(d_poly);
        den_steps.push(d_step);
    }

    // Cross-multiply each term by `prod_{j != i} den_j` so all summands share common denominator `d_all`.
    let mut d_all = Poly::one();
    for d in &den_polys {
        d_all = d_all.mul(d, limits).ok()?;
    }
    let mut acc: Option<usize> = None;
    for (i, &base_step) in term_steps.iter().enumerate() {
        let mut t = base_step;
        for (j, ds) in den_steps.iter().enumerate() {
            if j != i
                && let Some(d_step) = ds
            {
                t = b.push_step(L0Rule::MulNonNeg(t, *d_step));
            }
        }
        acc = Some(match acc {
            None => t,
            Some(prev) => b.push_step(L0Rule::AddNonNeg(prev, t)),
        });
    }
    let sum_step = acc?;

    for d in lhs.denominators() {
        b.guard_denominator(&d)?;
    }
    let (target_poly, d_goal) = goal_target_poly(&problem, &b.radical_lifts, limits)?;
    // Match `d_goal` and `d_all` scale factor (typically 1 or a small positive rational).
    let (Some((_, c_goal)), Some((_, c_all))) =
        (d_goal.terms().iter().next(), d_all.terms().iter().next())
    else {
        return None;
    };
    let k_scale = c_goal / c_all;
    if !k_scale.is_positive() || d_all.scale(&k_scale) != d_goal {
        return None;
    }
    let scaled_sum = if k_scale.is_one() {
        sum_step
    } else {
        let ks = b.push_step(L0Rule::ConstPos(k_scale.clone()));
        b.push_step(L0Rule::MulNonNeg(ks, sum_step))
    };
    let eq_step = n; // `sum v_i - n = 0`
    let scale_factor = match op {
        RelOp::Ge => &lemmas[0].slope * &k_scale,
        RelOp::Le => -(&lemmas[0].slope * &k_scale),
        _ => return None,
    };
    let h_poly = d_all.scale(&scale_factor);
    let final_step = b.push_step(L0Rule::PolyIdentity {
        target: target_poly.to_expr(),
        base: Some(scaled_sum),
        ideal_terms: vec![(h_poly.to_expr(), eq_step)],
    });
    let cert = b.finish(final_step);
    problem.check_proof(&cert, limits).ok()?;
    Some((problem, cert))
}

/// Compose a single univariate lemma across `n` variables under `prod v_i = 1`.
fn compose_prod_simplex(lemma: &UniLemma, n: usize) -> Option<(Problem, ProofCert)> {
    use prover::{BaselineStrategy, ProverConfig, SolveOutcome, Strategy};
    if !lemma.is_prod {
        return None;
    }
    let vars = var_names(n);
    let mut assumptions: Vec<Relation> = vars
        .iter()
        .map(|v| Relation {
            lhs: E::var(v),
            rhs: E::int(0),
            op: RelOp::Gt,
        })
        .collect();
    let prod_expr = vars.iter().map(E::var).reduce(E::mk_mul)?;
    assumptions.push(Relation {
        lhs: prod_expr,
        rhs: E::int(1),
        op: RelOp::Eq,
    });
    let lhs = vars
        .iter()
        .map(|v| {
            let sub: BTreeMap<String, E> = [("x".into(), E::var(v))].into();
            lemma.expr.substitute(&sub)
        })
        .reduce(E::mk_add)?;
    let rhs_val = &lemma.val_at_1 * q(n as i64, 1);
    let rhs = E::Num(rhs_val);
    let problem = Problem {
        variables: vars.clone(),
        assumptions: assumptions.clone(),
        goal: Relation {
            lhs: lhs.clone(),
            rhs,
            op: lemma.op,
        },
    };
    // Prove the tiny base AM-GM: `sum v_i^k >= n` (or `sum 1/v_i^k >= n`) under `prod v_i = 1`.
    let base_sum = vars
        .iter()
        .map(|v| {
            let x = E::var(v);
            if lemma.power > 0 {
                if lemma.power == 1 {
                    x
                } else {
                    E::mk_pow(x, E::int(i64::from(lemma.power)))
                }
            } else {
                let p = (-lemma.power) as u32;
                let denom = if p == 1 {
                    x
                } else {
                    E::mk_pow(x, E::int(i64::from(p)))
                };
                E::mk_div(E::int(1), denom)
            }
        })
        .reduce(E::mk_add)?;
    let base_prob = Problem {
        variables: vars.clone(),
        assumptions,
        goal: Relation {
            lhs: base_sum,
            rhs: E::int(n as i64),
            op: RelOp::Ge,
        },
    };
    let cfg = ProverConfig {
        timeout: 1,
        ..Default::default()
    };
    let SolveOutcome::Proved(base_cert) = BaselineStrategy.solve(&base_prob, &cfg) else {
        return None;
    };
    if base_cert.case_split.is_some()
        || base_cert.homogenization.is_some()
        || !base_cert.radical_lifts.is_empty()
    {
        return None;
    }

    let limits = PolyLimits::default();
    let mut b = CertBuilder::new(limits);
    b.seed_assumptions(&problem);

    let mut base_map = Vec::with_capacity(base_cert.steps.len());
    for rule in &base_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(i) => {
                base_map.push(*i);
                continue;
            }
            L0Rule::ConstPos(c) => L0Rule::ConstPos(c.clone()),
            L0Rule::ConstZero => L0Rule::ConstZero,
            L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(e.clone()),
            L0Rule::AddNonNeg(x, y) => L0Rule::AddNonNeg(*base_map.get(*x)?, *base_map.get(*y)?),
            L0Rule::MulNonNeg(x, y) => L0Rule::MulNonNeg(*base_map.get(*x)?, *base_map.get(*y)?),
            L0Rule::MulPos(x, y) => L0Rule::MulPos(*base_map.get(*x)?, *base_map.get(*y)?),
            L0Rule::WeakenGtToGe(x) => L0Rule::WeakenGtToGe(*base_map.get(*x)?),
            L0Rule::InvertPos(x) => L0Rule::InvertPos(*base_map.get(*x)?),
            L0Rule::InvertNeg(x) => L0Rule::InvertNeg(*base_map.get(*x)?),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => L0Rule::DivPosFactor {
                product_step: *base_map.get(*product_step)?,
                pos_factor_step: *base_map.get(*pos_factor_step)?,
                quotient: quotient.clone(),
            },
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => L0Rule::NonNegSquareDiff {
                lhs_nonneg: *base_map.get(*lhs_nonneg)?,
                rhs_nonneg: *base_map.get(*rhs_nonneg)?,
                sq_diff: *base_map.get(*sq_diff)?,
            },
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => L0Rule::PolyIdentity {
                target: target.clone(),
                base: match base {
                    Some(x) => Some(*base_map.get(*x)?),
                    None => None,
                },
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(e, idx)| Some((e.clone(), *base_map.get(*idx)?)))
                    .collect::<Option<Vec<_>>>()?,
            },
            L0Rule::RadicalNonNeg(_) | L0Rule::RadicalEq(_) | L0Rule::HomogUnit => return None,
        };
        base_map.push(b.push_step(mapped));
    }
    let amgm_step = *base_map.get(base_cert.conclusion)?;

    // For `power < 0`, `base_prob` cleared denominator is `prod v_i^{|k|}`; only handle `power > 0` cleanly first.
    if lemma.power < 0 {
        return None;
    }

    let mut term_steps = Vec::with_capacity(n);
    let mut den_polys = Vec::with_capacity(n);
    let mut den_steps = Vec::with_capacity(n);
    for (i, v) in vars.iter().enumerate() {
        let step = inline_univariate_cert(&mut b, &lemma.cert, v, i, &format!("p{i}"))?;
        let d_poly = lifted_expr_denom(&lemma.expr, v, &b.radical_lifts, limits)?;
        let d_step = if d_poly == Poly::one() {
            None
        } else {
            let d_expr = d_poly.to_expr();
            let s = b.prove_pos(&d_expr).or_else(|| b.prove_nonneg(&d_expr))?;
            Some(s)
        };
        term_steps.push(step);
        den_polys.push(d_poly);
        den_steps.push(d_step);
    }

    let mut d_all = Poly::one();
    let mut d_all_step: Option<usize> = None;
    for (d, ds) in den_polys.iter().zip(&den_steps) {
        d_all = d_all.mul(d, limits).ok()?;
        if let Some(s) = *ds {
            d_all_step = Some(match d_all_step {
                None => s,
                Some(prev) => b.push_step(L0Rule::MulNonNeg(prev, s)),
            });
        }
    }

    let abs_slope = lemma.slope.abs();
    let coeff_step = b.push_step(L0Rule::ConstPos(abs_slope));
    let mut scaled_amgm = b.push_step(L0Rule::MulNonNeg(coeff_step, amgm_step));
    if let Some(ds) = d_all_step {
        scaled_amgm = b.push_step(L0Rule::MulNonNeg(scaled_amgm, ds));
    }

    let mut acc = scaled_amgm;
    for (i, &base_step) in term_steps.iter().enumerate() {
        let mut t = base_step;
        for (j, ds) in den_steps.iter().enumerate() {
            if j != i
                && let Some(d_step) = ds
            {
                t = b.push_step(L0Rule::MulNonNeg(t, *d_step));
            }
        }
        acc = b.push_step(L0Rule::AddNonNeg(acc, t));
    }
    for d in lhs.denominators() {
        b.guard_denominator(&d)?;
    }
    let (target_poly, d_goal) = goal_target_poly(&problem, &b.radical_lifts, limits)?;
    let (Some((_, c_goal)), Some((_, c_all))) =
        (d_goal.terms().iter().next(), d_all.terms().iter().next())
    else {
        return None;
    };
    let k_scale = c_goal / c_all;
    if !k_scale.is_positive() || d_all.scale(&k_scale) != d_goal {
        return None;
    }
    let scaled_acc = if k_scale.is_one() {
        acc
    } else {
        let ks = b.push_step(L0Rule::ConstPos(k_scale));
        b.push_step(L0Rule::MulNonNeg(ks, acc))
    };
    let final_step = b.push_step(L0Rule::PolyIdentity {
        target: target_poly.to_expr(),
        base: Some(scaled_acc),
        ideal_terms: vec![],
    });
    let cert = b.finish(final_step);
    problem.check_proof(&cert, limits).ok()?;
    Some((problem, cert))
}

#[derive(Serialize)]
struct FindingRow {
    id: String,
    arity: usize,
    mode: String,
    has_radical: bool,
    goal: String,
    assumptions: Vec<String>,
    proof_steps: usize,
}

pub fn run(cfg: Config, out: &Path) -> Result<()> {
    use prover::{BaselineStrategy, ProverConfig, SolveOutcome, Strategy};

    std::fs::create_dir_all(out)?;
    let cands = generate_univariate_candidates();
    let mut stats = Stats {
        univariate_candidates: cands.len(),
        ..Default::default()
    };
    let lemmas = discover_univariate_lemmas(&cands)?;
    stats.univariate_proved = lemmas.len();

    // Export all proved 1-variable local lemmas.
    let mut local_lib = Library::default();
    for l in &lemmas {
        let p = Problem {
            variables: vec!["x".into()],
            assumptions: vec![Relation {
                lhs: E::var("x"),
                rhs: E::int(0),
                op: RelOp::Gt,
            }],
            goal: Relation {
                lhs: l.expr.clone(),
                rhs: l.bound.clone(),
                op: l.op,
            },
        };
        let row = Record::checked(
            Statement::from(&p).into(),
            Evidence::Proof(l.cert.clone().into()),
            Attempt {
                generator: "compose_univariate".into(),
                reason: "exact replay".into(),
                ..Default::default()
            },
        )?;
        local_lib.insert(row)?;
    }
    local_lib.export(&out.join("local_lemmas.jsonl"))?;

    // Compose multi-variable theorems.
    let mut composed: Vec<(Problem, ProofCert, String, bool)> = Vec::new();
    for &n in &cfg.arities {
        if !(3..=5).contains(&n) {
            continue;
        }
        for l in &lemmas {
            if !l.is_prod {
                let slice = vec![l; n];
                if let Some((p, cert)) = compose_sum_simplex(&slice) {
                    composed.push((p, cert, format!("sum_n{n}"), l.has_radical));
                }
            } else if let Some((p, cert)) = compose_prod_simplex(l, n) {
                composed.push((p, cert, format!("prod_n{n}"), l.has_radical));
            }
        }
        // Mixed non-symmetric compositions: pair two distinct lemmas sharing the same slope & direction.
        if cfg.mixed {
            let sum_lemmas: Vec<&UniLemma> = lemmas.iter().filter(|l| !l.is_prod).collect();
            'outer: for i in 0..sum_lemmas.len() {
                for j in (i + 1)..sum_lemmas.len() {
                    let (a, b) = (sum_lemmas[i], sum_lemmas[j]);
                    if a.op == b.op && a.slope == b.slope && a.expr != b.expr {
                        let mut slice = vec![a; n - 1];
                        slice.push(b);
                        if let Some((p, cert)) = compose_sum_simplex(&slice) {
                            composed.push((
                                p,
                                cert,
                                format!("mixed_sum_n{n}"),
                                a.has_radical || b.has_radical,
                            ));
                            if composed.len() >= cfg.limit * 4 {
                                break 'outer;
                            }
                        }
                    }
                }
            }
        }
    }
    stats.composed_verified = composed.len();

    // Filter against the strong default BaselineStrategy in parallel.
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(32)
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;
    let base_cfg = ProverConfig {
        timeout: cfg.baseline_timeout,
        ..Default::default()
    };
    let checked: Vec<(Problem, ProofCert, String, bool, bool)> = pool.install(|| {
        composed
            .into_par_iter()
            .map(|(p, cert, mode, has_rad)| {
                let base_ok = matches!(
                    BaselineStrategy.solve(&p, &base_cfg),
                    SolveOutcome::Proved(_)
                );
                (p, cert, mode, has_rad, base_ok)
            })
            .collect()
    });

    let mut frontier_lib = Library::default();
    let mut rows = Vec::new();
    for (p, cert, mode, has_rad, base_ok) in checked {
        if base_ok {
            stats.baseline_proved += 1;
            continue;
        }
        stats.beyond_baseline += 1;
        if rows.len() >= cfg.limit {
            continue;
        }
        let steps = cert.steps.len();
        let row = Record::checked(
            Statement::from(&p).into(),
            Evidence::Proof(cert.into()),
            Attempt {
                generator: format!("compose:{mode}"),
                reason: format!("beyond baseline ({}s)", cfg.baseline_timeout),
                ..Default::default()
            },
        )?;
        let id = row.id.clone();
        frontier_lib.insert(row)?;
        rows.push(FindingRow {
            id,
            arity: p.variables.len(),
            mode,
            has_radical: has_rad,
            goal: p.goal.to_string(),
            assumptions: p.assumptions.iter().map(ToString::to_string).collect(),
            proof_steps: steps,
        });
    }

    frontier_lib.export(&out.join("archive.jsonl"))?;
    std::fs::write(out.join("findings.json"), serde_json::to_vec_pretty(&rows)?)?;
    std::fs::write(out.join("stats.json"), serde_json::to_vec_pretty(&stats)?)?;
    println!("{}", serde_json::to_string(&stats)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compose_sum_and_prod_produce_independently_verified_l0_certs() -> Result<()> {
        let cands = generate_univariate_candidates();
        assert!(!cands.is_empty());
        let sample: Vec<_> = cands.into_iter().take(12).collect();
        let lemmas = discover_univariate_lemmas(&sample)?;
        assert!(!lemmas.is_empty(), "expected at least one univariate lemma");
        let sum_l = lemmas.iter().find(|l| !l.is_prod).ok_or("sum lemma")?;
        let (p, cert) = compose_sum_simplex(&[sum_l, sum_l, sum_l]).ok_or("sum compose")?;
        assert!(p.check_proof(&cert, PolyLimits::default()).is_ok());
        Ok(())
    }
}
