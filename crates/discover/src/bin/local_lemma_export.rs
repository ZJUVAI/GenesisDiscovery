//! Leak-free 1-variable and 2-variable local-lemma synthesizer and exporter for
//! `LemmaBank::LocalIndex`.
//!
//! Synthesizes sharp 1-variable and 2-variable rational and radical local bounds `f >= g` and
//! `f <= g` from pure mathematical templates at standard simplex centers
//! `x_0 in {1, 1/2, 1/3, 1/4}` and homogeneous/symmetric 2-variable forms, proves each with a
//! flat pure-L0 certificate (no case-splits or homogenization), independently verifies every
//! certificate through both `verify::verify_proof` and `verify::logic::Certificate::check`,
//! writes `LemmaBank::load_files`-compatible JSONL records, and validates reload via `LemmaBank`.

use clap::Parser;
use discover::evidence::{Attempt, Evidence, Record, Source};
use expr::{Expr as E, Poly, PolyLimits, RelOp, Relation, logic::Statement};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use prover::{BaselineStrategy, ProverConfig, SolveOutcome, Strategy, lemma_bank::LemmaBank};
use rayon::prelude::*;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{BufWriter, Write},
    path::PathBuf,
    process::ExitCode,
    time::Instant,
};
use verify::{
    L0Rule, Problem, ProofCert, RadicalLift,
    logic::{Certificate, Node, Rule},
    verify_proof,
};

const MAX_THREADS: usize = 32;

#[derive(Parser)]
#[command(
    name = "local_lemma_export",
    about = "Export leak-free L0-verified 1-variable local lemmas for LemmaBank"
)]
struct Cli {
    /// Output JSONL archive path.
    #[arg(long, default_value = "results/stage3/local_lemmas.jsonl")]
    out: PathBuf,
    /// Worker thread count (capped at 32).
    #[arg(long, default_value_t = 32)]
    threads: usize,
}

fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

fn simplex_centers() -> [(Q, &'static str); 4] {
    [
        (q(1, 1), "1"),
        (q(1, 2), "1/2"),
        (q(1, 3), "1/3"),
        (q(1, 4), "1/4"),
    ]
}

fn pow_x(p: u32) -> E {
    match p {
        0 => E::int(1),
        1 => E::var("x"),
        k => E::mk_pow(E::var("x"), E::int(i64::from(k))),
    }
}

fn pow_q(base: &Q, exp: u32) -> Q {
    let mut acc = Q::one();
    for _ in 0..exp {
        acc *= base;
    }
    acc
}

fn scale_term(coeff: i64, e: E) -> E {
    if coeff == 1 {
        e
    } else if coeff == -1 {
        E::mk_neg(e)
    } else {
        E::mk_mul(E::int(coeff), e)
    }
}

fn add_const(e: E, c: i64) -> E {
    if c == 0 { e } else { E::mk_add(e, E::int(c)) }
}

fn const_plus(c: i64, e: E) -> E {
    if c == 0 { e } else { E::mk_add(E::int(c), e) }
}

fn poly_expr_canonical(e: &E, limits: PolyLimits) -> E {
    Poly::from_expr(e, limits)
        .map(|p| p.to_expr())
        .unwrap_or_else(|_| e.clone())
}

fn affine_expr_at(x0: &Q, v0: &Q, slope: &Q, limits: PolyLimits) -> E {
    // v0 + slope * (x - x0) = slope * x + (v0 - slope * x0)
    let raw = E::mk_add(
        E::mk_mul(E::Num(slope.clone()), E::var("x")),
        E::Num(v0 - slope * x0),
    );
    poly_expr_canonical(&raw, limits)
}

fn power_tangent_expr_at(x0: &Q, v0: &Q, deriv: &Q, k: i32, limits: PolyLimits) -> Option<E> {
    if k == 0 || deriv.is_zero() || !x0.is_positive() {
        return None;
    }
    if k > 0 {
        let ku = k as u32;
        let denom = q(i64::from(k), 1) * pow_q(x0, ku - 1);
        let slope = deriv / denom;
        let intercept = v0 - &slope * pow_q(x0, ku);
        let raw = E::mk_add(E::mk_mul(E::Num(slope), pow_x(ku)), E::Num(intercept));
        Some(poly_expr_canonical(&raw, limits))
    } else {
        let mu = (-k) as u32;
        let slope = -(deriv * pow_q(x0, mu + 1)) / q(i64::from(mu), 1);
        let const_part = v0 - &slope / pow_q(x0, mu);
        let term = E::mk_div(E::int(1), pow_x(mu));
        let scaled = if slope.is_one() {
            term
        } else if slope == -Q::one() {
            E::mk_neg(term)
        } else {
            E::mk_mul(E::Num(slope), term)
        };
        if const_part.is_zero() {
            Some(scaled)
        } else {
            Some(E::mk_add(scaled, E::Num(const_part)))
        }
    }
}

/// Evaluate exact `(f(x0), f'(x0))` for a rational expression `N(x)/D(x)` at rational `x0`.
fn eval_rational_jet_at(e: &E, x0: &Q, limits: PolyLimits) -> Option<(Q, Q)> {
    let (n, d) = Poly::rational_from_expr(e, limits).ok()?;
    let pt: BTreeMap<String, Q> = [("x".into(), x0.clone())].into();
    let nv = n.eval_rational(&pt)?;
    let dv = d.eval_rational(&pt)?;
    if dv.is_zero() {
        return None;
    }
    let deriv_at = |p: &Poly| -> Q {
        let mut acc = Q::zero();
        for (m, c) in p.terms() {
            let deg = m.powers().get("x").copied().unwrap_or(0);
            if deg > 0 {
                acc += c * q(i64::from(deg), 1) * pow_q(x0, deg - 1);
            }
        }
        acc
    };
    let dn = deriv_at(&n);
    let dd = deriv_at(&d);
    let val = &nv / &dv;
    let deriv = (&dv * &dn - &nv * &dd) / (&dv * &dv);
    Some((val, deriv))
}

fn exact_rational_sqrt(val: &Q) -> Option<Q> {
    if !val.is_positive() {
        return None;
    }
    let nr = val.numer().sqrt();
    let dr = val.denom().sqrt();
    let cand = Q::new(nr, dr);
    (&cand * &cand == *val).then_some(cand)
}

#[derive(Clone)]
struct Candidate {
    family: &'static str,
    slot_key: String,
    pattern: E,
    op: RelOp,
    bound: E,
    priority: u8, // lower = preferred sharp bound for this (pattern, op, slot_key)
}

impl Candidate {
    fn vars(&self) -> Vec<String> {
        let mut fvs = self.pattern.free_vars();
        fvs.extend(self.bound.free_vars());
        let mut out = Vec::new();
        for v in ["x", "y", "z"] {
            if fvs.contains(v) {
                out.push(v.to_string());
            }
        }
        out
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DomainKind {
    Any,
    NonNeg,
    Pos,
}

impl DomainKind {
    fn assumptions_for(self, vars: &[String]) -> Vec<Relation> {
        match self {
            DomainKind::Any => vec![],
            DomainKind::NonNeg => vars
                .iter()
                .map(|v| Relation {
                    lhs: E::var(v),
                    rhs: E::int(0),
                    op: RelOp::Ge,
                })
                .collect(),
            DomainKind::Pos => vars
                .iter()
                .map(|v| Relation {
                    lhs: E::var(v),
                    rhs: E::int(0),
                    op: RelOp::Gt,
                })
                .collect(),
        }
    }

    fn grid(self) -> &'static [f64] {
        match self {
            DomainKind::Any => &[
                -15.0,
                -4.0,
                -1.5,
                -1.0,
                -0.5,
                -0.1,
                0.0,
                0.02,
                0.1,
                0.24,
                0.25,
                0.26,
                0.32,
                0.3333333333,
                0.35,
                0.48,
                0.5,
                0.52,
                0.7,
                0.9,
                1.0,
                1.1,
                1.5,
                2.5,
                5.0,
                15.0,
            ],
            DomainKind::NonNeg => &[
                0.0,
                0.01,
                0.05,
                0.15,
                0.24,
                0.25,
                0.26,
                0.32,
                0.3333333333,
                0.35,
                0.48,
                0.5,
                0.52,
                0.7,
                0.9,
                1.0,
                1.1,
                1.5,
                2.5,
                4.0,
                8.0,
                25.0,
            ],
            DomainKind::Pos => &[
                0.005,
                0.02,
                0.08,
                0.15,
                0.24,
                0.25,
                0.26,
                0.32,
                0.3333333333,
                0.35,
                0.48,
                0.5,
                0.52,
                0.7,
                0.9,
                1.0,
                1.1,
                1.5,
                2.5,
                4.0,
                8.0,
                25.0,
            ],
        }
    }

    fn label(self) -> &'static str {
        match self {
            DomainKind::Any => "any",
            DomainKind::NonNeg => "nonneg",
            DomainKind::Pos => "pos",
        }
    }
}

fn screen(vars: &[String], lhs: &E, op: RelOp, rhs: &E, domain: DomainKind) -> bool {
    if vars.len() == 1 {
        let v = &vars[0];
        for &x in domain.grid() {
            let env: BTreeMap<String, f64> = [(v.clone(), x)].into();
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
        return true;
    }
    if vars.len() == 2 {
        let pts: &[f64] = match domain {
            DomainKind::Any => &[-5.0, -1.0, -0.3, 0.0, 0.25, 0.5, 1.0, 2.0, 5.0],
            DomainKind::NonNeg => &[0.0, 0.05, 0.25, 0.5, 1.0, 1.5, 3.0, 9.0],
            DomainKind::Pos => &[0.02, 0.1, 0.25, 0.3333333333, 0.5, 1.0, 1.5, 3.0, 9.0],
        };
        let (v0, v1) = (&vars[0], &vars[1]);
        for &x in pts {
            for &y in pts {
                let env: BTreeMap<String, f64> = [(v0.clone(), x), (v1.clone(), y)].into();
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
        }
        return true;
    }
    if vars.len() == 3 {
        let pts: &[f64] = match domain {
            DomainKind::Any => &[-2.0, 0.0, 0.5, 2.0],
            DomainKind::NonNeg => &[0.0, 0.25, 1.0, 2.5],
            DomainKind::Pos => &[0.1, 0.5, 1.0, 2.5],
        };
        let (v0, v1, v2) = (&vars[0], &vars[1], &vars[2]);
        for &x in pts {
            for &y in pts {
                for &z in pts {
                    let env: BTreeMap<String, f64> =
                        [(v0.clone(), x), (v1.clone(), y), (v2.clone(), z)].into();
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
            }
        }
        return true;
    }
    false
}

/// Splice a flat pure-L0 polynomial proof cert into `builder`.
fn splice_flat_cert(builder: &mut proof::CertBuilder, cert: &ProofCert) -> Option<usize> {
    let mut remap = Vec::with_capacity(cert.steps.len());
    for rule in &cert.steps {
        let mapped = match rule {
            L0Rule::Assume(i) => builder.push_step(L0Rule::Assume(*i)),
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(a, b) => {
                builder.push_step(L0Rule::AddNonNeg(*remap.get(*a)?, *remap.get(*b)?))
            }
            L0Rule::MulNonNeg(a, b) => {
                builder.push_step(L0Rule::MulNonNeg(*remap.get(*a)?, *remap.get(*b)?))
            }
            L0Rule::MulPos(a, b) => {
                builder.push_step(L0Rule::MulPos(*remap.get(*a)?, *remap.get(*b)?))
            }
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(*remap.get(*a)?)),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => {
                let mb = match base {
                    Some(b) => Some(*remap.get(*b)?),
                    None => None,
                };
                let mut mi = Vec::with_capacity(ideal_terms.len());
                for (ce, eid) in ideal_terms {
                    mi.push((ce.clone(), *remap.get(*eid)?));
                }
                builder.push_step(L0Rule::PolyIdentity {
                    target: target.clone(),
                    base: mb,
                    ideal_terms: mi,
                })
            }
            L0Rule::InvertPos(a) => builder.push_step(L0Rule::InvertPos(*remap.get(*a)?)),
            L0Rule::InvertNeg(a) => builder.push_step(L0Rule::InvertNeg(*remap.get(*a)?)),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: *remap.get(*product_step)?,
                pos_factor_step: *remap.get(*pos_factor_step)?,
                quotient: quotient.clone(),
            }),
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: *remap.get(*lhs_nonneg)?,
                rhs_nonneg: *remap.get(*rhs_nonneg)?,
                sq_diff: *remap.get(*sq_diff)?,
            }),
            _ => return None,
        };
        remap.push(mapped);
    }
    remap.get(cert.conclusion).copied()
}

/// Direct flat pure-L0 builder for `sqrt(R) >= B` or `sqrt(R) <= B` (and `1/sqrt(R) >= B` / `<= B`)
/// when `BaselineStrategy` chose homogenization or timed out on a higher-degree Padé bound.
fn try_prove_flat_sqrt_bound(prob: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let (rad_expr, is_recip, bound_expr, op) = match &prob.goal.lhs {
        E::Call(name, args) if name == "sqrt" && args.len() == 1 => {
            (args[0].clone(), false, prob.goal.rhs.clone(), prob.goal.op)
        }
        E::Div(num, den) => {
            let one = num.eval_rational(&BTreeMap::new()).ok()?;
            if !one.is_one() {
                return None;
            }
            let E::Call(name, args) = den.as_ref() else {
                return None;
            };
            if name != "sqrt" || args.len() != 1 {
                return None;
            }
            (args[0].clone(), true, prob.goal.rhs.clone(), prob.goal.op)
        }
        _ => return None,
    };
    if bound_expr.has_radicals() || rad_expr.has_radicals() {
        return None;
    }
    let (bn, bd) = Poly::rational_from_expr(&bound_expr, limits).ok()?;
    let rad_p = Poly::from_expr(&rad_expr, limits).ok()?;
    // Determine cleared squared gap `P >= 0`:
    // - sqrt(R) >= N/D  <=>  R*D^2 - N^2 >= 0  (requires D > 0, N >= 0, R >= 0)
    // - sqrt(R) <= N/D  <=>  N^2 - R*D^2 >= 0  (requires D > 0, N >= 0, R >= 0)
    // - 1/sqrt(R) >= N/D <=> D^2 - R*N^2 >= 0  (requires D > 0, N >= 0, R > 0)
    // - 1/sqrt(R) <= N/D <=> R*N^2 - D^2 >= 0  (requires D > 0, N >= 0, R > 0)
    let bn2 = bn.mul(&bn, limits).ok()?;
    let bd2 = bd.mul(&bd, limits).ok()?;
    let (lhs_lin_e, rhs_lin_e, sq_diff_p) = match (is_recip, op) {
        (false, RelOp::Ge) => (
            E::mk_mul(E::var("_r"), bd.to_expr()),
            bn.to_expr(),
            rad_p.mul(&bd2, limits).ok()?.sub(&bn2, limits).ok()?,
        ),
        (false, RelOp::Le) => (
            bn.to_expr(),
            E::mk_mul(E::var("_r"), bd.to_expr()),
            bn2.sub(&rad_p.mul(&bd2, limits).ok()?, limits).ok()?,
        ),
        (true, RelOp::Ge) => (
            bd.to_expr(),
            E::mk_mul(E::var("_r"), bn.to_expr()),
            bd2.sub(&rad_p.mul(&bn2, limits).ok()?, limits).ok()?,
        ),
        (true, RelOp::Le) => (
            E::mk_mul(E::var("_r"), bn.to_expr()),
            bd.to_expr(),
            rad_p.mul(&bn2, limits).ok()?.sub(&bd2, limits).ok()?,
        ),
        _ => return None,
    };

    // Prove the pure polynomial squared difference `sq_diff_p >= 0` without homogenization.
    let sq_prob = Problem {
        variables: prob.variables.clone(),
        assumptions: prob.assumptions.clone(),
        goal: Relation {
            lhs: sq_diff_p.to_expr(),
            op: RelOp::Ge,
            rhs: E::int(0),
        },
    };
    let sq_cert =
        prover::sos::prove_inequality_sos_no_homog(&sq_prob, 2, 10, 3, limits).filter(|c| {
            c.homogenization.is_none() && c.case_split.is_none() && c.radical_lifts.is_empty()
        })?;

    let mut builder = proof::CertBuilder::new(limits);
    builder.seed_assumptions(prob);

    // Guard bound denominators and prove D > 0, N >= 0, R >= 0 (or R > 0 if in denom).
    for d in bound_expr.denominators() {
        builder.guard_denominator(&d)?;
    }
    let d_pos = builder.prove_pos(&bd.to_expr())?;
    let n_nonneg = builder.prove_nonneg(&bn.to_expr())?;
    let rad_nonneg = if is_recip {
        builder.prove_pos(&rad_expr)?
    } else if let Some(sid) = builder.prove_nonneg(&rad_expr) {
        sid
    } else {
        let rad_prob = Problem {
            variables: prob.variables.clone(),
            assumptions: prob.assumptions.clone(),
            goal: Relation {
                lhs: rad_expr.clone(),
                op: RelOp::Ge,
                rhs: E::int(0),
            },
        };
        let rad_cert = prover::sos::prove_inequality_sos_no_homog(&rad_prob, 2, 6, 3, limits)
            .filter(|c| {
                c.homogenization.is_none() && c.case_split.is_none() && c.radical_lifts.is_empty()
            })?;
        splice_flat_cert(&mut builder, &rad_cert)?
    };
    let rad_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "_r".into(),
        radicand: rad_expr.clone(),
        nonneg_step: rad_nonneg,
        degree: 2,
    });
    let r_nonneg = builder.push_step(L0Rule::RadicalNonNeg(rad_idx));
    let r_eq = builder.push_step(L0Rule::RadicalEq(rad_idx));
    if is_recip {
        let zero_step = builder.push_step(L0Rule::SquareNonNeg(E::int(0)));
        let r2_pos = builder.push_step(L0Rule::PolyIdentity {
            target: E::mk_pow(E::var("_r"), E::int(2)),
            base: Some(rad_nonneg),
            ideal_terms: vec![(E::int(1), r_eq)],
        });
        let r_pos = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: r_nonneg,
            rhs_nonneg: zero_step,
            sq_diff: r2_pos,
        });
        builder
            .denom_guards
            .push((E::Call("sqrt".into(), vec![rad_expr.clone()]), r_pos));
    }

    let sq_step = splice_flat_cert(&mut builder, &sq_cert)?;

    let (lhs_nonneg, rhs_nonneg, ideal_coeff) = match (is_recip, op) {
        (false, RelOp::Ge) => (
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, d_pos)),
            n_nonneg,
            bd2.to_expr(),
        ),
        (false, RelOp::Le) => (
            n_nonneg,
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, d_pos)),
            bd2.neg().to_expr(),
        ),
        (true, RelOp::Ge) => (
            d_pos,
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, n_nonneg)),
            bn2.neg().to_expr(),
        ),
        (true, RelOp::Le) => (
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, n_nonneg)),
            d_pos,
            bn2.to_expr(),
        ),
        _ => return None,
    };

    let sq_target = E::mk_sub(
        E::mk_pow(lhs_lin_e, E::int(2)),
        E::mk_pow(rhs_lin_e, E::int(2)),
    );
    let sq_lifted = builder.push_step(L0Rule::PolyIdentity {
        target: sq_target,
        base: Some(sq_step),
        ideal_terms: vec![(ideal_coeff, r_eq)],
    });
    let concl = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg,
        rhs_nonneg,
        sq_diff: sq_lifted,
    });
    let cert = builder.finish(concl);
    verify_proof(prob, &cert, limits).ok()?;
    Some(cert)
}

/// Find the unique constant `sqrt(m)` (`m > 0` integer) inside `e`, if any.
fn find_const_sqrt(e: &E) -> Option<i64> {
    match e {
        E::Num(_) | E::Var(_) => None,
        E::Neg(a) => find_const_sqrt(a),
        E::Add(a, b) | E::Sub(a, b) | E::Mul(a, b) | E::Div(a, b) | E::Pow(a, b) => {
            find_const_sqrt(a).or_else(|| find_const_sqrt(b))
        }
        E::Call(name, args) if name == "sqrt" && args.len() == 1 => {
            if let Ok(r) = args[0].eval_rational(&BTreeMap::new())
                && r.is_integer()
                && r.is_positive()
            {
                use num_traits::ToPrimitive;
                r.numer().to_i64()
            } else {
                find_const_sqrt(&args[0])
            }
        }
        E::Call(_, args) => args.iter().find_map(find_const_sqrt),
    }
}

/// Direct flat pure-L0 builder for `sqrt(R) op sqrt(m) * N / D` and
/// `1/sqrt(R) op sqrt(m) * N / D` using two `RadicalLift`s (`_r = sqrt(R)`, `_cm = sqrt(m)`).
fn try_prove_flat_const_rad_sqrt_bound(prob: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let (rad_expr, is_recip, bound_expr, op) = match &prob.goal.lhs {
        E::Call(name, args) if name == "sqrt" && args.len() == 1 => {
            (args[0].clone(), false, prob.goal.rhs.clone(), prob.goal.op)
        }
        E::Div(num, den) => {
            let one = num.eval_rational(&BTreeMap::new()).ok()?;
            if !one.is_one() {
                return None;
            }
            let E::Call(name, args) = den.as_ref() else {
                return None;
            };
            if name != "sqrt" || args.len() != 1 {
                return None;
            }
            (args[0].clone(), true, prob.goal.rhs.clone(), prob.goal.op)
        }
        _ => return None,
    };
    if rad_expr.has_radicals() || !bound_expr.has_radicals() {
        return None;
    }
    let m_val = find_const_sqrt(&bound_expr)?;
    let replaced = bound_expr.replace_frac_power(&E::int(m_val), 2, "_cm");
    if replaced.has_radicals() {
        return None;
    }
    let (num_raw, bd) = Poly::rational_from_expr(&replaced, limits).ok()?;
    if bd.terms().keys().any(|m| m.powers().contains_key("_cm")) {
        return None;
    }
    // Extract `bn` such that `num_raw == _cm * bn` and `bn` has no `_cm`.
    let mut bn_terms = BTreeMap::new();
    for (mon, coeff) in num_raw.terms() {
        let deg_cm = mon.powers().get("_cm").copied().unwrap_or(0);
        if deg_cm != 1 {
            return None;
        }
        let mut new_pows = mon.powers().clone();
        new_pows.remove("_cm");
        bn_terms.insert(expr::Monomial::from_powers(new_pows), coeff.clone());
    }
    let bn = Poly::from_terms(bn_terms);
    let rad_p = Poly::from_expr(&rad_expr, limits).ok()?;
    let m_poly = Poly::constant(q(m_val, 1));
    let bn2 = bn.mul(&bn, limits).ok()?;
    let bd2 = bd.mul(&bd, limits).ok()?;
    let m_bn2 = m_poly.mul(&bn2, limits).ok()?;

    let (lhs_lin_e, rhs_lin_e, sq_diff_p) = match (is_recip, op) {
        (false, RelOp::Ge) => (
            E::mk_mul(E::var("_r"), bd.to_expr()),
            E::mk_mul(E::var("_cm"), bn.to_expr()),
            rad_p.mul(&bd2, limits).ok()?.sub(&m_bn2, limits).ok()?,
        ),
        (false, RelOp::Le) => (
            E::mk_mul(E::var("_cm"), bn.to_expr()),
            E::mk_mul(E::var("_r"), bd.to_expr()),
            m_bn2.sub(&rad_p.mul(&bd2, limits).ok()?, limits).ok()?,
        ),
        (true, RelOp::Ge) => (
            bd.to_expr(),
            E::mk_mul(E::mk_mul(E::var("_r"), E::var("_cm")), bn.to_expr()),
            bd2.sub(&rad_p.mul(&m_bn2, limits).ok()?, limits).ok()?,
        ),
        (true, RelOp::Le) => (
            E::mk_mul(E::mk_mul(E::var("_r"), E::var("_cm")), bn.to_expr()),
            bd.to_expr(),
            rad_p.mul(&m_bn2, limits).ok()?.sub(&bd2, limits).ok()?,
        ),
        _ => return None,
    };

    let sq_prob = Problem {
        variables: prob.variables.clone(),
        assumptions: prob.assumptions.clone(),
        goal: Relation {
            lhs: sq_diff_p.to_expr(),
            op: RelOp::Ge,
            rhs: E::int(0),
        },
    };
    let sq_cert =
        prover::sos::prove_inequality_sos_no_homog(&sq_prob, 2, 10, 3, limits).filter(|c| {
            c.homogenization.is_none() && c.case_split.is_none() && c.radical_lifts.is_empty()
        })?;

    let mut builder = proof::CertBuilder::new(limits);
    builder.seed_assumptions(prob);

    for d in bound_expr.denominators() {
        builder.guard_denominator(&d)?;
    }
    let d_pos = builder.prove_pos(&bd.to_expr())?;
    let n_nonneg = builder.prove_nonneg(&bn.to_expr())?;
    let rad_nonneg = if is_recip {
        builder.prove_pos(&rad_expr)?
    } else if let Some(sid) = builder.prove_nonneg(&rad_expr) {
        sid
    } else {
        let rad_prob = Problem {
            variables: prob.variables.clone(),
            assumptions: prob.assumptions.clone(),
            goal: Relation {
                lhs: rad_expr.clone(),
                op: RelOp::Ge,
                rhs: E::int(0),
            },
        };
        let rad_cert = prover::sos::prove_inequality_sos_no_homog(&rad_prob, 2, 6, 3, limits)
            .filter(|c| {
                c.homogenization.is_none() && c.case_split.is_none() && c.radical_lifts.is_empty()
            })?;
        splice_flat_cert(&mut builder, &rad_cert)?
    };
    let m_pos = builder.push_step(L0Rule::ConstPos(q(m_val, 1)));

    let rad_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "_r".into(),
        radicand: rad_expr.clone(),
        nonneg_step: rad_nonneg,
        degree: 2,
    });
    let cm_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "_cm".into(),
        radicand: E::int(m_val),
        nonneg_step: m_pos,
        degree: 2,
    });

    let r_nonneg = builder.push_step(L0Rule::RadicalNonNeg(rad_idx));
    let r_eq = builder.push_step(L0Rule::RadicalEq(rad_idx));
    let cm_pos = builder.push_step(L0Rule::RadicalNonNeg(cm_idx));
    let cm_eq = builder.push_step(L0Rule::RadicalEq(cm_idx));

    if is_recip {
        let zero_step = builder.push_step(L0Rule::SquareNonNeg(E::int(0)));
        let r2_pos = builder.push_step(L0Rule::PolyIdentity {
            target: E::mk_pow(E::var("_r"), E::int(2)),
            base: Some(rad_nonneg),
            ideal_terms: vec![(E::int(1), r_eq)],
        });
        let r_pos = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: r_nonneg,
            rhs_nonneg: zero_step,
            sq_diff: r2_pos,
        });
        builder
            .denom_guards
            .push((E::Call("sqrt".into(), vec![rad_expr.clone()]), r_pos));
    }

    let sq_step = splice_flat_cert(&mut builder, &sq_cert)?;

    let r2_e = E::mk_pow(E::var("_r"), E::int(2));
    let (lhs_nonneg, rhs_nonneg, r_coeff, cm_coeff) = match (is_recip, op) {
        (false, RelOp::Ge) => (
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, d_pos)),
            builder.push_step(L0Rule::MulNonNeg(cm_pos, n_nonneg)),
            bd2.to_expr(),
            bn2.neg().to_expr(),
        ),
        (false, RelOp::Le) => (
            builder.push_step(L0Rule::MulNonNeg(cm_pos, n_nonneg)),
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, d_pos)),
            bd2.neg().to_expr(),
            bn2.to_expr(),
        ),
        (true, RelOp::Ge) => {
            let r_cm = builder.push_step(L0Rule::MulNonNeg(r_nonneg, cm_pos));
            (
                d_pos,
                builder.push_step(L0Rule::MulNonNeg(r_cm, n_nonneg)),
                m_bn2.neg().to_expr(),
                E::mk_neg(E::mk_mul(r2_e, bn2.to_expr())),
            )
        }
        (true, RelOp::Le) => {
            let r_cm = builder.push_step(L0Rule::MulNonNeg(r_nonneg, cm_pos));
            (
                builder.push_step(L0Rule::MulNonNeg(r_cm, n_nonneg)),
                d_pos,
                m_bn2.to_expr(),
                E::mk_mul(r2_e, bn2.to_expr()),
            )
        }
        _ => return None,
    };

    let sq_target = E::mk_sub(
        E::mk_pow(lhs_lin_e, E::int(2)),
        E::mk_pow(rhs_lin_e, E::int(2)),
    );
    let sq_lifted = builder.push_step(L0Rule::PolyIdentity {
        target: sq_target,
        base: Some(sq_step),
        ideal_terms: vec![(r_coeff, r_eq), (cm_coeff, cm_eq)],
    });
    let concl = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg,
        rhs_nonneg,
        sq_diff: sq_lifted,
    });
    let cert = builder.finish(concl);
    verify_proof(prob, &cert, limits).ok()?;
    Some(cert)
}

/// Direct flat pure-L0 builder for cube-root gauge bounds `x^(1/3) op N/D` and
/// `1/x^(1/3) op N/D` (where the cleared polynomial is linear in `x`).
fn try_prove_flat_cbrt_bound(prob: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let is_cbrt_x = |e: &E| -> bool {
        if let E::Pow(base, exp) = e {
            **base == E::var("x")
                && exp
                    .eval_rational(&BTreeMap::new())
                    .is_ok_and(|r| r == q(1, 3))
        } else {
            false
        }
    };
    let (is_recip, bound_expr, op) = match &prob.goal.lhs {
        e if is_cbrt_x(e) => (false, prob.goal.rhs.clone(), prob.goal.op),
        E::Div(num, den)
            if num
                .eval_rational(&BTreeMap::new())
                .is_ok_and(|r| r.is_one())
                && is_cbrt_x(den) =>
        {
            (true, prob.goal.rhs.clone(), prob.goal.op)
        }
        _ => return None,
    };
    if bound_expr.has_radicals() {
        return None;
    }
    let (bn, bd) = Poly::rational_from_expr(&bound_expr, limits).ok()?;
    let target_e = match (is_recip, op) {
        (false, RelOp::Ge) => E::mk_sub(E::mk_mul(E::var("_r"), bd.to_expr()), bn.to_expr()),
        (false, RelOp::Le) => E::mk_sub(bn.to_expr(), E::mk_mul(E::var("_r"), bd.to_expr())),
        (true, RelOp::Ge) => E::mk_sub(bd.to_expr(), E::mk_mul(E::var("_r"), bn.to_expr())),
        (true, RelOp::Le) => E::mk_sub(E::mk_mul(E::var("_r"), bn.to_expr()), bd.to_expr()),
        _ => return None,
    };
    let target_p = Poly::from_expr(&target_e, limits).ok()?;

    // Decompose `target_p = a_poly(_r, y) * x + b_poly(_r, y)` (linear in `x`).
    let mut a_terms = BTreeMap::new();
    let mut b_terms = BTreeMap::new();
    for (mon, coeff) in target_p.terms() {
        let deg_x = mon.powers().get("x").copied().unwrap_or(0);
        if deg_x > 1 {
            return None;
        }
        let mut new_pows = mon.powers().clone();
        new_pows.remove("x");
        let new_mon = expr::Monomial::from_powers(new_pows);
        if deg_x == 1 {
            a_terms.insert(new_mon, coeff.clone());
        } else {
            b_terms.insert(new_mon, coeff.clone());
        }
    }
    let a_poly = Poly::from_terms(a_terms);
    let b_poly = Poly::from_terms(b_terms);
    let r3 = Poly::var("_r").pow(3, limits).ok()?;
    let base_p = a_poly.mul(&r3, limits).ok()?.add(&b_poly, limits).ok()?;

    // Prove `base_p >= 0` in `(_r, y)` with `_r > 0, y > 0` (or `>= 0`).
    let mut sub_vars = Vec::new();
    let mut sub_assumps = Vec::new();
    for v in &prob.variables {
        if v == "x" {
            sub_vars.push("_r".to_string());
        } else {
            sub_vars.push(v.clone());
        }
    }
    let mut sub_map = BTreeMap::new();
    sub_map.insert("x".to_string(), E::var("_r"));
    for a in &prob.assumptions {
        sub_assumps.push(Relation {
            lhs: a.lhs.substitute(&sub_map),
            rhs: a.rhs.substitute(&sub_map),
            op: a.op,
        });
    }
    let base_prob = Problem {
        variables: sub_vars,
        assumptions: sub_assumps,
        goal: Relation {
            lhs: base_p.to_expr(),
            op: RelOp::Ge,
            rhs: E::int(0),
        },
    };
    let base_cert = prover::sos::prove_inequality_sos_no_homog(&base_prob, 2, 8, 3, limits)
        .filter(|c| {
            c.homogenization.is_none() && c.case_split.is_none() && c.radical_lifts.is_empty()
        })?;

    let mut builder = proof::CertBuilder::new(limits);
    builder.seed_assumptions(prob);
    for d in bound_expr.denominators() {
        builder.guard_denominator(&d)?;
    }
    let x_nonneg = if is_recip {
        builder.prove_pos(&E::var("x"))?
    } else {
        builder.prove_nonneg(&E::var("x"))?
    };
    let rad_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "_r".into(),
        radicand: E::var("x"),
        nonneg_step: x_nonneg,
        degree: 3,
    });
    let r_nonneg = builder.push_step(L0Rule::RadicalNonNeg(rad_idx));
    let r_eq = builder.push_step(L0Rule::RadicalEq(rad_idx));
    if is_recip {
        builder.denom_guards.push((
            E::mk_pow(E::var("x"), E::mk_div(E::int(1), E::int(3))),
            r_nonneg,
        ));
    }

    // Splice `base_cert`, remapping `Assume(i)` where `prob.assumptions[i]` was on `x` to `r_nonneg`.
    let mut remap = Vec::with_capacity(base_cert.steps.len());
    for rule in &base_cert.steps {
        let mapped = match rule {
            L0Rule::Assume(i) => {
                if prob
                    .assumptions
                    .get(*i)
                    .is_some_and(|a| a.lhs == E::var("x"))
                {
                    r_nonneg
                } else {
                    builder.push_step(L0Rule::Assume(*i))
                }
            }
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(a, b) => {
                builder.push_step(L0Rule::AddNonNeg(*remap.get(*a)?, *remap.get(*b)?))
            }
            L0Rule::MulNonNeg(a, b) => {
                builder.push_step(L0Rule::MulNonNeg(*remap.get(*a)?, *remap.get(*b)?))
            }
            L0Rule::MulPos(a, b) => {
                builder.push_step(L0Rule::MulPos(*remap.get(*a)?, *remap.get(*b)?))
            }
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(*remap.get(*a)?)),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => {
                let mb = match base {
                    Some(b) => Some(*remap.get(*b)?),
                    None => None,
                };
                let mut mi = Vec::with_capacity(ideal_terms.len());
                for (ce, eid) in ideal_terms {
                    mi.push((ce.clone(), *remap.get(*eid)?));
                }
                builder.push_step(L0Rule::PolyIdentity {
                    target: target.clone(),
                    base: mb,
                    ideal_terms: mi,
                })
            }
            _ => return None,
        };
        remap.push(mapped);
    }
    let base_step = *remap.get(base_cert.conclusion)?;
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: target_p.to_expr(),
        base: Some(base_step),
        ideal_terms: vec![(a_poly.neg().to_expr(), r_eq)],
    });
    let cert = builder.finish(concl);
    verify_proof(prob, &cert, limits).ok()?;
    Some(cert)
}

fn try_prove_on_domain(
    vars: &[String],
    lhs: &E,
    op: RelOp,
    rhs: &E,
    domain: DomainKind,
    limits: PolyLimits,
) -> Option<(Problem, ProofCert)> {
    if !screen(vars, lhs, op, rhs, domain) {
        return None;
    }
    let prob = Problem {
        variables: vars.to_vec(),
        assumptions: domain.assumptions_for(vars),
        goal: Relation {
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            op,
        },
    };
    let cfg = ProverConfig {
        max_counterexample_samples: 32,
        max_sos_vars: 3,
        max_sos_degree: 8,
        max_multiplier_degree: 2,
        max_multistep_depth: 1,
        timeout: 2,
    };
    match BaselineStrategy.solve(&prob, &cfg) {
        SolveOutcome::Proved(cert)
            if cert.case_split.is_none()
                && cert.homogenization.is_none()
                && verify_proof(&prob, &cert, limits).is_ok() =>
        {
            return Some((prob, cert));
        }
        _ => {}
    }
    // Flat-L0 fallback without homogenization (important for homogeneous 2-var lemmas).
    if let Some(cert) = prover::sos::prove_inequality_sos_no_homog(&prob, 2, 10, 3, limits)
        && cert.case_split.is_none()
        && cert.homogenization.is_none()
        && verify_proof(&prob, &cert, limits).is_ok()
    {
        return Some((prob, cert));
    }
    if let Some(cert) = try_prove_flat_sqrt_bound(&prob, limits) {
        return Some((prob, cert));
    }
    if let Some(cert) = try_prove_flat_const_rad_sqrt_bound(&prob, limits) {
        return Some((prob, cert));
    }
    if let Some(cert) = try_prove_flat_cbrt_bound(&prob, limits) {
        return Some((prob, cert));
    }
    None
}

fn prove_most_general(
    cand: &Candidate,
    limits: PolyLimits,
) -> Option<(DomainKind, Problem, ProofCert)> {
    let vars = cand.vars();
    for domain in [DomainKind::Any, DomainKind::NonNeg, DomainKind::Pos] {
        if let Some((prob, cert)) =
            try_prove_on_domain(&vars, &cand.pattern, cand.op, &cand.bound, domain, limits)
        {
            return Some((domain, prob, cert));
        }
    }
    None
}

fn is_exact_qth_power(val: &Q, q_exp: u32) -> Option<Q> {
    let candidates = [
        q(1, 1),
        q(2, 1),
        q(3, 1),
        q(1, 2),
        q(1, 3),
        q(1, 4),
        q(3, 2),
        q(2, 3),
    ];
    candidates.into_iter().find(|r| pow_q(r, q_exp) == *val)
}

fn eval_rat_at(e: &E, x_val: &Q) -> Option<Q> {
    let env: BTreeMap<String, Q> = [("x".into(), x_val.clone())].into();
    e.eval_rational(&env).ok()
}

fn add_rational_bounds_at(
    out: &mut Vec<Candidate>,
    family: &'static str,
    expr: &E,
    x0: &Q,
    center_label: &str,
    include_power_fallbacks: bool,
    limits: PolyLimits,
) {
    let Some((v0, d0)) = eval_rational_jet_at(expr, x0, limits) else {
        return;
    };
    // Priority 1: linear tangent at x = x0.
    let lin = affine_expr_at(x0, &v0, &d0, limits);
    for op in [RelOp::Ge, RelOp::Le] {
        out.push(Candidate {
            family,
            slot_key: center_label.to_string(),
            pattern: expr.clone(),
            op,
            bound: lin.clone(),
            priority: 1,
        });
    }
    // Priority 3: power-AM-GM tangent at x = x0 (fallback when linear tangent crosses f(x)).
    if include_power_fallbacks && !d0.is_zero() {
        for k in [2i32, -1, -2] {
            if let Some(bound) = power_tangent_expr_at(x0, &v0, &d0, k, limits) {
                for op in [RelOp::Ge, RelOp::Le] {
                    out.push(Candidate {
                        family,
                        slot_key: center_label.to_string(),
                        pattern: expr.clone(),
                        op,
                        bound: bound.clone(),
                        priority: 3,
                    });
                }
            }
        }
    }
}

fn generate_candidates(limits: PolyLimits) -> Vec<Candidate> {
    let mut out = Vec::new();
    let centers = simplex_centers();

    // -------------------------------------------------------------------------
    // Family 1: x^p / (a * x^q + b) across x_0 in {1, 1/2, 1/3, 1/4}
    // -------------------------------------------------------------------------
    for p in 1..=4u32 {
        for q_exp in 1..=5u32 {
            let a_vals: &[i64] = if p <= 3 && q_exp <= 4 {
                &[1, 2, 3]
            } else {
                &[1, 2]
            };
            for &a in a_vals {
                for b in [1i64, 2, 3] {
                    let denom = add_const(scale_term(a, pow_x(q_exp)), b);
                    let expr = E::mk_div(pow_x(p), denom);

                    // Exact rational global maximum when p < q and x^q = p*b / (a*(q-p)) is a q-th power.
                    if p < q_exp {
                        let rhs_ratio = q(i64::from(p) * b, a * i64::from(q_exp - p));
                        if let Some(xmax) = is_exact_qth_power(&rhs_ratio, q_exp)
                            && let Some(fmax) = eval_rat_at(&expr, &xmax)
                        {
                            out.push(Candidate {
                                family: "rat_xp_over_axq_b",
                                slot_key: "global".into(),
                                pattern: expr.clone(),
                                op: RelOp::Le,
                                bound: E::Num(fmax),
                                priority: 0,
                            });
                        }
                    }

                    let use_all_centers = p <= 3 && q_exp <= 4;
                    for (x0, clabel) in &centers {
                        if !use_all_centers && *clabel != "1" {
                            continue;
                        }
                        // Tangent in u = x^q for p == q:
                        // x^q / (a*x^q + b) <= (b*x^q + a*u0^2) / (a*u0 + b)^2 (globally valid).
                        if p == q_exp {
                            let u0 = pow_q(x0, q_exp);
                            let s = q(a, 1) * &u0 + q(b, 1);
                            let s2 = &s * &s;
                            let coeff_xq = q(b, 1) / &s2;
                            let const_c = (q(a, 1) * &u0 * &u0) / &s2;
                            let bound = poly_expr_canonical(
                                &E::mk_add(
                                    E::mk_mul(E::Num(coeff_xq), pow_x(q_exp)),
                                    E::Num(const_c),
                                ),
                                limits,
                            );
                            out.push(Candidate {
                                family: "rat_xp_over_axq_b",
                                slot_key: (*clabel).to_string(),
                                pattern: expr.clone(),
                                op: RelOp::Le,
                                bound,
                                priority: 2,
                            });
                        }

                        add_rational_bounds_at(
                            &mut out,
                            "rat_xp_over_axq_b",
                            &expr,
                            x0,
                            clabel,
                            *clabel == "1" || q_exp <= 2,
                            limits,
                        );
                    }
                }
            }
        }
    }

    // Extra AM-GM rational bounds for x / (x^2 + a) and x^2 / (x^2 + a) at a = 4, 9.
    for (a_val, root) in [(4i64, 2i64), (9, 3)] {
        let denom = add_const(pow_x(2), a_val);
        let f1 = E::mk_div(E::var("x"), denom.clone());
        out.push(Candidate {
            family: "rat_x_over_x2_a",
            slot_key: "global".into(),
            pattern: f1.clone(),
            op: RelOp::Le,
            bound: E::Num(q(1, 2 * root)),
            priority: 0,
        });
        for (x0, clabel) in &centers {
            add_rational_bounds_at(
                &mut out,
                "rat_x_over_x2_a",
                &f1,
                x0,
                clabel,
                *clabel == "1",
                limits,
            );
        }

        let f2 = E::mk_div(pow_x(2), denom);
        out.push(Candidate {
            family: "rat_x2_over_x2_a",
            slot_key: "global".into(),
            pattern: f2.clone(),
            op: RelOp::Le,
            bound: poly_expr_canonical(&E::mk_mul(E::Num(q(1, 2 * root)), E::var("x")), limits),
            priority: 0,
        });
        for (x0, clabel) in &centers {
            add_rational_bounds_at(
                &mut out,
                "rat_x2_over_x2_a",
                &f2,
                x0,
                clabel,
                *clabel == "1",
                limits,
            );
        }
    }

    // -------------------------------------------------------------------------
    // Family 2: 1 / (a * x^q + b) across x_0 in {1, 1/2, 1/3, 1/4}
    // -------------------------------------------------------------------------
    for q_exp in 1..=4u32 {
        let a_vals: &[i64] = if q_exp <= 3 { &[1, 2, 3] } else { &[1, 2] };
        for &a in a_vals {
            for b in [1i64, 2, 3] {
                let denom = add_const(scale_term(a, pow_x(q_exp)), b);
                let expr = E::mk_div(E::int(1), denom);
                let use_all_centers = q_exp <= 3;

                for (x0, clabel) in &centers {
                    if !use_all_centers && *clabel != "1" {
                        continue;
                    }
                    add_rational_bounds_at(
                        &mut out,
                        "rat_1_over_axq_b",
                        &expr,
                        x0,
                        clabel,
                        *clabel == "1" || q_exp <= 2,
                        limits,
                    );

                    // Tangent in u = x^q: 1/(a*x^q + b) >= (2*a*u0 + b - a*x^q)/(a*u0 + b)^2
                    if q_exp >= 2 {
                        let u0 = pow_q(x0, q_exp);
                        let s = q(a, 1) * &u0 + q(b, 1);
                        let s2 = &s * &s;
                        let c0 = (q(2 * a, 1) * &u0 + q(b, 1)) / &s2;
                        let c1 = -q(a, 1) / &s2;
                        let u_tan = poly_expr_canonical(
                            &E::mk_add(E::Num(c0), E::mk_mul(E::Num(c1), pow_x(q_exp))),
                            limits,
                        );
                        out.push(Candidate {
                            family: "rat_1_over_axq_b",
                            slot_key: (*clabel).to_string(),
                            pattern: expr.clone(),
                            op: RelOp::Ge,
                            bound: u_tan,
                            priority: 2,
                        });

                        // Convex-denominator degree-reduction upper bound at x0 = 1:
                        if *clabel == "1" {
                            let lin_c = b - a * i64::from(q_exp - 1);
                            if lin_c >= 0 {
                                let lin_den =
                                    add_const(scale_term(a * i64::from(q_exp), E::var("x")), lin_c);
                                out.push(Candidate {
                                    family: "rat_1_over_axq_b",
                                    slot_key: "1".into(),
                                    pattern: expr.clone(),
                                    op: RelOp::Le,
                                    bound: E::mk_div(E::int(1), lin_den),
                                    priority: 2,
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    for (b_val, root) in [(4i64, 2i64), (9, 3)] {
        let expr = E::mk_div(E::int(1), add_const(pow_x(2), b_val));
        out.push(Candidate {
            family: "rat_1_over_axq_b",
            slot_key: "global".into(),
            pattern: expr.clone(),
            op: RelOp::Le,
            bound: E::mk_div(E::int(1), scale_term(2 * root, E::var("x"))),
            priority: 1,
        });
        for (x0, clabel) in &centers {
            add_rational_bounds_at(
                &mut out,
                "rat_1_over_axq_b",
                &expr,
                x0,
                clabel,
                *clabel == "1",
                limits,
            );
        }
    }

    // -------------------------------------------------------------------------
    // Family 3: (x^p + a) / (b*x + c) and (x^p + a) / (x^q + b)
    //           across x_0 in {1, 1/2, 1/3, 1/4}
    // -------------------------------------------------------------------------
    for p in 1..=3u32 {
        for a in [1i64, 2, 3] {
            for b in [1i64, 2, 3] {
                for c in [1i64, 2, 3] {
                    if p == 1 && a * b == c {
                        continue;
                    }
                    let expr = E::mk_div(
                        add_const(pow_x(p), a),
                        add_const(scale_term(b, E::var("x")), c),
                    );
                    for (x0, clabel) in &centers {
                        add_rational_bounds_at(
                            &mut out,
                            "rat_xp_a_over_bx_c",
                            &expr,
                            x0,
                            clabel,
                            *clabel == "1",
                            limits,
                        );
                    }
                }
            }
        }
    }
    for p in 1..=3u32 {
        for q_exp in 2..=4u32 {
            for a in [1i64, 2] {
                for b in [1i64, 2] {
                    if p == q_exp && a == b {
                        continue;
                    }
                    let expr = E::mk_div(add_const(pow_x(p), a), add_const(pow_x(q_exp), b));
                    let use_all_centers = q_exp <= 3;
                    for (x0, clabel) in &centers {
                        if !use_all_centers && *clabel != "1" {
                            continue;
                        }
                        add_rational_bounds_at(
                            &mut out,
                            "rat_xp_a_over_xq_b",
                            &expr,
                            x0,
                            clabel,
                            *clabel == "1",
                            limits,
                        );
                    }
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Family 4: 1 / (a * x + b)^k (k in 2..=3), 1 / x^k (k in 1..=4),
    //           and 1 / ((1 + x^p) * (1 + x^q)) across x_0 in {1, 1/2, 1/3, 1/4}
    // -------------------------------------------------------------------------
    for a in [1i64, 2, 3] {
        for b in [1i64, 2, 3] {
            for k in 2..=3u32 {
                let base = add_const(scale_term(a, E::var("x")), b);
                let expr = E::mk_div(E::int(1), E::mk_pow(base, E::int(i64::from(k))));
                for (x0, clabel) in &centers {
                    add_rational_bounds_at(
                        &mut out,
                        "rat_1_over_lin_pow",
                        &expr,
                        x0,
                        clabel,
                        *clabel == "1",
                        limits,
                    );
                }
            }
        }
    }
    for k in 1..=4u32 {
        let expr = E::mk_div(E::int(1), pow_x(k));
        for (x0, clabel) in &centers {
            add_rational_bounds_at(
                &mut out,
                "rat_1_over_xk",
                &expr,
                x0,
                clabel,
                *clabel == "1",
                limits,
            );
        }
    }
    for p in 1..=3u32 {
        for q_exp in (p + 1)..=4u32 {
            let expr = E::mk_div(
                E::int(1),
                E::mk_mul(add_const(pow_x(p), 1), add_const(pow_x(q_exp), 1)),
            );
            for (x0, clabel) in &centers {
                if q_exp == 4 && *clabel != "1" {
                    continue;
                }
                add_rational_bounds_at(
                    &mut out,
                    "rat_prod_denom",
                    &expr,
                    x0,
                    clabel,
                    *clabel == "1",
                    limits,
                );
            }
        }
    }

    // -------------------------------------------------------------------------
    // Family 5: Radical sqrt(a*x + b) and 1 / sqrt(a*x + b) across x_0 in {1, 1/2, 1/3, 1/4}
    //           (plus sqrt(x), 1/sqrt(x), and sqrt(x^p + c), 1/sqrt(x^p + c))
    // -------------------------------------------------------------------------
    let sqrt_x = E::Call("sqrt".into(), vec![E::var("x")]);
    // sqrt(x) and 1/sqrt(x) at exact rational square centers x0 in {1, 1/4}
    for (x0, clabel) in [(q(1, 1), "1"), (q(1, 4), "1/4")] {
        if let Some(r) = exact_rational_sqrt(&x0) {
            let r2 = &r * &r;
            let r3 = &r2 * &r;
            let lin_up = poly_expr_canonical(
                &E::mk_div(
                    E::mk_add(E::var("x"), E::Num(r2.clone())),
                    E::Num(q(2, 1) * &r),
                ),
                limits,
            );
            out.push(Candidate {
                family: "rad_sqrt_ax_b",
                slot_key: clabel.to_string(),
                pattern: sqrt_x.clone(),
                op: RelOp::Le,
                bound: lin_up,
                priority: 0,
            });
            let recip = E::mk_div(E::int(1), sqrt_x.clone());
            // Linear tangent lower bound: 1/sqrt(x) >= (3*r^2 - x) / (2*r^3)
            let lin_lo = poly_expr_canonical(
                &E::mk_div(
                    E::mk_sub(E::Num(q(3, 1) * &r2), E::var("x")),
                    E::Num(q(2, 1) * &r3),
                ),
                limits,
            );
            out.push(Candidate {
                family: "rad_1_over_sqrt_ax_b",
                slot_key: format!("{clabel}_lin"),
                pattern: recip.clone(),
                op: RelOp::Ge,
                bound: lin_lo,
                priority: 1,
            });
            // AM-GM rational lower bound: 1/sqrt(x) >= 2*r / (x + r^2)
            let amgm_lo = E::mk_div(E::Num(q(2, 1) * &r), E::mk_add(E::var("x"), E::Num(r2)));
            out.push(Candidate {
                family: "rad_1_over_sqrt_ax_b",
                slot_key: format!("{clabel}_amgm"),
                pattern: recip,
                op: RelOp::Ge,
                bound: amgm_lo,
                priority: 1,
            });
        }
    }

    // Systematic multi-center sqrt(a*x + b) and 1 / sqrt(a*x + b) whenever a*x0 + b = r^2
    for a in 1..=12i64 {
        for b in 0..=12i64 {
            if b == 0 && !(2..=4).contains(&a) {
                continue;
            }
            for (x0, clabel) in &centers {
                let rad_val = q(a, 1) * x0 + q(b, 1);
                let Some(r) = exact_rational_sqrt(&rad_val) else {
                    continue;
                };
                let r2 = &r * &r;
                let r3 = &r2 * &r;
                let rad_variants: Vec<E> = if b == 0 {
                    vec![E::Call("sqrt".into(), vec![scale_term(a, E::var("x"))])]
                } else {
                    vec![
                        E::Call(
                            "sqrt".into(),
                            vec![add_const(scale_term(a, E::var("x")), b)],
                        ),
                        E::Call(
                            "sqrt".into(),
                            vec![const_plus(b, scale_term(a, E::var("x")))],
                        ),
                    ]
                };

                // Upper linear tangent: sqrt(a*x + b) <= (a*x + b + r^2) / (2*r)
                let up_raw = E::mk_div(
                    E::mk_add(scale_term(a, E::var("x")), E::Num(q(b, 1) + &r2)),
                    E::Num(q(2, 1) * &r),
                );
                let up_lin = poly_expr_canonical(&up_raw, limits);

                // Lower linear tangent for reciprocal:
                // 1 / sqrt(a*x + b) >= (3*r^2 - a*x - b) / (2*r^3)
                let rec_lin_raw = E::mk_div(
                    E::mk_sub(E::Num(q(3, 1) * &r2 - q(b, 1)), scale_term(a, E::var("x"))),
                    E::Num(q(2, 1) * &r3),
                );
                let rec_lin = poly_expr_canonical(&rec_lin_raw, limits);

                // Lower AM-GM rational bound for reciprocal:
                // 1 / sqrt(a*x + b) >= 2*r / (a*x + b + r^2)
                let rec_amgm_den = poly_expr_canonical(
                    &E::mk_add(scale_term(a, E::var("x")), E::Num(q(b, 1) + &r2)),
                    limits,
                );
                let rec_amgm = E::mk_div(E::Num(q(2, 1) * &r), rec_amgm_den);

                for pat in rad_variants {
                    out.push(Candidate {
                        family: "rad_sqrt_ax_b",
                        slot_key: (*clabel).to_string(),
                        pattern: pat.clone(),
                        op: RelOp::Le,
                        bound: up_lin.clone(),
                        priority: 1,
                    });
                    let recip = E::mk_div(E::int(1), pat);
                    out.push(Candidate {
                        family: "rad_1_over_sqrt_ax_b",
                        slot_key: format!("{clabel}_lin"),
                        pattern: recip.clone(),
                        op: RelOp::Ge,
                        bound: rec_lin.clone(),
                        priority: 1,
                    });
                    out.push(Candidate {
                        family: "rad_1_over_sqrt_ax_b",
                        slot_key: format!("{clabel}_amgm"),
                        pattern: recip,
                        op: RelOp::Ge,
                        bound: rec_amgm.clone(),
                        priority: 1,
                    });
                }
            }
        }
    }

    // Also keep x_0 = 0 AM-GM upper bounds for sqrt(a*x + c^2) (e.g., sqrt(x+1), sqrt(2x+1), sqrt(x+4))
    for c in [1i64, 2] {
        let b = c * c;
        for a in [1i64, 2] {
            let bound = poly_expr_canonical(
                &E::mk_div(add_const(scale_term(a, E::var("x")), 2 * b), E::int(2 * c)),
                limits,
            );
            let variants = [
                E::Call(
                    "sqrt".into(),
                    vec![add_const(scale_term(a, E::var("x")), b)],
                ),
                E::Call(
                    "sqrt".into(),
                    vec![const_plus(b, scale_term(a, E::var("x")))],
                ),
            ];
            for pat in variants {
                out.push(Candidate {
                    family: "rad_sqrt_ax_b",
                    slot_key: "0".into(),
                    pattern: pat,
                    op: RelOp::Le,
                    bound: bound.clone(),
                    priority: 2,
                });
            }
        }
    }

    // Higher-power radical sqrt(x^p + k^2 - 1) and 1 / sqrt(x^p + k^2 - 1) at x_0 = 1
    for k in [2i64, 3] {
        let c = k * k - 1;
        for p in 2..=4u32 {
            let rad_variants = [
                E::Call("sqrt".into(), vec![add_const(pow_x(p), c)]),
                E::Call("sqrt".into(), vec![const_plus(c, pow_x(p))]),
            ];
            let v0 = q(k, 1);
            let d0 = q(i64::from(p), 2 * k);
            let lin = affine_expr_at(&q(1, 1), &v0, &d0, limits);
            let amgm_up = poly_expr_canonical(
                &E::mk_div(add_const(pow_x(p), c + k * k), E::int(2 * k)),
                limits,
            );

            for rad in &rad_variants {
                for op in [RelOp::Ge, RelOp::Le] {
                    out.push(Candidate {
                        family: "rad_sqrt_xp_c",
                        slot_key: "1".into(),
                        pattern: rad.clone(),
                        op,
                        bound: lin.clone(),
                        priority: 1,
                    });
                }
                out.push(Candidate {
                    family: "rad_sqrt_xp_c",
                    slot_key: "1_amgm".into(),
                    pattern: rad.clone(),
                    op: RelOp::Le,
                    bound: amgm_up.clone(),
                    priority: 2,
                });

                let recip = E::mk_div(E::int(1), rad.clone());
                out.push(Candidate {
                    family: "rad_1_over_sqrt_xp_c",
                    slot_key: "1_amgm".into(),
                    pattern: recip.clone(),
                    op: RelOp::Ge,
                    bound: E::mk_div(E::int(2 * k), add_const(pow_x(p), c + k * k)),
                    priority: 2,
                });
                let lin_den_const = 2 * k * k - i64::from(p);
                if lin_den_const > 0 {
                    let lin_den = add_const(scale_term(i64::from(p), E::var("x")), lin_den_const);
                    out.push(Candidate {
                        family: "rad_1_over_sqrt_xp_c",
                        slot_key: "1".into(),
                        pattern: recip,
                        op: RelOp::Le,
                        bound: E::mk_div(E::int(2 * k), lin_den),
                        priority: 2,
                    });
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Family 6: Radical x / sqrt(a * x^2 + b) and x / sqrt(a * x + b)
    //           across x_0 in {1, 1/2, 1/3, 1/4}
    // -------------------------------------------------------------------------
    for a in 1..=16i64 {
        for b in 1..=9i64 {
            for (x0, clabel) in &centers {
                // x / sqrt(a * x^2 + b): exact when a*x0^2 + b = r^2
                let rad2_val = q(a, 1) * x0 * x0 + q(b, 1);
                if let Some(r) = exact_rational_sqrt(&rad2_val) {
                    let r2 = &r * &r;
                    let r3 = &r2 * &r;
                    let rad2_variants = [
                        E::Call("sqrt".into(), vec![add_const(scale_term(a, pow_x(2)), b)]),
                        E::Call("sqrt".into(), vec![const_plus(b, scale_term(a, pow_x(2)))]),
                    ];
                    // Linear upper tangent: (b*x + a*x0^3) / r^3
                    let tan_up2 = poly_expr_canonical(
                        &E::mk_div(
                            E::mk_add(scale_term(b, E::var("x")), E::Num(q(a, 1) * pow_q(x0, 3))),
                            E::Num(r3),
                        ),
                        limits,
                    );
                    // AM-GM lower bound: 2*r*x / (a*x^2 + b + r^2)
                    let amgm_lo2 = E::mk_div(
                        E::mk_mul(E::Num(q(2, 1) * &r), E::var("x")),
                        poly_expr_canonical(
                            &E::mk_add(scale_term(a, pow_x(2)), E::Num(q(b, 1) + &r2)),
                            limits,
                        ),
                    );
                    for rad in &rad2_variants {
                        let pat = E::mk_div(E::var("x"), rad.clone());
                        out.push(Candidate {
                            family: "rad_x_over_sqrt_quad",
                            slot_key: (*clabel).to_string(),
                            pattern: pat.clone(),
                            op: RelOp::Le,
                            bound: tan_up2.clone(),
                            priority: 1,
                        });
                        out.push(Candidate {
                            family: "rad_x_over_sqrt_quad",
                            slot_key: (*clabel).to_string(),
                            pattern: pat,
                            op: RelOp::Ge,
                            bound: amgm_lo2.clone(),
                            priority: 2,
                        });
                    }
                }

                // x / sqrt(a * x + b): exact when a*x0 + b = r^2 (for a <= 9)
                if a <= 9 {
                    let rad1_val = q(a, 1) * x0 + q(b, 1);
                    if let Some(r) = exact_rational_sqrt(&rad1_val) {
                        let r2 = &r * &r;
                        let r3 = &r2 * &r;
                        let rad1_variants = [
                            E::Call(
                                "sqrt".into(),
                                vec![add_const(scale_term(a, E::var("x")), b)],
                            ),
                            E::Call(
                                "sqrt".into(),
                                vec![const_plus(b, scale_term(a, E::var("x")))],
                            ),
                        ];
                        // Linear upper tangent: ((a*x0 + 2*b)*x + a*x0^2) / (2*r^3)
                        let slope_num = q(a, 1) * x0 + q(2 * b, 1);
                        let const_num = q(a, 1) * x0 * x0;
                        let tan_up1 = poly_expr_canonical(
                            &E::mk_div(
                                E::mk_add(
                                    E::mk_mul(E::Num(slope_num), E::var("x")),
                                    E::Num(const_num),
                                ),
                                E::Num(q(2, 1) * &r3),
                            ),
                            limits,
                        );
                        let amgm_lo1 = E::mk_div(
                            E::mk_mul(E::Num(q(2, 1) * &r), E::var("x")),
                            poly_expr_canonical(
                                &E::mk_add(scale_term(a, E::var("x")), E::Num(q(b, 1) + &r2)),
                                limits,
                            ),
                        );
                        for rad in &rad1_variants {
                            let pat = E::mk_div(E::var("x"), rad.clone());
                            out.push(Candidate {
                                family: "rad_x_over_sqrt_lin",
                                slot_key: (*clabel).to_string(),
                                pattern: pat.clone(),
                                op: RelOp::Le,
                                bound: tan_up1.clone(),
                                priority: 1,
                            });
                            out.push(Candidate {
                                family: "rad_x_over_sqrt_lin",
                                slot_key: (*clabel).to_string(),
                                pattern: pat,
                                op: RelOp::Ge,
                                bound: amgm_lo1.clone(),
                                priority: 2,
                            });
                        }
                    }
                }
            }
        }
    }

    // x^p / sqrt(x^q + k^2 - 1) for p in 2..=3, q in 1..=4 at x_0 = 1
    for k in [2i64, 3] {
        let k2 = k * k;
        let k3 = k * k * k;
        let c = k2 - 1;
        for p in 2..=3u32 {
            for q_exp in 1..=4u32 {
                let rad = E::Call("sqrt".into(), vec![add_const(pow_x(q_exp), c)]);
                let pat = E::mk_div(pow_x(p), rad);
                let v0 = q(1, k);
                let d0 = q(2 * i64::from(p) * k2 - i64::from(q_exp), 2 * k3);
                let lin = affine_expr_at(&q(1, 1), &v0, &d0, limits);
                for op in [RelOp::Ge, RelOp::Le] {
                    out.push(Candidate {
                        family: "rad_xp_over_sqrt_xq",
                        slot_key: "1".into(),
                        pattern: pat.clone(),
                        op,
                        bound: lin.clone(),
                        priority: 1,
                    });
                }
                let amgm_lo =
                    E::mk_div(scale_term(2 * k, pow_x(p)), add_const(pow_x(q_exp), c + k2));
                out.push(Candidate {
                    family: "rad_xp_over_sqrt_xq",
                    slot_key: "1".into(),
                    pattern: pat,
                    op: RelOp::Ge,
                    bound: amgm_lo,
                    priority: 2,
                });
            }
        }
    }

    // -------------------------------------------------------------------------
    // Family 7: Radical sqrt(x) / (x + a) at x_0 in {1, 1/4}
    // -------------------------------------------------------------------------
    for (a_val, root) in [(1i64, 1i64), (4, 2), (9, 3)] {
        let pat = E::mk_div(sqrt_x.clone(), add_const(E::var("x"), a_val));
        out.push(Candidate {
            family: "rad_sqrt_x_over_x_a",
            slot_key: "global".into(),
            pattern: pat,
            op: RelOp::Le,
            bound: E::Num(q(1, 2 * root)),
            priority: 0,
        });
    }
    for a_val in [1i64, 2, 3, 4] {
        let pat = E::mk_div(sqrt_x.clone(), add_const(E::var("x"), a_val));
        for (x0, clabel) in [(q(1, 1), "1"), (q(1, 4), "1/4")] {
            let Some(r) = exact_rational_sqrt(&x0) else {
                continue;
            };
            let den = &x0 + q(a_val, 1);
            let v0 = &r / &den;
            // d/dx [sqrt(x) / (x + a)] = (a - x) / (2 * sqrt(x) * (x + a)^2)
            let d0 = (q(a_val, 1) - &x0) / (q(2, 1) * &r * &den * &den);
            let lin = affine_expr_at(&x0, &v0, &d0, limits);
            out.push(Candidate {
                family: "rad_sqrt_x_over_x_a",
                slot_key: clabel.to_string(),
                pattern: pat.clone(),
                op: RelOp::Le,
                bound: lin,
                priority: 1,
            });
        }
    }

    generate_2var_candidates(&mut out, limits);
    generate_stage8_candidates(&mut out, limits);
    generate_stage13_homog_quad_rad_candidates(&mut out, limits);

    out
}

fn pow_var(name: &str, p: u32) -> E {
    match p {
        0 => E::int(1),
        1 => E::var(name),
        k => E::mk_pow(E::var(name), E::int(i64::from(k))),
    }
}

fn lin_xy(a: i64, b: i64) -> E {
    E::mk_add(scale_term(a, E::var("x")), scale_term(b, E::var("y")))
}

fn quad_xy(k: i64) -> E {
    let x2 = pow_var("x", 2);
    let y2 = pow_var("y", 2);
    let xy = E::mk_mul(E::var("x"), E::var("y"));
    if k == 0 {
        E::mk_add(x2, y2)
    } else if k == 1 {
        E::mk_add(E::mk_add(x2, xy), y2)
    } else if k == -1 {
        E::mk_add(E::mk_sub(x2, xy), y2)
    } else if k > 0 {
        E::mk_add(E::mk_add(x2, E::mk_mul(E::int(k), xy)), y2)
    } else {
        E::mk_add(E::mk_sub(x2, E::mk_mul(E::int(-k), xy)), y2)
    }
}

fn canonical_rat_expr(e: &E, limits: PolyLimits) -> E {
    if let Ok((n, d)) = Poly::rational_from_expr(e, limits) {
        if d == Poly::one() {
            n.to_expr()
        } else {
            E::mk_div(n.to_expr(), d.to_expr())
        }
    } else {
        e.clone()
    }
}

/// Stage 3 `[1/1]` Padé rational lower bound for `sqrt(x^2 + 2*a*x*y + y^2)` at rational `c`:
/// `c*(x + y) + 2*(1 - c)*(x - y)^2*(x + y) / ((1 + c)*(x + y)^2 + (1 - c)*(x - y)^2)`.
fn pade11_lower_bound(c: &Q, limits: PolyLimits) -> E {
    let x = E::var("x");
    let y = E::var("y");
    let xpy = E::mk_add(x.clone(), y.clone());
    let xmy = E::mk_sub(x, y);
    let xpy2 = E::mk_pow(xpy.clone(), E::int(2));
    let xmy2 = E::mk_pow(xmy, E::int(2));
    let one_minus_c = Q::one() - c;
    let one_plus_c = Q::one() + c;
    let num_extra = E::mk_mul(
        E::Num(q(2, 1) * &one_minus_c),
        E::mk_mul(xmy2.clone(), xpy.clone()),
    );
    let den_extra = E::mk_add(
        E::mk_mul(E::Num(one_plus_c), xpy2),
        E::mk_mul(E::Num(one_minus_c), xmy2),
    );
    let raw = E::mk_add(
        E::mk_mul(E::Num(c.clone()), xpy),
        E::mk_div(num_extra, den_extra),
    );
    canonical_rat_expr(&raw, limits)
}

fn generate_2var_candidates(out: &mut Vec<Candidate>, limits: PolyLimits) {
    let x = E::var("x");
    let y = E::var("y");
    let xpy = E::mk_add(x.clone(), y.clone());
    let xmy = E::mk_sub(x.clone(), y.clone());
    let xy = E::mk_mul(x.clone(), y.clone());
    let x2 = pow_var("x", 2);
    let y2 = pow_var("y", 2);
    let x3 = pow_var("x", 3);
    let y3 = pow_var("y", 3);
    let centers = simplex_centers();

    // -------------------------------------------------------------------------
    // Family 8 (2-var): sqrt(x^2 + 2*a*x*y + y^2) lower & upper rational bounds
    // -------------------------------------------------------------------------
    // a = -1/2: sqrt(x^2 - x*y + y^2) (exact rational c = 1/2)
    let rad_m1 = E::Call("sqrt".into(), vec![quad_xy(-1)]);
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "lin".into(),
        pattern: rad_m1.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(xpy.clone(), E::int(2)),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "secant".into(),
        pattern: rad_m1.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(E::mk_add(x2.clone(), y2.clone()), xpy.clone()),
        priority: 1,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "pade11".into(),
        pattern: rad_m1.clone(),
        op: RelOp::Ge,
        bound: pade11_lower_bound(&q(1, 2), limits),
        priority: 1,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "upper".into(),
        pattern: rad_m1.clone(),
        op: RelOp::Le,
        bound: xpy.clone(),
        priority: 1,
    });
    out.push(Candidate {
        family: "bi_rad_quad_recip",
        slot_key: "upper".into(),
        pattern: E::mk_div(E::int(1), rad_m1),
        op: RelOp::Le,
        bound: E::mk_div(E::int(2), xpy.clone()),
        priority: 0,
    });

    // a = 0: sqrt(x^2 + y^2) (rationalized lower & upper bounds + Stage 3 [1/1] Pade)
    let rad_0 = E::Call("sqrt".into(), vec![quad_xy(0)]);
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "lin_7_10".into(),
        pattern: rad_0.clone(),
        op: RelOp::Ge,
        bound: poly_expr_canonical(&E::mk_mul(E::Num(q(7, 10)), xpy.clone()), limits),
        priority: 1,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "lin_12_17".into(),
        pattern: rad_0.clone(),
        op: RelOp::Ge,
        bound: poly_expr_canonical(&E::mk_mul(E::Num(q(12, 17)), xpy.clone()), limits),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "quad_rat".into(),
        pattern: rad_0.clone(),
        op: RelOp::Ge,
        bound: canonical_rat_expr(
            &E::mk_add(
                E::mk_div(xpy.clone(), E::int(2)),
                E::mk_div(E::mk_pow(xmy, E::int(2)), E::mk_mul(E::int(4), xpy.clone())),
            ),
            limits,
        ),
        priority: 2,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "secant".into(),
        pattern: rad_0.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(E::mk_add(x2.clone(), y2.clone()), xpy.clone()),
        priority: 2,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "pade11_12_17".into(),
        pattern: rad_0.clone(),
        op: RelOp::Ge,
        bound: pade11_lower_bound(&q(12, 17), limits),
        priority: 1,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "upper_lin".into(),
        pattern: rad_0.clone(),
        op: RelOp::Le,
        bound: xpy.clone(),
        priority: 1,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "upper_rat".into(),
        pattern: rad_0.clone(),
        op: RelOp::Le,
        bound: E::mk_div(quad_xy(1), xpy.clone()),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rad_quad_recip",
        slot_key: "lower".into(),
        pattern: E::mk_div(E::int(1), rad_0),
        op: RelOp::Ge,
        bound: E::mk_div(E::int(1), xpy.clone()),
        priority: 1,
    });

    // a = +1/2: sqrt(x^2 + x*y + y^2) (rationalized lower & upper bounds + Stage 3 [1/1] Pade)
    let rad_p1 = E::Call("sqrt".into(), vec![quad_xy(1)]);
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "lin_5_6".into(),
        pattern: rad_p1.clone(),
        op: RelOp::Ge,
        bound: poly_expr_canonical(&E::mk_mul(E::Num(q(5, 6)), xpy.clone()), limits),
        priority: 1,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "lin_6_7".into(),
        pattern: rad_p1.clone(),
        op: RelOp::Ge,
        bound: poly_expr_canonical(&E::mk_mul(E::Num(q(6, 7)), xpy.clone()), limits),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "pade11_6_7".into(),
        pattern: rad_p1.clone(),
        op: RelOp::Ge,
        bound: pade11_lower_bound(&q(6, 7), limits),
        priority: 1,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "upper_lin".into(),
        pattern: rad_p1.clone(),
        op: RelOp::Le,
        bound: xpy.clone(),
        priority: 1,
    });
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "upper_rat".into(),
        pattern: rad_p1.clone(),
        op: RelOp::Le,
        bound: canonical_rat_expr(
            &E::mk_div(
                E::mk_add(
                    E::mk_add(
                        E::mk_mul(E::int(2), x2.clone()),
                        E::mk_mul(E::int(3), xy.clone()),
                    ),
                    E::mk_mul(E::int(2), y2.clone()),
                ),
                E::mk_mul(E::int(2), xpy.clone()),
            ),
            limits,
        ),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rad_quad_recip",
        slot_key: "lower".into(),
        pattern: E::mk_div(E::int(1), rad_p1),
        op: RelOp::Ge,
        bound: E::mk_div(E::int(1), xpy.clone()),
        priority: 1,
    });

    // Exact QM-AM and quadratic-radical Cauchy upper bounds:
    // sqrt(2*x^2 + 2*y^2) >= x + y, sqrt(x^2 + 7*x*y + y^2) <= 3*(x+y)/2, sqrt(x^2 + 14*x*y + y^2) <= 2*(x+y)
    let rad_2x2_2y2 = E::Call(
        "sqrt".into(),
        vec![E::mk_add(
            E::mk_mul(E::int(2), x2.clone()),
            E::mk_mul(E::int(2), y2.clone()),
        )],
    );
    out.push(Candidate {
        family: "bi_rad_quad",
        slot_key: "qmam".into(),
        pattern: rad_2x2_2y2.clone(),
        op: RelOp::Ge,
        bound: xpy.clone(),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rad_quad_recip",
        slot_key: "qmam".into(),
        pattern: E::mk_div(E::int(1), rad_2x2_2y2),
        op: RelOp::Le,
        bound: E::mk_div(E::int(1), xpy.clone()),
        priority: 0,
    });
    for (k, mult) in [(7i64, q(3, 2)), (14, q(2, 1))] {
        out.push(Candidate {
            family: "bi_rad_quad",
            slot_key: "exact_upper".into(),
            pattern: E::Call("sqrt".into(), vec![quad_xy(k)]),
            op: RelOp::Le,
            bound: poly_expr_canonical(&E::mk_mul(E::Num(mult), xpy.clone()), limits),
            priority: 0,
        });
    }

    // -------------------------------------------------------------------------
    // Family 9 (2-var): Geometric mean sqrt(x*y) and 1 / sqrt(x*y)
    // -------------------------------------------------------------------------
    let sqrt_xy = E::Call("sqrt".into(), vec![xy.clone()]);
    out.push(Candidate {
        family: "bi_rad_geom",
        slot_key: "amgm".into(),
        pattern: sqrt_xy.clone(),
        op: RelOp::Le,
        bound: E::mk_div(xpy.clone(), E::int(2)),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rad_geom",
        slot_key: "gmhm".into(),
        pattern: sqrt_xy.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(E::mk_mul(E::int(2), xy.clone()), xpy.clone()),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rad_geom",
        slot_key: "hmgm".into(),
        pattern: E::mk_div(E::int(1), sqrt_xy),
        op: RelOp::Ge,
        bound: E::mk_div(E::int(2), xpy.clone()),
        priority: 0,
    });

    // -------------------------------------------------------------------------
    // Family 10 (2-var): Homogeneous rational Cauchy/AM-GM tangent lower bounds
    //   x^2 / (a*x + b*y), x^3 / (x + y)^2, x^3 / (x^2 + y^2),
    //   x^3 / (x^2 + x*y + y^2), x^p / y^(p-1)
    // -------------------------------------------------------------------------
    for a in 1..=3i64 {
        for b in 1..=3i64 {
            let pat = E::mk_div(x2.clone(), lin_xy(a, b));
            let denom_sq = (a + b) * (a + b);
            let bound = poly_expr_canonical(
                &E::mk_div(
                    E::mk_sub(
                        E::mk_mul(E::int(a + 2 * b), x.clone()),
                        scale_term(b, y.clone()),
                    ),
                    E::int(denom_sq),
                ),
                limits,
            );
            out.push(Candidate {
                family: "bi_rat_x2_over_lin",
                slot_key: "homog".into(),
                pattern: pat,
                op: RelOp::Ge,
                bound,
                priority: 0,
            });
        }
    }
    out.push(Candidate {
        family: "bi_rat_x2_over_lin",
        slot_key: "homog".into(),
        pattern: E::mk_div(x3.clone(), E::mk_pow(xpy.clone(), E::int(2))),
        op: RelOp::Ge,
        bound: poly_expr_canonical(
            &E::mk_div(
                E::mk_sub(E::mk_mul(E::int(2), x.clone()), y.clone()),
                E::int(4),
            ),
            limits,
        ),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rat_x2_over_lin",
        slot_key: "homog".into(),
        pattern: E::mk_div(x3.clone(), quad_xy(0)),
        op: RelOp::Ge,
        bound: poly_expr_canonical(
            &E::mk_div(
                E::mk_sub(E::mk_mul(E::int(2), x.clone()), y.clone()),
                E::int(2),
            ),
            limits,
        ),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rat_x2_over_lin",
        slot_key: "homog".into(),
        pattern: E::mk_div(x3.clone(), quad_xy(1)),
        op: RelOp::Ge,
        bound: poly_expr_canonical(
            &E::mk_div(
                E::mk_sub(E::mk_mul(E::int(2), x.clone()), y.clone()),
                E::int(3),
            ),
            limits,
        ),
        priority: 0,
    });
    for p in 2..=4u32 {
        let pat = E::mk_div(pow_var("x", p), pow_var("y", p - 1));
        let bound = poly_expr_canonical(
            &E::mk_sub(
                E::mk_mul(E::int(i64::from(p)), x.clone()),
                scale_term(i64::from(p - 1), y.clone()),
            ),
            limits,
        );
        out.push(Candidate {
            family: "bi_rat_xp_over_ym",
            slot_key: "homog".into(),
            pattern: pat,
            op: RelOp::Ge,
            bound,
            priority: 0,
        });
    }

    // -------------------------------------------------------------------------
    // Family 11 (2-var): Symmetric rational means & x*y / (a*x + b*y)
    // -------------------------------------------------------------------------
    let contra = E::mk_div(E::mk_add(x2.clone(), y2.clone()), xpy.clone());
    out.push(Candidate {
        family: "bi_rat_mean_sym",
        slot_key: "lower".into(),
        pattern: contra.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(xpy.clone(), E::int(2)),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rat_mean_sym",
        slot_key: "upper".into(),
        pattern: contra,
        op: RelOp::Le,
        bound: xpy.clone(),
        priority: 0,
    });

    let lehmer3 = E::mk_div(
        E::mk_add(x3.clone(), y3.clone()),
        E::mk_add(x2.clone(), y2.clone()),
    );
    out.push(Candidate {
        family: "bi_rat_mean_sym",
        slot_key: "lower".into(),
        pattern: lehmer3.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(xpy.clone(), E::int(2)),
        priority: 0,
    });
    out.push(Candidate {
        family: "bi_rat_mean_sym",
        slot_key: "upper".into(),
        pattern: lehmer3,
        op: RelOp::Le,
        bound: xpy.clone(),
        priority: 0,
    });

    let sum_cubes_div = E::mk_div(E::mk_add(x3, y3), xpy.clone());
    out.push(Candidate {
        family: "bi_rat_mean_sym",
        slot_key: "lower_quad".into(),
        pattern: sum_cubes_div,
        op: RelOp::Ge,
        bound: poly_expr_canonical(
            &E::mk_div(E::mk_pow(xpy.clone(), E::int(2)), E::int(4)),
            limits,
        ),
        priority: 0,
    });

    for a in 1..=3i64 {
        for b in 1..=3i64 {
            let pat = E::mk_div(xy.clone(), lin_xy(a, b));
            let denom_sq = (a + b) * (a + b);
            let bound = poly_expr_canonical(&E::mk_div(lin_xy(b, a), E::int(denom_sq)), limits);
            out.push(Candidate {
                family: "bi_rat_xy_over_lin",
                slot_key: "homog".into(),
                pattern: pat,
                op: RelOp::Le,
                bound,
                priority: 0,
            });
        }
    }
    for k in [-1i64, 0, 1, 2] {
        out.push(Candidate {
            family: "bi_rat_xy_over_quad",
            slot_key: "global".into(),
            pattern: E::mk_div(xy.clone(), quad_xy(k)),
            op: RelOp::Le,
            bound: E::Num(q(1, k + 2)),
            priority: 0,
        });
    }

    // -------------------------------------------------------------------------
    // Family 12 (2-var): 1 / (a*x + b*y) rational AM-GM decoupling upper bounds
    //   and multi-center linear tangent lower bounds
    // -------------------------------------------------------------------------
    for a in 1..=3i64 {
        for b in 1..=3i64 {
            let pat = E::mk_div(E::int(1), lin_xy(a, b));
            let sep_bound = E::mk_div(
                E::mk_add(
                    E::mk_div(E::int(1), scale_term(a, x.clone())),
                    E::mk_div(E::int(1), scale_term(b, y.clone())),
                ),
                E::int(4),
            );
            out.push(Candidate {
                family: "bi_rat_recip_lin",
                slot_key: "decouple".into(),
                pattern: pat.clone(),
                op: RelOp::Le,
                bound: sep_bound,
                priority: 0,
            });
            if a <= 2 && b <= 2 {
                for (c0, clabel) in &centers {
                    let s = q(a + b, 1) * c0;
                    let s2 = &s * &s;
                    let tan_lo = poly_expr_canonical(
                        &E::mk_div(E::mk_sub(E::Num(q(2, 1) * &s), lin_xy(a, b)), E::Num(s2)),
                        limits,
                    );
                    out.push(Candidate {
                        family: "bi_rat_recip_lin",
                        slot_key: (*clabel).to_string(),
                        pattern: pat.clone(),
                        op: RelOp::Ge,
                        bound: tan_lo,
                        priority: 1,
                    });
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Family 13 (2-var): Quadratic-denominator decoupling bounds
    //   1 / (x^2 + k*x*y + y^2), (x + y) / (x^2 + k*x*y + y^2), x / (x^2 + k*x*y + y^2)
    // -------------------------------------------------------------------------
    for k in [-1i64, 0, 1, 2] {
        let qd = quad_xy(k);
        let c_den = k + 2;
        out.push(Candidate {
            family: "bi_rat_quad_decouple",
            slot_key: "sep_sq".into(),
            pattern: E::mk_div(E::int(1), qd.clone()),
            op: RelOp::Le,
            bound: E::mk_div(
                E::mk_add(
                    E::mk_div(E::int(1), x2.clone()),
                    E::mk_div(E::int(1), y2.clone()),
                ),
                E::int(2 * c_den),
            ),
            priority: 0,
        });
        out.push(Candidate {
            family: "bi_rat_quad_decouple",
            slot_key: "amgm_xy".into(),
            pattern: E::mk_div(E::int(1), qd.clone()),
            op: RelOp::Le,
            bound: E::mk_div(E::int(1), scale_term(c_den, xy.clone())),
            priority: 1,
        });
        out.push(Candidate {
            family: "bi_rat_quad_decouple",
            slot_key: "sep_lin".into(),
            pattern: E::mk_div(xpy.clone(), qd.clone()),
            op: RelOp::Le,
            bound: E::mk_div(
                E::mk_add(
                    E::mk_div(E::int(1), x.clone()),
                    E::mk_div(E::int(1), y.clone()),
                ),
                E::int(c_den),
            ),
            priority: 0,
        });
        out.push(Candidate {
            family: "bi_rat_quad_decouple",
            slot_key: "sep_x".into(),
            pattern: E::mk_div(x.clone(), qd),
            op: RelOp::Le,
            bound: E::mk_div(E::int(1), scale_term(c_den, y.clone())),
            priority: 0,
        });
    }
}

fn generate_stage8_candidates(out: &mut Vec<Candidate>, limits: PolyLimits) {
    let x = E::var("x");
    let y = E::var("y");
    let z = E::var("z");
    let x2 = pow_var("x", 2);
    let y2 = pow_var("y", 2);
    let z2 = pow_var("z", 2);
    let x3 = pow_var("x", 3);
    let y3 = pow_var("y", 3);
    let x4 = pow_var("x", 4);
    let y4 = pow_var("y", 4);
    let xpy = E::mk_add(x.clone(), y.clone());
    let xpypz = E::mk_add(xpy.clone(), z.clone());
    let x_plus_y2 = E::mk_add(x.clone(), y2.clone());
    let pade_den = E::mk_add(
        E::mk_add(
            x2.clone(),
            E::mk_mul(E::int(6), E::mk_mul(x.clone(), y2.clone())),
        ),
        y4.clone(),
    );

    // -------------------------------------------------------------------------
    // Family 14: Gauge-parametric sqrt(x) and 1/sqrt(x) bounds (x > 0, y > 0)
    // -------------------------------------------------------------------------
    let sqrt_x = E::Call("sqrt".into(), vec![x.clone()]);
    let inv_sqrt_x = E::mk_div(E::int(1), sqrt_x.clone());
    let num_4y_xpy2 = E::mk_mul(E::mk_mul(E::int(4), y.clone()), x_plus_y2.clone());
    let num_4xy_xpy2 = E::mk_mul(
        E::mk_mul(E::int(4), E::mk_mul(x.clone(), y.clone())),
        x_plus_y2.clone(),
    );

    out.push(Candidate {
        family: "gauge_sqrt",
        slot_key: "gauge_amgm".into(),
        pattern: inv_sqrt_x.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(E::mk_mul(E::int(2), y.clone()), x_plus_y2.clone()),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_sqrt",
        slot_key: "gauge_pade".into(),
        pattern: inv_sqrt_x.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(num_4y_xpy2.clone(), pade_den.clone()),
        priority: 1,
    });
    out.push(Candidate {
        family: "gauge_sqrt",
        slot_key: "gauge_amgm".into(),
        pattern: inv_sqrt_x.clone(),
        op: RelOp::Le,
        bound: E::mk_div(
            x_plus_y2.clone(),
            E::mk_mul(E::int(2), E::mk_mul(x.clone(), y.clone())),
        ),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_sqrt",
        slot_key: "gauge_pade".into(),
        pattern: inv_sqrt_x,
        op: RelOp::Le,
        bound: E::mk_div(pade_den.clone(), num_4xy_xpy2.clone()),
        priority: 1,
    });
    out.push(Candidate {
        family: "gauge_sqrt",
        slot_key: "gauge_amgm".into(),
        pattern: sqrt_x.clone(),
        op: RelOp::Le,
        bound: E::mk_div(x_plus_y2.clone(), E::mk_mul(E::int(2), y.clone())),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_sqrt",
        slot_key: "gauge_pade".into(),
        pattern: sqrt_x.clone(),
        op: RelOp::Le,
        bound: E::mk_div(pade_den.clone(), num_4y_xpy2.clone()),
        priority: 1,
    });
    out.push(Candidate {
        family: "gauge_sqrt",
        slot_key: "gauge_amgm".into(),
        pattern: sqrt_x.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(
            E::mk_mul(E::int(2), E::mk_mul(x.clone(), y.clone())),
            x_plus_y2.clone(),
        ),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_sqrt",
        slot_key: "gauge_pade".into(),
        pattern: sqrt_x,
        op: RelOp::Ge,
        bound: E::mk_div(num_4xy_xpy2.clone(), pade_den.clone()),
        priority: 1,
    });

    // -------------------------------------------------------------------------
    // Family 15: Gauge-parametric sqrt(m*x) and 1/sqrt(m*x) for m in
    //   {2, 3, 5, 6, 7, 10, 12, 15} via RadicalLift on sqrt(m) and sqrt(m*x)
    // -------------------------------------------------------------------------
    for m in [2i64, 3, 5, 6, 7, 10, 12, 15] {
        let mx = E::mk_mul(E::int(m), x.clone());
        let sqrt_mx = E::Call("sqrt".into(), vec![mx.clone()]);
        let inv_sqrt_mx = E::mk_div(E::int(1), sqrt_mx.clone());
        let sqrt_m = E::Call("sqrt".into(), vec![E::int(m)]);
        let mx_plus_y2 = E::mk_add(mx.clone(), y2.clone());

        // Constant-radical sqrt(m) gauge bounds (equality at x = y^2)
        out.push(Candidate {
            family: "gauge_sqrt_mx",
            slot_key: "gauge_cm_amgm".into(),
            pattern: inv_sqrt_mx.clone(),
            op: RelOp::Ge,
            bound: E::mk_div(
                E::mk_mul(E::mk_mul(E::int(2), y.clone()), sqrt_m.clone()),
                E::mk_mul(E::int(m), x_plus_y2.clone()),
            ),
            priority: 0,
        });
        out.push(Candidate {
            family: "gauge_sqrt_mx",
            slot_key: "gauge_cm_pade".into(),
            pattern: inv_sqrt_mx.clone(),
            op: RelOp::Ge,
            bound: E::mk_div(
                E::mk_mul(num_4y_xpy2.clone(), sqrt_m.clone()),
                E::mk_mul(E::int(m), pade_den.clone()),
            ),
            priority: 1,
        });
        out.push(Candidate {
            family: "gauge_sqrt_mx",
            slot_key: "gauge_cm_amgm".into(),
            pattern: sqrt_mx.clone(),
            op: RelOp::Le,
            bound: E::mk_div(
                E::mk_mul(sqrt_m.clone(), x_plus_y2.clone()),
                E::mk_mul(E::int(2), y.clone()),
            ),
            priority: 0,
        });
        out.push(Candidate {
            family: "gauge_sqrt_mx",
            slot_key: "gauge_cm_pade".into(),
            pattern: sqrt_mx.clone(),
            op: RelOp::Le,
            bound: E::mk_div(
                E::mk_mul(sqrt_m.clone(), pade_den.clone()),
                num_4y_xpy2.clone(),
            ),
            priority: 1,
        });
        out.push(Candidate {
            family: "gauge_sqrt_mx",
            slot_key: "gauge_cm_amgm".into(),
            pattern: sqrt_mx.clone(),
            op: RelOp::Ge,
            bound: E::mk_div(
                E::mk_mul(
                    E::mk_mul(E::int(2), E::mk_mul(x.clone(), y.clone())),
                    sqrt_m.clone(),
                ),
                x_plus_y2.clone(),
            ),
            priority: 0,
        });
        out.push(Candidate {
            family: "gauge_sqrt_mx",
            slot_key: "gauge_cm_pade".into(),
            pattern: sqrt_mx.clone(),
            op: RelOp::Ge,
            bound: E::mk_div(E::mk_mul(num_4xy_xpy2.clone(), sqrt_m), pade_den.clone()),
            priority: 1,
        });

        // Pure-rational m*x gauge bounds (equality at m*x = y^2)
        out.push(Candidate {
            family: "gauge_sqrt_mx",
            slot_key: "gauge_rat_amgm".into(),
            pattern: inv_sqrt_mx,
            op: RelOp::Ge,
            bound: E::mk_div(E::mk_mul(E::int(2), y.clone()), mx_plus_y2.clone()),
            priority: 0,
        });
        out.push(Candidate {
            family: "gauge_sqrt_mx",
            slot_key: "gauge_rat_amgm".into(),
            pattern: sqrt_mx.clone(),
            op: RelOp::Le,
            bound: E::mk_div(mx_plus_y2.clone(), E::mk_mul(E::int(2), y.clone())),
            priority: 0,
        });
        out.push(Candidate {
            family: "gauge_sqrt_mx",
            slot_key: "gauge_rat_amgm".into(),
            pattern: sqrt_mx,
            op: RelOp::Ge,
            bound: E::mk_div(E::mk_mul(E::int(2), E::mk_mul(mx, y.clone())), mx_plus_y2),
            priority: 0,
        });
    }

    // -------------------------------------------------------------------------
    // Family 16: Cube-root gauge lemmas (x > 0, y > 0)
    // -------------------------------------------------------------------------
    let cbrt_x = E::mk_pow(x.clone(), E::mk_div(E::int(1), E::int(3)));
    let inv_cbrt_x = E::mk_div(E::int(1), cbrt_x.clone());
    let x_plus_2y3 = E::mk_add(x.clone(), E::mk_mul(E::int(2), y3.clone()));
    let two_x_plus_y3 = E::mk_add(E::mk_mul(E::int(2), x.clone()), y3.clone());
    let three_y2 = E::mk_mul(E::int(3), y2.clone());
    let three_xy = E::mk_mul(E::int(3), E::mk_mul(x.clone(), y.clone()));

    out.push(Candidate {
        family: "gauge_cbrt",
        slot_key: "gauge_amgm".into(),
        pattern: cbrt_x.clone(),
        op: RelOp::Le,
        bound: E::mk_div(x_plus_2y3.clone(), three_y2.clone()),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_cbrt",
        slot_key: "gauge_amgm".into(),
        pattern: cbrt_x,
        op: RelOp::Ge,
        bound: E::mk_div(three_xy.clone(), two_x_plus_y3.clone()),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_cbrt",
        slot_key: "gauge_amgm".into(),
        pattern: inv_cbrt_x.clone(),
        op: RelOp::Ge,
        bound: E::mk_div(three_y2, x_plus_2y3),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_cbrt",
        slot_key: "gauge_amgm".into(),
        pattern: inv_cbrt_x,
        op: RelOp::Le,
        bound: E::mk_div(two_x_plus_y3, three_xy),
        priority: 0,
    });

    // -------------------------------------------------------------------------
    // Family 17: Rational convex/tangent gauge lemmas & x/(x+y) ratio tangents
    // -------------------------------------------------------------------------
    out.push(Candidate {
        family: "gauge_rat_convex",
        slot_key: "gauge_tan".into(),
        pattern: x2.clone(),
        op: RelOp::Ge,
        bound: E::mk_sub(
            E::mk_mul(E::int(2), E::mk_mul(x.clone(), y.clone())),
            y2.clone(),
        ),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_rat_convex",
        slot_key: "gauge_tan".into(),
        pattern: x3,
        op: RelOp::Ge,
        bound: E::mk_sub(
            E::mk_mul(E::int(3), E::mk_mul(x.clone(), y2.clone())),
            E::mk_mul(E::int(2), y3.clone()),
        ),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_rat_convex",
        slot_key: "gauge_tan".into(),
        pattern: x4,
        op: RelOp::Ge,
        bound: E::mk_sub(
            E::mk_mul(E::int(4), E::mk_mul(x.clone(), y3)),
            E::mk_mul(E::int(3), y4),
        ),
        priority: 0,
    });
    out.push(Candidate {
        family: "gauge_rat_convex",
        slot_key: "gauge_tan".into(),
        pattern: E::mk_div(E::int(1), x.clone()),
        op: RelOp::Ge,
        bound: E::mk_div(
            E::mk_sub(E::mk_mul(E::int(2), y.clone()), x.clone()),
            y2.clone(),
        ),
        priority: 0,
    });
    let x_over_xpy = E::mk_div(x.clone(), xpy.clone());
    for (p, r, label) in [
        (1i64, 1i64, "1"),
        (1, 2, "1/2"),
        (2, 1, "2"),
        (1, 3, "1/3"),
        (3, 1, "3"),
    ] {
        // Tangent at x/y = p/r:
        // Upper: x/(x+y) <= (r^2*x + p^2*y) / ((p+r)^2 * y)
        // Lower: x/(x+y) >= ((p^2 + 2*p*r)*x - p^2*y) / ((p+r)^2 * x)
        let pr2 = (p + r) * (p + r);
        let ub = E::mk_div(
            poly_expr_canonical(&lin_xy(r * r, p * p), limits),
            E::mk_mul(E::int(pr2), y.clone()),
        );
        let lb = E::mk_div(
            poly_expr_canonical(
                &E::mk_sub(
                    scale_term(p * p + 2 * p * r, x.clone()),
                    scale_term(p * p, y.clone()),
                ),
                limits,
            ),
            E::mk_mul(E::int(pr2), x.clone()),
        );
        out.push(Candidate {
            family: "gauge_rat_convex",
            slot_key: format!("ratio_{label}"),
            pattern: x_over_xpy.clone(),
            op: RelOp::Le,
            bound: ub,
            priority: 0,
        });
        out.push(Candidate {
            family: "gauge_rat_convex",
            slot_key: format!("ratio_{label}"),
            pattern: x_over_xpy.clone(),
            op: RelOp::Ge,
            bound: lb,
            priority: 0,
        });
    }

    // -------------------------------------------------------------------------
    // Family 18: 2-var constant-radical local bounds (flat L0 via sqrt(m))
    // -------------------------------------------------------------------------
    for (k, m, op) in [
        (0i64, 2i64, RelOp::Ge),
        (1, 3, RelOp::Ge),
        (3, 5, RelOp::Le),
        (4, 6, RelOp::Le),
        (5, 7, RelOp::Le),
        (8, 10, RelOp::Le),
        (13, 15, RelOp::Le),
    ] {
        let pat = E::Call("sqrt".into(), vec![quad_xy(k)]);
        let sqrt_m = E::Call("sqrt".into(), vec![E::int(m)]);
        let bnd = E::mk_mul(E::mk_div(sqrt_m.clone(), E::int(2)), xpy.clone());
        out.push(Candidate {
            family: "const_rad_2var",
            slot_key: format!("const_sqrt_{m}"),
            pattern: pat.clone(),
            op,
            bound: bnd,
            priority: 0,
        });
        let recip_op = if op == RelOp::Ge {
            RelOp::Le
        } else {
            RelOp::Ge
        };
        let recip_bnd = if m == 2 {
            E::mk_div(sqrt_m, xpy.clone())
        } else {
            E::mk_div(
                E::mk_mul(E::int(2), sqrt_m),
                E::mk_mul(E::int(m), xpy.clone()),
            )
        };
        out.push(Candidate {
            family: "const_rad_2var",
            slot_key: format!("const_sqrt_{m}_recip"),
            pattern: E::mk_div(E::int(1), pat),
            op: recip_op,
            bound: recip_bnd,
            priority: 0,
        });
    }

    // -------------------------------------------------------------------------
    // Family 19: 3-var constant-radical local bounds (x, y, z >= 0 or > 0)
    // -------------------------------------------------------------------------
    let sum_sq3 = E::mk_add(E::mk_add(x2, y2), z2);
    let sym2_3 = E::mk_add(
        E::mk_add(
            E::mk_mul(x.clone(), y.clone()),
            E::mk_mul(y.clone(), z.clone()),
        ),
        E::mk_mul(z, x),
    );
    let sqrt3 = E::Call("sqrt".into(), vec![E::int(3)]);
    let sqrt6 = E::Call("sqrt".into(), vec![E::int(6)]);

    let rad_sq3 = E::Call("sqrt".into(), vec![sum_sq3.clone()]);
    out.push(Candidate {
        family: "const_rad_3var",
        slot_key: "const_sqrt_3".into(),
        pattern: rad_sq3.clone(),
        op: RelOp::Ge,
        bound: E::mk_mul(E::mk_div(sqrt3.clone(), E::int(3)), xpypz.clone()),
        priority: 0,
    });
    out.push(Candidate {
        family: "const_rad_3var",
        slot_key: "const_sqrt_3_recip".into(),
        pattern: E::mk_div(E::int(1), rad_sq3),
        op: RelOp::Le,
        bound: E::mk_div(sqrt3.clone(), xpypz.clone()),
        priority: 0,
    });

    let rad_sq3_sym2 = E::Call("sqrt".into(), vec![E::mk_add(sum_sq3, sym2_3.clone())]);
    out.push(Candidate {
        family: "const_rad_3var",
        slot_key: "const_sqrt_6".into(),
        pattern: rad_sq3_sym2,
        op: RelOp::Ge,
        bound: E::mk_mul(E::mk_div(sqrt6, E::int(3)), xpypz.clone()),
        priority: 0,
    });

    let rad_sym2 = E::Call("sqrt".into(), vec![sym2_3]);
    out.push(Candidate {
        family: "const_rad_3var",
        slot_key: "const_sqrt_3".into(),
        pattern: rad_sym2.clone(),
        op: RelOp::Le,
        bound: E::mk_mul(E::mk_div(sqrt3.clone(), E::int(3)), xpypz.clone()),
        priority: 0,
    });
    out.push(Candidate {
        family: "const_rad_3var",
        slot_key: "const_sqrt_3_recip".into(),
        pattern: E::mk_div(E::int(1), rad_sym2),
        op: RelOp::Ge,
        bound: E::mk_div(sqrt3, xpypz),
        priority: 0,
    });
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn quad_abc_xy(a: i64, b: i64, c: i64) -> E {
    let x2 = pow_var("x", 2);
    let y2 = pow_var("y", 2);
    let xy = E::mk_mul(E::var("x"), E::var("y"));
    let ax2 = scale_term(a, x2);
    let cy2 = scale_term(c, y2);
    if b == 0 {
        E::mk_add(ax2, cy2)
    } else if b > 0 {
        E::mk_add(E::mk_add(ax2, scale_term(b, xy)), cy2)
    } else {
        E::mk_add(E::mk_sub(ax2, scale_term(-b, xy)), cy2)
    }
}

/// Family 20 (Stage 13): General 2-variable homogeneous rational-tangent radical lemmas for
/// `sqrt(a*x^2 + b*x*y + c*y^2)` and `1/sqrt(a*x^2 + b*x*y + c*y^2)` across small coprime
/// integer triples `(a, b, c)` with `a + b + c = r^2` (`r in {2, 3}`) and `4*a*c != b^2`.
///
/// With `L(x, y) = ((2a + b)*x + (b + 2c)*y) / (2*r)`:
/// - `Q - L^2 = ((4*a*c - b^2) / (4*r^2)) * (x - y)^2`, giving an exact linear tangent bound.
/// - `(Q + L^2)^2 - 4*L^2*Q = (Q - L^2)^2 >= 0`, giving a sharp degree-4 rational AM-GM bound
///   `sqrt(Q) <= (Q + L^2) / (2*L)` and `1/sqrt(Q) >= 2*L / (Q + L^2)` for all `x, y > 0`.
fn generate_stage13_homog_quad_rad_candidates(out: &mut Vec<Candidate>, limits: PolyLimits) {
    for r in [2i64, 3] {
        let r2 = r * r;
        for a in 1..=4i64 {
            for c in 1..=4i64 {
                let b = r2 - a - c;
                if !(0..=6).contains(&b) {
                    continue;
                }
                if gcd_i64(gcd_i64(a, b), c) != 1 {
                    continue;
                }
                let disc = 4 * a * c - b * b;
                if disc == 0 {
                    continue;
                }
                let q_expr = quad_abc_xy(a, b, c);
                let pat = E::Call("sqrt".into(), vec![q_expr.clone()]);
                let recip = E::mk_div(E::int(1), pat.clone());
                let lin_num = lin_xy(2 * a + b, b + 2 * c);
                let lin_tan =
                    poly_expr_canonical(&E::mk_div(lin_num.clone(), E::int(2 * r)), limits);
                let recip_tan =
                    canonical_rat_expr(&E::mk_div(E::int(2 * r), lin_num.clone()), limits);

                let (lin_op, recip_lin_op) = if disc > 0 {
                    (RelOp::Ge, RelOp::Le)
                } else {
                    (RelOp::Le, RelOp::Ge)
                };
                out.push(Candidate {
                    family: "homog_quad_rad_tan",
                    slot_key: format!("tan_{a}_{b}_{c}"),
                    pattern: pat.clone(),
                    op: lin_op,
                    bound: lin_tan.clone(),
                    priority: 0,
                });
                out.push(Candidate {
                    family: "homog_quad_rad_tan",
                    slot_key: format!("tan_{a}_{b}_{c}_recip"),
                    pattern: recip.clone(),
                    op: recip_lin_op,
                    bound: recip_tan,
                    priority: 0,
                });

                // Universal 2nd-order rational AM-GM companion:
                // sqrt(Q) <= (Q + L^2) / (2*L) and 1/sqrt(Q) >= 2*L / (Q + L^2)
                let l_sq = E::mk_pow(lin_tan.clone(), E::int(2));
                let q_plus_l2 = E::mk_add(q_expr, l_sq);
                let two_l = E::mk_mul(E::int(2), lin_tan);
                let rat_upper =
                    canonical_rat_expr(&E::mk_div(q_plus_l2.clone(), two_l.clone()), limits);
                let rat_recip_lower = canonical_rat_expr(&E::mk_div(two_l, q_plus_l2), limits);
                out.push(Candidate {
                    family: "homog_quad_rad_tan",
                    slot_key: format!("amgm_{a}_{b}_{c}"),
                    pattern: pat,
                    op: RelOp::Le,
                    bound: rat_upper,
                    priority: if disc > 0 { 0 } else { 1 },
                });
                out.push(Candidate {
                    family: "homog_quad_rad_tan",
                    slot_key: format!("amgm_{a}_{b}_{c}_recip"),
                    pattern: recip,
                    op: RelOp::Ge,
                    bound: rat_recip_lower,
                    priority: if disc > 0 { 0 } else { 1 },
                });
            }
        }
    }
}

struct ProvedLemma {
    family: &'static str,
    slot_key: String,
    arity: usize,
    domain: DomainKind,
    priority: u8,
    has_radical: bool,
    pattern_key: String,
    bound_key: String,
    op: RelOp,
    record: Record,
}

fn run(cli: Cli) -> Result<(), Box<dyn std::error::Error>> {
    let started = Instant::now();
    let limits = PolyLimits::default();
    let threads = cli.threads.clamp(1, MAX_THREADS);

    let candidates = generate_candidates(limits);
    // Deduplicate identical (pattern, op, bound) keeping lowest priority.
    let mut best_cand: BTreeMap<(String, u8, String), Candidate> = BTreeMap::new();
    for c in candidates {
        let op_tag = match c.op {
            RelOp::Ge => 0u8,
            RelOp::Le => 1u8,
            _ => continue,
        };
        let key = (c.pattern.to_string(), op_tag, c.bound.to_string());
        match best_cand.get(&key) {
            Some(prev) if prev.priority <= c.priority => {}
            _ => {
                best_cand.insert(key, c);
            }
        }
    }
    let unique_cands: Vec<Candidate> = best_cand.into_values().collect();
    let total_cands = unique_cands.len();

    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()?;
    let proved: Vec<ProvedLemma> = pool.install(|| {
        unique_cands
            .par_iter()
            .filter_map(|cand| {
                let t0 = Instant::now();
                let (domain, prob, cert) = prove_most_general(cand, limits)?;
                // Independent verification #1: verify::verify_proof
                if verify_proof(&prob, &cert, limits).is_err() {
                    return None;
                }
                // Independent verification #2: verify::logic::Certificate::check
                let stmt = Statement::from(&prob);
                let logic_cert = Certificate {
                    version: Certificate::VERSION,
                    nodes: vec![Node {
                        rule: Rule::L0(Box::new(cert.clone())),
                        children: vec![],
                    }],
                };
                logic_cert.check(&stmt)?;

                let source = Source::from(stmt);
                let source_id = source.id().ok()?;
                let elapsed_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
                let attempt = Attempt {
                    generator: format!("local_lemma_export::{}", cand.family),
                    source_id,
                    parents: vec![],
                    seed: 0,
                    budget: 1,
                    elapsed_us,
                    states: cert.steps.len(),
                    reason: format!("domain={},center={}", domain.label(), cand.slot_key),
                    observations: vec![],
                };
                let record = Record::checked(source, Evidence::Proof(logic_cert), attempt).ok()?;
                Some(ProvedLemma {
                    family: cand.family,
                    slot_key: cand.slot_key.clone(),
                    arity: prob.variables.len(),
                    domain,
                    priority: cand.priority,
                    has_radical: !cert.radical_lifts.is_empty(),
                    pattern_key: cand.pattern.to_string(),
                    bound_key: cand.bound.to_string(),
                    op: cand.op,
                    record,
                })
            })
            .collect()
    });

    // For each (pattern, op, slot_key), retain the sharpest/best-priority lemma at that center
    // (plus any strictly more general domain lemma if the best-priority one requires Pos/NonNeg).
    let mut grouped: BTreeMap<(String, u8, String), Vec<ProvedLemma>> = BTreeMap::new();
    for item in proved {
        let op_tag = if item.op == RelOp::Ge { 0u8 } else { 1u8 };
        grouped
            .entry((item.pattern_key.clone(), op_tag, item.slot_key.clone()))
            .or_default()
            .push(item);
    }

    let mut selected: Vec<ProvedLemma> = Vec::new();
    let mut seen_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_bounds: BTreeSet<(String, u8, String)> = BTreeSet::new();
    for (_, mut list) in grouped {
        list.sort_by(|a, b| {
            a.priority
                .cmp(&b.priority)
                .then_with(|| a.record.id.cmp(&b.record.id))
        });
        let mut best_domain_rank: u8 = 3; // 0=Any, 1=NonNeg, 2=Pos
        let mut kept_primary = false;
        for item in list {
            let d_rank = match item.domain {
                DomainKind::Any => 0,
                DomainKind::NonNeg => 1,
                DomainKind::Pos => 2,
            };
            let op_tag = if item.op == RelOp::Ge { 0u8 } else { 1u8 };
            let bound_sig = (item.pattern_key.clone(), op_tag, item.bound_key.clone());
            if (!kept_primary || d_rank < best_domain_rank)
                && seen_ids.insert(item.record.id.clone())
                && seen_bounds.insert(bound_sig)
            {
                kept_primary = true;
                best_domain_rank = best_domain_rank.min(d_rank);
                selected.push(item);
            }
        }
    }

    // Deterministic output order.
    selected.sort_by(|a, b| {
        a.family
            .cmp(b.family)
            .then_with(|| a.pattern_key.cmp(&b.pattern_key))
            .then_with(|| a.slot_key.cmp(&b.slot_key))
            .then_with(|| a.record.id.cmp(&b.record.id))
    });

    if let Some(parent) = cli.out.parent() {
        fs::create_dir_all(parent)?;
    }
    {
        let file = File::create(&cli.out)?;
        let mut writer = BufWriter::new(file);
        for item in &selected {
            serde_json::to_writer(&mut writer, &item.record)?;
            writeln!(writer)?;
        }
        writer.flush()?;
    }

    // Independently reload through LemmaBank::load_files to confirm 100% compatibility.
    let bank = LemmaBank::load_files(&[&cli.out]);
    if bank.len() != selected.len() {
        return Err(format!(
            "LemmaBank reload mismatch: wrote {} records, reloaded {}",
            selected.len(),
            bank.len()
        )
        .into());
    }

    let mut by_family: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut by_center: BTreeMap<String, usize> = BTreeMap::new();
    let mut n_arity1 = 0usize;
    let mut n_arity2 = 0usize;
    let mut n_arity3 = 0usize;
    let mut n_any = 0usize;
    let mut n_nonneg = 0usize;
    let mut n_pos = 0usize;
    let mut n_rad = 0usize;
    for item in &selected {
        *by_family.entry(item.family).or_default() += 1;
        *by_center.entry(item.slot_key.clone()).or_default() += 1;
        match item.arity {
            3 => n_arity3 += 1,
            2 => n_arity2 += 1,
            _ => n_arity1 += 1,
        }
        match item.domain {
            DomainKind::Any => n_any += 1,
            DomainKind::NonNeg => n_nonneg += 1,
            DomainKind::Pos => n_pos += 1,
        }
        if item.has_radical {
            n_rad += 1;
        }
    }

    println!(
        "Exported {} L0-verified local lemmas (1-var={}, 2-var={}, 3-var={}, from {} candidates) -> {} in {:.2}s",
        selected.len(),
        n_arity1,
        n_arity2,
        n_arity3,
        total_cands,
        cli.out.display(),
        started.elapsed().as_secs_f64()
    );
    println!(
        "  LemmaBank::load_files verified: entries={}, local_orientations={} (arity2_orientations={})",
        bank.len(),
        bank.local_len(),
        bank.local_arity2_len()
    );
    println!(
        "  Domains: any={n_any}, nonneg={n_nonneg}, pos={n_pos} | radical_lift_lemmas={n_rad}"
    );
    for (center, cnt) in &by_center {
        println!("  center {center}: {cnt}");
    }
    for (fam, cnt) in &by_family {
        println!("  family {fam}: {cnt}");
    }
    Ok(())
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match run(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("local_lemma_export error: {e}");
            ExitCode::FAILURE
        }
    }
}
