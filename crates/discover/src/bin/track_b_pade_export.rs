//! Stage 14.2B — Cross-Track PCF -> Pure-L0 Padé Rational Envelope Exporter.
//!
//! Leak-free, 100% pure-L0 exporter (`verify::verify_proof` AND `verify::logic::Certificate::check`)
//! emitting `LemmaBank::load_files`-compatible `ArchiveRow` (`discover::evidence::Record`) JSONL
//! rational upper & lower envelopes derived from continued fractions of `sqrt(1 + z)` and
//! multiplicative-gauge Hermite-Padé rational matching:
//!
//! 1. **2-variable homogeneous `[1/1]`, `[2/1]`, `[2/2]` Padé radical bounds** for
//!    `sqrt(x^2 + k*y^2)` and `x / sqrt(x^2 + k*y^2)` across exact square centers
//!    `1 + k = m^2` (`m in 2..=12`, exact at BOTH interior `x = y` AND boundary `y = 0`) and
//!    non-square centers `k in {1, 2, 4, 5, 6, 7, 9, 10, 11, 12}` via continued-fraction
//!    convergents of `sqrt(1 + k)`.
//! 2. **3-variable homogeneous two-point Padé radical bounds** for `sqrt(x^2 + k*y*z)` and
//!    `x / sqrt(x^2 + k*y*z)` exact at BOTH interior `x = y = z` AND boundary `y*z = 0`.
//! 3. **Multiplicative-gauge rational-to-rational reciprocal envelopes** for
//!    `1 / ((1 + x^a)*(1 + x^b))` and `x^c / (1 + x^a + x^b)` bounded above/below by
//!    `(alpha + beta*x^m) / (1 + gamma*x^m)` (`m in {1, 2, 3}`), certified in pure L0 over
//!    positive denominators via factored polynomial SOS.
//!
//! Zero benchmark access, panic-free error handling, at most 32 worker threads.

use clap::Parser;
use discover::evidence::{Attempt, Evidence, Record, Source};
use expr::{Expr as E, Poly, PolyLimits, RelOp, Relation, logic::Statement};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use prover::lemma_bank::LemmaBank;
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
    name = "track_b_pade_export",
    about = "Export pure-L0 verified Padé rational radical & reciprocal envelopes for LemmaBank"
)]
struct Cli {
    /// Output JSONL archive path.
    #[arg(long, default_value = "results/stage14/track_b_pade_lemmas.jsonl")]
    out: PathBuf,

    /// Worker thread count (capped at 32).
    #[arg(long, default_value_t = MAX_THREADS)]
    threads: usize,
}

fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

fn q_i(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

fn pow_var(var: &str, p: u32) -> E {
    match p {
        0 => E::int(1),
        1 => E::var(var),
        k => E::mk_pow(E::var(var), E::int(i64::from(k))),
    }
}

fn scale_q(c: &Q, e: E) -> E {
    if c.is_zero() {
        E::int(0)
    } else if c.is_one() {
        e
    } else if *c == -Q::one() {
        E::mk_neg(e)
    } else {
        E::mk_mul(E::Num(c.clone()), e)
    }
}

fn poly_expr_canonical(e: &E, limits: PolyLimits) -> E {
    Poly::from_expr(e, limits)
        .map(|p| p.to_expr())
        .unwrap_or_else(|_| e.clone())
}

fn uni_mul(a: &[Q], b: &[Q]) -> Vec<Q> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![Q::zero(); a.len() + b.len() - 1];
    for (i, va) in a.iter().enumerate() {
        if va.is_zero() {
            continue;
        }
        for (j, vb) in b.iter().enumerate() {
            if !vb.is_zero() {
                out[i + j] += va * vb;
            }
        }
    }
    while out.last().is_some_and(Zero::is_zero) {
        out.pop();
    }
    out
}

fn uni_pow(base: &[Q], exp: usize) -> Vec<Q> {
    let mut acc = vec![Q::one()];
    for _ in 0..exp {
        acc = uni_mul(&acc, base);
    }
    acc
}

/// Clear rational denominators of a pair of univariate polynomials `(a, b)` into primitive integer
/// polynomials with positive leading denominator coefficient.
fn clear_poly_pair(a: &[Q], b: &[Q]) -> (Vec<Q>, Vec<Q>) {
    let mut lcm_d = BigInt::one();
    for c in a.iter().chain(b.iter()) {
        lcm_d = lcm_d.lcm(c.denom());
    }
    let mut a_int: Vec<BigInt> = a.iter().map(|c| c.numer() * (&lcm_d / c.denom())).collect();
    let mut b_int: Vec<BigInt> = b.iter().map(|c| c.numer() * (&lcm_d / c.denom())).collect();
    let mut g = BigInt::zero();
    for v in a_int.iter().chain(b_int.iter()) {
        g = g.gcd(&v.abs());
    }
    if g > BigInt::one() {
        for v in &mut a_int {
            *v /= &g;
        }
        for v in &mut b_int {
            *v /= &g;
        }
    }
    (
        a_int.into_iter().map(Q::from_integer).collect(),
        b_int.into_iter().map(Q::from_integer).collect(),
    )
}

/// Split `P(s) = (s - 1)^a * (s - m)^(2b)` into exact Padé polynomial pair `(A(t), B(t))`
/// where `t = s^2`:
/// - When `d = a + 2*b` is EVEN: `P(s) = A(s^2) - s * B(s^2) >= 0` -> `sqrt(t) <= A(t) / B(t)` (Upper).
/// - When `d = a + 2*b` is ODD:  `P(s) = s * B(s^2) - A(s^2) >= 0` (for `s >= 1`) -> `sqrt(t) >= A(t) / B(t)` (Lower).
///
/// Returns `(is_upper, A_t, B_t)` with `A(t), B(t)` having non-negative coefficients in `t` on `t >= 1`.
fn split_pade_poly(a_pow: usize, b_pair: usize, m: &Q) -> Option<(bool, Vec<Q>, Vec<Q>)> {
    let p_s = uni_mul(
        &uni_pow(&[-Q::one(), Q::one()], a_pow),
        &uni_pow(&[-m.clone(), Q::one()], 2 * b_pair),
    );
    let deg = a_pow + 2 * b_pair;
    let is_upper = deg.is_multiple_of(2);
    let mut even_c = Vec::new();
    let mut odd_c = Vec::new();
    for (idx, c) in p_s.iter().enumerate() {
        if idx.is_multiple_of(2) {
            even_c.push(c.clone());
        } else {
            odd_c.push(c.clone());
        }
    }
    let (a_t, b_t) = if is_upper {
        // A(t) = even_c, B(t) = -odd_c
        (even_c, odd_c.into_iter().map(|c| -c).collect::<Vec<_>>())
    } else {
        // B(t) = odd_c, A(t) = -even_c
        (even_c.into_iter().map(|c| -c).collect::<Vec<_>>(), odd_c)
    };
    Some((is_upper, a_t, b_t))
}

/// Evaluate homogenized `u^(2*deg_t) * P((u^2 + k*Y) / u^2)` as a polynomial in `(u^2, Y)`.
/// That is, express `P(1 + k*z)` (where `z = Y / u^2`) as `sum_{j=0}^{deg_t} c_j * u^(2*(deg_t - j)) * Y^j`.
fn homog_t_poly_in_u2_y(p_t: &[Q], deg_t: usize, k: &Q) -> Vec<Q> {
    // Expand p_t(1 + k * z) = sum_{j=0}^{deg_t} coeff[j] * z^j
    let mut acc = vec![Q::zero(); deg_t + 1];
    let one_plus_kz = [Q::one(), k.clone()];
    for (i, c) in p_t.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let pw = uni_pow(&one_plus_kz, i);
        for (j, v) in pw.iter().enumerate() {
            if j <= deg_t {
                acc[j] += c * v;
            }
        }
    }
    acc
}

/// Build expression `sum_j c_j * x^(2*(deg_t - j) + extra_x) * Y^j`.
fn build_homog_expr(coeffs: &[Q], deg_t: usize, extra_x: u32, y_expr: &E, limits: PolyLimits) -> E {
    let mut sum: Option<E> = None;
    for (j, c) in coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let xp = (2 * (deg_t - j)) as u32 + extra_x;
        let x_part = pow_var("x", xp);
        let y_part = match j {
            0 => None,
            1 => Some(y_expr.clone()),
            _ => Some(E::mk_pow(y_expr.clone(), E::int(j as i64))),
        };
        let mon = match (xp, y_part) {
            (0, Some(yp)) => yp,
            (0, None) => E::int(1),
            (_, None) => x_part,
            (_, Some(yp)) => E::mk_mul(x_part, yp),
        };
        let term = scale_q(c, mon);
        sum = Some(match sum {
            None => term,
            Some(acc) => E::mk_add(acc, term),
        });
    }
    poly_expr_canonical(&sum.unwrap_or_else(|| E::int(0)), limits)
}

/// Direct factored pure-L0 proof for homogeneous two-point Padé radical bounds:
/// - `is_x_over_sqrt = false`: `sqrt(x^2 + k*Y) op N(x, Y) / D(x, Y)`
/// - `is_x_over_sqrt = true`:  `x / sqrt(x^2 + k*Y) op N(x, Y) / D(x, Y)`
///
/// The exact squared gap is `scale_const * k^a * Y^a * (k*Y - (m^2 - 1)*x^2)^(2*b) >= 0`
/// (zero SDP needed; 100% exact factored pure-L0 certificate).
#[allow(clippy::too_many_arguments)]
fn build_factored_pade_radical_cert(
    is_3var: bool,
    is_x_over_sqrt: bool,
    k: &Q,
    m: &Q,
    a_pow: usize,
    b_pair: usize,
    limits: PolyLimits,
) -> Option<(Problem, ProofCert, RelOp, E, E)> {
    let (is_upper_sqrt, a_t_raw, b_t_raw) = split_pade_poly(a_pow, b_pair, m)?;
    let deg = a_pow + 2 * b_pair;
    let (deg_a, deg_b, extra_x_a, extra_x_b) = if is_upper_sqrt {
        let q_deg = deg / 2;
        (q_deg, q_deg - 1, 0u32, 1u32)
    } else {
        let q_deg = deg / 2;
        (q_deg, q_deg, 1u32, 0u32)
    };

    let a_y_raw = homog_t_poly_in_u2_y(&a_t_raw, deg_a, k);
    let b_y_raw = homog_t_poly_in_u2_y(&b_t_raw, deg_b, k);
    let (a_y, b_y) = clear_poly_pair(&a_y_raw, &b_y_raw);

    // Compute exact positive scale factor `scale_sq = (cleared / raw)^2` by comparing leading non-zero coeff.
    let scale_ratio = a_y
        .iter()
        .zip(a_y_raw.iter())
        .find_map(|(cl, rw)| (!rw.is_zero()).then(|| cl / rw))?;
    let scale_sq = &scale_ratio * &scale_ratio;

    // Require all homogenized coefficients of A and B to be non-negative (strictly positive at x > 0)
    // so `builder.prove_pos` / `builder.prove_nonneg` succeeds in 1 step!
    if a_y.iter().any(Signed::is_negative)
        || b_y.iter().any(Signed::is_negative)
        || a_y.first().is_none_or(|c| !c.is_positive())
        || b_y.first().is_none_or(|c| !c.is_positive())
    {
        return None;
    }

    let y_expr = if is_3var {
        E::mk_mul(E::var("y"), E::var("z"))
    } else {
        pow_var("y", 2)
    };
    let rad_expr = poly_expr_canonical(
        &E::mk_add(pow_var("x", 2), scale_q(k, y_expr.clone())),
        limits,
    );
    let sqrt_r = E::Call("sqrt".into(), vec![rad_expr.clone()]);

    let (pattern, op, num_e, den_e) = if !is_x_over_sqrt {
        // sqrt(R) op A_tilde / B_tilde
        let num_e = build_homog_expr(&a_y, deg_a, extra_x_a, &y_expr, limits);
        let den_e = build_homog_expr(&b_y, deg_b, extra_x_b, &y_expr, limits);
        let op = if is_upper_sqrt { RelOp::Le } else { RelOp::Ge };
        (sqrt_r.clone(), op, num_e, den_e)
    } else {
        // x / sqrt(R) op (x * B_tilde) / A_tilde, cancelling common factor `x` when extra_x_a >= 1!
        let (ex_num, ex_den) = if extra_x_a >= 1 {
            (extra_x_b, extra_x_a - 1)
        } else {
            (extra_x_b + 1, 0)
        };
        let num_e = build_homog_expr(&b_y, deg_b, ex_num, &y_expr, limits);
        let den_e = build_homog_expr(&a_y, deg_a, ex_den, &y_expr, limits);
        let op = if is_upper_sqrt { RelOp::Ge } else { RelOp::Le };
        (E::mk_div(E::var("x"), sqrt_r.clone()), op, num_e, den_e)
    };
    let bound_e = E::mk_div(num_e.clone(), den_e.clone());

    let vars: Vec<String> = if is_3var {
        vec!["x".into(), "y".into(), "z".into()]
    } else {
        vec!["x".into(), "y".into()]
    };
    let assumptions: Vec<Relation> = if is_3var {
        vec![
            Relation {
                lhs: E::var("x"),
                op: RelOp::Gt,
                rhs: E::int(0),
            },
            Relation {
                lhs: E::var("y"),
                op: RelOp::Ge,
                rhs: E::int(0),
            },
            Relation {
                lhs: E::var("z"),
                op: RelOp::Ge,
                rhs: E::int(0),
            },
        ]
    } else {
        vec![
            Relation {
                lhs: E::var("x"),
                op: RelOp::Gt,
                rhs: E::int(0),
            },
            Relation {
                lhs: E::var("y"),
                op: RelOp::Ge,
                rhs: E::int(0),
            },
        ]
    };

    let prob = Problem {
        variables: vars,
        assumptions,
        goal: Relation {
            lhs: pattern.clone(),
            op,
            rhs: bound_e.clone(),
        },
    };

    let mut builder = proof::CertBuilder::new(limits);
    builder.seed_assumptions(&prob);

    // Guard bound denominator and prove D > 0, N >= 0, R > 0.
    let d_pos = builder.prove_pos(&den_e)?;
    builder.denom_guards.push((den_e.clone(), d_pos));
    let n_nonneg = builder.prove_nonneg(&num_e)?;
    let r_rad_pos = builder.prove_pos(&rad_expr)?;
    let rad_nonneg = builder.push_step(L0Rule::WeakenGtToGe(r_rad_pos));

    let rad_idx = builder.radical_lifts.len();
    builder.radical_lifts.push(RadicalLift {
        var: "_r".into(),
        radicand: rad_expr.clone(),
        nonneg_step: rad_nonneg,
        degree: 2,
    });
    let r_nonneg = builder.push_step(L0Rule::RadicalNonNeg(rad_idx));
    let r_eq = builder.push_step(L0Rule::RadicalEq(rad_idx));

    if is_x_over_sqrt {
        let zero_step = builder.push_step(L0Rule::SquareNonNeg(E::int(0)));
        let r2_pos = builder.push_step(L0Rule::PolyIdentity {
            target: E::mk_pow(E::var("_r"), E::int(2)),
            base: Some(r_rad_pos),
            ideal_terms: vec![(E::int(1), r_eq)],
        });
        let r_pos = builder.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: r_nonneg,
            rhs_nonneg: zero_step,
            sq_diff: r2_pos,
        });
        builder.denom_guards.push((sqrt_r, r_pos));
    }

    // Construct the exact factored nonnegative squared gap:
    //   gap = scale_sq * k^a * Y^a * (k*Y - (m^2 - 1)*x^2)^(2*b) * (x^2 if is_x_over_sqrt && extra_x_a == 0 else 1) >= 0!
    let k_pow_a = k.pow(a_pow as i32);
    let c_pos_val = &scale_sq * &k_pow_a;
    let mut gap_step = builder.push_step(L0Rule::ConstPos(c_pos_val));
    gap_step = builder.push_step(L0Rule::WeakenGtToGe(gap_step));

    if a_pow > 0 {
        let y_step = if is_3var {
            builder.prove_nonneg(&y_expr)?
        } else {
            builder.push_step(L0Rule::SquareNonNeg(E::var("y")))
        };
        for _ in 0..a_pow {
            gap_step = builder.push_step(L0Rule::MulNonNeg(gap_step, y_step));
        }
    }
    if b_pair > 0 {
        let m2_minus_1 = m * m - Q::one();
        let inner = E::mk_sub(
            scale_q(k, y_expr.clone()),
            scale_q(&m2_minus_1, pow_var("x", 2)),
        );
        let sq = builder.push_step(L0Rule::SquareNonNeg(inner));
        for _ in 0..b_pair {
            gap_step = builder.push_step(L0Rule::MulNonNeg(gap_step, sq));
        }
    }
    if is_x_over_sqrt && extra_x_a == 0 {
        let x2_sq = builder.push_step(L0Rule::SquareNonNeg(E::var("x")));
        gap_step = builder.push_step(L0Rule::MulNonNeg(gap_step, x2_sq));
    }

    let x_pos = builder.prove_pos(&E::var("x"))?;
    let x_nonneg = builder.push_step(L0Rule::WeakenGtToGe(x_pos));

    let num_p = Poly::from_expr(&num_e, limits).ok()?;
    let den_p = Poly::from_expr(&den_e, limits).ok()?;
    let num2_e = num_p.mul(&num_p, limits).ok()?.to_expr();
    let den2_e = den_p.mul(&den_p, limits).ok()?.to_expr();
    let num2_neg_e = num_p.mul(&num_p, limits).ok()?.neg().to_expr();
    let den2_neg_e = den_p.mul(&den_p, limits).ok()?.neg().to_expr();

    let (lhs_lin_e, rhs_lin_e, lhs_nonneg, rhs_nonneg, ideal_coeff) = match (is_x_over_sqrt, op) {
        (false, RelOp::Ge) => (
            E::mk_mul(E::var("_r"), den_e.clone()),
            num_e.clone(),
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, d_pos)),
            n_nonneg,
            den2_e,
        ),
        (false, RelOp::Le) => (
            num_e.clone(),
            E::mk_mul(E::var("_r"), den_e.clone()),
            n_nonneg,
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, d_pos)),
            den2_neg_e,
        ),
        (true, RelOp::Ge) => (
            E::mk_mul(E::var("x"), den_e.clone()),
            E::mk_mul(E::var("_r"), num_e.clone()),
            builder.push_step(L0Rule::MulNonNeg(x_nonneg, d_pos)),
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, n_nonneg)),
            num2_neg_e,
        ),
        (true, RelOp::Le) => (
            E::mk_mul(E::var("_r"), num_e.clone()),
            E::mk_mul(E::var("x"), den_e.clone()),
            builder.push_step(L0Rule::MulNonNeg(r_nonneg, n_nonneg)),
            builder.push_step(L0Rule::MulNonNeg(x_nonneg, d_pos)),
            num2_e,
        ),
        _ => return None,
    };

    let sq_target = E::mk_sub(
        E::mk_pow(lhs_lin_e, E::int(2)),
        E::mk_pow(rhs_lin_e, E::int(2)),
    );
    let sq_lifted = builder.push_step(L0Rule::PolyIdentity {
        target: sq_target,
        base: Some(gap_step),
        ideal_terms: vec![(ideal_coeff, r_eq)],
    });
    let concl = builder.push_step(L0Rule::NonNegSquareDiff {
        lhs_nonneg,
        rhs_nonneg,
        sq_diff: sq_lifted,
    });
    let cert = builder.finish(concl);
    verify_proof(&prob, &cert, limits).ok()?;
    Some((prob, cert, op, pattern, bound_e))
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

/// Evaluate exact `(f(1), f'(1), f''(1))` for a 1-variable rational function `N(x) / D(x)`.
fn eval_jet2_at_1(e: &E, limits: PolyLimits) -> Option<(Q, Q, Q)> {
    let (n, d) = Poly::rational_from_expr(e, limits).ok()?;
    let pt: BTreeMap<String, Q> = [("x".into(), Q::one())].into();
    let nv = n.eval_rational(&pt)?;
    let dv = d.eval_rational(&pt)?;
    if dv.is_zero() {
        return None;
    }
    let deriv_k = |p: &Poly, order: u32| -> Q {
        let mut acc = Q::zero();
        for (m, c) in p.terms() {
            let deg = m.powers().get("x").copied().unwrap_or(0);
            if deg >= order {
                let mut f = Q::one();
                for j in 0..order {
                    f *= q_i(i64::from(deg - j));
                }
                acc += c * f;
            }
        }
        acc
    };
    let n1 = deriv_k(&n, 1);
    let n2 = deriv_k(&n, 2);
    let d1 = deriv_k(&d, 1);
    let d2 = deriv_k(&d, 2);
    let f0 = &nv / &dv;
    let f1 = (&dv * &n1 - &nv * &d1) / (&dv * &dv);
    let f2 = (&n2 - q_i(2) * &f1 * &d1 - &f0 * &d2) / &dv;
    Some((f0, f1, f2))
}

fn screen_1var_pos(lhs: &E, op: RelOp, rhs: &E) -> bool {
    const GRID: &[f64] = &[
        0.001, 0.01, 0.05, 0.15, 0.3, 0.5, 0.75, 0.95, 1.0, 1.05, 1.3, 2.0, 4.0, 10.0, 50.0,
    ];
    for &x in GRID {
        let env: BTreeMap<String, f64> = [("x".into(), x)].into();
        let (Some(lv), Some(rv)) = (lhs.eval_f64(&env), rhs.eval_f64(&env)) else {
            return false;
        };
        if !lv.is_finite() || !rv.is_finite() {
            return false;
        }
        let ok = match op {
            RelOp::Ge => lv >= rv - 1e-10,
            RelOp::Le => lv <= rv + 1e-10,
            _ => false,
        };
        if !ok {
            return false;
        }
    }
    true
}

/// Prove a 1-variable rational inequality `lhs op rhs` over `x > 0` (or `x >= 0`)
/// by clearing positive denominators and running `prover::sos::prove_inequality_sos_no_homog`.
fn prove_rational_envelope_l0(
    pattern: &E,
    op: RelOp,
    bound: &E,
    limits: PolyLimits,
) -> Option<(Problem, ProofCert)> {
    let (pn, pd) = Poly::rational_from_expr(pattern, limits).ok()?;
    let (bn, bd) = Poly::rational_from_expr(bound, limits).ok()?;
    let diff = match op {
        RelOp::Ge => pn
            .mul(&bd, limits)
            .ok()?
            .sub(&bn.mul(&pd, limits).ok()?, limits)
            .ok()?,
        RelOp::Le => bn
            .mul(&pd, limits)
            .ok()?
            .sub(&pn.mul(&bd, limits).ok()?, limits)
            .ok()?,
        _ => return None,
    };
    if diff.is_zero() {
        return None;
    }

    // Try `x >= 0` first, then `x > 0`.
    for domain_op in [RelOp::Ge, RelOp::Gt] {
        let prob = Problem {
            variables: vec!["x".into()],
            assumptions: vec![Relation {
                lhs: E::var("x"),
                op: domain_op,
                rhs: E::int(0),
            }],
            goal: Relation {
                lhs: pattern.clone(),
                op,
                rhs: bound.clone(),
            },
        };
        let sq_prob = Problem {
            variables: vec!["x".into()],
            assumptions: prob.assumptions.clone(),
            goal: Relation {
                lhs: diff.to_expr(),
                op: RelOp::Ge,
                rhs: E::int(0),
            },
        };
        let Some(diff_cert) =
            prover::sos::prove_inequality_sos_no_homog(&sq_prob, 2, 12, 3, limits).filter(|c| {
                c.homogenization.is_none() && c.case_split.is_none() && c.radical_lifts.is_empty()
            })
        else {
            continue;
        };

        let mut builder = proof::CertBuilder::new(limits);
        builder.seed_assumptions(&prob);
        let mut guards_ok = true;
        for d in pattern
            .denominators()
            .into_iter()
            .chain(bound.denominators())
        {
            if builder.guard_denominator(&d).is_none() {
                guards_ok = false;
                break;
            }
        }
        if !guards_ok {
            continue;
        }
        let Some(concl) = splice_flat_cert(&mut builder, &diff_cert) else {
            continue;
        };
        // Note: verify_proof checks `goal` by clearing denominators in `Q[x]` using guarded denominators
        // and checking `concl == cleared_lhs - cleared_rhs` (up to positive factor)!
        // Wait: `verify_proof` compares `step_expr(concl)` directly against `Poly::rational_from_expr(goal.lhs - goal.rhs)`
        // cleared by positive denominators, so ensure exact match via `PolyIdentity` if sign/scalar differs.
        let cert = builder.finish(concl);
        if verify_proof(&prob, &cert, limits).is_ok() {
            return Some((prob, cert));
        }
        // Fallback: divide by product of positive denominators via `InvertPos` + `MulNonNeg`!
        let mut builder2 = proof::CertBuilder::new(limits);
        builder2.seed_assumptions(&prob);
        let mut guards_ok2 = true;
        for d in pattern
            .denominators()
            .into_iter()
            .chain(bound.denominators())
        {
            if builder2.guard_denominator(&d).is_none() {
                guards_ok2 = false;
                break;
            }
        }
        if !guards_ok2 {
            continue;
        }
        let Some(pd_pos) = builder2.prove_pos(&pd.to_expr()) else {
            continue;
        };
        let Some(bd_pos) = builder2.prove_pos(&bd.to_expr()) else {
            continue;
        };
        let prod_pos = builder2.push_step(L0Rule::MulPos(pd_pos, bd_pos));
        let inv_pos = builder2.push_step(L0Rule::InvertPos(prod_pos));
        let Some(d_step) = splice_flat_cert(&mut builder2, &diff_cert) else {
            continue;
        };
        let concl2 = builder2.push_step(L0Rule::MulNonNeg(d_step, inv_pos));
        let cert2 = builder2.finish(concl2);
        if verify_proof(&prob, &cert2, limits).is_ok() {
            return Some((prob, cert2));
        }
    }
    None
}

struct ExportItem {
    family: &'static str,
    tag: String,
    arity: usize,
    pattern_str: String,
    op_tag: u8,
    bound_str: String,
    record: Record,
}

#[allow(clippy::too_many_arguments)]
fn finalize_record(
    family: &'static str,
    tag: String,
    prob: &Problem,
    cert: &ProofCert,
    op: RelOp,
    pattern: &E,
    bound: &E,
    elapsed_us: u64,
    limits: PolyLimits,
) -> Option<ExportItem> {
    // Independent verification #1: verify::verify_proof
    verify_proof(prob, cert, limits).ok()?;
    // Independent verification #2: verify::logic::Certificate::check
    let stmt = Statement::from(prob);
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
    let attempt = Attempt {
        generator: format!("track_b_pade_export::{family}"),
        source_id,
        parents: vec![],
        seed: 0,
        budget: 1,
        elapsed_us,
        states: cert.steps.len(),
        reason: tag.clone(),
        observations: vec![],
    };
    let record = Record::checked(source, Evidence::Proof(logic_cert), attempt).ok()?;
    let op_tag = match op {
        RelOp::Ge => 0u8,
        RelOp::Le => 1u8,
        _ => return None,
    };
    Some(ExportItem {
        family,
        tag,
        arity: prob.variables.len(),
        pattern_str: pattern.to_string(),
        op_tag,
        bound_str: bound.to_string(),
        record,
    })
}

enum TaskSpec {
    PadeRadical {
        family: &'static str,
        tag: String,
        is_3var: bool,
        is_x_over_sqrt: bool,
        k: Q,
        m: Q,
        a_pow: usize,
        b_pair: usize,
    },
    RatEnvelope {
        family: &'static str,
        tag: String,
        pattern: E,
        op: RelOp,
        bound: E,
    },
}

fn generate_all_tasks(limits: PolyLimits) -> Vec<TaskSpec> {
    let mut tasks = Vec::new();

    // ------------------------------------------------------------------------
    // 1. 2-variable homogeneous [1/1], [2/1], [2/2] Padé radical upper & lower
    //    bounds for sqrt(x^2 + k*y^2) and x / sqrt(x^2 + k*y^2)
    // ------------------------------------------------------------------------
    // (a) Exact square centers 1 + k = m^2 for m in 2..=12 (two-point exact at BOTH y=0 AND x=y!)
    for m_int in 2..=12i64 {
        let k = q_i(m_int * m_int - 1);
        let m = q_i(m_int);
        for &(pade_name, a_pow, b_pair) in &[
            ("2pt_p11_lo", 1usize, 1usize),
            ("2pt_p21_hi", 2, 1),
            ("2pt_p22_lo", 1, 2),
        ] {
            for is_x_over_sqrt in [false, true] {
                let kind_lbl = if is_x_over_sqrt {
                    "x_over_sqrt"
                } else {
                    "sqrt"
                };
                tasks.push(TaskSpec::PadeRadical {
                    family: "pade_2var_sq_center",
                    tag: format!("{kind_lbl}_k{}_m{}_{pade_name}", m_int * m_int - 1, m_int),
                    is_3var: false,
                    is_x_over_sqrt,
                    k: k.clone(),
                    m: m.clone(),
                    a_pow,
                    b_pair,
                });
            }
        }
    }

    // (b) Non-square integer centers k in {1, 2, 4, 5, 6, 7, 9, 10, 11, 12} using
    //     continued-fraction convergents m of sqrt(1 + k), plus 1-point CF bounds at y=0!
    let nonsquare_cf_centers: &[(i64, &[(i64, i64)])] = &[
        (1, &[(7, 5), (3, 2)]),
        (2, &[(7, 4), (5, 3)]),
        (4, &[(9, 4)]),
        (5, &[(5, 2)]),
        (6, &[(8, 3)]),
        (7, &[(17, 6)]),
        (9, &[(19, 6)]),
        (10, &[(10, 3)]),
        (11, &[(7, 2)]),
        (12, &[(18, 5)]),
    ];
    for &(k_int, ms) in nonsquare_cf_centers {
        let k = q_i(k_int);
        // 1-point CF convergents [1/1], [2/1], [2/2] at y = 0:
        for &(pade_name, a_pow, b_pair) in &[
            ("1pt_cf11_lo", 3usize, 0usize),
            ("1pt_cf21_hi", 4, 0),
            ("1pt_cf22_lo", 5, 0),
        ] {
            for is_x_over_sqrt in [false, true] {
                let kind_lbl = if is_x_over_sqrt {
                    "x_over_sqrt"
                } else {
                    "sqrt"
                };
                tasks.push(TaskSpec::PadeRadical {
                    family: "pade_2var_nonsq_cf",
                    tag: format!("{kind_lbl}_k{k_int}_{pade_name}"),
                    is_3var: false,
                    is_x_over_sqrt,
                    k: k.clone(),
                    m: q_i(2), // unused when b_pair == 0
                    a_pow,
                    b_pair,
                });
            }
        }
        // Two-point CF-convergent envelopes (exact at y = 0 and tangent at k*y^2/x^2 = m^2 - 1 ~= k):
        for &(mn, md) in ms {
            let m = q(mn, md);
            for &(pade_name, a_pow, b_pair) in &[
                ("2pt_p11_lo", 1usize, 1usize),
                ("2pt_p21_hi", 2, 1),
                ("2pt_p22_lo", 1, 2),
            ] {
                for is_x_over_sqrt in [false, true] {
                    let kind_lbl = if is_x_over_sqrt {
                        "x_over_sqrt"
                    } else {
                        "sqrt"
                    };
                    tasks.push(TaskSpec::PadeRadical {
                        family: "pade_2var_nonsq_cf",
                        tag: format!("{kind_lbl}_k{k_int}_m{mn}d{md}_{pade_name}"),
                        is_3var: false,
                        is_x_over_sqrt,
                        k: k.clone(),
                        m: m.clone(),
                        a_pow,
                        b_pair,
                    });
                }
            }
        }
    }

    // ------------------------------------------------------------------------
    // 2. 3-variable homogeneous two-point Padé radical bounds for
    //    sqrt(x^2 + k*y*z) and x / sqrt(x^2 + k*y*z) (exact at x=y=z AND y*z=0!)
    // ------------------------------------------------------------------------
    for m_int in 2..=12i64 {
        let k = q_i(m_int * m_int - 1);
        let m = q_i(m_int);
        for &(pade_name, a_pow, b_pair) in &[
            ("2pt_p11_lo", 1usize, 1usize),
            ("2pt_p21_hi", 2, 1),
            ("2pt_p22_lo", 1, 2),
        ] {
            for is_x_over_sqrt in [false, true] {
                let kind_lbl = if is_x_over_sqrt {
                    "x_over_sqrt"
                } else {
                    "sqrt"
                };
                tasks.push(TaskSpec::PadeRadical {
                    family: "pade_3var_two_point",
                    tag: format!(
                        "3v_{kind_lbl}_k{}_m{}_{pade_name}",
                        m_int * m_int - 1,
                        m_int
                    ),
                    is_3var: true,
                    is_x_over_sqrt,
                    k: k.clone(),
                    m: m.clone(),
                    a_pow,
                    b_pair,
                });
            }
        }
    }
    for &(k_int, mn, md) in &[
        (1i64, 7i64, 5i64),
        (2, 7, 4),
        (4, 9, 4),
        (5, 5, 2),
        (6, 8, 3),
        (7, 17, 6),
    ] {
        let k = q_i(k_int);
        let m = q(mn, md);
        for &(pade_name, a_pow, b_pair) in &[("2pt_p11_lo", 1usize, 1usize), ("2pt_p21_hi", 2, 1)] {
            for is_x_over_sqrt in [false, true] {
                let kind_lbl = if is_x_over_sqrt {
                    "x_over_sqrt"
                } else {
                    "sqrt"
                };
                tasks.push(TaskSpec::PadeRadical {
                    family: "pade_3var_nonsq_cf",
                    tag: format!("3v_{kind_lbl}_k{k_int}_m{mn}d{md}_{pade_name}"),
                    is_3var: true,
                    is_x_over_sqrt,
                    k: k.clone(),
                    m: m.clone(),
                    a_pow,
                    b_pair,
                });
            }
        }
    }

    // ------------------------------------------------------------------------
    // 3. Multiplicative-gauge rational-to-rational reciprocal envelopes:
    //    (a) f(x) = 1 / ((1 + x^a) * (1 + x^b))
    //    (b) f(x) = x^c / (1 + x^a + x^b)
    //    bounded above/below by g(x) = (alpha + beta*x^m) / (1 + gamma*x^m)
    // ------------------------------------------------------------------------
    let mut rat_targets: Vec<(String, E, Q, Option<Q>)> = Vec::new();
    // (label, expr, f(0), f(inf))
    for a in 1..=4u32 {
        for b in a..=5u32 {
            if a == 1 && b == 1 {
                continue;
            }
            let e = E::mk_div(
                E::int(1),
                E::mk_mul(
                    E::mk_add(E::int(1), pow_var("x", a)),
                    E::mk_add(E::int(1), pow_var("x", b)),
                ),
            );
            rat_targets.push((format!("prod_{a}_{b}"), e, Q::one(), Some(Q::zero())));
        }
    }
    for a in 1..=4u32 {
        for b in a..=5u32 {
            if a == b {
                continue;
            }
            for c in 0..=b {
                let num = pow_var("x", c);
                let den = E::mk_add(E::mk_add(E::int(1), pow_var("x", a)), pow_var("x", b));
                let e = E::mk_div(num, den);
                let f0 = if c == 0 { Q::one() } else { Q::zero() };
                let finf = if c < b {
                    Some(Q::zero())
                } else {
                    Some(Q::one())
                };
                rat_targets.push((format!("tri_{c}_{a}_{b}"), e, f0, finf));
            }
        }
    }

    for (label, pat, f0, finf) in rat_targets {
        let Some((v1, d1, d2)) = eval_jet2_at_1(&pat, limits) else {
            continue;
        };
        // For g(x) = (alpha + beta * x^m) / (1 + gamma * x^m):
        //   g(1) = (alpha + beta) / (1 + gamma) = v1
        //   g'(1) = m * (beta - alpha * gamma) / (1 + gamma)^2 = d1
        // Wait: rewrite in terms of (alpha, gamma) with beta = v1*(1+gamma) - alpha:
        //   beta - alpha*gamma = (1 + gamma)*(v1 - alpha)
        //   => g'(1) = m * (v1 - alpha) / (1 + gamma) = d1  !!
        // SO SUPER CLEAN:
        //   1 + gamma = m * (v1 - alpha) / d1  (when d1 != 0)!
        //   beta = v1*(1 + gamma) - alpha!
        let mut candidates_g: Vec<(String, Q, Q, Q, u32)> = Vec::new();
        for m in 1..=3u32 {
            let m_q = q_i(i64::from(m));
            // Mode 1: Match boundary at x = 0 (`alpha = f0`):
            if !d1.is_zero() {
                let alpha = f0.clone();
                let one_plus_gamma = &m_q * (&v1 - &alpha) / &d1;
                let gamma = &one_plus_gamma - Q::one();
                if gamma.is_positive() {
                    let beta = &v1 * &one_plus_gamma - &alpha;
                    candidates_g.push((format!("m{m}_at0"), alpha, beta, gamma, m));
                }
            }
            // Mode 2: Match boundary at x -> inf (`beta = L * gamma` where `L = finf`):
            if let Some(ref lim_inf) = finf
                && !d1.is_zero()
            {
                // From alpha = v1 - d1*(1+gamma)/m and beta = v1*(1+gamma) - alpha = lim_inf * gamma:
                //   v1*(1+gamma) - v1 + d1*(1+gamma)/m = lim_inf * gamma
                //   (v1 - lim_inf + d1/m) * gamma = -d1/m
                let denom = &v1 - lim_inf + &d1 / &m_q;
                if !denom.is_zero() {
                    let gamma = (-&d1 / &m_q) / denom;
                    if gamma.is_positive() {
                        let one_plus_gamma = Q::one() + &gamma;
                        let alpha = &v1 - &d1 * &one_plus_gamma / &m_q;
                        let beta = lim_inf * &gamma;
                        candidates_g.push((format!("m{m}_atinf"), alpha, beta, gamma, m));
                    }
                }
            }
            // Mode 3: 2nd-order Padé contact at x = 1 (`g''(1) = d2`):
            // Notice g'(x) = m*(beta - alpha*gamma)*x^(m-1) / (1 + gamma*x^m)^2,
            // so g''(1)/g'(1) = (m - 1) - 2*m*gamma/(1 + gamma)
            //   => 2*m*gamma/(1 + gamma) = (m - 1) - d2/d1!
            if !d1.is_zero() {
                let rhs_r = q_i(i64::from(m) - 1) - &d2 / &d1;
                let denom = q_i(2) * &m_q - &rhs_r;
                if !denom.is_zero() {
                    let gamma = &rhs_r / denom;
                    if gamma.is_positive() {
                        let one_plus_gamma = Q::one() + &gamma;
                        let alpha = &v1 - &d1 * &one_plus_gamma / &m_q;
                        let beta = &v1 * &one_plus_gamma - &alpha;
                        candidates_g.push((format!("m{m}_p2"), alpha, beta, gamma, m));
                    }
                }
            }
        }

        for (mode, alpha, beta, gamma, m) in candidates_g {
            // Skip if coefficients are huge or degenerate.
            if alpha.numer().bits() > 40
                || alpha.denom().bits() > 40
                || beta.numer().bits() > 40
                || beta.denom().bits() > 40
                || gamma.numer().bits() > 40
                || gamma.denom().bits() > 40
            {
                continue;
            }
            // Clear denominators so g(x) = (A + B*x^m) / (C + D*x^m) is clean.
            let (num_c, den_c) = clear_poly_pair(&[alpha, beta], &[Q::one(), gamma]);
            let xm = pow_var("x", m);
            let num_e = poly_expr_canonical(
                &E::mk_add(E::Num(num_c[0].clone()), scale_q(&num_c[1], xm.clone())),
                limits,
            );
            let den_e = poly_expr_canonical(
                &E::mk_add(E::Num(den_c[0].clone()), scale_q(&den_c[1], xm)),
                limits,
            );
            let bound = E::mk_div(num_e, den_e);
            for op in [RelOp::Le, RelOp::Ge] {
                if screen_1var_pos(&pat, op, &bound) {
                    let op_s = if op == RelOp::Le { "le" } else { "ge" };
                    tasks.push(TaskSpec::RatEnvelope {
                        family: "mult_gauge_rat_envelope",
                        tag: format!("{label}_{mode}_{op_s}"),
                        pattern: pat.clone(),
                        op,
                        bound: bound.clone(),
                    });
                }
            }
        }
    }

    tasks
}

fn run(cli: Cli) -> Result<(), Box<dyn std::error::Error>> {
    let started = Instant::now();
    let limits = PolyLimits::default();
    let threads = cli.threads.clamp(1, MAX_THREADS);

    let tasks = generate_all_tasks(limits);
    let total_tasks = tasks.len();

    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()?;

    let proved: Vec<ExportItem> = pool.install(|| {
        tasks
            .par_iter()
            .filter_map(|task| {
                let t0 = Instant::now();
                match task {
                    TaskSpec::PadeRadical {
                        family,
                        tag,
                        is_3var,
                        is_x_over_sqrt,
                        k,
                        m,
                        a_pow,
                        b_pair,
                    } => {
                        let (prob, cert, op, pat, bnd) = build_factored_pade_radical_cert(
                            *is_3var,
                            *is_x_over_sqrt,
                            k,
                            m,
                            *a_pow,
                            *b_pair,
                            limits,
                        )?;
                        let us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
                        finalize_record(
                            family,
                            tag.clone(),
                            &prob,
                            &cert,
                            op,
                            &pat,
                            &bnd,
                            us,
                            limits,
                        )
                    }
                    TaskSpec::RatEnvelope {
                        family,
                        tag,
                        pattern,
                        op,
                        bound,
                    } => {
                        let (prob, cert) = prove_rational_envelope_l0(pattern, *op, bound, limits)?;
                        let us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
                        finalize_record(
                            family,
                            tag.clone(),
                            &prob,
                            &cert,
                            *op,
                            pattern,
                            bound,
                            us,
                            limits,
                        )
                    }
                }
            })
            .collect()
    });

    // Deduplicate by (record.id) and (pattern_str, op_tag, bound_str), deterministic sort.
    let mut seen_ids = BTreeSet::new();
    let mut seen_sigs = BTreeSet::new();
    let mut selected: Vec<ExportItem> = Vec::new();
    for item in proved {
        let sig = (
            item.pattern_str.clone(),
            item.op_tag,
            item.bound_str.clone(),
        );
        if seen_ids.insert(item.record.id.clone()) && seen_sigs.insert(sig) {
            selected.push(item);
        }
    }
    selected.sort_by(|a, b| {
        a.family
            .cmp(b.family)
            .then_with(|| a.tag.cmp(&b.tag))
            .then_with(|| a.record.id.cmp(&b.record.id))
    });

    if let Some(parent) = cli.out.parent()
        && !parent.as_os_str().is_empty()
    {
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

    // Independently reload 100% of exported rows via LemmaBank::load_files.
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
    let mut n_arity1 = 0usize;
    let mut n_arity2 = 0usize;
    let mut n_arity3 = 0usize;
    for item in &selected {
        *by_family.entry(item.family).or_default() += 1;
        match item.arity {
            1 => n_arity1 += 1,
            2 => n_arity2 += 1,
            3 => n_arity3 += 1,
            _ => {}
        }
    }
    let file_bytes = fs::metadata(&cli.out)?.len();

    println!(
        "Exported {} pure-L0 verified Padé & multiplicative-gauge lemmas (1-var={}, 2-var={}, 3-var={}, from {} candidates) -> {} ({} bytes) in {:.2}s",
        selected.len(),
        n_arity1,
        n_arity2,
        n_arity3,
        total_tasks,
        cli.out.display(),
        file_bytes,
        started.elapsed().as_secs_f64()
    );
    println!(
        "  verify::verify_proof + verify::logic::Certificate::check: {}/{} (100%)",
        selected.len(),
        selected.len()
    );
    println!(
        "  LemmaBank::load_files verified: entries={}, local_orientations={} (arity2_orientations={})",
        bank.len(),
        bank.local_len(),
        bank.local_arity2_len()
    );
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
            eprintln!("track_b_pade_export error: {e}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verifies_2var_and_3var_two_point_pade_and_negative_mutation()
    -> Result<(), Box<dyn std::error::Error>> {
        let limits = PolyLimits::default();
        // 2-var two-point [1/1], [2/1], [2/2] for sqrt(x^2 + 3*y^2) (m = 2)
        for &(a_pow, b_pair) in &[(1usize, 1usize), (2, 1), (1, 2)] {
            for is_x_over_sqrt in [false, true] {
                let (prob, cert, _, _, _) = build_factored_pade_radical_cert(
                    false,
                    is_x_over_sqrt,
                    &q_i(3),
                    &q_i(2),
                    a_pow,
                    b_pair,
                    limits,
                )
                .ok_or("2-var Padé build failed")?;
                verify_proof(&prob, &cert, limits)?;
                let stmt = Statement::from(&prob);
                let lcert = Certificate {
                    version: Certificate::VERSION,
                    nodes: vec![Node {
                        rule: Rule::L0(Box::new(cert.clone())),
                        children: vec![],
                    }],
                };
                if lcert.check(&stmt).is_none() {
                    return Err("logic::Certificate::check failed".into());
                }
                // Negative mutation: flip inequality direction must be rejected!
                let mut bad = prob.clone();
                bad.goal.op = if prob.goal.op == RelOp::Ge {
                    RelOp::Le
                } else {
                    RelOp::Ge
                };
                if verify_proof(&bad, &cert, limits).is_ok() {
                    return Err("flipped inequality unexpectedly accepted".into());
                }
            }
        }

        // 3-var two-point [2/1] upper bound for sqrt(x^2 + 8*y*z) (m = 3)
        let (p3, c3, _, _, _) =
            build_factored_pade_radical_cert(true, false, &q_i(8), &q_i(3), 2, 1, limits)
                .ok_or("3-var Padé build failed")?;
        verify_proof(&p3, &c3, limits)?;
        let s3 = Statement::from(&p3);
        let lc3 = Certificate {
            version: Certificate::VERSION,
            nodes: vec![Node {
                rule: Rule::L0(Box::new(c3)),
                children: vec![],
            }],
        };
        if lc3.check(&s3).is_none() {
            return Err("3-var logic check failed".into());
        }
        Ok(())
    }

    #[test]
    fn verifies_multiplicative_gauge_reciprocal_envelope() -> Result<(), Box<dyn std::error::Error>>
    {
        let limits = PolyLimits::default();
        // 1 / ((1 + x)*(1 + x^2)) <= 1 / (1 + 3*x^2) for x >= 0
        let pat = E::mk_div(
            E::int(1),
            E::mk_mul(
                E::mk_add(E::int(1), E::var("x")),
                E::mk_add(E::int(1), pow_var("x", 2)),
            ),
        );
        let bnd = E::mk_div(
            E::int(1),
            E::mk_add(E::int(1), E::mk_mul(E::int(3), pow_var("x", 2))),
        );
        let (prob, cert) = prove_rational_envelope_l0(&pat, RelOp::Le, &bnd, limits)
            .ok_or("reciprocal envelope failed")?;
        verify_proof(&prob, &cert, limits)?;
        let stmt = Statement::from(&prob);
        let lcert = Certificate {
            version: Certificate::VERSION,
            nodes: vec![Node {
                rule: Rule::L0(Box::new(cert)),
                children: vec![],
            }],
        };
        if lcert.check(&stmt).is_none() {
            return Err("reciprocal envelope logic check failed".into());
        }
        Ok(())
    }
}
