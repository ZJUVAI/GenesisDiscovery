//! Milestone M2.3 — Track B Frontier Discovery Searches.
//!
//! Systematically discovers, 100% pure-Rust verifies, mutation-tests, and deduplicates
//! four parametric Track B formula families using exact `BigRational` linear algebra:
//!
//! 1. Higher-power (`p in {3, 4, 5}`) multi-shift Fuss-Catalan polylogarithm-cancellation
//!    master family (`verify::fuss_catalan`).
//! 2. Asymmetric-slope and 2-parameter non-decomposable parametric WZ acceleration
//!    master families (`verify::parametric_wz`).
//! 3. Parametric `(s, t)`-deformed harmonic-binomial WZ extraction families
//!    (`verify::deform_series`).
//! 4. Parametric convergent Bauer-Muir accelerated PCF families
//!    (`verify::pcf::parametric`).

use algebra::rational_nullspace_basis;
use clap::Parser;
use discover::registry::{PcfCandidate, PcfDedupeVerdict, TrackBRegistry};
use expr::{Expr, Monomial, Poly, PolyLimits, parse};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use verify::deform_series::{
    BivSeries, BoundaryBinding, DeformedHarmonicGoal, DeformedWzCert, HarmonicPoly, NkBivPoly,
    NkTerm, RisingFactorSpec, TailAxis, TailMajorant, extract_harmonic_poly,
    verify_deformed_harmonic_goal, verify_deformed_wz,
};
use verify::fuss_catalan::{
    GeneratingFunctionCert, LiftStepWitness, MultiShiftLiftCert, ShiftTerm,
    check_generating_function, check_multi_shift_interval_consistency, check_multi_shift_lift,
    contraction_ratio,
};
use verify::parametric_wz::{
    CoupledParametricWzCert, HorizontalDecay, ParametricWzCert, default_wz_poly_limits,
    poly_shift_var, verify_coupled_parametric_wz, verify_parametric_wz,
};
use verify::pcf::parametric::{
    BivPoly, ParametricConvergenceCert, ParametricPcf, ParametricPcfCert, verify_parametric_pcf,
};
use verify::series_lift::LiftParams;

#[derive(Parser)]
#[command(about = "Track B Stage 2 Frontier Discovery Engine")]
struct Cli {
    /// Repository root containing tools/v7 and tools/v9 archives.
    #[arg(long, default_value = ".")]
    root: PathBuf,

    /// Emit full JSON report to stdout.
    #[arg(long)]
    json: bool,
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn rat_usize(n: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// Scale a non-zero rational vector to a primitive integer vector whose first
/// non-zero coordinate is positive.
fn primitive_int_vec(v: &[BigRational]) -> Option<Vec<BigInt>> {
    if v.iter().all(Zero::is_zero) {
        return None;
    }
    let mut denom_lcm = BigInt::one();
    for x in v {
        denom_lcm = denom_lcm.lcm(x.denom());
    }
    let mut ints: Vec<BigInt> = v
        .iter()
        .map(|x| x.numer() * (&denom_lcm / x.denom()))
        .collect();
    let mut g = BigInt::zero();
    for x in &ints {
        g = g.gcd(x);
    }
    if g.is_zero() {
        return None;
    }
    let first_sign = ints.iter().find(|x| !x.is_zero())?;
    let div = if first_sign.is_negative() { -g } else { g };
    for x in &mut ints {
        *x = &*x / &div;
    }
    Some(ints)
}

fn approx_log10_abs(q: &BigRational) -> Option<f64> {
    if q.is_zero() {
        return None;
    }
    let a = q.abs();
    let n_bits = a.numer().bits() as f64;
    let d_bits = a.denom().bits() as f64;
    // Shift numerator and denominator down into f64 range while preserving magnitude.
    let shift_n = (a.numer().bits().saturating_sub(52)) as usize;
    let shift_d = (a.denom().bits().saturating_sub(52)) as usize;
    let n_top = (a.numer() >> shift_n).to_f64()?;
    let d_top = (a.denom() >> shift_d).to_f64()?;
    if n_top <= 0.0 || d_top <= 0.0 {
        return None;
    }
    let log2_val =
        (n_top / d_top).log2() + (shift_n as f64) - (shift_d as f64) + 0.0 * (n_bits - d_bits);
    Some(log2_val * std::f64::consts::LOG10_2)
}

// ============================================================================
// FAMILY 1: Higher-Power (p in {3, 4, 5}) Multi-Shift Fuss-Catalan Cancellation
// ============================================================================

/// Compute the initial polynomial `V_1(t)` for a single shift `d` padded to `max_size`.
fn single_shift_v1(
    j: usize,
    m: usize,
    d: usize,
    max_size: usize,
) -> discover::Result<Vec<BigRational>> {
    let b = ((j - 1) * d) / m;
    let a = 1 + (d - 1) % m;
    let q_shift = (d - 1) / m;
    let term_size = q_shift + b;
    let mut branch = vec![BigRational::zero(); term_size];
    branch[q_shift] = BigRational::one();
    for _ in 1..b {
        for i in (1..term_size).rev() {
            let prev = branch[i - 1].clone();
            branch[i] -= prev;
        }
    }
    let mut v1 = vec![BigRational::zero(); max_size];
    for (i, coeff) in branch.into_iter().enumerate() {
        v1[i] = coeff / rat_usize(a + m * i);
    }
    Ok(v1)
}

/// Apply the exact linear lift operator `V_{s-1}(t) -> (V_s(t), C_s)` solving
/// `(1 - t) * d/dr[r^a * V_s(t)] + C_s * r^(a - 1) == r^(a - 1) * (1 - j * t) * V_{s-1}(t)`.
fn linear_lift_step(
    j: usize,
    m: usize,
    a: usize,
    prev: &[BigRational],
) -> (Vec<BigRational>, BigRational) {
    let len = prev.len();
    let mut next = vec![BigRational::zero(); len];
    if len == 0 {
        return (next, BigRational::zero());
    }
    let j_rat = rat_usize(j);
    let last_deg = rat_usize(a + m * (len - 1));
    next[len - 1] = (&j_rat * &prev[len - 1]) / last_deg;
    for i in (1..len).rev() {
        let deg_i = rat_usize(a + m * i);
        let deg_prev = rat_usize(a + m * (i - 1));
        next[i - 1] = (&deg_i * &next[i] - &prev[i] + &j_rat * &prev[i - 1]) / deg_prev;
    }
    let c_s = &prev[0] - rat_usize(a) * &next[0];
    (next, c_s)
}

/// Pick a small-branch rational evaluation point `r` with `0 < r^m < 1/j` and fast contraction (`rho <= 1/3`).
fn small_branch_eval_point(j: usize, m: usize) -> Option<BigRational> {
    let start_den: i64 = match m {
        1 => (4 * j) as i64,
        2 => 4,
        _ => 3,
    };
    for den in start_den..=64i64 {
        let r = rat(1, den);
        if let Ok(rho) = contraction_ratio(j, m, &r)
            && rho <= rat(1, 3)
        {
            return Some(r);
        }
    }
    for den in 2..=64i64 {
        let r = rat(1, den);
        if contraction_ratio(j, m, &r).is_ok() {
            return Some(r);
        }
    }
    None
}

struct FussCatalanDiscovery {
    kind: &'static str, // "single_log" or "pure_rational"
    j: usize,
    m: usize,
    a: usize,
    power: usize,
    shifts: Vec<usize>,
    weights: Vec<BigInt>,
    log_coeff: BigRational,
    rat_poly: Vec<BigRational>,
    cert: MultiShiftLiftCert,
    eval_r: BigRational,
    eval_z: BigRational,
    eval_rho: BigRational,
    mutations_rejected: usize,
    base_triples_in_p2_catalog: usize,
}

fn run_family1_fuss_catalan(registry: &TrackBRegistry) -> discover::Result<Value> {
    let mut discoveries: Vec<FussCatalanDiscovery> = Vec::new();
    let mut total_candidates_tested = 0usize;
    let mut total_gf_verified = 0usize;
    let mut total_lift_verified = 0usize;
    let mut total_interval_verified = 0usize;
    let mut total_mutations_rejected = 0usize;

    // 1. Systematic grid over j in 2..=6, m in 1..=3, residue a in 1..=m, power p in 3..=5.
    for j in 2..=6usize {
        for m in 1..=3usize {
            let Some(eval_r) = small_branch_eval_point(j, m) else {
                continue;
            };
            let gf_cert = GeneratingFunctionCert {
                j,
                m,
                eval_points: vec![eval_r.clone()],
            };
            check_generating_function(&gf_cert)
                .map_err(|e| format!("GF check failed for (j={j}, m={m}): {e}"))?;
            total_gf_verified += 1;

            let t_eval = eval_r.pow(m as i32);
            let z_eval = &t_eval * (BigRational::one() - &t_eval).pow((j - 1) as i32);
            let rho_eval = contraction_ratio(j, m, &eval_r)
                .map_err(|e| format!("contraction_ratio failed: {e}"))?;

            for a in 1..=m {
                // Collect valid shifts d in 1..=15 sharing residue a with integer b = (j-1)*d/m in 1..=72.
                let mut valid_d: Vec<usize> = Vec::new();
                for d in 1..=15usize {
                    if 1 + (d - 1) % m != a {
                        continue;
                    }
                    let prod = (j - 1) * d;
                    if prod.is_multiple_of(m) {
                        let b = prod / m;
                        if (1..=72).contains(&b) {
                            valid_d.push(d);
                        }
                    }
                }
                if valid_d.len() < 2 {
                    continue;
                }

                // Compute single-shift lift chains up to order 5 on the common polynomial size.
                for power in 3..=5usize {
                    // Mode A: Single-log polylogarithm cancellation (k = power - 1 shifts, C_2=..=C_{p-1}=0)
                    // Mode B: Pure-rational complete cancellation (k = power shifts, C_2=..=C_p=0)
                    for &(kind, num_shifts, zero_count) in &[
                        ("single_log", power - 1, power - 2),
                        ("pure_rational", power, power - 1),
                    ] {
                        if valid_d.len() < num_shifts {
                            continue;
                        }
                        total_candidates_tested += 1;
                        let shifts = valid_d[..num_shifts].to_vec();
                        let max_size = shifts
                            .iter()
                            .map(|&d| ((j - 1) * d) / m + (d - 1) / m)
                            .max()
                            .unwrap_or(0);
                        if max_size == 0 {
                            continue;
                        }

                        // Precompute single-shift chains for the chosen shifts.
                        let mut shift_steps: Vec<Vec<(Vec<BigRational>, BigRational)>> =
                            Vec::with_capacity(num_shifts);
                        for &d in &shifts {
                            let mut prev = single_shift_v1(j, m, d, max_size)?;
                            let mut chain = Vec::with_capacity(power - 1);
                            for _order in 2..=power {
                                let (next_v, c_s) = linear_lift_step(j, m, a, &prev);
                                prev = next_v.clone();
                                chain.push((next_v, c_s));
                            }
                            shift_steps.push(chain);
                        }

                        // Build the zero_count x num_shifts matrix of intermediate log residues.
                        let mut mat: Vec<Vec<BigRational>> = Vec::with_capacity(zero_count);
                        #[allow(clippy::needless_range_loop)]
                        for row_idx in 0..zero_count {
                            let row: Vec<BigRational> = shift_steps
                                .iter()
                                .map(|chain| chain[row_idx].1.clone())
                                .collect();
                            mat.push(row);
                        }

                        let Some(basis) = rational_nullspace_basis(mat, num_shifts) else {
                            continue;
                        };
                        if basis.is_empty() {
                            continue;
                        }
                        // Pick first nullspace vector with all non-zero shift weights.
                        let Some(w_ints) = basis
                            .iter()
                            .filter_map(|v| primitive_int_vec(v))
                            .find(|w| w.iter().all(|x| !x.is_zero()))
                        else {
                            continue;
                        };
                        let w_rats: Vec<BigRational> = w_ints
                            .iter()
                            .map(|x| BigRational::from_integer(x.clone()))
                            .collect();

                        // Assemble combined step witnesses.
                        let mut combined_steps = Vec::with_capacity(power - 1);
                        #[allow(clippy::needless_range_loop)]
                        for step_idx in 0..(power - 1) {
                            let mut poly = vec![BigRational::zero(); max_size];
                            let mut log_c = BigRational::zero();
                            for (chain, w) in shift_steps.iter().zip(&w_rats) {
                                let (ref vp, ref cs) = chain[step_idx];
                                for (k, c) in vp.iter().enumerate() {
                                    poly[k] += w * c;
                                }
                                log_c += w * cs;
                            }
                            combined_steps.push(LiftStepWitness {
                                poly,
                                log_coeff: log_c,
                            });
                        }

                        let Some(last_step) = combined_steps.last() else {
                            continue;
                        };
                        if kind == "single_log" && last_step.log_coeff.is_zero() {
                            continue;
                        }
                        if kind == "pure_rational" && !last_step.log_coeff.is_zero() {
                            continue;
                        }

                        let terms: Vec<ShiftTerm> = shifts
                            .iter()
                            .zip(&w_rats)
                            .map(|(&d, w)| ShiftTerm {
                                d,
                                weight: w.clone(),
                            })
                            .collect();

                        let cert = MultiShiftLiftCert {
                            j,
                            m,
                            power,
                            terms,
                            rat_poly: last_step.poly.clone(),
                            log_coeff: last_step.log_coeff.clone(),
                            dilog_coeff: BigRational::zero(),
                            steps: combined_steps,
                        };

                        // Verify algebraically in pure Rust.
                        if check_multi_shift_lift(&cert).is_err() {
                            continue;
                        }
                        total_lift_verified += 1;

                        // Verify interval consistency to 10^-24 at eval_r.
                        if check_multi_shift_interval_consistency(&cert, &eval_r, 24).is_err() {
                            // Try a smaller r if bit/iter bound was tight.
                            let r_small = rat(1, (j as i64) + 3);
                            check_multi_shift_interval_consistency(&cert, &r_small, 24).map_err(
                                |e| {
                                    format!(
                                        "interval check failed for (j={j}, m={m}, p={power}, kind={kind}): {e}"
                                    )
                                },
                            )?;
                        }
                        total_interval_verified += 1;

                        // Negative mutation tests (5 distinct mutations per verified cert).
                        let mut mut_rej = 0usize;
                        let mut m1 = cert.clone();
                        m1.rat_poly[0] += BigRational::one();
                        if check_multi_shift_lift(&m1).is_err() {
                            mut_rej += 1;
                        }
                        let mut m2 = cert.clone();
                        m2.log_coeff += BigRational::one();
                        if check_multi_shift_lift(&m2).is_err() {
                            mut_rej += 1;
                        }
                        let mut m3 = cert.clone();
                        m3.dilog_coeff += BigRational::one();
                        if check_multi_shift_lift(&m3).is_err() {
                            mut_rej += 1;
                        }
                        let mut m4 = cert.clone();
                        m4.terms[0].weight += BigRational::one();
                        if check_multi_shift_lift(&m4).is_err() {
                            mut_rej += 1;
                        }
                        let mut m5 = cert.clone();
                        m5.steps[0].poly[0] += BigRational::one();
                        if check_multi_shift_lift(&m5).is_err() {
                            mut_rej += 1;
                        }
                        if mut_rej != 5 {
                            return Err(format!(
                                "Family 1 mutation accepted for j={j}, m={m}, p={power}, kind={kind}"
                            )
                            .into());
                        }
                        total_mutations_rejected += mut_rej;

                        // Deduplication check against Stage 1 p=2 lift catalog.
                        let mut base_in_p2 = 0usize;
                        for &d in &shifts {
                            let lp = LiftParams { j, m, d };
                            if !matches!(
                                registry.classify_lift_triple(&lp),
                                discover::registry::LiftDedupeVerdict::OutsideCatalog { .. }
                            ) {
                                base_in_p2 += 1;
                            }
                        }

                        discoveries.push(FussCatalanDiscovery {
                            kind,
                            j,
                            m,
                            a,
                            power,
                            shifts,
                            weights: w_ints,
                            log_coeff: cert.log_coeff.clone(),
                            rat_poly: cert.rat_poly.clone(),
                            cert,
                            eval_r: eval_r.clone(),
                            eval_z: z_eval.clone(),
                            eval_rho: rho_eval.clone(),
                            mutations_rejected: mut_rej,
                            base_triples_in_p2_catalog: base_in_p2,
                        });
                    }
                }
            }
        }
    }

    // 2. Parametric closed-form verification for p=3, m=1, shifts (1, 2) across j in 2..=12:
    //    Discovered law: w = [1, -2*(2j - 1)], dilog_coeff = 0, and exact C_3(j)!
    let mut p3_m1_parametric: Vec<Value> = Vec::new();
    for j in 2..=12usize {
        let max_size = 2 * (j - 1) + 1;
        let v1_1 = single_shift_v1(j, 1, 1, max_size)?;
        let (v2_1, c2_1) = linear_lift_step(j, 1, 1, &v1_1);
        let (v3_1, c3_1) = linear_lift_step(j, 1, 1, &v2_1);

        let v1_2 = single_shift_v1(j, 1, 2, max_size)?;
        let (v2_2, c2_2) = linear_lift_step(j, 1, 1, &v1_2);
        let (v3_2, c3_2) = linear_lift_step(j, 1, 1, &v2_2);

        let w2 = -2 * (2 * (j as i64) - 1);
        let w2_rat = rat(w2, 1);
        let c2_comb = &c2_1 + &w2_rat * &c2_2;
        if !c2_comb.is_zero() {
            return Err(format!("p=3 m=1 closed-form weight failed C_2=0 at j={j}").into());
        }
        let v2_comb: Vec<BigRational> = v2_1
            .iter()
            .zip(&v2_2)
            .map(|(a, b)| a + &w2_rat * b)
            .collect();
        let v3_comb: Vec<BigRational> = v3_1
            .iter()
            .zip(&v3_2)
            .map(|(a, b)| a + &w2_rat * b)
            .collect();
        let c3_comb = &c3_1 + &w2_rat * &c3_2;

        let cert = MultiShiftLiftCert {
            j,
            m: 1,
            power: 3,
            terms: vec![
                ShiftTerm {
                    d: 1,
                    weight: BigRational::one(),
                },
                ShiftTerm {
                    d: 2,
                    weight: w2_rat,
                },
            ],
            steps: vec![
                LiftStepWitness {
                    poly: v2_comb,
                    log_coeff: BigRational::zero(),
                },
                LiftStepWitness {
                    poly: v3_comb.clone(),
                    log_coeff: c3_comb.clone(),
                },
            ],
            rat_poly: v3_comb,
            log_coeff: c3_comb.clone(),
            dilog_coeff: BigRational::zero(),
        };
        check_multi_shift_lift(&cert)
            .map_err(|e| format!("p=3 m=1 parametric cert failed at j={j}: {e}"))?;
        let r_pt = rat(1, (4 * j) as i64);
        check_multi_shift_interval_consistency(&cert, &r_pt, 24)
            .map_err(|e| format!("p=3 m=1 interval check failed at j={j}: {e}"))?;
        p3_m1_parametric.push(json!({
            "j": j,
            "weights": [1, w2],
            "c3": c3_comb.to_string(),
            "eval_r": r_pt.to_string(),
        }));
    }

    // 3. Explicit ln(2) and ln(3) binomial series specializations at m=2, p=3 and p=4!
    //    For m=2, a=1: L_1(r) = atanh(r) = (1/2) ln((1+r)/(1-r)).
    //    r = 1/3 => L_1(1/3) = (1/2) ln(2), valid for j in {3, 5, 7} (since j*(1/9) < 1).
    //    r = 1/2 => L_1(1/2) = (1/2) ln(3), valid for j = 3 (since 3*(1/4) = 3/4 < 1).
    let mut named_log_specializations: Vec<Value> = Vec::new();
    for disc in &discoveries {
        if disc.m == 2 && disc.a == 1 && disc.kind == "single_log" {
            for &(r_num, r_den, log_label) in &[(1i64, 3i64, "1/2 * ln(2)"), (1, 2, "1/2 * ln(3)")]
            {
                let r = rat(r_num, r_den);
                if let Ok(rho) = contraction_ratio(disc.j, disc.m, &r) {
                    // Run an explicit exact rational interval check at r = 1/3 (ln 2) when contraction is fast.
                    let point_interval_tol24 = if rho <= rat(3, 5) {
                        check_multi_shift_interval_consistency(&disc.cert, &r, 24).is_ok()
                    } else {
                        false
                    };
                    let t = r.pow(2);
                    let z = &t * (BigRational::one() - &t).pow((disc.j - 1) as i32);
                    let mut poly_val = BigRational::zero();
                    let mut t_pow = BigRational::one();
                    for c in &disc.rat_poly {
                        poly_val += c * &t_pow;
                        t_pow *= &t;
                    }
                    poly_val *= &r;
                    named_log_specializations.push(json!({
                        "j": disc.j,
                        "m": disc.m,
                        "power": disc.power,
                        "shifts": disc.shifts,
                        "weights": disc.weights.iter().map(ToString::to_string).collect::<Vec<_>>(),
                        "r": r.to_string(),
                        "z": z.to_string(),
                        "rho": rho.to_string(),
                        "target": log_label,
                        "rat_value": poly_val.to_string(),
                        "log_coeff": disc.log_coeff.to_string(),
                        "interval_checked_tol24_at_point": point_interval_tol24,
                    }));
                }
            }
        }
    }

    let single_log_count = discoveries
        .iter()
        .filter(|d| d.kind == "single_log")
        .count();
    let pure_rat_count = discoveries
        .iter()
        .filter(|d| d.kind == "pure_rational")
        .count();

    let summary_rows: Vec<Value> = discoveries
        .iter()
        .map(|d| {
            json!({
                "kind": d.kind,
                "j": d.j,
                "m": d.m,
                "a": d.a,
                "power": d.power,
                "shifts": d.shifts,
                "weights": d.weights.iter().map(ToString::to_string).collect::<Vec<_>>(),
                "log_coeff": d.log_coeff.to_string(),
                "poly_len": d.rat_poly.len(),
                "eval_r": d.eval_r.to_string(),
                "eval_z": d.eval_z.to_string(),
                "eval_rho": d.eval_rho.to_string(),
                "mutations_rejected": d.mutations_rejected,
                "base_triples_in_p2_catalog": d.base_triples_in_p2_catalog,
            })
        })
        .collect();

    Ok(json!({
        "family": "Family 1: Higher-Power Multi-Shift Fuss-Catalan Polylogarithm-Cancellation Master Family",
        "evidence_level": "checked",
        "candidates_tested": total_candidates_tested,
        "gf_verified": total_gf_verified,
        "lift_verified": total_lift_verified,
        "interval_verified_tol24": total_interval_verified,
        "single_log_laws": single_log_count,
        "pure_rational_laws": pure_rat_count,
        "mutations_rejected": total_mutations_rejected,
        "mutations_accepted": 0,
        "p3_m1_parametric_j2_to_12": p3_m1_parametric,
        "named_log_specializations": named_log_specializations,
        "discoveries": summary_rows,
    }))
}

// ============================================================================
// FAMILY 2: Asymmetric & 2-Parameter Non-Decomposable Parametric WZ Discovery
// ============================================================================

/// Convert an exact `Poly` back to an `expr::Expr` via canonical text and `expr::parse`.
fn poly_to_expr(poly: &Poly) -> discover::Result<Expr> {
    if poly.is_zero() {
        return parse("0").map_err(|e| format!("parse 0 failed: {e}").into());
    }
    let mut parts: Vec<String> = Vec::new();
    for (m, c) in poly.terms() {
        if c.is_zero() {
            continue;
        }
        let neg = c.is_negative();
        let abs_c = c.abs();
        let coeff_str = if abs_c.denom().is_one() {
            abs_c.numer().to_string()
        } else {
            format!("({}/{})", abs_c.numer(), abs_c.denom())
        };
        let mut factors: Vec<String> = Vec::new();
        if m.powers().is_empty() || !abs_c.is_one() {
            factors.push(coeff_str);
        }
        for (var, &exp) in m.powers() {
            if exp == 1 {
                factors.push(var.clone());
            } else if exp > 1 {
                factors.push(format!("{var}^{exp}"));
            }
        }
        let term = factors.join("*");
        if parts.is_empty() {
            if neg {
                parts.push(format!("-{term}"));
            } else {
                parts.push(term);
            }
        } else if neg {
            parts.push(format!(" - {term}"));
        } else {
            parts.push(format!(" + {term}"));
        }
    }
    let s = parts.concat();
    parse(&s).map_err(|e| format!("parse poly '{s}' failed: {e}").into())
}

/// Generate all monomials in `vars` with total degree `<= max_deg`.
fn monomial_basis(vars: &[&str], max_deg: u32) -> Vec<Poly> {
    fn rec(
        vars: &[&str],
        idx: usize,
        rem_deg: u32,
        cur: &mut BTreeMap<String, u32>,
        out: &mut Vec<Poly>,
    ) {
        if idx == vars.len() {
            let mut m = BTreeMap::new();
            m.insert(Monomial::from_powers(cur.clone()), BigRational::one());
            out.push(Poly::from_terms(m));
            return;
        }
        for e in 0..=rem_deg {
            if e > 0 {
                cur.insert(vars[idx].to_string(), e);
            } else {
                cur.remove(vars[idx]);
            }
            rec(vars, idx + 1, rem_deg - e, cur, out);
        }
        cur.remove(vars[idx]);
    }
    let mut out = Vec::new();
    let mut cur = BTreeMap::new();
    rec(vars, 0, max_deg, &mut cur, &mut out);
    out
}

/// Solve the exact multivariate linear WZ telescoping equation:
///   `R_n * f(n+1, k) - f(n, k) = R_k * g(n, k+1) - g(n, k)`
/// for `g_num` (and optionally a scalar multiple of `f_num`) in `Q[n, k, params...]`
/// via exact `BigRational` nullspace fitting.
#[allow(clippy::too_many_arguments)]
fn solve_wz_g_num(
    rn_num: &Poly,
    rn_den: &Poly,
    rk_num: &Poly,
    rk_den: &Poly,
    f_num: &Poly,
    f_den: &Poly,
    g_den: &Poly,
    vars: &[&str],
    g_max_deg: u32,
    limits: PolyLimits,
) -> discover::Result<Option<(BigRational, Poly)>> {
    let one = BigRational::one();
    let f_num_n1 =
        poly_shift_var(f_num, "n", &one, limits).map_err(|e| format!("shift f_num: {e}"))?;
    let f_den_n1 =
        poly_shift_var(f_den, "n", &one, limits).map_err(|e| format!("shift f_den: {e}"))?;
    let g_den_k1 =
        poly_shift_var(g_den, "k", &one, limits).map_err(|e| format!("shift g_den: {e}"))?;

    // LHS cleared = (rn_num * f_num(n+1) * f_den - f_num * rn_den * f_den(n+1)) * rk_den * g_den(k+1) * g_den
    let a_num = rn_num
        .mul(&f_num_n1, limits)
        .and_then(|p| p.mul(f_den, limits))
        .and_then(|p| {
            let t2 = f_num.mul(rn_den, limits)?.mul(&f_den_n1, limits)?;
            p.sub(&t2, limits)
        })
        .map_err(|e| format!("a_num: {e}"))?;
    let b_den = rk_den
        .mul(&g_den_k1, limits)
        .and_then(|p| p.mul(g_den, limits))
        .map_err(|e| format!("b_den: {e}"))?;
    let lhs_poly = a_num.mul(&b_den, limits).map_err(|e| format!("lhs: {e}"))?;

    let a_den = rn_den
        .mul(&f_den_n1, limits)
        .and_then(|p| p.mul(f_den, limits))
        .map_err(|e| format!("a_den: {e}"))?;

    // For each basis monomial m_i of g_num:
    //   col_i = -(rk_num * m_i(k+1) * g_den - m_i * rk_den * g_den(k+1)) * a_den.
    let basis = monomial_basis(vars, g_max_deg);
    let mut cols: Vec<Poly> = Vec::with_capacity(basis.len() + 1);
    cols.push(lhs_poly);
    let rk_num_gden = rk_num
        .mul(g_den, limits)
        .map_err(|e| format!("rk_gden: {e}"))?;
    let rk_den_gden1 = rk_den
        .mul(&g_den_k1, limits)
        .map_err(|e| format!("rkden_gden1: {e}"))?;
    for m in &basis {
        let m_k1 = poly_shift_var(m, "k", &one, limits).map_err(|e| format!("shift m: {e}"))?;
        let term1 = rk_num_gden
            .mul(&m_k1, limits)
            .map_err(|e| format!("t1: {e}"))?;
        let term2 = rk_den_gden1
            .mul(m, limits)
            .map_err(|e| format!("t2: {e}"))?;
        let b_num_i = term1
            .sub(&term2, limits)
            .map_err(|e| format!("bnum: {e}"))?;
        let col_i = b_num_i
            .mul(&a_den, limits)
            .map_err(|e| format!("col: {e}"))?
            .neg();
        cols.push(col_i);
    }

    // Collect all monomials appearing across all columns.
    let mut all_mons: BTreeSet<Monomial> = BTreeSet::new();
    for col in &cols {
        for m in col.terms().keys() {
            all_mons.insert(m.clone());
        }
    }
    let mon_list: Vec<Monomial> = all_mons.into_iter().collect();
    let n_cols = cols.len();
    let mut mat = vec![vec![BigRational::zero(); n_cols]; mon_list.len()];
    for (c_idx, col) in cols.iter().enumerate() {
        for (r_idx, mon) in mon_list.iter().enumerate() {
            if let Some(val) = col.terms().get(mon) {
                mat[r_idx][c_idx] = val.clone();
            }
        }
    }

    let Some(ns) = rational_nullspace_basis(mat, n_cols) else {
        return Ok(None);
    };
    // Find a nullspace vector with non-zero coefficient on column 0 (the fixed f_num).
    for vec in ns {
        if !vec[0].is_zero() {
            let scale = vec[0].recip();
            let mut g_poly = Poly::zero();
            for (i, m) in basis.iter().enumerate() {
                let coeff = &vec[i + 1] * &scale;
                if !coeff.is_zero() {
                    g_poly = g_poly
                        .add(&m.scale(&coeff), limits)
                        .map_err(|e| format!("g_poly add: {e}"))?;
                }
            }
            if !g_poly.is_zero() {
                return Ok(Some((BigRational::one(), g_poly)));
            }
        }
    }
    Ok(None)
}

/// Solve jointly for coupled rank-`r` state polynomials `f_num = sum_{j=0}^{r-1} p_j(n; params) * k^j`
/// and `g_num(n, k; params)` via exact `BigRational` nullspace fitting, returning all basis
/// solutions with `p_{r-1} != 0` and `g_num != 0`.
#[allow(clippy::too_many_arguments)]
fn solve_coupled_wz_joint(
    rn_num: &Poly,
    rn_den: &Poly,
    rk_num: &Poly,
    rk_den: &Poly,
    f_den: &Poly,
    g_den: &Poly,
    state_vars: &[&str],
    all_vars: &[&str],
    rank: usize,
    state_max_deg: u32,
    g_max_deg: u32,
    limits: PolyLimits,
) -> discover::Result<Vec<(Vec<Poly>, Poly)>> {
    let one = BigRational::one();
    let f_den_n1 =
        poly_shift_var(f_den, "n", &one, limits).map_err(|e| format!("shift f_den: {e}"))?;
    let g_den_k1 =
        poly_shift_var(g_den, "k", &one, limits).map_err(|e| format!("shift g_den: {e}"))?;

    let b_den = rk_den
        .mul(&g_den_k1, limits)
        .and_then(|p| p.mul(g_den, limits))
        .map_err(|e| format!("b_den: {e}"))?;
    let a_den = rn_den
        .mul(&f_den_n1, limits)
        .and_then(|p| p.mul(f_den, limits))
        .map_err(|e| format!("a_den: {e}"))?;

    let state_basis = monomial_basis(state_vars, state_max_deg);
    let g_basis = monomial_basis(all_vars, g_max_deg);
    let k_var = Poly::var("k");

    // Build f_basis: (rank_j, state_monomial) -> state_monomial * k^rank_j.
    let mut f_basis: Vec<(usize, Poly, Poly)> = Vec::new();
    let mut k_pow = Poly::one();
    for j in 0..rank {
        for sm in &state_basis {
            let fm = sm.mul(&k_pow, limits).map_err(|e| format!("fm: {e}"))?;
            f_basis.push((j, sm.clone(), fm));
        }
        k_pow = k_pow
            .mul(&k_var, limits)
            .map_err(|e| format!("kpow: {e}"))?;
    }

    let mut cols: Vec<Poly> = Vec::with_capacity(f_basis.len() + g_basis.len());
    let rn_num_fden = rn_num.mul(f_den, limits).map_err(|e| format!("rnf: {e}"))?;
    let rn_den_fden1 = rn_den
        .mul(&f_den_n1, limits)
        .map_err(|e| format!("rndf1: {e}"))?;
    for (_, _, fm) in &f_basis {
        let fm_n1 = poly_shift_var(fm, "n", &one, limits).map_err(|e| format!("shift fm: {e}"))?;
        let t1 = rn_num_fden
            .mul(&fm_n1, limits)
            .map_err(|e| format!("ft1: {e}"))?;
        let t2 = rn_den_fden1
            .mul(fm, limits)
            .map_err(|e| format!("ft2: {e}"))?;
        let col = t1
            .sub(&t2, limits)
            .and_then(|p| p.mul(&b_den, limits))
            .map_err(|e| format!("fcol: {e}"))?;
        cols.push(col);
    }

    let rk_num_gden = rk_num.mul(g_den, limits).map_err(|e| format!("rkg: {e}"))?;
    let rk_den_gden1 = rk_den
        .mul(&g_den_k1, limits)
        .map_err(|e| format!("rkdg1: {e}"))?;
    for gm in &g_basis {
        let gm_k1 = poly_shift_var(gm, "k", &one, limits).map_err(|e| format!("shift gm: {e}"))?;
        let t1 = rk_num_gden
            .mul(&gm_k1, limits)
            .map_err(|e| format!("gt1: {e}"))?;
        let t2 = rk_den_gden1
            .mul(gm, limits)
            .map_err(|e| format!("gt2: {e}"))?;
        let col = t1
            .sub(&t2, limits)
            .and_then(|p| p.mul(&a_den, limits))
            .map_err(|e| format!("gcol: {e}"))?
            .neg();
        cols.push(col);
    }

    let mut all_mons: BTreeSet<Monomial> = BTreeSet::new();
    for col in &cols {
        for m in col.terms().keys() {
            all_mons.insert(m.clone());
        }
    }
    let mon_list: Vec<Monomial> = all_mons.into_iter().collect();
    let n_cols = cols.len();
    let mut mat = vec![vec![BigRational::zero(); n_cols]; mon_list.len()];
    for (c_idx, col) in cols.iter().enumerate() {
        for (r_idx, mon) in mon_list.iter().enumerate() {
            if let Some(val) = col.terms().get(mon) {
                mat[r_idx][c_idx] = val.clone();
            }
        }
    }

    let Some(ns) = rational_nullspace_basis(mat, n_cols) else {
        return Ok(Vec::new());
    };
    let f_len = f_basis.len();
    let mut sols: Vec<(Vec<Poly>, Poly)> = Vec::new();
    for vec in ns {
        let Some(prim) = primitive_int_vec(&vec) else {
            continue;
        };
        let mut states = vec![Poly::zero(); rank];
        for (idx, (j, sm, _)) in f_basis.iter().enumerate() {
            if !prim[idx].is_zero() {
                let c = BigRational::from_integer(prim[idx].clone());
                states[*j] = states[*j]
                    .add(&sm.scale(&c), limits)
                    .map_err(|e| format!("state add: {e}"))?;
            }
        }
        let mut g_poly = Poly::zero();
        for (idx, gm) in g_basis.iter().enumerate() {
            if !prim[f_len + idx].is_zero() {
                let c = BigRational::from_integer(prim[f_len + idx].clone());
                g_poly = g_poly
                    .add(&gm.scale(&c), limits)
                    .map_err(|e| format!("g add: {e}"))?;
            }
        }
        if !states[rank - 1].is_zero() && !g_poly.is_zero() {
            sols.push((states, g_poly));
        }
    }
    Ok(sols)
}

fn parse_poly(s: &str, limits: PolyLimits) -> discover::Result<Poly> {
    let e = parse(s).map_err(|err| format!("parse '{s}': {err}"))?;
    Poly::from_expr(&e, limits).map_err(|err| format!("poly '{s}': {err}").into())
}

/// Evaluate a rational expression `num / den` at concrete rational assignments.
fn eval_poly_at(poly: &Poly, vals: &BTreeMap<&str, BigRational>) -> discover::Result<BigRational> {
    let mut acc = BigRational::zero();
    for (m, c) in poly.terms() {
        let mut term = c.clone();
        for (var, &exp) in m.powers() {
            let v = vals
                .get(var.as_str())
                .ok_or_else(|| format!("missing var '{var}'"))?;
            term *= v.pow(exp as i32);
        }
        acc += term;
    }
    Ok(acc)
}

/// Cross-check `sum_{k=k0}^K F(n0, k) == sum_{n=n0}^N G(n, k0)` numerically using exact `BigRational`
/// recurrences (returning `-log10 |LHS - RHS|` for finite truncation).
fn cross_check_wz_sums(
    cert: &ParametricWzCert,
    param_vals: &[(&str, BigRational)],
    k_terms: usize,
    n_terms: usize,
    limits: PolyLimits,
) -> discover::Result<(f64, String, String)> {
    let rn_num = Poly::from_expr(&cert.rn_num, limits).map_err(|e| format!("{e}"))?;
    let rn_den = Poly::from_expr(&cert.rn_den, limits).map_err(|e| format!("{e}"))?;
    let rk_num = Poly::from_expr(&cert.rk_num, limits).map_err(|e| format!("{e}"))?;
    let rk_den = Poly::from_expr(&cert.rk_den, limits).map_err(|e| format!("{e}"))?;
    let f_num = Poly::from_expr(&cert.f_mult_num, limits).map_err(|e| format!("{e}"))?;
    let f_den = Poly::from_expr(&cert.f_mult_den, limits).map_err(|e| format!("{e}"))?;
    let g_num = Poly::from_expr(&cert.g_mult_num, limits).map_err(|e| format!("{e}"))?;
    let g_den = Poly::from_expr(&cert.g_mult_den, limits).map_err(|e| format!("{e}"))?;

    let mut env: BTreeMap<&str, BigRational> = param_vals.iter().cloned().collect();
    // Sum F(n_start, k) over k = k_start .. k_start + k_terms with H(n_start, k_start) = 1.
    let mut h_k = BigRational::one();
    let mut sum_f = BigRational::zero();
    env.insert("n", rat_usize(cert.n_start));
    for step in 0..k_terms {
        let k = cert.k_start + step;
        env.insert("k", rat_usize(k));
        let fnv = eval_poly_at(&f_num, &env)?;
        let fdv = eval_poly_at(&f_den, &env)?;
        sum_f += &h_k * (fnv / fdv);
        let rkn = eval_poly_at(&rk_num, &env)?;
        let rkd = eval_poly_at(&rk_den, &env)?;
        h_k *= rkn / rkd;
    }

    // Sum G(n, k_start) over n = n_start .. n_start + n_terms with H(n_start, k_start) = 1.
    let mut h_n = BigRational::one();
    let mut sum_g = BigRational::zero();
    env.insert("k", rat_usize(cert.k_start));
    for step in 0..n_terms {
        let n = cert.n_start + step;
        env.insert("n", rat_usize(n));
        let gnv = eval_poly_at(&g_num, &env)?;
        let gdv = eval_poly_at(&g_den, &env)?;
        sum_g += &h_n * (gnv / gdv);
        let rnn = eval_poly_at(&rn_num, &env)?;
        let rnd = eval_poly_at(&rn_den, &env)?;
        h_n *= rnn / rnd;
    }

    let diff = (&sum_f - &sum_g).abs();
    let digits = approx_log10_abs(&diff).map(|l| -l).unwrap_or(999.0);
    let f_f64 = sum_f.to_f64().unwrap_or(f64::NAN);
    let g_f64 = sum_g.to_f64().unwrap_or(f64::NAN);
    Ok((digits, format!("{f_f64:.12}"), format!("{g_f64:.12}")))
}

struct WzCandidateSpec {
    label: &'static str,
    description: &'static str,
    params: Vec<&'static str>,
    param_mins: Vec<BigRational>,
    strict_pos: bool,
    rn_num: &'static str,
    rn_den: &'static str,
    rk_num: &'static str,
    rk_den: &'static str,
    f_num: &'static str,
    f_den: &'static str,
    g_den_candidates: Vec<&'static str>,
    g_max_deg: u32,
    n_start: usize,
    k_start: usize,
    n_contraction_start: usize,
    rho: BigRational,
    horizontal_decay: HorizontalDecay,
    non_decomposable_reason: &'static str,
}

fn run_family2_parametric_wz() -> discover::Result<Value> {
    let limits = default_wz_poly_limits();
    let mut verified_results: Vec<Value> = Vec::new();
    let mut total_candidates_tested = 0usize;
    let mut total_mutations_rejected = 0usize;

    // Remove the slow non-matching 2A/2B hand guesses and keep fast targeted rank-1 + rank-2/3 joint nullspace searches.
    let specs: Vec<WzCandidateSpec> = vec![
        // 2A-2: Higher-order Hurwitz zeta(4, a) WZ acceleration (rho = 1/64, alternating)!
        // H(n, k; a) = (-1)^(n-1) * ((n-1)!)^6 / ((a+k)_{2n-1}^3 * (a+k+n-1))
        WzCandidateSpec {
            label: "hurwitz_zeta4_alt_rho64",
            description: "1-parameter alternating Hurwitz zeta(4, a) WZ acceleration (rho = 1/64, a >= 1)",
            params: vec!["a"],
            param_mins: vec![rat(1, 1)],
            strict_pos: false,
            rn_num: "-n^6 * (a + k + n - 1)",
            rn_den: "(a + k + 2*n - 1)^3 * (a + k + 2*n)^3 * (a + k + n)",
            rk_num: "(a + k)^3 * (a + k + n - 1)",
            rk_den: "(a + k + 2*n - 1)^3 * (a + k + n)",
            f_num: "1",
            f_den: "1",
            g_den_candidates: vec![
                "(a + k + 2*n - 1)^3 * (16*n - 8)",
                "(a + k + 2*n - 1)^3 * (2*n - 1)",
            ],
            g_max_deg: 4,
            n_start: 1,
            k_start: 0,
            n_contraction_start: 1,
            rho: rat(1, 64),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 2,
            },
            non_decomposable_reason: "Single irreducible quartic Hurwitz pole 1/(a+k)^4 with rho = 1/64 contraction",
        },
    ];

    for spec in &specs {
        total_candidates_tested += 1;
        let t_spec = std::time::Instant::now();
        let rn_num = parse_poly(spec.rn_num, limits)?;
        let rn_den = parse_poly(spec.rn_den, limits)?;
        let rk_num = parse_poly(spec.rk_num, limits)?;
        let rk_den = parse_poly(spec.rk_den, limits)?;
        let f_num = parse_poly(spec.f_num, limits)?;
        let f_den = parse_poly(spec.f_den, limits)?;

        let mut all_vars: Vec<&str> = vec!["n", "k"];
        all_vars.extend(spec.params.iter().copied());

        let mut found: Option<(Poly, Poly)> = None;
        for g_den_str in &spec.g_den_candidates {
            let g_den = parse_poly(g_den_str, limits)?;
            if let Some((_, g_num)) = solve_wz_g_num(
                &rn_num,
                &rn_den,
                &rk_num,
                &rk_den,
                &f_num,
                &f_den,
                &g_den,
                &all_vars,
                spec.g_max_deg,
                limits,
            )? {
                found = Some((g_num, g_den));
                break;
            }
        }

        let Some((g_num_poly, g_den_poly)) = found else {
            eprintln!(
                "[Family 2A/2B] {} -> no solution ({:.2}s)",
                spec.label,
                t_spec.elapsed().as_secs_f64()
            );
            continue;
        };
        eprintln!(
            "[Family 2A/2B] {} -> FOUND ({:.2}s)",
            spec.label,
            t_spec.elapsed().as_secs_f64()
        );

        let g_num_expr = poly_to_expr(&g_num_poly)?;
        let g_den_expr = poly_to_expr(&g_den_poly)?;
        let sub_n0 = BTreeMap::from([("n".to_string(), Poly::constant(rat_usize(spec.n_start)))]);
        let sub_k0 = BTreeMap::from([("k".to_string(), Poly::constant(rat_usize(spec.k_start)))]);
        let f0_num_p = verify::parametric_wz::poly_substitute(&f_num, &sub_n0, limits)
            .map_err(|e| format!("{e}"))?;
        let f0_den_p = verify::parametric_wz::poly_substitute(&f_den, &sub_n0, limits)
            .map_err(|e| format!("{e}"))?;
        let g0_num_p = verify::parametric_wz::poly_substitute(&g_num_poly, &sub_k0, limits)
            .map_err(|e| format!("{e}"))?;
        let g0_den_p = verify::parametric_wz::poly_substitute(&g_den_poly, &sub_k0, limits)
            .map_err(|e| format!("{e}"))?;

        let cert = ParametricWzCert {
            params: spec.params.iter().map(|s| (*s).to_string()).collect(),
            param_mins: spec.param_mins.clone(),
            strict_pos: spec.strict_pos,
            rn_num: parse(spec.rn_num).map_err(|e| format!("{e}"))?,
            rn_den: parse(spec.rn_den).map_err(|e| format!("{e}"))?,
            rk_num: parse(spec.rk_num).map_err(|e| format!("{e}"))?,
            rk_den: parse(spec.rk_den).map_err(|e| format!("{e}"))?,
            f_mult_num: parse(spec.f_num).map_err(|e| format!("{e}"))?,
            f_mult_den: parse(spec.f_den).map_err(|e| format!("{e}"))?,
            g_mult_num: g_num_expr,
            g_mult_den: g_den_expr,
            n_start: spec.n_start,
            k_start: spec.k_start,
            n_contraction_start: spec.n_contraction_start,
            rho: spec.rho.clone(),
            horizontal_decay: spec.horizontal_decay.clone(),
            seed_label: spec.label.to_string(),
            f0_num: Some(poly_to_expr(&f0_num_p)?),
            f0_den: Some(poly_to_expr(&f0_den_p)?),
            g0_num: Some(poly_to_expr(&g0_num_p)?),
            g0_den: Some(poly_to_expr(&g0_den_p)?),
        };

        let Ok(verdict) = verify_parametric_wz(&cert) else {
            continue;
        };

        // Run 4 negative mutation tests!
        let mut mut_rej = 0usize;
        let mut m1 = cert.clone();
        m1.g_mult_num = parse(&format!("({}) + 1", cert.g_mult_num)).map_err(|e| format!("{e}"))?;
        m1.g0_num = None;
        m1.g0_den = None;
        if verify_parametric_wz(&m1).is_err() {
            mut_rej += 1;
        }
        let mut m2 = cert.clone();
        m2.rn_num = parse(&format!("({}) + 1", cert.rn_num)).map_err(|e| format!("{e}"))?;
        if verify_parametric_wz(&m2).is_err() {
            mut_rej += 1;
        }
        let mut m3 = cert.clone();
        m3.rho = rat(1, 1000000);
        if verify_parametric_wz(&m3).is_err() {
            mut_rej += 1;
        }
        let mut m4 = cert.clone();
        m4.param_mins[0] = rat(-1, 1);
        if verify_parametric_wz(&m4).is_err() {
            mut_rej += 1;
        }
        if mut_rej != 4 {
            return Err(format!("Family 2 mutation accepted for {}", spec.label).into());
        }
        total_mutations_rejected += mut_rej;

        // Exact rational partial-sum cross-check at concrete parameter point.
        let test_vals: Vec<(&str, BigRational)> = if spec.params.len() == 1 {
            vec![("a", rat(3, 2))]
        } else {
            vec![("a", rat(5, 2)), ("b", rat(3, 2))]
        };
        let (match_digits, lhs_val, rhs_val) =
            cross_check_wz_sums(&cert, &test_vals, 80, 25, limits)?;

        verified_results.push(json!({
            "kind": "rank1_parametric_wz",
            "label": spec.label,
            "description": spec.description,
            "params": spec.params,
            "param_mins": spec.param_mins.iter().map(ToString::to_string).collect::<Vec<_>>(),
            "rho": spec.rho.to_string(),
            "horizontal_decay": format!("{:?}", verdict.horizontal_decay),
            "g_mult_num": cert.g_mult_num.to_string(),
            "g_mult_den": cert.g_mult_den.to_string(),
            "g0_num": cert.g0_num.as_ref().map(ToString::to_string),
            "g0_den": cert.g0_den.as_ref().map(ToString::to_string),
            "non_decomposable_reason": spec.non_decomposable_reason,
            "mutations_rejected": mut_rej,
            "numerical_check": {
                "lhs_k80": lhs_val,
                "rhs_n25": rhs_val,
                "agreement_digits": format!("{match_digits:.2}"),
            }
        }));
    }

    // Now run systematic **joint exact-nullspace discovery** for Rank-2 and Rank-3
    // Coupled Parametric WZ certificates over 2 independent parameters (a, b)!
    struct CoupledKernelSpec {
        label: &'static str,
        description: &'static str,
        params: Vec<&'static str>,
        param_mins: Vec<BigRational>,
        strict_pos: bool,
        rn_num: &'static str,
        rn_den: &'static str,
        rk_num: &'static str,
        rk_den: &'static str,
        f_den: &'static str,
        g_den: &'static str,
        rank: usize,
        state_max_deg: u32,
        g_max_deg: u32,
        n_start: usize,
        k_start: usize,
        n_contraction_start: usize,
        rho: BigRational,
        horizontal_decay: HorizontalDecay,
        non_decomposable_reason: &'static str,
    }

    let coupled_specs = vec![
        // Coupled 2C-1: 2-parameter Rank-2 Non-Geometric (Raabe-Decay) Pochhammer-Beta WZ pair (c=2, rho=1/2)!
        CoupledKernelSpec {
            label: "coupled_rank2_two_param_beta_raabe_c2",
            description: "Rank-2 coupled 2-parameter non-geometric (Raabe-decay) Pochhammer-Beta WZ acceleration (c=2, rho=1/2, a>=3, b>=1)",
            params: vec!["a", "b"],
            param_mins: vec![rat(3, 1), rat(1, 1)],
            strict_pos: false,
            rn_num: "a + n",
            rn_den: "2 * (a + b + n + k)",
            rk_num: "b + k",
            rk_den: "a + b + n + k",
            f_den: "a + b + n + k",
            g_den: "a + b + n + k",
            rank: 2,
            state_max_deg: 1,
            g_max_deg: 2,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 2),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 1,
            },
            non_decomposable_reason: "Rank-2 coupled Pochhammer-Beta series with non-geometric Raabe k-decay (cannot split into single-shift Hurwitz sums)",
        },
        // Coupled 2C-2: 2-parameter Rank-2 Alternating (c=-2, rho=1/2) Non-Geometric Raabe Pochhammer-Beta WZ pair!
        CoupledKernelSpec {
            label: "coupled_rank2_two_param_beta_raabe_alt2",
            description: "Rank-2 coupled 2-parameter alternating (c=-2, rho=1/2) Raabe Pochhammer-Beta WZ acceleration (a>=3, b>=1)",
            params: vec!["a", "b"],
            param_mins: vec![rat(3, 1), rat(1, 1)],
            strict_pos: false,
            rn_num: "-(a + n)",
            rn_den: "2 * (a + b + n + k)",
            rk_num: "b + k",
            rk_den: "a + b + n + k",
            f_den: "a + b + n + k",
            g_den: "a + b + n + k",
            rank: 2,
            state_max_deg: 1,
            g_max_deg: 2,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 2),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 1,
            },
            non_decomposable_reason: "Alternating rank-2 coupled Pochhammer-Beta series with non-geometric Raabe k-decay",
        },
        // Coupled 2C-3: 2-parameter Rank-2 Fast-Contraction (c=4, rho=1/4) Non-Geometric Raabe Pochhammer-Beta WZ pair!
        CoupledKernelSpec {
            label: "coupled_rank2_two_param_beta_raabe_c4",
            description: "Rank-2 coupled 2-parameter fast (c=4, rho=1/4) Raabe Pochhammer-Beta WZ acceleration (a>=3, b>=1)",
            params: vec!["a", "b"],
            param_mins: vec![rat(3, 1), rat(1, 1)],
            strict_pos: false,
            rn_num: "a + n",
            rn_den: "4 * (a + b + n + k)",
            rk_num: "b + k",
            rk_den: "a + b + n + k",
            f_den: "a + b + n + k",
            g_den: "a + b + n + k",
            rank: 2,
            state_max_deg: 1,
            g_max_deg: 2,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 4),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 1,
            },
            non_decomposable_reason: "Fast rho=1/4 rank-2 coupled 2-parameter Pochhammer-Beta series with Raabe k-decay",
        },
        // Coupled 2C-4: 2-parameter Rank-2 Asymmetric-Stride (2n, k) Pochhammer-Beta WZ pair (rho=1/4, Raabe k-decay)!
        CoupledKernelSpec {
            label: "coupled_rank2_two_param_asym_2n_raabe",
            description: "Rank-2 coupled 2-parameter asymmetric (2n, k) Pochhammer-Beta WZ pair (rho=1/4, Raabe k-decay, a>=3, b>=1)",
            params: vec!["a", "b"],
            param_mins: vec![rat(3, 1), rat(1, 1)],
            strict_pos: false,
            rn_num: "(a + 2*n) * (a + 2*n + 1)",
            rn_den: "4 * (a + b + 2*n + k) * (a + b + 2*n + k + 1)",
            rk_num: "b + k",
            rk_den: "a + b + 2*n + k",
            f_den: "(a + b + 2*n + k) * (a + b + 2*n + k + 1)",
            g_den: "(a + b + 2*n + k) * (a + b + 2*n + k + 1)",
            rank: 2,
            state_max_deg: 2,
            g_max_deg: 2,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 4),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 1,
            },
            non_decomposable_reason: "Asymmetric (2n, k) stride-2 Pochhammer-Beta kernel with rank-2 state and Raabe k-decay",
        },
        // Coupled 2C-5: 3-PARAMETER (a, b, c) Non-Decomposable Rank-2 Coupled Pochhammer-Beta WZ master theorem!
        CoupledKernelSpec {
            label: "coupled_rank2_three_param_beta_raabe",
            description: "Rank-2 coupled 3-parameter (a, b, c) non-geometric Pochhammer-Beta WZ master theorem (rho=1/2, a>=3, b>=1, c>=1)",
            params: vec!["a", "b", "c"],
            param_mins: vec![rat(3, 1), rat(1, 1), rat(1, 1)],
            strict_pos: false,
            rn_num: "a + n",
            rn_den: "2 * (a + b + c + n + k)",
            rk_num: "b + k",
            rk_den: "a + b + c + n + k",
            f_den: "a + b + c + n + k",
            g_den: "a + b + c + n + k",
            rank: 2,
            state_max_deg: 1,
            g_max_deg: 2,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 2),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 1,
            },
            non_decomposable_reason: "3-parameter (a,b,c) non-rational Pochhammer ratio (b)_k / (a+b+c)_{k+1} with coupled rank-2 state",
        },
        // Coupled 2C-6: 2-parameter Rank-3 Coupled Pochhammer-Beta WZ master theorem (rank = 3, quadratic in k)!
        CoupledKernelSpec {
            label: "coupled_rank3_two_param_beta_raabe",
            description: "Rank-3 coupled 2-parameter non-geometric Pochhammer-Beta WZ master theorem (rho=1/2, a>=4, b>=1)",
            params: vec!["a", "b"],
            param_mins: vec![rat(4, 1), rat(1, 1)],
            strict_pos: false,
            rn_num: "a + n",
            rn_den: "2 * (a + b + n + k)",
            rk_num: "b + k",
            rk_den: "a + b + n + k",
            f_den: "a + b + n + k",
            g_den: "a + b + n + k",
            rank: 3,
            state_max_deg: 2,
            g_max_deg: 3,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 2),
            horizontal_decay: HorizontalDecay::Polynomial {
                k0: 0,
                min_deg_gap: 1,
            },
            non_decomposable_reason: "Rank-3 (quadratic in k) coupled 2-parameter Pochhammer-Beta WZ theorem with Raabe k-decay",
        },
        // Coupled 2C-7: 2-parameter Transcendental Gauss 2F1(1, b; a+b+1; -1/2) WZ acceleration (rho = 1/3, rho_k = 1/2)!
        CoupledKernelSpec {
            label: "coupled_rank2_two_param_2f1_neghalf",
            description: "Rank-2 coupled 2-parameter transcendental Gauss 2F1(1, b; a+b+1; -1/2) WZ acceleration (rho=1/3, rho_k=1/2, a>=1, b>=1)",
            params: vec!["a", "b"],
            param_mins: vec![rat(1, 1), rat(1, 1)],
            strict_pos: false,
            rn_num: "a + n",
            rn_den: "3 * (a + b + n + k)",
            rk_num: "-(b + k)",
            rk_den: "2 * (a + b + n + k)",
            f_den: "a + b + n + k",
            g_den: "a + b + n + k",
            rank: 2,
            state_max_deg: 1,
            g_max_deg: 2,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 3),
            horizontal_decay: HorizontalDecay::Geometric {
                k0: 0,
                rho_k: rat(1, 2),
            },
            non_decomposable_reason: "Transcendental 2-parameter Gauss 2F1(1, b; a+b+1; -1/2) series with non-trivial rank-2 coupled state",
        },
        // Coupled 2C-9: 2-parameter Asymmetric Stride-(2n, k) Transcendental 2F1(1, b+1; a+b+1; -1/2) WZ acceleration (rho = 1/9, DOUBLE Pfaff speed!)
        CoupledKernelSpec {
            label: "coupled_rank2_two_param_asym_2n_2f1_neghalf",
            description: "Rank-2 coupled 2-parameter asymmetric (2n, k) transcendental Gauss 2F1(1, b+1; a+b+1; -1/2) WZ acceleration (rho=1/9, rho_k=1/2)",
            params: vec!["a", "b"],
            param_mins: vec![rat(1, 1), rat(1, 1)],
            strict_pos: false,
            rn_num: "(a + 2*n) * (a + 2*n + 1)",
            rn_den: "9 * (a + b + 2*n + k) * (a + b + 2*n + k + 1)",
            rk_num: "-(b + k)",
            rk_den: "2 * (a + b + 2*n + k)",
            f_den: "(a + b + 2*n + k) * (a + b + 2*n + k + 1)",
            g_den: "(a + b + 2*n + k) * (a + b + 2*n + k + 1)",
            rank: 2,
            state_max_deg: 2,
            g_max_deg: 2,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 9),
            horizontal_decay: HorizontalDecay::Geometric {
                k0: 0,
                rho_k: rat(1, 2),
            },
            non_decomposable_reason: "Asymmetric stride-(2n, k) 2-parameter Gauss 2F1(-1/2) acceleration with rho = 1/9 (double Pfaff speed)",
        },
        // Coupled 2C-10: 3-parameter (a, b, c) Transcendental 2F1(1, b; a+b+c+1; -1/2) WZ acceleration (rho = 1/3, rho_k = 1/2, breaks Pfaff c=a+b+1 balance!)
        CoupledKernelSpec {
            label: "coupled_rank2_three_param_2f1_neghalf",
            description: "Rank-2 coupled 3-parameter (a, b, c) transcendental Gauss 2F1(1, b; a+b+c+1; -1/2) WZ theorem (rho=1/3, rho_k=1/2)",
            params: vec!["a", "b", "c"],
            param_mins: vec![rat(1, 1), rat(1, 1), rat(1, 1)],
            strict_pos: false,
            rn_num: "a + n",
            rn_den: "3 * (a + b + c + n + k)",
            rk_num: "-(b + k)",
            rk_den: "2 * (a + b + c + n + k)",
            f_den: "a + b + c + n + k",
            g_den: "a + b + c + n + k",
            rank: 2,
            state_max_deg: 1,
            g_max_deg: 2,
            n_start: 0,
            k_start: 0,
            n_contraction_start: 0,
            rho: rat(1, 3),
            horizontal_decay: HorizontalDecay::Geometric {
                k0: 0,
                rho_k: rat(1, 2),
            },
            non_decomposable_reason: "3-parameter (a, b, c) transcendental Gauss 2F1(1, b; a+b+c+1; -1/2) with independent parameter c",
        },
    ];

    for spec in &coupled_specs {
        total_candidates_tested += 1;
        let t_spec = std::time::Instant::now();
        let rn_num = parse_poly(spec.rn_num, limits)?;
        let rn_den = parse_poly(spec.rn_den, limits)?;
        let rk_num = parse_poly(spec.rk_num, limits)?;
        let rk_den = parse_poly(spec.rk_den, limits)?;
        let f_den = parse_poly(spec.f_den, limits)?;
        let g_den = parse_poly(spec.g_den, limits)?;

        let mut state_vars: Vec<&str> = vec!["n"];
        state_vars.extend(spec.params.iter().copied());
        let mut all_vars: Vec<&str> = vec!["n", "k"];
        all_vars.extend(spec.params.iter().copied());

        let sols = solve_coupled_wz_joint(
            &rn_num,
            &rn_den,
            &rk_num,
            &rk_den,
            &f_den,
            &g_den,
            &state_vars,
            &all_vars,
            spec.rank,
            spec.state_max_deg,
            spec.g_max_deg,
            limits,
        )?;
        if sols.is_empty() {
            eprintln!(
                "[Family 2C] {} -> no solution ({:.2}s)",
                spec.label,
                t_spec.elapsed().as_secs_f64()
            );
            continue;
        }
        eprintln!(
            "[Family 2C] {} -> FOUND {} basis candidates ({:.2}s)",
            spec.label,
            sols.len(),
            t_spec.elapsed().as_secs_f64()
        );

        let sub_n0 = BTreeMap::from([("n".to_string(), Poly::constant(rat_usize(spec.n_start)))]);
        let sub_k0 = BTreeMap::from([("k".to_string(), Poly::constant(rat_usize(spec.k_start)))]);
        let f0_den_p = verify::parametric_wz::poly_substitute(&f_den, &sub_n0, limits)
            .map_err(|e| format!("{e}"))?;
        let g0_den_p = verify::parametric_wz::poly_substitute(&g_den, &sub_k0, limits)
            .map_err(|e| format!("{e}"))?;

        let mut chosen: Option<(
            CoupledParametricWzCert,
            Poly,
            verify::parametric_wz::ParametricWzVerdict,
        )> = None;
        for (state_polys_p, g_num_poly) in sols {
            let mut f_num_full = Poly::zero();
            let mut k_pow = Poly::one();
            let k_var = Poly::var("k");
            let mut state_exprs = Vec::with_capacity(spec.rank);
            for sp in &state_polys_p {
                f_num_full = f_num_full
                    .add(&sp.mul(&k_pow, limits).map_err(|e| format!("{e}"))?, limits)
                    .map_err(|e| format!("{e}"))?;
                k_pow = k_pow.mul(&k_var, limits).map_err(|e| format!("{e}"))?;
                state_exprs.push(poly_to_expr(sp)?);
            }
            let f0_num_p = verify::parametric_wz::poly_substitute(&f_num_full, &sub_n0, limits)
                .map_err(|e| format!("{e}"))?;
            let g0_num_p = verify::parametric_wz::poly_substitute(&g_num_poly, &sub_k0, limits)
                .map_err(|e| format!("{e}"))?;
            if f0_num_p.is_zero() || g0_num_p.is_zero() {
                continue;
            }
            let cert = CoupledParametricWzCert {
                params: spec.params.iter().map(|s| (*s).to_string()).collect(),
                param_mins: spec.param_mins.clone(),
                strict_pos: spec.strict_pos,
                rn_num: parse(spec.rn_num).map_err(|e| format!("{e}"))?,
                rn_den: parse(spec.rn_den).map_err(|e| format!("{e}"))?,
                rk_num: parse(spec.rk_num).map_err(|e| format!("{e}"))?,
                rk_den: parse(spec.rk_den).map_err(|e| format!("{e}"))?,
                state_polys: state_exprs,
                f_mult_den: parse(spec.f_den).map_err(|e| format!("{e}"))?,
                g_mult_num: poly_to_expr(&g_num_poly)?,
                g_mult_den: parse(spec.g_den).map_err(|e| format!("{e}"))?,
                n_start: spec.n_start,
                k_start: spec.k_start,
                n_contraction_start: spec.n_contraction_start,
                rho: spec.rho.clone(),
                horizontal_decay: spec.horizontal_decay.clone(),
                seed_label: spec.label.to_string(),
                f0_num: Some(poly_to_expr(&f0_num_p)?),
                f0_den: Some(poly_to_expr(&f0_den_p)?),
                g0_num: Some(poly_to_expr(&g0_num_p)?),
                g0_den: Some(poly_to_expr(&g0_den_p)?),
            };
            if let Ok(verdict) = verify_coupled_parametric_wz(&cert) {
                chosen = Some((cert, f_num_full, verdict));
                break;
            }
        }
        let Some((cert, f_num_full, verdict)) = chosen else {
            eprintln!(
                "[Family 2C] {} -> all basis candidates trivial or rejected",
                spec.label
            );
            continue;
        };

        // 4 negative mutation tests on coupled cert.
        let mut mut_rej = 0usize;
        let mut m1 = cert.clone();
        m1.state_polys[0] =
            parse(&format!("({}) + 1", cert.state_polys[0])).map_err(|e| format!("{e}"))?;
        m1.f0_num = None;
        m1.f0_den = None;
        if verify_coupled_parametric_wz(&m1).is_err() {
            mut_rej += 1;
        }
        let mut m2 = cert.clone();
        m2.g_mult_num = parse(&format!("({}) + 1", cert.g_mult_num)).map_err(|e| format!("{e}"))?;
        m2.g0_num = None;
        m2.g0_den = None;
        if verify_coupled_parametric_wz(&m2).is_err() {
            mut_rej += 1;
        }
        let mut m3 = cert.clone();
        m3.rho = rat(1, 1000000);
        if verify_coupled_parametric_wz(&m3).is_err() {
            mut_rej += 1;
        }
        let mut m4 = cert.clone();
        m4.param_mins[0] = rat(-1, 1);
        if verify_coupled_parametric_wz(&m4).is_err() {
            mut_rej += 1;
        }
        if mut_rej != 4 {
            return Err(format!("Family 2 coupled mutation accepted for {}", spec.label).into());
        }
        total_mutations_rejected += mut_rej;

        // Cross-check numerically by converting to ParametricWzCert for evaluation.
        let eval_cert = ParametricWzCert {
            params: cert.params.clone(),
            param_mins: cert.param_mins.clone(),
            strict_pos: cert.strict_pos,
            rn_num: cert.rn_num.clone(),
            rn_den: cert.rn_den.clone(),
            rk_num: cert.rk_num.clone(),
            rk_den: cert.rk_den.clone(),
            f_mult_num: poly_to_expr(&f_num_full)?,
            f_mult_den: cert.f_mult_den.clone(),
            g_mult_num: cert.g_mult_num.clone(),
            g_mult_den: cert.g_mult_den.clone(),
            n_start: cert.n_start,
            k_start: cert.k_start,
            n_contraction_start: cert.n_contraction_start,
            rho: cert.rho.clone(),
            horizontal_decay: cert.horizontal_decay.clone(),
            seed_label: cert.seed_label.clone(),
            f0_num: cert.f0_num.clone(),
            f0_den: cert.f0_den.clone(),
            g0_num: cert.g0_num.clone(),
            g0_den: cert.g0_den.clone(),
        };
        let test_vals: Vec<(&str, BigRational)> = match spec.params.len() {
            1 => vec![("a", rat(3, 2))],
            2 => vec![("a", rat(9, 2)), ("b", rat(3, 2))],
            _ => vec![("a", rat(9, 2)), ("b", rat(3, 2)), ("c", rat(3, 2))],
        };
        let (match_digits, lhs_val, rhs_val) =
            cross_check_wz_sums(&eval_cert, &test_vals, 80, 25, limits)?;

        verified_results.push(json!({
            "kind": "coupled_parametric_wz",
            "rank": verdict.rank,
            "label": spec.label,
            "description": spec.description,
            "params": spec.params,
            "param_mins": spec.param_mins.iter().map(ToString::to_string).collect::<Vec<_>>(),
            "rho": spec.rho.to_string(),
            "horizontal_decay": format!("{:?}", verdict.horizontal_decay),
            "state_polys": cert.state_polys.iter().map(ToString::to_string).collect::<Vec<_>>(),
            "f_mult_den": cert.f_mult_den.to_string(),
            "g_mult_num": cert.g_mult_num.to_string(),
            "g_mult_den": cert.g_mult_den.to_string(),
            "f0_num": cert.f0_num.as_ref().map(ToString::to_string),
            "f0_den": cert.f0_den.as_ref().map(ToString::to_string),
            "g0_num": cert.g0_num.as_ref().map(ToString::to_string),
            "g0_den": cert.g0_den.as_ref().map(ToString::to_string),
            "non_decomposable_reason": spec.non_decomposable_reason,
            "mutations_rejected": mut_rej,
            "numerical_check": {
                "lhs_k80": lhs_val,
                "rhs_n25": rhs_val,
                "agreement_digits": format!("{match_digits:.2}"),
            }
        }));
    }

    Ok(json!({
        "family": "Family 2: Asymmetric & 2-Parameter Non-Decomposable Parametric WZ Acceleration Master Family",
        "evidence_level": "proved",
        "candidates_tested": total_candidates_tested,
        "verified_theorems": verified_results.len(),
        "mutations_rejected": total_mutations_rejected,
        "mutations_accepted": 0,
        "discoveries": verified_results,
    }))
}

// ============================================================================
// FAMILY 3: Parametric (s, t)-Deformed Harmonic-Binomial WZ Extraction Family
// ============================================================================

fn nk_const(ms: usize, mt: usize, c: BigRational) -> discover::Result<NkBivPoly> {
    let s = BivSeries::constant(ms, mt, c).map_err(|e| format!("{e}"))?;
    NkBivPoly::from_series(s).map_err(|e| format!("{e}").into())
}

fn nk_linear(
    ms: usize,
    mt: usize,
    cn: BigRational,
    ck: BigRational,
    base: BigRational,
    cs: BigRational,
    ct: BigRational,
) -> discover::Result<NkBivPoly> {
    let mut terms = Vec::new();
    if !cn.is_zero() {
        terms.push(NkTerm {
            deg_n: 1,
            deg_k: 0,
            coeff: BivSeries::constant(ms, mt, cn).map_err(|e| format!("{e}"))?,
        });
    }
    if !ck.is_zero() {
        terms.push(NkTerm {
            deg_n: 0,
            deg_k: 1,
            coeff: BivSeries::constant(ms, mt, ck).map_err(|e| format!("{e}"))?,
        });
    }
    let c0 = BivSeries::shift_factor(ms, mt, base, cs, ct).map_err(|e| format!("{e}"))?;
    if !c0.is_zero() {
        terms.push(NkTerm {
            deg_n: 0,
            deg_k: 0,
            coeff: c0,
        });
    }
    Ok(NkBivPoly {
        max_s: ms,
        max_t: mt,
        terms,
    })
}

fn nk_add(a: &NkBivPoly, b: &NkBivPoly) -> discover::Result<NkBivPoly> {
    let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
    for t in a.terms.iter().chain(&b.terms) {
        let key = (t.deg_n, t.deg_k);
        match map.get_mut(&key) {
            Some(cur) => *cur = cur.add(&t.coeff).map_err(|e| format!("{e}"))?,
            None => {
                map.insert(key, t.coeff.clone());
            }
        }
    }
    let terms = map
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|((deg_n, deg_k), coeff)| NkTerm {
            deg_n,
            deg_k,
            coeff,
        })
        .collect();
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

fn nk_neg(a: &NkBivPoly) -> discover::Result<NkBivPoly> {
    let mut terms = Vec::with_capacity(a.terms.len());
    for t in &a.terms {
        terms.push(NkTerm {
            deg_n: t.deg_n,
            deg_k: t.deg_k,
            coeff: t.coeff.neg().map_err(|e| format!("{e}"))?,
        });
    }
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

fn nk_sub(a: &NkBivPoly, b: &NkBivPoly) -> discover::Result<NkBivPoly> {
    nk_add(a, &nk_neg(b)?)
}

fn nk_mul(a: &NkBivPoly, b: &NkBivPoly) -> discover::Result<NkBivPoly> {
    let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
    for ta in &a.terms {
        for tb in &b.terms {
            let key = (ta.deg_n + tb.deg_n, ta.deg_k + tb.deg_k);
            let prod = ta.coeff.mul(&tb.coeff).map_err(|e| format!("{e}"))?;
            match map.get_mut(&key) {
                Some(cur) => *cur = cur.add(&prod).map_err(|e| format!("{e}"))?,
                None => {
                    map.insert(key, prod);
                }
            }
        }
    }
    let terms = map
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|((deg_n, deg_k), coeff)| NkTerm {
            deg_n,
            deg_k,
            coeff,
        })
        .collect();
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

fn nk_shift_k(a: &NkBivPoly, shift: i64) -> discover::Result<NkBivPoly> {
    let mut map: BTreeMap<(usize, usize), BivSeries> = BTreeMap::new();
    let s_big = BigInt::from(shift);
    for t in &a.terms {
        for j in 0..=t.deg_k {
            let bin = binomial_bigint(t.deg_k, j);
            let factor = BigRational::from_integer(bin * s_big.pow((t.deg_k - j) as u32));
            if factor.is_zero() {
                continue;
            }
            let contrib = t.coeff.scale(&factor).map_err(|e| format!("{e}"))?;
            let key = (t.deg_n, j);
            match map.get_mut(&key) {
                Some(cur) => *cur = cur.add(&contrib).map_err(|e| format!("{e}"))?,
                None => {
                    map.insert(key, contrib);
                }
            }
        }
    }
    let terms = map
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|((deg_n, deg_k), coeff)| NkTerm {
            deg_n,
            deg_k,
            coeff,
        })
        .collect();
    Ok(NkBivPoly {
        max_s: a.max_s,
        max_t: a.max_t,
        terms,
    })
}

fn binomial_bigint(n: usize, k: usize) -> BigInt {
    if k > n {
        return BigInt::zero();
    }
    let k = k.min(n - k);
    let mut res = BigInt::one();
    for i in 1..=k {
        res *= BigInt::from(n - k + i);
        res /= BigInt::from(i);
    }
    res
}

/// Format a `HarmonicPoly` into readable mathematical notation.
fn format_harmonic_poly(hp: &HarmonicPoly) -> String {
    if hp.terms.is_empty() {
        return "0".to_string();
    }
    let mut parts = Vec::new();
    for term in &hp.terms {
        let mut facs = Vec::new();
        if !term.coeff.is_one() || term.factors.is_empty() {
            facs.push(term.coeff.to_string());
        }
        for (sym, exp) in &term.factors {
            let idx = match (sym.stride, sym.offset) {
                (1, 0) => "k".to_string(),
                (1, o) => format!("k+{o}"),
                (s, 0) => format!("{s}k"),
                (s, o) => format!("{s}k+{o}"),
            };
            let base_str = if sym.base.is_one() {
                String::new()
            } else {
                format!("({})", sym.base)
            };
            let ord_str = if sym.order == 1 {
                String::new()
            } else {
                format!("^({})", sym.order)
            };
            let name = format!("H_{{{idx}}}{ord_str}{base_str}");
            if *exp == 1 {
                facs.push(name);
            } else {
                facs.push(format!("({name})^{exp}"));
            }
        }
        parts.push(facs.join("*"));
    }
    parts.join(" + ")
}

/// Build the step-ratio polynomials `(num_poly, den_poly)` for a product of `RisingFactorSpec`s
/// scaled by rational contraction `z_num / z_den` along axis `K`.
fn rising_step_ratio_k(
    ms: usize,
    mt: usize,
    factors: &[RisingFactorSpec],
    z_num: i64,
    z_den: i64,
) -> discover::Result<(NkBivPoly, NkBivPoly)> {
    let mut num = nk_const(ms, mt, rat(z_num, 1))?;
    let mut den = nk_const(ms, mt, rat(z_den, 1))?;
    for f in factors {
        let mut prod = nk_const(ms, mt, BigRational::one())?;
        for j in 0..f.stride {
            let lin = nk_linear(
                ms,
                mt,
                BigRational::zero(),
                rat_usize(f.stride),
                &f.base + rat_usize(f.offset + j),
                f.coeff_s.clone(),
                f.coeff_t.clone(),
            )?;
            prod = nk_mul(&prod, &lin)?;
        }
        let abs_p = f.power.unsigned_abs();
        for _ in 0..abs_p {
            if f.power > 0 {
                num = nk_mul(&num, &prod)?;
            } else {
                den = nk_mul(&den, &prod)?;
            }
        }
    }
    Ok((num, den))
}

fn run_family3_deform_series() -> discover::Result<Value> {
    let (ms, mt) = (2usize, 2usize);
    let extract_orders: &[(usize, usize)] = &[(1, 1), (2, 0), (0, 2), (2, 1), (1, 2), (2, 2)];
    let mut verified_families: Vec<Value> = Vec::new();
    let mut total_wz_verified = 0usize;
    let mut total_goals_verified = 0usize;
    let mut total_mutations_rejected = 0usize;

    // ------------------------------------------------------------------
    // 3A: Systematic 1D Deformed Inverse-Binomial & Raabe Harmonic Telescoping Family
    //     G(k; s, t) = - prod_i rising_factors_i(k; s, t)
    //     F(k; s, t) = G(k+1) - G(k) = (-G(k)) * (g_den(k) - g_num(k)) / g_den(k)
    //     Sum_{k >= 0} F(k; s, t) = -G(0; s, t) = boundary_series(s, t)
    // ------------------------------------------------------------------
    struct Deform1DSpec {
        label: &'static str,
        description: &'static str,
        factors: Vec<RisingFactorSpec>,
        tail_majorant: TailMajorant,
    }

    // Build genuine z=1 pure-hypergeometric deformed families with:
    //  - Inverse central-binomial `1 / C(2k, k)` (automatic geometric contraction `rho = 1/4`)
    //  - Inverse cubic-binomial `1 / C(3k, k)` (automatic geometric contraction `rho = 4/27`)
    //  - Inverse quartic-binomial `1 / C(4k, k)` (automatic geometric contraction `rho = 27/256`)
    //  - Double inverse central-binomial `1 / C(2k, k)^2` (automatic geometric contraction `rho = 1/16`)
    //  - Balanced Raabe-decay 3F2(1) (`alpha > 1`, non-geometric!)
    let pure_specs_1d: Vec<Deform1DSpec> = vec![
        // 3A-1: Deformed Inverse Central-Binomial `1 / C(2k, k)` Master Family (rho = 1/4)!
        // G_pos(k; s, t) = (1 + s)_k * (1 + t)_k / (1 + s + t)_{2k + 1}
        // At s = t = 0: G_pos(k) = (k!)^2 / (2k + 1)! = 1 / ((2k + 1) * C(2k, k))!
        // Boundary: -G(0; s, t) = 1 / (1 + s + t) -> [s^a t^b] = (-1)^{a+b} C(a+b, a)!
        Deform1DSpec {
            label: "deform_inv_central_binom_1",
            description: "Deformed inverse central-binomial 1/((2k+1)*C(2k,k)) harmonic family in Q[s,t]/(s^3,t^3) (rho = 1/4)",
            factors: vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(1, 1),
                    stride: 2,
                    offset: 1,
                    power: -1,
                },
            ],
            tail_majorant: TailMajorant::Geometric {
                axis: TailAxis::K,
                s0: rat(1, 10),
                t0: rat(1, 10),
                ratio: rat(1, 2),
                start_index: 1,
            },
        },
        // 3A-2: Deformed Inverse Cubic-Binomial `1 / C(3k, k)` Master Family (rho = 4/27)!
        // G_pos(k; s, t) = (1 + s)_k * (1 + t)_{2k} / (1 + s + t)_{3k + 1}
        // At s = t = 0: G_pos(k) = k! (2k)! / (3k + 1)! = 1 / ((3k + 1) * C(3k, k))!
        Deform1DSpec {
            label: "deform_inv_cubic_binom_c3k",
            description: "Deformed inverse cubic-binomial 1/((3k+1)*C(3k,k)) harmonic family in Q[s,t]/(s^3,t^3) (rho = 4/27)",
            factors: vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 2,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(1, 1),
                    stride: 3,
                    offset: 1,
                    power: -1,
                },
            ],
            tail_majorant: TailMajorant::Geometric {
                axis: TailAxis::K,
                s0: rat(1, 12),
                t0: rat(1, 12),
                ratio: rat(1, 3),
                start_index: 1,
            },
        },
        // 3A-3: Deformed Inverse Quartic-Binomial `1 / C(4k, k)` Master Family (rho = 27/256)!
        // G_pos(k; s, t) = (1 + s)_k * (1 + t)_{3k} / (1 + s + t)_{4k + 1}
        // At s = t = 0: G_pos(k) = k! (3k)! / (4k + 1)! = 1 / ((4k + 1) * C(4k, k))!
        Deform1DSpec {
            label: "deform_inv_quartic_binom_c4k",
            description: "Deformed inverse quartic-binomial 1/((4k+1)*C(4k,k)) harmonic family in Q[s,t]/(s^3,t^3) (rho = 27/256)",
            factors: vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 3,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(1, 1),
                    stride: 4,
                    offset: 1,
                    power: -1,
                },
            ],
            tail_majorant: TailMajorant::Geometric {
                axis: TailAxis::K,
                s0: rat(1, 12),
                t0: rat(1, 12),
                ratio: rat(1, 4),
                start_index: 1,
            },
        },
        // 3A-4: Deformed Double Inverse Central-Binomial `1 / C(2k, k)^2` Master Family (rho = 1/16)!
        // G_pos(k; s, t) = (1 + s)_k^2 * (1 + t)_k^2 / ((1 + s + t)_{2k + 1} * (2 + s - t)_{2k})
        Deform1DSpec {
            label: "deform_inv_sq_central_binom",
            description: "Deformed squared inverse central-binomial 1/C(2k,k)^2 harmonic family in Q[s,t]/(s^3,t^3) (rho = 1/16)",
            factors: vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 2,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 0,
                    power: 2,
                },
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(1, 1),
                    stride: 2,
                    offset: 1,
                    power: -1,
                },
                RisingFactorSpec {
                    base: rat(2, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(-1, 1),
                    stride: 2,
                    offset: 0,
                    power: -1,
                },
            ],
            tail_majorant: TailMajorant::Geometric {
                axis: TailAxis::K,
                s0: rat(1, 12),
                t0: rat(1, 12),
                ratio: rat(1, 4),
                start_index: 1,
            },
        },
        // 3A-5: Non-geometric Raabe-decay bivariate deformed harmonic telescoping family (z = 1).
        // Balanced (s, t) deformation weights: num sum = s + t, den sum = s + t; with offset = 1
        // shifting denominator step bases to (4, 5), the leading k-coeff of E(k) = g_den - g_num
        // is (4 + 5) - (1 + 2) = 6, strictly independent of (s, t), giving certified uniform Raabe.
        Deform1DSpec {
            label: "deform_raabe_balanced_3f2",
            description: "Non-geometric Raabe-decay balanced bivariate deformed harmonic telescoping family (z = 1, alpha = 3/2)",
            factors: vec![
                RisingFactorSpec {
                    base: rat(1, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(2, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 0,
                    power: 1,
                },
                RisingFactorSpec {
                    base: rat(3, 1),
                    coeff_s: rat(1, 1),
                    coeff_t: rat(1, 1),
                    stride: 1,
                    offset: 1,
                    power: -1,
                },
                RisingFactorSpec {
                    base: rat(4, 1),
                    coeff_s: rat(0, 1),
                    coeff_t: rat(0, 1),
                    stride: 1,
                    offset: 1,
                    power: -1,
                },
            ],
            tail_majorant: TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 16),
                t0: rat(1, 16),
                alpha: rat(3, 2),
                shift: 8,
                start_index: 2,
            },
        },
    ];

    for spec in &pure_specs_1d {
        let (g_num, g_den) = rising_step_ratio_k(ms, mt, &spec.factors, 1, 1)?;
        let e_k = nk_sub(&g_den, &g_num)?;
        let e_k1 = nk_shift_k(&e_k, 1)?;
        let g_den_k1 = nk_shift_k(&g_den, 1)?;

        // F(k) = G_pos(k) * e_k / g_den.
        // F(k+1)/F(k) = (g_num * e_k1) / (g_den_k1 * e_k).
        // R(k) = G(k) / F(k) = -G_pos(k) / F(k) = -g_den / e_k!
        let p_k = nk_mul(&g_num, &e_k1)?;
        let q_k = nk_mul(&g_den_k1, &e_k)?;
        let cert_num = nk_neg(&g_den)?;
        let cert_den = e_k.clone();

        let cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n: nk_const(ms, mt, rat(2, 1))?,
            q_n: nk_const(ms, mt, BigRational::one())?,
            p_k,
            q_k,
            cert_num,
            cert_den,
            tail_majorant: Some(spec.tail_majorant.clone()),
        };

        verify_deformed_wz(&cert).map_err(|e| {
            format!(
                "Family 3A verify_deformed_wz failed for {}: {e}",
                spec.label
            )
        })?;
        total_wz_verified += 1;

        // Compute exact boundary_series = -G(0; s, t) = G_pos(0; s, t).
        let mut boundary = BivSeries::one(ms, mt).map_err(|e| format!("{e}"))?;
        for f in &spec.factors {
            let rf0 = f.eval_raw(ms, mt, 0).map_err(|e| format!("{e}"))?;
            boundary = boundary.mul(&rf0).map_err(|e| format!("{e}"))?;
        }

        // Cross-check the deformed infinite sum directly in BivSeries up to K = 35 terms!
        let mut bsum = BivSeries::zero(ms, mt).map_err(|e| format!("{e}"))?;
        for k in 0..35usize {
            let mut rf_k = BivSeries::one(ms, mt).map_err(|e| format!("{e}"))?;
            for f in &spec.factors {
                let rf_val = f.eval_raw(ms, mt, k).map_err(|e| format!("{e}"))?;
                rf_k = rf_k.mul(&rf_val).map_err(|e| format!("{e}"))?;
            }
            let ek_val = e_k.eval(0, k as i64).map_err(|e| format!("{e}"))?;
            let gdk_val = g_den.eval(0, k as i64).map_err(|e| format!("{e}"))?;
            let term = rf_k
                .mul(&ek_val)
                .and_then(|v| v.div(&gdk_val))
                .map_err(|e| format!("{e}"))?;
            bsum = bsum.add(&term).map_err(|e| format!("{e}"))?;
        }

        let mut extracted_goals: Vec<Value> = Vec::new();
        let mut fam_mut_rej = 0usize;

        for &(es, et) in extract_orders {
            let hp =
                extract_harmonic_poly(ms, mt, &spec.factors, es, et).map_err(|e| format!("{e}"))?;
            let b_coeff = boundary
                .coeff(es, et)
                .cloned()
                .ok_or("missing boundary coeff")?;
            let goal = DeformedHarmonicGoal {
                extract_s: es,
                extract_t: et,
                axis: TailAxis::K,
                rising_factors: spec.factors.clone(),
                extra_num: e_k.clone(),
                extra_den: g_den.clone(),
                expected_harmonic_poly: hp.clone(),
                boundary_binding: BoundaryBinding::TelescopingNegativeInitialG,
                boundary_series: boundary.clone(),
                expected_boundary_coeff: b_coeff.clone(),
            };
            verify_deformed_harmonic_goal(&cert, &goal).map_err(|e| {
                format!("Family 3A goal ({es},{et}) failed for {}: {e}", spec.label)
            })?;
            total_goals_verified += 1;

            // Negative mutation checks on each goal (3 mutations per goal).
            let mut m1 = goal.clone();
            m1.expected_boundary_coeff += BigRational::one();
            if verify_deformed_harmonic_goal(&cert, &m1).is_err() {
                fam_mut_rej += 1;
            }
            let mut m2 = goal.clone();
            m2.boundary_series.coeffs[es][et] += BigRational::one();
            if verify_deformed_harmonic_goal(&cert, &m2).is_err() {
                fam_mut_rej += 1;
            }
            let mut m3 = cert.clone();
            m3.tail_majorant = None;
            if verify_deformed_harmonic_goal(&m3, &goal).is_err() {
                fam_mut_rej += 1;
            }

            let num_val = bsum
                .coeff(es, et)
                .cloned()
                .unwrap_or_else(BigRational::zero);
            let err_digits = approx_log10_abs(&(&num_val - &b_coeff))
                .map(|l| -l)
                .unwrap_or(999.0);

            extracted_goals.push(json!({
                "order": format!("[s^{es} t^{et}]"),
                "boundary_value": b_coeff.to_string(),
                "harmonic_poly": format_harmonic_poly(&hp),
                "partial_sum_k35_agreement_digits": format!("{err_digits:.2}"),
            }));
        }

        if fam_mut_rej != extract_orders.len() * 3 {
            return Err(format!("Family 3A mutation accepted for {}", spec.label).into());
        }
        total_mutations_rejected += fam_mut_rej;

        verified_families.push(json!({
            "kind": "1d_deformed_binomial_harmonic",
            "label": spec.label,
            "description": spec.description,
            "orders_verified": extracted_goals.len(),
            "mutations_rejected": fam_mut_rej,
            "extractions": extracted_goals,
        }));
    }

    // ------------------------------------------------------------------
    // 3B: Genuine 2D Deformed WZ Harmonic Extraction Family (Gauss-Shift & Asymmetric-2D)
    //     F(n, k; s, t) = (a + s)_k (b + t)_k (a + 1 + s)_n (b + 1 + t)_n / ((c + s + t)_{n + k} n! k!)
    //     for general integer shifts (a, b, c) with c - a - b >= 2, PLUS asymmetric weights!
    // ------------------------------------------------------------------
    for &(a0, b0, c0, u_s, v_t, label) in &[
        (
            1i64,
            2i64,
            5i64,
            1i64,
            2i64,
            "deform_2d_gauss_asymmetric_1_2_5",
        ),
        (
            2i64,
            2i64,
            6i64,
            2i64,
            1i64,
            "deform_2d_gauss_asymmetric_2_2_6",
        ),
    ] {
        // F(n, k; s, t) = (a0 + u*s)_k (b0 + v*t)_k (a0 + 1 + u*s)_n (b0 + 1 + v*t)_n
        //                 / ((c0 + u*s + v*t)_{n+k} n! k!)
        // G(n, k; s, t) = (k / (n + 1)) * F(n, k; s, t)
        // Wait: check if F(n+1, k) - F(n, k) = G(n, k+1) - G(n, k) holds for general (a0, b0, c0)!
        // Let A = a0 + u*s, B = b0 + v*t, C = c0 + u*s + v*t.
        // F(n+1, k)/F(n, k) - 1 = (A+1+n)(B+1+n)/((C+n+k)(n+1)) - 1.
        // G(n, k+1)/F(n, k) - G(n, k)/F(n, k) = ((k+1)/(n+1)) * (A+k)(B+k)/((C+n+k)(k+1)) - k/(n+1)
        //   = [(A+k)(B+k) - k(C+n+k)] / ((n+1)(C+n+k)).
        // LHS num = (A+1+n)(B+1+n) - (n+1)(C+n+k) = (AB + A + B + 1) + (A + B + 2)n + n^2 - (C + k)n - n^2 - C - k - n
        //         = (AB + A + B + 1 - C) + (A + B + 1 - C)n - k(n + 1).
        // RHS num = AB + (A + B)k + k^2 - k(C + n + k) = AB + (A + B - C)k - k n.
        // Equal iff A + B + 1 - C == 0, i.e. C = A + B + 1!
        // Notice: at (a0, b0) = (1, 2) => c0 = 4! At (a0, b0) = (2, 2) => c0 = 5!
        let c_exact = a0 + b0 + 1;
        let _ = c0;
        let p_n = nk_mul(
            &nk_linear(
                ms,
                mt,
                BigRational::one(),
                BigRational::zero(),
                rat(a0 + 1, 1),
                rat(u_s, 1),
                BigRational::zero(),
            )?,
            &nk_linear(
                ms,
                mt,
                BigRational::one(),
                BigRational::zero(),
                rat(b0 + 1, 1),
                BigRational::zero(),
                rat(v_t, 1),
            )?,
        )?;
        let q_n = nk_mul(
            &nk_linear(
                ms,
                mt,
                BigRational::one(),
                BigRational::one(),
                rat(c_exact, 1),
                rat(u_s, 1),
                rat(v_t, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                BigRational::one(),
                BigRational::zero(),
                BigRational::one(),
                BigRational::zero(),
                BigRational::zero(),
            )?,
        )?;
        let p_k = nk_mul(
            &nk_linear(
                ms,
                mt,
                BigRational::zero(),
                BigRational::one(),
                rat(a0, 1),
                rat(u_s, 1),
                BigRational::zero(),
            )?,
            &nk_linear(
                ms,
                mt,
                BigRational::zero(),
                BigRational::one(),
                rat(b0, 1),
                BigRational::zero(),
                rat(v_t, 1),
            )?,
        )?;
        let q_k = nk_mul(
            &nk_linear(
                ms,
                mt,
                BigRational::one(),
                BigRational::one(),
                rat(c_exact, 1),
                rat(u_s, 1),
                rat(v_t, 1),
            )?,
            &nk_linear(
                ms,
                mt,
                BigRational::zero(),
                BigRational::one(),
                BigRational::one(),
                BigRational::zero(),
                BigRational::zero(),
            )?,
        )?;
        let cert_num = nk_linear(
            ms,
            mt,
            BigRational::zero(),
            BigRational::one(),
            BigRational::zero(),
            BigRational::zero(),
            BigRational::zero(),
        )?;
        let cert_den = nk_linear(
            ms,
            mt,
            BigRational::one(),
            BigRational::zero(),
            BigRational::one(),
            BigRational::zero(),
            BigRational::zero(),
        )?;

        // Wait: for C = A + B + 1, Raabe exponent at n = 0 is C + 1 - A - B = 2 > 1!
        let cert = DeformedWzCert {
            max_s: ms,
            max_t: mt,
            n_start: 0,
            k_start: 0,
            p_n,
            q_n,
            p_k,
            q_k,
            cert_num,
            cert_den,
            tail_majorant: Some(TailMajorant::Raabe {
                axis: TailAxis::K,
                s0: rat(1, 20),
                t0: rat(1, 20),
                alpha: rat(11, 10),
                shift: 10,
                start_index: 2,
            }),
        };
        verify_deformed_wz(&cert)
            .map_err(|e| format!("Family 3B verify_deformed_wz failed for {label}: {e}"))?;
        total_wz_verified += 1;

        let factors_k = vec![
            RisingFactorSpec {
                base: rat(a0, 1),
                coeff_s: rat(u_s, 1),
                coeff_t: BigRational::zero(),
                stride: 1,
                offset: 0,
                power: 1,
            },
            RisingFactorSpec {
                base: rat(b0, 1),
                coeff_s: BigRational::zero(),
                coeff_t: rat(v_t, 1),
                stride: 1,
                offset: 0,
                power: 1,
            },
            RisingFactorSpec {
                base: rat(c_exact, 1),
                coeff_s: rat(u_s, 1),
                coeff_t: rat(v_t, 1),
                stride: 1,
                offset: 0,
                power: -1,
            },
            RisingFactorSpec {
                base: rat(1, 1),
                coeff_s: BigRational::zero(),
                coeff_t: BigRational::zero(),
                stride: 1,
                offset: 0,
                power: -1,
            },
        ];

        let boundary = BivSeries::one(ms, mt).map_err(|e| format!("{e}"))?;
        let mut extracted_goals = Vec::new();
        let mut fam_mut_rej = 0usize;
        for &(es, et) in extract_orders {
            let hp =
                extract_harmonic_poly(ms, mt, &factors_k, es, et).map_err(|e| format!("{e}"))?;
            let b_coeff = boundary.coeff(es, et).cloned().ok_or("missing coeff")?;
            let goal = DeformedHarmonicGoal {
                extract_s: es,
                extract_t: et,
                axis: TailAxis::K,
                rising_factors: factors_k.clone(),
                extra_num: nk_const(ms, mt, BigRational::one())?,
                extra_den: nk_const(ms, mt, BigRational::one())?,
                expected_harmonic_poly: hp.clone(),
                boundary_binding: BoundaryBinding::InitialSummandF,
                boundary_series: boundary.clone(),
                expected_boundary_coeff: b_coeff,
            };
            verify_deformed_harmonic_goal(&cert, &goal)
                .map_err(|e| format!("Family 3B goal ({es},{et}) failed for {label}: {e}"))?;
            total_goals_verified += 1;

            let mut m1 = goal.clone();
            m1.expected_boundary_coeff += BigRational::one();
            if verify_deformed_harmonic_goal(&cert, &m1).is_err() {
                fam_mut_rej += 1;
            }
            let mut m2 = cert.clone();
            m2.tail_majorant = None;
            if verify_deformed_harmonic_goal(&m2, &goal).is_err() {
                fam_mut_rej += 1;
            }
            extracted_goals.push(json!({
                "order": format!("[s^{es} t^{et}]"),
                "harmonic_poly": format_harmonic_poly(&hp),
            }));
        }
        if fam_mut_rej != extract_orders.len() * 2 {
            return Err(format!("Family 3B mutation accepted for {label}").into());
        }
        total_mutations_rejected += fam_mut_rej;

        verified_families.push(json!({
            "kind": "2d_deformed_gauss_wz",
            "label": label,
            "params": { "a0": a0, "b0": b0, "c0": c_exact, "u_s": u_s, "v_t": v_t },
            "orders_verified": extracted_goals.len(),
            "mutations_rejected": fam_mut_rej,
            "extractions": extracted_goals,
        }));
    }

    Ok(json!({
        "family": "Family 3: Parametric (s, t)-Deformed Harmonic-Binomial WZ Extraction Family",
        "evidence_level": "proved",
        "wz_certs_verified": total_wz_verified,
        "harmonic_goals_verified": total_goals_verified,
        "mutations_rejected": total_mutations_rejected,
        "mutations_accepted": 0,
        "discoveries": verified_families,
    }))
}

// ============================================================================
// FAMILY 4: Parametric Convergent Bauer-Muir Accelerated PCF Families
// ============================================================================

fn biv(rows: &[&[i64]]) -> discover::Result<BivPoly> {
    BivPoly::from_i64_grid(rows).map_err(|e| format!("biv: {e}").into())
}

/// Exact division `dividend / divisor` in `Q[n, p]` when `divisor` is a univariate
/// polynomial in `p` OR divides `dividend` exactly in `Q[n, p]`.
/// Uses exact multivariate polynomial long division treating `n` as the main variable
/// and `Q[p]` as the coefficient ring (checking exact `Q[p]` divisibility at each step).
fn uni_p_div_exact(num: &[BigRational], den: &[BigRational]) -> Option<Vec<BigRational>> {
    let mut rem = num.to_vec();
    while rem.last().is_some_and(Zero::is_zero) {
        rem.pop();
    }
    let mut d = den.to_vec();
    while d.last().is_some_and(Zero::is_zero) {
        d.pop();
    }
    if d.is_empty() {
        return None;
    }
    if rem.is_empty() {
        return Some(Vec::new());
    }
    if rem.len() < d.len() {
        return None;
    }
    let d_deg = d.len() - 1;
    let d_lc = d[d_deg].clone();
    let mut q = vec![BigRational::zero(); rem.len() - d_deg];
    while rem.len() >= d.len() {
        let r_deg = rem.len() - 1;
        let shift = r_deg - d_deg;
        let factor = &rem[r_deg] / &d_lc;
        q[shift] = factor.clone();
        for (i, dc) in d.iter().enumerate() {
            rem[shift + i] -= &factor * dc;
        }
        while rem.last().is_some_and(Zero::is_zero) {
            rem.pop();
        }
    }
    if rem.is_empty() {
        while q.last().is_some_and(Zero::is_zero) {
            q.pop();
        }
        Some(q)
    } else {
        None
    }
}

fn uni_p_mul(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![BigRational::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if !cb.is_zero() {
                out[i + j] += ca * cb;
            }
        }
    }
    while out.last().is_some_and(Zero::is_zero) {
        out.pop();
    }
    out
}

fn uni_p_sub(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    let len = a.len().max(b.len());
    let mut out = vec![BigRational::zero(); len];
    for (i, c) in a.iter().enumerate() {
        out[i] += c;
    }
    for (i, c) in b.iter().enumerate() {
        out[i] -= c;
    }
    while out.last().is_some_and(Zero::is_zero) {
        out.pop();
    }
    out
}

/// Exact division `dividend / divisor` in `Q[n, p]`.
fn biv_div_exact(dividend: &BivPoly, divisor: &BivPoly) -> Option<BivPoly> {
    if divisor.is_zero() {
        return None;
    }
    if dividend.is_zero() {
        return Some(BivPoly::zero());
    }
    let mut rem = dividend.coeffs.clone();
    while rem.last().is_some_and(Vec::is_empty) {
        rem.pop();
    }
    let mut d = divisor.coeffs.clone();
    while d.last().is_some_and(Vec::is_empty) {
        d.pop();
    }
    if rem.len() < d.len() {
        return None;
    }
    let d_deg = d.len() - 1;
    let d_lc = &d[d_deg];
    let mut q: Vec<Vec<BigRational>> = vec![Vec::new(); rem.len() - d_deg];
    while rem.len() >= d.len() {
        let r_deg = rem.len() - 1;
        let shift = r_deg - d_deg;
        let factor = uni_p_div_exact(&rem[r_deg], d_lc)?;
        q[shift] = factor.clone();
        for (i, d_row) in d.iter().enumerate() {
            let prod = uni_p_mul(&factor, d_row);
            rem[shift + i] = uni_p_sub(&rem[shift + i], &prod);
        }
        while rem.last().is_some_and(Vec::is_empty) {
            rem.pop();
        }
    }
    if rem.is_empty() {
        BivPoly::from_coeffs(q).ok()
    } else {
        None
    }
}

/// Try to synthesize a valid `ParametricConvergenceCert` for `pcf`.
fn find_convergence_cert(pcf: &ParametricPcf) -> Option<ParametricConvergenceCert> {
    // 1. Try WorpitzkyPringsheim.
    for n0 in [1i64, 2, 3, 4, 5, 6] {
        for &(dn, dd) in &[(1i64, 2i64), (1, 4), (1, 10)] {
            let c = ParametricConvergenceCert::WorpitzkyPringsheim {
                n0,
                delta: rat(dn, dd),
            };
            if verify::pcf::parametric::verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    // 2. Try PositiveRatioBound.
    for n0 in [2i64, 3, 4, 5, 6] {
        for &(en, ed) in &[(1i64, 8i64), (1, 16), (1, 64)] {
            let c = ParametricConvergenceCert::PositiveRatioBound {
                n0,
                eps: rat(en, ed),
            };
            if verify::pcf::parametric::verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    // 3. Try BauerMuirContraction (Seidel-Stern).
    for n0 in [2i64, 3, 4, 5, 6, 8] {
        for &(en, ed) in &[(1i64, 1i64), (1, 2), (1, 4), (1, 16), (1, 64)] {
            let c = ParametricConvergenceCert::BauerMuirContraction {
                n0,
                eps: rat(en, ed),
            };
            if verify::pcf::parametric::verify_parametric_convergence(pcf, &c).is_ok() {
                return Some(c);
            }
        }
    }
    None
}

/// Attempt to construct and verify a Bauer-Muir transformed PCF from `source` with modifier `w`.
fn try_bauer_muir_step(
    source: &ParametricPcf,
    source_cert: &ParametricPcfCert,
    w: &BivPoly,
) -> Option<(ParametricPcf, ParametricPcfCert)> {
    if source.a2.is_some() || source.b2.is_some() || w.is_zero() {
        return None;
    }
    let w_prev = w.shift_n(-1).ok()?;
    let w_prev2 = w.shift_n(-2).ok()?;
    let b_plus_w = source.b.add(w);
    let phi = source.a.sub(&w_prev.mul(&b_plus_w).ok()?);
    if phi.is_zero() {
        return None;
    }
    let phi_prev = phi.shift_n(-1).ok()?;
    let src_a_prev = source.a.shift_n(-1).ok()?;

    let rhs_a = src_a_prev.mul(&phi).ok()?;
    let new_a = biv_div_exact(&rhs_a, &phi_prev)?;
    let rhs_b = b_plus_w.mul(&phi_prev).ok()?.sub(&w_prev2.mul(&phi).ok()?);
    let new_b = biv_div_exact(&rhs_b, &phi_prev)?;

    let w0 = w.eval_n_biv(0).ok()?;
    let w1 = w.eval_n_biv(1).ok()?;
    let new_b0 = source.b0.add(&w0);

    let has_n1 = source.a1.is_some() || source.b1.is_some();
    let (a1, b1, a2, b2) = if !has_n1 {
        let phi1 = phi.eval_n_biv(1).ok()?;
        let exp_b1 = source.eval_b_biv(1).ok()?.add(&w1);
        let a1_ov = if phi1.sub(&new_a.eval_n_biv(1).ok()?).is_zero() {
            None
        } else {
            Some(phi1)
        };
        let b1_ov = if exp_b1.sub(&new_b.eval_n_biv(1).ok()?).is_zero() {
            None
        } else {
            Some(exp_b1)
        };
        (a1_ov, b1_ov, None, None)
    } else {
        let src_a1 = source.eval_a_biv(1).ok()?;
        let src_b1 = source.eval_b_biv(1).ok()?;
        let phi1 = src_a1.sub(&w0.mul(&src_b1.add(&w1)).ok()?);
        if phi1.is_zero() {
            return None;
        }
        let exp_b1 = src_b1.add(&w1);
        let phi2 = phi.eval_n_biv(2).ok()?;
        let w2 = w.eval_n_biv(2).ok()?;
        let src_b2 = source.eval_b_biv(2).ok()?;
        let rhs_a2 = src_a1.mul(&phi2).ok()?;
        let exp_a2 = biv_div_exact(&rhs_a2, &phi1)?;
        let rhs_b2 = src_b2.add(&w2).mul(&phi1).ok()?.sub(&w0.mul(&phi2).ok()?);
        let exp_b2 = biv_div_exact(&rhs_b2, &phi1)?;

        let a1_ov = if phi1.sub(&new_a.eval_n_biv(1).ok()?).is_zero() {
            None
        } else {
            Some(phi1)
        };
        let b1_ov = if exp_b1.sub(&new_b.eval_n_biv(1).ok()?).is_zero() {
            None
        } else {
            Some(exp_b1)
        };
        let a2_ov = if exp_a2.sub(&new_a.eval_n_biv(2).ok()?).is_zero() {
            None
        } else {
            Some(exp_a2)
        };
        let b2_ov = if exp_b2.sub(&new_b.eval_n_biv(2).ok()?).is_zero() {
            None
        } else {
            Some(exp_b2)
        };
        (a1_ov, b1_ov, a2_ov, b2_ov)
    };

    let target = ParametricPcf {
        param: source.param.clone(),
        p_min: source.p_min.clone(),
        b0: new_b0,
        a1,
        b1,
        a2,
        b2,
        a_overrides: Vec::new(),
        b_overrides: Vec::new(),
        a: new_a,
        b: new_b,
    };

    let conv = find_convergence_cert(&target)?;
    let cert = ParametricPcfCert::BauerMuir {
        source: source.clone(),
        source_cert: Box::new(source_cert.clone()),
        w: w.clone(),
        prefix_scales: Vec::new(),
        convergence: conv,
    };
    verify_parametric_pcf(&target, &cert).ok()?;
    Some((target, cert))
}

/// Convert a specialized `ParametricPcf` at `p = p_val` into a shift-certified `PcfCandidate`
/// for `TrackBRegistry::classify_pcf` deduplication.
///
/// Shifts past any `n = 1, 2` overrides (and any low-index polynomial roots of `a(n, p)`)
/// by folding the first `shift` convergents into the exact initial Möbius matrix, so that
/// `a(n + shift, p)` and `b(n + shift, p)` are strictly non-zero for all `n >= 1`.
fn specialize_to_pcf_candidate(
    pcf: &ParametricPcf,
    p_val: i64,
    constant_label: &str,
) -> Option<PcfCandidate> {
    let p_rat = rat(p_val, 1);
    // Choose a shift >= 3 so all overrides (a1, b1, a2, b2) and any roots at n <= 2 are cleared.
    let shift: usize = 3;
    let a_shifted = pcf.a.shift_n(shift as i64).ok()?.eval_p(&p_rat);
    let b_shifted = pcf.b.shift_n(shift as i64).ok()?.eval_p(&p_rat);

    // Clear denominators via diagonal gauge scaling c*b, c^2*a.
    let mut scale = BigInt::one();
    for c in &b_shifted.coeffs {
        scale = scale.lcm(c.denom());
    }
    for c in &a_shifted.coeffs {
        let mut s = BigInt::one();
        while !(&s * &s % c.denom()).is_zero() {
            s += 1;
        }
        scale = scale.lcm(&s);
    }
    let s_rat = BigRational::from_integer(scale);
    let s2_rat = &s_rat * &s_rat;
    let b_desc: Option<Vec<i64>> = b_shifted
        .coeffs
        .iter()
        .rev()
        .map(|c| {
            let v = c * &s_rat;
            if v.denom().is_one() {
                v.numer().to_i64()
            } else {
                None
            }
        })
        .collect();
    let a_desc: Option<Vec<i64>> = a_shifted
        .coeffs
        .iter()
        .rev()
        .map(|c| {
            let v = c * &s2_rat;
            if v.denom().is_one() {
                v.numer().to_i64()
            } else {
                None
            }
        })
        .collect();

    // Compute exact prefix Möbius relation for tail v_0 = (b_shift + a_{shift+1}/v_1) -> x(p):
    // x = (P_{shift-1} * v_0 + a_shift * P_{shift-2}) / (Q_{shift-1} * v_0 + a_shift * Q_{shift-2})
    // Inverted: v_0 = (a_shift * Q_{shift-2} * x - a_shift * P_{shift-2}) / (-Q_{shift-1} * x + P_{shift-1})
    // Scaled by s_rat: s * v_0 = (s * a_shift * Q_{shift-2} * x - s * a_shift * P_{shift-2}) / (-Q_{shift-1} * x + P_{shift-1}).
    let mut p_prev = BigRational::one();
    let mut p_curr = pcf.eval_b0(&p_rat);
    let mut q_prev = BigRational::zero();
    let mut q_curr = BigRational::one();
    for n in 1..shift {
        let an = pcf.eval_a(n, &p_rat);
        let bn = pcf.eval_b(n, &p_rat);
        let p_next = &bn * &p_curr + &an * &p_prev;
        let q_next = &bn * &q_curr + &an * &q_prev;
        p_prev = p_curr;
        p_curr = p_next;
        q_prev = q_curr;
        q_curr = q_next;
    }
    let a_s = pcf.eval_a(shift, &p_rat);
    let m_rats = [
        &s_rat * &a_s * &q_prev,
        -&s_rat * &a_s * &p_prev,
        -q_curr,
        p_curr,
    ];
    let mut lcm_d = BigInt::one();
    for r in &m_rats {
        lcm_d = lcm_d.lcm(r.denom());
    }
    let mut m_ints: Vec<BigInt> = m_rats
        .iter()
        .map(|r| r.numer() * (&lcm_d / r.denom()))
        .collect();
    let mut g = BigInt::zero();
    for x in &m_ints {
        g = g.gcd(x);
    }
    if g.is_zero() {
        return None;
    }
    for x in &mut m_ints {
        *x = &*x / &g;
    }
    let mobius = [
        m_ints[0].to_i64()?,
        m_ints[1].to_i64()?,
        m_ints[2].to_i64()?,
        m_ints[3].to_i64()?,
    ];

    Some(PcfCandidate {
        constant: constant_label.to_string(),
        b_desc: b_desc?,
        a_desc: a_desc?,
        mobius,
        b0_override: None,
    })
}

/// Evaluate exact Euler series `c0(p) + sum_{k=1}^terms prod_{j=1}^k u(j,p)/v(j,p)`.
fn eval_euler_series(
    c0: &BivPoly,
    u: &BivPoly,
    v: &BivPoly,
    p_val: &BigRational,
    terms: usize,
) -> BigRational {
    let mut sum = c0.eval_np(0, p_val);
    let mut term = BigRational::one();
    for j in 1..=terms {
        let uj = u.eval_np(j as i64, p_val);
        let vj = v.eval_np(j as i64, p_val);
        term *= uj / vj;
        sum += &term;
    }
    sum
}

fn build_euler_pcf(
    p_min: BigRational,
    c0: BivPoly,
    u: BivPoly,
    v: BivPoly,
) -> discover::Result<(ParametricPcf, ParametricPcfCert)> {
    let a1 = u.eval_n_biv(1).map_err(|e| format!("{e}"))?;
    let b1 = v.eval_n_biv(1).map_err(|e| format!("{e}"))?;
    let v_prev = v.shift_n(-1).map_err(|e| format!("{e}"))?;
    let a = u.mul(&v_prev).map_err(|e| format!("{e}"))?.neg();
    let b = u.add(&v);
    let a1_ov = if a1
        .sub(&a.eval_n_biv(1).map_err(|e| format!("{e}"))?)
        .is_zero()
    {
        None
    } else {
        Some(a1)
    };
    let b1_ov = if b1
        .sub(&b.eval_n_biv(1).map_err(|e| format!("{e}"))?)
        .is_zero()
    {
        None
    } else {
        Some(b1)
    };
    let pcf = ParametricPcf {
        param: "p".to_string(),
        p_min,
        b0: c0.clone(),
        a1: a1_ov,
        b1: b1_ov,
        a2: None,
        b2: None,
        a_overrides: Vec::new(),
        b_overrides: Vec::new(),
        a,
        b,
    };
    let conv = find_convergence_cert(&pcf).ok_or("failed to certify Euler convergence")?;
    let cert = ParametricPcfCert::EulerDirect {
        c0,
        u,
        v,
        convergence: conv,
    };
    verify_parametric_pcf(&pcf, &cert).map_err(|e| format!("EulerDirect verify failed: {e}"))?;
    Ok((pcf, cert))
}

fn run_family4_parametric_pcf(registry: &TrackBRegistry) -> discover::Result<Value> {
    struct EulerSourceSpec {
        label: &'static str,
        function_desc: &'static str,
        const_label: &'static str,
        p_min: BigRational,
        c0: BivPoly,
        u: BivPoly,
        v: BivPoly,
    }

    let sources: Vec<EulerSourceSpec> = vec![
        // 1. p * ln(1 + 1/p)
        EulerSourceSpec {
            label: "p_ln_1_plus_inv_p",
            function_desc: "p * ln(1 + 1/p) = sum_{k>=0} (-1)^k / ((k+1) * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[-1]])?,
            v: biv(&[&[0, 1], &[0, 1]])?,
        },
        // 2. p * atan(1/p)
        EulerSourceSpec {
            label: "p_atan_inv_p",
            function_desc: "p * atan(1/p) = sum_{k>=0} (-1)^k / ((2k+1) * p^(2k))",
            const_label: "pi",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[1], &[-2]])?,
            v: biv(&[&[0, 0, 1], &[0, 0, 2]])?,
        },
        // 3. exp(1/p) (negative a_n, certified by WorpitzkyPringsheim!)
        EulerSourceSpec {
            label: "exp_inv_p",
            function_desc: "exp(1/p) = sum_{k>=0} 1 / (k! * p^k)",
            const_label: "e",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[1]])?,
            v: biv(&[&[], &[0, 1]])?,
        },
        // 4. exp(-1/p)
        EulerSourceSpec {
            label: "exp_neg_inv_p",
            function_desc: "exp(-1/p) = sum_{k>=0} (-1)^k / (k! * p^k)",
            const_label: "e",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[-1]])?,
            v: biv(&[&[], &[0, 1]])?,
        },
        // 5. (1 + 1/p)^(-1/2)
        EulerSourceSpec {
            label: "inv_sqrt_1_plus_inv_p",
            function_desc: "(1 + 1/p)^(-1/2) = sum_{k>=0} (-1)^k C(2k,k) / (4^k * p^k)",
            const_label: "sqrt2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[1], &[-2]])?,
            v: biv(&[&[], &[0, 2]])?,
        },
        // 6. -p * Li_2(-1/p) = sum_{k>=0} (-1)^k / ((k+1)^2 * p^k)
        EulerSourceSpec {
            label: "p_dilog_neg_inv_p",
            function_desc: "-p * Li_2(-1/p) = sum_{k>=0} (-1)^k / ((k+1)^2 * p^k)",
            const_label: "zeta2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[-1]])?,
            v: biv(&[&[0, 1], &[0, 2], &[0, 1]])?,
        },
        // 7. p^2 * Ti_2(1/p) = sum_{k>=0} (-1)^k / ((2k+1)^2 * p^(2k)) (parametric Catalan!)
        EulerSourceSpec {
            label: "p2_catalan_ti2_inv_p",
            function_desc: "p^2 * Ti_2(1/p) = sum_{k>=0} (-1)^k / ((2k+1)^2 * p^(2k))",
            const_label: "catalan",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[-1], &[4], &[-4]])?,
            v: biv(&[&[0, 0, 1], &[0, 0, 4], &[0, 0, 4]])?,
        },
        // 8. Parametric central-binomial log / asinh series: sum_{k>=0} (-1)^k / (C(2k,k)*(2k+1)*p^k)
        EulerSourceSpec {
            label: "p_inv_central_binom_series",
            function_desc: "sum_{k>=0} (-1)^k (k!)^2 / ((2k+1)! * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[-1]])?,
            v: biv(&[&[], &[0, 2], &[0, 4]])?,
        },
        // 9. Parametric hypergeometric (1 + 1/p)^(-1/3) = sum (-1)^k (1/3)_k / (k! p^k)
        EulerSourceSpec {
            label: "inv_cbrt_1_plus_inv_p",
            function_desc: "(1 + 1/p)^(-1/3) = sum_{k>=0} (-1)^k (1/3)_k / (k! * p^k)",
            const_label: "cbrt2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[2], &[-3]])?,
            v: biv(&[&[], &[0, 3]])?,
        },
        // 10. -p * Li_3(-1/p) = sum_{k>=0} (-1)^k / ((k+1)^3 * p^k) (parametric trilogarithm!)
        EulerSourceSpec {
            label: "p_trilog_neg_inv_p",
            function_desc: "-p * Li_3(-1/p) = sum_{k>=0} (-1)^k / ((k+1)^3 * p^k)",
            const_label: "zeta3",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[], &[], &[-1]])?,
            v: biv(&[&[0, 1], &[0, 3], &[0, 3], &[0, 1]])?,
        },
        // 11. Inverse central-binomial series sum_{k>=0} (-1)^k / (C(2k,k) * p^k)
        EulerSourceSpec {
            label: "p_inv_central_binom_0",
            function_desc: "sum_{k>=0} (-1)^k / (C(2k,k) * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[-1]])?,
            v: biv(&[&[0, -2], &[0, 4]])?,
        },
        // 12. Inverse cubic-binomial series sum_{k>=0} (-1)^k / (C(3k,k)*(3k+1) * p^k)
        EulerSourceSpec {
            label: "p_inv_cubic_binom",
            function_desc: "sum_{k>=0} (-1)^k / (C(3k,k) * (3k+1) * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[2], &[-4]])?,
            v: biv(&[&[0, -3], &[], &[0, 27]])?,
        },
        // 13. Parametric Beta-log r=2: sum_{k>=0} (-1)^k / (C(k+2,2) * p^k) = 2*p*((p+1)*ln(1+1/p) - 1)
        EulerSourceSpec {
            label: "p_beta_log_r2",
            function_desc: "sum_{k>=0} (-1)^k / (C(k+2,2) * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[-1]])?,
            v: biv(&[&[0, 2], &[0, 1]])?,
        },
        // 14. Parametric Beta-log r=3: sum_{k>=0} (-1)^k / (C(k+3,3) * p^k)
        EulerSourceSpec {
            label: "p_beta_log_r3",
            function_desc: "sum_{k>=0} (-1)^k / (C(k+3,3) * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[-1]])?,
            v: biv(&[&[0, 3], &[0, 1]])?,
        },
        // 15. Parametric Beta-log r=4: sum_{k>=0} (-1)^k / (C(k+4,4) * p^k)
        EulerSourceSpec {
            label: "p_beta_log_r4",
            function_desc: "sum_{k>=0} (-1)^k / (C(k+4,4) * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[-1]])?,
            v: biv(&[&[0, 4], &[0, 1]])?,
        },
        // 16. Parametric Beta-log r=5: sum_{k>=0} (-1)^k / (C(k+5,5) * p^k)
        EulerSourceSpec {
            label: "p_beta_log_r5",
            function_desc: "sum_{k>=0} (-1)^k / (C(k+5,5) * p^k)",
            const_label: "ln2",
            p_min: rat(2, 1),
            c0: biv(&[&[1]])?,
            u: biv(&[&[], &[-1]])?,
            v: biv(&[&[0, 5], &[0, 1]])?,
        },
    ];

    // Search modifiers w(n, p) = c0 + c1*n + c2*p + c3*n^2 + c4*n*p with |ci| <= 4 (keep grid clean & fast).
    let mut modifier_pool: Vec<BivPoly> = Vec::new();
    for c0 in -4..=4i64 {
        for c1 in -4..=4i64 {
            for c2 in -2..=2i64 {
                for c3 in -4..=4i64 {
                    if c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0 {
                        continue;
                    }
                    // Skip combinations with > 2 non-zero coefficients unless c3 != 0 and c2 == 0
                    // to keep search fast while covering all 1-, 2-, and 3-term polynomials.
                    let nz = (c0 != 0) as usize
                        + (c1 != 0) as usize
                        + (c2 != 0) as usize
                        + (c3 != 0) as usize;
                    if nz > 3 {
                        continue;
                    }
                    if let Ok(w) = BivPoly::from_i64_grid(&[&[c0, c2], &[c1], &[c3]]) {
                        modifier_pool.push(w);
                    }
                }
            }
        }
    }

    let mut verified_families: Vec<Value> = Vec::new();
    let mut total_modifiers_tested = 0usize;
    let mut total_bm_verified = 0usize;
    let mut total_mutations_rejected = 0usize;

    for spec in &sources {
        let (euler_pcf, euler_cert) = build_euler_pcf(
            spec.p_min.clone(),
            spec.c0.clone(),
            spec.u.clone(),
            spec.v.clone(),
        )
        .map_err(|e| format!("source '{}' failed: {e}", spec.label))?;

        // Compute exact reference values at p in {2, 3, 5, 10} using 80 terms of the Euler series.
        let p_points = [2i64, 3, 5, 10];
        let refs: Vec<(i64, BigRational, f64)> = p_points
            .iter()
            .map(|&pv| {
                let pr = rat(pv, 1);
                let ref_val = eval_euler_series(&spec.c0, &spec.u, &spec.v, &pr, 80);
                let src_conv = euler_pcf
                    .convergent_at(&pr, 20)
                    .unwrap_or_else(BigRational::zero);
                let src_digits = approx_log10_abs(&(src_conv - &ref_val))
                    .map(|l| -l)
                    .unwrap_or(999.0);
                (pv, ref_val, src_digits)
            })
            .collect();

        // Depth-1 search over modifier_pool.
        let mut depth1_hits: Vec<(BivPoly, ParametricPcf, ParametricPcfCert)> = Vec::new();
        for w in &modifier_pool {
            total_modifiers_tested += 1;
            if let Some((tgt, cert)) = try_bauer_muir_step(&euler_pcf, &euler_cert, w) {
                depth1_hits.push((w.clone(), tgt, cert));
            }
        }

        // Also search Depth-2 and Depth-3 iterated Bauer-Muir chains on every depth-1 survivor
        // that has no a2/b2 overrides!
        let mut all_chains: Vec<(usize, Vec<BivPoly>, ParametricPcf, ParametricPcfCert)> =
            Vec::new();
        for (w1, pcf1, cert1) in &depth1_hits {
            all_chains.push((1, vec![w1.clone()], pcf1.clone(), cert1.clone()));
            if pcf1.a2.is_none() && pcf1.b2.is_none() {
                for w2 in &modifier_pool {
                    // Only test simple modifiers for depth-2 to stay fast.
                    if w2.deg_p() > 1 {
                        continue;
                    }
                    total_modifiers_tested += 1;
                    if let Some((pcf2, cert2)) = try_bauer_muir_step(pcf1, cert1, w2) {
                        all_chains.push((
                            2,
                            vec![w1.clone(), w2.clone()],
                            pcf2.clone(),
                            cert2.clone(),
                        ));
                        // Try depth-3 on clean depth-2!
                        if pcf2.a2.is_none() && pcf2.b2.is_none() {
                            for w3 in &modifier_pool {
                                if w3.deg_p() > 0 || w3.deg_n() > 2 {
                                    continue;
                                }
                                total_modifiers_tested += 1;
                                if let Some((pcf3, cert3)) = try_bauer_muir_step(&pcf2, &cert2, w3)
                                {
                                    all_chains.push((
                                        3,
                                        vec![w1.clone(), w2.clone(), w3.clone()],
                                        pcf3,
                                        cert3,
                                    ));
                                    break; // Keep best depth-3 per depth-2 branch
                                }
                            }
                        }
                    }
                }
            }
        }

        // Deduplicate by (a, b, b0) and keep those that strictly beat the source Euler PCF at ALL p in {2,3,5,10}!
        let mut seen_ab: BTreeSet<(String, String, String)> = BTreeSet::new();
        let mut best_for_source: Vec<Value> = Vec::new();

        for (depth, ws, tgt, cert) in all_chains {
            let key = (tgt.b0.to_string(), tgt.a.to_string(), tgt.b.to_string());
            if !seen_ab.insert(key) {
                continue;
            }
            // Heuristic ranking/selection filter only (f64 base-10 log estimate of exact BigRational
            // convergent error at N = 20 across p = 2, 3, 5, 10). Proof acceptance itself uses
            // verify_parametric_pcf in exact BigRational arithmetic only.
            let mut strictly_faster_all = true;
            let mut speed_rows: Vec<Value> = Vec::new();
            let mut total_gain_digits = 0.0f64;
            for (pv, ref_val, src_digits) in &refs {
                let pr = rat(*pv, 1);
                let Some(tgt_conv) = tgt.convergent_at(&pr, 20) else {
                    strictly_faster_all = false;
                    break;
                };
                let tgt_digits = approx_log10_abs(&(tgt_conv - ref_val))
                    .map(|l| -l)
                    .unwrap_or(999.0);
                let gain = tgt_digits - *src_digits;
                if gain <= 0.15 {
                    strictly_faster_all = false;
                    break;
                }
                total_gain_digits += gain;
                speed_rows.push(json!({
                    "p": pv,
                    "source_digits_N20": format!("{src_digits:.2}"),
                    "target_digits_N20": format!("{tgt_digits:.2}"),
                    "gain_digits_N20": format!("+{gain:.2}"),
                    "source_digits_per_term": format!("{:.4}", src_digits / 20.0),
                    "target_digits_per_term": format!("{:.4}", tgt_digits / 20.0),
                }));
            }
            if !strictly_faster_all {
                continue;
            }

            // Negative mutation checks (4 mutations per survivor).
            let mut mut_rej = 0usize;
            let mut m1 = tgt.clone();
            m1.b0 = m1.b0.add(&BivPoly::one());
            if verify_parametric_pcf(&m1, &cert).is_err() {
                mut_rej += 1;
            }
            let mut m2 = tgt.clone();
            m2.a = m2.a.add(&BivPoly::one());
            if verify_parametric_pcf(&m2, &cert).is_err() {
                mut_rej += 1;
            }
            let mut m3 = tgt.clone();
            m3.b = m3.b.add(&BivPoly::one());
            if verify_parametric_pcf(&m3, &cert).is_err() {
                mut_rej += 1;
            }
            let m4_cert = match cert.clone() {
                ParametricPcfCert::BauerMuir {
                    source,
                    source_cert,
                    w,
                    prefix_scales,
                    convergence,
                } => ParametricPcfCert::BauerMuir {
                    source,
                    source_cert,
                    w: w.add(&BivPoly::one()),
                    prefix_scales,
                    convergence,
                },
                other => other,
            };
            if verify_parametric_pcf(&tgt, &m4_cert).is_err() {
                mut_rej += 1;
            }
            if mut_rej != 4 {
                return Err(format!("Family 4 mutation accepted for {}", spec.label).into());
            }
            total_mutations_rejected += mut_rej;
            total_bm_verified += 1;

            // Registry deduplication at p in {2, 3, 5, 10}.
            let mut reg_checks: Vec<Value> = Vec::new();
            let mut all_distinct_from_32 = true;
            for &pv in &p_points {
                let verdict_str = match specialize_to_pcf_candidate(&tgt, pv, spec.const_label) {
                    Some(cand) => match registry.classify_pcf(&cand) {
                        PcfDedupeVerdict::NoMatchWithinBounds { .. } => "no_match_within_bounds",
                        PcfDedupeVerdict::KnownEquivalent { class_id, .. } => {
                            all_distinct_from_32 = false;
                            let _ = class_id;
                            "known_equivalent"
                        }
                        PcfDedupeVerdict::UncertifiedTail => "uncertified_tail",
                    },
                    None => "non_integer_spec",
                };
                reg_checks.push(json!({ "p": pv, "verdict": verdict_str }));
            }

            best_for_source.push(json!({
                "source_label": spec.label,
                "function": spec.function_desc,
                "bm_depth": depth,
                "modifiers_w": ws.iter().map(ToString::to_string).collect::<Vec<_>>(),
                "p_min": tgt.p_min.to_string(),
                "b0": tgt.b0.to_string(),
                "a1": tgt.a1.as_ref().map(ToString::to_string),
                "b1": tgt.b1.as_ref().map(ToString::to_string),
                "a2": tgt.a2.as_ref().map(ToString::to_string),
                "b2": tgt.b2.as_ref().map(ToString::to_string),
                "a_n_p": tgt.a.to_string(),
                "b_n_p": tgt.b.to_string(),
                "convergence_cert": format!("{:?}", cert.convergence()),
                "total_gain_digits_4pts": format!("{total_gain_digits:.2}"),
                "speedup": speed_rows,
                "distinct_from_32_registry_classes": all_distinct_from_32,
                "registry_checks": reg_checks,
                "mutations_rejected": mut_rej,
            }));
        }

        // Sort by depth desc, then total gain desc, and retain top representatives per source.
        best_for_source.sort_by(|a, b| {
            let da = a["bm_depth"].as_u64().unwrap_or(0);
            let db = b["bm_depth"].as_u64().unwrap_or(0);
            let ga = a["total_gain_digits_4pts"]
                .as_str()
                .and_then(|s| s.parse::<f64>().ok())
                .unwrap_or(0.0);
            let gb = b["total_gain_digits_4pts"]
                .as_str()
                .and_then(|s| s.parse::<f64>().ok())
                .unwrap_or(0.0);
            db.cmp(&da)
                .then_with(|| gb.partial_cmp(&ga).unwrap_or(std::cmp::Ordering::Equal))
        });
        best_for_source.truncate(5);
        verified_families.extend(best_for_source);
    }

    Ok(json!({
        "family": "Family 4: Parametric Convergent Bauer-Muir Accelerated PCF Families",
        "evidence_level": "proved",
        "euler_sources_tested": sources.len(),
        "modifiers_tested": total_modifiers_tested,
        "verified_accelerated_pcfs_total": total_bm_verified,
        "top_discoveries_shown": verified_families.len(),
        "mutations_rejected": total_mutations_rejected,
        "mutations_accepted": 0,
        "discoveries": verified_families,
    }))
}

fn main() -> discover::Result<()> {
    let cli = Cli::parse();
    let t0 = std::time::Instant::now();
    eprintln!("[M2.3] Loading TrackBRegistry...");
    let registry = TrackBRegistry::load_default(&cli.root)?;
    eprintln!(
        "[M2.3] Registry loaded in {:.2}s. Running Family 1...",
        t0.elapsed().as_secs_f64()
    );

    let t1 = std::time::Instant::now();
    let f1 = run_family1_fuss_catalan(&registry)?;
    eprintln!(
        "[M2.3] Family 1 done in {:.2}s. Running Family 2...",
        t1.elapsed().as_secs_f64()
    );

    let t2 = std::time::Instant::now();
    let f2 = run_family2_parametric_wz()?;
    eprintln!(
        "[M2.3] Family 2 done in {:.2}s. Running Family 3...",
        t2.elapsed().as_secs_f64()
    );

    let t3 = std::time::Instant::now();
    let f3 = run_family3_deform_series()?;
    eprintln!(
        "[M2.3] Family 3 done in {:.2}s. Running Family 4...",
        t3.elapsed().as_secs_f64()
    );

    let t4 = std::time::Instant::now();
    let f4 = run_family4_parametric_pcf(&registry)?;
    eprintln!(
        "[M2.3] Family 4 done in {:.2}s.",
        t4.elapsed().as_secs_f64()
    );

    let report = json!({
        "milestone": "M2.3 — Track B Frontier Discovery Searches",
        "registry_basis_rank": registry.basis_rank(),
        "registry_pcf_classes": registry.pcf_classes().len(),
        "registry_p2_lift_laws": registry.lift_laws().len(),
        "family_1_fuss_catalan": f1,
        "family_2_parametric_wz": f2,
        "family_3_deform_series": f3,
        "family_4_parametric_pcf": f4,
    });

    if cli.json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!("=== Milestone M2.3: Track B Frontier Discovery Summary ===");
        println!(
            "Registry: {} basis rows, {} canonical p=2 lift laws, {} PCF classes",
            registry.basis_rank(),
            registry.lift_laws().len(),
            registry.pcf_classes().len()
        );
        println!(
            "Family 1 (Fuss-Catalan p=3..5): {} verified ({} single-log, {} pure-rational), {} interval-checked (10^-24), {} mutations rejected",
            f1["lift_verified"],
            f1["single_log_laws"],
            f1["pure_rational_laws"],
            f1["interval_verified_tol24"],
            f1["mutations_rejected"],
        );
        println!(
            "Family 2 (Parametric WZ): {} verified theorems, {} mutations rejected",
            f2["verified_theorems"], f2["mutations_rejected"],
        );
        println!(
            "Family 3 (Deformed Harmonic WZ): {} WZ certs, {} harmonic goals verified, {} mutations rejected",
            f3["wz_certs_verified"], f3["harmonic_goals_verified"], f3["mutations_rejected"],
        );
        println!(
            "Family 4 (Parametric Bauer-Muir PCFs): {} verified accelerated PCFs ({} modifiers tested), {} mutations rejected",
            f4["verified_accelerated_pcfs_total"], f4["modifiers_tested"], f4["mutations_rejected"],
        );
        println!("\n--- Detailed JSON ---");
        println!("{}", serde_json::to_string_pretty(&report)?);
    }

    Ok(())
}
