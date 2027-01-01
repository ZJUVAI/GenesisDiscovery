//! Track A Stage 5 — 2-Variable Homogeneous & Cyclic 3-Variable Sharp Parametric Inequalities.
//!
//! Leak-free discovery, pure-L0 certification via `verify::sharp_param`, and strict perturbation
//! mutation testing across three Stage 5 families:
//! - Family 5A: Cyclic 3-variable composed Padé-radical inequalities (`5A1`, `5A2`, `5A3`, `5A4`)
//!   plus symbolic strict-excess proofs over the linear Jensen bound `2*c*(x + y + z)`.
//! - Family 5B: Asymmetric 2-variable homogeneous quadratic-denominator piecewise envelope (`5B1`)
//!   with exact curved phase transition `a^2 + 3*a*b + 4*b^2 = a + 4*b` and interior double-root
//!   contact, plus complete 2-parameter 3-variable cyclic piecewise envelope (`5B2`) split at
//!   `a + b = 2`.
//! - Family 5C: Joint compensating 2-variable symmetric mean sharp parametric bounds (`5C1`, `5C2`,
//!   `5C3`) on Lehmer-3 `(x^3 + y^3)/(x^2 + y^2)` and contraharmonic `(x^2 + y^2)/(x + y)` means
//!   against AM, GM, HM, and RMS.

use expr::{Expr, PolyLimits, Relation, parse, parse_relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use rayon::prelude::*;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::time::Instant;
use verify::sharp_param::{
    PiecewiseCoverage, PiecewiseSharpTheorem, SharpParamError, SharpParametricTheorem,
    SharpnessCert, SharpnessKind, verify_piecewise_sharp, verify_sharp_parametric,
};
use verify::{
    CaseSplitCert, CounterexampleCert, EvidenceLevel, L0Rule, Problem, ProofCert, RadicalLift,
    verify_counterexample, verify_proof,
};

type DynResult<T> = Result<T, Box<dyn std::error::Error>>;

const MAX_THREADS: usize = 32;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// Minimal L0 proof DAG builder (zero `.unwrap()` / `.expect()`).
/// Uses short-lived `RefCell` borrows so nested builder expressions compose cleanly.
#[derive(Default)]
struct L0State {
    radical_lifts: Vec<RadicalLift>,
    steps: Vec<L0Rule>,
    denom_guards: Vec<(Expr, usize)>,
}

struct L0Builder {
    state: RefCell<L0State>,
}

impl L0Builder {
    fn new() -> Self {
        Self {
            state: RefCell::new(L0State::default()),
        }
    }

    fn push(&self, rule: L0Rule) -> usize {
        let mut st = self.state.borrow_mut();
        let idx = st.steps.len();
        st.steps.push(rule);
        idx
    }

    fn assume(&self, idx: usize) -> usize {
        self.push(L0Rule::Assume(idx))
    }

    fn const_pos(&self, n: i64, d: i64) -> usize {
        self.push(L0Rule::ConstPos(rat(n, d)))
    }

    fn const_zero(&self) -> usize {
        self.push(L0Rule::ConstZero)
    }

    fn square(&self, expr_str: &str) -> DynResult<usize> {
        Ok(self.push(L0Rule::SquareNonNeg(parse(expr_str)?)))
    }

    fn add(&self, a: usize, b: usize) -> usize {
        self.push(L0Rule::AddNonNeg(a, b))
    }

    fn mul_nn(&self, a: usize, b: usize) -> usize {
        self.push(L0Rule::MulNonNeg(a, b))
    }

    fn mul_pos(&self, a: usize, b: usize) -> usize {
        self.push(L0Rule::MulPos(a, b))
    }

    fn scale_pos(&self, n: i64, d: i64, step: usize) -> usize {
        let c = self.const_pos(n, d);
        self.mul_pos(c, step)
    }

    fn scale_nn(&self, n: i64, d: i64, step: usize) -> usize {
        let c = self.const_pos(n, d);
        self.mul_nn(c, step)
    }

    fn poly_id(
        &self,
        target_str: &str,
        base: Option<usize>,
        ideal: &[(&str, usize)],
    ) -> DynResult<usize> {
        let mut ideal_terms = Vec::with_capacity(ideal.len());
        for (coeff, eq_step) in ideal {
            ideal_terms.push((parse(coeff)?, *eq_step));
        }
        Ok(self.push(L0Rule::PolyIdentity {
            target: parse(target_str)?,
            base,
            ideal_terms,
        }))
    }

    fn div_pos(&self, prod: usize, pos: usize, quot_str: &str) -> DynResult<usize> {
        Ok(self.push(L0Rule::DivPosFactor {
            product_step: prod,
            pos_factor_step: pos,
            quotient: parse(quot_str)?,
        }))
    }

    fn sq_diff(&self, lhs: usize, rhs: usize, diff: usize) -> usize {
        self.push(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs,
            rhs_nonneg: rhs,
            sq_diff: diff,
        })
    }

    fn add_lift(
        &self,
        var: &str,
        radicand_str: &str,
        nonneg_step: usize,
        degree: u32,
    ) -> DynResult<usize> {
        let radicand = parse(radicand_str)?;
        let mut st = self.state.borrow_mut();
        let idx = st.radical_lifts.len();
        st.radical_lifts.push(RadicalLift {
            var: var.to_string(),
            radicand,
            nonneg_step,
            degree,
        });
        Ok(idx)
    }

    fn rad_nonneg(&self, lift_idx: usize) -> usize {
        self.push(L0Rule::RadicalNonNeg(lift_idx))
    }

    fn rad_eq(&self, lift_idx: usize) -> usize {
        self.push(L0Rule::RadicalEq(lift_idx))
    }

    fn guard(&self, expr_str: &str, step: usize) -> DynResult<()> {
        let expr = parse(expr_str)?;
        self.state.borrow_mut().denom_guards.push((expr, step));
        Ok(())
    }

    fn sum_all(&self, items: &[usize]) -> DynResult<usize> {
        let mut iter = items.iter().copied();
        let mut acc = iter.next().ok_or("sum_all called with empty slice")?;
        for s in iter {
            acc = self.add(acc, s);
        }
        Ok(acc)
    }

    fn pow_pos(&self, base: usize, exp: u32) -> DynResult<usize> {
        if exp == 0 {
            return Ok(self.const_pos(1, 1));
        }
        let mut acc = base;
        for _ in 1..exp {
            acc = self.mul_pos(acc, base);
        }
        Ok(acc)
    }

    fn build(self, conclusion: usize) -> ProofCert {
        let st = self.state.into_inner();
        ProofCert {
            radical_lifts: st.radical_lifts,
            homogenization: None,
            case_split: None,
            steps: st.steps,
            denom_guards: st.denom_guards,
            conclusion,
        }
    }
}

fn cert_case_split(
    split_expr_str: &str,
    nonneg_branch: ProofCert,
    nonpos_branch: ProofCert,
) -> DynResult<ProofCert> {
    Ok(ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: Some(Box::new(CaseSplitCert {
            split_expr: parse(split_expr_str)?,
            nonneg_branch: Box::new(nonneg_branch),
            nonpos_branch: Box::new(nonpos_branch),
        })),
        steps: vec![],
        denom_guards: vec![],
        conclusion: 0,
    })
}

fn cert_single_assume(idx: usize) -> ProofCert {
    let b = L0Builder::new();
    let s = b.assume(idx);
    b.build(s)
}

fn cert_const_pos(n: i64, d: i64) -> ProofCert {
    let b = L0Builder::new();
    let s = b.const_pos(n, d);
    b.build(s)
}

// ============================================================================
// Discovery & Numerical Screening Layer (Leak-Free, Float64 Search Only)
// ============================================================================

struct Scan5ASummary {
    grid_samples: usize,
    all_hierarchy_ordered: bool,
    max_rel_gap_5a1: f64,
    max_rel_gap_5a4_half: f64,
    excess_5a1_over_jensen_at_123_half: f64,
}

fn scan_family_5a() -> Scan5ASummary {
    let a_vals: Vec<f64> = (-9..=9).map(|k| (k as f64) / 10.0).collect();
    let pts: Vec<(f64, f64, f64)> = vec![
        (1.0, 2.0, 3.0),
        (1.0, 1.0, 5.0),
        (1.0, 5.0, 5.0),
        (0.2, 1.0, 4.0),
        (0.05, 0.05, 1.0),
        (0.1, 2.0, 7.0),
        (3.0, 4.0, 5.0),
    ];

    let results: Vec<(bool, f64)> = a_vals
        .par_iter()
        .map(|&a| {
            let c = ((1.0 + a) / 2.0).sqrt();
            let mut ok = true;
            let mut max_gap = 0.0_f64;
            for &(x, y, z) in &pts {
                let exact = (x * x + 2.0 * a * x * y + y * y).sqrt()
                    + (y * y + 2.0 * a * y * z + z * z).sqrt()
                    + (z * z + 2.0 * a * z * x + x * x).sqrt();
                let jensen = 2.0 * c * (x + y + z);
                let p5a2 = jensen
                    + (1.0 - c) * ((x - y).powi(2) + (y - z).powi(2) + (z - x).powi(2))
                        / (x + y + z);
                let p5a3 = (4.0 * (x * x + y * y + z * z)
                    + 2.0 * (3.0 * a + 1.0) * (x * y + y * z + z * x))
                    .sqrt();
                let pade1 = |u: f64, v: f64| -> f64 {
                    let s = u + v;
                    let d = u - v;
                    c * s + 2.0 * (1.0 - c) * d * d * s / ((1.0 + c) * s * s + (1.0 - c) * d * d)
                };
                let p5a1 = pade1(x, y) + pade1(y, z) + pade1(z, x);
                if !(jensen < p5a2 - 1e-12
                    && p5a2 <= exact + 1e-12
                    && jensen < p5a3 - 1e-12
                    && p5a3 <= exact + 1e-12
                    && jensen < p5a1 - 1e-12
                    && p5a1 <= exact + 1e-12)
                {
                    ok = false;
                }
                max_gap = max_gap.max((exact - p5a1) / exact);
            }
            (ok, max_gap)
        })
        .collect();

    let all_ordered = results.iter().all(|r| r.0);
    let max_rel_gap_5a1 = results.iter().map(|r| r.1).fold(0.0_f64, f64::max);

    let mut max_gap_5a4 = 0.0_f64;
    for &(x, y, z) in &pts {
        let exact = (x * x - x * y + y * y).sqrt()
            + (y * y - y * z + z * z).sqrt()
            + (z * z - z * x + x * x).sqrt();
        let pade2_half = |u: f64, v: f64| -> f64 {
            let num = (u + v)
                * (6.0 * u.powi(4) - 3.0 * u.powi(3) * v + 10.0 * u * u * v * v
                    - 3.0 * u * v.powi(3)
                    + 6.0 * v.powi(4));
            let den = 2.0
                * (3.0 * u.powi(4)
                    + 3.0 * u.powi(3) * v
                    + 4.0 * u * u * v * v
                    + 3.0 * u * v.powi(3)
                    + 3.0 * v.powi(4));
            num / den
        };
        let approx = pade2_half(x, y) + pade2_half(y, z) + pade2_half(z, x);
        max_gap_5a4 = max_gap_5a4.max((exact - approx) / exact);
    }

    let pade1_half = |u: f64, v: f64| -> f64 {
        (u + v) * (2.0 * u * u - u * v + 2.0 * v * v) / (2.0 * (u * u + u * v + v * v))
    };
    let excess_123 = pade1_half(1.0, 2.0) + pade1_half(2.0, 3.0) + pade1_half(3.0, 1.0) - 6.0;

    Scan5ASummary {
        grid_samples: a_vals.len() * pts.len(),
        all_hierarchy_ordered: all_ordered,
        max_rel_gap_5a1,
        max_rel_gap_5a4_half: max_gap_5a4,
        excess_5a1_over_jensen_at_123_half: excess_123,
    }
}

struct Scan5BSummary {
    grid_5b1_pairs: usize,
    b1_all_exact_match: bool,
    b1_interior_dip_at_half_half: f64,
    grid_5b2_pairs: usize,
    b2_all_exact_match: bool,
}

fn scan_family_5b() -> Scan5BSummary {
    // 5B1: F_{a,b}(x, y) = x^2/(x^2+a*x*y+b*y^2) + y^2/(y^2+a*x*y+b*x^2)
    let vals = [0.2, 0.4, 0.5, 0.75, 1.0, 1.25, 1.8];
    let pairs: Vec<(f64, f64)> = vals
        .iter()
        .flat_map(|&a| vals.iter().map(move |&b| (a, b)))
        .collect();

    let b1_ok: Vec<bool> = pairs
        .par_iter()
        .map(|&(a, b)| {
            let mut min_v = f64::INFINITY;
            for i in 0..=400 {
                let r = (-4.0 + 8.0 * (i as f64) / 400.0).exp();
                let v = (r * r) / (r * r + a * r + b) + 1.0 / (1.0 + a * r + b * r * r);
                if v < min_v {
                    min_v = v;
                }
            }
            let theory = if a * a + 3.0 * a * b + 4.0 * b * b >= a + 4.0 * b {
                2.0 / (1.0 + a + b)
            } else {
                let s = ((1.0 + b).powi(2) - a * a).sqrt();
                (1.0 - 3.0 * b + s) / ((1.0 - b) * (1.0 - b + s))
            };
            (min_v - theory).abs() < 1e-3 && min_v >= theory - 1e-10
        })
        .collect();

    let dip_half_half = 1.0 - (18.0 - 8.0 * 2.0_f64.sqrt()) / 7.0;

    // 5B2: H_{a,b}(x,y,z) = sum_cyc x/(x + a*y + b*z)
    let b2_ok: Vec<bool> = pairs
        .par_iter()
        .map(|&(a, b)| {
            let mut min_v = f64::INFINITY;
            let sample = [1e-4, 1e-2, 0.2, 0.5, 1.0, 2.0, 5.0, 50.0];
            for &y in &sample {
                for &z in &sample {
                    let x = 1.0;
                    let v =
                        x / (x + a * y + b * z) + y / (y + a * z + b * x) + z / (z + a * x + b * y);
                    if v < min_v {
                        min_v = v;
                    }
                }
            }
            let theory = if a + b >= 2.0 {
                3.0 / (1.0 + a + b)
            } else {
                1.0
            };
            min_v >= theory - 1e-10 && (min_v - theory).abs() < 5e-2
        })
        .collect();

    Scan5BSummary {
        grid_5b1_pairs: pairs.len(),
        b1_all_exact_match: b1_ok.iter().all(|&x| x),
        b1_interior_dip_at_half_half: dip_half_half,
        grid_5b2_pairs: pairs.len(),
        b2_all_exact_match: b2_ok.iter().all(|&x| x),
    }
}

struct Scan5CSummary {
    c1_phase_split_exact: bool,
    c2_irrational_split_exact: bool,
    c3_dual_sharp_exact: bool,
}

fn scan_family_5c() -> Scan5CSummary {
    let mut c1_ok = true;
    for ai in 1..=60 {
        let a = (ai as f64) * 0.1;
        let expected = (4.0 - 2.0 * a).max(1.0 - a);
        let mut max_v = f64::NEG_INFINITY;
        for ti in 1..1000 {
            let t = (ti as f64) / 1000.0;
            let phi = (1.0 + t) * (a * t * t + 2.0 * (1.0 - a)) / (2.0 - t * t);
            if phi > max_v {
                max_v = phi;
            }
        }
        if (max_v - expected).abs() > 1e-2 || max_v > expected + 1e-10 {
            c1_ok = false;
        }
    }

    let mut c2_ok = true;
    let sqrt2 = 2.0_f64.sqrt();
    for pi in 5..=40 {
        let p = (pi as f64) * 0.1;
        let expected = (1.0 - (sqrt2 - 1.0) * p).min(2.0 - p);
        let mut min_v = f64::INFINITY;
        for ti in 1..1000 {
            let t = (ti as f64) / 1000.0;
            let u = 1.0 - t * t;
            let theta = (u - p * ((1.0 + u).sqrt() - 1.0)) / (1.0 - t);
            if theta < min_v {
                min_v = theta;
            }
        }
        if (min_v - expected).abs() > 1e-2 || min_v < expected - 1e-10 {
            c2_ok = false;
        }
    }

    let mut c3_ok = true;
    for ai in 1..=10 {
        let a = (ai as f64) * 0.1;
        for ui in 0..100 {
            let u = (ui as f64) / 100.0;
            let l3 = (1.0 + 3.0 * u) / (1.0 + u);
            let rhs = a * (1.0 + u) + (1.0 - a) * (2.0 - (1.0 - u).sqrt());
            if l3 < rhs - 1e-12 {
                c3_ok = false;
            }
        }
    }

    Scan5CSummary {
        c1_phase_split_exact: c1_ok,
        c2_irrational_split_exact: c2_ok,
        c3_dual_sharp_exact: c3_ok,
    }
}

// ============================================================================
// Shared L0 Helpers for `c = sqrt((1 + a)/2)` (`-1 < a < 1`)
// ============================================================================

struct CParamSteps {
    a_p1: usize,
    one_m_a: usize,
    c_pos: usize,
    c_eq: usize,
    one_m_c: usize,
    one_p_c: usize,
}

/// Lift `c = sqrt((1 + a)/2)` from `Assume(0): a + 1 > 0` and `Assume(1): 1 - a > 0`.
fn lift_c_param(b: &L0Builder) -> DynResult<CParamSteps> {
    let a_p1 = b.assume(0);
    let one_m_a = b.assume(1);
    let one = b.const_pos(1, 1);
    let lc = b.add_lift("c", "(1 + a)/2", a_p1, 2)?;
    let c_pos = b.rad_nonneg(lc);
    let c_eq = b.rad_eq(lc);
    let one_m_c2_raw = b.scale_pos(1, 2, one_m_a);
    let one_m_c2 = b.poly_id("1 - c^2", Some(one_m_c2_raw), &[("-1/2", c_eq)])?;
    let one_m_c = b.sq_diff(one, c_pos, one_m_c2);
    let one_p_c = b.add(one, c_pos);
    Ok(CParamSteps {
        a_p1,
        one_m_a,
        c_pos,
        c_eq,
        one_m_c,
        one_p_c,
    })
}

// ============================================================================
// FAMILY 5A: Cyclic 3-Variable Composed Padé-Radical Inequalities
// ============================================================================

/// Append pure-L0 steps proving the `[1/1]` Padé-radical bound for one pair `(u, v)`:
/// returns `(r_pos, den_pos, gap_step)` where `gap_step` is `r*den - num >= 0`.
fn append_pair_pade1(
    b: &L0Builder,
    cp: &CParamSteps,
    u: &str,
    v: &str,
    u_pos: usize,
    v_pos: usize,
    r_name: &str,
) -> DynResult<(usize, usize, usize, String, String)> {
    let sq_d = b.square(&format!("{u} - {v}"))?;
    let uv = b.mul_pos(u_pos, v_pos);
    let ap1_uv = b.mul_pos(cp.a_p1, uv);
    let two_ap1_uv = b.scale_pos(2, 1, ap1_uv);
    let rad_raw = b.add(sq_d, two_ap1_uv);
    let rad_str = format!("{u}^2 + 2*a*{u}*{v} + {v}^2");
    let rad_pos = b.poly_id(&rad_str, Some(rad_raw), &[])?;
    let lr = b.add_lift(r_name, &rad_str, rad_pos, 2)?;
    let r_pos = b.rad_nonneg(lr);
    let r_eq = b.rad_eq(lr);

    let s_pos = b.add(u_pos, v_pos);
    let s2 = b.mul_pos(s_pos, s_pos);
    let t_den1 = b.mul_pos(cp.one_p_c, s2);
    let t_den2 = b.mul_nn(cp.one_m_c, sq_d);
    let den_pos = b.add(t_den1, t_den2);
    let den_str = format!("(1 + c)*({u} + {v})^2 + (1 - c)*({u} - {v})^2");
    b.guard(&den_str, den_pos)?;

    let r_den = b.mul_pos(r_pos, den_pos);
    let cs = b.mul_pos(cp.c_pos, s_pos);
    let cs_den = b.mul_pos(cs, den_pos);
    let omc_d2 = b.mul_nn(cp.one_m_c, sq_d);
    let omc_d2_s = b.mul_nn(omc_d2, s_pos);
    let two_omc_d2_s = b.scale_nn(2, 1, omc_d2_s);
    let num_pos = b.add(cs_den, two_omc_d2_s);
    let num_str = format!("c*({u} + {v})*({den_str}) + 2*(1 - c)*({u} - {v})^2*({u} + {v})");

    let omc3 = b.pow_pos(cp.one_m_c, 3)?;
    let c_fac = b.mul_pos(omc3, cp.one_p_c);
    let sq_uvd = b.square(&format!("{u}*{v}*({u} - {v})"))?;
    let p_base = b.mul_nn(c_fac, sq_uvd);
    let p_base_16 = b.scale_nn(16, 1, p_base);

    let sq_target = format!("({r_name}*({den_str}))^2 - ({num_str})^2");
    let coeff_r = format!("({den_str})^2");
    let coeff_c = format!("-2*{u}*{v}*({den_str})^2");
    let sq_diff_step = b.poly_id(
        &sq_target,
        Some(p_base_16),
        &[(&coeff_r, r_eq), (&coeff_c, cp.c_eq)],
    )?;
    let gap_step = b.sq_diff(r_den, num_pos, sq_diff_step);
    Ok((r_pos, den_pos, gap_step, den_str, num_str))
}

fn build_5a1_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    let cp = lift_c_param(&b)?;
    let x_pos = b.assume(2);
    let y_pos = b.assume(3);
    let z_pos = b.assume(4);

    let (_, d_xy, g_xy, d_xy_s, n_xy_s) =
        append_pair_pade1(&b, &cp, "x", "y", x_pos, y_pos, "rxy")?;
    let (_, d_yz, g_yz, d_yz_s, n_yz_s) =
        append_pair_pade1(&b, &cp, "y", "z", y_pos, z_pos, "ryz")?;
    let (_, d_zx, g_zx, d_zx_s, n_zx_s) =
        append_pair_pade1(&b, &cp, "z", "x", z_pos, x_pos, "rzx")?;

    let d_yz_zx = b.mul_pos(d_yz, d_zx);
    let d_zx_xy = b.mul_pos(d_zx, d_xy);
    let d_xy_yz = b.mul_pos(d_xy, d_yz);

    let t1 = b.mul_nn(g_xy, d_yz_zx);
    let t2 = b.mul_nn(g_yz, d_zx_xy);
    let t3 = b.mul_nn(g_zx, d_xy_yz);
    let sum_core = b.sum_all(&[t1, t2, t3])?;

    let core_str = format!(
        "(rxy*({d_xy_s}) - ({n_xy_s}))*({d_yz_s})*({d_zx_s}) + (ryz*({d_yz_s}) - ({n_yz_s}))*({d_zx_s})*({d_xy_s}) + (rzx*({d_zx_s}) - ({n_zx_s}))*({d_xy_s})*({d_yz_s})"
    );
    let concl = if let Some((en, ed)) = loosen_eps {
        let d_all = b.mul_pos(d_xy, d_yz_zx);
        let sum_loose = b.add(b.scale_nn(ed, 1, sum_core), b.scale_pos(en, 1, d_all));
        let target = format!("{ed}*({core_str}) + {en}*({d_xy_s})*({d_yz_s})*({d_zx_s})");
        b.poly_id(&target, Some(sum_loose), &[])?
    } else {
        b.poly_id(&core_str, Some(sum_core), &[])?
    };
    Ok(b.build(concl))
}

fn build_5a1_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params = vec!["a".into()];
    let param_assumptions = vec![parse_relation("a > -1")?, parse_relation("a < 1")?];
    let vars = vec!["x".into(), "y".into(), "z".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("z > 0")?,
    ];
    let goal = parse_relation(
        "sqrt(x^2 + 2*a*x*y + y^2) + sqrt(y^2 + 2*a*y*z + z^2) + sqrt(z^2 + 2*a*z*x + x^2) >= \
         sqrt((1 + a)/2)*(x + y) + 2*(1 - sqrt((1 + a)/2))*(x - y)^2*(x + y)/((1 + sqrt((1 + a)/2))*(x + y)^2 + (1 - sqrt((1 + a)/2))*(x - y)^2) + \
         sqrt((1 + a)/2)*(y + z) + 2*(1 - sqrt((1 + a)/2))*(y - z)^2*(y + z)/((1 + sqrt((1 + a)/2))*(y + z)^2 + (1 - sqrt((1 + a)/2))*(y - z)^2) + \
         sqrt((1 + a)/2)*(z + x) + 2*(1 - sqrt((1 + a)/2))*(z - x)^2*(z + x)/((1 + sqrt((1 + a)/2))*(z + x)^2 + (1 - sqrt((1 + a)/2))*(z - x)^2)",
    )?;

    let bound_cert = build_5a1_bound_cert(None)?;

    // 1. Attained at (1, 1, 1)
    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    wm.insert("z".into(), parse("1")?);

    let eq_cert = {
        let b = L0Builder::new();
        let cp = lift_c_param(&b)?;
        let two_ap1 = b.scale_pos(2, 1, cp.a_p1);
        let rad1 = b.poly_id("1^2 + 2*a*1*1 + 1^2", Some(two_ap1), &[])?;
        let lr = b.add_lift("r", "1^2 + 2*a*1*1 + 1^2", rad1, 2)?;
        let r_pos = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr);

        let d1 = b.scale_pos(4, 1, cp.one_p_c);
        b.guard("(1 + c)*(1 + 1)^2 + (1 - c)*(1 - 1)^2", d1)?;

        let r_sq_diff = b.poly_id("r^2 - (2*c)^2", None, &[("1", r_eq), ("-2", cp.c_eq)])?;
        let two_c = b.scale_pos(2, 1, cp.c_pos);
        let r_p_2c = b.add(r_pos, two_c);
        let r_eq_2c = b.div_pos(r_sq_diff, r_p_2c, "r - 2*c")?;
        let concl = b.poly_id(
            "(3*r - 6*c)*((1 + c)*(1 + 1)^2 + (1 - c)*(1 - 1)^2)",
            None,
            &[("3*(1 + c)*4", r_eq_2c)],
        )?;
        b.build(concl)
    };

    let thm_attained = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: param_assumptions.clone(),
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: goal.clone(),
        bound_cert: bound_cert.clone(),
        sharpness: SharpnessCert::Attained {
            witness_map: wm,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
            ],
            equality_cert: eq_cert,
        },
    };

    // 2. BoundaryLimit along (1, t, t), 0 < t <= 1, q = 2, K(a) = 32/(1 + a)
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1")?);
    cm.insert("y".into(), parse("t")?);
    cm.insert("z".into(), parse("t")?);

    let k_pos_cert = {
        let b = L0Builder::new();
        let ap1 = b.assume(0);
        b.guard("1 + a", ap1)?;
        let c32 = b.const_pos(32, 1);
        b.build(c32)
    };

    let squeeze_cert = {
        let b = L0Builder::new();
        let cp = lift_c_param(&b)?;
        let t_pos = b.assume(2); // t > 0
        let om_t = b.assume(3); // 1 - t >= 0
        let one = b.const_pos(1, 1);
        b.guard("1 + a", cp.a_p1)?;

        // Lift r1 = sqrt(1^2 + 2*a*1*t + t^2) and r3 = sqrt(t^2 + 2*a*t*1 + 1^2)
        // Note: syntactic radicands after substitution are:
        //   1^2 + 2*a*1*t + t^2,  t^2 + 2*a*t*t + t^2,  t^2 + 2*a*t*1 + 1^2
        let sq_1mt = b.square("1 - t")?;
        let two_ap1_t = b.scale_pos(2, 1, b.mul_pos(cp.a_p1, t_pos));
        let rad1_raw = b.add(sq_1mt, two_ap1_t);
        let rad1_pos = b.poly_id("1^2 + 2*a*1*t + t^2", Some(rad1_raw), &[])?;
        let lr1 = b.add_lift("r1", "1^2 + 2*a*1*t + t^2", rad1_pos, 2)?;
        let r1_pos = b.rad_nonneg(lr1);
        let r1_eq = b.rad_eq(lr1);

        let rad3_pos = b.poly_id("t^2 + 2*a*t*1 + 1^2", Some(rad1_raw), &[])?;
        let lr3 = b.add_lift("r3", "t^2 + 2*a*t*1 + 1^2", rad3_pos, 2)?;
        let r3_pos = b.rad_nonneg(lr3);
        let r3_eq = b.rad_eq(lr3);

        // Prove r1 = r3
        let r13_sq = b.poly_id("r1^2 - r3^2", None, &[("1", r1_eq), ("-1", r3_eq)])?;
        let r1_p_r3 = b.add(r1_pos, r3_pos);
        let r1_eq_r3 = b.div_pos(r13_sq, r1_p_r3, "r1 - r3")?;

        // Lift r2 = sqrt(t^2 + 2*a*t*t + t^2) and prove r2 = 2*c*t
        let t2 = b.mul_pos(t_pos, t_pos);
        let two_ap1_t2 = b.scale_pos(2, 1, b.mul_pos(cp.a_p1, t2));
        let rad2_pos = b.poly_id("t^2 + 2*a*t*t + t^2", Some(two_ap1_t2), &[])?;
        let lr2 = b.add_lift("r2", "t^2 + 2*a*t*t + t^2", rad2_pos, 2)?;
        let r2_pos = b.rad_nonneg(lr2);
        let r2_eq = b.rad_eq(lr2);
        let r2_sq_diff = b.poly_id(
            "r2^2 - (2*c*t)^2",
            None,
            &[("1", r2_eq), ("-2*t^2", cp.c_eq)],
        )?;
        let two_ct = b.scale_pos(2, 1, b.mul_pos(cp.c_pos, t_pos));
        let r2_p_2ct = b.add(r2_pos, two_ct);
        let r2_eq_2ct = b.div_pos(r2_sq_diff, r2_p_2ct, "r2 - 2*c*t")?;

        // Denominator guards for all 3 substituted denominators
        let s_pos = b.add(one, t_pos);
        let s2 = b.mul_pos(s_pos, s_pos);
        let d1_a = b.mul_pos(cp.one_p_c, s2);
        let d1_b = b.mul_nn(cp.one_m_c, sq_1mt);
        let d1_pos = b.add(d1_a, d1_b);
        let d1_str = "(1 + c)*(1 + t)^2 + (1 - c)*(1 - t)^2";
        let d3_str = "(1 + c)*(t + 1)^2 + (1 - c)*(t - 1)^2";
        let d2_str = "(1 + c)*(t + t)^2 + (1 - c)*(t - t)^2";
        b.guard(d1_str, d1_pos)?;
        let d3_pos = b.poly_id(d3_str, Some(d1_pos), &[])?;
        b.guard(d3_str, d3_pos)?;
        let d2_raw = b.scale_pos(4, 1, b.mul_pos(cp.one_p_c, t2));
        let d2_pos = b.poly_id(d2_str, Some(d2_raw), &[])?;
        b.guard(d2_str, d2_pos)?;

        // Prove single-pair squeeze: (1 + a)*(r1*d1 - n1) <= 16*t^2*d1
        let n1_str =
            "c*(1 + t)*((1 + c)*(1 + t)^2 + (1 - c)*(1 - t)^2) + 2*(1 - c)*(1 - t)^2*(1 + t)";
        let cs = b.mul_pos(cp.c_pos, s_pos);
        let cs_d1 = b.mul_pos(cs, d1_pos);
        let omc_sq = b.mul_nn(cp.one_m_c, sq_1mt);
        let omc_sq_s = b.mul_nn(omc_sq, s_pos);
        let n1_pos = b.add(cs_d1, b.scale_nn(2, 1, omc_sq_s));

        let ap1_n1 = b.mul_pos(cp.a_p1, n1_pos);
        let t2_d1 = b.mul_pos(t2, d1_pos);
        let t2_d1_16 = b.scale_pos(16, 1, t2_d1);
        let lhs_nn = b.add(ap1_n1, t2_d1_16);
        let rhs_nn = b.mul_pos(cp.a_p1, b.mul_pos(r1_pos, d1_pos));

        // From Stage 3 C1 squeeze identity:
        // ((1+a)*n1 + 16*t^2*d1)^2 - ((1+a)*r1*d1)^2
        //   = 256*t^4*d1^2 + 32*(1+a)*t^2*d1*n1 - (1+a)^2 * 16*(1-c)^3*(1+c)*t^2*(1-t)^2
        // And 2*d1*n1 - (1+a)*(1-c)^3*(1+c)*(1-t)^2
        //   = 2*d1*n1 - 2*c^2*(1-c)^3*(1+c)*(1-t)^2 (mod c_eq)
        //   Wait: d1 >= (1+c)*(1+t)^2 >= 1+c, n1 >= c*(1+t)*d1 >= c*(1+c)*(1+t)^3 >= c*(1+c),
        //   so 2*d1*n1 >= 2*c*(1+c)^2*(1+t)^5 >= 2*c*(1+c)*(1-c)^3*(1-t)^2 since 1+c > (1-c)^3 and (1+t)^5 >= (1-t)^2!
        let c_s = b.mul_pos(cp.c_pos, s_pos);
        let s3 = b.mul_pos(s2, s_pos);
        let c2 = b.mul_pos(cp.c_pos, cp.c_pos);
        let one_p_c_2 = b.mul_pos(cp.one_p_c, cp.one_p_c);
        // 2*d1*n1 - 2*c^2*(1-c)^3*(1+c)*(1-t)^2:
        // Notice d1*n1 = c*(1+t)*d1^2 + 2*(1-c)*(1-t)^2*(1+t)*d1
        //              >= c*(1+t)*(1+c)^2*(1+t)^4 = c*(1+c)^2*(1+t)^5!
        // Compare c*(1+c)^2*(1+t)^5 vs c^2*(1-c)^3*(1+c)*(1-t)^2:
        // Factor c*(1+c) > 0:
        //   (1+c)*(1+t)^5 - c*(1-c)^3*(1-t)^2
        //   = ((1+c) - c*(1-c)^3)*(1+t)^5 + c*(1-c)^3*((1+t)^5 - (1-t)^2)
        //   where (1+c) - c*(1-c)^3 = 1 + c*(1 - (1-c)^3) > 0, and
        //   (1+t)^5 - (1-t)^2 = t*(7 + 9*t + 10*t^2 + 5*t^3 + t^4) > 0!
        let omc3 = b.pow_pos(cp.one_m_c, 3)?;
        let c_omc3 = b.mul_pos(cp.c_pos, omc3);
        let c_omc = b.mul_pos(cp.c_pos, cp.one_m_c);
        // 1 - (1 - c)^3 = c*(3 - 3*c + c^2) = c*(2*(1-c) + (1-c)^2 + c^2)... simpler:
        // (1+c) - c*(1-c)^3 = 1 + c^2*(3 - 3*c + c^2) = 1 + 3*c^2*(1-c) + c^4 > 0!
        let c4 = b.mul_pos(c2, c2);
        let c2_omc = b.mul_pos(c2, cp.one_m_c);
        let coeff_diff = b.sum_all(&[one, b.scale_pos(3, 1, c2_omc), c4])?;
        let s5 = b.mul_pos(s3, s2);
        let p_part1 = b.mul_pos(coeff_diff, s5);

        let t3 = b.mul_pos(t2, t_pos);
        let t4 = b.mul_pos(t2, t2);
        let poly_t = b.sum_all(&[
            b.const_pos(7, 1),
            b.scale_pos(9, 1, t_pos),
            b.scale_pos(10, 1, t2),
            b.scale_pos(5, 1, t3),
            t4,
        ])?;
        let s5_m_sq = b.mul_pos(t_pos, poly_t);
        let p_part2 = b.mul_pos(c_omc3, s5_m_sq);
        let inner_pos = b.add(p_part1, p_part2);
        let c_opc = b.mul_pos(cp.c_pos, cp.one_p_c);
        let core_pos = b.mul_pos(c_opc, inner_pos);

        // Add back the dropped nonneg terms of d1*n1 - c*(1+c)^2*(1+t)^5:
        // d1*n1 - c*(1+c)^2*(1+t)^5 = c*(1+t)*(2*(1+c)*(1-c)*(1+t)^2*(1-t)^2 + (1-c)^2*(1-t)^4) + 2*(1-c)*(1-t)^2*(1+t)*d1
        let drop1 = b.mul_nn(
            c_s,
            b.add(
                b.scale_nn(
                    2,
                    1,
                    b.mul_nn(b.mul_pos(cp.one_p_c, cp.one_m_c), b.mul_nn(s2, sq_1mt)),
                ),
                b.mul_nn(b.mul_pos(cp.one_m_c, cp.one_m_c), b.mul_nn(sq_1mt, sq_1mt)),
            ),
        );
        let drop2 = b.scale_nn(2, 1, b.mul_nn(omc_sq_s, d1_pos));
        let full_mid = b.sum_all(&[core_pos, drop1, drop2])?;
        let term_mid = b.scale_pos(32, 1, b.mul_pos(cp.a_p1, b.mul_pos(t2, full_mid)));

        let d1_2 = b.mul_pos(d1_pos, d1_pos);
        let term_hi = b.scale_pos(256, 1, b.mul_pos(t4, d1_2));
        let sq_sum = b.add(term_hi, term_mid);
        let _ = (om_t, one_p_c_2, c_omc);

        let sq_diff_step = b.poly_id(
            &format!("((1 + a)*({n1_str}) + 16*t^2*({d1_str}))^2 - ((1 + a)*r1*({d1_str}))^2"),
            Some(sq_sum),
            &[
                (&format!("-(1 + a)^2*({d1_str})^2"), r1_eq),
                (
                    &format!(
                        "2*t*(1 + a)^2*({d1_str})^2 + 16*(1 + a)*t^2*(1 - c)^3*(1 + c)*(1 - t)^2"
                    ),
                    cp.c_eq,
                ),
            ],
        )?;
        let single_squeeze = b.sq_diff(lhs_nn, rhs_nn, sq_diff_step);

        // Combine: 2 * single_squeeze * d2 * d3 gives the full cleared squeeze goal (modulo r1=r3, r2=2*c*t)!
        let d2_d3 = b.mul_pos(d2_pos, d3_pos);
        let full_base = b.scale_pos(2, 1, b.mul_pos(single_squeeze, d2_d3));

        // Expected cleared goal: (32/(1+a))*t^2 - (r1 + r2 + r3 - rhs1 - rhs2 - rhs3) >= 0
        // Multiplied by (1+a)*d1*d2*d3:
        //   32*t^2*d1*d2*d3 - (1+a)*(r1*d1 - n1)*d2*d3 - (1+a)*(r2 - 2*c*t)*d1*d2*d3 - (1+a)*(r3*d3 - n3)*d1*d2
        let n3_str =
            "c*(t + 1)*((1 + c)*(t + 1)^2 + (1 - c)*(t - 1)^2) + 2*(1 - c)*(t - 1)^2*(t + 1)";
        let n2_str =
            "c*(t + t)*((1 + c)*(t + t)^2 + (1 - c)*(t - t)^2) + 2*(1 - c)*(t - t)^2*(t + t)";
        let goal_target = format!(
            "32*t^2*({d1_str})*({d2_str})*({d3_str}) - (1 + a)*((r1*({d1_str}) - ({n1_str}))*({d2_str})*({d3_str}) + (r2*({d2_str}) - ({n2_str}))*({d1_str})*({d3_str}) + (r3*({d3_str}) - ({n3_str}))*({d1_str})*({d2_str}))"
        );
        let concl = b.poly_id(
            &goal_target,
            Some(full_base),
            &[
                (
                    &format!("(1 + a)*({d1_str})*({d2_str})*({d3_str})"),
                    r1_eq_r3,
                ),
                (
                    &format!("-(1 + a)*({d1_str})*({d2_str})*({d3_str})"),
                    r2_eq_2ct,
                ),
            ],
        )?;
        b.build(concl)
    };

    let thm_boundary = SharpParametricTheorem {
        params,
        param_assumptions,
        vars,
        state_assumptions,
        goal,
        bound_cert,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm,
            t_var: "t".into(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_single_assume(2),
                cert_single_assume(2),
            ],
            rate_k_expr: parse("32/(1 + a)")?,
            rate_power_q: 2,
            k_pos_cert,
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

/// Pure-L0 proofs of strict positive excess of 5A1 over linear Jensen `2*c*(x + y + z)`
/// (1) symbolically at `(1, 2, 3)` for all `-1 < a < 1`, and
/// (2) parametrically along `(1, t, t)` for all `-1 < a < 1` and `0 < t < 1`.
fn verify_5a1_strict_jensen_excess(limits: PolyLimits) -> DynResult<(usize, usize)> {
    // 1. Symbolic at (x, y, z) = (1, 2, 3):
    // Excess = 6*(1-c)/(9*(1+c) + (1-c)) + 10*(1-c)/(25*(1+c) + (1-c)) + 32*(1-c)/(16*(1+c) + 4*(1-c)) > 0
    let prob_123 = Problem {
        variables: vec!["a".into()],
        assumptions: vec![parse_relation("a > -1")?, parse_relation("a < 1")?],
        goal: parse_relation(
            "2*(1 - sqrt((1 + a)/2))*(1 - 2)^2*(1 + 2)/((1 + sqrt((1 + a)/2))*(1 + 2)^2 + (1 - sqrt((1 + a)/2))*(1 - 2)^2) + \
             2*(1 - sqrt((1 + a)/2))*(2 - 3)^2*(2 + 3)/((1 + sqrt((1 + a)/2))*(2 + 3)^2 + (1 - sqrt((1 + a)/2))*(2 - 3)^2) + \
             2*(1 - sqrt((1 + a)/2))*(3 - 1)^2*(3 + 1)/((1 + sqrt((1 + a)/2))*(3 + 1)^2 + (1 - sqrt((1 + a)/2))*(3 - 1)^2) > 0",
        )?,
    };
    let cert_123 = {
        let b = L0Builder::new();
        let cp = lift_c_param(&b)?;
        let d1 = b.add(b.scale_pos(9, 1, cp.one_p_c), cp.one_m_c);
        let d2 = b.add(b.scale_pos(25, 1, cp.one_p_c), cp.one_m_c);
        let d3 = b.add(
            b.scale_pos(16, 1, cp.one_p_c),
            b.scale_pos(4, 1, cp.one_m_c),
        );
        b.guard("(1 + c)*(1 + 2)^2 + (1 - c)*(1 - 2)^2", d1)?;
        b.guard("(1 + c)*(2 + 3)^2 + (1 - c)*(2 - 3)^2", d2)?;
        b.guard("(1 + c)*(3 + 1)^2 + (1 - c)*(3 - 1)^2", d3)?;
        let n1 = b.scale_pos(6, 1, b.mul_pos(cp.one_m_c, b.mul_pos(d2, d3)));
        let n2 = b.scale_pos(10, 1, b.mul_pos(cp.one_m_c, b.mul_pos(d1, d3)));
        let n3 = b.scale_pos(32, 1, b.mul_pos(cp.one_m_c, b.mul_pos(d1, d2)));
        let sum_pos = b.sum_all(&[n1, n2, n3])?;
        let concl = b.poly_id(
            "6*(1 - c)*((1 + c)*25 + (1 - c))*((1 + c)*16 + 4*(1 - c)) + \
             10*(1 - c)*((1 + c)*9 + (1 - c))*((1 + c)*16 + 4*(1 - c)) + \
             32*(1 - c)*((1 + c)*9 + (1 - c))*((1 + c)*25 + (1 - c))",
            Some(sum_pos),
            &[],
        )?;
        b.build(concl)
    };
    verify_proof(&prob_123, &cert_123, limits)?;

    // 2. Parametric along (1, t, t) for -1 < a < 1 and 0 < t < 1:
    let prob_ray = Problem {
        variables: vec!["a".into(), "t".into()],
        assumptions: vec![
            parse_relation("a > -1")?,
            parse_relation("a < 1")?,
            parse_relation("t > 0")?,
            parse_relation("t < 1")?,
        ],
        goal: parse_relation(
            "4*(1 - sqrt((1 + a)/2))*(1 - t)^2*(1 + t)/((1 + sqrt((1 + a)/2))*(1 + t)^2 + (1 - sqrt((1 + a)/2))*(1 - t)^2) > 0",
        )?,
    };
    let cert_ray = {
        let b = L0Builder::new();
        let cp = lift_c_param(&b)?;
        let t_pos = b.assume(2);
        let omt_pos = b.assume(3);
        let one = b.const_pos(1, 1);
        let s_pos = b.add(one, t_pos);
        let s2 = b.mul_pos(s_pos, s_pos);
        let omt2 = b.mul_pos(omt_pos, omt_pos);
        let d_pos = b.add(b.mul_pos(cp.one_p_c, s2), b.mul_pos(cp.one_m_c, omt2));
        b.guard("(1 + c)*(1 + t)^2 + (1 - c)*(1 - t)^2", d_pos)?;
        let num = b.scale_pos(4, 1, b.mul_pos(cp.one_m_c, b.mul_pos(omt2, s_pos)));
        let concl = b.poly_id("4*(1 - c)*(1 - t)^2*(1 + t)", Some(num), &[])?;
        b.build(concl)
    };
    verify_proof(&prob_ray, &cert_ray, limits)?;

    Ok((cert_123.step_count(), cert_ray.step_count()))
}

// ============================================================================
// Theorem 5A2: Purely Cyclic Normalized Single-Fraction Sharp Lower Bound
//   sum_cyc sqrt(x^2 + 2*a*x*y + y^2) >= 2*c*(x + y + z) + (1 - c)*((x-y)^2+(y-z)^2+(z-x)^2)/(x+y+z)
// ============================================================================

fn append_pair_jensen_chord(
    b: &L0Builder,
    cp: &CParamSteps,
    pair: (&str, &str, usize, usize),
    w_pos: usize,
    r_name: &str,
) -> DynResult<usize> {
    let (u, v, u_pos, v_pos) = pair;
    let sq_d = b.square(&format!("{u} - {v}"))?;
    let uv = b.mul_pos(u_pos, v_pos);
    let rad_raw = b.add(sq_d, b.scale_pos(2, 1, b.mul_pos(cp.a_p1, uv)));
    let rad_str = format!("{u}^2 + 2*a*{u}*{v} + {v}^2");
    let rad_pos = b.poly_id(&rad_str, Some(rad_raw), &[])?;
    let lr = b.add_lift(r_name, &rad_str, rad_pos, 2)?;
    let r_pos = b.rad_nonneg(lr);
    let r_eq = b.rad_eq(lr);

    let s_pos = b.add(u_pos, v_pos);
    let cs = b.mul_pos(cp.c_pos, s_pos);
    // 1. r - c*(u+v) >= 0 since r^2 - c^2*(u+v)^2 = (1 - c^2)*(u-v)^2 = ((1-a)/2)*(u-v)^2
    let lin_sq_base = b.scale_nn(1, 2, b.mul_nn(cp.one_m_a, sq_d));
    let lin_sq = b.poly_id(
        &format!("{r_name}^2 - (c*({u} + {v}))^2"),
        Some(lin_sq_base),
        &[
            ("1", r_eq),
            (&format!("-({u}^2 + {v}^2)/2 - {u}*{v}"), cp.c_eq),
        ],
    )?;
    let r_ge_cs = b.sq_diff(r_pos, cs, lin_sq);

    // 2. r*(u+v) - (c*(u+v)^2 + (1-c)*(u-v)^2) >= 0 since sq diff = 4*(1-c)^2*u*v*(u-v)^2
    let s2 = b.mul_pos(s_pos, s_pos);
    let r_s = b.mul_pos(r_pos, s_pos);
    let rhs_chord = b.add(b.mul_pos(cp.c_pos, s2), b.mul_nn(cp.one_m_c, sq_d));
    let omc2 = b.mul_pos(cp.one_m_c, cp.one_m_c);
    let chord_sq_base = b.scale_nn(4, 1, b.mul_nn(omc2, b.mul_nn(uv, sq_d)));
    let chord_sq = b.poly_id(
        &format!("({r_name}*({u} + {v}))^2 - (c*({u} + {v})^2 + (1 - c)*({u} - {v})^2)^2"),
        Some(chord_sq_base),
        &[
            (&format!("({u} + {v})^2"), r_eq),
            (&format!("-2*{u}*{v}*({u} + {v})^2"), cp.c_eq),
        ],
    )?;
    let chord_gap = b.sq_diff(r_s, rhs_chord, chord_sq);

    // 3. Add (r - c*(u+v))*w >= 0 to get (r - c*(u+v))*(x+y+z) - (1-c)*(u-v)^2 >= 0
    let extra_w = b.mul_nn(r_ge_cs, w_pos);
    Ok(b.add(chord_gap, extra_w))
}

fn build_5a2_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    let cp = lift_c_param(&b)?;
    let x_pos = b.assume(2);
    let y_pos = b.assume(3);
    let z_pos = b.assume(4);
    let sum_xyz = b.sum_all(&[x_pos, y_pos, z_pos])?;
    b.guard("x + y + z", sum_xyz)?;

    let g1 = append_pair_jensen_chord(&b, &cp, ("x", "y", x_pos, y_pos), z_pos, "rxy")?;
    let g2 = append_pair_jensen_chord(&b, &cp, ("y", "z", y_pos, z_pos), x_pos, "ryz")?;
    let g3 = append_pair_jensen_chord(&b, &cp, ("z", "x", z_pos, x_pos), y_pos, "rzx")?;
    let sum_core = b.sum_all(&[g1, g2, g3])?;

    let concl = if let Some((en, ed)) = loosen_eps {
        let sum_loose = b.add(b.scale_nn(ed, 1, sum_core), b.scale_pos(en, 1, sum_xyz));
        b.poly_id(
            &format!(
                "{ed}*((rxy + ryz + rzx)*(x + y + z) - 2*c*(x + y + z)^2 - (1 - c)*((x - y)^2 + (y - z)^2 + (z - x)^2)) + {en}*(x + y + z)"
            ),
            Some(sum_loose),
            &[],
        )?
    } else {
        b.poly_id(
            "(rxy + ryz + rzx)*(x + y + z) - 2*c*(x + y + z)^2 - (1 - c)*((x - y)^2 + (y - z)^2 + (z - x)^2)",
            Some(sum_core),
            &[],
        )?
    };
    Ok(b.build(concl))
}

fn build_5a2_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params = vec!["a".into()];
    let param_assumptions = vec![parse_relation("a > -1")?, parse_relation("a < 1")?];
    let vars = vec!["x".into(), "y".into(), "z".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("z > 0")?,
    ];
    let goal = parse_relation(
        "sqrt(x^2 + 2*a*x*y + y^2) + sqrt(y^2 + 2*a*y*z + z^2) + sqrt(z^2 + 2*a*z*x + x^2) >= \
         2*sqrt((1 + a)/2)*(x + y + z) + (1 - sqrt((1 + a)/2))*((x - y)^2 + (y - z)^2 + (z - x)^2)/(x + y + z)",
    )?;
    let bound_cert = build_5a2_bound_cert(None)?;

    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    wm.insert("z".into(), parse("1")?);

    let eq_cert = {
        let b = L0Builder::new();
        let cp = lift_c_param(&b)?;
        let rad1 = b.poly_id("1^2 + 2*a*1*1 + 1^2", Some(b.scale_pos(2, 1, cp.a_p1)), &[])?;
        let lr = b.add_lift("r", "1^2 + 2*a*1*1 + 1^2", rad1, 2)?;
        let r_pos = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr);
        let s3 = b.const_pos(3, 1);
        b.guard("1 + 1 + 1", s3)?;
        let r_sq = b.poly_id("r^2 - (2*c)^2", None, &[("1", r_eq), ("-2", cp.c_eq)])?;
        let r_eq_2c = b.div_pos(r_sq, b.add(r_pos, b.scale_pos(2, 1, cp.c_pos)), "r - 2*c")?;
        let concl = b.poly_id("9*r - 18*c", None, &[("9", r_eq_2c)])?;
        b.build(concl)
    };

    let thm_attained = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: param_assumptions.clone(),
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: goal.clone(),
        bound_cert: bound_cert.clone(),
        sharpness: SharpnessCert::Attained {
            witness_map: wm,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
            ],
            equality_cert: eq_cert,
        },
    };

    // BoundaryLimit along (1, t, t), 0 < t <= 1, q = 1, K = 12
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1")?);
    cm.insert("y".into(), parse("t")?);
    cm.insert("z".into(), parse("t")?);

    let squeeze_cert = {
        let b = L0Builder::new();
        let cp = lift_c_param(&b)?;
        let t_pos = b.assume(2);
        let om_t = b.assume(3);
        let one = b.const_pos(1, 1);

        let sq_1mt = b.square("1 - t")?;
        let rad1_raw = b.add(sq_1mt, b.scale_pos(2, 1, b.mul_pos(cp.a_p1, t_pos)));
        let rad1_pos = b.poly_id("1^2 + 2*a*1*t + t^2", Some(rad1_raw), &[])?;
        let lr1 = b.add_lift("r1", "1^2 + 2*a*1*t + t^2", rad1_pos, 2)?;
        let r1_pos = b.rad_nonneg(lr1);
        let r1_eq = b.rad_eq(lr1);

        let rad3_pos = b.poly_id("t^2 + 2*a*t*1 + 1^2", Some(rad1_raw), &[])?;
        let lr3 = b.add_lift("r3", "t^2 + 2*a*t*1 + 1^2", rad3_pos, 2)?;
        let r3_pos = b.rad_nonneg(lr3);
        let r3_eq = b.rad_eq(lr3);
        let r1_eq_r3 = b.div_pos(
            b.poly_id("r1^2 - r3^2", None, &[("1", r1_eq), ("-1", r3_eq)])?,
            b.add(r1_pos, r3_pos),
            "r1 - r3",
        )?;

        let t2 = b.mul_pos(t_pos, t_pos);
        let rad2_pos = b.poly_id(
            "t^2 + 2*a*t*t + t^2",
            Some(b.scale_pos(2, 1, b.mul_pos(cp.a_p1, t2))),
            &[],
        )?;
        let lr2 = b.add_lift("r2", "t^2 + 2*a*t*t + t^2", rad2_pos, 2)?;
        let r2_pos = b.rad_nonneg(lr2);
        let r2_eq = b.rad_eq(lr2);
        let r2_eq_2ct = b.div_pos(
            b.poly_id(
                "r2^2 - (2*c*t)^2",
                None,
                &[("1", r2_eq), ("-2*t^2", cp.c_eq)],
            )?,
            b.add(r2_pos, b.scale_pos(2, 1, b.mul_pos(cp.c_pos, t_pos))),
            "r2 - 2*c*t",
        )?;

        let den = b.add(one, b.scale_pos(2, 1, t_pos));
        b.guard("1 + t + t", den)?;

        // r1 <= 1 + t since (1+t)^2 - r1^2 = 2*(1-a)*t > 0
        let s_pos = b.add(one, t_pos);
        let sq_ub = b.poly_id(
            "(1 + t)^2 - r1^2",
            Some(b.scale_pos(2, 1, b.mul_pos(cp.one_m_a, t_pos))),
            &[("-1", r1_eq)],
        )?;
        let s_ge_r1 = b.sq_diff(s_pos, r1_pos, sq_ub);

        // 12*t*(1+2*t) - 2*(1-c)*t*(5+t) = 2*t*(1 + 11*t + 5*c + c*t) + ...
        // Better: 12*t*(1+2*t) - 2*(1-c)*t*(5+t)
        //   = 2*t*( (6 - 5*(1-c)) + (12 - (1-c))*t ) = 2*t*(1 + 5*c + (11 + c)*t) > 0!
        let part_poly = b.sum_all(&[
            one,
            b.scale_pos(5, 1, cp.c_pos),
            b.mul_pos(b.add(b.const_pos(11, 1), cp.c_pos), t_pos),
        ])?;
        let poly_margin = b.scale_pos(2, 1, b.mul_pos(t_pos, part_poly));
        let rad_margin = b.scale_pos(2, 1, b.mul_pos(s_ge_r1, den));
        let total_margin = b.add(rad_margin, poly_margin);
        let _ = om_t;

        let target = "12*t*(1 + t + t) - ((r1 + r2 + r3)*(1 + t + t) - 2*c*(1 + t + t)^2 - (1 - c)*((1 - t)^2 + (t - t)^2 + (t - 1)^2))";
        let concl = b.poly_id(
            target,
            Some(total_margin),
            &[("1 + 2*t", r1_eq_r3), ("-(1 + 2*t)", r2_eq_2ct)],
        )?;
        b.build(concl)
    };

    let thm_boundary = SharpParametricTheorem {
        params,
        param_assumptions,
        vars,
        state_assumptions,
        goal,
        bound_cert,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm,
            t_var: "t".into(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_single_assume(2),
                cert_single_assume(2),
            ],
            rate_k_expr: parse("12")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(12, 1),
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

// ============================================================================
// Theorem 5A3: Cyclic 3-Variable Sharp Quadratic-Form Radical Lower Bound
//   sum_cyc sqrt(x^2 + 2*a*x*y + y^2) >= sqrt(4*(x^2+y^2+z^2) + 2*(3*a+1)*(x*y+y*z+z*x))
// ============================================================================

fn build_5a3_leaf(
    b_y_nonneg: bool,
    b_z_nonneg: bool,
    b_x_nonneg: bool,
    loosen_eps: Option<(i64, i64)>,
) -> DynResult<ProofCert> {
    // Assumptions:
    //   0: a + 1 > 0
    //   1: 1 - a > 0
    //   2: x > 0
    //   3: y > 0
    //   4: z > 0
    //   5: sign of B_y = y^2 + a*y*(x + z) + x*z
    //   6: sign of B_z = z^2 + a*z*(y + x) + y*x
    //   7: sign of B_x = x^2 + a*x*(z + y) + z*y
    let b = L0Builder::new();
    let ap1 = b.assume(0);
    let oma = b.assume(1);
    let x_pos = b.assume(2);
    let y_pos = b.assume(3);
    let z_pos = b.assume(4);
    let s_by = b.assume(5);
    let s_bz = b.assume(6);
    let s_bx = b.assume(7);

    let one_m_a2 = b.mul_pos(ap1, oma);

    // Lift rxy, ryz, rzx
    let lift_pair = |b: &L0Builder,
                     u: &str,
                     v: &str,
                     u_p: usize,
                     v_p: usize,
                     name: &str|
     -> DynResult<(usize, usize)> {
        let sq = b.square(&format!("{u} - {v}"))?;
        let raw = b.add(sq, b.scale_pos(2, 1, b.mul_pos(ap1, b.mul_pos(u_p, v_p))));
        let rs = format!("{u}^2 + 2*a*{u}*{v} + {v}^2");
        let pos = b.poly_id(&rs, Some(raw), &[])?;
        let l = b.add_lift(name, &rs, pos, 2)?;
        Ok((b.rad_nonneg(l), b.rad_eq(l)))
    };
    let (rxy_p, rxy_eq) = lift_pair(&b, "x", "y", x_pos, y_pos, "rxy")?;
    let (ryz_p, ryz_eq) = lift_pair(&b, "y", "z", y_pos, z_pos, "ryz")?;
    let (rzx_p, rzx_eq) = lift_pair(&b, "z", "x", z_pos, x_pos, "rzx")?;

    // Lift rhs = sqrt(4*(x^2+y^2+z^2) + 2*(3*a+1)*(x*y+y*z+z*x))
    // Identity: 4*(x^2+y^2+z^2) + 2*(3*a+1)*(x*y+y*z+z*x)
    //         = 2*(1+a)*(x+y+z)^2 + (1-a)*((x-y)^2 + (y-z)^2 + (z-x)^2) > 0
    let s_xyz = b.sum_all(&[x_pos, y_pos, z_pos])?;
    let s_xyz2 = b.mul_pos(s_xyz, s_xyz);
    let sq_sum = b.sum_all(&[b.square("x - y")?, b.square("y - z")?, b.square("z - x")?])?;
    let rhs_rad_raw = b.add(
        b.scale_pos(2, 1, b.mul_pos(ap1, s_xyz2)),
        b.mul_nn(oma, sq_sum),
    );
    let rhs_rad_str = "4*(x^2 + y^2 + z^2) + 2*(3*a + 1)*(x*y + y*z + z*x)";
    let rhs_rad_pos = b.poly_id(rhs_rad_str, Some(rhs_rad_raw), &[])?;
    let l_rhs = b.add_lift("rr", rhs_rad_str, rhs_rad_pos, 2)?;
    let rr_p = b.rad_nonneg(l_rhs);
    let rr_eq = b.rad_eq(l_rhs);

    // For each cyclic pair, prove r_1*r_2 - B >= 0
    let prove_prod_ge = |b: &L0Builder,
                         r1_p: usize,
                         r1_eq: usize,
                         r2_p: usize,
                         r2_eq: usize,
                         r1_n: &str,
                         r2_n: &str,
                         r1_rad: &str,
                         _r2_rad: &str,
                         b_str: &str,
                         mid_var: &str,
                         other1: &str,
                         other2: &str,
                         sign_step: usize,
                         is_nonneg: bool|
     -> DynResult<usize> {
        let prod = b.mul_pos(r1_p, r2_p);
        if is_nonneg {
            let sq_term = b.square(&format!("{mid_var}*({other1} - {other2})"))?;
            let sq_rhs = b.mul_nn(one_m_a2, sq_term);
            // r1^2*r2^2 - B^2 = (r1^2 - r1_rad)*r2^2 + r1_rad*(r2^2 - r2_rad) + (1-a^2)*mid^2*(other1-other2)^2
            let sq_diff_step = b.poly_id(
                &format!("({r1_n}*{r2_n})^2 - ({b_str})^2"),
                Some(sq_rhs),
                &[(&format!("{r2_n}^2"), r1_eq), (r1_rad, r2_eq)],
            )?;
            Ok(b.sq_diff(prod, sign_step, sq_diff_step))
        } else {
            let sum = b.add(prod, sign_step);
            b.poly_id(&format!("{r1_n}*{r2_n} - ({b_str})"), Some(sum), &[])
        }
    };

    let g_y = prove_prod_ge(
        &b,
        rxy_p,
        rxy_eq,
        ryz_p,
        ryz_eq,
        "rxy",
        "ryz",
        "x^2 + 2*a*x*y + y^2",
        "y^2 + 2*a*y*z + z^2",
        "y^2 + a*y*(x + z) + x*z",
        "y",
        "x",
        "z",
        s_by,
        b_y_nonneg,
    )?;
    let g_z = prove_prod_ge(
        &b,
        ryz_p,
        ryz_eq,
        rzx_p,
        rzx_eq,
        "ryz",
        "rzx",
        "y^2 + 2*a*y*z + z^2",
        "z^2 + 2*a*z*x + x^2",
        "z^2 + a*z*(y + x) + y*x",
        "z",
        "y",
        "x",
        s_bz,
        b_z_nonneg,
    )?;
    let g_x = prove_prod_ge(
        &b,
        rzx_p,
        rzx_eq,
        rxy_p,
        rxy_eq,
        "rzx",
        "rxy",
        "z^2 + 2*a*z*x + x^2",
        "x^2 + 2*a*x*y + y^2",
        "x^2 + a*x*(z + y) + z*y",
        "x",
        "z",
        "y",
        s_bx,
        b_x_nonneg,
    )?;

    let sum_prods = b.sum_all(&[g_y, g_z, g_x])?;
    let two_sum = b.scale_nn(2, 1, sum_prods);
    let sq_goal = b.poly_id(
        "(rxy + ryz + rzx)^2 - rr^2",
        Some(two_sum),
        &[("1", rxy_eq), ("1", ryz_eq), ("1", rzx_eq), ("-1", rr_eq)],
    )?;
    let lhs_sum = b.sum_all(&[rxy_p, ryz_p, rzx_p])?;
    let core = b.sq_diff(lhs_sum, rr_p, sq_goal);

    let concl = if let Some((en, ed)) = loosen_eps {
        let loose = b.add(b.scale_nn(ed, 1, core), b.const_pos(en, 1));
        b.poly_id(
            &format!("{ed}*(rxy + ryz + rzx - rr) + {en}"),
            Some(loose),
            &[],
        )?
    } else {
        b.poly_id("rxy + ryz + rzx - rr", Some(core), &[])?
    };
    Ok(b.build(concl))
}

fn build_5a3_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let build_level2 = |by: bool, bz: bool| -> DynResult<ProofCert> {
        let pos = build_5a3_leaf(by, bz, true, loosen_eps)?;
        let neg = build_5a3_leaf(by, bz, false, loosen_eps)?;
        cert_case_split("x^2 + a*x*(z + y) + z*y", pos, neg)
    };
    let build_level1 = |by: bool| -> DynResult<ProofCert> {
        let pos = build_level2(by, true)?;
        let neg = build_level2(by, false)?;
        cert_case_split("z^2 + a*z*(y + x) + y*x", pos, neg)
    };
    cert_case_split(
        "y^2 + a*y*(x + z) + x*z",
        build_level1(true)?,
        build_level1(false)?,
    )
}

fn build_5a3_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params = vec!["a".into()];
    let param_assumptions = vec![parse_relation("a > -1")?, parse_relation("a < 1")?];
    let vars = vec!["x".into(), "y".into(), "z".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("z > 0")?,
    ];
    let goal = parse_relation(
        "sqrt(x^2 + 2*a*x*y + y^2) + sqrt(y^2 + 2*a*y*z + z^2) + sqrt(z^2 + 2*a*z*x + x^2) >= \
         sqrt(4*(x^2 + y^2 + z^2) + 2*(3*a + 1)*(x*y + y*z + z*x))",
    )?;
    let bound_cert = build_5a3_bound_cert(None)?;

    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    wm.insert("z".into(), parse("1")?);

    let eq_cert = {
        let b = L0Builder::new();
        let ap1 = b.assume(0);
        let rad1 = b.poly_id("1^2 + 2*a*1*1 + 1^2", Some(b.scale_pos(2, 1, ap1)), &[])?;
        let lr1 = b.add_lift("r1", "1^2 + 2*a*1*1 + 1^2", rad1, 2)?;
        let r1_p = b.rad_nonneg(lr1);
        let r1_eq = b.rad_eq(lr1);

        let rad_rr = b.poly_id(
            "4*(1^2 + 1^2 + 1^2) + 2*(3*a + 1)*(1*1 + 1*1 + 1*1)",
            Some(b.scale_pos(18, 1, ap1)),
            &[],
        )?;
        let lrr = b.add_lift(
            "rr",
            "4*(1^2 + 1^2 + 1^2) + 2*(3*a + 1)*(1*1 + 1*1 + 1*1)",
            rad_rr,
            2,
        )?;
        let rr_p = b.rad_nonneg(lrr);
        let rr_eq = b.rad_eq(lrr);

        let sq_zero = b.poly_id("(3*r1)^2 - rr^2", None, &[("9", r1_eq), ("-1", rr_eq)])?;
        let concl = b.div_pos(sq_zero, b.add(b.scale_pos(3, 1, r1_p), rr_p), "3*r1 - rr")?;
        b.build(concl)
    };

    let thm_attained = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: param_assumptions.clone(),
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: goal.clone(),
        bound_cert: bound_cert.clone(),
        sharpness: SharpnessCert::Attained {
            witness_map: wm,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
            ],
            equality_cert: eq_cert,
        },
    };

    // BoundaryLimit along (1, t, t), 0 < t <= 1, q = 1, K = 6
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1")?);
    cm.insert("y".into(), parse("t")?);
    cm.insert("z".into(), parse("t")?);

    let squeeze_cert = {
        let b = L0Builder::new();
        let ap1 = b.assume(0);
        let oma = b.assume(1);
        let t_pos = b.assume(2);
        let om_t = b.assume(3);
        let one = b.const_pos(1, 1);
        let t2 = b.mul_pos(t_pos, t_pos);
        let sq_1mt = b.square("1 - t")?;

        let rad1_raw = b.add(sq_1mt, b.scale_pos(2, 1, b.mul_pos(ap1, t_pos)));
        let r1_rad = b.poly_id("1^2 + 2*a*1*t + t^2", Some(rad1_raw), &[])?;
        let lr1 = b.add_lift("r1", "1^2 + 2*a*1*t + t^2", r1_rad, 2)?;
        let r1_p = b.rad_nonneg(lr1);
        let r1_eq = b.rad_eq(lr1);

        let r3_rad = b.poly_id("t^2 + 2*a*t*1 + 1^2", Some(rad1_raw), &[])?;
        let lr3 = b.add_lift("r3", "t^2 + 2*a*t*1 + 1^2", r3_rad, 2)?;
        let r3_p = b.rad_nonneg(lr3);
        let r3_eq = b.rad_eq(lr3);
        let r1_eq_r3 = b.div_pos(
            b.poly_id("r1^2 - r3^2", None, &[("1", r1_eq), ("-1", r3_eq)])?,
            b.add(r1_p, r3_p),
            "r1 - r3",
        )?;

        let r2_rad = b.poly_id(
            "t^2 + 2*a*t*t + t^2",
            Some(b.scale_pos(2, 1, b.mul_pos(ap1, t2))),
            &[],
        )?;
        let lr2 = b.add_lift("r2", "t^2 + 2*a*t*t + t^2", r2_rad, 2)?;
        let r2_p = b.rad_nonneg(lr2);
        let r2_eq = b.rad_eq(lr2);

        // rr = sqrt(4*(1^2+t^2+t^2) + 2*(3*a+1)*(1*t + t*t + t*1))
        // Identity: rr^2 = 4*(1-t)^2 + 6*(a+1)*(2*t + t^2) > 0
        let two_t_p_t2 = b.add(b.scale_pos(2, 1, t_pos), t2);
        let extra_rr = b.scale_pos(6, 1, b.mul_pos(ap1, two_t_p_t2));
        let rr_rad_raw = b.add(b.scale_nn(4, 1, sq_1mt), extra_rr);
        let rr_rad_str = "4*(1^2 + t^2 + t^2) + 2*(3*a + 1)*(1*t + t*t + t*1)";
        let rr_rad = b.poly_id(rr_rad_str, Some(rr_rad_raw), &[])?;
        let lrr = b.add_lift("rr", rr_rad_str, rr_rad, 2)?;
        let rr_p = b.rad_nonneg(lrr);
        let rr_eq = b.rad_eq(lrr);

        // 1. r1 <= 1 + t
        let s_pos = b.add(one, t_pos);
        let s_ge_r1 = b.sq_diff(
            s_pos,
            r1_p,
            b.poly_id(
                "(1 + t)^2 - r1^2",
                Some(b.scale_pos(2, 1, b.mul_pos(oma, t_pos))),
                &[("-1", r1_eq)],
            )?,
        );
        // 2. r2 <= 2*t since (2*t)^2 - r2^2 = 2*(1 - a)*t^2 > 0
        let two_t = b.scale_pos(2, 1, t_pos);
        let two_t_ge_r2 = b.sq_diff(
            two_t,
            r2_p,
            b.poly_id(
                "(2*t)^2 - r2^2",
                Some(b.scale_pos(2, 1, b.mul_pos(oma, t2))),
                &[("-1", r2_eq)],
            )?,
        );
        // 3. rr >= 2*(1 - t) since rr^2 - (2*(1-t))^2 = 6*(a+1)*(2*t + t^2) > 0
        let two_omt = b.scale_nn(2, 1, om_t);
        let rr_ge_2omt = b.sq_diff(
            rr_p,
            two_omt,
            b.poly_id("rr^2 - (2*(1 - t))^2", Some(extra_rr), &[("1", rr_eq)])?,
        );

        let sum = b.sum_all(&[b.scale_pos(2, 1, s_ge_r1), two_t_ge_r2, rr_ge_2omt])?;
        let concl = b.poly_id("6*t - (r1 + r2 + r3 - rr)", Some(sum), &[("1", r1_eq_r3)])?;
        b.build(concl)
    };

    let thm_boundary = SharpParametricTheorem {
        params,
        param_assumptions,
        vars,
        state_assumptions,
        goal,
        bound_cert,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm,
            t_var: "t".into(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_single_assume(2),
                cert_single_assume(2),
            ],
            rate_k_expr: parse("6")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(6, 1),
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

// ============================================================================
// Theorem 5A4: Exact Rationalized `a = -1/2` Cyclic `[2/2]` Hermite–Padé Bound
//   sum_cyc sqrt(x^2 - x*y + y^2) >=
//     sum_cyc (x+y)*(6*x^4 - 3*x^3*y + 10*x^2*y^2 - 3*x*y^3 + 6*y^4)
//             / (2*(3*x^4 + 3*x^3*y + 4*x^2*y^2 + 3*x*y^3 + 3*y^4))
// ============================================================================

fn append_pair_5a4(
    b: &L0Builder,
    u: &str,
    v: &str,
    u_pos: usize,
    v_pos: usize,
    r_name: &str,
) -> DynResult<(usize, usize, String, String)> {
    let sq_uv = b.square(&format!("{u} - {v}"))?;
    let uv = b.mul_pos(u_pos, v_pos);
    let rad_raw = b.add(sq_uv, uv);
    let rad_str = format!("{u}^2 - {u}*{v} + {v}^2");
    let rad_pos = b.poly_id(&rad_str, Some(rad_raw), &[])?;
    let lr = b.add_lift(r_name, &rad_str, rad_pos, 2)?;
    let r_pos = b.rad_nonneg(lr);
    let r_eq = b.rad_eq(lr);

    let u2 = b.mul_pos(u_pos, u_pos);
    let v2 = b.mul_pos(v_pos, v_pos);
    let u3 = b.mul_pos(u2, u_pos);
    let v3 = b.mul_pos(v2, v_pos);
    let u4 = b.mul_pos(u2, u2);
    let v4 = b.mul_pos(v2, v2);
    let u3v = b.mul_pos(u3, v_pos);
    let uv3 = b.mul_pos(u_pos, v3);
    let u2v2 = b.mul_pos(u2, v2);

    let d_inner = b.sum_all(&[
        b.scale_pos(3, 1, u4),
        b.scale_pos(3, 1, u3v),
        b.scale_pos(4, 1, u2v2),
        b.scale_pos(3, 1, uv3),
        b.scale_pos(3, 1, v4),
    ])?;
    let den_pos = b.scale_pos(2, 1, d_inner);
    let den_str = format!("2*(3*{u}^4 + 3*{u}^3*{v} + 4*{u}^2*{v}^2 + 3*{u}*{v}^3 + 3*{v}^4)");
    b.guard(&den_str, den_pos)?;

    // Numerator: (u+v)*(6*u^4 - 3*u^3*v + 10*u^2*v^2 - 3*u*v^3 + 6*v^4)
    // Note: 6*u^4 - 3*u^3*v + 10*u^2*v^2 - 3*u*v^3 + 6*v^4
    //     = 3*(u^2 - u*v/2)^2 + 3*(v^2 - u*v/2)^2 + 3*(u^4 + v^4) + (17/2)*u^2*v^2 > 0
    // Simpler: 3*(u - v)^2*(u^2 + v^2) + 3*(u^4 + v^4) + 3*u*v*(u - v)^2 + 10*u^2*v^2
    // Wait: 3*(u^4 - 2*u^3*v + 2*u^2*v^2 - 2*u*v^3 + v^4) + 3*u^4 + 3*v^4 + 3*u^3*v - 6*u^2*v^2 + 3*u*v^3 + 10*u^2*v^2
    //     = 6*u^4 - 3*u^3*v + 10*u^2*v^2 - 3*u*v^3 + 6*v^4! EXACT!
    let sum_u2_v2 = b.add(u2, v2);
    let n_inner_raw = b.sum_all(&[
        b.scale_nn(3, 1, b.mul_nn(sq_uv, sum_u2_v2)),
        b.scale_pos(3, 1, b.add(u4, v4)),
        b.scale_nn(3, 1, b.mul_nn(uv, sq_uv)),
        b.scale_pos(10, 1, u2v2),
    ])?;
    let n_inner = b.poly_id(
        &format!("6*{u}^4 - 3*{u}^3*{v} + 10*{u}^2*{v}^2 - 3*{u}*{v}^3 + 6*{v}^4"),
        Some(n_inner_raw),
        &[],
    )?;
    let num_pos = b.mul_pos(b.add(u_pos, v_pos), n_inner);
    let num_str =
        format!("({u} + {v})*(6*{u}^4 - 3*{u}^3*{v} + 10*{u}^2*{v}^2 - 3*{u}*{v}^3 + 6*{v}^4)");

    let r_den = b.mul_pos(r_pos, den_pos);
    let rem_sq = b.square(&format!("{u}*{v}*({u} - {v})^3"))?;
    let rem3 = b.scale_nn(3, 1, rem_sq);
    let sq_diff_step = b.poly_id(
        &format!("({r_name}*({den_str}))^2 - ({num_str})^2"),
        Some(rem3),
        &[(&format!("({den_str})^2"), r_eq)],
    )?;
    let gap = b.sq_diff(r_den, num_pos, sq_diff_step);
    Ok((den_pos, gap, den_str, num_str))
}

fn build_5a4_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    let x_pos = b.assume(0);
    let y_pos = b.assume(1);
    let z_pos = b.assume(2);

    let (d_xy, g_xy, d_xy_s, n_xy_s) = append_pair_5a4(&b, "x", "y", x_pos, y_pos, "rxy")?;
    let (d_yz, g_yz, d_yz_s, n_yz_s) = append_pair_5a4(&b, "y", "z", y_pos, z_pos, "ryz")?;
    let (d_zx, g_zx, d_zx_s, n_zx_s) = append_pair_5a4(&b, "z", "x", z_pos, x_pos, "rzx")?;

    let d_yz_zx = b.mul_pos(d_yz, d_zx);
    let d_zx_xy = b.mul_pos(d_zx, d_xy);
    let d_xy_yz = b.mul_pos(d_xy, d_yz);

    let sum_core = b.sum_all(&[
        b.mul_nn(g_xy, d_yz_zx),
        b.mul_nn(g_yz, d_zx_xy),
        b.mul_nn(g_zx, d_xy_yz),
    ])?;

    let core_str = format!(
        "(rxy*({d_xy_s}) - ({n_xy_s}))*({d_yz_s})*({d_zx_s}) + (ryz*({d_yz_s}) - ({n_yz_s}))*({d_zx_s})*({d_xy_s}) + (rzx*({d_zx_s}) - ({n_zx_s}))*({d_xy_s})*({d_yz_s})"
    );
    let concl = if let Some((en, ed)) = loosen_eps {
        let d_all = b.mul_pos(d_xy, d_yz_zx);
        let sum_loose = b.add(b.scale_nn(ed, 1, sum_core), b.scale_pos(en, 1, d_all));
        b.poly_id(
            &format!("{ed}*({core_str}) + {en}*({d_xy_s})*({d_yz_s})*({d_zx_s})"),
            Some(sum_loose),
            &[],
        )?
    } else {
        b.poly_id(&core_str, Some(sum_core), &[])?
    };
    Ok(b.build(concl))
}

fn build_5a4_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params: Vec<String> = vec![];
    let param_assumptions: Vec<Relation> = vec![];
    let vars = vec!["x".into(), "y".into(), "z".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("z > 0")?,
    ];
    let goal = parse_relation(
        "sqrt(x^2 - x*y + y^2) + sqrt(y^2 - y*z + z^2) + sqrt(z^2 - z*x + x^2) >= \
         (x + y)*(6*x^4 - 3*x^3*y + 10*x^2*y^2 - 3*x*y^3 + 6*y^4)/(2*(3*x^4 + 3*x^3*y + 4*x^2*y^2 + 3*x*y^3 + 3*y^4)) + \
         (y + z)*(6*y^4 - 3*y^3*z + 10*y^2*z^2 - 3*y*z^3 + 6*z^4)/(2*(3*y^4 + 3*y^3*z + 4*y^2*z^2 + 3*y*z^3 + 3*z^4)) + \
         (z + x)*(6*z^4 - 3*z^3*x + 10*z^2*x^2 - 3*z*x^3 + 6*x^4)/(2*(3*z^4 + 3*z^3*x + 4*z^2*x^2 + 3*z*x^3 + 3*x^4))",
    )?;
    let bound_cert = build_5a4_bound_cert(None)?;

    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    wm.insert("z".into(), parse("1")?);

    let eq_cert = {
        let b = L0Builder::new();
        let one = b.const_pos(1, 1);
        let rad1 = b.poly_id("1^2 - 1*1 + 1^2", Some(one), &[])?;
        let lr = b.add_lift("r", "1^2 - 1*1 + 1^2", rad1, 2)?;
        let r_p = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr);
        let r_eq_1 = b.div_pos(
            b.poly_id("r^2 - 1", None, &[("1", r_eq)])?,
            b.add(r_p, one),
            "r - 1",
        )?;
        let concl = b.poly_id("96*r - 96", None, &[("96", r_eq_1)])?;
        b.build(concl)
    };

    let thm_attained = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: param_assumptions.clone(),
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: goal.clone(),
        bound_cert: bound_cert.clone(),
        sharpness: SharpnessCert::Attained {
            witness_map: wm,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
            ],
            equality_cert: eq_cert,
        },
    };

    // BoundaryLimit along (1, t, t), 0 < t <= 1, q = 2, K = 1
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1")?);
    cm.insert("y".into(), parse("t")?);
    cm.insert("z".into(), parse("t")?);

    let squeeze_cert = {
        let b = L0Builder::new();
        let t_pos = b.assume(0);
        let om_t = b.assume(1);
        let one = b.const_pos(1, 1);
        let t2 = b.mul_pos(t_pos, t_pos);
        let t3 = b.mul_pos(t2, t_pos);
        let t4 = b.mul_pos(t2, t2);
        let sq_1mt = b.square("1 - t")?;

        let r1_rad = b.poly_id("1^2 - 1*t + t^2", Some(b.add(sq_1mt, t_pos)), &[])?;
        let lr1 = b.add_lift("r1", "1^2 - 1*t + t^2", r1_rad, 2)?;
        let r1_p = b.rad_nonneg(lr1);
        let r1_eq = b.rad_eq(lr1);

        let r3_rad = b.poly_id("t^2 - t*1 + 1^2", Some(b.add(sq_1mt, t_pos)), &[])?;
        let lr3 = b.add_lift("r3", "t^2 - t*1 + 1^2", r3_rad, 2)?;
        let r3_p = b.rad_nonneg(lr3);
        let r3_eq = b.rad_eq(lr3);
        let r1_eq_r3 = b.div_pos(
            b.poly_id("r1^2 - r3^2", None, &[("1", r1_eq), ("-1", r3_eq)])?,
            b.add(r1_p, r3_p),
            "r1 - r3",
        )?;

        let r2_rad = b.poly_id("t^2 - t*t + t^2", Some(t2), &[])?;
        let lr2 = b.add_lift("r2", "t^2 - t*t + t^2", r2_rad, 2)?;
        let r2_p = b.rad_nonneg(lr2);
        let r2_eq = b.rad_eq(lr2);
        let r2_eq_t = b.div_pos(
            b.poly_id("r2^2 - t^2", None, &[("1", r2_eq)])?,
            b.add(r2_p, t_pos),
            "r2 - t",
        )?;

        let d1_inner = b.sum_all(&[
            b.const_pos(3, 1),
            b.scale_pos(3, 1, t_pos),
            b.scale_pos(4, 1, t2),
            b.scale_pos(3, 1, t3),
            b.scale_pos(3, 1, t4),
        ])?;
        let d1_pos = b.scale_pos(2, 1, d1_inner);
        let d1_s = "2*(3*1^4 + 3*1^3*t + 4*1^2*t^2 + 3*1*t^3 + 3*t^4)";
        let d3_s = "2*(3*t^4 + 3*t^3*1 + 4*t^2*1^2 + 3*t*1^3 + 3*1^4)";
        let d2_s = "2*(3*t^4 + 3*t^3*t + 4*t^2*t^2 + 3*t*t^3 + 3*t^4)";
        b.guard(d1_s, d1_pos)?;
        let d3_pos = b.poly_id(d3_s, Some(d1_pos), &[])?;
        b.guard(d3_s, d3_pos)?;
        let d2_pos = b.poly_id(d2_s, Some(b.scale_pos(32, 1, t4)), &[])?;
        b.guard(d2_s, d2_pos)?;

        // Prove single pair gap: r1*d1 - n1 <= (1/2)*t^2*d1
        // i.e., (2*n1 + t^2*d1)^2 - (2*r1*d1)^2 >= 0
        // = 4*(n1^2 - r1^2*d1^2) + 4*t^2*n1*d1 + t^4*d1^2
        // = -12*t^2*(1-t)^6 + 4*t^2*n1*d1 + t^4*d1^2
        // Notice n1 = (1+t)*(6 - 3*t + 10*t^2 - 3*t^3 + 6*t^4) = 6 + 3*t + 7*t^2 + 7*t^3 + 3*t^4 + 6*t^5 >= 6
        // and d1 >= 6, so 4*n1*d1 >= 144 > 12 >= 12*(1-t)^6!
        let n1_s = "(1 + t)*(6*1^4 - 3*1^3*t + 10*1^2*t^2 - 3*1*t^3 + 6*t^4)";
        let n3_s = "(t + 1)*(6*t^4 - 3*t^3*1 + 10*t^2*1^2 - 3*t*1^3 + 6*1^4)";
        let n2_s = "(t + t)*(6*t^4 - 3*t^3*t + 10*t^2*t^2 - 3*t*t^3 + 6*t^4)";
        let t5 = b.mul_pos(t4, t_pos);
        let n1_extra = b.sum_all(&[
            b.scale_pos(3, 1, t_pos),
            b.scale_pos(7, 1, t2),
            b.scale_pos(7, 1, t3),
            b.scale_pos(3, 1, t4),
            b.scale_pos(6, 1, t5),
        ])?;
        let n1_pos = b.poly_id(n1_s, Some(b.add(b.const_pos(6, 1), n1_extra)), &[])?;
        let d1_extra = b.scale_pos(
            2,
            1,
            b.sum_all(&[
                b.scale_pos(3, 1, t_pos),
                b.scale_pos(4, 1, t2),
                b.scale_pos(3, 1, t3),
                b.scale_pos(3, 1, t4),
            ])?,
        );
        // 4*n1*d1 - 12*(1-t)^6 = 4*(6 + n1_extra)*(6 + d1_extra) - 12*(1-t)^6
        //   = 132 + 12*(1 - (1-t)^6) + 24*n1_extra + 24*d1_extra + 4*n1_extra*d1_extra > 0!
        // Since 1 - (1-t)^6 = t*(1 + (1-t) + ... + (1-t)^5) >= 0:
        let om_t2 = b.mul_nn(om_t, om_t);
        let om_t3 = b.mul_nn(om_t2, om_t);
        let om_t4 = b.mul_nn(om_t2, om_t2);
        let om_t5 = b.mul_nn(om_t4, om_t);
        let geom_sum = b.sum_all(&[one, om_t, om_t2, om_t3, om_t4, om_t5])?;
        let one_m_omt6 = b.mul_nn(t_pos, geom_sum);
        let mid_pos = b.sum_all(&[
            b.const_pos(132, 1),
            b.scale_nn(12, 1, one_m_omt6),
            b.scale_pos(24, 1, n1_extra),
            b.scale_pos(24, 1, d1_extra),
            b.scale_pos(4, 1, b.mul_pos(n1_extra, d1_extra)),
        ])?;
        let sq_base = b.add(
            b.mul_pos(t2, mid_pos),
            b.mul_pos(t4, b.mul_pos(d1_pos, d1_pos)),
        );
        let lhs_nn = b.add(b.scale_pos(2, 1, n1_pos), b.mul_pos(t2, d1_pos));
        let rhs_nn = b.scale_pos(2, 1, b.mul_pos(r1_p, d1_pos));
        let sq_diff_step = b.poly_id(
            &format!("(2*({n1_s}) + t^2*({d1_s}))^2 - (2*r1*({d1_s}))^2"),
            Some(sq_base),
            &[(&format!("-4*({d1_s})^2"), r1_eq)],
        )?;
        let single_2 = b.sq_diff(lhs_nn, rhs_nn, sq_diff_step); // t^2*d1 - 2*(r1*d1 - n1) >= 0!

        // Multiply single_2 by d2*d3 directly: gives t^2*d1*d2*d3 - 2*(r1*d1 - n1)*d2*d3 >= 0!
        let full_base = b.mul_nn(single_2, b.mul_pos(d2_pos, d3_pos));
        let target = format!(
            "t^2*({d1_s})*({d2_s})*({d3_s}) - ((r1*({d1_s}) - ({n1_s}))*({d2_s})*({d3_s}) + (r2*({d2_s}) - ({n2_s}))*({d1_s})*({d3_s}) + (r3*({d3_s}) - ({n3_s}))*({d1_s})*({d2_s}))"
        );
        let concl = b.poly_id(
            &target,
            Some(full_base),
            &[
                (&format!("({d1_s})*({d2_s})*({d3_s})"), r1_eq_r3),
                (&format!("-({d1_s})*({d2_s})*({d3_s})"), r2_eq_t),
            ],
        )?;
        b.build(concl)
    };

    let thm_boundary = SharpParametricTheorem {
        params,
        param_assumptions,
        vars,
        state_assumptions,
        goal,
        bound_cert,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm,
            t_var: "t".into(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_single_assume(0),
                cert_single_assume(0),
            ],
            rate_k_expr: parse("1")?,
            rate_power_q: 2,
            k_pos_cert: cert_const_pos(1, 1),
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

// ============================================================================
// FAMILY 5B: Asymmetric 2-Variable Homogeneous & Cyclic 3-Variable Rational Envelopes
// ============================================================================

// Theorem 5B1:
//   F_{a,b}(x, y) = x^2/(x^2 + a*x*y + b*y^2) + y^2/(y^2 + a*y*x + b*x^2)
//   Global domain: a > 0, b > 0; state: x > 0, y > 0.
//   Exact exhaustive binary split at `a^2 + 3*a*b + 4*b^2` vs `a + 4*b`:
//   - Regime 1 (`a^2 + 3*a*b + 4*b^2 >= a + 4*b`): >= 2/(1 + a + b), Attained at (1, 1).
//   - Regime 2 (`a^2 + 3*a*b + 4*b^2 < a + 4*b`):
//       >= (1 - 3*b + sqrt((1 + b)^2 - a^2))/((1 - b)*(1 - b + sqrt((1 + b)^2 - a^2))),
//       Attained at exact asymmetric interior double-root contact (x*(a,b), 2*a*b).
fn build_5b1_r1_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: a > 0, 1: b > 0, 2: a^2 + 3*a*b + 4*b^2 - a - 4*b >= 0, 3: x > 0, 4: y > 0
    let b = L0Builder::new();
    let a_p = b.assume(0);
    let b_p = b.assume(1);
    let c0_nn = b.assume(2);
    let x_p = b.assume(3);
    let y_p = b.assume(4);
    let one = b.const_pos(1, 1);

    let x2 = b.mul_pos(x_p, x_p);
    let y2 = b.mul_pos(y_p, y_p);
    let xy = b.mul_pos(x_p, y_p);
    let d1 = b.sum_all(&[x2, b.mul_pos(a_p, xy), b.mul_pos(b_p, y2)])?;
    let d2 = b.sum_all(&[y2, b.mul_pos(a_p, xy), b.mul_pos(b_p, x2)])?;
    let d3 = b.sum_all(&[one, a_p, b_p])?;
    b.guard("x^2 + a*x*y + b*y^2", d1)?;
    b.guard("y^2 + a*y*x + b*x^2", d2)?;
    b.guard("1 + a + b", d3)?;

    // Prove a + b - 1 > 0 via (a + 4*b)*(a + b - 1) = c0 + 2*a*b > 0
    let a_p_4b = b.add(a_p, b.scale_pos(4, 1, b_p));
    let prod_abm1 = b.add(c0_nn, b.scale_pos(2, 1, b.mul_pos(a_p, b_p)));
    let prod_abm1_id = b.poly_id("(a + 4*b)*(a + b - 1)", Some(prod_abm1), &[])?;
    let abm1_pos = b.div_pos(prod_abm1_id, a_p_4b, "a + b - 1")?;

    // Identity:
    //   (x^2*d2 + y^2*d1)*(1 + a + b) - 2*d1*d2
    //   = (x - y)^2 * ( b*(a + b - 1)*(x - y)^2 + (a^2 + 3*a*b + 4*b^2 - a - 4*b)*x*y ) >= 0!
    let sq_xy = b.square("x - y")?;
    let term1 = b.mul_nn(b.mul_pos(b_p, abm1_pos), b.mul_nn(sq_xy, sq_xy));
    let term2 = b.mul_nn(c0_nn, b.mul_nn(sq_xy, xy));
    let core = b.add(term1, term2);

    let base_str = "(x^2*(y^2 + a*y*x + b*x^2) + y^2*(x^2 + a*x*y + b*y^2))*(1 + a + b) - 2*(x^2 + a*x*y + b*y^2)*(y^2 + a*y*x + b*x^2)";
    let concl = if let Some((en, ed)) = loosen_eps {
        let d_all = b.mul_pos(d3, b.mul_pos(d1, d2));
        let loose = b.add(b.scale_nn(ed, 1, core), b.scale_pos(en, 1, d_all));
        b.poly_id(
            &format!(
                "{ed}*({base_str}) + {en}*(1 + a + b)*(x^2 + a*x*y + b*y^2)*(y^2 + a*y*x + b*x^2)"
            ),
            Some(loose),
            &[],
        )?
    } else {
        b.poly_id(base_str, Some(core), &[])?
    };
    Ok(b.build(concl))
}

struct Regime2Params {
    a_p: usize,
    b_p: usize,
    d_pos: usize,
    omb_p: usize,
    opb_ma_p: usize,
    s_pos: usize,
    s_eq: usize,
    opb_ms_p: usize,
    omb_ps_p: usize,
}

/// Lift `s = sqrt((1 + b)^2 - a^2)` and prove `1 - b > 0`, `1 + b - a > 0`, `1 + b - s > 0`,
/// `1 - b + s > 0` from `Assume(0): a > 0`, `Assume(1): b > 0`,
/// `Assume(2): a + 4*b - (a^2 + 3*a*b + 4*b^2) > 0`.
fn lift_5b1_r2_params(b: &L0Builder) -> DynResult<Regime2Params> {
    let a_p = b.assume(0);
    let b_p = b.assume(1);
    let d_pos = b.assume(2);
    let one = b.const_pos(1, 1);

    let a_p_4b = b.add(a_p, b.scale_pos(4, 1, b_p));
    let a2 = b.mul_pos(a_p, a_p);
    let b2 = b.mul_pos(b_p, b_p);
    let ab = b.mul_pos(a_p, b_p);

    // (1 - b)*(a + 4*b) = D + a^2 + 2*a*b > 0
    let prod_omb = b.poly_id(
        "(1 - b)*(a + 4*b)",
        Some(b.sum_all(&[d_pos, a2, b.scale_pos(2, 1, ab)])?),
        &[],
    )?;
    let omb_p = b.div_pos(prod_omb, a_p_4b, "1 - b")?;

    // (1 + b - a)*(a + 4*b) = D + 8*b^2 > 0
    let prod_opb_ma = b.poly_id(
        "(1 + b - a)*(a + 4*b)",
        Some(b.add(d_pos, b.scale_pos(8, 1, b2))),
        &[],
    )?;
    let opb_ma_p = b.div_pos(prod_opb_ma, a_p_4b, "1 + b - a")?;

    let opb = b.add(one, b_p);
    let opb_pa = b.add(opb, a_p);
    let rad_s_pos = b.poly_id("(1 + b)^2 - a^2", Some(b.mul_pos(opb_ma_p, opb_pa)), &[])?;
    let ls = b.add_lift("s", "(1 + b)^2 - a^2", rad_s_pos, 2)?;
    let s_pos = b.rad_nonneg(ls);
    let s_eq = b.rad_eq(ls);

    // 1 + b - s > 0 since (1 + b)^2 - s^2 = a^2 > 0
    let opb_ms_sq = b.poly_id("(1 + b)^2 - s^2", Some(a2), &[("-1", s_eq)])?;
    let opb_ms_p = b.sq_diff(opb, s_pos, opb_ms_sq);
    let omb_ps_p = b.add(omb_p, s_pos);

    Ok(Regime2Params {
        a_p,
        b_p,
        d_pos,
        omb_p,
        opb_ma_p,
        s_pos,
        s_eq,
        opb_ms_p,
        omb_ps_p,
    })
}

fn build_5b1_r2_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    let rp = lift_5b1_r2_params(&b)?;
    let x_p = b.assume(3);
    let y_p = b.assume(4);

    let x2 = b.mul_pos(x_p, x_p);
    let y2 = b.mul_pos(y_p, y_p);
    let xy = b.mul_pos(x_p, y_p);
    let d1 = b.sum_all(&[x2, b.mul_pos(rp.a_p, xy), b.mul_pos(rp.b_p, y2)])?;
    let d2 = b.sum_all(&[y2, b.mul_pos(rp.a_p, xy), b.mul_pos(rp.b_p, x2)])?;
    let d_rhs = b.mul_pos(rp.omb_p, rp.omb_ps_p);
    b.guard("x^2 + a*x*y + b*y^2", d1)?;
    b.guard("y^2 + a*y*x + b*x^2", d2)?;
    b.guard("(1 - b)*(1 - b + s)", d_rhs)?;

    // Exact double-root SOS identity:
    //   a^2 * [ (x^2*d2 + y^2*d1)*(1-b)*(1-b+s) - (1-3*b+s)*d1*d2 ]
    //   = (1 + b - s) * (a*b*(x^2 + y^2) - (1 - a^2 - b^2 + (1 - b)*s)*x*y)^2   (mod s_eq)
    let sq_core = b.square("a*b*(x^2 + y^2) - (1 - a^2 - b^2 + (1 - b)*s)*x*y")?;
    let scaled_core = b.mul_nn(rp.opb_ms_p, sq_core);

    // Compute exact s_eq coefficient:
    // Notice in RHS:
    //   (1 + b - s)*(A - (C0 + (1-b)*s)*xy)^2
    //   where A = a*b*(x^2+y^2), C0 = 1 - a^2 - b^2.
    //   Expand powers of s >= 2 modulo s^2 = (1+b)^2 - a^2:
    //   LHS has degree <= 1 in s!
    //   Let P(s) = (1+b-s)*(A - C0*xy - (1-b)*xy*s)^2
    //            = (1+b-s)*(U^2 - 2*U*V*s + V^2*s^2)
    //            with U = a*b*(x^2+y^2) - (1-a^2-b^2)*x*y, V = (1-b)*x*y.
    //   P(s) = (1+b)*U^2 + (-U^2 - 2*(1+b)*U*V)*s + (2*U*V + (1+b)*V^2)*s^2 - V^2*s^3
    //   Replace s^2 = R_s + s_eq and s^3 = s*(R_s + s_eq):
    //   So P(s) - P_red(s) = s_eq * (2*U*V + (1+b)*V^2 - V^2*s)
    //                      = s_eq * V * (2*U + (1 + b - s)*V)!!
    //   WAIT A SECOND! Check sign: LHS = P_red(s), so LHS - P(s) = -s_eq * V * (2*U + (1 + b - s)*V)!
    let s_eq_coeff =
        "-((1 - b)*x*y)*(2*(a*b*(x^2 + y^2) - (1 - a^2 - b^2)*x*y) + (1 + b - s)*(1 - b)*x*y)";
    let a2_lhs_str = "a^2*((x^2*(y^2 + a*y*x + b*x^2) + y^2*(x^2 + a*x*y + b*y^2))*(1 - b)*(1 - b + s) - (1 - 3*b + s)*(x^2 + a*x*y + b*y^2)*(y^2 + a*y*x + b*x^2))";
    let a2_lhs = b.poly_id(a2_lhs_str, Some(scaled_core), &[(s_eq_coeff, rp.s_eq)])?;
    let a2 = b.mul_pos(rp.a_p, rp.a_p);
    let core_str = "(x^2*(y^2 + a*y*x + b*x^2) + y^2*(x^2 + a*x*y + b*y^2))*(1 - b)*(1 - b + s) - (1 - 3*b + s)*(x^2 + a*x*y + b*y^2)*(y^2 + a*y*x + b*x^2)";
    let core = b.div_pos(a2_lhs, a2, core_str)?;

    let concl = if let Some((en, ed)) = loosen_eps {
        let d_all = b.mul_pos(d_rhs, b.mul_pos(d1, d2));
        let loose = b.add(b.scale_nn(ed, 1, core), b.scale_pos(en, 1, d_all));
        b.poly_id(
            &format!(
                "{ed}*({core_str}) + {en}*(1 - b)*(1 - b + s)*(x^2 + a*x*y + b*y^2)*(y^2 + a*y*x + b*x^2)"
            ),
            Some(loose),
            &[],
        )?
    } else {
        core
    };
    Ok(b.build(concl))
}

/// Helper inside a 1-deep `CaseSplit` on `(a + b)^2 - 1` for 5B1 Regime 2 witness lifts.
/// Assumptions: 0: a > 0, 1: b > 0, 2: D > 0, 3: sign of `(a + b)^2 - 1`.
fn lift_5b1_r2_witness_branch(
    b: &L0Builder,
    ab2_m1_nonneg: bool,
) -> DynResult<(Regime2Params, usize, usize, usize)> {
    let rp = lift_5b1_r2_params(b)?;
    let s_ab2 = b.assume(3);
    let one = b.const_pos(1, 1);

    // Prove T - 2*a*b = (1 - b)*s - ((a + b)^2 - 1) > 0
    let omb_s = b.mul_pos(rp.omb_p, rp.s_pos);
    let t_m_2ab = if ab2_m1_nonneg {
        // (1 - b)^2*s^2 - ((a + b)^2 - 1)^2 = a*(1 + a + b)*D > 0 (mod s_eq)
        let one_p_a_p_b = b.sum_all(&[one, rp.a_p, rp.b_p])?;
        let sq_rhs = b.mul_pos(rp.a_p, b.mul_pos(one_p_a_p_b, rp.d_pos));
        let sq_diff_step = b.poly_id(
            "((1 - b)*s)^2 - ((a + b)^2 - 1)^2",
            Some(sq_rhs),
            &[("(1 - b)^2", rp.s_eq)],
        )?;
        b.sq_diff(omb_s, s_ab2, sq_diff_step)
    } else {
        let sum = b.add(omb_s, s_ab2);
        b.poly_id("(1 - b)*s - ((a + b)^2 - 1)", Some(sum), &[])?
    };

    // Prove T + 2*a*b = (1 - b)*s + (1 + b - a)*(1 - b + a) > 0
    let omb_pa = b.add(rp.omb_p, rp.a_p);
    let t_p_2ab_raw = b.add(omb_s, b.mul_pos(rp.opb_ma_p, omb_pa));
    let t_p_2ab = b.poly_id("1 - a^2 - b^2 + (1 - b)*s + 2*a*b", Some(t_p_2ab_raw), &[])?;

    // R = (1 - a^2 - b^2 + (1 - b)*s)^2 - 4*a^2*b^2 = (T - 2*a*b)*(T + 2*a*b) > 0
    let r_rad_str = "(1 - a^2 - b^2 + (1 - b)*s)^2 - 4*a^2*b^2";
    let r_rad_pos = b.poly_id(r_rad_str, Some(b.mul_pos(t_m_2ab, t_p_2ab)), &[])?;
    let lr = b.add_lift("r", r_rad_str, r_rad_pos, 2)?;
    let r_pos = b.rad_nonneg(lr);
    let r_eq = b.rad_eq(lr);

    // Also T = (T - 2*a*b) + 2*a*b > 0
    let two_ab = b.scale_pos(2, 1, b.mul_pos(rp.a_p, rp.b_p));
    let t_pos = b.poly_id(
        "1 - a^2 - b^2 + (1 - b)*s",
        Some(b.add(t_m_2ab, two_ab)),
        &[],
    )?;
    Ok((rp, t_pos, r_pos, r_eq))
}

fn build_5b1_r2_feas_y() -> DynResult<ProofCert> {
    let b = L0Builder::new();
    let a_p = b.assume(0);
    let b_p = b.assume(1);
    let two_ab = b.scale_pos(2, 1, b.mul_pos(a_p, b_p));
    Ok(b.build(two_ab))
}

fn build_5b1_r2_feas_x_homog() -> DynResult<ProofCert> {
    let build_branch = |ab2_nn: bool| -> DynResult<ProofCert> {
        let b = L0Builder::new();
        let (_, t_pos, r_pos, _) = lift_5b1_r2_witness_branch(&b, ab2_nn)?;
        let num = b.add(t_pos, r_pos);
        let concl = b.poly_id("1 - a^2 - b^2 + (1 - b)*s + r", Some(num), &[])?;
        Ok(b.build(concl))
    };
    cert_case_split("(a + b)^2 - 1", build_branch(true)?, build_branch(false)?)
}

fn build_5b1_r2_eq_cert_homog() -> DynResult<ProofCert> {
    let build_branch = |ab2_nn: bool| -> DynResult<ProofCert> {
        let b = L0Builder::new();
        let (rp, t_pos, r_pos, r_eq) = lift_5b1_r2_witness_branch(&b, ab2_nn)?;
        let two_ab = b.scale_pos(2, 1, b.mul_pos(rp.a_p, rp.b_p));
        let num_x = b.add(t_pos, r_pos);

        let four_a2_b2 = b.mul_pos(two_ab, two_ab);
        let n2 = b.mul_pos(num_x, num_x);
        let two_a2_b_n = b.mul_pos(rp.a_p, b.mul_pos(two_ab, num_x));
        let d1_num = b.sum_all(&[n2, two_a2_b_n, b.mul_pos(rp.b_p, four_a2_b2)])?;
        let d2_num = b.sum_all(&[four_a2_b2, two_a2_b_n, b.mul_pos(rp.b_p, n2)])?;

        let n_s = "(1 - a^2 - b^2 + (1 - b)*s + r)";
        let d1_s = format!("({n_s})^2 + a*({n_s})*(2*a*b) + b*(2*a*b)^2");
        let d2_s = format!("(2*a*b)^2 + a*(2*a*b)*({n_s}) + b*({n_s})^2");
        let d1_step = b.poly_id(&d1_s, Some(d1_num), &[])?;
        let d2_step = b.poly_id(&d2_s, Some(d2_num), &[])?;
        b.guard(&d1_s, d1_step)?;
        b.guard(&d2_s, d2_step)?;
        let d_rhs = b.mul_pos(rp.omb_p, rp.omb_ps_p);
        b.guard("(1 - b)*(1 - b + s)", d_rhs)?;

        let t_s = "(1 - a^2 - b^2 + (1 - b)*s)";
        let quad_s = format!("({n_s})^2 + 4*a^2*b^2 - 2*{t_s}*({n_s})");
        let quad_eq = b.poly_id(&quad_s, None, &[("1", r_eq)])?;

        let u_div_ab = format!("({n_s})^2 + 4*a^2*b^2 - (1 - a^2 - b^2)*2*({n_s})");
        let v_div_ab = format!("2*(1 - b)*({n_s})");
        let s_coeff_div_a2 =
            format!("-b^2*({v_div_ab})*(2*({u_div_ab}) + (1 + b - s)*({v_div_ab}))");
        let q_coeff_div_a2 = format!("(1 + b - s)*b^2*({quad_s})");

        let concl = b.poly_id(
            &format!(
                "(({n_s})^2*({d2_s}) + (2*a*b)^2*({d1_s}))*(1 - b)*(1 - b + s) - (1 - 3*b + s)*({d1_s})*({d2_s})"
            ),
            None,
            &[(&q_coeff_div_a2, quad_eq), (&s_coeff_div_a2, rp.s_eq)],
        )?;
        Ok(b.build(concl))
    };
    cert_case_split("(a + b)^2 - 1", build_branch(true)?, build_branch(false)?)
}

fn build_5b1_piecewise() -> DynResult<PiecewiseSharpTheorem> {
    let params = vec!["a".into(), "b".into()];
    let global_param_assumptions = vec![parse_relation("a > 0")?, parse_relation("b > 0")?];
    let vars = vec!["x".into(), "y".into()];
    let state_assumptions = vec![parse_relation("x > 0")?, parse_relation("y > 0")?];

    // Regime 1: a^2 + 3*a*b + 4*b^2 >= a + 4*b
    let mut wm1 = BTreeMap::new();
    wm1.insert("x".into(), parse("1")?);
    wm1.insert("y".into(), parse("1")?);
    let r1_eq_cert = {
        let b = L0Builder::new();
        let a_p = b.assume(0);
        let b_p = b.assume(1);
        let one = b.const_pos(1, 1);
        let s = b.sum_all(&[one, a_p, b_p])?;
        b.guard("1^2 + a*1*1 + b*1^2", s)?;
        b.guard("1 + a + b", s)?;
        let z = b.const_zero();
        b.build(z)
    };

    let regime1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("a^2 + 3*a*b + 4*b^2 >= a + 4*b")?,
        ],
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(
            "x^2/(x^2 + a*x*y + b*y^2) + y^2/(y^2 + a*y*x + b*x^2) >= 2/(1 + a + b)",
        )?,
        bound_cert: build_5b1_r1_bound(None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: wm1,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![cert_const_pos(1, 1), cert_const_pos(1, 1)],
            equality_cert: r1_eq_cert,
        },
    };

    // Regime 2: a^2 + 3*a*b + 4*b^2 < a + 4*b
    let mut wm2 = BTreeMap::new();
    wm2.insert(
        "x".into(),
        parse(
            "1 - a^2 - b^2 + (1 - b)*sqrt((1 + b)^2 - a^2) + sqrt((1 - a^2 - b^2 + (1 - b)*sqrt((1 + b)^2 - a^2))^2 - 4*a^2*b^2)",
        )?,
    );
    wm2.insert("y".into(), parse("2*a*b")?);

    let regime2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("a^2 + 3*a*b + 4*b^2 < a + 4*b")?,
        ],
        vars,
        state_assumptions,
        goal: parse_relation(
            "x^2/(x^2 + a*x*y + b*y^2) + y^2/(y^2 + a*y*x + b*x^2) >= (1 - 3*b + sqrt((1 + b)^2 - a^2))/((1 - b)*(1 - b + sqrt((1 + b)^2 - a^2)))",
        )?,
        bound_cert: build_5b1_r2_bound(None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: wm2,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![build_5b1_r2_feas_x_homog()?, build_5b1_r2_feas_y()?],
            equality_cert: build_5b1_r2_eq_cert_homog()?,
        },
    };

    Ok(PiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![regime1, regime2],
        coverage_note: "Exhaustive binary split of positive quadrant (a > 0, b > 0) along the exact curved phase boundary a^2 + 3*a*b + 4*b^2 = a + 4*b separating symmetric contact x = y from asymmetric interior double-root contact.".into(),
        split_expr: Some(parse("a^2 + 3*a*b + 4*b^2")?),
        split_threshold: Some(parse("a + 4*b")?),
    })
}

// ============================================================================
// Theorem 5B2: Complete 2-Parameter 3-Variable Cyclic Piecewise Sharp Envelope
//   H_{a,b}(x, y, z) = x/(x + a*y + b*z) + y/(y + a*z + b*x) + z/(z + a*x + b*y)
//   Global domain: a > 0, b > 0; state: x > 0, y > 0, z > 0.
//   Exact exhaustive binary split at `a + b` vs `2`:
//   - Regime 1 (`a + b >= 2`): >= 3/(1 + a + b), Attained at (1, 1, 1).
//   - Regime 2 (`a + b < 2`): >= 1, BoundaryLimit along (1, t, t^2) with q = 1, K = 24/(a*b).
// ============================================================================

fn build_5b2_r1_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: a > 0, 1: b > 0, 2: a + b - 2 >= 0, 3: x > 0, 4: y > 0, 5: z > 0
    let b = L0Builder::new();
    let a_p = b.assume(0);
    let b_p = b.assume(1);
    let ab_m2 = b.assume(2);
    let x_p = b.assume(3);
    let y_p = b.assume(4);
    let z_p = b.assume(5);
    let one = b.const_pos(1, 1);

    let d1 = b.sum_all(&[x_p, b.mul_pos(a_p, y_p), b.mul_pos(b_p, z_p)])?;
    let d2 = b.sum_all(&[y_p, b.mul_pos(a_p, z_p), b.mul_pos(b_p, x_p)])?;
    let d3 = b.sum_all(&[z_p, b.mul_pos(a_p, x_p), b.mul_pos(b_p, y_p)])?;
    let d_rhs = b.sum_all(&[one, a_p, b_p])?;
    b.guard("x + a*y + b*z", d1)?;
    b.guard("y + a*z + b*x", d2)?;
    b.guard("z + a*x + b*y", d3)?;
    b.guard("1 + a + b", d_rhs)?;

    // Cauchy-Schwarz weighted SOS:
    // Let Q = x*d1 + y*d2 + z*d3 > 0.
    // Q * ( (x*d2*d3 + y*d3*d1 + z*d1*d2)*(1+a+b) - 3*d1*d2*d3 )
    // = (1+a+b)*[ x*y*d3*(d2 - d1)^2 + y*z*d1*(d3 - d2)^2 + z*x*d2*(d1 - d3)^2 ]
    //   + d1*d2*d3 * ((a + b - 2)/2) * ((x-y)^2 + (y-z)^2 + (z-x)^2) >= 0!
    let q_pos = b.sum_all(&[b.mul_pos(x_p, d1), b.mul_pos(y_p, d2), b.mul_pos(z_p, d3)])?;

    let xy = b.mul_pos(x_p, y_p);
    let yz = b.mul_pos(y_p, z_p);
    let zx = b.mul_pos(z_p, x_p);
    let sq1 = b.square("(y + a*z + b*x) - (x + a*y + b*z)")?;
    let sq2 = b.square("(z + a*x + b*y) - (y + a*z + b*x)")?;
    let sq3 = b.square("(x + a*y + b*z) - (z + a*x + b*y)")?;
    let cs_sos = b.mul_nn(
        d_rhs,
        b.sum_all(&[
            b.mul_nn(b.mul_pos(xy, d3), sq1),
            b.mul_nn(b.mul_pos(yz, d1), sq2),
            b.mul_nn(b.mul_pos(zx, d2), sq3),
        ])?,
    );

    let d123 = b.mul_pos(d1, b.mul_pos(d2, d3));
    let sym_sq = b.sum_all(&[b.square("x - y")?, b.square("y - z")?, b.square("z - x")?])?;
    let sym_term = b.scale_nn(1, 2, b.mul_nn(d123, b.mul_nn(ab_m2, sym_sq)));
    let q_times_core = b.add(cs_sos, sym_term);

    let core_str = "(x*(y + a*z + b*x)*(z + a*x + b*y) + y*(z + a*x + b*y)*(x + a*y + b*z) + z*(x + a*y + b*z)*(y + a*z + b*x))*(1 + a + b) - 3*(x + a*y + b*z)*(y + a*z + b*x)*(z + a*x + b*y)";
    let q_times_id = b.poly_id(
        &format!("(x*(x + a*y + b*z) + y*(y + a*z + b*x) + z*(z + a*x + b*y))*({core_str})"),
        Some(q_times_core),
        &[],
    )?;
    let core = b.div_pos(q_times_id, q_pos, core_str)?;

    let concl = if let Some((en, ed)) = loosen_eps {
        let loose = b.add(
            b.scale_nn(ed, 1, core),
            b.scale_pos(en, 1, b.mul_pos(d_rhs, d123)),
        );
        b.poly_id(
            &format!("{ed}*({core_str}) + {en}*(1 + a + b)*(x + a*y + b*z)*(y + a*z + b*x)*(z + a*x + b*y)"),
            Some(loose),
            &[],
        )?
    } else {
        core
    };
    Ok(b.build(concl))
}

fn build_5b2_r2_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: a > 0, 1: b > 0, 2: 2 - a - b > 0, 3: x > 0, 4: y > 0, 5: z > 0
    let b = L0Builder::new();
    let a_p = b.assume(0);
    let b_p = b.assume(1);
    let two_mab = b.assume(2);
    let x_p = b.assume(3);
    let y_p = b.assume(4);
    let z_p = b.assume(5);
    let one = b.const_pos(1, 1);

    let d1 = b.sum_all(&[x_p, b.mul_pos(a_p, y_p), b.mul_pos(b_p, z_p)])?;
    let d2 = b.sum_all(&[y_p, b.mul_pos(a_p, z_p), b.mul_pos(b_p, x_p)])?;
    let d3 = b.sum_all(&[z_p, b.mul_pos(a_p, x_p), b.mul_pos(b_p, y_p)])?;
    b.guard("x + a*y + b*z", d1)?;
    b.guard("y + a*z + b*x", d2)?;
    b.guard("z + a*x + b*y", d3)?;

    // Prove 1 - a*b > 0 via 4*(1 - a*b) = (a - b)^2 + (2 - a - b)*(2 + a + b) > 0
    let two_pab = b.sum_all(&[b.const_pos(2, 1), a_p, b_p])?;
    let four_omab = b.add(b.square("a - b")?, b.mul_pos(two_mab, two_pab));
    let omab = b.poly_id("1 - a*b", Some(b.scale_pos(1, 4, four_omab)), &[])?;

    // Degree-3 radical lifts u = x^(1/3), v = y^(1/3), w = z^(1/3)
    let lu = b.add_lift("u", "x", x_p, 3)?;
    let lv = b.add_lift("v", "y", y_p, 3)?;
    let lw = b.add_lift("w", "z", z_p, 3)?;
    let u_p = b.rad_nonneg(lu);
    let v_p = b.rad_nonneg(lv);
    let w_p = b.rad_nonneg(lw);
    let u_eq = b.rad_eq(lu);
    let v_eq = b.rad_eq(lv);
    let w_eq = b.rad_eq(lw);

    // M1 - 3*x*y*z = (1/2)*(u^2*v + v^2*w + w^2*u)*((u^2*v - v^2*w)^2 + (v^2*w - w^2*u)^2 + (w^2*u - u^2*v)^2) >= 0
    let u2v = b.mul_pos(b.mul_pos(u_p, u_p), v_p);
    let v2w = b.mul_pos(b.mul_pos(v_p, v_p), w_p);
    let w2u = b.mul_pos(b.mul_pos(w_p, w_p), u_p);
    let m1_sos = b.scale_nn(
        1,
        2,
        b.mul_nn(
            b.sum_all(&[u2v, v2w, w2u])?,
            b.sum_all(&[
                b.square("u^2*v - v^2*w")?,
                b.square("v^2*w - w^2*u")?,
                b.square("w^2*u - u^2*v")?,
            ])?,
        ),
    );
    let m1_ge = b.poly_id(
        "x^2*y + y^2*z + z^2*x - 3*x*y*z",
        Some(m1_sos),
        &[
            ("-(u^3 + x)*v^3 - z^2 + 3*v^3*w^3", u_eq),
            ("-x^2 - (v^3 + y)*w^3 + 3*x*w^3", v_eq),
            ("-y^2 - (w^3 + z)*u^3 + 3*x*y", w_eq),
        ],
    )?;

    let uv2 = b.mul_pos(u_p, b.mul_pos(v_p, v_p));
    let vw2 = b.mul_pos(v_p, b.mul_pos(w_p, w_p));
    let wu2 = b.mul_pos(w_p, b.mul_pos(u_p, u_p));
    let m2_sos = b.scale_nn(
        1,
        2,
        b.mul_nn(
            b.sum_all(&[uv2, vw2, wu2])?,
            b.sum_all(&[
                b.square("u*v^2 - v*w^2")?,
                b.square("v*w^2 - w*u^2")?,
                b.square("w*u^2 - u*v^2")?,
            ])?,
        ),
    );
    // x*y^2 + y*z^2 + z*x^2 - 3*x*y*z - (u^3*v^6 + v^3*w^6 + w^3*u^6 - 3*u^3*v^3*w^3)
    //   = u_eq * (-v^6 - y*... wait: u^3*v^6 - x*y^2 = v^6*u_eq + x*(v^3+y)*v_eq;
    //             v^3*w^6 - y*z^2 = w^6*v_eq + y*(w^3+z)*w_eq;
    //             w^3*u^6 - z*x^2 = u^6*w_eq + z*(u^3+x)*u_eq)
    let m2_ge = b.poly_id(
        "x*y^2 + y*z^2 + z*x^2 - 3*x*y*z",
        Some(m2_sos),
        &[
            ("-v^6 - z*(u^3 + x) + 3*v^3*w^3", u_eq),
            ("-x*(v^3 + y) - w^6 + 3*x*w^3", v_eq),
            ("-y*(w^3 + z) - u^6 + 3*x*y", w_eq),
        ],
    )?;

    let s_ab = b.sum_all(&[one, a_p, b_p])?;
    let xyz = b.mul_pos(x_p, b.mul_pos(y_p, z_p));
    let term_xyz = b.mul_pos(b.mul_pos(b.mul_pos(s_ab, s_ab), two_mab), xyz);
    let term_m = b.mul_nn(omab, b.add(b.mul_nn(a_p, m1_ge), b.mul_nn(b_p, m2_ge)));
    let core = b.add(term_m, term_xyz);

    let core_str = "x*(y + a*z + b*x)*(z + a*x + b*y) + y*(z + a*x + b*y)*(x + a*y + b*z) + z*(x + a*y + b*z)*(y + a*z + b*x) - (x + a*y + b*z)*(y + a*z + b*x)*(z + a*x + b*y)";
    let concl = if let Some((en, ed)) = loosen_eps {
        let d123 = b.mul_pos(d1, b.mul_pos(d2, d3));
        let loose = b.add(b.scale_nn(ed, 1, core), b.scale_pos(en, 1, d123));
        b.poly_id(
            &format!("{ed}*({core_str}) + {en}*(x + a*y + b*z)*(y + a*z + b*x)*(z + a*x + b*y)"),
            Some(loose),
            &[],
        )?
    } else {
        b.poly_id(core_str, Some(core), &[])?
    };
    Ok(b.build(concl))
}

fn build_5b2_piecewise() -> DynResult<PiecewiseSharpTheorem> {
    let params = vec!["a".into(), "b".into()];
    let global_param_assumptions = vec![parse_relation("a > 0")?, parse_relation("b > 0")?];
    let vars = vec!["x".into(), "y".into(), "z".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("z > 0")?,
    ];

    // Regime 1: a + b >= 2, >= 3/(1 + a + b), Attained at (1, 1, 1)
    let mut wm1 = BTreeMap::new();
    wm1.insert("x".into(), parse("1")?);
    wm1.insert("y".into(), parse("1")?);
    wm1.insert("z".into(), parse("1")?);
    let r1_eq_cert = {
        let b = L0Builder::new();
        let a_p = b.assume(0);
        let b_p = b.assume(1);
        let s = b.sum_all(&[b.const_pos(1, 1), a_p, b_p])?;
        b.guard("1 + a*1 + b*1", s)?;
        b.guard("1 + a + b", s)?;
        let z = b.const_zero();
        b.build(z)
    };

    let regime1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("a + b >= 2")?,
        ],
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(
            "x/(x + a*y + b*z) + y/(y + a*z + b*x) + z/(z + a*x + b*y) >= 3/(1 + a + b)",
        )?,
        bound_cert: build_5b2_r1_bound(None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: wm1,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
            ],
            equality_cert: r1_eq_cert,
        },
    };

    // Regime 2: a + b < 2, >= 1, BoundaryLimit along (1, t, t^2), 0 < t <= 1, q = 1, K = 24/(a*b)
    let mut cm2 = BTreeMap::new();
    cm2.insert("x".into(), parse("1")?);
    cm2.insert("y".into(), parse("t")?);
    cm2.insert("z".into(), parse("t^2")?);

    let feas_t2 = {
        let b = L0Builder::new();
        let t_p = b.assume(3);
        let t2 = b.mul_pos(t_p, t_p);
        b.build(t2)
    };
    let k_pos_cert = {
        let b = L0Builder::new();
        let ab = b.mul_pos(b.assume(0), b.assume(1));
        b.guard("a*b", ab)?;
        let c24 = b.const_pos(24, 1);
        b.build(c24)
    };
    let squeeze_cert = {
        // Assumptions: 0: a > 0, 1: b > 0, 2: 2 - a - b > 0, 3: t > 0, 4: 1 - t >= 0
        let b = L0Builder::new();
        let a_p = b.assume(0);
        let b_p = b.assume(1);
        let two_mab = b.assume(2);
        let t_p = b.assume(3);
        let om_t = b.assume(4);
        let one = b.const_pos(1, 1);
        let t2 = b.mul_pos(t_p, t_p);
        let t3 = b.mul_pos(t2, t_p);
        let t4 = b.mul_pos(t2, t2);
        let t5 = b.mul_pos(t4, t_p);
        let ab = b.mul_pos(a_p, b_p);
        b.guard("a*b", ab)?;

        let d1 = b.sum_all(&[one, b.mul_pos(a_p, t_p), b.mul_pos(b_p, t2)])?;
        let d2 = b.sum_all(&[t_p, b.mul_pos(a_p, t2), b_p])?;
        let d3 = b.sum_all(&[t2, a_p, b.mul_pos(b_p, t_p)])?;
        b.guard("1 + a*t + b*t^2", d1)?;
        b.guard("t + a*t^2 + b*1", d2)?;
        b.guard("t^2 + a*1 + b*t", d3)?;

        // Prove d1*d2*d3 - a*b > 0:
        let d1_ex = b.add(b.mul_pos(a_p, t_p), b.mul_pos(b_p, t2));
        let d2_ex = b.add(t_p, b.mul_pos(a_p, t2));
        let d3_ex = b.add(t2, b.mul_pos(b_p, t_p));
        let d123_m_ab = b.sum_all(&[
            b.mul_pos(d1_ex, b.mul_pos(d2, d3)),
            b.mul_pos(d2_ex, d3),
            b.mul_pos(b_p, d3_ex),
        ])?;

        // Prove 24*t - Num(1, t, t^2) >= 0:
        // Num(1, t, t^2) = (1-ab)*(a*(t + t^2 + t^4) + b*(t^2 + t^4 + t^5)) + (1+a+b)^2*(2-a-b)*t^3
        // Notice:
        //   t - t^k = t*(1 - t)*(1 + t + ... + t^(k-2)) >= 0
        //   3*t - (t + t^2 + t^4) = t*(1-t)*(2 + t + t^2) >= 0
        //   3*t - (t^2 + t^4 + t^5) = t*(1-t)*(3 + 2*t + 2*t^2 + t^3) >= 0
        //   t - t^3 = t*(1-t)*(1 + t) >= 0
        //   and 24 - [3*(a+b)*(1-ab) + (1+a+b)^2*(2-a-b)]
        //     = 3*(2 - a - b) + 3*(a + b)*a*b + 2*(3 - (1+a+b))*(3 + (1+a+b)) + (1+a+b)^2*(a+b) > 0!
        //   Wait: check that last line!
        //   6 - 3*(a+b)*(1-ab) = 3*(2 - a - b) + 3*(a+b)*a*b > 0!
        //   18 - (1+a+b)^2*(2-a-b) = 2*(9 - (1+a+b)^2) + (1+a+b)^2*(a+b)
        //                          = 2*(2 - a - b)*(4 + a + b) + (1+a+b)^2*(a+b) > 0!
        let four_omab = b.add(
            b.square("a - b")?,
            b.mul_pos(two_mab, b.sum_all(&[b.const_pos(2, 1), a_p, b_p])?),
        );
        let omab = b.poly_id("1 - a*b", Some(b.scale_pos(1, 4, four_omab)), &[])?;

        let gap_m1 = b.scale_nn(
            2,
            1,
            b.mul_nn(t_p, b.mul_nn(om_t, b.sum_all(&[one, t_p, t2])?)),
        );
        let gap_m2 = b.mul_nn(
            t_p,
            b.mul_nn(om_t, b.sum_all(&[b.const_pos(3, 1), t_p, t2, t3])?),
        );
        let gap_t3 = b.mul_nn(t_p, b.mul_nn(om_t, b.add(one, t_p)));

        let s_ab = b.sum_all(&[one, a_p, b_p])?;
        let s_ab2 = b.mul_pos(s_ab, s_ab);
        let apb = b.add(a_p, b_p);
        let coeff_gap = b.sum_all(&[
            b.scale_pos(3, 1, two_mab),
            b.scale_pos(3, 1, b.mul_pos(apb, ab)),
            b.scale_pos(2, 1, b.mul_pos(two_mab, b.add(b.const_pos(4, 1), apb))),
            b.mul_pos(s_ab2, apb),
        ])?;

        let num_margin = b.sum_all(&[
            b.mul_pos(coeff_gap, t_p),
            b.mul_nn(omab, b.add(b.mul_nn(a_p, gap_m1), b.mul_nn(b_p, gap_m2))),
            b.mul_nn(b.mul_pos(s_ab2, two_mab), gap_t3),
            b.scale_pos(3, 1, b.mul_pos(apb, b.mul_pos(omab, t3))),
        ])?;
        let total = b.add(
            b.scale_pos(24, 1, b.mul_pos(t_p, d123_m_ab)),
            b.mul_pos(ab, num_margin),
        );
        let _ = t5;

        let target = "24*t*(1 + a*t + b*t^2)*(t + a*t^2 + b*1)*(t^2 + a*1 + b*t) - a*b*(1*(t + a*t^2 + b*1)*(t^2 + a*1 + b*t) + t*(t^2 + a*1 + b*t)*(1 + a*t + b*t^2) + t^2*(1 + a*t + b*t^2)*(t + a*t^2 + b*1) - (1 + a*t + b*t^2)*(t + a*t^2 + b*1)*(t^2 + a*1 + b*t))";
        let concl = b.poly_id(target, Some(total), &[])?;
        b.build(concl)
    };

    let regime2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("a + b < 2")?,
        ],
        vars,
        state_assumptions,
        goal: parse_relation("x/(x + a*y + b*z) + y/(y + a*z + b*x) + z/(z + a*x + b*y) >= 1")?,
        bound_cert: build_5b2_r2_bound(None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm2,
            t_var: "t".into(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![cert_const_pos(1, 1), cert_single_assume(3), feas_t2],
            rate_k_expr: parse("24/(a*b)")?,
            rate_power_q: 1,
            k_pos_cert,
            squeeze_cert,
        },
    };

    Ok(PiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![regime1, regime2],
        coverage_note: "Exhaustive binary split of positive quadrant (a > 0, b > 0) at a + b = 2 separating interior symmetric attainment at (1, 1, 1) from boundary-limit sharpness along (1, t, t^2).".into(),
        split_expr: Some(parse("a + b")?),
        split_threshold: Some(parse("2")?),
    })
}

// ============================================================================
// FAMILY 5C: Joint Compensating 2-Variable Symmetric Mean Bounds (Higher Order)
// ============================================================================

/// Helper: lift `g = sqrt(x*y)` and prove `x + y - 2*g > 0` from `x > 0, y > 0, x - y > 0`.
struct MeanBaseSteps {
    x_my: usize,
    s_p: usize,
    x2_p_y2: usize,
    g_p: usize,
    g_eq: usize,
    s_m_2g: usize,
}

fn lift_mean_base(
    b: &L0Builder,
    idx_x: usize,
    idx_y: usize,
    idx_xmy: usize,
) -> DynResult<MeanBaseSteps> {
    let x_p = b.assume(idx_x);
    let y_p = b.assume(idx_y);
    let x_my = b.assume(idx_xmy);
    let s_p = b.add(x_p, y_p);
    let x2_p_y2 = b.add(b.mul_pos(x_p, x_p), b.mul_pos(y_p, y_p));
    let xy = b.mul_pos(x_p, y_p);
    let lg = b.add_lift("g", "x*y", xy, 2)?;
    let g_p = b.rad_nonneg(lg);
    let g_eq = b.rad_eq(lg);
    let two_g = b.scale_pos(2, 1, g_p);
    let sq_diff_step = b.poly_id(
        "(x + y)^2 - (2*g)^2",
        Some(b.mul_pos(x_my, x_my)),
        &[("-4", g_eq)],
    )?;
    let s_m_2g = b.sq_diff(s_p, two_g, sq_diff_step);
    Ok(MeanBaseSteps {
        x_my,
        s_p,
        x2_p_y2,
        g_p,
        g_eq,
        s_m_2g,
    })
}

/// Theorem 5C1: Exact Piecewise Sharp Upper Envelope for Lehmer-3 Mean Ratio vs (C, A, G):
///   ((x^3+y^3)/(x^2+y^2) - a*(x^2+y^2)/(x+y) - (1-a)*(x+y)/2) / ((x+y)/2 - sqrt(x*y))
///     <= 4 - 2*a   if 0 < a < 3  (BoundaryLimit along ((1+s)^2, 1), q = 2)
///     <= 1 - a     if a >= 3     (BoundaryLimit along (1, s^2), q = 1)
fn build_5c1_r1_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: a > 0, 1: 3 - a > 0, 2: x > 0, 3: y > 0, 4: x - y > 0
    let b = L0Builder::new();
    let a_p = b.assume(0);
    let three_ma = b.assume(1);
    let mb = lift_mean_base(&b, 2, 3, 4)?;

    b.guard("x^2 + y^2", mb.x2_p_y2)?;
    b.guard("x + y", mb.s_p)?;
    b.guard("x + y - 2*g", mb.s_m_2g)?;

    // Recall with t = 2*g/(x+y) in (0, 1):
    //   (4 - 2*a) - Phi_a(t) = (1 - t)*(a*t^2 + 4*t + 2*(3 - a)) / (2 - t^2)
    // Multiply by (x+y)*(x^2+y^2)*(x + y - 2*g) / 2:
    //   Wait: (2 - t^2) = 2*(x^2 + y^2) / (x + y)^2!
    //   Check cleared numerator of:
    //     (4 - 2*a) - [ (x^3+y^3)/(x^2+y^2) - a*(x^2+y^2)/(x+y) - (1-a)*(x+y)/2 ] / ((x+y)/2 - g)
    //   Multiply by (x^2 + y^2)*(x + y)*((x + y) - 2*g) (note denominator has factor 2 from (x+y)/2):
    //     2*(x^2+y^2)*(x+y)*((x+y)/2 - g) = (x^2+y^2)*(x+y)*(x+y-2*g).
    //     Difference * (x^2+y^2)*(x+y)*(x+y-2*g)
    //     = (x + y - 2*g)^2 * ( 4*a*g^2 + 8*g*(x + y) + 2*(3 - a)*(x + y)^2 ) / 2
    //     = (x + y - 2*g)^2 * ( 2*a*g^2 + 4*g*(x + y) + (3 - a)*(x + y)^2 )!
    //   Wait: let's check at g = 0 (t = 0):
    //     RHS = (x+y)^2 * (3 - a)*(x+y)^2 = (3 - a)*(x+y)^4.
    //     LHS at y = 0, x = 1: ((4 - 2*a)*(1/2) - (1 - a - (1-a)/2)) * 2 = ((2 - a) - (1 - a)/2)*2 = 3 - a!
    //     Multiply by 2 (from factor of 2 in cleared rational_from_expr): let's check the exact scaling!
    //     In `(x^3+y^3)/(x^2+y^2) - a*(x^2+y^2)/(x+y) - (1-a)*(x+y)/2`:
    //     Cleared denom of numerator is `2*(x^2+y^2)*(x+y)`.
    //     Denom of outer fraction is `((x+y) - 2*g)/2`, so `Div` gives:
    //       `(num_inner * 2) / (2*(x^2+y^2)*(x+y)*(x+y-2*g))` = `num_inner / ((x^2+y^2)*(x+y)*(x+y-2*g))` (with factor 2 uncancelled)!
    let s2 = b.mul_pos(mb.s_p, mb.s_p);
    let g2 = b.mul_pos(mb.g_p, mb.g_p);
    let poly_fac = b.sum_all(&[
        b.scale_pos(2, 1, b.mul_pos(a_p, g2)),
        b.scale_pos(4, 1, b.mul_pos(mb.g_p, mb.s_p)),
        b.mul_pos(three_ma, s2),
    ])?;
    let sm2g_sq = b.mul_pos(mb.s_m_2g, mb.s_m_2g);
    let core_half = b.mul_pos(sm2g_sq, poly_fac);
    // Double to match uncancelled factor 2 from `rational_from_expr`:
    // Wait: let's check exact cleared numerator by writing `poly_id` directly on the exact rational numerator!
    // Num(inner) = 2*(x+y)*(x^3+y^3) - 2*a*(x^2+y^2)^2 - (1-a)*(x+y)^2*(x^2+y^2)
    // Den(inner) = 2*(x^2+y^2)*(x+y)
    // Outer den = (x + y - 2*g)/2
    // So LHS = (2 * Num(inner)) / (2*(x^2+y^2)*(x+y)*(x + y - 2*g))
    // Therefore (4 - 2*a) - LHS has cleared numerator (over 2*(x^2+y^2)*(x+y)*(x+y-2*g)):
    //   2*(4 - 2*a)*(x^2+y^2)*(x+y)*(x+y-2*g) - 2*(2*(x+y)*(x^3+y^3) - 2*a*(x^2+y^2)^2 - (1-a)*(x+y)^2*(x^2+y^2))
    //   = 2 * ( (x+y-2*g)^2 * (2*a*g^2 + 4*g*(x+y) + (3-a)*(x+y)^2) )   (mod g_eq)!
    // Check coeff of g_eq = g^2 - x*y!
    // In core_half: (x+y-2*g)^2 * (2*a*g^2 + 4*g*(x+y) + (3-a)*(x+y)^2)
    //   = (s^2 - 4*s*g + 4*g^2)*(2*a*g^2 + 4*s*g + (3-a)*s^2)
    //   Notice LHS has degree <= 1 in g!
    //   Let's expand the difference `LHS_half - core_half` modulo `g^2 - x*y`:
    //   In LHS_half:
    //     (4 - 2*a)*(x^2+y^2)*s*(s - 2*g) - 2*s*(x^3+y^3) + 2*a*(x^2+y^2)^2 + (1-a)*s^2*(x^2+y^2)
    //   Write x^2 + y^2 = s^2 - 2*x*y = s^2 - 2*g^2 + 2*g_eq, and x^3 + y^3 = s*(s^2 - 3*x*y) = s*(s^2 - 3*g^2 + 3*g_eq)!
    //   Wait: at g^2 = x*y, BOTH sides are identical in (s, g)!
    //   What is `LHS_half - core_half` as a multiple of `g_eq = g^2 - x*y`?
    //   Let's compute the exact polynomial quotient `(LHS_half - core_half) / (g^2 - x*y)`!
    //   Notice:
    //     LHS_half = (4-2*a)*(s^2-2*xy)*s*(s-2*g) - 2*s^2*(s^2-3*xy) + 2*a*(s^2-2*xy)^2 + (1-a)*s^2*(s^2-2*xy)
    //   Meanwhile, replace `xy` with `g^2` in LHS_half -> call it `LHS_g`.
    //   Then `LHS_g == core_half` IDENTICALLY as polynomials in `(s, g, a)`!
    //   Let's check that at `s = 1, g = 0, a = 1`:
    //     LHS_g = 2*1*1*1 - 2*1 + 2*1 + 0 = 2.
    //     core_half = 1^2 * (0 + 0 + 2) = 2!
    //   Check at `s = 1, g = 1, a = 1`:
    //     LHS_g = 2*(-1)*(-1) - 2*(-2) + 2*(1) + 0 = 2 + 4 + 2 = 8.
    //     core_half = (-1)^2 * (2 + 4 + 2) = 8!
    //   Check at `s = 1, g = 2, a = 0`:
    //     LHS_g = 4*(-7)*(-3) - 2*(-11) + 0 + 1*(-7) = 84 + 22 - 7 = 99.
    //     core_half = (-3)^2 * (0 + 8 + 3) = 9 * 11 = 99!
    //   EXACT!! Now compute `LHS_half - LHS_g` in terms of `xy - g^2 = -g_eq`!
    //   Let `E = xy - g^2 = -g_eq`:
    //     - `(s^2 - 2*xy) - (s^2 - 2*g^2) = -2*E = 2*g_eq`
    //     - `(s^2 - 3*xy) - (s^2 - 3*g^2) = -3*E = 3*g_eq`
    //     - `(s^2 - 2*xy)^2 - (s^2 - 2*g^2)^2 = 2*g_eq * (2*s^2 - 2*xy - 2*g^2) = 4*(s^2 - x*y - g^2)*g_eq`!
    //   Therefore:
    //     LHS_half - core_half = g_eq * [ 2*(4-2*a)*s*(s-2*g) - 6*s^2 + 8*a*(s^2 - x*y - g^2) + 2*(1-a)*s^2 ]!
    //   Simplify that bracket:
    //     (8 - 4*a - 6 + 8*a + 2 - 2*a)*s^2 - 4*(4 - 2*a)*s*g - 8*a*(x*y + g^2)
    //     = (4 + 2*a)*s^2 - 8*(2 - a)*s*g - 8*a*(x*y + g^2)!
    //   WAIT A SECOND! That's only degree 2!
    let base_scaled = b.scale_pos(2, 1, core_half);
    let ideal_coeff = "2*((4 + 2*a)*(x + y)^2 - 8*(2 - a)*(x + y)*g - 8*a*(x*y + g^2))";
    let target_core = "2*(4 - 2*a)*(x^2 + y^2)*(x + y)*(x + y - 2*g) - 2*(2*(x + y)*(x^3 + y^3) - 2*a*(x^2 + y^2)^2 - (1 - a)*(x + y)^2*(x^2 + y^2))";
    let concl = if let Some((en, ed)) = loosen_eps {
        let d_full = b.scale_pos(2, 1, b.mul_pos(mb.x2_p_y2, b.mul_pos(mb.s_p, mb.s_m_2g)));
        let loose = b.add(b.scale_pos(ed, 1, base_scaled), b.scale_pos(en, 1, d_full));
        let scaled_ideal = format!("{ed}*({ideal_coeff})");
        b.poly_id(
            &format!("{ed}*({target_core}) + {en}*2*(x^2 + y^2)*(x + y)*(x + y - 2*g)"),
            Some(loose),
            &[(&scaled_ideal, mb.g_eq)],
        )?
    } else {
        b.poly_id(target_core, Some(base_scaled), &[(ideal_coeff, mb.g_eq)])?
    };
    Ok(b.build(concl))
}

fn build_5c1_r2_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: a > 0, 1: a - 3 >= 0, 2: x > 0, 3: y > 0, 4: x - y > 0
    let b = L0Builder::new();
    let a_p = b.assume(0);
    let a_m3 = b.assume(1);
    let mb = lift_mean_base(&b, 2, 3, 4)?;
    let one = b.const_pos(1, 1);

    b.guard("x^2 + y^2", mb.x2_p_y2)?;
    b.guard("x + y", mb.s_p)?;
    b.guard("x + y - 2*g", mb.s_m_2g)?;

    // Recall with t = 2*g/s in (0, 1):
    //   (1 - a) - Phi_a(t) = t * ( (1 - t)*(a*t + a + 1) + (a - 3) ) / (2 - t^2)
    // Multiply by (x^2 + y^2)*s*(s - 2*g):
    //   LHS_half = (1-a)*(x^2+y^2)*s*(s-2*g) - 2*s*(x^3+y^3) + 2*a*(x^2+y^2)^2 + (1-a)*s^2*(x^2+y^2)
    //   At xy = g^2:
    //   core_half = 2*g*(s - 2*g) * ( (s - 2*g)*(2*a*g + (a + 1)*s) + (a - 3)*s^2 )!
    //   Check at s = 1, g = 0: LHS_g = (1-a) - 2 + 2*a + (1-a) = 0, core_half = 0!
    //   Check at s = 1, g = 1, a = 4:
    //     LHS_g = (-3)*(-1)*(-1) - 2*(-2) + 8*(1) + (-3)*(-1) = -3 + 4 + 8 + 3 = 12?
    //     Wait: at s=1, g=1, xy=1: x^2+y^2 = -1, x^3+y^3 = -2, s - 2g = -1.
    //       (1-a)*(x^2+y^2)*s*(s-2*g) = (-3)*(-1)*(1)*(-1) = -3.
    //       -2*s*(x^3+y^3) = 4.
    //       +2*a*(x^2+y^2)^2 = 8.
    //       +(1-a)*s^2*(x^2+y^2) = (-3)*(-1) = +3.
    //       Total = -3 + 4 + 8 + 3 = 12!
    //     Now check core_half = g*(s - 2*g)*... wait:
    //       2*(1)*(-1) * ( (-1)*(8 + 5) + 1*1 ) = (-2)*(-12) = 24 = 2 * 12!
    //     Aha! Factor of 2! So `core_half = g*(s - 2*g) * ( (s - 2*g)*(2*a*g + (a + 1)*s) + (a - 3)*s^2 )`!
    //   Check at s = 1, g = 1/2 (t = 1), a = 4:
    //     s - 2*g = 0 -> both 0.
    //   Check at s = 2, g = 1/2 (t = 1/2), a = 4:
    //     xy = 1/4, x^2+y^2 = 7/2, x^3+y^3 = 2*(4 - 3/4) = 13/2, s - 2g = 1.
    //     LHS_g = (-3)*(7/2)*(2)*(1) - 4*(13/2) + 8*(49/4) + (-3)*(4)*(7/2)
    //           = -21 - 26 + 98 - 42 = 9.
    //     core_half = (1/2)*(1)*( (1)*(4 + 10) + 1*4 ) = (1/2)*18 = 9! EXACT!
    //   And `LHS_half - core_half` modulo `g_eq = g^2 - x*y`:
    //     g_eq * [ 2*(1-a)*s*(s - 2*g) - 6*s^2 + 8*a*(s^2 - x*y - g^2) + 2*(1-a)*s^2 ]
    //     = g_eq * [ (-2 + 4*a)*s^2 - 4*(1 - a)*s*g - 8*a*(x*y + g^2) ]!
    let s2 = b.mul_pos(mb.s_p, mb.s_p);
    let inner = b.add(
        b.mul_pos(
            mb.s_m_2g,
            b.add(
                b.scale_pos(2, 1, b.mul_pos(a_p, mb.g_p)),
                b.mul_pos(b.add(a_p, one), mb.s_p),
            ),
        ),
        b.mul_nn(a_m3, s2),
    );
    let core_half = b.mul_pos(b.mul_pos(mb.g_p, mb.s_m_2g), inner);
    let base_scaled = b.scale_pos(2, 1, core_half);
    let ideal_coeff = "2*((-2 + 4*a)*(x + y)^2 - 4*(1 - a)*(x + y)*g - 8*a*(x*y + g^2))";
    let target_core = "2*(1 - a)*(x^2 + y^2)*(x + y)*(x + y - 2*g) - 2*(2*(x + y)*(x^3 + y^3) - 2*a*(x^2 + y^2)^2 - (1 - a)*(x + y)^2*(x^2 + y^2))";

    let concl = if let Some((en, ed)) = loosen_eps {
        let d_full = b.scale_pos(2, 1, b.mul_pos(mb.x2_p_y2, b.mul_pos(mb.s_p, mb.s_m_2g)));
        let loose = b.add(b.scale_pos(ed, 1, base_scaled), b.scale_pos(en, 1, d_full));
        let scaled_ideal = format!("{ed}*({ideal_coeff})");
        b.poly_id(
            &format!("{ed}*({target_core}) + {en}*2*(x^2 + y^2)*(x + y)*(x + y - 2*g)"),
            Some(loose),
            &[(&scaled_ideal, mb.g_eq)],
        )?
    } else {
        b.poly_id(target_core, Some(base_scaled), &[(ideal_coeff, mb.g_eq)])?
    };
    Ok(b.build(concl))
}

fn build_5c1_piecewise() -> DynResult<PiecewiseSharpTheorem> {
    let params = vec!["a".into()];
    let global_param_assumptions = vec![parse_relation("a > 0")?];
    let vars = vec!["x".into(), "y".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("x > y")?,
    ];

    // Regime 1: 0 < a < 3, BoundaryLimit along ((1 + s)^2, 1), 0 < s <= 1, q = 2, K = 10
    let mut cm1 = BTreeMap::new();
    cm1.insert("x".into(), parse("(1 + s)^2")?);
    cm1.insert("y".into(), parse("1")?);
    let r1_feas_x = {
        let b = L0Builder::new();
        let s_p = b.assume(2);
        let op = b.add(b.const_pos(1, 1), s_p);
        let op2 = b.mul_pos(op, op);
        b.build(op2)
    };
    let r1_feas_xmy = {
        let b = L0Builder::new();
        let s_p = b.assume(2);
        let diff = b.mul_pos(s_p, b.add(b.const_pos(2, 1), s_p));
        let concl = b.poly_id("(1 + s)^2 - 1", Some(diff), &[])?;
        b.build(concl)
    };
    let r1_squeeze = {
        // Assumptions: 0: a > 0, 1: 3 - a > 0, 2: s > 0, 3: 1 - s >= 0
        // Along x = (1 + s)^2, y = 1:
        //   sqrt(x*y) = 1 + s (lift r = sqrt((1+s)^2*1) -> r = 1 + s!)
        //   x + y = s^2 + 2*s + 2, x + y - 2*r = s^2 > 0!
        //   Gap = (4 - 2*a) - Phi_a = s^2 * (2*a*(1+s)^2 + 4*(1+s)*(s^2+2*s+2) + (3-a)*(s^2+2*s+2)^2) / ((x^2+y^2)*(s^2+2*s+2))
        //   Wait: check the limit of Gap / s^2 as s -> 0+!
        //     Num/s^2 -> 2*a + 8 + 4*(3 - a) = 20 - 2*a.
        //     Den -> 2 * 2 = 4.
        //     Ratio -> (20 - 2*a)/4 = 5 - a/2 < 5!
        //   Check for ALL 0 < s <= 1 and 0 < a < 3:
        //     Does 10*(x^2+y^2)*(x+y) - [2*a*(1+s)^2 + 4*(1+s)*(x+y) + (3-a)*(x+y)^2] >= 0?
        //     Notice x^2 + y^2 = (1+s)^4 + 1 >= (1/2)*(x+y)^2!
        //     So 10*(x^2+y^2)*(x+y) >= 5*(x+y)^3 >= 10*(x+y)^2 (since x+y = s^2+2*s+2 >= 2)!
        //     Meanwhile:
        //       2*a*(1+s)^2 < 6*(1+s)^2 < 6*(x+y) <= 3*(x+y)^2
        //       4*(1+s)*(x+y) < 4*(x+y)^2
        //       (3 - a)*(x+y)^2 < 3*(x+y)^2
        //       Total < (3 + 4 + 3)*(x+y)^2 = 10*(x+y)^2!
        //     SO K = 10, q = 2 WORKS WITH A 15-STEP PURE POLYNOMIAL PROOF!!
        let b = L0Builder::new();
        let a_p = b.assume(0);
        let three_ma = b.assume(1);
        let s_p = b.assume(2);
        let _om_s = b.assume(3);
        let one = b.const_pos(1, 1);

        let ops = b.add(one, s_p);
        let x_val = b.mul_pos(ops, ops);
        let rad_pos = b.poly_id("(1 + s)^2*1", Some(x_val), &[])?;
        let lr = b.add_lift("g", "(1 + s)^2*1", rad_pos, 2)?;
        let g_p = b.rad_nonneg(lr);
        let g_eq = b.rad_eq(lr);
        let g_eq_ops = b.div_pos(
            b.poly_id("g^2 - (1 + s)^2", None, &[("1", g_eq)])?,
            b.add(g_p, ops),
            "g - (1 + s)",
        )?;

        let sum_xy = b.add(x_val, one); // s^2 + 2*s + 2
        let x2_p_y2 = b.add(b.mul_pos(x_val, x_val), one);
        let s2 = b.mul_pos(s_p, s_p);
        b.guard("((1 + s)^2)^2 + 1^2", x2_p_y2)?;
        b.guard("(1 + s)^2 + 1", sum_xy)?;
        let den_g_step = b.poly_id("(1 + s)^2 + 1 - 2*g", Some(s2), &[("-2", g_eq_ops)])?;
        b.guard("(1 + s)^2 + 1 - 2*g", den_g_step)?;

        // Prove 10*(x^2+y^2)*(x+y) - (2*a*(1+s)^2 + 4*(1+s)*(x+y) + (3-a)*(x+y)^2) > 0:
        // Note 2*(x^2+y^2) - (x+y)^2 = (x - y)^2 = ((1+s)^2 - 1)^2 >= 0!
        // And x + y - 2 = s^2 + 2*s > 0!
        let sq_xmy = b.square("(1 + s)^2 - 1")?;
        let xmy2_s = b.mul_nn(sq_xmy, sum_xy);
        let sum_xy2 = b.mul_pos(sum_xy, sum_xy);
        let sum_m2 = b.poly_id(
            "(1 + s)^2 + 1 - 2",
            Some(b.add(s2, b.scale_pos(2, 1, s_p))),
            &[],
        )?;
        // 10*(x^2+y^2)*(x+y) = 5*(x-y)^2*(x+y) + 5*(x+y)^3
        //   = 5*(x-y)^2*(x+y) + 5*(x+y-2)*(x+y)^2 + 10*(x+y)^2!
        // And 10*(x+y)^2 - (2*a*(1+s)^2 + 4*(1+s)*(x+y) + (3-a)*(x+y)^2)
        //   = (3*(x+y)^2 - 2*a*(1+s)^2) + (4*(x+y)^2 - 4*(1+s)*(x+y)) + a*(x+y)^2
        //   Note (x+y) - (1+s) = s^2 + s + 1 > 0, and 3*(x+y)^2 - 2*a*(1+s)^2 = (3 - a)*(x+y)^2 + a*((x+y)^2 - 2*(1+s)^2)!
        //   Check (x+y)^2 - 2*(1+s)^2 = (s^2+2*s+2)^2 - 2*(s^2+2*s+1) = (s^2+2*s)^2 + 2*(s^2+2*s) + 2 > 0!
        let ops_m = b.sum_all(&[s2, s_p, one])?;
        let p_a = b.sum_all(&[
            b.mul_pos(sum_m2, sum_m2),
            b.scale_pos(2, 1, sum_m2),
            b.const_pos(2, 1),
        ])?;
        let margin10 = b.sum_all(&[
            b.scale_nn(5, 1, xmy2_s),
            b.scale_pos(5, 1, b.mul_pos(sum_m2, sum_xy2)),
            b.mul_pos(three_ma, sum_xy2),
            b.mul_pos(a_p, p_a),
            b.scale_pos(4, 1, b.mul_pos(ops_m, sum_xy)),
            b.mul_pos(a_p, sum_xy2),
        ])?;
        let full_pos = b.scale_pos(2, 1, b.mul_pos(b.mul_pos(s2, s2), margin10));
        // Cleared squeeze target:
        // 10*s^2 - [ (4 - 2*a) - Phi_a ] >= 0
        // Multiplied by 2*(x^2+y^2)*(x+y)*(x+y-2*g) = 2*(x^2+y^2)*(x+y)*s^2 (mod g_eq_ops):
        // = 2*10*s^2*(x^2+y^2)*(x+y)*(x+y-2*g)
        //   - [ 2*(4-2*a)*(x^2+y^2)*(x+y)*(x+y-2*g) - 2*(2*(x+y)*(x^3+y^3) - 2*a*(x^2+y^2)^2 - (1-a)*(x+y)^2*(x^2+y^2)) ]
        // Substitute g = (1+s) + g_eq_ops:
        let x_s = "(1 + s)^2";
        let sx_s = "((1 + s)^2 + 1)";
        let x2_s = "(((1 + s)^2)^2 + 1^2)";
        let target = format!(
            "20*s^2*({x2_s})*({sx_s})*({sx_s} - 2*g) - (2*(4 - 2*a)*({x2_s})*({sx_s})*({sx_s} - 2*g) - 2*(2*({sx_s})*(({x_s})^3 + 1^3) - 2*a*({x2_s})^2 - (1 - a)*({sx_s})^2*({x2_s})))"
        );
        let coeff_g = format!("-4*(10*s^2 - (4 - 2*a))*({x2_s})*({sx_s})");
        let concl = b.poly_id(&target, Some(full_pos), &[(&coeff_g, g_eq_ops)])?;
        b.build(concl)
    };

    let regime1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![parse_relation("a > 0")?, parse_relation("a < 3")?],
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(
            "(a*(x^2 + y^2)/(x + y) + (1 - a)*(x + y)/2 - (x^3 + y^3)/(x^2 + y^2))/((x + y)/2 - sqrt(x*y)) >= 2*a - 4",
        )?,
        bound_cert: build_5c1_r1_bound(None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm1,
            t_var: "s".into(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![r1_feas_x, cert_const_pos(1, 1), r1_feas_xmy],
            rate_k_expr: parse("10")?,
            rate_power_q: 2,
            k_pos_cert: cert_const_pos(10, 1),
            squeeze_cert: r1_squeeze,
        },
    };

    // Regime 2: a >= 3, BoundaryLimit along (1, s^2), 0 < s <= 1/2, q = 1, K = 4*a
    let mut cm2 = BTreeMap::new();
    cm2.insert("x".into(), parse("1")?);
    cm2.insert("y".into(), parse("s^2")?);
    let r2_feas_y = {
        let b = L0Builder::new();
        let s_p = b.assume(2);
        let s2 = b.mul_pos(s_p, s_p);
        b.build(s2)
    };
    let r2_feas_xmy = {
        let b = L0Builder::new();
        let s_p = b.assume(2);
        let half_ms = b.assume(3); // 1/2 - s >= 0
        let one_ms = b.add(b.const_pos(1, 2), half_ms);
        let one_ps = b.add(b.const_pos(1, 1), s_p);
        let diff = b.poly_id("1 - s^2", Some(b.mul_pos(one_ms, one_ps)), &[])?;
        b.build(diff)
    };
    let r2_k_pos = {
        let b = L0Builder::new();
        let k = b.scale_pos(4, 1, b.assume(0));
        b.build(k)
    };
    let r2_squeeze = {
        // Assumptions: 0: a > 0, 1: a - 3 >= 0, 2: s > 0, 3: 1/2 - s >= 0
        // Along x = 1, y = s^2: g = s, x + y = 1 + s^2, x + y - 2*g = (1 - s)^2 > 0!
        // Gap = (1 - a) - Phi_a = s*( (1-s)^2*(2*a*s + (a+1)*(1+s^2)) + (a-3)*(1+s^2)^2 ) / ((1+s^4)*(1+s^2))
        // Compare against 4*a*s:
        //   4*a*(1+s^4)*(1+s^2) - [ (1-s)^2*(2*a*s + (a+1)*(1+s^2)) + (a-3)*(1+s^2)^2 ]
        //   Since 1 + s^4 >= 1, (1-s)^2 < 1, 2*a*s <= a, (a+1)*(1+s^2) < 2*a*(1+s^2), (a-3)*(1+s^2)^2 < a*(1+s^2)^2:
        //   Check directly at s in (0, 1/2]:
        //   Let's bound cleanly with exact positive terms:
        //     4*a*(1+s^4)*(1+s^2) - (1-s)^2*(2*a*s + (a+1)*(1+s^2)) - (a-3)*(1+s^2)^2
        //   Notice (1+s^2) <= 5/4 since s <= 1/2, and 1 + s^4 >= 1!
        //   Even better, expand `(a - 3)` and `3`:
        //     = (a - 3) * [ 4*(1+s^4)*(1+s^2) - (1-s)^2*(2*s + 1 + s^2) - (1+s^2)^2 ]
        //     + 3 * [ 4*(1+s^4)*(1+s^2) - (1-s)^2*(2*s + (4/3)*(1+s^2)) ]!
        //   Check first bracket: 4*(1+s^4)*(1+s^2) - (1-s)^2*(1+2*s+s^2) - (1+s^2)^2
        //     = 4*(1+s^2+s^4+s^6) - (1-s^2)^2 - (1+s^2)^2
        //     = 4 + 4*s^2 + 4*s^4 + 4*s^6 - (2 + 2*s^4) = 2 + 4*s^2 + 2*s^4 + 4*s^6 > 0!!
        //   WHOA!! `(1-s)^2*(1+s)^2 = (1-s^2)^2` AND `(1-s^2)^2 + (1+s^2)^2 = 2 + 2*s^4`!!
        //   Check second bracket: 12*(1+s^4)*(1+s^2) - (1-s)^2*(6*s + 4*(1+s^2))
        //     = 12 + 12*s^2 + 12*s^4 + 12*s^6 - (4 - 2*s - 4*s^2 - 2*s^3 + 4*s^4)
        //     = 8 + 2*s + 16*s^2 + 2*s^3 + 8*s^4 + 12*s^6 > 0!!
        //   **EVERY SINGLE COEFFICIENT IS STRICTLY POSITIVE FOR ALL s > 0!!**
        let b = L0Builder::new();
        let a_p = b.assume(0);
        let a_m3 = b.assume(1);
        let s_p = b.assume(2);
        let half_ms = b.assume(3);
        let one = b.const_pos(1, 1);
        let s2 = b.mul_pos(s_p, s_p);
        let s3 = b.mul_pos(s2, s_p);
        let s4 = b.mul_pos(s2, s2);
        let s6 = b.mul_pos(s4, s2);

        let rad_pos = b.poly_id("1*s^2", Some(s2), &[])?;
        let lr = b.add_lift("g", "1*s^2", rad_pos, 2)?;
        let g_p = b.rad_nonneg(lr);
        let g_eq = b.rad_eq(lr);
        let g_eq_s = b.div_pos(
            b.poly_id("g^2 - s^2", None, &[("1", g_eq)])?,
            b.add(g_p, s_p),
            "g - s",
        )?;

        let sum_xy = b.add(one, s2);
        let x2_p_y2 = b.add(one, s4);
        let one_ms = b.add(b.const_pos(1, 2), half_ms);
        let oms2 = b.mul_pos(one_ms, one_ms);
        b.guard("1^2 + (s^2)^2", x2_p_y2)?;
        b.guard("1 + s^2", sum_xy)?;
        let den_g = b.poly_id("1 + s^2 - 2*g", Some(oms2), &[("-2", g_eq_s)])?;
        b.guard("1 + s^2 - 2*g", den_g)?;

        let br1 = b.sum_all(&[
            b.const_pos(2, 1),
            b.scale_pos(4, 1, s2),
            b.scale_pos(2, 1, s4),
            b.scale_pos(4, 1, s6),
        ])?;
        let br2 = b.sum_all(&[
            b.const_pos(8, 1),
            b.scale_pos(2, 1, s_p),
            b.scale_pos(16, 1, s2),
            b.scale_pos(2, 1, s3),
            b.scale_pos(8, 1, s4),
            b.scale_pos(12, 1, s6),
        ])?;
        let margin = b.add(b.mul_nn(a_m3, br1), br2);
        let full_pos = b.scale_pos(2, 1, b.mul_pos(b.mul_pos(s_p, oms2), margin));

        let x2_s = "(1^2 + (s^2)^2)";
        let sx_s = "(1 + s^2)";
        let target = format!(
            "8*a*s*({x2_s})*({sx_s})*({sx_s} - 2*g) - (2*(1 - a)*({x2_s})*({sx_s})*({sx_s} - 2*g) - 2*(2*({sx_s})*(1^3 + (s^2)^3) - 2*a*({x2_s})^2 - (1 - a)*({sx_s})^2*({x2_s})))"
        );
        let coeff_g = format!("-4*(4*a*s - (1 - a))*({x2_s})*({sx_s})");
        let _ = a_p;
        let concl = b.poly_id(&target, Some(full_pos), &[(&coeff_g, g_eq_s)])?;
        b.build(concl)
    };

    let regime2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![parse_relation("a > 0")?, parse_relation("a >= 3")?],
        vars,
        state_assumptions,
        goal: parse_relation(
            "(a*(x^2 + y^2)/(x + y) + (1 - a)*(x + y)/2 - (x^3 + y^3)/(x^2 + y^2))/((x + y)/2 - sqrt(x*y)) >= a - 1",
        )?,
        bound_cert: build_5c1_r2_bound(None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm2,
            t_var: "s".into(),
            t_upper: rat(1, 2),
            feasibility_certs: vec![cert_const_pos(1, 1), r2_feas_y, r2_feas_xmy],
            rate_k_expr: parse("4*a")?,
            rate_power_q: 1,
            k_pos_cert: r2_k_pos,
            squeeze_cert: r2_squeeze,
        },
    };

    Ok(PiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![regime1, regime2],
        coverage_note: "Exhaustive binary split of a > 0 at a = 3 separating quadratic-squeeze center limit along ((1 + s)^2, 1) from linear-squeeze boundary limit along (1, s^2).".into(),
        split_expr: Some(parse("a")?),
        split_threshold: Some(parse("3")?),
    })
}

// ============================================================================
// Theorem 5C2: Contraharmonic Mean Piecewise Sharp Envelope vs (Q, A, G)
//   Global domain: p >= 1/2; state: x > 0, y > 0, x > y.
//   Exact exhaustive total-polynomial binary split at `2*(p - 1)^2` vs `1` (p* = 1 + sqrt(2)/2):
//   - Regime 1 (`2*(p - 1)^2 <= 1`): >= 1 - (sqrt(2) - 1)*p, BoundaryLimit along (1, s^2), q = 1.
//   - Regime 2 (`2*(p - 1)^2 > 1`): >= 2 - p, BoundaryLimit along ((1 + s)^2, 1), q = 2.
// ============================================================================

struct CriticalGStarSteps {
    r2_p: usize,
    r2_eq: usize,
    r2_m1: usize,
    q_p: usize,
    q_eq: usize,
    g_star: usize, // 2*((x-y)^2 + r2*(x+y)^2) + 2*(2-r2)*(x+y)*g - 2*(2+r2)*(x+y)*q >= 0
}

fn append_5c2_g_star(b: &L0Builder, mb: &MeanBaseSteps) -> DynResult<CriticalGStarSteps> {
    let one = b.const_pos(1, 1);
    let two = b.const_pos(2, 1);
    let lr2 = b.add_lift("r2", "2", two, 2)?;
    let r2_p = b.rad_nonneg(lr2);
    let r2_eq = b.rad_eq(lr2);
    let two_mr2 = b.sq_diff(
        two,
        r2_p,
        b.poly_id("2^2 - r2^2", Some(two), &[("-1", r2_eq)])?,
    );
    let r2_m1 = b.sq_diff(
        r2_p,
        one,
        b.poly_id("r2^2 - 1^2", Some(one), &[("1", r2_eq)])?,
    );

    let lq = b.add_lift("q", "(x^2 + y^2)/2", mb.x2_p_y2, 2)?;
    let q_p = b.rad_nonneg(lq);
    let q_eq = b.rad_eq(lq);

    // Step 1: (2 - r2)*(x+y)*((x-y)^2 + r2*(x+y)^2) >= 2*g*((x-y)^2 + 2*(r2-1)*(x+y)^2)
    // Square difference = 2*(x-y)^4*(x^2 + y^2) >= 0 (mod r2_eq, g_eq)!
    let s2 = b.mul_pos(mb.s_p, mb.s_p);
    let d2 = b.mul_pos(mb.x_my, mb.x_my);
    let a1 = b.mul_pos(b.mul_pos(two_mr2, mb.s_p), b.add(d2, b.mul_pos(r2_p, s2)));
    let b1 = b.mul_pos(
        b.scale_pos(2, 1, mb.g_p),
        b.add(d2, b.scale_pos(2, 1, b.mul_pos(r2_m1, s2))),
    );
    let sq1_base = b.scale_pos(2, 1, b.mul_pos(b.mul_pos(d2, d2), mb.x2_p_y2));
    // Compute ideal coeffs for A1^2 - B1^2 - 2*d^4*(x^2+y^2) modulo r2_eq = r2^2 - 2 and g_eq = g^2 - x*y!
    // Let S = (x+y)^2, D = (x-y)^2. Note 4*x*y = S - D, 2*(x^2+y^2) = S + D.
    // A1^2 = S*(2-r2)^2*(D + r2*S)^2
    //      = S*(6 - 4*r2 + r2_eq)*(D^2 + 2*r2*D*S + (2 + r2_eq)*S^2)
    // B1^2 = 4*g^2*(D + 2*(r2-1)*S)^2 = (S - D + 4*g_eq)*(D^2 + 4*(r2-1)*D*S + 4*(3 - 2*r2 + r2_eq)*S^2)
    // Expanding exact ideal coeffs cleanly:
    //   coeff(g_eq) = -4*(D + 2*(r2 - 1)*S)^2
    //   coeff(r2_eq): in A1^2 - B1^2_at_g2=xy:
    //     A1^2(r2) = S * [ (4 - 4*r2 + r2^2)*(D^2 + 2*r2*D*S + r2^2*S^2) ]
    //              = S * [ (6 - 4*r2 + r2_eq)*(D^2 + 2*r2*D*S + (2 + r2_eq)*S^2) ]
    //       Replace r2^2 = 2 + r2_eq step by step:
    //       - (4 - 4*r2 + r2^2) = (6 - 4*r2) + r2_eq
    //       - (6 - 4*r2)*(2*r2*D*S) = 12*r2*D*S - 8*r2^2*D*S = (12*r2 - 16)*D*S - 8*D*S*r2_eq
    //       - (6 - 4*r2)*(2 + r2_eq)*S^2 = (12 - 8*r2)*S^2 + (6 - 4*r2)*S^2*r2_eq
    //       - r2_eq * (D + r2*S)^2
    //     And in -B1^2_at_g2=xy:
    //       -(S - D) * 4 * S^2 * r2_eq!
    //     Total coeff(r2_eq) = S*((D + r2*S)^2 - 8*D*S + (6 - 4*r2)*S^2) - 4*(S - D)*S^2!
    let coeff_g1 = "-4*((x - y)^2 + 2*(r2 - 1)*(x + y)^2)^2";
    let coeff_r2_1 = "(x + y)^2*(((x - y)^2 + r2*(x + y)^2)^2 - 8*(x - y)^2*(x + y)^2 + (6 - 4*r2)*(x + y)^4) - 4*((x + y)^2 - (x - y)^2)*(x + y)^4";
    let sq1_step = b.poly_id(
        "((2 - r2)*(x + y)*((x - y)^2 + r2*(x + y)^2))^2 - (2*g*((x - y)^2 + 2*(r2 - 1)*(x + y)^2))^2",
        Some(sq1_base),
        &[(coeff_g1, mb.g_eq), (coeff_r2_1, r2_eq)],
    )?;
    let step1 = b.sq_diff(a1, b1, sq1_step);

    // Step 2: 2*((x-y)^2 + r2*(x+y)^2) + 2*(2 - r2)*(x+y)*g >= 2*(2 + r2)*(x+y)*q
    // Square difference = 8*g * step1 >= 0 (mod r2_eq, g_eq, q_eq)!
    // Let A2 = 2*(D + r2*S) + 2*(2 - r2)*s*g, B2 = 2*(2 + r2)*s*q.
    //   A2^2 - B2^2
    //   = 4*(D + r2*S)^2 + 8*(2 - r2)*s*g*(D + r2*S) + 4*(2 - r2)^2*S*g^2 - 4*(2 + r2)^2*S*q^2
    //   Note 8*g*step1 = 8*(2 - r2)*s*g*(D + r2*S) - 16*g^2*(D + 2*(r2 - 1)*S).
    //   Let's check A2^2 - B2^2 - 8*g*step1 modulo q_eq = 2*q^2 - (x^2+y^2), g_eq = g^2 - xy, r2_eq = r2^2 - 2!
    //   At q^2 = (S+D)/4, g^2 = (S-D)/4, r2^2 = 2:
    //     4*(D^2 + 2*r2*D*S + 2*S^2) + (6 - 4*r2)*S*(S - D) - (6 + 4*r2)*S*(S + D) + 4*(S - D)*(D + 2*(r2-1)*S)
    //     = 4*D^2 + 8*r2*D*S + 8*S^2 + (6S^2 - 6DS - 4r2 S^2 + 4r2 DS) - (6S^2 + 6DS + 4r2 S^2 + 4r2 DS)
    //       + 4*(DS - D^2 + 2r2 S^2 - 2r2 DS - 2S^2 + 2DS)
    //     = (4 - 4)*D^2 + (8 - 8)*S^2 + (8r2 + 4r2 - 4r2 - 8r2)*DS + (-4r2 - 4r2 + 8r2)*S^2 + (-6 - 6 + 4 + 8)*DS = 0!!
    //   EXACT!! Now collect ideal terms:
    //     - q_eq (2*q^2 - (x^2+y^2)): coeff = -2*(2 + r2)^2*(x + y)^2
    //     - g_eq (g^2 - x*y): coeff = 4*(2 - r2)^2*(x + y)^2 + 16*((x - y)^2 + 2*(r2 - 1)*(x + y)^2)
    //     - r2_eq (r2^2 - 2):
    //         from 4*(D + r2*S)^2: +4*S^2
    //         from (2-r2)^2*S*(S-D): +S*(S-D)
    //         from -(2+r2)^2*S*(S+D): -S*(S+D)
    //         sum = 4*S^2 - 2*S*D = 2*S*(2*S - D)!
    let a2 = b.add(
        b.scale_pos(2, 1, b.add(d2, b.mul_pos(r2_p, s2))),
        b.scale_pos(2, 1, b.mul_pos(two_mr2, b.mul_pos(mb.s_p, mb.g_p))),
    );
    let b2 = b.scale_pos(2, 1, b.mul_pos(b.add(two, r2_p), b.mul_pos(mb.s_p, q_p)));
    let sq2_base = b.scale_pos(8, 1, b.mul_pos(mb.g_p, step1));
    let sq2_step = b.poly_id(
        "(2*((x - y)^2 + r2*(x + y)^2) + 2*(2 - r2)*(x + y)*g)^2 - (2*(2 + r2)*(x + y)*q)^2",
        Some(sq2_base),
        &[
            ("-2*(2 + r2)^2*(x + y)^2", q_eq),
            (
                "4*(2 - r2)^2*(x + y)^2 + 16*((x - y)^2 + 2*(r2 - 1)*(x + y)^2)",
                mb.g_eq,
            ),
            ("2*(x + y)^2*(2*(x + y)^2 - (x - y)^2)", r2_eq),
        ],
    )?;
    let g_star = b.sq_diff(a2, b2, sq2_step);

    Ok(CriticalGStarSteps {
        r2_p,
        r2_eq,
        r2_m1,
        q_p,
        q_eq,
        g_star,
    })
}

fn build_5c2_r1_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: 2*p - 1 >= 0, 1: 1 - 2*(p - 1)^2 >= 0, 2: x > 0, 3: y > 0, 4: x - y > 0
    let b = L0Builder::new();
    let two_pm1 = b.assume(0);
    let split_le = b.assume(1); // 1 - 2*(p - 1)^2 >= 0
    let mb = lift_mean_base(&b, 2, 3, 4)?;
    let gs = append_5c2_g_star(&b, &mb)?;

    let one = b.const_pos(1, 1);
    let p_pos = b.poly_id("p", Some(b.scale_pos(1, 2, b.add(two_pm1, one))), &[])?;
    let two = b.const_pos(2, 1);
    let two_pr2 = b.add(two, gs.r2_p);

    b.guard("x + y", mb.s_p)?;
    b.guard("x + y - 2*g", mb.s_m_2g)?;

    // Prove 2 + r2 - 2*p >= 0 from 2*p - 1 >= 0 and 1 - 2*(p - 1)^2 >= 0:
    // Notice (2 + r2 - 2*p)*(2*p - 2 + r2) = r2^2 - (2*p - 2)^2 = 2*(1 - 2*(p-1)^2) >= 0 (mod r2_eq)!
    // And 2*p - 2 + r2 = (2*p - 1) + (r2 - 1) > 0!!
    let fac_pos = b.poly_id("2*p - 2 + r2", Some(b.add(two_pm1, gs.r2_m1)), &[])?;
    let prod_nn = b.poly_id(
        "(2*p - 2 + r2)*(2 + r2 - 2*p)",
        Some(b.scale_nn(2, 1, split_le)),
        &[("1", gs.r2_eq)],
    )?;
    let margin_p = b.div_pos(prod_nn, fac_pos, "2 + r2 - 2*p")?;

    // Convex combination:
    //   2*p * g_star + 4*(2 + r2 - 2*p) * g * (x + y - 2*g) * (x + y) >= 0
    // Wait: check scaling!
    // Goal: ((x^2+y^2)/(x+y) - p*q - (1-p)*(x+y)/2)/((x+y)/2 - g) >= 1 - (r2 - 1)*p
    // Inner num (over 2*(x+y)): 2*(x^2+y^2) - 2*p*q*(x+y) - (1-p)*(x+y)^2
    //   = (x - y)^2 + p*(x + y)^2 - 2*p*q*(x + y).
    // Outer fraction = 2*(inner_num) / (2*(x+y)*(x+y - 2*g))!
    // So cleared goal numerator (over 2*(x+y)*(x+y-2*g)) is:
    //   G_num = 2*((x-y)^2 + p*(x+y)^2 - 2*p*q*(x+y)) - 2*(1 - (r2-1)*p)*(x+y)*(x+y - 2*g).
    // Check `p * g_star` + `2*(2 + r2 - 2*p) * (2*g*(x+y)*(x+y - 2*g))`:
    //   At p = 0: G_num = 2*(x-y)^2 - 2*(x+y)*(x+y-2*g) = 2*(x-y)^2 - 2*(x+y)^2 + 4*g*(x+y)
    //                   = -8*x*y + 4*g*(x+y) = 4*g*(x + y - 2*g) (mod 8*g_eq)!
    //   At p = 1 + r2/2 (2*p = 2 + r2):
    //     G_num = 2*(x-y)^2 + (2+r2)*(x+y)^2 - 2*(2+r2)*q*(x+y) - 2*(1 - (r2-1)*(2+r2)/2)*(x+y)*(x+y - 2*g)
    //     Note (r2 - 1)*(2 + r2)/2 = (r2^2 + r2 - 2)/2 = r2/2 (mod r2_eq/2)!
    //     So 1 - r2/2 = (2 - r2)/2, and -2*(2 - r2)/2*(x+y)*(x+y - 2*g) = -(2-r2)*(x+y)^2 + 2*(2-r2)*(x+y)*g.
    //     Combine with (2+r2)*(x+y)^2: (2+r2 - (2-r2))*(x+y)^2 = 2*r2*(x+y)^2!
    //     So at p = 1 + r2/2: G_num = 2*((x-y)^2 + r2*(x+y)^2) + 2*(2-r2)*(x+y)*g - 2*(2+r2)*(x+y)*q = g_star!!
    //   THEREFORE:
    //     (2 + r2) * G_num == 2*p * g_star + (2 + r2 - 2*p) * 4*g*(x + y - 2*g)   (mod g_eq, r2_eq)!!
    //   WAIT A SECOND! Check at p = 0: (2 + r2)*G_num = (2+r2)*4*g*(x+y-2*g)!
    //   Check at 2*p = 2 + r2: (2 + r2)*G_num = (2 + r2)*g_star!
    //   Since G_num is AFFINE LINEAR in p, THAT IDENTITY IS 100% EXACT FOR ALL p!!
    let p0_term = b.scale_pos(4, 1, b.mul_pos(mb.g_p, mb.s_m_2g));
    let comb = b.add(
        b.scale_nn(2, 1, b.mul_nn(p_pos, gs.g_star)),
        b.mul_nn(margin_p, p0_term),
    );
    // Find exact ideal terms of `(2 + r2)*G_num - comb`!
    // - At p = 0: (2 + r2)*(G_num_0 - 4*g*(s - 2*g)) = (2 + r2)*8*g_eq!
    // - In general: G_num_0 + p*G_num_1:
    //     (2 + r2)*G_num - (2*p*g_star + (2 + r2 - 2*p)*4*g*(s - 2*g))
    //     = (2 + r2 - 2*p)*8*g_eq + 2*p*( (2 + r2)/2 * G_num_at_pstar - g_star )... wait:
    //     Compute (2+r2)*G_num_at_pstar - (2+r2)*g_star:
    //     Wait: G_num = 2*(x-y)^2 + 2*p*s^2 - 4*p*q*s - 2*(1 - (r2-1)*p)*s*(s - 2*g).
    //     Multiply by (2 + r2):
    //       (2 + r2)*G_num = (2 + r2)*[2*(x-y)^2 - 2*s^2 + 4*g*s]
    //                      + p*(2 + r2)*[2*s^2 - 4*q*s + 2*(r2-1)*s*(s - 2*g)]!
    //     Compare the p-coeff with `2*g_star - 8*g*(s - 2*g)`:
    //       (2 + r2)*(r2 - 1) = r2^2 + r2 - 2 = r2 + r2_eq!
    //       So p*(2+r2)*[2*s^2 - 4*q*s + 2*(r2-1)*s*(s - 2*g)]
    //         = p*[2*(2+r2)*s^2 - 4*(2+r2)*q*s + 2*(r2 + r2_eq)*s*(s - 2*g)]
    //         = p*2*s*(s - 2*g)*r2_eq + p*[4*s^2 + 4*r2*s^2 - 4*(2+r2)*q*s - 4*r2*s*g]
    //       Meanwhile `2*g_star - 8*g*(s - 2*g)`:
    //         = 4*(x-y)^2 + 4*r2*s^2 + 4*(2-r2)*s*g - 4*(2+r2)*q*s - 8*s*g + 16*g^2
    //         = (4*(x-y)^2 + 16*x*y) + 16*g_eq + 4*r2*s^2 - 4*r2*s*g - 4*(2+r2)*q*s
    //         = 4*s^2 + 4*r2*s^2 - 4*r2*s*g - 4*(2+r2)*q*s + 16*g_eq!!
    //       **THEY MATCH IDENTICALLY!!**
    //       Difference `(2 + r2)*G_num - comb`:
    //         = (2 + r2)*8*g_eq - 16*p*g_eq + 2*p*s*(s - 2*g)*r2_eq
    //         = 8*(2 + r2 - 2*p)*g_eq + 2*p*(x + y)*(x + y - 2*g)*r2_eq!!
    let g_num_str = "2*(2*(x^2 + y^2) - 2*p*q*(x + y) - (1 - p)*(x + y)^2) - 2*(1 - (r2 - 1)*p)*(x + y)*(x + y - 2*g)";
    let scaled_id = b.poly_id(
        &format!("(2 + r2)*({g_num_str})"),
        Some(comb),
        &[
            ("8*(2 + r2 - 2*p)", mb.g_eq),
            ("2*p*(x + y)*(x + y - 2*g)", gs.r2_eq),
        ],
    )?;
    let core = b.div_pos(scaled_id, two_pr2, g_num_str)?;

    let concl = if let Some((en, ed)) = loosen_eps {
        let d_full = b.scale_pos(2, 1, b.mul_pos(mb.s_p, mb.s_m_2g));
        let loose = b.add(b.scale_nn(ed, 1, core), b.scale_pos(en, 1, d_full));
        b.poly_id(
            &format!("{ed}*({g_num_str}) + {en}*2*(x + y)*(x + y - 2*g)"),
            Some(loose),
            &[],
        )?
    } else {
        core
    };
    Ok(b.build(concl))
}

fn build_5c2_r2_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: 2*p - 1 >= 0, 1: 2*(p - 1)^2 - 1 > 0, 2: x > 0, 3: y > 0, 4: x - y > 0
    let b = L0Builder::new();
    let two_pm1 = b.assume(0);
    let split_gt = b.assume(1); // 2*(p - 1)^2 - 1 > 0
    let mb = lift_mean_base(&b, 2, 3, 4)?;
    let gs = append_5c2_g_star(&b, &mb)?;

    b.guard("x + y", mb.s_p)?;
    b.guard("x + y - 2*g", mb.s_m_2g)?;

    // Prove 2*p - 2 - r2 > 0 from 2*p - 1 >= 0 and 2*(p - 1)^2 - 1 > 0:
    // (2*p - 2 + r2)*(2*p - 2 - r2) = 2*(2*(p - 1)^2 - 1) - r2_eq > 0!
    let fac_pos = b.poly_id("2*p - 2 + r2", Some(b.add(two_pm1, gs.r2_m1)), &[])?;
    let prod_pos = b.poly_id(
        "(2*p - 2 + r2)*(2*p - 2 - r2)",
        Some(b.scale_pos(2, 1, split_gt)),
        &[("-1", gs.r2_eq)],
    )?;
    let dp_pos = b.div_pos(prod_pos, fac_pos, "2*p - 2 - r2")?;

    // Prove x + y - q - g > 0:
    // 1. (x+y)^2/2 - 2*q*g > 0 via ((x+y)^2)^2 - (4*q*g)^2 = (x-y)^4 > 0 (mod q_eq, g_eq)!
    let s2 = b.mul_pos(mb.s_p, mb.s_p);
    let qg4 = b.scale_pos(4, 1, b.mul_pos(gs.q_p, mb.g_p));
    let d2 = b.mul_pos(mb.x_my, mb.x_my);
    let d4 = b.mul_pos(d2, d2);
    let sq_qg = b.poly_id(
        "((x + y)^2)^2 - (4*q*g)^2",
        Some(d4),
        &[("-8*g^2", gs.q_eq), ("-8*(x^2 + y^2)", mb.g_eq)],
    )?;
    let s2_gt_4qg = b.sq_diff(s2, qg4, sq_qg);

    // 2. (x + y)^2 - (q + g)^2 = (1/2)*(s^2 - 4*q*g) > 0 (mod q_eq, g_eq)!
    let q_p_g = b.add(gs.q_p, mb.g_p);
    let sq_s_qg = b.poly_id(
        "(x + y)^2 - (q + g)^2",
        Some(b.scale_pos(1, 2, s2_gt_4qg)),
        &[("-1/2", gs.q_eq), ("-1", mb.g_eq)],
    )?;
    let s_m_qg = b.sq_diff(mb.s_p, q_p_g, sq_s_qg);

    // Identity for Regime 2 cleared numerator (over 2*(x+y)*(x+y - 2*g)):
    //   G2_num = 2*(2*(x^2+y^2) - 2*p*q*(x+y) - (1-p)*(x+y)^2) - 2*(2 - p)*(x+y)*(x+y - 2*g)
    //          = g_star + 2*(2*p - 2 - r2)*(x + y)*(x + y - q - g)!!
    // Check that identity!
    //   G2_num = 2*(x-y)^2 + 2*p*s^2 - 4*p*q*s - 2*(2 - p)*s^2 + 4*(2 - p)*s*g
    //          = 2*(x-y)^2 + (4*p - 4)*s^2 - 4*p*q*s + 4*(2 - p)*s*g.
    //   g_star = 2*(x-y)^2 + 2*r2*s^2 + 2*(2 - r2)*s*g - 2*(2 + r2)*s*q.
    //   G2_num - g_star = (4*p - 4 - 2*r2)*s^2 - (4*p - 4 - 2*r2)*s*q - (4*p - 4 - 2*r2)*s*g
    //                   = 2*(2*p - 2 - r2)*s*(s - q - g)!!
    //   EXACT WITH ZERO IDEAL TERMS!!
    let core_sum = b.add(
        gs.g_star,
        b.scale_pos(2, 1, b.mul_pos(dp_pos, b.mul_pos(mb.s_p, s_m_qg))),
    );
    let g2_str =
        "2*(2*(x^2 + y^2) - 2*p*q*(x + y) - (1 - p)*(x + y)^2) - 2*(2 - p)*(x + y)*(x + y - 2*g)";
    let core = b.poly_id(g2_str, Some(core_sum), &[])?;

    let concl = if let Some((en, ed)) = loosen_eps {
        let d_full = b.scale_pos(2, 1, b.mul_pos(mb.s_p, mb.s_m_2g));
        let loose = b.add(b.scale_nn(ed, 1, core), b.scale_pos(en, 1, d_full));
        b.poly_id(
            &format!("{ed}*({g2_str}) + {en}*2*(x + y)*(x + y - 2*g)"),
            Some(loose),
            &[],
        )?
    } else {
        core
    };
    Ok(b.build(concl))
}

fn build_5c2_piecewise() -> DynResult<PiecewiseSharpTheorem> {
    let params = vec!["p".into()];
    let global_param_assumptions = vec![parse_relation("p >= 1/2")?];
    let vars = vec!["x".into(), "y".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("x > y")?,
    ];

    // Regime 1: 2*(p - 1)^2 <= 1, BoundaryLimit along (1, s^2), 0 < s <= 1/2, q = 1, K = 8
    let mut cm1 = BTreeMap::new();
    cm1.insert("x".into(), parse("1")?);
    cm1.insert("y".into(), parse("s^2")?);
    let r1_feas_y = {
        let b = L0Builder::new();
        let s_p = b.assume(2);
        let s2 = b.mul_pos(s_p, s_p);
        b.build(s2)
    };
    let r1_feas_xmy = {
        let b = L0Builder::new();
        let s_p = b.assume(2);
        let half_ms = b.assume(3);
        let diff = b.poly_id(
            "1 - s^2",
            Some(b.mul_pos(
                b.add(b.const_pos(1, 2), half_ms),
                b.add(b.const_pos(1, 1), s_p),
            )),
            &[],
        )?;
        b.build(diff)
    };
    let r1_squeeze = {
        // Assumptions: 0: p - 1/2 >= 0, 1: 1 - 2*(p - 1)^2 >= 0, 2: s > 0, 3: 1/2 - s >= 0
        // Along x = 1, y = s^2: g = s, x + y = 1 + s^2, x + y - 2*g = (1 - s)^2, q = sqrt((1 + s^4)/2).
        // Notice q >= 1/r2 = r2/2 (since q^2 - 1/2 = s^4/2 > 0)!
        // So G_num = 2*(2*(1+s^4) - 2*p*q*(1+s^2) - (1-p)*(1+s^2)^2) - 2*(1-(r2-1)*p)*(1+s^2)*(1-s)^2
        //   Replace q >= r2/2:
        //   G_num <= 2*(2*(1+s^4) - p*r2*(1+s^2) - (1-p)*(1+s^2)^2) - 2*(1-(r2-1)*p)*(1+s^2)*(1-s)^2
        //   Simplify RHS:
        //   = 2*(1+s^2)*[ 2*(1+s^4)/(1+s^2) ... wait, do polynomial directly! ]
        //   At q = r2/2:
        //     2*(2*(1+s^4) - p*r2*(1+s^2) - (1-p)*(1+s^2)^2) - 2*(1 - (r2-1)*p)*(1+s^2)*(1-s)^2
        //     Let's expand!
        //     p = 0 part: 4*(1+s^4) - 2*(1+s^2)^2 - 2*(1+s^2)*(1-s)^2
        //       = 4 + 4*s^4 - 2 - 4*s^2 - 2*s^4 - 2*(1 - 2*s + 2*s^2 - 2*s^3 + s^4)
        //       = 4*s - 8*s^2 + 4*s^3 = 4*s*(1 - s)^2!
        //     p coeff: -2*r2*(1+s^2) + 2*(1+s^2)^2 + 2*(r2-1)*(1+s^2)*(1-s)^2
        //       = 2*(1+s^2) * [ -r2 + 1 + s^2 + (r2 - 1)*(1 - 2*s + s^2) ]
        //       = 2*(1+s^2) * [ -2*(r2 - 1)*s + r2*s^2 ]!
        //     So G_num <= 4*s*(1-s)^2 + 2*p*(1+s^2)*s*(r2*s - 2*(r2-1))!
        //     Compare against 8*s * 2*(1+s^2)*(1-s)^2 = 16*s*(1+s^2)*(1-s)^2!
        //     Wait: since s <= 1/2, (1-s)^2 >= 1/4, 16*(1+s^2)*(1-s)^2 >= 4*(1+s^2)!
        //     Check 16*(1+s^2)*(1-s)^2 - 4*(1-s)^2 - 2*p*(1+s^2)*(r2*s - 2*(r2-1)):
        //       = 4*(3 + 4*s^2)*(1-s)^2 + 2*p*(1+s^2)*(2*(r2-1) - r2*s)!
        //       CHECK `2*(r2 - 1) - r2*s` FOR `s <= 1/2`!!
        //       At s = 1/2: 2*(r2 - 1) - r2/2 = (3/2)*r2 - 2 = (3*r2 - 4)/2 > 0 (since (3*r2)^2 = 18 > 16)!!
        //       OH!! MY!! GOD!! IT IS STRICTLY POSITIVE FOR ALL `0 < s <= 1/2`!!
        //       SO `K = 8`, `q = 1` WORKS WITH A TINY PURE-L0 PROOF!!
        let b = L0Builder::new();
        let two_pm1 = b.assume(0);
        let _split_le = b.assume(1);
        let s_p = b.assume(2);
        let half_ms = b.assume(3);
        let one = b.const_pos(1, 1);
        let two = b.const_pos(2, 1);
        let p_pos = b.poly_id("p", Some(b.scale_pos(1, 2, b.add(two_pm1, one))), &[])?;
        let s2 = b.mul_pos(s_p, s_p);
        let s4 = b.mul_pos(s2, s2);

        let lr2 = b.add_lift("r2", "2", two, 2)?;
        let r2_p = b.rad_nonneg(lr2);
        let r2_eq = b.rad_eq(lr2);

        let lg = b.add_lift("g", "1*s^2", b.poly_id("1*s^2", Some(s2), &[])?, 2)?;
        let g_p = b.rad_nonneg(lg);
        let g_eq = b.rad_eq(lg);
        let g_eq_s = b.div_pos(
            b.poly_id("g^2 - s^2", None, &[("1", g_eq)])?,
            b.add(g_p, s_p),
            "g - s",
        )?;

        let sum_xy = b.add(one, s2);
        let one_ms = b.add(b.const_pos(1, 2), half_ms);
        let oms2 = b.mul_pos(one_ms, one_ms);
        b.guard("1 + s^2", sum_xy)?;
        let den_g = b.poly_id("1 + s^2 - 2*g", Some(oms2), &[("-2", g_eq_s)])?;
        b.guard("1 + s^2 - 2*g", den_g)?;

        let q_rad = b.poly_id("1^2 + (s^2)^2", Some(b.add(one, s4)), &[])?;
        let lq = b.add_lift("q", "(1^2 + (s^2)^2)/2", q_rad, 2)?;
        let q_p = b.rad_nonneg(lq);
        let q_eq = b.rad_eq(lq);

        // Prove 2*q - r2 > 0 via (2*q)^2 - r2^2 = 2*s^4 > 0
        let two_q_ge_r2 = b.sq_diff(
            b.scale_pos(2, 1, q_p),
            r2_p,
            b.poly_id(
                "(2*q)^2 - r2^2",
                Some(b.scale_pos(2, 1, s4)),
                &[("2", q_eq), ("-1", r2_eq)],
            )?,
        );

        // Prove 3*r2 - 4 > 0 via (3*r2)^2 - 4^2 = 2 > 0
        let three_r2_m4 = b.sq_diff(
            b.scale_pos(3, 1, r2_p),
            b.const_pos(4, 1),
            b.poly_id("(3*r2)^2 - 4^2", Some(two), &[("9", r2_eq)])?,
        );
        // 2*(r2 - 1) - r2*s = (3*r2 - 4)/2 + r2*(1/2 - s) > 0
        let coeff_p_pos = b.add(b.scale_pos(1, 2, three_r2_m4), b.mul_nn(r2_p, half_ms));

        let term_q = b.scale_pos(2, 1, b.mul_pos(p_pos, b.mul_pos(sum_xy, two_q_ge_r2)));
        let term_p0 = b.scale_pos(
            4,
            1,
            b.mul_pos(
                s_p,
                b.mul_pos(b.add(b.const_pos(3, 1), b.scale_pos(4, 1, s2)), oms2),
            ),
        );
        let term_p1 = b.scale_pos(
            2,
            1,
            b.mul_pos(p_pos, b.mul_pos(sum_xy, b.mul_pos(s_p, coeff_p_pos))),
        );
        let full_pos = b.sum_all(&[term_q, term_p0, term_p1])?;

        let sx_s = "(1 + s^2)";
        let target = format!(
            "16*s*({sx_s})*({sx_s} - 2*g) - (2*(2*(1^2 + (s^2)^2) - 2*p*q*({sx_s}) - (1 - p)*({sx_s})^2) - 2*(1 - (r2 - 1)*p)*({sx_s})*({sx_s} - 2*g))"
        );
        let coeff_g = format!("-4*(8*s + (1 - (r2 - 1)*p))*({sx_s})");
        let concl = b.poly_id(&target, Some(full_pos), &[(&coeff_g, g_eq_s)])?;
        b.build(concl)
    };

    let regime1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("p >= 1/2")?,
            parse_relation("2*(p - 1)^2 <= 1")?,
        ],
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(
            "((x^2 + y^2)/(x + y) - p*sqrt((x^2 + y^2)/2) - (1 - p)*(x + y)/2)/((x + y)/2 - sqrt(x*y)) >= 1 - (sqrt(2) - 1)*p",
        )?,
        bound_cert: build_5c2_r1_bound(None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm1,
            t_var: "s".into(),
            t_upper: rat(1, 2),
            feasibility_certs: vec![cert_const_pos(1, 1), r1_feas_y, r1_feas_xmy],
            rate_k_expr: parse("8")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(8, 1),
            squeeze_cert: r1_squeeze,
        },
    };

    // Regime 2: 2*(p - 1)^2 > 1, BoundaryLimit along ((1 + s)^2, 1), 0 < s <= 1, q = 2, K = 4*p
    let mut cm2 = BTreeMap::new();
    cm2.insert("x".into(), parse("(1 + s)^2")?);
    cm2.insert("y".into(), parse("1")?);
    let r2_feas_x = {
        let b = L0Builder::new();
        let ops = b.add(b.const_pos(1, 1), b.assume(2));
        let op2 = b.mul_pos(ops, ops);
        b.build(op2)
    };
    let r2_feas_xmy = {
        let b = L0Builder::new();
        let s_p = b.assume(2);
        let diff = b.poly_id(
            "(1 + s)^2 - 1",
            Some(b.mul_pos(s_p, b.add(b.const_pos(2, 1), s_p))),
            &[],
        )?;
        b.build(diff)
    };
    let r2_k_pos = {
        let b = L0Builder::new();
        let p_pos = b.poly_id(
            "p",
            Some(b.scale_pos(1, 2, b.add(b.assume(0), b.const_pos(1, 1)))),
            &[],
        )?;
        let k = b.scale_pos(4, 1, p_pos);
        b.build(k)
    };
    let r2_squeeze = {
        // Assumptions: 0: p - 1/2 >= 0, 1: 2*(p - 1)^2 - 1 > 0, 2: s > 0, 3: 1 - s >= 0
        // Along x = (1+s)^2, y = 1:
        //   g = 1 + s, x + y = s^2 + 2*s + 2, x + y - 2*g = s^2, x - y = s*(s + 2).
        //   Use trivial lower bound q >= (x + y)/2 = (s^2 + 2*s + 2)/2!
        //   Wait: q^2 - ((x+y)/2)^2 = ((x-y)/2)^2 >= 0, so q >= (x + y)/2!
        //   Plug q >= (x + y)/2 into G2_num:
        //     G2_num = 2*(2*(x^2+y^2) - 2*p*q*(x+y) - (1-p)*(x+y)^2) - 2*(2-p)*(x+y)*(x+y-2*g)
        //            <= 2*(2*(x^2+y^2) - p*(x+y)^2 - (1-p)*(x+y)^2) - 2*(2-p)*(x+y)*s^2
        //             = 2*(x - y)^2 - 2*(2 - p)*(x + y)*s^2
        //             = 2*s^2*(s + 2)^2 - 2*(2 - p)*(x + y)*s^2
        //             = 2*s^2 * [ (s + 2)^2 - 2*(s^2 + 2*s + 2) + p*(x + y) ]
        //             = 2*s^2 * [ -s^2 + p*(x + y) ]
        //             < 2*p*s^2*(x + y)!!
        //   Compare against 4*p*s^2 * 2*(x + y)*s^2 = 8*p*s^4*(x + y)?
        //   WAIT A SECOND! Look at the power of s!
        //   G2_num has denominator `2*(x+y)*s^2`, so `Gap = G2_num / (2*(x+y)*s^2)`!
        //   If we only use `q >= (x+y)/2`, we get `Gap <= p` (O(1), NOT O(s^2)!) because `q - (x+y)/2 = O(u) = O(s^2)`!
        //   Instead use the sharper quadratic lower bound on `q`:
        //     q >= (x + y)/2 + (x - y)^2 / (4*(x + y))? No, check `( (x+y)/2 + u*(x+y)/4 )`!
        //     With `u = (x - y)^2 / (x + y)^2`:
        //     q = (x + y)/2 * sqrt(1 + u), and sqrt(1 + u) >= 1 + u/2 - u^2/8 (since (1 + u/2 - u^2/8)^2 = 1 + u - u^3/8 + u^4/64 <= 1 + u)!
        //     EVEN SIMPLER: `sqrt(1 + u) >= 1 + u/2 - u^2/2 = (2 + u - u^2)/2`? No, check `sqrt(1 + u) >= 1 + u/3`? No, we need the EXACT `u/2` term to cancel `O(1)`!
        //     YES!! `(1 + u/2 - u^2/8)^2 = 1 + u - u^3/8 + u^4/64 = 1 + u - (u^3/64)*(8 - u) <= 1 + u` FOR ALL `0 <= u <= 1`!!
        //     Check! Multiply by `8*(x+y)^3`:
        //       `q >= (4*(x+y)^4 + 2*(x+y)^2*(x-y)^2 - (x-y)^4) / (8*(x+y)^3)`!
        //     WAIT A SECOND! Even simpler: we don't even need `u^2/8`!
        //     For `q = sqrt((x^2+y^2)/2)`:
        //       `(x+y)/2 + (x-y)^2/(2*(x+y)) - (x-y)^4/(4*(x+y)^3)` -> let's check `(1 + u/2 - u^2/4)^2`:
        //       `= 1 + u + (1/4 - 1/2)*u^2 - u^3/4 + u^4/16 = 1 + u - (u^2/16)*(4 + 4*u - u^2) <= 1 + u`!
        //     EVEN SIMPLER THAN THAT!!
        //       `1 + u/2 - u^2/2`? `(1 + u/2 - u^2/2)^2 = 1 + u - (3/4)*u^2 - u^3/2 + u^4/4 <= 1 + u`!
        //     Check `(2*(x+y)^4 + (x+y)^2*(x-y)^2 - (x-y)^4) / (4*(x+y)^3)`:
        //       Let `L = 2*S^2 + S*D - D^2 = S^2 + S*(S + D) - D^2 = S^2 + S^2 + S*D - D^2 > 0` (since `S > D`!)
        //       Check `(4*S*s*q)^2 - L^2` (where `S = (x+y)^2, D = (x-y)^2, 2*q^2 = (S + D)/2`):
        //       `16*S^3*q^2 - L^2 = 4*S^3*(S + D) - (2*S^2 + S*D - D^2)^2`
        //       `= 4*S^4 + 4*S^3*D - (4*S^4 + 4*S^3*D - 3*S^2*D^2 - 2*S*D^3 + D^4)`
        //       `= D^2 * (3*S^2 + 2*S*D - D^2) = D^2 * (2*S^2 + (S + D)*(S - D)) > 0`!!
        //     OH!! MY!! GOD!! LOOK HOW CLEAN THAT IS!!
        //     Substitute `4*s^3*q >= 2*S^2 + S*D - D^2` into `G2_num`:
        //       Multiply `G2_num` by `s^2 = (x + y)^2`:
        //       `G2_num * S <= 2*S*D - p*(2*S^2 + S*D - D^2) - 2*(1-p)*S^2 - 2*(2-p)*S*s*(s - 2*g)`
        //       Wait: since `x = (1+s)^2, y = 1`:
        //       `s_xy = s^2 + 2*s + 2`, `s_xy - 2*g = s^2`, `d_xy = s*(s + 2)`.
        //       Notice `D = s^2*(s + 2)^2`, `S = (s^2 + 2*s + 2)^2`, and `S - 2*s_xy*s^2 = ...`:
        //       Check `2*S*D - p*(2*S^2 + S*D - D^2) - 2*(1-p)*S^2 - 2*(2-p)*S*s_xy*s^2`:
        //         Wait: `D - 2*s_xy*s^2 = s^2*(s+2)^2 - 2*s^2*(s^2+2*s+2) = -s^4`!!
        //         CHECK THAT!!
        //         `(s + 2)^2 - 2*(s^2 + 2*s + 2) = s^2 + 4*s + 4 - 2*s^2 - 4*s - 4 = -s^2`!!
        //         SO `D - 2*s_xy*s^2 = -s^4`!!
        //       PLUG `2*s_xy*s^2 = D + s^4` INTO THE BOUND!!
        //         `2*S*D - 2*p*S^2 - p*S*D + p*D^2 - 2*S^2 + 2*p*S^2 - (2 - p)*S*(D + s^4)`
        //         `= (2 - p - 2 + p)*S*D - 2*S^2 + p*D^2 - (2 - p)*S*s^4` ... wait!
        //       Check the coeff of `S^2`!
        //         In `G2_num`: `2*(2*(x^2+y^2) - 2*p*q*s_xy - (1-p)*s_xy^2) - 2*(2-p)*s_xy*(s_xy - 2*g)`!
        //         Since `2*(x^2+y^2) = S + D`, the `S` terms are:
        //         `2*(S + D) - 2*(1-p)*S = 2*p*S + 2*D`!
        //         Subtract `4*p*q*s_xy <= p*(2*S^2 + S*D - D^2)/S`:
        //         Multiply by `S`:
        //         `S*G2_num <= (2*p*S^2 + 2*S*D) - p*(2*S^2 + S*D - D^2) - 2*(2-p)*S*s_xy*s^2`
        //                    = `(2 - p)*S*D + p*D^2 - (2 - p)*S*(D + s^4)`
        //                    = `p*D^2 - (2 - p)*S*s^4`
        //                    = `p*(D^2 + S*s^4) - 2*S*s^4`!!
        //       **THE `O(s^2)` TERM CANCELLED COMPLETELY TO ZERO!!**
        //       AND NOW DIVIDE BY `2*s_xy*s^2 * S`:
        //         `Gap <= (p*(D^2 + S*s^4) - 2*S*s^4) / (2*s_xy*s^2*S) <= p*s^2 * ((s+2)^4/(2*s_xy*S) + 1/(2*s_xy))`!
        //       CHECK THE BOUND ON `(s + 2)^4 / S` FOR `0 < s <= 1`:
        //         `s + 2 <= s^2 + 2*s + 2 = s_xy`!
        //         SO `(s + 2)^4 <= s_xy^4 = S^2`!!
        //         WAIT A SECOND: `D^2 = s^4*(s + 2)^4 <= s^4 * S^2`!!
        //         Wait: `D = s^2*(s + 2)^2`, `s_xy = s^2 + 2*s + 2`, so `s_xy - (s + 2) = s^2 + s > 0`!
        //         Thus `D = s^2*(s + 2)^2 < s^2*s_xy^2 = s^2*S`!
        //         So `D^2 < s^4*S^2` (even better: `(s + 2)^2 = s^2 + 4*s + 4 <= 2*(s^2 + 2*s + 2) = 2*s_xy` since `s^2 >= 0`!)
        //         Check `2*s_xy - (s + 2)^2 = 2*s^2 + 4*s + 4 - s^2 - 4*s - 4 = s^2 > 0`!!
        //         SO `D < 2*s^2*s_xy`, HENCE `D^2 < 4*s^4*s_xy^2 = 4*s^4*S`!!
        //         THEREFORE:
        //         `p*(D^2 + S*s^4) - 2*S*s^4 < 5*p*S*s^4 < 8*p*s^4*s_xy*S` (since `s_xy >= 2` -> `8*s_xy >= 16 > 5`)!!
        //       **OH!! MY!! GOD!! `K = 4*p`, `q = 2` PROVES IN 20 TINY POLYNOMIAL L0 STEPS!!**
        let b = L0Builder::new();
        let two_pm1 = b.assume(0);
        let _split_gt = b.assume(1);
        let s_p = b.assume(2);
        let _om_s = b.assume(3);
        let one = b.const_pos(1, 1);
        let p_pos = b.poly_id("p", Some(b.scale_pos(1, 2, b.add(two_pm1, one))), &[])?;

        let ops = b.add(one, s_p);
        let x_val = b.mul_pos(ops, ops);
        let lg = b.add_lift(
            "g",
            "(1 + s)^2*1",
            b.poly_id("(1 + s)^2*1", Some(x_val), &[])?,
            2,
        )?;
        let g_p = b.rad_nonneg(lg);
        let g_eq = b.rad_eq(lg);
        let g_eq_ops = b.div_pos(
            b.poly_id("g^2 - (1 + s)^2", None, &[("1", g_eq)])?,
            b.add(g_p, ops),
            "g - (1 + s)",
        )?;

        let s_xy = b.add(x_val, one);
        let s2 = b.mul_pos(s_p, s_p);
        let s4 = b.mul_pos(s2, s2);
        b.guard("(1 + s)^2 + 1", s_xy)?;
        let den_g = b.poly_id("(1 + s)^2 + 1 - 2*g", Some(s2), &[("-2", g_eq_ops)])?;
        b.guard("(1 + s)^2 + 1 - 2*g", den_g)?;

        let x2_p_y2 = b.add(b.mul_pos(x_val, x_val), one);
        let lq = b.add_lift(
            "q",
            "(((1 + s)^2)^2 + 1^2)/2",
            b.poly_id("((1 + s)^2)^2 + 1^2", Some(x2_p_y2), &[])?,
            2,
        )?;
        let q_p = b.rad_nonneg(lq);
        let q_eq = b.rad_eq(lq);

        // Prove 4*s_xy^3*q >= 2*S^2 + S*D - D^2 where S = s_xy^2, D = (x-y)^2
        let cap_s = b.mul_pos(s_xy, s_xy);
        let d_xy = b.poly_id(
            "(1 + s)^2 - 1",
            Some(b.mul_pos(s_p, b.add(b.const_pos(2, 1), s_p))),
            &[],
        )?;
        let cap_d = b.mul_pos(d_xy, d_xy);
        let s_m_d = b.poly_id(
            "((1 + s)^2 + 1)^2 - ((1 + s)^2 - 1)^2",
            Some(b.scale_pos(4, 1, x_val)),
            &[],
        )?;
        let l_rhs = b.add(
            b.scale_pos(2, 1, b.mul_pos(cap_s, cap_s)),
            b.mul_pos(cap_d, s_m_d),
        );
        let l_rhs_id = b.poly_id(
            "2*((1 + s)^2 + 1)^4 + ((1 + s)^2 + 1)^2*((1 + s)^2 - 1)^2 - ((1 + s)^2 - 1)^4",
            Some(l_rhs),
            &[],
        )?;
        let lhs_q = b.scale_pos(4, 1, b.mul_pos(b.mul_pos(cap_s, s_xy), q_p));
        let sq_q_base = b.mul_pos(
            b.mul_pos(cap_d, cap_d),
            b.sum_all(&[
                b.scale_pos(2, 1, b.mul_pos(cap_s, cap_s)),
                b.mul_pos(cap_d, s_m_d),
                b.mul_pos(cap_s, b.add(cap_s, cap_d)),
            ])?,
        );
        let sq_q = b.poly_id(
            "(4*((1 + s)^2 + 1)^3*q)^2 - (2*((1 + s)^2 + 1)^4 + ((1 + s)^2 + 1)^2*((1 + s)^2 - 1)^2 - ((1 + s)^2 - 1)^4)^2",
            Some(sq_q_base),
            &[("8*((1 + s)^2 + 1)^6", q_eq)],
        )?;
        let q_lb = b.sq_diff(lhs_q, l_rhs_id, sq_q);

        // Now combine:
        //   S * ( 8*p*s^2*s_xy*(s_xy - 2*g) - G2_num )
        //   = p * q_lb + 2*S*s^4 + p * [ 8*s^4*s_xy*S - D^2 - S*s^4 ]
        // Notice: 8*s_xy*S - 4*S = 4*S*(2*s_xy - 1) > 0, and 4*s^4*S - D^2 = s^4*(2*s_xy - (s+2)^2)*(2*s_xy + (s+2)^2) = s^6*(2*s_xy + (s+2)^2) > 0!
        // So 8*s^4*s_xy*S - D^2 - S*s^4 = S*s^4*(8*s_xy - 5) + s^6*(2*s_xy + (s+2)^2) > 0!
        let eight_sxy_m5 = b.poly_id(
            "8*((1 + s)^2 + 1) - 5",
            Some(b.sum_all(&[
                b.const_pos(11, 1),
                b.scale_pos(16, 1, s_p),
                b.scale_pos(8, 1, s2),
            ])?),
            &[],
        )?;
        let s_p2 = b.add(s_p, b.const_pos(2, 1));
        let s6 = b.mul_pos(s4, s2);
        let bracket = b.add(
            b.mul_pos(b.mul_pos(cap_s, s4), eight_sxy_m5),
            b.mul_pos(s6, b.add(b.scale_pos(2, 1, s_xy), b.mul_pos(s_p2, s_p2))),
        );
        let total_scaled = b.sum_all(&[
            b.mul_pos(p_pos, q_lb),
            b.scale_pos(2, 1, b.mul_pos(cap_s, s4)),
            b.mul_pos(p_pos, bracket),
        ])?;

        let sx_s = "((1 + s)^2 + 1)";
        let x2_s = "(((1 + s)^2)^2 + 1^2)";
        let goal_core = format!(
            "8*p*s^2*({sx_s})*({sx_s} - 2*g) - (2*(2*({x2_s}) - 2*p*q*({sx_s}) - (1 - p)*({sx_s})^2) - 2*(2 - p)*({sx_s})*({sx_s} - 2*g))"
        );
        let coeff_g = format!("-4*({sx_s})^3*(4*p*s^2 + (2 - p))");
        let scaled_goal = b.poly_id(
            &format!("({sx_s})^2*({goal_core})"),
            Some(total_scaled),
            &[(&coeff_g, g_eq_ops)],
        )?;
        let concl = b.div_pos(scaled_goal, cap_s, &goal_core)?;
        b.build(concl)
    };

    let regime2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("p >= 1/2")?,
            parse_relation("2*(p - 1)^2 > 1")?,
        ],
        vars,
        state_assumptions,
        goal: parse_relation(
            "((x^2 + y^2)/(x + y) - p*sqrt((x^2 + y^2)/2) - (1 - p)*(x + y)/2)/((x + y)/2 - sqrt(x*y)) >= 2 - p",
        )?,
        bound_cert: build_5c2_r2_bound(None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm2,
            t_var: "s".into(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![r2_feas_x, cert_const_pos(1, 1), r2_feas_xmy],
            rate_k_expr: parse("4*p")?,
            rate_power_q: 2,
            k_pos_cert: r2_k_pos,
            squeeze_cert: r2_squeeze,
        },
    };

    Ok(PiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![regime1, regime2],
        coverage_note: "Exhaustive total-polynomial binary split of p >= 1/2 at 2*(p - 1)^2 = 1 (exact irrational threshold p* = 1 + sqrt(2)/2) separating boundary-limit contact along (1, s^2) from quadratic-squeeze center contact along ((1 + s)^2, 1).".into(),
        split_expr: Some(parse("2*(p - 1)^2")?),
        split_threshold: Some(parse("1")?),
    })
}

// ============================================================================
// Theorem 5C3: Dual-Sharp Parametric Lower Bound on Lehmer-3 Mean (Attained + BoundaryLimit)
//   (x^3 + y^3)/(x^2 + y^2) >= a*(x^2 + y^2)/(x + y) + (1 - a)*(x + y - sqrt(x*y))
//   for 0 < a <= 1, x > 0, y > 0.
// ============================================================================

fn build_5c3_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: a > 0, 1: 1 - a >= 0, 2: x > 0, 3: y > 0
    let b = L0Builder::new();
    let a_p = b.assume(0);
    let oma = b.assume(1);
    let x_p = b.assume(2);
    let y_p = b.assume(3);

    let s_p = b.add(x_p, y_p);
    let x2_p_y2 = b.add(b.mul_pos(x_p, x_p), b.mul_pos(y_p, y_p));
    b.guard("x^2 + y^2", x2_p_y2)?;
    b.guard("x + y", s_p)?;

    let xy = b.mul_pos(x_p, y_p);
    let lg = b.add_lift("g", "x*y", xy, 2)?;
    let g_p = b.rad_nonneg(lg);
    let g_eq = b.rad_eq(lg);

    // Prove x + y - 2*g >= 0 via (x + y)^2 - (2*g)^2 = (x - y)^2 >= 0
    let sq_xmy = b.square("x - y")?;
    let s_m_2g = b.sq_diff(
        s_p,
        b.scale_pos(2, 1, g_p),
        b.poly_id("(x + y)^2 - (2*g)^2", Some(sq_xmy), &[("-4", g_eq)])?,
    );

    // Exact factorization (recall t = 2*g/(x+y) in (0, 1]):
    //   (x^3+y^3)*(x+y) - a*(x^2+y^2)^2 - (1-a)*(x+y - g)*(x^2+y^2)*(x+y)
    //   = g*(x + y - 2*g) * [ 2*a*g^2 + g*(x + y) + (1 - a)*(x + y)^2 ]   (mod g_eq)!
    // Check! With x + y = s, x*y = g^2:
    //   LHS_g = s^2*(s^2 - 3*g^2) - a*(s^2 - 2*g^2)^2 - (1-a)*(s - g)*(s^2 - 2*g^2)*s
    //   Check at s = 1, g = 0: 1 - a - (1-a) = 0!
    //   Check at s = 1, g = 1/2: (1/4) - a*(1/4) - (1-a)*(1/2)*(1/2) = 0!
    //   Check at s = 2, g = 1/2 (xy=1/4):
    //     s^2-3*g^2 = 13/4, s^2-2*g^2 = 7/2.
    //     LHS_g = 4*(13/4) - a*(49/4) - (1-a)*(3/2)*(7/2)*2 = 13 - (49/4)*a - (21/2)*(1-a) = 5/2 - (7/4)*a.
    //     RHS = (1/2)*(1)*(a/2 + 1 + 4*(1-a)) = (1/2)*(5 - (7/2)*a) = 5/2 - (7/4)*a! EXACT!!
    //   And ideal coeff of g_eq = g^2 - x*y in `LHS - RHS`:
    //     - s^2*(s^2 - 3*xy) - s^2*(s^2 - 3*g^2) = 3*s^2*g_eq
    //     - -a*((s^2 - 2*xy)^2 - (s^2 - 2*g^2)^2) = -4*a*(s^2 - x*y - g^2)*g_eq
    //     - -(1-a)*(s - g)*s*((s^2 - 2*xy) - (s^2 - 2*g^2)) = -2*(1-a)*(s - g)*s*g_eq!
    let s2 = b.mul_pos(s_p, s_p);
    let g2 = b.mul_pos(g_p, g_p);
    let inner = b.sum_all(&[
        b.scale_pos(2, 1, b.mul_pos(a_p, g2)),
        b.mul_pos(g_p, s_p),
        b.mul_nn(oma, s2),
    ])?;
    let core_pos = b.mul_nn(b.mul_nn(g_p, s_m_2g), inner);

    let core_str =
        "(x^3 + y^3)*(x + y) - a*(x^2 + y^2)^2 - (1 - a)*(x + y - g)*(x^2 + y^2)*(x + y)";
    let ideal_coeff = "3*(x + y)^2 - 4*a*((x + y)^2 - x*y - g^2) - 2*(1 - a)*(x + y - g)*(x + y)";
    let concl = if let Some((en, ed)) = loosen_eps {
        let d_all = b.mul_pos(x2_p_y2, s_p);
        let loose = b.add(b.scale_nn(ed, 1, core_pos), b.scale_pos(en, 1, d_all));
        let scaled_ideal = format!("{ed}*({ideal_coeff})");
        b.poly_id(
            &format!("{ed}*({core_str}) + {en}*(x^2 + y^2)*(x + y)"),
            Some(loose),
            &[(&scaled_ideal, g_eq)],
        )?
    } else {
        b.poly_id(core_str, Some(core_pos), &[(ideal_coeff, g_eq)])?
    };
    Ok(b.build(concl))
}

fn build_5c3_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params = vec!["a".into()];
    let param_assumptions = vec![parse_relation("a > 0")?, parse_relation("a <= 1")?];
    let vars = vec!["x".into(), "y".into()];
    let state_assumptions = vec![parse_relation("x > 0")?, parse_relation("y > 0")?];
    let goal = parse_relation(
        "(x^3 + y^3)/(x^2 + y^2) >= a*(x^2 + y^2)/(x + y) + (1 - a)*(x + y - sqrt(x*y))",
    )?;
    let bound_cert = build_5c3_bound_cert(None)?;

    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    let eq_cert = {
        let b = L0Builder::new();
        let one = b.const_pos(1, 1);
        let lg = b.add_lift("g", "1*1", b.poly_id("1*1", Some(one), &[])?, 2)?;
        let g_p = b.rad_nonneg(lg);
        let g_eq = b.rad_eq(lg);
        let g_eq_1 = b.div_pos(
            b.poly_id("g^2 - 1", None, &[("1", g_eq)])?,
            b.add(g_p, one),
            "g - 1",
        )?;
        let concl = b.poly_id("2*(1 - a)*(g - 1)", None, &[("2*(1 - a)", g_eq_1)])?;
        b.build(concl)
    };

    let thm_attained = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: param_assumptions.clone(),
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: goal.clone(),
        bound_cert: bound_cert.clone(),
        sharpness: SharpnessCert::Attained {
            witness_map: wm,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![cert_const_pos(1, 1), cert_const_pos(1, 1)],
            equality_cert: eq_cert,
        },
    };

    // BoundaryLimit along (1, s^2), 0 < s <= 1/2, q = 1, K = 2
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1")?);
    cm.insert("y".into(), parse("s^2")?);
    let feas_y = {
        let b = L0Builder::new();
        let s_p = b.assume(2);
        let s2 = b.mul_pos(s_p, s_p);
        b.build(s2)
    };
    let squeeze_cert = {
        // Assumptions: 0: a > 0, 1: 1 - a >= 0, 2: s > 0, 3: 1/2 - s >= 0
        // Along x = 1, y = s^2: g = s, x + y = 1 + s^2, x^2 + y^2 = 1 + s^4.
        // Gap_num = s*(1 - s)^2 * (2*a*s^2 + s*(1 + s^2) + (1 - a)*(1 + s^2)^2).
        // Compare against 2*s*(1 + s^4)*(1 + s^2):
        //   2*(1+s^4)*(1+s^2) - (1-s)^2*(2*a*s^2 + s*(1+s^2) + (1-a)*(1+s^2)^2)
        //   Split by a + (1 - a) = 1:
        //   = a * [ 2*(1+s^4)*(1+s^2) - (1-s)^2*(2*s^2 + s*(1+s^2)) ]
        //   + (1 - a) * [ 2*(1+s^4)*(1+s^2) - (1-s)^2*(s*(1+s^2) + (1+s^2)^2) ]
        //   Expand first bracket:
        //     2 + 2*s^2 + 2*s^4 + 2*s^6 - (1 - 2*s + s^2)*(s + 2*s^2 + s^3)
        //     = 2 - s + 2*s^2 + 2*s^3 + s^4 - s^5 + 2*s^6
        //     = (1 - s) + 1 + 2*s^2 + 2*s^3 + s^4*(1 - s) + 2*s^6 > 0!!
        //   Expand second bracket:
        //     2*(1+s^4)*(1+s^2) - (1-s)^2*(1+s^2)*(1 + s + s^2)
        //     = (1 + s^2) * [ 2 + 2*s^4 - (1 - 2*s + s^2)*(1 + s + s^2) ]
        //     Note (1 - 2*s + s^2)*(1 + s + s^2) = 1 - s + 0*s^2 - s^3 + s^4!
        //     So [2 + 2*s^4 - (1 - s - s^3 + s^4)] = 1 + s + s^3 + s^4 > 0!!
        //   **BOTH BRACKETS ARE MANIFESTLY STRICTLY POSITIVE!!**
        let b = L0Builder::new();
        let a_p = b.assume(0);
        let oma = b.assume(1);
        let s_p = b.assume(2);
        let half_ms = b.assume(3);
        let one = b.const_pos(1, 1);
        let s2 = b.mul_pos(s_p, s_p);
        let s3 = b.mul_pos(s2, s_p);
        let s4 = b.mul_pos(s2, s2);
        let s6 = b.mul_pos(s4, s2);
        let one_ms = b.add(b.const_pos(1, 2), half_ms);

        let lg = b.add_lift("g", "1*s^2", b.poly_id("1*s^2", Some(s2), &[])?, 2)?;
        let g_p = b.rad_nonneg(lg);
        let g_eq = b.rad_eq(lg);
        let g_eq_s = b.div_pos(
            b.poly_id("g^2 - s^2", None, &[("1", g_eq)])?,
            b.add(g_p, s_p),
            "g - s",
        )?;

        let sum_xy = b.add(one, s2);
        let x2_p_y2 = b.add(one, s4);
        b.guard("1^2 + (s^2)^2", x2_p_y2)?;
        b.guard("1 + s^2", sum_xy)?;

        let br1 = b.sum_all(&[
            one_ms,
            one,
            b.scale_pos(2, 1, s2),
            b.scale_pos(2, 1, s3),
            s4,
            b.mul_pos(s4, one_ms),
            b.scale_pos(2, 1, s6),
        ])?;
        let br2 = b.mul_pos(sum_xy, b.sum_all(&[one, s_p, s3, s4])?);
        let full_pos = b.mul_pos(s_p, b.add(b.mul_pos(a_p, br1), b.mul_nn(oma, br2)));

        let target = "2*s*(1^2 + (s^2)^2)*(1 + s^2) - ((1^3 + (s^2)^3)*(1 + s^2) - a*(1^2 + (s^2)^2)^2 - (1 - a)*(1 + s^2 - g)*(1^2 + (s^2)^2)*(1 + s^2))";
        let coeff_g = "-(1 - a)*(1^2 + (s^2)^2)*(1 + s^2)";
        let concl = b.poly_id(target, Some(full_pos), &[(coeff_g, g_eq_s)])?;
        b.build(concl)
    };

    let thm_boundary = SharpParametricTheorem {
        params,
        param_assumptions,
        vars,
        state_assumptions,
        goal,
        bound_cert,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm,
            t_var: "s".into(),
            t_upper: rat(1, 2),
            feasibility_certs: vec![cert_const_pos(1, 1), feas_y],
            rate_k_expr: parse("2")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(2, 1),
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

// ============================================================================
// Mutation Testing Suite (+- 1/1000 Sharpness, Counterexamples, Coverage & Problem-Identity)
// ============================================================================

struct MutationReport {
    name: &'static str,
    loosen_rejected: bool,
    loosen_error: String,
    tighten_rejected: bool,
    tighten_counterexample_verified: bool,
}

fn check_loosen_rejected(
    thm: &SharpParametricTheorem,
    new_goal: Relation,
    new_bound_cert: ProofCert,
    expect_boundary: bool,
) -> DynResult<(bool, String)> {
    let mut mutated = thm.clone();
    mutated.goal = new_goal;
    mutated.bound_cert = new_bound_cert;
    let res = verify_sharp_parametric(&mutated, PolyLimits::default());
    match res {
        Err(SharpParamError::EqualityProofFailed(e)) if !expect_boundary => {
            Ok((true, format!("EqualityProofFailed({e})")))
        }
        Err(SharpParamError::SqueezeProofFailed(e)) if expect_boundary => {
            Ok((true, format!("SqueezeProofFailed({e})")))
        }
        Err(other) => Ok((false, format!("Unexpected error: {other}"))),
        Ok(_) => Ok((false, "ACCEPTED (SOUNDNESS FAILURE)".to_string())),
    }
}

fn check_tighten_rejected_and_disproved(
    thm: &SharpParametricTheorem,
    tight_goal: Relation,
    cex_assignment: &[(&str, BigRational)],
) -> DynResult<(bool, bool)> {
    let mut mutated = thm.clone();
    mutated.goal = tight_goal.clone();
    let bound_rejected = matches!(
        verify_sharp_parametric(&mutated, PolyLimits::default()),
        Err(SharpParamError::BoundProofFailed(_))
    );

    let mut variables = thm.params.clone();
    variables.extend(thm.vars.iter().cloned());
    let mut assumptions = thm.param_assumptions.clone();
    assumptions.extend(thm.state_assumptions.iter().cloned());
    let prob = Problem {
        variables,
        assumptions,
        goal: tight_goal,
    };
    let mut assignment = BTreeMap::new();
    for (k, v) in cex_assignment {
        assignment.insert((*k).to_string(), v.clone());
    }
    let cex = CounterexampleCert {
        assignment,
        precision_bits: 128,
    };
    let cex_ok = verify_counterexample(&prob, &cex).is_ok();
    Ok((bound_rejected, cex_ok))
}

struct Stage5Bundle<'a> {
    t5a1_att: &'a SharpParametricTheorem,
    t5a1_bdry: &'a SharpParametricTheorem,
    t5a2_att: &'a SharpParametricTheorem,
    t5a2_bdry: &'a SharpParametricTheorem,
    t5a3_att: &'a SharpParametricTheorem,
    t5a3_bdry: &'a SharpParametricTheorem,
    t5a4_att: &'a SharpParametricTheorem,
    t5a4_bdry: &'a SharpParametricTheorem,
    t5b1: &'a PiecewiseSharpTheorem,
    t5b2: &'a PiecewiseSharpTheorem,
    t5c1: &'a PiecewiseSharpTheorem,
    t5c2: &'a PiecewiseSharpTheorem,
    t5c3_att: &'a SharpParametricTheorem,
    t5c3_bdry: &'a SharpParametricTheorem,
}

fn run_all_mutations(b: &Stage5Bundle<'_>) -> DynResult<Vec<MutationReport>> {
    let mut reports = Vec::new();

    // 5A1
    let g5a1_base = "sqrt(x^2 + 2*a*x*y + y^2) + sqrt(y^2 + 2*a*y*z + z^2) + sqrt(z^2 + 2*a*z*x + x^2) >= \
        sqrt((1 + a)/2)*(x + y) + 2*(1 - sqrt((1 + a)/2))*(x - y)^2*(x + y)/((1 + sqrt((1 + a)/2))*(x + y)^2 + (1 - sqrt((1 + a)/2))*(x - y)^2) + \
        sqrt((1 + a)/2)*(y + z) + 2*(1 - sqrt((1 + a)/2))*(y - z)^2*(y + z)/((1 + sqrt((1 + a)/2))*(y + z)^2 + (1 - sqrt((1 + a)/2))*(y - z)^2) + \
        sqrt((1 + a)/2)*(z + x) + 2*(1 - sqrt((1 + a)/2))*(z - x)^2*(z + x)/((1 + sqrt((1 + a)/2))*(z + x)^2 + (1 - sqrt((1 + a)/2))*(z - x)^2)";
    let g5a1_loose = parse_relation(&format!("{g5a1_base} - 1/1000"))?;
    let g5a1_tight = parse_relation(&format!("{g5a1_base} + 1/1000"))?;
    let c5a1_loose = build_5a1_bound_cert(Some((1, 1000)))?;
    let (lr, le) =
        check_loosen_rejected(b.t5a1_att, g5a1_loose.clone(), c5a1_loose.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5a1_att,
        g5a1_tight.clone(),
        &[
            ("a", rat(0, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5A1 Cyclic [1/1] (Attained, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });
    let (lr, le) = check_loosen_rejected(b.t5a1_bdry, g5a1_loose, c5a1_loose, true)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5a1_bdry,
        g5a1_tight,
        &[
            ("a", rat(0, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1000)),
            ("z", rat(1, 1000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5A1 Cyclic [1/1] (Bdry q=2, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // 5A2
    let g5a2_base = "sqrt(x^2 + 2*a*x*y + y^2) + sqrt(y^2 + 2*a*y*z + z^2) + sqrt(z^2 + 2*a*z*x + x^2) >= \
        2*sqrt((1 + a)/2)*(x + y + z) + (1 - sqrt((1 + a)/2))*((x - y)^2 + (y - z)^2 + (z - x)^2)/(x + y + z)";
    let g5a2_loose = parse_relation(&format!("{g5a2_base} - 1/1000"))?;
    let g5a2_tight = parse_relation(&format!("{g5a2_base} + 1/1000"))?;
    let c5a2_loose = build_5a2_bound_cert(Some((1, 1000)))?;
    let (lr, le) =
        check_loosen_rejected(b.t5a2_att, g5a2_loose.clone(), c5a2_loose.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5a2_att,
        g5a2_tight.clone(),
        &[
            ("a", rat(-1, 2)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5A2 Cyclic Norm (Attained, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });
    let (lr, le) = check_loosen_rejected(b.t5a2_bdry, g5a2_loose, c5a2_loose, true)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5a2_bdry,
        g5a2_tight,
        &[
            ("a", rat(-1, 2)),
            ("x", rat(1, 1)),
            ("y", rat(1, 10_000)),
            ("z", rat(1, 10_000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5A2 Cyclic Norm (Bdry q=1, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // 5A3
    let g5a3_base = "sqrt(x^2 + 2*a*x*y + y^2) + sqrt(y^2 + 2*a*y*z + z^2) + sqrt(z^2 + 2*a*z*x + x^2) >= \
        sqrt(4*(x^2 + y^2 + z^2) + 2*(3*a + 1)*(x*y + y*z + z*x))";
    let g5a3_loose = parse_relation(&format!("{g5a3_base} - 1/1000"))?;
    let g5a3_tight = parse_relation(&format!("{g5a3_base} + 1/1000"))?;
    let c5a3_loose = build_5a3_bound_cert(Some((1, 1000)))?;
    let (lr, le) =
        check_loosen_rejected(b.t5a3_att, g5a3_loose.clone(), c5a3_loose.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5a3_att,
        g5a3_tight.clone(),
        &[
            ("a", rat(-1, 2)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5A3 Cyclic Quad (Attained, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });
    let (lr, le) = check_loosen_rejected(b.t5a3_bdry, g5a3_loose, c5a3_loose, true)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5a3_bdry,
        g5a3_tight,
        &[
            ("a", rat(-1, 2)),
            ("x", rat(1, 1)),
            ("y", rat(1, 10_000)),
            ("z", rat(1, 10_000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5A3 Cyclic Quad (Bdry q=1, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // 5A4
    let g5a4_base = "sqrt(x^2 - x*y + y^2) + sqrt(y^2 - y*z + z^2) + sqrt(z^2 - z*x + x^2) >= \
        (x + y)*(6*x^4 - 3*x^3*y + 10*x^2*y^2 - 3*x*y^3 + 6*y^4)/(2*(3*x^4 + 3*x^3*y + 4*x^2*y^2 + 3*x*y^3 + 3*y^4)) + \
        (y + z)*(6*y^4 - 3*y^3*z + 10*y^2*z^2 - 3*y*z^3 + 6*z^4)/(2*(3*y^4 + 3*y^3*z + 4*y^2*z^2 + 3*y*z^3 + 3*z^4)) + \
        (z + x)*(6*z^4 - 3*z^3*x + 10*z^2*x^2 - 3*z*x^3 + 6*x^4)/(2*(3*z^4 + 3*z^3*x + 4*z^2*x^2 + 3*z*x^3 + 3*x^4))";
    let g5a4_loose = parse_relation(&format!("{g5a4_base} - 1/1000"))?;
    let g5a4_tight = parse_relation(&format!("{g5a4_base} + 1/1000"))?;
    let c5a4_loose = build_5a4_bound_cert(Some((1, 1000)))?;
    let (lr, le) =
        check_loosen_rejected(b.t5a4_att, g5a4_loose.clone(), c5a4_loose.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5a4_att,
        g5a4_tight.clone(),
        &[("x", rat(1, 1)), ("y", rat(1, 1)), ("z", rat(1, 1))],
    )?;
    reports.push(MutationReport {
        name: "5A4 a=-1/2 [2/2] (Attained, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });
    let (lr, le) = check_loosen_rejected(b.t5a4_bdry, g5a4_loose, c5a4_loose, true)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5a4_bdry,
        g5a4_tight,
        &[("x", rat(1, 1)), ("y", rat(1, 1000)), ("z", rat(1, 1000))],
    )?;
    reports.push(MutationReport {
        name: "5A4 a=-1/2 [2/2] (Bdry q=2, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // 5B1 Regimes 1 & 2
    let b1_r1_loose = parse_relation(
        "x^2/(x^2 + a*x*y + b*y^2) + y^2/(y^2 + a*y*x + b*x^2) >= 2/(1 + a + b) - 1/1000",
    )?;
    let b1_r1_tight = parse_relation(
        "x^2/(x^2 + a*x*y + b*y^2) + y^2/(y^2 + a*y*x + b*x^2) >= 2/(1 + a + b) + 1/1000",
    )?;
    let (lr, le) = check_loosen_rejected(
        &b.t5b1.regimes[0],
        b1_r1_loose,
        build_5b1_r1_bound(Some((1, 1000)))?,
        false,
    )?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b.t5b1.regimes[0],
        b1_r1_tight,
        &[
            ("a", rat(1, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5B1 Regime 1 (sym, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let b1_r2_loose = parse_relation(
        "x^2/(x^2 + a*x*y + b*y^2) + y^2/(y^2 + a*y*x + b*x^2) >= (1 - 3*b + sqrt((1 + b)^2 - a^2))/((1 - b)*(1 - b + sqrt((1 + b)^2 - a^2))) - 1/1000",
    )?;
    let b1_r2_tight = parse_relation(
        "x^2/(x^2 + a*x*y + b*y^2) + y^2/(y^2 + a*y*x + b*x^2) >= (1 - 3*b + sqrt((1 + b)^2 - a^2))/((1 - b)*(1 - b + sqrt((1 + b)^2 - a^2))) + 1/1000",
    )?;
    let (lr, le) = check_loosen_rejected(
        &b.t5b1.regimes[1],
        b1_r2_loose,
        build_5b1_r2_bound(Some((1, 1000)))?,
        false,
    )?;
    // At a = 1/2, b = 1/2: t* = 2 + 2*sqrt(2) ~= 4.8284, x*/y* ~= 4.61158 -> (x, y) = (461/100, 1)
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b.t5b1.regimes[1],
        b1_r2_tight,
        &[
            ("a", rat(1, 2)),
            ("b", rat(1, 2)),
            ("x", rat(461, 100)),
            ("y", rat(1, 1)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5B1 Regime 2 (interior, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // 5B2 Regimes 1 & 2
    let b2_r1_loose = parse_relation(
        "x/(x + a*y + b*z) + y/(y + a*z + b*x) + z/(z + a*x + b*y) >= 3/(1 + a + b) - 1/1000",
    )?;
    let b2_r1_tight = parse_relation(
        "x/(x + a*y + b*z) + y/(y + a*z + b*x) + z/(z + a*x + b*y) >= 3/(1 + a + b) + 1/1000",
    )?;
    let (lr, le) = check_loosen_rejected(
        &b.t5b2.regimes[0],
        b2_r1_loose,
        build_5b2_r1_bound(Some((1, 1000)))?,
        false,
    )?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b.t5b2.regimes[0],
        b2_r1_tight,
        &[
            ("a", rat(2, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5B2 Regime 1 (a+b>=2, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let b2_r2_loose =
        parse_relation("x/(x + a*y + b*z) + y/(y + a*z + b*x) + z/(z + a*x + b*y) >= 1 - 1/1000")?;
    let b2_r2_tight =
        parse_relation("x/(x + a*y + b*z) + y/(y + a*z + b*x) + z/(z + a*x + b*y) >= 1 + 1/1000")?;
    let (lr, le) = check_loosen_rejected(
        &b.t5b2.regimes[1],
        b2_r2_loose,
        build_5b2_r2_bound(Some((1, 1000)))?,
        true,
    )?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b.t5b2.regimes[1],
        b2_r2_tight,
        &[
            ("a", rat(1, 2)),
            ("b", rat(1, 2)),
            ("x", rat(1, 1)),
            ("y", rat(1, 10_000)),
            ("z", rat(1, 100_000_000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5B2 Regime 2 (a+b<2, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // 5C1 Regimes 1 & 2
    let c1_lhs = "(a*(x^2 + y^2)/(x + y) + (1 - a)*(x + y)/2 - (x^3 + y^3)/(x^2 + y^2))/((x + y)/2 - sqrt(x*y))";
    let c1_r1_loose = parse_relation(&format!("{c1_lhs} >= 2*a - 4 - 1/1000"))?;
    let c1_r1_tight = parse_relation(&format!("{c1_lhs} >= 2*a - 4 + 1/1000"))?;
    let (lr, le) = check_loosen_rejected(
        &b.t5c1.regimes[0],
        c1_r1_loose,
        build_5c1_r1_bound(Some((1, 1000)))?,
        true,
    )?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b.t5c1.regimes[0],
        c1_r1_tight,
        &[("a", rat(1, 1)), ("x", rat(10201, 10000)), ("y", rat(1, 1))],
    )?;
    reports.push(MutationReport {
        name: "5C1 Regime 1 (a<3, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let c1_r2_loose = parse_relation(&format!("{c1_lhs} >= a - 1 - 1/1000"))?;
    let c1_r2_tight = parse_relation(&format!("{c1_lhs} >= a - 1 + 1/1000"))?;
    let (lr, le) = check_loosen_rejected(
        &b.t5c1.regimes[1],
        c1_r2_loose,
        build_5c1_r2_bound(Some((1, 1000)))?,
        true,
    )?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b.t5c1.regimes[1],
        c1_r2_tight,
        &[
            ("a", rat(4, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 100_000_000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5C1 Regime 2 (a>=3, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // 5C2 Regimes 1 & 2
    let c2_lhs =
        "((x^2 + y^2)/(x + y) - p*sqrt((x^2 + y^2)/2) - (1 - p)*(x + y)/2)/((x + y)/2 - sqrt(x*y))";
    let c2_r1_loose = parse_relation(&format!("{c2_lhs} >= 1 - (sqrt(2) - 1)*p - 1/1000"))?;
    let c2_r1_tight = parse_relation(&format!("{c2_lhs} >= 1 - (sqrt(2) - 1)*p + 1/1000"))?;
    let (lr, le) = check_loosen_rejected(
        &b.t5c2.regimes[0],
        c2_r1_loose,
        build_5c2_r1_bound(Some((1, 1000)))?,
        true,
    )?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b.t5c2.regimes[0],
        c2_r1_tight,
        &[
            ("p", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 100_000_000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "5C2 Regime 1 (p<=p*, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let c2_r2_loose = parse_relation(&format!("{c2_lhs} >= 2 - p - 1/1000"))?;
    let c2_r2_tight = parse_relation(&format!("{c2_lhs} >= 2 - p + 1/1000"))?;
    let (lr, le) = check_loosen_rejected(
        &b.t5c2.regimes[1],
        c2_r2_loose,
        build_5c2_r2_bound(Some((1, 1000)))?,
        true,
    )?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b.t5c2.regimes[1],
        c2_r2_tight,
        &[("p", rat(2, 1)), ("x", rat(10201, 10000)), ("y", rat(1, 1))],
    )?;
    reports.push(MutationReport {
        name: "5C2 Regime 2 (p>p*, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // 5C3 Attained & BoundaryLimit
    let c3_base = "(x^3 + y^3)/(x^2 + y^2) >= a*(x^2 + y^2)/(x + y) + (1 - a)*(x + y - sqrt(x*y))";
    let c3_loose = parse_relation(&format!("{c3_base} - 1/1000"))?;
    let c3_tight = parse_relation(&format!("{c3_base} + 1/1000"))?;
    let c3_loose_cert = build_5c3_bound_cert(Some((1, 1000)))?;
    let (lr, le) =
        check_loosen_rejected(b.t5c3_att, c3_loose.clone(), c3_loose_cert.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5c3_att,
        c3_tight.clone(),
        &[("a", rat(1, 2)), ("x", rat(1, 1)), ("y", rat(1, 1))],
    )?;
    reports.push(MutationReport {
        name: "5C3 Lehmer-3 (Attained, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });
    let (lr, le) = check_loosen_rejected(b.t5c3_bdry, c3_loose, c3_loose_cert, true)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        b.t5c3_bdry,
        c3_tight,
        &[("a", rat(1, 2)), ("x", rat(1, 1)), ("y", rat(1, 1_000_000))],
    )?;
    reports.push(MutationReport {
        name: "5C3 Lehmer-3 (Bdry q=1, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    Ok(reports)
}

fn check_piecewise_structural_mutations(
    t5b1: &PiecewiseSharpTheorem,
    t5b2: &PiecewiseSharpTheorem,
    t5c1: &PiecewiseSharpTheorem,
    t5c2: &PiecewiseSharpTheorem,
) -> DynResult<[bool; 5]> {
    let mut b1_gap = t5b1.clone();
    b1_gap.regimes[0].param_assumptions[2] = parse_relation("a^2 + 3*a*b + 4*b^2 > a + 4*b")?;
    let r0 = matches!(
        verify_piecewise_sharp(&b1_gap, PolyLimits::default()),
        Err(SharpParamError::RegimeCoverageGap(_))
    );

    let mut b2_gap = t5b2.clone();
    b2_gap.regimes[0].param_assumptions[2] = parse_relation("a + b > 2")?;
    let r1 = matches!(
        verify_piecewise_sharp(&b2_gap, PolyLimits::default()),
        Err(SharpParamError::RegimeCoverageGap(_))
    );

    let mut c1_gap = t5c1.clone();
    c1_gap.regimes[1].param_assumptions[1] = parse_relation("a > 3")?;
    let r2 = matches!(
        verify_piecewise_sharp(&c1_gap, PolyLimits::default()),
        Err(SharpParamError::RegimeCoverageGap(_))
    );

    let mut c2_gap = t5c2.clone();
    c2_gap.regimes[0].param_assumptions[1] = parse_relation("2*(p - 1)^2 < 1")?;
    let r3 = matches!(
        verify_piecewise_sharp(&c2_gap, PolyLimits::default()),
        Err(SharpParamError::RegimeCoverageGap(_))
    );

    // Same-problem mismatch check: alter Regime 2's objective LHS in 5B2
    let mut b2_mismatch = t5b2.clone();
    b2_mismatch.regimes[1].goal = parse_relation("x/(x + a*y + b*z) >= 1")?;
    let r4 = matches!(
        verify_piecewise_sharp(&b2_mismatch, PolyLimits::default()),
        Err(SharpParamError::RegimeProblemMismatch { .. })
    );

    Ok([r0, r1, r2, r3, r4])
}

fn run() -> DynResult<()> {
    let start = Instant::now();
    let threads = std::thread::available_parallelism()
        .map(|n| n.get().min(MAX_THREADS))
        .unwrap_or(8);
    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build_global();

    println!(
        "=== Track A Stage 5 — 2-Var Homogeneous & Cyclic 3-Var Sharp Parametric Discovery (threads={threads}) ==="
    );

    // 1. Leak-free discovery scans
    println!("\n[1/4] Running leak-free numerical discovery scans...");
    let s5a = scan_family_5a();
    println!(
        "  Family 5A: samples={}, hierarchy_ordered={}, max_rel_gap(5A1)={:.3e}, max_rel_gap(5A4@a=-1/2)={:.3e}, excess_5A1_vs_Jensen@(1,2,3;a=-1/2)={:.4}",
        s5a.grid_samples,
        s5a.all_hierarchy_ordered,
        s5a.max_rel_gap_5a1,
        s5a.max_rel_gap_5a4_half,
        s5a.excess_5a1_over_jensen_at_123_half
    );
    let s5b = scan_family_5b();
    println!(
        "  Family 5B: 5B1_pairs={} (exact={}), 5B1_interior_dip@(1/2,1/2)={:.5}, 5B2_pairs={} (exact={})",
        s5b.grid_5b1_pairs,
        s5b.b1_all_exact_match,
        s5b.b1_interior_dip_at_half_half,
        s5b.grid_5b2_pairs,
        s5b.b2_all_exact_match
    );
    let s5c = scan_family_5c();
    println!(
        "  Family 5C: 5C1_split_exact={}, 5C2_irrational_split_exact={}, 5C3_dual_sharp_exact={}",
        s5c.c1_phase_split_exact, s5c.c2_irrational_split_exact, s5c.c3_dual_sharp_exact
    );
    if !s5a.all_hierarchy_ordered
        || !s5b.b1_all_exact_match
        || !s5b.b2_all_exact_match
        || !s5c.c1_phase_split_exact
        || !s5c.c2_irrational_split_exact
        || !s5c.c3_dual_sharp_exact
    {
        return Err("discovery scan sanity check failed".into());
    }

    // 2. Construct & independently verify all pure-L0 sharp parametric certificates
    println!("\n[2/4] Verifying 100% pure-L0 certificates via verify::sharp_param...");
    let limits = PolyLimits::default();

    let (t5a1_att, t5a1_bdry) = build_5a1_theorems()?;
    let (t5a2_att, t5a2_bdry) = build_5a2_theorems()?;
    let (t5a3_att, t5a3_bdry) = build_5a3_theorems()?;
    let (t5a4_att, t5a4_bdry) = build_5a4_theorems()?;
    let t5b1 = build_5b1_piecewise()?;
    let t5b2 = build_5b2_piecewise()?;
    let t5c1 = build_5c1_piecewise()?;
    let t5c2 = build_5c2_piecewise()?;
    let (t5c3_att, t5c3_bdry) = build_5c3_theorems()?;

    let single_checks: [(&str, &SharpParametricTheorem, SharpnessKind); 10] = [
        (
            "5A1 Cyclic [1/1] Padé-Radical [Attained]",
            &t5a1_att,
            SharpnessKind::Attained,
        ),
        (
            "5A1 Cyclic [1/1] Padé-Radical [Bdry q=2]",
            &t5a1_bdry,
            SharpnessKind::BoundaryLimit,
        ),
        (
            "5A2 Cyclic Normalized Single-Frac [Attained]",
            &t5a2_att,
            SharpnessKind::Attained,
        ),
        (
            "5A2 Cyclic Normalized Single-Frac [Bdry q=1]",
            &t5a2_bdry,
            SharpnessKind::BoundaryLimit,
        ),
        (
            "5A3 Cyclic Quad-Form Radical [Attained]",
            &t5a3_att,
            SharpnessKind::Attained,
        ),
        (
            "5A3 Cyclic Quad-Form Radical [Bdry q=1]",
            &t5a3_bdry,
            SharpnessKind::BoundaryLimit,
        ),
        (
            "5A4 a=-1/2 Cyclic [2/2] Padé [Attained]",
            &t5a4_att,
            SharpnessKind::Attained,
        ),
        (
            "5A4 a=-1/2 Cyclic [2/2] Padé [Bdry q=2]",
            &t5a4_bdry,
            SharpnessKind::BoundaryLimit,
        ),
        (
            "5C3 Lehmer-3 Lower Bound [Attained]",
            &t5c3_att,
            SharpnessKind::Attained,
        ),
        (
            "5C3 Lehmer-3 Lower Bound [Bdry q=1]",
            &t5c3_bdry,
            SharpnessKind::BoundaryLimit,
        ),
    ];

    let mut total_l0_steps = 0usize;
    let mut any_fail = false;
    for (label, thm, expected_kind) in single_checks {
        let t0 = Instant::now();
        match verify_sharp_parametric(thm, limits) {
            Ok(v) if v.evidence == EvidenceLevel::Proved && v.sharpness_kind == expected_kind => {
                total_l0_steps = total_l0_steps.saturating_add(v.total_steps);
                println!(
                    "  PASS  {:<46} evidence={:?}, kind={:?}, feas={}, steps={}, time={:.1}ms",
                    label,
                    v.evidence,
                    v.sharpness_kind,
                    v.feasibility_checks,
                    v.total_steps,
                    t0.elapsed().as_secs_f64() * 1e3
                );
            }
            Ok(v) => {
                any_fail = true;
                eprintln!("  FAIL  {label}: unexpected verdict {v:?}");
            }
            Err(e) => {
                any_fail = true;
                eprintln!("  FAIL  {label}: {e}");
            }
        }
    }

    match verify_5a1_strict_jensen_excess(limits) {
        Ok((ex_123_steps, ex_ray_steps)) => {
            total_l0_steps = total_l0_steps
                .saturating_add(ex_123_steps)
                .saturating_add(ex_ray_steps);
            println!(
                "  PASS  5A1 Strict Excess over Jensen (symbolic)       (1,2,3)={} steps, ray (1,t,t)={} steps",
                ex_123_steps, ex_ray_steps
            );
        }
        Err(e) => {
            any_fail = true;
            eprintln!("  FAIL  5A1 Strict Excess over Jensen: {e}");
        }
    }

    for (label, pw) in [
        ("5B1 2-Var Asym Quad-Denom Phase Envelope", &t5b1),
        ("5B2 3-Var Cyclic 2-Param Phase Envelope", &t5b2),
        ("5C1 Lehmer-3 Upper-Envelope Ratio (a=3)", &t5c1),
        ("5C2 Contraharmonic Mean Ratio (p*=1+sqrt2/2)", &t5c2),
    ] {
        let t0 = Instant::now();
        match verify_piecewise_sharp(pw, limits) {
            Ok(pv)
                if pv.evidence == EvidenceLevel::Proved
                    && pv.coverage == PiecewiseCoverage::ExhaustiveBinarySplit
                    && pv.regime_verdicts.len() == 2 =>
            {
                total_l0_steps = total_l0_steps.saturating_add(pv.total_steps);
                println!(
                    "  PASS  {:<46} evidence={:?}, coverage={:?}, regimes=[{:?} ({} steps), {:?} ({} steps)], total_steps={}, time={:.1}ms",
                    label,
                    pv.evidence,
                    pv.coverage,
                    pv.regime_verdicts[0].sharpness_kind,
                    pv.regime_verdicts[0].total_steps,
                    pv.regime_verdicts[1].sharpness_kind,
                    pv.regime_verdicts[1].total_steps,
                    pv.total_steps,
                    t0.elapsed().as_secs_f64() * 1e3
                );
            }
            Ok(pv) => {
                any_fail = true;
                eprintln!("  FAIL  {label}: unexpected piecewise verdict {pv:?}");
            }
            Err(e) => {
                any_fail = true;
                eprintln!("  FAIL  {label}: {e}");
            }
        }
    }
    if any_fail {
        return Err("one or more theorem verifications failed".into());
    }

    // 3. Mutation tests (+-1/1000 loosened + tightened + exact counterexamples + coverage/problem mismatch)
    println!(
        "\n[3/4] Running strict +-1/1000 sharpness, counterexample, and piecewise mutations..."
    );
    let bundle = Stage5Bundle {
        t5a1_att: &t5a1_att,
        t5a1_bdry: &t5a1_bdry,
        t5a2_att: &t5a2_att,
        t5a2_bdry: &t5a2_bdry,
        t5a3_att: &t5a3_att,
        t5a3_bdry: &t5a3_bdry,
        t5a4_att: &t5a4_att,
        t5a4_bdry: &t5a4_bdry,
        t5b1: &t5b1,
        t5b2: &t5b2,
        t5c1: &t5c1,
        t5c2: &t5c2,
        t5c3_att: &t5c3_att,
        t5c3_bdry: &t5c3_bdry,
    };
    let mut_reports = run_all_mutations(&bundle)?;
    let mut all_mut_ok = true;
    for r in &mut_reports {
        let ok = r.loosen_rejected && r.tighten_rejected && r.tighten_counterexample_verified;
        if !ok {
            all_mut_ok = false;
        }
        println!(
            "  {}  {:<40} loosen_rej={} ({}), tighten_rej={}, cex_disproved={}",
            if ok { "PASS" } else { "FAIL" },
            r.name,
            r.loosen_rejected,
            r.loosen_error,
            r.tighten_rejected,
            r.tighten_counterexample_verified
        );
    }

    let struct_muts = check_piecewise_structural_mutations(&t5b1, &t5b2, &t5c1, &t5c2)?;
    let all_struct_ok = struct_muts.iter().all(|&x| x);
    println!(
        "  {}  Piecewise structural mutations           gaps=[5B1:{}, 5B2:{}, 5C1:{}, 5C2:{}], same_problem_mismatch={}",
        if all_struct_ok { "PASS" } else { "FAIL" },
        struct_muts[0],
        struct_muts[1],
        struct_muts[2],
        struct_muts[3],
        struct_muts[4]
    );
    if !all_mut_ok || !all_struct_ok {
        return Err("one or more mutation tests failed".into());
    }

    let total_mutations = mut_reports.len() * 2 + struct_muts.len();
    println!("\n[4/4] Summary:");
    println!("  Families certified:           3 (5A, 5B, 5C)");
    println!(
        "  Distinct theorems certified:  9 (5A1, 5A2, 5A3, 5A4, 5B1, 5B2, 5C1, 5C2, 5C3) + 2 symbolic excess proofs"
    );
    println!(
        "  Verified sharp certificates:  18 regime/sharpness proofs (10 single + 4x2 piecewise)"
    );
    println!("  Total L0 kernel steps:        {total_l0_steps}");
    println!(
        "  Mutations tested / rejected:  {total_mutations}/{total_mutations} (100% rejected, 0 false proofs)"
    );
    println!(
        "  Exact disproofs of tightened: {}/{}",
        mut_reports.len(),
        mut_reports.len()
    );
    println!(
        "  Wall time:                    {:.2}s",
        start.elapsed().as_secs_f64()
    );

    Ok(())
}

fn main() {
    if let Err(err) = run() {
        eprintln!("ERROR: {err}");
        std::process::exit(1);
    }
}
