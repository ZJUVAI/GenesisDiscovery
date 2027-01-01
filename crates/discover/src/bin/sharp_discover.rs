//! Track A Stage 3 — Sharp Parametric Inequality Discovery & Pure-L0 Certification.
//!
//! Discovers, certifies via `verify::sharp_param::{verify_sharp_parametric, verify_piecewise_sharp}`,
//! and mutation-tests sharp parametric inequality families across three spaces:
//! - Family A: Joint compensating negative-power product-simplex inequalities (n = 3, 4; (k, m) = (1, 2), (1, 3)).
//! - Family B: Multi-contact piecewise-algebraic symmetric envelopes with exact phase transitions.
//! - Family C: Multi-contact two-point Padé-radical stability bounds for `sqrt(x^2 + 2*a*x*y + y^2)`.

use expr::{Expr, PolyLimits, Relation, parse, parse_relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::time::Instant;
use verify::sharp_param::{
    PiecewiseCoverage, PiecewiseSharpTheorem, SharpParamError, SharpParametricTheorem,
    SharpnessCert, SharpnessKind, verify_piecewise_sharp, verify_sharp_parametric,
};
use verify::{
    CounterexampleCert, EvidenceLevel, L0Rule, Problem, ProofCert, RadicalLift,
    verify_counterexample,
};

type DynResult<T> = Result<T, Box<dyn std::error::Error>>;

const MAX_THREADS: usize = 32;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// Minimal L0 proof DAG builder (zero `.unwrap()` / `.expect()`).
struct L0Builder {
    radical_lifts: Vec<RadicalLift>,
    steps: Vec<L0Rule>,
    denom_guards: Vec<(Expr, usize)>,
}

impl L0Builder {
    fn new() -> Self {
        Self {
            radical_lifts: Vec::new(),
            steps: Vec::new(),
            denom_guards: Vec::new(),
        }
    }

    fn push(&mut self, rule: L0Rule) -> usize {
        let idx = self.steps.len();
        self.steps.push(rule);
        idx
    }

    fn assume(&mut self, idx: usize) -> usize {
        self.push(L0Rule::Assume(idx))
    }

    fn const_pos(&mut self, n: i64, d: i64) -> usize {
        self.push(L0Rule::ConstPos(rat(n, d)))
    }

    fn const_zero(&mut self) -> usize {
        self.push(L0Rule::ConstZero)
    }

    fn square(&mut self, expr_str: &str) -> DynResult<usize> {
        Ok(self.push(L0Rule::SquareNonNeg(parse(expr_str)?)))
    }

    fn add(&mut self, a: usize, b: usize) -> usize {
        self.push(L0Rule::AddNonNeg(a, b))
    }

    fn mul_nn(&mut self, a: usize, b: usize) -> usize {
        self.push(L0Rule::MulNonNeg(a, b))
    }

    fn mul_pos(&mut self, a: usize, b: usize) -> usize {
        self.push(L0Rule::MulPos(a, b))
    }

    fn scale_pos(&mut self, n: i64, d: i64, step: usize) -> usize {
        let c = self.const_pos(n, d);
        self.mul_pos(c, step)
    }

    fn scale_nn(&mut self, n: i64, d: i64, step: usize) -> usize {
        let c = self.const_pos(n, d);
        self.mul_nn(c, step)
    }

    fn poly_id(
        &mut self,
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

    fn div_pos(&mut self, prod: usize, pos: usize, quot_str: &str) -> DynResult<usize> {
        Ok(self.push(L0Rule::DivPosFactor {
            product_step: prod,
            pos_factor_step: pos,
            quotient: parse(quot_str)?,
        }))
    }

    fn sq_diff(&mut self, lhs: usize, rhs: usize, diff: usize) -> usize {
        self.push(L0Rule::NonNegSquareDiff {
            lhs_nonneg: lhs,
            rhs_nonneg: rhs,
            sq_diff: diff,
        })
    }

    fn add_lift(
        &mut self,
        var: &str,
        radicand_str: &str,
        nonneg_step: usize,
        degree: u32,
    ) -> DynResult<usize> {
        let idx = self.radical_lifts.len();
        self.radical_lifts.push(RadicalLift {
            var: var.to_string(),
            radicand: parse(radicand_str)?,
            nonneg_step,
            degree,
        });
        Ok(idx)
    }

    fn rad_nonneg(&mut self, lift_idx: usize) -> usize {
        self.push(L0Rule::RadicalNonNeg(lift_idx))
    }

    fn rad_eq(&mut self, lift_idx: usize) -> usize {
        self.push(L0Rule::RadicalEq(lift_idx))
    }

    fn guard(&mut self, expr_str: &str, step: usize) -> DynResult<()> {
        self.denom_guards.push((parse(expr_str)?, step));
        Ok(())
    }

    fn sum_all(&mut self, items: &[usize]) -> DynResult<usize> {
        let mut iter = items.iter().copied();
        let mut acc = iter.next().ok_or("sum_all called with empty slice")?;
        for s in iter {
            acc = self.add(acc, s);
        }
        Ok(acc)
    }

    fn prod_pos(&mut self, items: &[usize]) -> DynResult<usize> {
        let mut iter = items.iter().copied();
        let mut acc = iter.next().ok_or("prod_pos called with empty slice")?;
        for s in iter {
            acc = self.mul_pos(acc, s);
        }
        Ok(acc)
    }

    fn pow_pos(&mut self, base: usize, exp: u32) -> DynResult<usize> {
        if exp == 0 {
            return Ok(self.const_pos(1, 1));
        }
        let mut acc = base;
        for _ in 1..exp {
            acc = self.mul_pos(acc, base);
        }
        Ok(acc)
    }

    fn pow_nn(&mut self, base: usize, exp: u32) -> DynResult<usize> {
        if exp == 0 {
            return Ok(self.const_pos(1, 1));
        }
        let mut acc = base;
        for _ in 1..exp {
            acc = self.mul_nn(acc, base);
        }
        Ok(acc)
    }

    fn build(self, conclusion: usize) -> ProofCert {
        ProofCert {
            radical_lifts: self.radical_lifts,
            homogenization: None,
            case_split: None,
            steps: self.steps,
            denom_guards: self.denom_guards,
            conclusion,
        }
    }
}

fn cert_single_assume(idx: usize) -> ProofCert {
    let mut b = L0Builder::new();
    let s = b.assume(idx);
    b.build(s)
}

fn cert_const_pos(n: i64, d: i64) -> ProofCert {
    let mut b = L0Builder::new();
    let s = b.const_pos(n, d);
    b.build(s)
}

fn cert_const_zero() -> ProofCert {
    let mut b = L0Builder::new();
    let s = b.const_zero();
    b.build(s)
}

// ============================================================================
// Discovery & Screening Layer (Numerical + Exact Counterexample Screening)
// ============================================================================

struct FamilyAScanSummary {
    grid_points: usize,
    single_term_failures: usize,
    joint_passes_at_lambda_star: usize,
    joint_fails_at_lambda_minus_eps: usize,
}

fn scan_family_a(n: usize, k: u32, m: u32, a_vals: &[f64], b_vals: &[f64]) -> FamilyAScanSummary {
    let pairs: Vec<(f64, f64)> = a_vals
        .iter()
        .flat_map(|&a| b_vals.iter().map(move |&b| (a, b)))
        .collect();
    let nf = n as f64;
    let nm1 = (n - 1) as f64;

    let results: Vec<(bool, bool, bool)> = pairs
        .par_iter()
        .map(|&(a, b)| {
            let lam_star = (nm1 - a) * b * (b + 1.0) / ((b - nm1) * a * (a + 1.0));
            let eval_single = |s: f64, p: u32, c: f64| -> f64 {
                let sp = s.powi(p as i32);
                let sn = s.powi(-((n as i32 - 1) * (p as i32)));
                nf / (c + 1.0) - nm1 / (c + 1.0 / sp) - 1.0 / (c + 1.0 / sn)
            };
            // Single term fails for large s since a < n - 1:
            let single_fails = eval_single(100.0, k, a) < -1e-6;

            // Check slice s in [0.02, 200] at lam_star:
            let mut min_star = f64::INFINITY;
            let mut min_tight = f64::INFINITY;
            let lam_tight = lam_star - 1e-3;
            for i in 0..=400 {
                let log_s = -4.0 + 9.0 * (i as f64 / 400.0);
                let s = log_s.exp();
                let g1 = eval_single(s, k, a);
                let g2 = eval_single(s, m, b);
                let v_star = g1 + lam_star * g2;
                let v_tight = g1 + lam_tight * g2;
                if v_star < min_star {
                    min_star = v_star;
                }
                if v_tight < min_tight {
                    min_tight = v_tight;
                }
            }
            // Boundary point s = 1e7 where lambda_tight must strictly fail:
            let g1_b = eval_single(1e7, k, a);
            let g2_b = eval_single(1e7, m, b);
            min_tight = min_tight.min(g1_b + lam_tight * g2_b);

            (single_fails, min_star >= -1e-10, min_tight < -1e-6)
        })
        .collect();

    let single_term_failures = results.iter().filter(|r| r.0).count();
    let joint_passes_at_lambda_star = results.iter().filter(|r| r.1).count();
    let joint_fails_at_lambda_minus_eps = results.iter().filter(|r| r.2).count();
    FamilyAScanSummary {
        grid_points: pairs.len(),
        single_term_failures,
        joint_passes_at_lambda_star,
        joint_fails_at_lambda_minus_eps,
    }
}

struct FamilyBScanSummary {
    b1_jump_detected: bool,
    b1_jump_magnitude_at_a_quarter: f64,
    b2_interior_to_boundary_detected: bool,
    b2_critical_a_at_b_half: f64,
}

fn scan_family_b() -> FamilyBScanSummary {
    // B1: R_{a,b}(u) = w^4 - 2*a*w^3 + b*w^2 with w = u/(u+1), a = 1/4, b crosses a^2 = 1/16.
    let min_b1 = |a: f64, b: f64| -> (f64, f64) {
        let mut best_u = 0.0;
        let mut best_v = f64::INFINITY;
        for i in 0..=2000 {
            let u = (i as f64) / 2001.0;
            let w = u / (u + 1.0);
            let v = w.powi(4) - 2.0 * a * w.powi(3) + b * w.powi(2);
            if v < best_v {
                best_v = v;
                best_u = u;
            }
        }
        (best_u, best_v)
    };
    let (u_above, _) = min_b1(0.25, 0.0625 + 0.002);
    let (u_below, _) = min_b1(0.25, 0.0625 - 0.002);
    let jump = (u_below - u_above).abs();

    // B2: H_{a,b}(u) = ((u+b)^3 + a)/(u+b), b = 0.5, threshold a* = 2*(1.5)^3 = 6.75.
    let min_b2 = |a: f64, b: f64| -> f64 {
        let mut best_u = 0.0;
        let mut best_v = f64::INFINITY;
        for i in 0..=2000 {
            let u = (i as f64) / 2001.0;
            let t = u + b;
            let v = t * t + a / t;
            if v < best_v {
                best_v = v;
                best_u = u;
            }
        }
        best_u
    };
    let u_int = min_b2(5.0, 0.5);
    let u_bdry = min_b2(8.0, 0.5);

    FamilyBScanSummary {
        b1_jump_detected: u_above < 1e-3 && u_below > 0.25,
        b1_jump_magnitude_at_a_quarter: jump,
        b2_interior_to_boundary_detected: u_int > 0.5 && u_int < 0.95 && u_bdry > 0.999,
        b2_critical_a_at_b_half: 2.0 * 1.5_f64.powi(3),
    }
}

struct FamilyCScanSummary {
    c1_strictly_dominates_jensen: bool,
    c2_strictly_dominates_c1: bool,
    max_relative_gap_c1: f64,
    max_relative_gap_c2: f64,
}

fn scan_family_c() -> FamilyCScanSummary {
    let mut c1_gt_jensen = true;
    let mut c2_gt_c1 = true;
    let mut max_gap_c1 = 0.0_f64;
    let mut max_gap_c2 = 0.0_f64;

    for ai in -9..=9 {
        let a = (ai as f64) / 10.0;
        let c = ((1.0 + a) / 2.0).sqrt();
        for ui in 1..100 {
            let u = (ui as f64) / 100.0;
            let exact = (c * c + (1.0 - c * c) * u).sqrt();
            let jensen = c + (1.0 - c) * u;
            let r1 = c + 2.0 * (1.0 - c) * u / ((1.0 + c) + (1.0 - c) * u);
            let r2 = c + 2.0 * (1.0 - c * c) * u * (c + (1.0 - c) * u)
                / (4.0 * c * c + (1.0 - c) * (5.0 * c + 1.0) * u + (1.0 - c).powi(2) * u * u);
            if r1 <= jensen + 1e-12 || r1 > exact + 1e-12 {
                c1_gt_jensen = false;
            }
            if r2 <= r1 + 1e-12 || r2 > exact + 1e-12 {
                c2_gt_c1 = false;
            }
            max_gap_c1 = max_gap_c1.max((exact - r1) / exact);
            max_gap_c2 = max_gap_c2.max((exact - r2) / exact);
        }
    }

    FamilyCScanSummary {
        c1_strictly_dominates_jensen: c1_gt_jensen,
        c2_strictly_dominates_c1: c2_gt_c1,
        max_relative_gap_c1: max_gap_c1,
        max_relative_gap_c2: max_gap_c2,
    }
}

// ============================================================================
// Shared L0 Helpers for AM-GM on Product Simplex
// ============================================================================

/// Append L0 steps proving `x + y + z - 3 >= 0` and `x*y + y*z + z*x - 3 >= 0`
/// from `x > 0, y > 0, z > 0, x*y*z = 1` using degree-3 lifts `rx, ry, rz`.
fn append_n3_am_gm(
    b: &mut L0Builder,
    x_pos: usize,
    y_pos: usize,
    z_pos: usize,
    prod_eq: usize,
) -> DynResult<(usize, usize)> {
    let lx = b.add_lift("rx", "x", x_pos, 3)?;
    let ly = b.add_lift("ry", "y", y_pos, 3)?;
    let lz = b.add_lift("rz", "z", z_pos, 3)?;

    let rx_pos = b.rad_nonneg(lx);
    let ry_pos = b.rad_nonneg(ly);
    let rz_pos = b.rad_nonneg(lz);
    let rx_eq = b.rad_eq(lx); // rx^3 - x = 0
    let ry_eq = b.rad_eq(ly); // ry^3 - y = 0
    let rz_eq = b.rad_eq(lz); // rz^3 - z = 0

    let cube_eq = b.poly_id(
        "(rx*ry*rz)^3 - 1",
        None,
        &[
            ("ry^3*rz^3", rx_eq),
            ("x*rz^3", ry_eq),
            ("x*y", rz_eq),
            ("1", prod_eq),
        ],
    )?;

    let rxy = b.mul_pos(rx_pos, ry_pos);
    let rxyz = b.mul_pos(rxy, rz_pos);
    let rxyz2 = b.mul_pos(rxyz, rxyz);
    let one = b.const_pos(1, 1);
    let m_pos = b.sum_all(&[rxyz2, rxyz, one])?;
    let rxyz_eq = b.div_pos(cube_eq, m_pos, "rx*ry*rz - 1")?;

    // e1 - 3 = x + y + z - 3 = (rx + ry + rz)*((rx - ry)^2 + (ry - rz)^2 + (rz - rx)^2)/2
    let r_sum = b.sum_all(&[rx_pos, ry_pos, rz_pos])?;
    let s1 = b.square("rx - ry")?;
    let s2 = b.square("ry - rz")?;
    let s3 = b.square("rz - rx")?;
    let s_all = b.sum_all(&[s1, s2, s3])?;
    let p1 = b.mul_nn(r_sum, s_all);
    let half_p1 = b.scale_nn(1, 2, p1);
    let e1_ge_3 = b.poly_id(
        "x + y + z - 3",
        Some(half_p1),
        &[("-1", rx_eq), ("-1", ry_eq), ("-1", rz_eq), ("3", rxyz_eq)],
    )?;

    // e2 - 3 = x*y + y*z + z*x - 3
    let ryz = b.mul_pos(ry_pos, rz_pos);
    let rzx = b.mul_pos(rz_pos, rx_pos);
    let pair_sum = b.sum_all(&[rxy, ryz, rzx])?;
    let q1 = b.square("rx*ry - ry*rz")?;
    let q2 = b.square("ry*rz - rz*rx")?;
    let q3 = b.square("rz*rx - rx*ry")?;
    let q_all = b.sum_all(&[q1, q2, q3])?;
    let p2 = b.mul_nn(pair_sum, q_all);
    let half_p2 = b.scale_nn(1, 2, p2);
    let e2_ge_3 = b.poly_id(
        "x*y + y*z + z*x - 3",
        Some(half_p2),
        &[
            ("-ry^3 - z", rx_eq),
            ("-x - rz^3", ry_eq),
            ("-y - rx^3", rz_eq),
            ("3*(rx*ry*rz + 1)", rxyz_eq),
        ],
    )?;

    Ok((e1_ge_3, e2_ge_3))
}

/// Append L0 steps proving `e1 - 4 >= 0`, `e2 - 6 >= 0`, `e3 - 4 >= 0`
/// from `x, y, z, w > 0, x*y*z*w = 1` using only two degree-2 square-root lifts `r1 = sqrt(x*y)`, `r2 = sqrt(z*w)`.
fn append_n4_am_gm(
    b: &mut L0Builder,
    x_pos: usize,
    y_pos: usize,
    z_pos: usize,
    w_pos: usize,
    prod_eq: usize,
) -> DynResult<(usize, usize, usize)> {
    let xy_pos = b.mul_pos(x_pos, y_pos);
    let zw_pos = b.mul_pos(z_pos, w_pos);
    let xz_pos = b.mul_pos(x_pos, z_pos);
    let xw_pos = b.mul_pos(x_pos, w_pos);

    let l1 = b.add_lift("r1", "x*y", xy_pos, 2)?;
    let l2 = b.add_lift("r2", "z*w", zw_pos, 2)?;
    let r1_pos = b.rad_nonneg(l1);
    let r2_pos = b.rad_nonneg(l2);
    let r1_eq = b.rad_eq(l1); // r1^2 - x*y = 0
    let r2_eq = b.rad_eq(l2); // r2^2 - z*w = 0

    // (r1*r2)^2 - 1 = 0 => r1*r2 - 1 = 0
    let r12_sq_eq = b.poly_id(
        "(r1*r2)^2 - 1",
        None,
        &[("r2^2", r1_eq), ("x*y", r2_eq), ("1", prod_eq)],
    )?;
    let r12 = b.mul_pos(r1_pos, r2_pos);
    let one = b.const_pos(1, 1);
    let r12_p1 = b.add(r12, one);
    let r12_eq = b.div_pos(r12_sq_eq, r12_p1, "r1*r2 - 1")?;

    // x + y >= 2*r1 via NonNegSquareDiff
    let x_p_y = b.add(x_pos, y_pos);
    let two_r1 = b.scale_pos(2, 1, r1_pos);
    let sq_xy = b.square("x - y")?;
    let xy_sq_diff = b.poly_id("(x + y)^2 - (2*r1)^2", Some(sq_xy), &[("-4", r1_eq)])?;
    let xy_ge_2r1 = b.sq_diff(x_p_y, two_r1, xy_sq_diff);

    // z + w >= 2*r2 via NonNegSquareDiff
    let z_p_w = b.add(z_pos, w_pos);
    let two_r2 = b.scale_pos(2, 1, r2_pos);
    let sq_zw = b.square("z - w")?;
    let zw_sq_diff = b.poly_id("(z + w)^2 - (2*r2)^2", Some(sq_zw), &[("-4", r2_eq)])?;
    let zw_ge_2r2 = b.sq_diff(z_p_w, two_r2, zw_sq_diff);

    // r1 + r2 - 2 >= 0 via r1*(r1 + r2 - 2) = (r1 - 1)^2 + (r1*r2 - 1)
    let sq_r1 = b.square("r1 - 1")?;
    let r1_mul = b.poly_id("r1*(r1 + r2 - 2)", Some(sq_r1), &[("1", r12_eq)])?;
    let r12_ge_2 = b.div_pos(r1_mul, r1_pos, "r1 + r2 - 2")?;
    let two_r12_ge_4 = b.scale_nn(2, 1, r12_ge_2);

    // e1 - 4 = (x + y - 2*r1) + (z + w - 2*r2) + 2*(r1 + r2 - 2) >= 0
    let e1_sum = b.sum_all(&[xy_ge_2r1, zw_ge_2r2, two_r12_ge_4])?;
    let e1_ge_4 = b.poly_id("x + y + z + w - 4", Some(e1_sum), &[])?;

    // e3 - 4 = x*y*(z + w - 2*r2) + z*w*(x + y - 2*r1) + 2*(r1 + r2 - 2) >= 0
    let t_xy = b.mul_nn(xy_pos, zw_ge_2r2);
    let t_zw = b.mul_nn(zw_pos, xy_ge_2r1);
    let e3_raw = b.sum_all(&[t_xy, t_zw, two_r12_ge_4])?;
    let e3_ge_4 = b.poly_id(
        "x*y*z + x*y*w + x*z*w + y*z*w - 4",
        Some(e3_raw),
        &[("-2*r2", r1_eq), ("-2*r1", r2_eq), ("2*r1 + 2*r2", r12_eq)],
    )?;

    // e2 - 6 = (xy + zw - 2) + (xz + yw - 2) + (xw + yz - 2) >= 0
    let sq_p1 = b.square("x*y - 1")?;
    let m_p1 = b.poly_id("x*y*(x*y + z*w - 2)", Some(sq_p1), &[("1", prod_eq)])?;
    let p1_ge = b.div_pos(m_p1, xy_pos, "x*y + z*w - 2")?;

    let sq_p2 = b.square("x*z - 1")?;
    let m_p2 = b.poly_id("x*z*(x*z + y*w - 2)", Some(sq_p2), &[("1", prod_eq)])?;
    let p2_ge = b.div_pos(m_p2, xz_pos, "x*z + y*w - 2")?;

    let sq_p3 = b.square("x*w - 1")?;
    let m_p3 = b.poly_id("x*w*(x*w + y*z - 2)", Some(sq_p3), &[("1", prod_eq)])?;
    let p3_ge = b.div_pos(m_p3, xw_pos, "x*w + y*z - 2")?;

    let e2_raw = b.sum_all(&[p1_ge, p2_ge, p3_ge])?;
    let e2_ge_6 = b.poly_id("x*y + x*z + x*w + y*z + y*w + z*w - 6", Some(e2_raw), &[])?;

    Ok((e1_ge_4, e2_ge_6, e3_ge_4))
}

// ============================================================================
// FAMILY A — Joint Compensating Negative-Power Product-Simplex Theorems
// ============================================================================

/// Helper: derive common positive parameter expressions for n=3 Family A (`a >= 1/2, a < 2, b > 2, b <= b_max`).
struct ParamStepsA3 {
    two_a_m1: usize,
    two_m_a: usize,
    b_m2: usize,
    bmax_m_b: usize,
    a_pos: usize,
    b_pos: usize,
    a_p1: usize,
    b_p1: usize,
    b_m_a: usize,
    two_b_m1: usize,
}

fn derive_params_n3(b: &mut L0Builder) -> DynResult<ParamStepsA3> {
    let two_a_m1 = b.assume(0); // 2*a - 1 >= 0
    let two_m_a = b.assume(1); // 2 - a > 0
    let b_m2 = b.assume(2); // b - 2 > 0
    let bmax_m_b = b.assume(3); // b_max - b >= 0

    let one = b.const_pos(1, 1);
    let two = b.const_pos(2, 1);
    let two_a_pos = b.add(two_a_m1, one);
    let a_pos = b.scale_pos(1, 2, two_a_pos);
    let b_pos = b.add(b_m2, two);
    let a_p1 = b.add(a_pos, one);
    let b_p1 = b.add(b_pos, one);
    let b_m_a = b.add(b_m2, two_m_a);
    let two_b_m4 = b.scale_pos(2, 1, b_m2);
    let three = b.const_pos(3, 1);
    let two_b_m1 = b.add(two_b_m4, three);

    Ok(ParamStepsA3 {
        two_a_m1,
        two_m_a,
        b_m2,
        bmax_m_b,
        a_pos,
        b_pos,
        a_p1,
        b_p1,
        b_m_a,
        two_b_m1,
    })
}

/// Build the universal bound proof for Family A1 (`n=3, k=1, m=2`, `1/2 <= a < 2, 2 < b <= 11`).
/// Goal:
/// `1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) + ((2 - a)*b*(b + 1)/((b - 2)*a*(a + 1)))*(1/(b + 1/x^2) + 1/(b + 1/y^2) + 1/(b + 1/z^2)) <= 6*(b - a)/(a*(a + 1)*(b - 2))`
fn build_a1_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let mut b = L0Builder::new();
    let p = derive_params_n3(&mut b)?;
    let x_pos = b.assume(4);
    let y_pos = b.assume(5);
    let z_pos = b.assume(6);
    let prod_eq = b.assume(7);

    // Denominator guards: x, y, z, x^2, y^2, z^2, a*x+1, ..., b*x^2+1, ..., (b-2)*a*(a+1), a*(a+1)*(b-2)
    let one = b.const_pos(1, 1);
    let ax = b.mul_pos(p.a_pos, x_pos);
    let ax1 = b.add(ax, one);
    let ay = b.mul_pos(p.a_pos, y_pos);
    let ay1 = b.add(ay, one);
    let az = b.mul_pos(p.a_pos, z_pos);
    let az1 = b.add(az, one);

    let x2 = b.mul_pos(x_pos, x_pos);
    let y2 = b.mul_pos(y_pos, y_pos);
    let z2 = b.mul_pos(z_pos, z_pos);
    let bx2 = b.mul_pos(p.b_pos, x2);
    let bx2_1 = b.add(bx2, one);
    let by2 = b.mul_pos(p.b_pos, y2);
    let by2_1 = b.add(by2, one);
    let bz2 = b.mul_pos(p.b_pos, z2);
    let bz2_1 = b.add(bz2, one);

    let param_den = b.prod_pos(&[p.b_m2, p.a_pos, p.a_p1])?;

    b.guard("x", x_pos)?;
    b.guard("y", y_pos)?;
    b.guard("z", z_pos)?;
    b.guard("x^2", x2)?;
    b.guard("y^2", y2)?;
    b.guard("z^2", z2)?;
    b.guard("a*x + 1", ax1)?;
    b.guard("a*y + 1", ay1)?;
    b.guard("a*z + 1", az1)?;
    b.guard("b*x^2 + 1", bx2_1)?;
    b.guard("b*y^2 + 1", by2_1)?;
    b.guard("b*z^2 + 1", bz2_1)?;
    b.guard("(b - 2)*a*(a + 1)", param_den)?;
    b.guard("a*(a + 1)*(b - 2)", param_den)?;

    // u = e1 - 3 >= 0, v = e2 - 3 >= 0
    let (u_ge, v_ge) = append_n3_am_gm(&mut b, x_pos, y_pos, z_pos, prod_eq)?;

    // V - 2*v >= 0 via 3*(V - 2*v) = (xy-yz)^2 + (yz-zx)^2 + (zx-xy)^2 + (xy+yz+zx-3)^2
    let sq_p1 = b.square("x*y - y*z")?;
    let sq_p2 = b.square("y*z - z*x")?;
    let sq_p3 = b.square("z*x - x*y")?;
    let sq_v = b.square("x*y + y*z + z*x - 3")?;
    let s_v2 = b.sum_all(&[sq_p1, sq_p2, sq_p3, sq_v])?;
    let three = b.const_pos(3, 1);
    let vm2v_mul = b.poly_id(
        "3*((x^2*y^2 + y^2*z^2 + z^2*x^2 - 3) - 2*(x*y + y*z + z*x - 3))",
        Some(s_v2),
        &[],
    )?;
    let vm2v = b.div_pos(
        vm2v_mul,
        three,
        "(x^2*y^2 + y^2*z^2 + z^2*x^2 - 3) - 2*(x*y + y*z + z*x - 3)",
    )?;
    let two_v = b.scale_nn(2, 1, v_ge);
    let v_big_raw = b.add(vm2v, two_v);
    let v_big = b.poly_id("x^2*y^2 + y^2*z^2 + z^2*x^2 - 3", Some(v_big_raw), &[])?;

    // U - v >= 0 via ((x-y)^2 + (y-z)^2 + (z-x)^2)/2
    let sq_x1 = b.square("x - y")?;
    let sq_x2 = b.square("y - z")?;
    let sq_x3 = b.square("z - x")?;
    let s_uv = b.sum_all(&[sq_x1, sq_x2, sq_x3])?;
    let half_s_uv = b.scale_nn(1, 2, s_uv);
    let umv = b.poly_id(
        "(x^2 + y^2 + z^2 - 3) - (x*y + y*z + z*x - 3)",
        Some(half_s_uv),
        &[],
    )?;
    let u_big_raw = b.add(umv, v_ge);
    let u_big = b.poly_id("x^2 + y^2 + z^2 - 3", Some(u_big_raw), &[])?;

    // Coefficient positivity: 2*cV + cU - cv >= 0
    // 972*(2*cV + cU - cv) = 243*(2-a)^3*(4*a+1)*b*(2*(b-2)^2 + 6*(b-2) + 3)
    //                      + (2-a)*a^2*(6*q^4 + 123*p*q^3 + 819*p^2*q^2 + 1779*p^3*q + 105*p^4)
    let four_a = b.scale_pos(4, 1, p.a_pos);
    let four_a_p1 = b.add(four_a, one);
    let bm2_2 = b.pow_pos(p.b_m2, 2)?;
    let t_2b2 = b.scale_pos(2, 1, bm2_2);
    let t_6b = b.scale_pos(6, 1, p.b_m2);
    let quad_b = b.sum_all(&[t_2b2, t_6b, three])?;
    let two_m_a_3 = b.pow_pos(p.two_m_a, 3)?;
    let term_a = b.prod_pos(&[two_m_a_3, four_a_p1, p.b_pos, quad_b])?;
    let term_a_243 = b.scale_pos(243, 1, term_a);

    let p1 = p.b_m2;
    let p2 = b.pow_pos(p1, 2)?;
    let p3 = b.pow_pos(p1, 3)?;
    let p4 = b.pow_pos(p1, 4)?;
    let q1 = p.bmax_m_b;
    let q2 = b.pow_nn(q1, 2)?;
    let q3 = b.pow_nn(q1, 3)?;
    let q4 = b.pow_nn(q1, 4)?;

    let b0 = b.scale_nn(6, 1, q4);
    let pq3 = b.mul_nn(p1, q3);
    let b1 = b.scale_nn(123, 1, pq3);
    let p2q2 = b.mul_nn(p2, q2);
    let b2 = b.scale_nn(819, 1, p2q2);
    let p3q = b.mul_nn(p3, q1);
    let b3 = b.scale_nn(1779, 1, p3q);
    let b4 = b.scale_pos(105, 1, p4);
    let bern_q1 = b.sum_all(&[b0, b1, b2, b3, b4])?;

    let a2 = b.pow_pos(p.a_pos, 2)?;
    let two_m_a_a2 = b.mul_pos(p.two_m_a, a2);
    let term_b = b.mul_pos(two_m_a_a2, bern_q1);
    let coeff_972 = b.add(term_a_243, term_b);
    let c972 = b.const_pos(972, 1);
    let coeff_v_mul = b.poly_id(
        "972*(2*b^2*(2 - a)*(b - 2)*(a + 1)^3 + b*(2 - a)*(2*b - 1)*(a + 1)^3 - a^2*(2 - a)*(b - 2)*(b + 1)^3)",
        Some(coeff_972),
        &[],
    )?;
    let coeff_v = b.div_pos(
        coeff_v_mul,
        c972,
        "2*b^2*(2 - a)*(b - 2)*(a + 1)^3 + b*(2 - a)*(2*b - 1)*(a + 1)^3 - a^2*(2 - a)*(b - 2)*(b + 1)^3",
    )?;

    // Assemble the 7 non-negative pieces of full_num:
    let b2 = b.pow_pos(p.b_pos, 2)?;
    let ap1_3 = b.pow_pos(p.a_p1, 3)?;
    let bp1_3 = b.pow_pos(p.b_p1, 3)?;

    let c_big_v = b.prod_pos(&[b2, p.two_m_a, p.b_m2, ap1_3])?;
    let p_vm2v = b.mul_nn(c_big_v, vm2v);

    let c_big_u = b.prod_pos(&[p.b_pos, p.two_m_a, p.two_b_m1, ap1_3])?;
    let p_umv = b.mul_nn(c_big_u, umv);

    let p_v = b.mul_nn(coeff_v, v_ge);

    let c_u_pos = b.prod_pos(&[p.a_pos, p.b_m2, bp1_3])?;
    let c_u = b.mul_nn(c_u_pos, p.two_a_m1);
    let p_u = b.mul_nn(c_u, u_ge);

    let c_vu = b.prod_pos(&[a2, p.b_pos, p.two_m_a, p.b_p1])?;
    let v_bigu = b.mul_nn(v_ge, u_big);
    let p_vu = b.mul_nn(c_vu, v_bigu);

    let c_uv = b.prod_pos(&[p.a_pos, b2, p.a_p1, p.b_m2])?;
    let u_bigv = b.mul_nn(u_ge, v_big);
    let p_uv = b.mul_nn(c_uv, u_bigv);

    let c_uu_raw = b.prod_pos(&[p.a_pos, p.b_pos, p.b_m_a])?;
    let c_uu = b.scale_pos(3, 1, c_uu_raw);
    let u_bigu = b.mul_nn(u_ge, u_big);
    let p_uu = b.mul_nn(c_uu, u_bigu);

    let full_num = b.sum_all(&[p_vm2v, p_umv, p_v, p_u, p_vu, p_uv, p_uu])?;

    // Scale by param_den = a*(a+1)*(b-2) to match goal's cleared numerator!
    let scaled = b.mul_nn(param_den, full_num);

    // Goal cleared numerator:
    //   n2*d1 - n1*d2 where
    //   lhs = sum1 + lam * sum2, den_lhs = D1 * ((b-2)*a*(a+1)) * D2,
    //   rhs = 6*(b-a) / (a*(a+1)*(b-2)) (+ eps if loosened!).
    let base_target_str = concat!(
        "6*(b - a)*(a*x + 1)*(a*y + 1)*(a*z + 1)*(b - 2)*a*(a + 1)*(b*x^2 + 1)*(b*y^2 + 1)*(b*z^2 + 1) ",
        "- ((x*(a*y + 1)*(a*z + 1) + y*(a*z + 1)*(a*x + 1) + z*(a*x + 1)*(a*y + 1))*(b - 2)*a*(a + 1)*(b*x^2 + 1)*(b*y^2 + 1)*(b*z^2 + 1) ",
        "+ (2 - a)*b*(b + 1)*(x^2*(b*y^2 + 1)*(b*z^2 + 1) + y^2*(b*z^2 + 1)*(b*x^2 + 1) + z^2*(b*x^2 + 1)*(b*y^2 + 1))*(a*x + 1)*(a*y + 1)*(a*z + 1))*a*(a + 1)*(b - 2)"
    );

    // Note: in expanding D1 = (ax+1)(ay+1)(az+1) = a^3*xyz + a^2*e2 + a*e1 + 1,
    // we reduce xyz = 1 via ideal_terms!
    // Wait: let's compute the exact ideal multiplier on (x*y*z - 1) using exact polynomial algebra!
    // Actually: `scaled - base_target` is divisible by `(x*y*z - 1)`! Let's compute the exact quotient symbolically via Poly or direct formula:
    // Notice:
    //   g1_num = 3*D1(xyz=1) - (a+1)*(3*a^2 + 2*a*e2 + e1), whereas exact D1 = a^3*xyz + a^2*e2 + a*e1 + 1,
    //   sum1_num = 3*a^2*xyz + 2*a*e2 + e1!
    //   So 3*D1 - (a+1)*sum1_num = 3*a^3*xyz + 3 - (a+1)*3*a^2*xyz + ... = -3*a^2*xyz + 3 + ...
    //   Wait: diff_1 = (3*D1 - (a+1)*sum1_num) - g1_num = -3*a^2*(xyz - 1)!
    //   And diff_2 = (3*D2 - (b+1)*sum2_num) - g2_num = -3*b^2*(x^2*y^2*z^2 - 1) = -3*b^2*(xyz + 1)*(xyz - 1)!
    //   AND in D1 = D1_red + a^3*(xyz - 1), D2 = D2_red + b^3*(xyz + 1)*(xyz - 1)!
    // Let's write the exact multiplier directly!
    //   target = param_den * [ a*(b-2)*(g1_num - 3*a^2*(xyz-1))*(D2_red + b^3*(xyz+1)*(xyz-1))
    //                        + (2-a)*b*(g2_num - 3*b^2*(xyz+1)*(xyz-1))*(D1_red + a^3*(xyz-1)) ]
    //   Wait: target - param_den * full_num = (xyz - 1) * H_ideal!
    //   Even simpler: compute H_ideal explicitly as:
    //   param_den * [ a*(b-2)*(-3*a^2*D2 + g1_num_red*b^3*(xyz+1))
    //               + (2-a)*b*(-3*b^2*(xyz+1)*D1 + g2_num_red*a^3) ]!
    // Wait: check algebra:
    //   (A + dA)*(B + dB) - A*B = dA*(B + dB) + A*dB!
    //   Here A1 = g1_num, dA1 = -3*a^2*(xyz-1), B1 = D2_red, dB1 = b^3*(xyz+1)*(xyz-1), B1 + dB1 = D2!
    //   And  A2 = g2_num, dA2 = -3*b^2*(xyz+1)*(xyz-1), B2 = D1_red, dB2 = a^3*(xyz-1), B2 + dB2 = D1!
    //   OH! THAT'S EXACT!!
    //   Wait: check the sign of `g1_num`:
    //   3*D1 - (a+1)*sum1_num = 3*(a^3*xyz + a^2*e2 + a*e1 + 1) - (a+1)*(3*a^2*xyz + 2*a*e2 + e1)
    //                         = -3*a^2*xyz + (a^2-2a)*e2 + (2a-1)*e1 + 3
    //                         = g1_num - 3*a^2*(xyz - 1)! YES!!
    //   AND for `6*(b-a) = 3*(b-2)*a + 3*(2-a)*b` (check: 3ab - 6a + 6b - 3ab = 6(b-a)! YES!):
    //   base_target = param_den * [ (a+1)*(b-2)*a*(3*D1 - (a+1)*sum1_num)/(a+1)*D2 + ... ]
    //   Wait: base_target = param_den * [ a*(b-2)*(3*D1 - (a+1)*sum1_num)*D2 + (2-a)*b*(3*D2 - (b+1)*sum2_num)*D1 ]!
    //   Check constant factor of (a+1):
    //     6*(b-a)*D1*(b-2)*a*(a+1)*D2 - (sum1_num*(b-2)*a*(a+1)*D2 + (2-a)*b*(b+1)*sum2_num*D1)*a*(a+1)*(b-2)
    //     = a*(a+1)*(b-2) * [ (3*a*(b-2) + 3*(2-a)*b)*D1*D2 - a*(a+1)*(b-2)*sum1_num*D2 - (2-a)*b*(b+1)*sum2_num*D1 ]
    //     = a*(a+1)*(b-2) * [ a*(b-2)*(3*D1 - (a+1)*sum1_num)*D2 + (2-a)*b*(3*D2 - (b+1)*sum2_num)*D1 ]!!
    //   EXACT!!
    let ideal_coeff = concat!(
        "a*(a + 1)*(b - 2)*(",
        "a*(b - 2)*(-3*a^2*(b*x^2 + 1)*(b*y^2 + 1)*(b*z^2 + 1) + (a*(a - 2)*(x*y + y*z + z*x - 3) + (2*a - 1)*(x + y + z - 3))*b^3*(x*y*z + 1)) ",
        "+ (2 - a)*b*(-3*b^2*(x*y*z + 1)*(a*x + 1)*(a*y + 1)*(a*z + 1) + (b*(b - 2)*(x^2*y^2 + y^2*z^2 + z^2*x^2 - 3) + (2*b - 1)*(x^2 + y^2 + z^2 - 3))*a^3))"
    );

    let concl = if let Some((eps_n, eps_d)) = loosen_eps {
        // Loosened goal: LHS <= RHS + eps_n / eps_d
        // Cleared numerator = eps_d * base_target + eps_n * den_lhs * den_rhs
        let d1_pos = b.prod_pos(&[ax1, ay1, az1])?;
        let d2_pos = b.prod_pos(&[bx2_1, by2_1, bz2_1])?;
        let pd2 = b.mul_pos(param_den, param_den);
        let den_prod = b.prod_pos(&[d1_pos, d2_pos, pd2])?;
        let scaled_base = b.scale_nn(eps_d, 1, scaled);
        let eps_term = b.scale_pos(eps_n, 1, den_prod);
        let total = b.add(scaled_base, eps_term);
        let target_loosen = format!(
            "(6*(b - a)*{eps_d} + {eps_n}*a*(a + 1)*(b - 2))*(a*x + 1)*(a*y + 1)*(a*z + 1)*(b - 2)*a*(a + 1)*(b*x^2 + 1)*(b*y^2 + 1)*(b*z^2 + 1) \
            - ((x*(a*y + 1)*(a*z + 1) + y*(a*z + 1)*(a*x + 1) + z*(a*x + 1)*(a*y + 1))*(b - 2)*a*(a + 1)*(b*x^2 + 1)*(b*y^2 + 1)*(b*z^2 + 1) \
            + (2 - a)*b*(b + 1)*(x^2*(b*y^2 + 1)*(b*z^2 + 1) + y^2*(b*z^2 + 1)*(b*x^2 + 1) + z^2*(b*x^2 + 1)*(b*y^2 + 1))*(a*x + 1)*(a*y + 1)*(a*z + 1))*a*(a + 1)*(b - 2)*{eps_d}"
        );
        let ideal_scaled = format!("{eps_d}*({ideal_coeff})");
        b.poly_id(&target_loosen, Some(total), &[(&ideal_scaled, prod_eq)])?
    } else {
        b.poly_id(base_target_str, Some(scaled), &[(ideal_coeff, prod_eq)])?
    };

    Ok(b.build(concl))
}

fn build_a1_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params = vec!["a".into(), "b".into()];
    let param_assumptions = vec![
        parse_relation("a >= 1/2")?,
        parse_relation("a < 2")?,
        parse_relation("b > 2")?,
        parse_relation("b <= 11")?,
    ];
    let vars = vec!["x".into(), "y".into(), "z".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("z > 0")?,
        parse_relation("x*y*z = 1")?,
    ];
    let goal = parse_relation(
        "1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) + ((2 - a)*b*(b + 1)/((b - 2)*a*(a + 1)))*(1/(b + 1/x^2) + 1/(b + 1/y^2) + 1/(b + 1/z^2)) <= 6*(b - a)/(a*(a + 1)*(b - 2))",
    )?;
    let bound_cert = build_a1_bound_cert(None)?;

    // 1) Attained sharpness at (1, 1, 1)
    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    wm.insert("z".into(), parse("1")?);
    let eq_cert = {
        let mut b = L0Builder::new();
        let p = derive_params_n3(&mut b)?;
        let param_den = b.prod_pos(&[p.b_m2, p.a_pos, p.a_p1])?;
        b.guard("a + 1", p.a_p1)?;
        b.guard("b + 1", p.b_p1)?;
        b.guard("(b - 2)*a*(a + 1)", param_den)?;
        b.guard("a*(a + 1)*(b - 2)", param_den)?;
        let z = b.const_zero();
        b.build(z)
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
                cert_const_zero(),
            ],
            equality_cert: eq_cert,
        },
    };

    // 2) BoundaryLimit sharpness along (1/t, 1/t, t^2), t -> 0+, q = 1, rate_k_expr = 2/a^2 + 2*(2-a)*(b+1)/(a*(a+1)*b*(b-2))
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1/t")?);
    cm.insert("y".into(), parse("1/t")?);
    cm.insert("z".into(), parse("t^2")?);

    // Curve assumptions: 0..3 params, 4: t > 0, 5: t <= 1
    let feas_inv_t = {
        let mut b = L0Builder::new();
        let t_pos = b.assume(4);
        b.guard("t", t_pos)?;
        let one = b.const_pos(1, 1);
        b.build(one)
    };
    let feas_t2 = {
        let mut b = L0Builder::new();
        let t_pos = b.assume(4);
        let t2 = b.mul_pos(t_pos, t_pos);
        b.build(t2)
    };
    let feas_prod = {
        let mut b = L0Builder::new();
        let t_pos = b.assume(4);
        b.guard("t", t_pos)?;
        let z = b.const_zero();
        b.build(z)
    };
    let rate_k_str = "(2*b*(a + 1)*(b - 2) + 2*a*(2 - a)*(b + 1))/(a^2*(a + 1)*b*(b - 2))";
    let k_pos_cert = {
        let mut b = L0Builder::new();
        let p = derive_params_n3(&mut b)?;
        let a2 = b.mul_pos(p.a_pos, p.a_pos);
        let den = b.prod_pos(&[a2, p.a_p1, p.b_pos, p.b_m2])?;
        b.guard("a^2*(a + 1)*b*(b - 2)", den)?;
        let t1 = b.prod_pos(&[p.b_pos, p.a_p1, p.b_m2])?;
        let t1_2 = b.scale_pos(2, 1, t1);
        let t2 = b.prod_pos(&[p.a_pos, p.two_m_a, p.b_p1])?;
        let t2_2 = b.scale_pos(2, 1, t2);
        let num = b.add(t1_2, t2_2);
        let concl = b.poly_id("2*b*(a + 1)*(b - 2) + 2*a*(2 - a)*(b + 1)", Some(num), &[])?;
        b.build(concl)
    };

    // Squeeze cert: gap = RHS - LHS(1/t, 1/t, t^2) <= rate_k * t.
    // Notice:
    //   RHS - LHS = [ 2*t/(a*(a+t)) - t^2/(a*t^2+1) ] + lam * [ 2*t^2/(b*(b+t^2)) - t^4/(b*t^4+1) ]
    //   rate_k * t - gap = [ 2*t^2/(a^2*(a+t)) + t^2/(a*t^2+1) ]
    //                    + lam * [ 2*t*(b*(1-t) + t^2)/(b^2*(b+t^2)) + t^4/(b*t^4+1) ] > 0!
    // Check denominators in `Poly::rational_from_expr`:
    //   1/(a + 1/(1/t)) -> 1/(a + t) -> num=1, den=a+t (guard: t, a+t)
    //   1/(a + 1/t^2)   -> num=t^2, den=a*t^2+1 (guard: t^2, a*t^2+1)
    //   1/(b + 1/(1/t)^2) -> 1/(b + t^2) -> num=1, den=b+t^2 (guard: t^2, b+t^2)
    //   1/(b + 1/(t^2)^2) -> num=t^4, den=b*t^4+1 (guard: t^4, b*t^4+1)
    let squeeze_cert = {
        let mut b = L0Builder::new();
        let p = derive_params_n3(&mut b)?;
        let t_pos = b.assume(4); // t > 0
        let om_t = b.assume(5); // 1 - t >= 0
        let one = b.const_pos(1, 1);

        let t2 = b.mul_pos(t_pos, t_pos);
        let t4 = b.mul_pos(t2, t2);
        let a_pt = b.add(p.a_pos, t_pos);
        let at2 = b.mul_pos(p.a_pos, t2);
        let at2_1 = b.add(at2, one);
        let b_pt2 = b.add(p.b_pos, t2);
        let bt4 = b.mul_pos(p.b_pos, t4);
        let bt4_1 = b.add(bt4, one);
        let a2 = b.mul_pos(p.a_pos, p.a_pos);
        let param_den = b.prod_pos(&[p.b_m2, p.a_pos, p.a_p1])?;
        let k_den = b.prod_pos(&[a2, p.a_p1, p.b_pos, p.b_m2])?;

        // Notice 1/(1/t) has inner denom t and outer denom 1/t; (1/t)^2 has denom t^2; 1/t^2 has denom t^2.
        b.guard("t", t_pos)?;
        b.guard("t^2", t2)?;
        b.guard("t^4", t4)?;
        b.guard("a + t", a_pt)?;
        b.guard("a*t^2 + 1", at2_1)?;
        b.guard("b + t^2", b_pt2)?;
        b.guard("b*t^4 + 1", bt4_1)?;
        b.guard("(b - 2)*a*(a + 1)", param_den)?;
        b.guard("a*(a + 1)*(b - 2)", param_den)?;
        b.guard("a^2*(a + 1)*b*(b - 2)", k_den)?;

        // Check `gap` denominator produced by `rational_from_expr`:
        //   rhs_sub = 6*(b-a) / (a*(a+1)*(b-2))  (den = D_p)
        //   lhs_sub:
        //     term1 = 1/(a+t) + 1/(a+t) + 1/(a+1/t^2) -> den = (a+t)*(a*t^2+1)
        //     term2 = lam * (1/(b+t^2) + 1/(b+t^2) + 1/(b+1/t^4)) -> den = D_p*(b+t^2)*(b*t^4+1)
        //     lhs_sub den = (a+t)*(a*t^2+1)*D_p*(b+t^2)*(b*t^4+1)
        //   gap = rhs_sub - lhs_sub -> den = D_p^2 * (a+t)*(a*t^2+1)*(b+t^2)*(b*t^4+1)
        //   rhs_sq = rate_k * t -> den = a^2*(a+1)*b*(b-2) = a*b*D_p
        // So cleared diff = rhs_sq_num * gap_den - gap_num * rhs_sq_den
        //                 = (a*b*D_p^3) * (a+t)*(a*t^2+1)*(b+t^2)*(b*t^4+1) * (rate_k*t - gap)!
        // Let's build the 4 positive pieces of `(rate_k*t - gap) * a^2*b^2*D_p*(a+t)*(a*t^2+1)*(b+t^2)*(b*t^4+1)`
        // and multiply by `D_p^2` (Wait: `a*b*D_p^3` vs `a^2*b^2*D_p`: ratio is `D_p^2 / (a*b)`!
        // Let's check exact multiplier:
        //   Piece 1: 2*t^2 / (a^2*(a+t))        -> needs denom a^2*(a+t)
        //   Piece 2: t^2 / (a*t^2 + 1)          -> needs denom (a*t^2+1)
        //   Piece 3: lam * 2*t*(b*(1-t)+t^2) / (b^2*(b+t^2))
        //            = 2*(2-a)*(b+1)*t*(b*(1-t)+t^2) / (b*D_p*(b+t^2)) -> needs denom b*D_p*(b+t^2)
        //   Piece 4: lam * t^4 / (b*t^4 + 1)
        //            = (2-a)*b*(b+1)*t^4 / (D_p*(b*t^4+1))             -> needs denom D_p*(b*t^4+1)
        //   LCM of all 4 piece denoms is `a^2*(a+1)*b*(b-2)*(a+t)*(a*t^2+1)*(b+t^2)*(b*t^4+1) = k_den * (a+t)*(a*t^2+1)*(b+t^2)*(b*t^4+1)`!
        //   And `gap_den * k_den = D_p^2 * k_den * (a+t)*(a*t^2+1)*(b+t^2)*(b*t^4+1)`!
        //   So multiplying the 4-piece numerator by `D_p^2` matches `relation_to_fact` EXACTLY!!
        // Piece 1 * k_den * prod_4: 2*t^2 * (a+1)*b*(b-2) * (a*t^2+1)*(b+t^2)*(b*t^4+1)
        let p1 = b.prod_pos(&[t2, p.a_p1, p.b_pos, p.b_m2, at2_1, b_pt2, bt4_1])?;
        let p1_2 = b.scale_pos(2, 1, p1);
        // Piece 2 * k_den * prod_4: t^2 * k_den * (a+t)*(b+t^2)*(b*t^4+1)
        let p2 = b.prod_pos(&[t2, k_den, a_pt, b_pt2, bt4_1])?;
        // Piece 3 * k_den * prod_4: 2*(2-a)*(b+1)*t*(b*(1-t)+t^2) * a * (a+t)*(a*t^2+1)*(b*t^4+1)
        let b_omt = b.mul_nn(p.b_pos, om_t);
        let b_omt_p_t2 = b.add(b_omt, t2);
        let p3 = b.prod_pos(&[
            p.two_m_a, p.b_p1, t_pos, b_omt_p_t2, p.a_pos, a_pt, at2_1, bt4_1,
        ])?;
        let p3_2 = b.scale_pos(2, 1, p3);
        // Piece 4 * k_den * prod_4: (2-a)*b*(b+1)*t^4 * a*b * (a+t)*(a*t^2+1)*(b+t^2)
        let b2 = b.mul_pos(p.b_pos, p.b_pos);
        let p4 = b.prod_pos(&[p.two_m_a, b2, p.b_p1, t4, p.a_pos, a_pt, at2_1, b_pt2])?;

        let sum4 = b.sum_all(&[p1_2, p2, p3_2, p4])?;
        let dp2 = b.mul_pos(param_den, param_den);
        let total = b.mul_pos(dp2, sum4);

        let target = concat!(
            "(2*b*(a + 1)*(b - 2) + 2*a*(2 - a)*(b + 1))*t*a*(a + 1)*(b - 2)*(a + t)*(a*t^2 + 1)*(b - 2)*a*(a + 1)*(b + t^2)*(b*t^4 + 1) ",
            "- (6*(b - a)*(a + t)*(a*t^2 + 1)*(b - 2)*a*(a + 1)*(b + t^2)*(b*t^4 + 1) ",
            "- ((2*(a*t^2 + 1) + t^2*(a + t))*(b - 2)*a*(a + 1)*(b + t^2)*(b*t^4 + 1) ",
            "+ (2 - a)*b*(b + 1)*(2*(b*t^4 + 1) + t^4*(b + t^2))*(a + t)*(a*t^2 + 1))*a*(a + 1)*(b - 2))*a^2*(a + 1)*b*(b - 2)"
        );
        let concl = b.poly_id(target, Some(total), &[])?;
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
            feasibility_certs: vec![feas_inv_t.clone(), feas_inv_t, feas_t2, feas_prod],
            rate_k_expr: parse(rate_k_str)?,
            rate_power_q: 1,
            k_pos_cert,
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

/// Build universal bound proof for Family A2 (`n=3, k=1, m=3`, `1/2 <= a < 2, 2 < b <= 17`).
/// Cleared-parameter goal:
/// `a*(a + 1)*(b - 2)*(1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z)) + (2 - a)*b*(b + 1)*(1/(b + 1/x^3) + 1/(b + 1/y^3) + 1/(b + 1/z^3)) <= 6*(b - a)`
fn build_a2_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let mut b = L0Builder::new();
    let p = derive_params_n3(&mut b)?;
    let x_pos = b.assume(4);
    let y_pos = b.assume(5);
    let z_pos = b.assume(6);
    let prod_eq = b.assume(7);

    let one = b.const_pos(1, 1);
    let ax = b.mul_pos(p.a_pos, x_pos);
    let ax1 = b.add(ax, one);
    let ay = b.mul_pos(p.a_pos, y_pos);
    let ay1 = b.add(ay, one);
    let az = b.mul_pos(p.a_pos, z_pos);
    let az1 = b.add(az, one);

    let x3 = b.pow_pos(x_pos, 3)?;
    let y3 = b.pow_pos(y_pos, 3)?;
    let z3 = b.pow_pos(z_pos, 3)?;
    let bx3 = b.mul_pos(p.b_pos, x3);
    let bx3_1 = b.add(bx3, one);
    let by3 = b.mul_pos(p.b_pos, y3);
    let by3_1 = b.add(by3, one);
    let bz3 = b.mul_pos(p.b_pos, z3);
    let bz3_1 = b.add(bz3, one);

    b.guard("x", x_pos)?;
    b.guard("y", y_pos)?;
    b.guard("z", z_pos)?;
    b.guard("x^3", x3)?;
    b.guard("y^3", y3)?;
    b.guard("z^3", z3)?;
    b.guard("a*x + 1", ax1)?;
    b.guard("a*y + 1", ay1)?;
    b.guard("a*z + 1", az1)?;
    b.guard("b*x^3 + 1", bx3_1)?;
    b.guard("b*y^3 + 1", by3_1)?;
    b.guard("b*z^3 + 1", bz3_1)?;

    // u = e1 - 3 >= 0, v = e2 - 3 >= 0
    let (u_ge, v_ge) = append_n3_am_gm(&mut b, x_pos, y_pos, z_pos, prod_eq)?;

    // F1 - 3 = x^3 + y^3 + z^3 - 3 = (x + y + z)*((x-y)^2 + (y-z)^2 + (z-x)^2)/2 >= 0 (mod xyz = 1)
    let e1_pos = b.sum_all(&[x_pos, y_pos, z_pos])?;
    let sx1 = b.square("x - y")?;
    let sx2 = b.square("y - z")?;
    let sx3 = b.square("z - x")?;
    let sx_all = b.sum_all(&[sx1, sx2, sx3])?;
    let f1_raw = b.mul_nn(e1_pos, sx_all);
    let f1_half = b.scale_nn(1, 2, f1_raw);
    let u_big = b.poly_id("x^3 + y^3 + z^3 - 3", Some(f1_half), &[("3", prod_eq)])?;

    // F2 - 3 >= 3*(e2 - 3):
    // 9*(F2 - 3) - 27*(e2 - 3) = [9*F2 - e2^3] + (e2 - 3)*(e2^2 + 3*e2 - 18)
    // Wait: e2^2 + 3*e2 - 18 = (e2 - 3)*(e2 + 6)!
    // So 9*(F2 - 3 - 3*(e2 - 3)) = e2*sum((xy-yz)^2) + 3*sum((xy+yz)*(xy-yz)^2) + (e2 - 3)^2*(e2 + 6) >= 0!
    let xy_pos = b.mul_pos(x_pos, y_pos);
    let yz_pos = b.mul_pos(y_pos, z_pos);
    let zx_pos = b.mul_pos(z_pos, x_pos);
    let e2_pos = b.sum_all(&[xy_pos, yz_pos, zx_pos])?;
    let sp1 = b.square("x*y - y*z")?;
    let sp2 = b.square("y*z - z*x")?;
    let sp3 = b.square("z*x - x*y")?;
    let sp_all = b.sum_all(&[sp1, sp2, sp3])?;
    let c1_t = b.mul_nn(e2_pos, sp_all);

    let xy_yz = b.add(xy_pos, yz_pos);
    let yz_zx = b.add(yz_pos, zx_pos);
    let zx_xy = b.add(zx_pos, xy_pos);
    let w1 = b.mul_nn(xy_yz, sp1);
    let w2 = b.mul_nn(yz_zx, sp2);
    let w3 = b.mul_nn(zx_xy, sp3);
    let w_all = b.sum_all(&[w1, w2, w3])?;
    let c2_t = b.scale_nn(3, 1, w_all);

    let sq_v = b.square("x*y + y*z + z*x - 3")?;
    let six = b.const_pos(6, 1);
    let e2_p6 = b.add(e2_pos, six);
    let c3_t = b.mul_nn(sq_v, e2_p6);

    let f2_9 = b.sum_all(&[c1_t, c2_t, c3_t])?;
    let nine = b.const_pos(9, 1);
    let f2_9_id = b.poly_id(
        "9*((x^3*y^3 + y^3*z^3 + z^3*x^3 - 3) - 3*(x*y + y*z + z*x - 3))",
        Some(f2_9),
        &[],
    )?;
    let vm3v = b.div_pos(
        f2_9_id,
        nine,
        "(x^3*y^3 + y^3*z^3 + z^3*x^3 - 3) - 3*(x*y + y*z + z*x - 3)",
    )?;
    let three_v = b.scale_nn(3, 1, v_ge);
    let v_big_raw = b.add(vm3v, three_v);
    let v_big = b.poly_id("x^3*y^3 + y^3*z^3 + z^3*x^3 - 3", Some(v_big_raw), &[])?;

    // Coefficient positivity: 3*cV - cv >= 0 on 1/2 <= a < 2, 2 < b <= 17
    // 500*(3*cV - cv) = (2-a)*(b-2) * [ 375*b^2*(2-a)^2*(4*a+1) + a^2*(8*q^3 + 144*p*q^2 + 639*p^2*q + 3*p^3) ]
    let four_a = b.scale_pos(4, 1, p.a_pos);
    let four_a_p1 = b.add(four_a, one);
    let b2 = b.pow_pos(p.b_pos, 2)?;
    let two_m_a_2 = b.pow_pos(p.two_m_a, 2)?;
    let ta = b.prod_pos(&[b2, two_m_a_2, four_a_p1])?;
    let ta_375 = b.scale_pos(375, 1, ta);

    let p1 = p.b_m2;
    let p2 = b.pow_pos(p1, 2)?;
    let p3 = b.pow_pos(p1, 3)?;
    let q1 = p.bmax_m_b; // 17 - b >= 0
    let q2 = b.pow_nn(q1, 2)?;
    let q3 = b.pow_nn(q1, 3)?;
    let tq0 = b.scale_nn(8, 1, q3);
    let pq2 = b.mul_nn(p1, q2);
    let tq1 = b.scale_nn(144, 1, pq2);
    let p2q = b.mul_nn(p2, q1);
    let tq2 = b.scale_nn(639, 1, p2q);
    let tq3 = b.scale_pos(3, 1, p3);
    let bern = b.sum_all(&[tq0, tq1, tq2, tq3])?;
    let a2 = b.pow_pos(p.a_pos, 2)?;
    let tb = b.mul_pos(a2, bern);

    let inner_500 = b.add(ta_375, tb);
    let fac_ab = b.mul_pos(p.two_m_a, p.b_m2);
    let lhs_500 = b.mul_pos(fac_ab, inner_500);
    let c500 = b.const_pos(500, 1);
    let cv_mul = b.poly_id(
        "500*(3*b^2*(2 - a)*(b - 2)*(a + 1)^3 - a^2*(2 - a)*(b - 2)*(b + 1)^3)",
        Some(lhs_500),
        &[],
    )?;
    let coeff_v = b.div_pos(
        cv_mul,
        c500,
        "3*b^2*(2 - a)*(b - 2)*(a + 1)^3 - a^2*(2 - a)*(b - 2)*(b + 1)^3",
    )?;

    // Assemble the 7 non-negative pieces of full_num (now with F1, F2):
    let ap1_3 = b.pow_pos(p.a_p1, 3)?;
    let bp1_3 = b.pow_pos(p.b_p1, 3)?;

    let c_big_v = b.prod_pos(&[b2, p.two_m_a, p.b_m2, ap1_3])?;
    let p_vm3v = b.mul_nn(c_big_v, vm3v);

    let c_big_u = b.prod_pos(&[p.b_pos, p.two_m_a, p.two_b_m1, ap1_3])?;
    let p_big_u = b.mul_nn(c_big_u, u_big);

    let p_v = b.mul_nn(coeff_v, v_ge);

    let c_u_pos = b.prod_pos(&[p.a_pos, p.b_m2, bp1_3])?;
    let c_u = b.mul_nn(c_u_pos, p.two_a_m1);
    let p_u = b.mul_nn(c_u, u_ge);

    let c_vu = b.prod_pos(&[a2, p.b_pos, p.two_m_a, p.b_p1])?;
    let v_bigu = b.mul_nn(v_ge, u_big);
    let p_vu = b.mul_nn(c_vu, v_bigu);

    let c_uv = b.prod_pos(&[p.a_pos, b2, p.a_p1, p.b_m2])?;
    let u_bigv = b.mul_nn(u_ge, v_big);
    let p_uv = b.mul_nn(c_uv, u_bigv);

    let c_uu_raw = b.prod_pos(&[p.a_pos, p.b_pos, p.b_m_a])?;
    let c_uu = b.scale_pos(3, 1, c_uu_raw);
    let u_bigu = b.mul_nn(u_ge, u_big);
    let p_uu = b.mul_nn(c_uu, u_bigu);

    let full_num = b.sum_all(&[p_vm3v, p_big_u, p_v, p_u, p_vu, p_uv, p_uu])?;

    let ideal_coeff = concat!(
        "a*(b - 2)*(-3*a^2*(b*x^3 + 1)*(b*y^3 + 1)*(b*z^3 + 1) + (a*(a - 2)*(x*y + y*z + z*x - 3) + (2*a - 1)*(x + y + z - 3))*b^3*(x^2*y^2*z^2 + x*y*z + 1)) ",
        "+ (2 - a)*b*(-3*b^2*(x^2*y^2*z^2 + x*y*z + 1)*(a*x + 1)*(a*y + 1)*(a*z + 1) + (b*(b - 2)*(x^3*y^3 + y^3*z^3 + z^3*x^3 - 3) + (2*b - 1)*(x^3 + y^3 + z^3 - 3))*a^3)"
    );

    let base_target_str = concat!(
        "6*(b - a)*(a*x + 1)*(a*y + 1)*(a*z + 1)*(b*x^3 + 1)*(b*y^3 + 1)*(b*z^3 + 1) ",
        "- (a*(a + 1)*(b - 2)*(x*(a*y + 1)*(a*z + 1) + y*(a*z + 1)*(a*x + 1) + z*(a*x + 1)*(a*y + 1))*(b*x^3 + 1)*(b*y^3 + 1)*(b*z^3 + 1) ",
        "+ (2 - a)*b*(b + 1)*(x^3*(b*y^3 + 1)*(b*z^3 + 1) + y^3*(b*z^3 + 1)*(b*x^3 + 1) + z^3*(b*x^3 + 1)*(b*y^3 + 1))*(a*x + 1)*(a*y + 1)*(a*z + 1))"
    );

    let concl = if let Some((eps_n, eps_d)) = loosen_eps {
        let d1_pos = b.prod_pos(&[ax1, ay1, az1])?;
        let d2_pos = b.prod_pos(&[bx3_1, by3_1, bz3_1])?;
        let den_prod = b.mul_pos(d1_pos, d2_pos);
        let scaled_base = b.scale_nn(eps_d, 1, full_num);
        let eps_term = b.scale_pos(eps_n, 1, den_prod);
        let total = b.add(scaled_base, eps_term);
        let target_loosen = format!(
            "(6*(b - a)*{eps_d} + {eps_n})*(a*x + 1)*(a*y + 1)*(a*z + 1)*(b*x^3 + 1)*(b*y^3 + 1)*(b*z^3 + 1) \
            - (a*(a + 1)*(b - 2)*(x*(a*y + 1)*(a*z + 1) + y*(a*z + 1)*(a*x + 1) + z*(a*x + 1)*(a*y + 1))*(b*x^3 + 1)*(b*y^3 + 1)*(b*z^3 + 1) \
            + (2 - a)*b*(b + 1)*(x^3*(b*y^3 + 1)*(b*z^3 + 1) + y^3*(b*z^3 + 1)*(b*x^3 + 1) + z^3*(b*x^3 + 1)*(b*y^3 + 1))*(a*x + 1)*(a*y + 1)*(a*z + 1))*{eps_d}"
        );
        let ideal_scaled = format!("{eps_d}*({ideal_coeff})");
        b.poly_id(&target_loosen, Some(total), &[(&ideal_scaled, prod_eq)])?
    } else {
        b.poly_id(base_target_str, Some(full_num), &[(ideal_coeff, prod_eq)])?
    };

    Ok(b.build(concl))
}

fn build_a2_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params = vec!["a".into(), "b".into()];
    let param_assumptions = vec![
        parse_relation("a >= 1/2")?,
        parse_relation("a < 2")?,
        parse_relation("b > 2")?,
        parse_relation("b <= 17")?,
    ];
    let vars = vec!["x".into(), "y".into(), "z".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("z > 0")?,
        parse_relation("x*y*z = 1")?,
    ];
    let goal = parse_relation(
        "a*(a + 1)*(b - 2)*(1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z)) + (2 - a)*b*(b + 1)*(1/(b + 1/x^3) + 1/(b + 1/y^3) + 1/(b + 1/z^3)) <= 6*(b - a)",
    )?;
    let bound_cert = build_a2_bound_cert(None)?;

    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    wm.insert("z".into(), parse("1")?);
    let eq_cert = {
        let mut b = L0Builder::new();
        let p = derive_params_n3(&mut b)?;
        b.guard("a + 1", p.a_p1)?;
        b.guard("b + 1", p.b_p1)?;
        let z = b.const_zero();
        b.build(z)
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
                cert_const_zero(),
            ],
            equality_cert: eq_cert,
        },
    };

    // BoundaryLimit along (1/t, 1/t, t^2), q = 1, rate_k_expr = (2*b*(a+1)*(b-2) + 2*a*(2-a)*(b+1))/(a*b)
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1/t")?);
    cm.insert("y".into(), parse("1/t")?);
    cm.insert("z".into(), parse("t^2")?);
    let feas_inv_t = {
        let mut b = L0Builder::new();
        let t_pos = b.assume(4);
        b.guard("t", t_pos)?;
        let one = b.const_pos(1, 1);
        b.build(one)
    };
    let feas_t2 = {
        let mut b = L0Builder::new();
        let t_pos = b.assume(4);
        let t2 = b.mul_pos(t_pos, t_pos);
        b.build(t2)
    };
    let feas_prod = {
        let mut b = L0Builder::new();
        let t_pos = b.assume(4);
        b.guard("t", t_pos)?;
        let z = b.const_zero();
        b.build(z)
    };
    let rate_k_str = "(2*b*(a + 1)*(b - 2) + 2*a*(2 - a)*(b + 1))/(a*b)";
    let k_pos_cert = {
        let mut b = L0Builder::new();
        let p = derive_params_n3(&mut b)?;
        let ab = b.mul_pos(p.a_pos, p.b_pos);
        b.guard("a*b", ab)?;
        let t1 = b.prod_pos(&[p.b_pos, p.a_p1, p.b_m2])?;
        let t1_2 = b.scale_pos(2, 1, t1);
        let t2 = b.prod_pos(&[p.a_pos, p.two_m_a, p.b_p1])?;
        let t2_2 = b.scale_pos(2, 1, t2);
        let num = b.add(t1_2, t2_2);
        let concl = b.poly_id("2*b*(a + 1)*(b - 2) + 2*a*(2 - a)*(b + 1)", Some(num), &[])?;
        b.build(concl)
    };
    let squeeze_cert = {
        let mut b = L0Builder::new();
        let p = derive_params_n3(&mut b)?;
        let t_pos = b.assume(4);
        let om_t = b.assume(5);
        let one = b.const_pos(1, 1);

        let t2 = b.mul_pos(t_pos, t_pos);
        let t3 = b.mul_pos(t2, t_pos);
        let t6 = b.mul_pos(t3, t3);
        let a_pt = b.add(p.a_pos, t_pos);
        let at2 = b.mul_pos(p.a_pos, t2);
        let at2_1 = b.add(at2, one);
        let b_pt3 = b.add(p.b_pos, t3);
        let bt6 = b.mul_pos(p.b_pos, t6);
        let bt6_1 = b.add(bt6, one);
        let ab = b.mul_pos(p.a_pos, p.b_pos);

        b.guard("t", t_pos)?;
        b.guard("t^2", t2)?;
        b.guard("t^3", t3)?;
        b.guard("t^6", t6)?;
        b.guard("a + t", a_pt)?;
        b.guard("a*t^2 + 1", at2_1)?;
        b.guard("b + t^3", b_pt3)?;
        b.guard("b*t^6 + 1", bt6_1)?;
        b.guard("a*b", ab)?;

        // 4 positive pieces multiplied by a*b*(a+t)*(a*t^2+1)*(b+t^3)*(b*t^6+1):
        // Piece 1: a*(a+1)*(b-2) * 2*t^2/(a^2*(a+t)) -> 2*t^2*b*(a+1)*(b-2)*(a*t^2+1)*(b+t^3)*(b*t^6+1)
        let p1 = b.prod_pos(&[t2, p.b_pos, p.a_p1, p.b_m2, at2_1, b_pt3, bt6_1])?;
        let p1_2 = b.scale_pos(2, 1, p1);
        // Piece 2: a*(a+1)*(b-2) * t^2/(a*t^2+1) -> t^2*a^2*b*(a+1)*(b-2)*(a+t)*(b+t^3)*(b*t^6+1)
        let a2 = b.mul_pos(p.a_pos, p.a_pos);
        let p2 = b.prod_pos(&[t2, a2, p.b_pos, p.a_p1, p.b_m2, a_pt, b_pt3, bt6_1])?;
        // Piece 3: (2-a)*b*(b+1) * 2*t*(b*(1-t^2)+t^3)/(b^2*(b+t^3)) -> 2*t*a*(2-a)*(b+1)*(b*(1-t)*(1+t)+t^3)*(a+t)*(a*t^2+1)*(b*t^6+1)
        let one_pt = b.add(one, t_pos);
        let om_t2 = b.mul_nn(om_t, one_pt);
        let b_omt2 = b.mul_nn(p.b_pos, om_t2);
        let b_omt2_t3 = b.add(b_omt2, t3);
        let p3 = b.prod_pos(&[
            t_pos, p.a_pos, p.two_m_a, p.b_p1, b_omt2_t3, a_pt, at2_1, bt6_1,
        ])?;
        let p3_2 = b.scale_pos(2, 1, p3);
        // Piece 4: (2-a)*b*(b+1) * t^6/(b*t^6+1) -> t^6*a*b^2*(2-a)*(b+1)*(a+t)*(a*t^2+1)*(b+t^3)
        let b2 = b.mul_pos(p.b_pos, p.b_pos);
        let p4 = b.prod_pos(&[t6, p.a_pos, b2, p.two_m_a, p.b_p1, a_pt, at2_1, b_pt3])?;

        let total = b.sum_all(&[p1_2, p2, p3_2, p4])?;
        let target = concat!(
            "(2*b*(a + 1)*(b - 2) + 2*a*(2 - a)*(b + 1))*t*(a + t)*(a*t^2 + 1)*(b + t^3)*(b*t^6 + 1) ",
            "- (6*(b - a)*(a + t)*(a*t^2 + 1)*(b + t^3)*(b*t^6 + 1) ",
            "- (a*(a + 1)*(b - 2)*(2*(a*t^2 + 1) + t^2*(a + t))*(b + t^3)*(b*t^6 + 1) ",
            "+ (2 - a)*b*(b + 1)*(2*(b*t^6 + 1) + t^6*(b + t^3))*(a + t)*(a*t^2 + 1)))*a*b"
        );
        let concl = b.poly_id(target, Some(total), &[])?;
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
            feasibility_certs: vec![feas_inv_t.clone(), feas_inv_t, feas_t2, feas_prod],
            rate_k_expr: parse(rate_k_str)?,
            rate_power_q: 1,
            k_pos_cert,
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

/// Build universal bound proof for Family A3 (`n=4, k=1, m=2`, `1 <= a < 3, 3 < b <= 14`).
/// Cleared-parameter goal:
/// `a*(a + 1)*(b - 3)*(1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) + 1/(a + 1/w)) + (3 - a)*b*(b + 1)*(1/(b + 1/x^2) + 1/(b + 1/y^2) + 1/(b + 1/z^2) + 1/(b + 1/w^2)) <= 12*(b - a)`
fn build_a3_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let mut b = L0Builder::new();
    let a_m1 = b.assume(0); // a - 1 >= 0
    let three_m_a = b.assume(1); // 3 - a > 0
    let b_m3 = b.assume(2); // b - 3 > 0
    let bmax_m_b = b.assume(3); // 14 - b >= 0
    let x_pos = b.assume(4);
    let y_pos = b.assume(5);
    let z_pos = b.assume(6);
    let w_pos = b.assume(7);
    let prod_eq = b.assume(8);

    let one = b.const_pos(1, 1);
    let two = b.const_pos(2, 1);
    let three = b.const_pos(3, 1);
    let a_pos = b.add(a_m1, one);
    let b_pos = b.add(b_m3, three);
    let a_p1 = b.add(a_pos, one);
    let b_p1 = b.add(b_pos, one);
    let b_m_a = b.add(b_m3, three_m_a);
    let b_m1 = b.add(b_m3, two);
    let three_a_m3 = b.scale_nn(3, 1, a_m1);
    let three_a_m1 = b.add(three_a_m3, two);
    let three_b_m9 = b.scale_pos(3, 1, b_m3);
    let eight = b.const_pos(8, 1);
    let three_b_m1 = b.add(three_b_m9, eight);

    let ax = b.mul_pos(a_pos, x_pos);
    let ax1 = b.add(ax, one);
    let ay = b.mul_pos(a_pos, y_pos);
    let ay1 = b.add(ay, one);
    let az = b.mul_pos(a_pos, z_pos);
    let az1 = b.add(az, one);
    let aw = b.mul_pos(a_pos, w_pos);
    let aw1 = b.add(aw, one);

    let x2 = b.mul_pos(x_pos, x_pos);
    let y2 = b.mul_pos(y_pos, y_pos);
    let z2 = b.mul_pos(z_pos, z_pos);
    let w2 = b.mul_pos(w_pos, w_pos);
    let bx2 = b.mul_pos(b_pos, x2);
    let bx2_1 = b.add(bx2, one);
    let by2 = b.mul_pos(b_pos, y2);
    let by2_1 = b.add(by2, one);
    let bz2 = b.mul_pos(b_pos, z2);
    let bz2_1 = b.add(bz2, one);
    let bw2 = b.mul_pos(b_pos, w2);
    let bw2_1 = b.add(bw2, one);

    b.guard("x", x_pos)?;
    b.guard("y", y_pos)?;
    b.guard("z", z_pos)?;
    b.guard("w", w_pos)?;
    b.guard("x^2", x2)?;
    b.guard("y^2", y2)?;
    b.guard("z^2", z2)?;
    b.guard("w^2", w2)?;
    b.guard("a*x + 1", ax1)?;
    b.guard("a*y + 1", ay1)?;
    b.guard("a*z + 1", az1)?;
    b.guard("a*w + 1", aw1)?;
    b.guard("b*x^2 + 1", bx2_1)?;
    b.guard("b*y^2 + 1", by2_1)?;
    b.guard("b*z^2 + 1", bz2_1)?;
    b.guard("b*w^2 + 1", bw2_1)?;

    // u1 = e1 - 4 >= 0, u2 = e2 - 6 >= 0, u3 = e3 - 4 >= 0
    let (u1, u2, u3) = append_n4_am_gm(&mut b, x_pos, y_pos, z_pos, w_pos, prod_eq)?;

    // U1 = E1 - 4 >= 0 via 4*(E1 - 4) = sum_{i<j}(x_i - x_j)^2 + (e1 - 4)*(e1 + 4)
    let e1_pos = b.sum_all(&[x_pos, y_pos, z_pos, w_pos])?;
    let four = b.const_pos(4, 1);
    let e1_p4 = b.add(e1_pos, four);
    let u1_e1p4 = b.mul_nn(u1, e1_p4);
    let sx = [
        b.square("x - y")?,
        b.square("x - z")?,
        b.square("x - w")?,
        b.square("y - z")?,
        b.square("y - w")?,
        b.square("z - w")?,
        u1_e1p4,
    ];
    let s_u1 = b.sum_all(&sx)?;
    let u1_big_4 = b.poly_id("4*(x^2 + y^2 + z^2 + w^2 - 4)", Some(s_u1), &[])?;
    let u1_big = b.div_pos(u1_big_4, four, "x^2 + y^2 + z^2 + w^2 - 4")?;

    // U2 = E2 - 6 >= 0 via 6*(E2 - 6) = sum_{pairs}(p_i - p_j)^2 + (e2 - 6)*(e2 + 6)
    let xy = b.mul_pos(x_pos, y_pos);
    let xz = b.mul_pos(x_pos, z_pos);
    let xw = b.mul_pos(x_pos, w_pos);
    let yz = b.mul_pos(y_pos, z_pos);
    let yw = b.mul_pos(y_pos, w_pos);
    let zw = b.mul_pos(z_pos, w_pos);
    let e2_pos = b.sum_all(&[xy, xz, xw, yz, yw, zw])?;
    let six = b.const_pos(6, 1);
    let e2_p6 = b.add(e2_pos, six);
    let u2_e2p6 = b.mul_nn(u2, e2_p6);
    let sp_pairs = [
        b.square("x*y - x*z")?,
        b.square("x*y - x*w")?,
        b.square("x*y - y*z")?,
        b.square("x*y - y*w")?,
        b.square("x*y - z*w")?,
        b.square("x*z - x*w")?,
        b.square("x*z - y*z")?,
        b.square("x*z - y*w")?,
        b.square("x*z - z*w")?,
        b.square("x*w - y*z")?,
        b.square("x*w - y*w")?,
        b.square("x*w - z*w")?,
        b.square("y*z - y*w")?,
        b.square("y*z - z*w")?,
        b.square("y*w - z*w")?,
        u2_e2p6,
    ];
    let s_u2 = b.sum_all(&sp_pairs)?;
    let u2_big_6 = b.poly_id(
        "6*(x^2*y^2 + x^2*z^2 + x^2*w^2 + y^2*z^2 + y^2*w^2 + z^2*w^2 - 6)",
        Some(s_u2),
        &[],
    )?;
    let u2_big = b.div_pos(
        u2_big_6,
        six,
        "x^2*y^2 + x^2*z^2 + x^2*w^2 + y^2*z^2 + y^2*w^2 + z^2*w^2 - 6",
    )?;

    // U3 - 2*u3 >= 0 via 4*(U3 - 2*u3) = sum_{i<j}(t_i - t_j)^2 + (e3 - 4)^2
    let st = [
        b.square("x*y*z - x*y*w")?,
        b.square("x*y*z - x*z*w")?,
        b.square("x*y*z - y*z*w")?,
        b.square("x*y*w - x*z*w")?,
        b.square("x*y*w - y*z*w")?,
        b.square("x*z*w - y*z*w")?,
        b.square("x*y*z + x*y*w + x*z*w + y*z*w - 4")?,
    ];
    let s_u3 = b.sum_all(&st)?;
    let u3_m2_4 = b.poly_id(
        "4*((x^2*y^2*z^2 + x^2*y^2*w^2 + x^2*z^2*w^2 + y^2*z^2*w^2 - 4) - 2*(x*y*z + x*y*w + x*z*w + y*z*w - 4))",
        Some(s_u3),
        &[],
    )?;
    let u3_m2 = b.div_pos(
        u3_m2_4,
        four,
        "(x^2*y^2*z^2 + x^2*y^2*w^2 + x^2*z^2*w^2 + y^2*z^2*w^2 - 4) - 2*(x*y*z + x*y*w + x*z*w + y*z*w - 4)",
    )?;
    let two_u3 = b.scale_nn(2, 1, u3);
    let u3_big_raw = b.add(u3_m2, two_u3);
    let u3_big = b.poly_id(
        "x^2*y^2*z^2 + x^2*y^2*w^2 + x^2*z^2*w^2 + y^2*z^2*w^2 - 4",
        Some(u3_big_raw),
        &[],
    )?;

    // Coefficient positivity: 2*cU3 - cu3 >= 0 on 1 <= a < 3, 3 < b <= 14
    // 27*14641*(2*b^3*(a+1)^4 - a^3*(b+1)^4) = 2*14641*b^3*(3-a)^2*(27*a^2 + 14*a + 3)
    //   + a^3*(6912*q^4 + 103680*p*q^3 + 513504*p^2*q^2 + 850096*p^3*q + 38053*p^4)
    let a2 = b.pow_pos(a_pos, 2)?;
    let a3 = b.pow_pos(a_pos, 3)?;
    let b2 = b.pow_pos(b_pos, 2)?;
    let b3 = b.pow_pos(b_pos, 3)?;
    let a2_27 = b.scale_pos(27, 1, a2);
    let a_14 = b.scale_pos(14, 1, a_pos);
    let poly_a = b.sum_all(&[a2_27, a_14, three])?;
    let tma2 = b.pow_pos(three_m_a, 2)?;
    let ta = b.prod_pos(&[b3, tma2, poly_a])?;
    let ta_s = b.scale_pos(29282, 1, ta);

    let p1 = b_m3;
    let p2 = b.pow_pos(p1, 2)?;
    let p3 = b.pow_pos(p1, 3)?;
    let p4 = b.pow_pos(p1, 4)?;
    let q1 = bmax_m_b;
    let q2 = b.pow_nn(q1, 2)?;
    let q3 = b.pow_nn(q1, 3)?;
    let q4 = b.pow_nn(q1, 4)?;
    let b0 = b.scale_nn(6912, 1, q4);
    let pq3 = b.mul_nn(p1, q3);
    let b1 = b.scale_nn(103680, 1, pq3);
    let p2q2 = b.mul_nn(p2, q2);
    let b2_t = b.scale_nn(513504, 1, p2q2);
    let p3q = b.mul_nn(p3, q1);
    let b3_t = b.scale_nn(850096, 1, p3q);
    let b4 = b.scale_pos(38053, 1, p4);
    let bern = b.sum_all(&[b0, b1, b2_t, b3_t, b4])?;
    let tb = b.mul_pos(a3, bern);

    let inner_395307 = b.add(ta_s, tb);
    let fac_ab = b.mul_pos(three_m_a, b_m3);
    let lhs_395307 = b.mul_pos(fac_ab, inner_395307);
    let c395307 = b.const_pos(395307, 1);
    let c_u3_mul = b.poly_id(
        "395307*(2*b^3*(3 - a)*(b - 3)*(a + 1)^4 - a^3*(3 - a)*(b - 3)*(b + 1)^4)",
        Some(lhs_395307),
        &[],
    )?;
    let coeff_u3 = b.div_pos(
        c_u3_mul,
        c395307,
        "2*b^3*(3 - a)*(b - 3)*(a + 1)^4 - a^3*(3 - a)*(b - 3)*(b + 1)^4",
    )?;

    // Assemble all 13 non-negative terms of full4:
    let ap1_4 = b.pow_pos(a_p1, 4)?;
    let bp1_4 = b.pow_pos(b_p1, 4)?;

    let c_big_u3 = b.prod_pos(&[b3, three_m_a, b_m3, ap1_4])?;
    let t_u3m2 = b.mul_nn(c_big_u3, u3_m2);
    let t_u3 = b.mul_nn(coeff_u3, u3);

    let c_big_u2 = b.prod_pos(&[b2, three_m_a, b_m1, ap1_4])?;
    let c_big_u2_2 = b.scale_pos(2, 1, c_big_u2);
    let t_big_u2 = b.mul_nn(c_big_u2_2, u2_big);

    let c_big_u1 = b.prod_pos(&[b_pos, three_m_a, three_b_m1, ap1_4])?;
    let t_big_u1 = b.mul_nn(c_big_u1, u1_big);

    let c_u2_pos = b.prod_pos(&[a2, b_m3, bp1_4])?;
    let c_u2_2 = b.scale_pos(2, 1, c_u2_pos);
    let c_u2 = b.mul_nn(c_u2_2, a_m1);
    let t_u2 = b.mul_nn(c_u2, u2);

    let c_u1 = b.prod_pos(&[a_pos, three_a_m1, b_m3, bp1_4])?;
    let t_u1 = b.mul_nn(c_u1, u1);

    // Mixed bilinear terms:
    // u3*U2: a^3*b^2*(3 - a)*(b + 1)
    let c_u3_bigu2 = b.prod_pos(&[a3, b2, three_m_a, b_p1])?;
    let u3_bigu2 = b.mul_nn(u3, u2_big);
    let t_u3_bigu2 = b.mul_nn(c_u3_bigu2, u3_bigu2);

    // u3*U1: 2*a^3*b*(3 - a)*(b + 1)
    let c_u3_bigu1 = b.prod_pos(&[a3, b_pos, three_m_a, b_p1])?;
    let c_u3_bigu1_2 = b.scale_pos(2, 1, c_u3_bigu1);
    let u3_bigu1 = b.mul_nn(u3, u1_big);
    let t_u3_bigu1 = b.mul_nn(c_u3_bigu1_2, u3_bigu1);

    // u2*U3: a^2*b^3*(a + 1)*(b - 3)
    let c_u2_bigu3 = b.prod_pos(&[a2, b3, a_p1, b_m3])?;
    let u2_bigu3 = b.mul_nn(u2, u3_big);
    let t_u2_bigu3 = b.mul_nn(c_u2_bigu3, u2_bigu3);

    // u2*U2: 4*a^2*b^2*(b - a)
    let c_u2_bigu2 = b.prod_pos(&[a2, b2, b_m_a])?;
    let c_u2_bigu2_4 = b.scale_pos(4, 1, c_u2_bigu2);
    let u2_bigu2 = b.mul_nn(u2, u2_big);
    let t_u2_bigu2 = b.mul_nn(c_u2_bigu2_4, u2_bigu2);

    // u2*U1: a^2*b*(7*b + 3 - a*b - 5*a) = a^2*b*((3-a)*(b-3) + 8*(3-a) + 4*(b-3))
    let m1_1 = b.mul_pos(three_m_a, b_m3);
    let m1_2 = b.scale_pos(8, 1, three_m_a);
    let m1_3 = b.scale_pos(4, 1, b_m3);
    let m1 = b.sum_all(&[m1_1, m1_2, m1_3])?;
    let c_u2_bigu1 = b.prod_pos(&[a2, b_pos, m1])?;
    let u2_bigu1 = b.mul_nn(u2, u1_big);
    let t_u2_bigu1 = b.mul_nn(c_u2_bigu1, u2_bigu1);

    // u1*U3: 2*a*b^3*(a + 1)*(b - 3)
    let c_u1_bigu3 = b.prod_pos(&[a_pos, b3, a_p1, b_m3])?;
    let c_u1_bigu3_2 = b.scale_pos(2, 1, c_u1_bigu3);
    let u1_bigu3 = b.mul_nn(u1, u3_big);
    let t_u1_bigu3 = b.mul_nn(c_u1_bigu3_2, u1_bigu3);

    // u1*U2: a*b^2*(a*b - 7*a + 5*b - 3) = a*b^2*(a*(b-3) + 5*(b-3) + 4*(3-a))
    let m2_1 = b.mul_pos(a_pos, b_m3);
    let m2_2 = b.scale_pos(5, 1, b_m3);
    let m2_3 = b.scale_pos(4, 1, three_m_a);
    let m2 = b.sum_all(&[m2_1, m2_2, m2_3])?;
    let c_u1_bigu2 = b.prod_pos(&[a_pos, b2, m2])?;
    let u1_bigu2 = b.mul_nn(u1, u2_big);
    let t_u1_bigu2 = b.mul_nn(c_u1_bigu2, u1_bigu2);

    // u1*U1: 8*a*b*(b - a)
    let c_u1_bigu1 = b.prod_pos(&[a_pos, b_pos, b_m_a])?;
    let c_u1_bigu1_8 = b.scale_pos(8, 1, c_u1_bigu1);
    let u1_bigu1 = b.mul_nn(u1, u1_big);
    let t_u1_bigu1 = b.mul_nn(c_u1_bigu1_8, u1_bigu1);

    let full_num = b.sum_all(&[
        t_u3m2, t_u3, t_big_u2, t_big_u1, t_u2, t_u1, t_u3_bigu2, t_u3_bigu1, t_u2_bigu3,
        t_u2_bigu2, t_u2_bigu1, t_u1_bigu3, t_u1_bigu2, t_u1_bigu1,
    ])?;

    // Exact ideal term for x*y*z*w - 1 = 0:
    // 4*D1 - (a+1)*sum1_num = g1_4 - 4*a^3*(xyzw - 1), D1 = D1_red + a^4*(xyzw - 1)
    // 4*D2 - (b+1)*sum2_num = g2_4 - 4*b^3*(xyzw + 1)*(xyzw - 1), D2 = D2_red + b^4*(xyzw + 1)*(xyzw - 1)
    let ideal_coeff = concat!(
        "a*(b - 3)*(-4*a^3*(b*x^2 + 1)*(b*y^2 + 1)*(b*z^2 + 1)*(b*w^2 + 1) ",
        "+ (a^2*(a - 3)*(x*y*z + x*y*w + x*z*w + y*z*w - 4) + 2*a*(a - 1)*(x*y + x*z + x*w + y*z + y*w + z*w - 6) + (3*a - 1)*(x + y + z + w - 4))*b^4*(x*y*z*w + 1)) ",
        "+ (3 - a)*b*(-4*b^3*(x*y*z*w + 1)*(a*x + 1)*(a*y + 1)*(a*z + 1)*(a*w + 1) ",
        "+ (b^2*(b - 3)*(x^2*y^2*z^2 + x^2*y^2*w^2 + x^2*z^2*w^2 + y^2*z^2*w^2 - 4) + 2*b*(b - 1)*(x^2*y^2 + x^2*z^2 + x^2*w^2 + y^2*z^2 + y^2*w^2 + z^2*w^2 - 6) + (3*b - 1)*(x^2 + y^2 + z^2 + w^2 - 4))*a^4)"
    );

    let sum1_num = "x*(a*y + 1)*(a*z + 1)*(a*w + 1) + y*(a*z + 1)*(a*w + 1)*(a*x + 1) + z*(a*w + 1)*(a*x + 1)*(a*y + 1) + w*(a*x + 1)*(a*y + 1)*(a*z + 1)";
    let sum2_num = "x^2*(b*y^2 + 1)*(b*z^2 + 1)*(b*w^2 + 1) + y^2*(b*z^2 + 1)*(b*w^2 + 1)*(b*x^2 + 1) + z^2*(b*w^2 + 1)*(b*x^2 + 1)*(b*y^2 + 1) + w^2*(b*x^2 + 1)*(b*y^2 + 1)*(b*z^2 + 1)";
    let d1_str = "(a*x + 1)*(a*y + 1)*(a*z + 1)*(a*w + 1)";
    let d2_str = "(b*x^2 + 1)*(b*y^2 + 1)*(b*z^2 + 1)*(b*w^2 + 1)";

    let concl = if let Some((eps_n, eps_d)) = loosen_eps {
        let d1_pos = b.prod_pos(&[ax1, ay1, az1, aw1])?;
        let d2_pos = b.prod_pos(&[bx2_1, by2_1, bz2_1, bw2_1])?;
        let den_prod = b.mul_pos(d1_pos, d2_pos);
        let scaled_base = b.scale_nn(eps_d, 1, full_num);
        let eps_term = b.scale_pos(eps_n, 1, den_prod);
        let total = b.add(scaled_base, eps_term);
        let target_loosen = format!(
            "(12*(b - a)*{eps_d} + {eps_n})*{d1_str}*{d2_str} - (a*(a + 1)*(b - 3)*({sum1_num})*{d2_str} + (3 - a)*b*(b + 1)*({sum2_num})*{d1_str})*{eps_d}"
        );
        let ideal_scaled = format!("{eps_d}*({ideal_coeff})");
        b.poly_id(&target_loosen, Some(total), &[(&ideal_scaled, prod_eq)])?
    } else {
        let target = format!(
            "12*(b - a)*{d1_str}*{d2_str} - (a*(a + 1)*(b - 3)*({sum1_num})*{d2_str} + (3 - a)*b*(b + 1)*({sum2_num})*{d1_str})"
        );
        b.poly_id(&target, Some(full_num), &[(ideal_coeff, prod_eq)])?
    };

    Ok(b.build(concl))
}

fn build_a3_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params = vec!["a".into(), "b".into()];
    let param_assumptions = vec![
        parse_relation("a >= 1")?,
        parse_relation("a < 3")?,
        parse_relation("b > 3")?,
        parse_relation("b <= 14")?,
    ];
    let vars = vec!["x".into(), "y".into(), "z".into(), "w".into()];
    let state_assumptions = vec![
        parse_relation("x > 0")?,
        parse_relation("y > 0")?,
        parse_relation("z > 0")?,
        parse_relation("w > 0")?,
        parse_relation("x*y*z*w = 1")?,
    ];
    let goal = parse_relation(
        "a*(a + 1)*(b - 3)*(1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) + 1/(a + 1/w)) + (3 - a)*b*(b + 1)*(1/(b + 1/x^2) + 1/(b + 1/y^2) + 1/(b + 1/z^2) + 1/(b + 1/w^2)) <= 12*(b - a)",
    )?;
    let bound_cert = build_a3_bound_cert(None)?;

    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    wm.insert("z".into(), parse("1")?);
    wm.insert("w".into(), parse("1")?);
    let eq_cert = {
        let mut b = L0Builder::new();
        let a_m1 = b.assume(0);
        let b_m3 = b.assume(2);
        let one = b.const_pos(1, 1);
        let three = b.const_pos(3, 1);
        let a_pos = b.add(a_m1, one);
        let b_pos = b.add(b_m3, three);
        let a_p1 = b.add(a_pos, one);
        let b_p1 = b.add(b_pos, one);
        b.guard("a + 1", a_p1)?;
        b.guard("b + 1", b_p1)?;
        let z = b.const_zero();
        b.build(z)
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
                cert_const_pos(1, 1),
                cert_const_zero(),
            ],
            equality_cert: eq_cert,
        },
    };

    // BoundaryLimit along (1/t, 1/t, 1/t, t^3), q = 1
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1/t")?);
    cm.insert("y".into(), parse("1/t")?);
    cm.insert("z".into(), parse("1/t")?);
    cm.insert("w".into(), parse("t^3")?);
    let feas_inv_t = {
        let mut b = L0Builder::new();
        let t_pos = b.assume(4);
        b.guard("t", t_pos)?;
        let one = b.const_pos(1, 1);
        b.build(one)
    };
    let feas_t3 = {
        let mut b = L0Builder::new();
        let t_pos = b.assume(4);
        let t3 = b.pow_pos(t_pos, 3)?;
        b.build(t3)
    };
    let feas_prod = {
        let mut b = L0Builder::new();
        let t_pos = b.assume(4);
        b.guard("t", t_pos)?;
        let z = b.const_zero();
        b.build(z)
    };
    let rate_k_str = "(3*b*(a + 1)*(b - 3) + 3*a*(3 - a)*(b + 1))/(a*b)";
    let k_pos_cert = {
        let mut b = L0Builder::new();
        let a_m1 = b.assume(0);
        let three_m_a = b.assume(1);
        let b_m3 = b.assume(2);
        let one = b.const_pos(1, 1);
        let three = b.const_pos(3, 1);
        let a_pos = b.add(a_m1, one);
        let b_pos = b.add(b_m3, three);
        let a_p1 = b.add(a_pos, one);
        let b_p1 = b.add(b_pos, one);
        let ab = b.mul_pos(a_pos, b_pos);
        b.guard("a*b", ab)?;
        let t1 = b.prod_pos(&[b_pos, a_p1, b_m3])?;
        let t1_3 = b.scale_pos(3, 1, t1);
        let t2 = b.prod_pos(&[a_pos, three_m_a, b_p1])?;
        let t2_3 = b.scale_pos(3, 1, t2);
        let num = b.add(t1_3, t2_3);
        let concl = b.poly_id("3*b*(a + 1)*(b - 3) + 3*a*(3 - a)*(b + 1)", Some(num), &[])?;
        b.build(concl)
    };
    let squeeze_cert = {
        let mut b = L0Builder::new();
        let a_m1 = b.assume(0);
        let three_m_a = b.assume(1);
        let b_m3 = b.assume(2);
        let t_pos = b.assume(4);
        let om_t = b.assume(5);
        let one = b.const_pos(1, 1);
        let three = b.const_pos(3, 1);
        let a_pos = b.add(a_m1, one);
        let b_pos = b.add(b_m3, three);
        let a_p1 = b.add(a_pos, one);
        let b_p1 = b.add(b_pos, one);
        let ab = b.mul_pos(a_pos, b_pos);

        let t2 = b.mul_pos(t_pos, t_pos);
        let t3 = b.mul_pos(t2, t_pos);
        let t6 = b.mul_pos(t3, t3);
        let a_pt = b.add(a_pos, t_pos);
        let at3 = b.mul_pos(a_pos, t3);
        let at3_1 = b.add(at3, one);
        let b_pt2 = b.add(b_pos, t2);
        let bt6 = b.mul_pos(b_pos, t6);
        let bt6_1 = b.add(bt6, one);

        b.guard("t", t_pos)?;
        b.guard("t^2", t2)?;
        b.guard("t^3", t3)?;
        b.guard("t^6", t6)?;
        b.guard("a + t", a_pt)?;
        b.guard("a*t^3 + 1", at3_1)?;
        b.guard("b + t^2", b_pt2)?;
        b.guard("b*t^6 + 1", bt6_1)?;
        b.guard("a*b", ab)?;

        let p1 = b.prod_pos(&[t2, b_pos, a_p1, b_m3, at3_1, b_pt2, bt6_1])?;
        let p1_3 = b.scale_pos(3, 1, p1);
        let a2 = b.mul_pos(a_pos, a_pos);
        let p2 = b.prod_pos(&[t3, a2, b_pos, a_p1, b_m3, a_pt, b_pt2, bt6_1])?;
        let b_omt = b.mul_nn(b_pos, om_t);
        let b_omt_t2 = b.add(b_omt, t2);
        let p3 = b.prod_pos(&[t_pos, a_pos, three_m_a, b_p1, b_omt_t2, a_pt, at3_1, bt6_1])?;
        let p3_3 = b.scale_pos(3, 1, p3);
        let b2 = b.mul_pos(b_pos, b_pos);
        let p4 = b.prod_pos(&[t6, a_pos, b2, three_m_a, b_p1, a_pt, at3_1, b_pt2])?;

        let total = b.sum_all(&[p1_3, p2, p3_3, p4])?;
        let target = concat!(
            "(3*b*(a + 1)*(b - 3) + 3*a*(3 - a)*(b + 1))*t*(a + t)*(a*t^3 + 1)*(b + t^2)*(b*t^6 + 1) ",
            "- (12*(b - a)*(a + t)*(a*t^3 + 1)*(b + t^2)*(b*t^6 + 1) ",
            "- (a*(a + 1)*(b - 3)*(3*(a*t^3 + 1) + t^3*(a + t))*(b + t^2)*(b*t^6 + 1) ",
            "+ (3 - a)*b*(b + 1)*(3*(b*t^6 + 1) + t^6*(b + t^2))*(a + t)*(a*t^3 + 1)))*a*b"
        );
        let concl = b.poly_id(target, Some(total), &[])?;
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
                feas_inv_t.clone(),
                feas_inv_t.clone(),
                feas_inv_t,
                feas_t3,
                feas_prod,
            ],
            rate_k_expr: parse(rate_k_str)?,
            rate_power_q: 1,
            k_pos_cert,
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

// ============================================================================
// FAMILY B — Multi-Contact Piecewise-Algebraic Symmetric Envelopes
// ============================================================================

/// Build Theorem B1: First-order Maxwell bitangent jump in a degree-4/degree-4 rational envelope
/// `R_{a,b}(u) = u^2 * ((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b) / (u + 1)^4`
/// on `u in [0, 1)`, global params `0 < a <= 1/3, b > 0`, split `b` vs `a^2`.
fn build_b1_r1_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: a > 0, 1: a <= 1/3, 2: b > 0, 3: b >= a^2, 4: u >= 0, 5: u < 1.
    let mut b = L0Builder::new();
    let b_ge_a2 = b.assume(3); // b - a^2 >= 0
    let u_nn = b.assume(4);
    let one = b.const_pos(1, 1);
    let u_p1 = b.add(u_nn, one);
    let u_p1_4 = b.pow_pos(u_p1, 4)?;
    b.guard("(u + 1)^4", u_p1_4)?;

    let u2 = b.square("u")?;
    let sq_ua = b.square("u - a*(u + 1)")?;
    let up1_2 = b.pow_pos(u_p1, 2)?;
    let t_ba = b.mul_nn(b_ge_a2, up1_2);
    let inner = b.add(sq_ua, t_ba);
    let base = b.mul_nn(u2, inner);

    let concl = if let Some((eps_n, eps_d)) = loosen_eps {
        let base_s = b.scale_nn(eps_d, 1, base);
        let eps_t = b.scale_pos(eps_n, 1, u_p1_4);
        let sum = b.add(base_s, eps_t);
        let target =
            format!("{eps_d}*u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b) + {eps_n}*(u + 1)^4");
        b.poly_id(&target, Some(sum), &[])?
    } else {
        b.poly_id(
            "u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b)",
            Some(base),
            &[],
        )?
    };
    Ok(b.build(concl))
}

fn build_b1_r2_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: a > 0, 1: a <= 1/3, 2: b > 0, 3: b < a^2, 4: u >= 0, 5: u < 1.
    let mut b = L0Builder::new();
    let a_pos = b.assume(0);
    let a2_m_b = b.assume(3); // a^2 - b > 0
    let u_nn = b.assume(4);
    let one = b.const_pos(1, 1);
    let u_p1 = b.add(u_nn, one);
    let u_p1_4 = b.pow_pos(u_p1, 4)?;
    b.guard("(u + 1)^4", u_p1_4)?;

    let a2 = b.mul_pos(a_pos, a_pos);
    let eight_a2_mb = b.scale_pos(8, 1, a2_m_b);
    let rad_pos_raw = b.add(a2, eight_a2_mb);
    let rad_pos = b.poly_id("9*a^2 - 8*b", Some(rad_pos_raw), &[])?;

    let ls = b.add_lift("s", "9*a^2 - 8*b", rad_pos, 2)?;
    let s_pos = b.rad_nonneg(ls);
    let s_eq = b.rad_eq(ls); // s^2 - (9*a^2 - 8*b) = 0

    // Prove s - a > 0 via NonNegSquareDiff: s^2 - a^2 = 8*(a^2 - b) > 0
    let s2_m_a2 = b.poly_id("s^2 - a^2", Some(eight_a2_mb), &[("1", s_eq)])?;
    let s_m_a = b.sq_diff(s_pos, a_pos, s2_m_a2);

    // Exact 2-term SOS:
    // 256 * (num - C*(u+1)^4) = (4*u - (3*a + s)*(u + 1))^2 * ((4*u + (s - a)*(u + 1))^2 + 4*a*(s - a)*(u + 1)^2)
    // Wait: goal denominator is 32*(u+1)^4, so cleared goal diff = 32*num - (-C_num)*(u+1)^4 = 32*(num - C*(u+1)^4)!
    // Thus 8 * cleared_goal_diff = (4*u - (3*a+s)*(u+1))^2 * ((4*u + (s-a)*(u+1))^2 + 4*a*(s-a)*(u+1)^2)!
    let sq1 = b.square("4*u - (3*a + s)*(u + 1)")?;
    let sq2 = b.square("4*u + (s - a)*(u + 1)")?;
    let up1_2 = b.pow_pos(u_p1, 2)?;
    let a_sma = b.mul_pos(a_pos, s_m_a);
    let t_pos = b.mul_pos(a_sma, up1_2);
    let t_pos_4 = b.scale_pos(4, 1, t_pos);
    let inner = b.add(sq2, t_pos_4);
    let prod256 = b.mul_nn(sq1, inner);

    // Note: expanding sq1*inner mod s_eq gives 8 * [32*num + (27*a^4 - 36*a^2*b + 8*b^2 + (9*a^3 - 8*a*b)*s)*(u+1)^4]!
    // Check ideal multiplier on s^2 - (9*a^2 - 8*b):
    // In prod256, powers of s up to s^4 appear:
    // Let's reduce s^4, s^3, s^2 using exact ideal term:
    // Actually: sq1*inner - 8*cleared_target is divisible by s^2 - (9*a^2 - 8*b)!
    // Compute exact quotient of sq1*inner - 8*cleared_target divided by (s^2 - 9*a^2 + 8*b):
    // Let W = u, U = u+1.
    // sq1 = (4W - 3aU - sU)^2 = (4W - 3aU)^2 - 2*(4W - 3aU)*U*s + U^2*s^2
    // inner = (4W - aU + sU)^2 + 4*a*(s - a)*U^2
    //       = (4W - aU)^2 - 4*a^2*U^2 + (8W + 2aU)*U*s + U^2*s^2
    // Product coeff of s^4: U^4.
    // Product coeff of s^3: U^3 * (8W + 2aU - 8W + 6aU) = 8*a*U^4!
    // Product coeff of s^2: U^2 * ((4W-3aU)^2 + (4W-aU)^2 - 4a^2U^2 - 2*(4W-3aU)*(8W+2aU))
    //                     = U^2 * (-32*W^2 + 8*a*W*U + 18*a^2*U^2)!
    // So modulo (s^2 - (9*a^2 - 8*b)):
    //   U^4 * s^4 + 8*a*U^4 * s^3 + U^2*(-32*W^2 + 8*a*W*U + 18*a^2*U^2) * s^2
    //   = (s^2 - (9*a^2 - 8*b)) * [ U^4*s^2 + 8*a*U^4*s + U^2*(-32*W^2 + 8*a*W*U + (27*a^2 - 8*b)*U^2) ] + rem(linear in s)!
    // Let's double-check that quotient:
    //   (s^2 - (9a^2-8b)) * (U^4*s^2 + 8a*U^4*s + U^2*(-32W^2 + 8aWU + (27a^2-8b)U^2)):
    //   - s^4: U^4 (exact!)
    //   - s^3: 8a*U^4 (exact!)
    //   - s^2: -(9a^2-8b)U^4 + (-32W^2 + 8aWU + (27a^2-8b)U^2)U^2 = (-32W^2 + 8aWU + 18a^2 U^2)U^2 (exact!)
    // So with ideal_terms = [("-((u+1)^4*s^2 + 8*a*(u+1)^4*s + (u+1)^2*(-32*u^2 + 8*a*u*(u+1) + (27*a^2 - 8*b)*(u+1)^2))", s_eq)],
    // we get EXACTLY 8 * cleared_target!
    let ideal_q = "-(u + 1)^2*((s^2 + 8*a*s + 27*a^2 - 8*b)*(u + 1)^2 - 32*u^2)";
    let cleared_str = "32*u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b) + (27*a^4 - 36*a^2*b + 8*b^2 + (9*a^3 - 8*a*b)*s)*(u + 1)^4";
    let target8 = format!("8*({cleared_str})");
    let step8 = b.poly_id(&target8, Some(prod256), &[(ideal_q, s_eq)])?;
    let c8 = b.const_pos(8, 1);
    let base_cleared = b.div_pos(step8, c8, cleared_str)?;

    let concl = if let Some((eps_n, eps_d)) = loosen_eps {
        // Loosened goal: R(u) >= -C_num/32 - eps_n/eps_d
        // Note: RHS = (-C_num*eps_d - 32*eps_n)/(32*eps_d)
        let b_s = b.scale_nn(eps_d, 1, base_cleared);
        let e_t = b.scale_pos(32 * eps_n, 1, u_p1_4);
        let sum = b.add(b_s, e_t);
        let target_loosen = format!(
            "{eps_d}*32*u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b) + ({eps_d}*(27*a^4 - 36*a^2*b + 8*b^2 + (9*a^3 - 8*a*b)*s) + 32*{eps_n})*(u + 1)^4"
        );
        b.poly_id(&target_loosen, Some(sum), &[])?
    } else {
        base_cleared
    };

    Ok(b.build(concl))
}

fn build_b1_piecewise() -> DynResult<PiecewiseSharpTheorem> {
    let params = vec!["a".into(), "b".into()];
    let global_param_assumptions = vec![
        parse_relation("a > 0")?,
        parse_relation("a <= 1/3")?,
        parse_relation("b > 0")?,
    ];
    let vars = vec!["u".into()];
    let state_assumptions = vec![parse_relation("u >= 0")?, parse_relation("u < 1")?];

    // Regime 1: b >= a^2, R_{a,b}(u) >= 0, attained at u = 0
    let mut wm1 = BTreeMap::new();
    wm1.insert("u".into(), parse("0")?);
    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("a <= 1/3")?,
            parse_relation("b > 0")?,
            parse_relation("b >= a^2")?,
        ],
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation("u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b)/(u + 1)^4 >= 0")?,
        bound_cert: build_b1_r1_bound(None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: wm1,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![cert_const_zero(), cert_const_pos(1, 1)],
            equality_cert: cert_const_zero(),
        },
    };

    // Regime 2: b < a^2, R_{a,b}(u) >= -(27*a^4 - 36*a^2*b + 8*b^2 + (9*a^3 - 8*a*b)*sqrt(9*a^2 - 8*b))/32
    // Attained at u* = (3*a + sqrt(9*a^2 - 8*b)) / (4 - 3*a - sqrt(9*a^2 - 8*b))
    let mut wm2 = BTreeMap::new();
    wm2.insert(
        "u".into(),
        parse("(3*a + sqrt(9*a^2 - 8*b))/(4 - 3*a - sqrt(9*a^2 - 8*b))")?,
    );

    // Helper to derive s > 0, 3*a - s > 0, 4 - 3*a - s > 0, 4 - 6*a - 2*s > 0
    let make_r2_feas = |want_lt_1: bool| -> DynResult<ProofCert> {
        let mut b = L0Builder::new();
        let a_pos = b.assume(0); // a > 0
        let one_m_3a = b.assume(1); // 1 - 3*a >= 0
        let b_pos = b.assume(2); // b > 0
        let a2_m_b = b.assume(3); // a^2 - b > 0

        let a2 = b.mul_pos(a_pos, a_pos);
        let e_a2mb = b.scale_pos(8, 1, a2_m_b);
        let rad_raw = b.add(a2, e_a2mb);
        let rad_pos = b.poly_id("9*a^2 - 8*b", Some(rad_raw), &[])?;
        let ls = b.add_lift("s", "9*a^2 - 8*b", rad_pos, 2)?;
        let s_pos = b.rad_nonneg(ls);
        let s_eq = b.rad_eq(ls);

        // 3*a - s > 0 via (3*a)^2 - s^2 = 8*b > 0
        let three_a = b.scale_pos(3, 1, a_pos);
        let eight_b = b.scale_pos(8, 1, b_pos);
        let diff_sq = b.poly_id("(3*a)^2 - s^2", Some(eight_b), &[("-1", s_eq)])?;
        let three_a_ms = b.sq_diff(three_a, s_pos, diff_sq);

        // 4 - 3*a - s = 2*(1 - 3*a) + (3*a - s) + 2 > 0
        let two = b.const_pos(2, 1);
        let two_1m3a = b.scale_nn(2, 1, one_m_3a);
        let den_raw = b.sum_all(&[two_1m3a, three_a_ms, two])?;
        let den_pos = b.poly_id("4 - 3*a - s", Some(den_raw), &[])?;
        let den_pos_4 = b.pow_pos(den_pos, 4)?;
        b.guard("4 - 3*a - s", den_pos)?;
        b.guard("(4 - 3*a - s)^4", den_pos_4)?;

        let concl = if want_lt_1 {
            // 1 - u* = (4 - 6*a - 2*s)/(4 - 3*a - s) > 0
            // 4 - 6*a - 2*s = 4*(1 - 3*a) + 2*(3*a - s) > 0!
            let four_1m3a = b.scale_nn(4, 1, one_m_3a);
            let two_3ams = b.scale_pos(2, 1, three_a_ms);
            let num_raw = b.add(four_1m3a, two_3ams);
            b.poly_id("(4 - 3*a - s) - (3*a + s)", Some(num_raw), &[])?
        } else {
            // u* >= 0: numerator 3*a + s > 0
            b.add(three_a, s_pos)
        };
        Ok(b.build(concl))
    };

    let eq_cert_r2 = {
        let mut b = L0Builder::new();
        let a_pos = b.assume(0);
        let one_m_3a = b.assume(1);
        let b_pos = b.assume(2);
        let a2_m_b = b.assume(3);

        let a2 = b.mul_pos(a_pos, a_pos);
        let e_a2mb = b.scale_pos(8, 1, a2_m_b);
        let rad_raw = b.add(a2, e_a2mb);
        let rad_pos = b.poly_id("9*a^2 - 8*b", Some(rad_raw), &[])?;
        let ls = b.add_lift("s", "9*a^2 - 8*b", rad_pos, 2)?;
        let s_pos = b.rad_nonneg(ls);
        let s_eq = b.rad_eq(ls);

        let three_a = b.scale_pos(3, 1, a_pos);
        let eight_b = b.scale_pos(8, 1, b_pos);
        let diff_sq = b.poly_id("(3*a)^2 - s^2", Some(eight_b), &[("-1", s_eq)])?;
        let three_a_ms = b.sq_diff(three_a, s_pos, diff_sq);
        let two = b.const_pos(2, 1);
        let two_1m3a = b.scale_nn(2, 1, one_m_3a);
        let den_raw = b.sum_all(&[two_1m3a, three_a_ms, two])?;
        let den_pos = b.poly_id("4 - 3*a - s", Some(den_raw), &[])?;
        let den_pos_4 = b.pow_pos(den_pos, 4)?;
        b.guard("4 - 3*a - s", den_pos)?;
        b.guard("(4 - 3*a - s)^4", den_pos_4)?;

        // When u = (3a+s)/(4-3a-s), u + 1 = 4/(4-3a-s) (denom 4-3a-s),
        // so R(u*) = (3a+s)^4/256 - 2*a*(3a+s)^3/64 + b*(3a+s)^2/16!
        // Check what `Poly::rational_from_expr` produces for R(u*) - (-C_num/32) = 0!
        // Substituting u = N/D where N = 3*a + s, D = 4 - 3*a - s (note N + D = 4!):
        //   u^2 -> N^2 / D^2
        //   (1-2a+b)*u^2 + (2b-2a)*u + b -> ((1-2a+b)*N^2 + (2b-2a)*N*D + b*D^2) / D^2
        //   (u + 1)^4 -> 4^4 / D^4 = 256 / D^4
        //   Wait: rational_from_expr does NOT cancel D^4 / D^4 automatically unless simplified — wait:
        //   num_R / den_R = (N^2 * ((1-2a+b)*N^2 + (2b-2a)*N*D + b*D^2) * D^4) / (D^4 * 256)!
        //   Notice `Poly::rational_from_expr` for `(A/B) / (C/E)` computes `(A*E, B*C)`!
        //   So for `u^2 * (...) / (u+1)^4`:
        //     `u^2` has den `D^2`; `(...)` has den `D^2`; product has den `D^4`;
        //     `(u+1)^4` has num `(N+D)^4 = 256`, den `D^4`;
        //     quotient has num = `N^2*((1-2a+b)*N^2 + (2b-2a)*N*D + b*D^2)*D^4`, den = `256*D^4`!
        //   And `RHS = -C_num / 32`:
        //     `LHS - RHS` cleared numerator = `32 * num_LHS + C_num * 256 * D^4`
        //                                   = `32 * D^4 * [ N^2*(N^2 - 2*a*N*4 + b*16) + 8*C_num ]`!
        //   Compute `N^2*(N^2 - 8*a*N + 16*b) + 8*C_num` mod `s^2 - (9*a^2 - 8*b)`:
        //     N = 3*a + s =>
        //     N^4 - 8*a*N^3 + 16*b*N^2 = (3a+s)^4 - 8a(3a+s)^3 + 16b(3a+s)^2
        //       s^4 coeff: 1
        //       s^3 coeff: 12a - 8a = 4a
        //       s^2 coeff: 54a^2 - 72a^2 + 16b = -18a^2 + 16b
        //       s^1 coeff: 108a^3 - 216a^3 + 96ab = -108a^3 + 96ab
        //       s^0 coeff: 81a^4 - 216a^4 + 144a^2b = -135a^4 + 144a^2b
        //     Divide by (s^2 - (9*a^2 - 8*b)):
        //       quotient = s^2 + 4*a*s + (-9*a^2 + 8*b)!
        //     Check product `(s^2 - 9*a^2 + 8*b) * (s^2 + 4*a*s - 9*a^2 + 8*b)`:
        //       s^4: 1
        //       s^3: 4a
        //       s^2: -18a^2 + 16b
        //       s^1: -36a^3 + 32ab (diff from -108a^3 + 96ab is -72a^3 + 64ab = -8*(9a^3 - 8ab)!)
        //       s^0: (9a^2 - 8b)^2 = 81a^4 - 144a^2b + 64b^2 (diff from -135a^4 + 144a^2b is -216a^4 + 288a^2b - 64b^2 = -8*(27a^4 - 36a^2b + 8b^2)!)
        //     EXACT!!
        //     So `N^2*(N^2 - 8*a*N + 16*b) + 8*C_num = (s^2 - 9*a^2 + 8*b) * (s^2 + 4*a*s - 9*a^2 + 8*b)`!!
        let target_eq = concat!(
            "32*(4 - 3*a - s)^5*((3*a + s)^2*((1 - 2*a + b)*(3*a + s)^2 + (2*b - 2*a)*(3*a + s)*(4 - 3*a - s) + b*(4 - 3*a - s)^2)) ",
            "+ 256*(4 - 3*a - s)^5*(27*a^4 - 36*a^2*b + 8*b^2 + (9*a^3 - 8*a*b)*s)"
        );
        let ideal_eq = "32*(4 - 3*a - s)^5*(s^2 + 4*a*s - 9*a^2 + 8*b)";
        let concl = b.poly_id(target_eq, None, &[(ideal_eq, s_eq)])?;
        b.build(concl)
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("a <= 1/3")?,
            parse_relation("b > 0")?,
            parse_relation("b < a^2")?,
        ],
        vars,
        state_assumptions,
        goal: parse_relation(
            "u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b)/(u + 1)^4 >= -(27*a^4 - 36*a^2*b + 8*b^2 + (9*a^3 - 8*a*b)*sqrt(9*a^2 - 8*b))/32",
        )?,
        bound_cert: build_b1_r2_bound(None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: wm2,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![make_r2_feas(false)?, make_r2_feas(true)?],
            equality_cert: eq_cert_r2,
        },
    };

    Ok(PiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r1, r2],
        coverage_note: "First-order Maxwell bitangent jump at b >= a^2 vs b < a^2".into(),
        split_expr: Some(parse("b")?),
        split_threshold: Some(parse("a^2")?),
    })
}

/// Build Theorem B2: Cubic-root degree-3/degree-1 envelope with cubic phase-transition curve
/// `H_{a,b}(u) = (u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a)/(u + b)`
/// on `u in [0, 1)`, global params `b > 0, a > 2*b^3`, split `a` vs `2*(b + 1)^3`.
fn build_b2_r1_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: b > 0, 1: a > 2*b^3, 2: a < 2*(b + 1)^3, 3: u >= 0, 4: u < 1.
    let mut b = L0Builder::new();
    let b_pos = b.assume(0);
    let a_m_2b3 = b.assume(1);
    let u_nn = b.assume(3);
    let b3 = b.pow_pos(b_pos, 3)?;
    let two_b3 = b.scale_pos(2, 1, b3);
    let a_pos = b.add(a_m_2b3, two_b3);
    let u_pb = b.add(u_nn, b_pos);
    b.guard("u + b", u_pb)?;

    let lr = b.add_lift("r", "a/2", a_pos, 3)?;
    let r_pos = b.rad_nonneg(lr);
    let r_eq = b.rad_eq(lr); // 2*r^3 - a = 0

    let sq = b.square("u + b - r")?;
    let two_r = b.scale_pos(2, 1, r_pos);
    let fac = b.add(u_pb, two_r);
    let prod = b.mul_nn(sq, fac);
    // (u + b - r)^2 * (u + b + 2*r) = (u + b)^3 - 3*r^2*(u + b) + 2*r^3
    // So (u + b)^3 + a - 3*r^2*(u + b) = prod - (2*r^3 - a)!
    let concl = if let Some((eps_n, eps_d)) = loosen_eps {
        let p_s = b.scale_nn(eps_d, 1, prod);
        let e_t = b.scale_pos(eps_n, 1, u_pb);
        let sum = b.add(p_s, e_t);
        let target = format!(
            "{eps_d}*(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a) - ({eps_d}*3*r^2 - {eps_n})*(u + b)"
        );
        let ideal_s = format!("-{eps_d}");
        b.poly_id(&target, Some(sum), &[(&ideal_s, r_eq)])?
    } else {
        b.poly_id(
            "(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a) - 3*r^2*(u + b)",
            Some(prod),
            &[("-1", r_eq)],
        )?
    };
    Ok(b.build(concl))
}

fn build_b2_r2_bound(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: b > 0, 1: a > 2*b^3, 2: a >= 2*(b + 1)^3, 3: u >= 0, 4: u < 1.
    let mut b = L0Builder::new();
    let b_pos = b.assume(0);
    let big_a = b.assume(2); // a - 2*(b + 1)^3 >= 0
    let u_nn = b.assume(3);
    let w_pos = b.assume(4); // 1 - u > 0
    let one = b.const_pos(1, 1);
    let two = b.const_pos(2, 1);
    let five = b.const_pos(5, 1);
    let u_pb = b.add(u_nn, b_pos);
    let one_pb = b.add(one, b_pos);
    b.guard("u + b", u_pb)?;
    b.guard("1 + b", one_pb)?;

    // ((u+b)^3 + a)*(1+b) - ((1+b)^3 + a)*(u+b) = (1-u)*(A + 3*b^2*(1-u) + b*(1-u)*(5+u) + (1-u)*(2+u))
    let b2 = b.mul_pos(b_pos, b_pos);
    let t1 = b.mul_pos(b2, w_pos);
    let t1_3 = b.scale_pos(3, 1, t1);
    let five_pu = b.add(five, u_nn);
    let t2 = b.prod_pos(&[b_pos, w_pos, five_pu])?;
    let two_pu = b.add(two, u_nn);
    let t3 = b.mul_pos(w_pos, two_pu);
    let inner = b.sum_all(&[big_a, t1_3, t2, t3])?;
    let base = b.mul_pos(w_pos, inner);

    let concl = if let Some((eps_n, eps_d)) = loosen_eps {
        let base_s = b.scale_pos(eps_d, 1, base);
        let den_p = b.mul_pos(u_pb, one_pb);
        let eps_t = b.scale_pos(eps_n, 1, den_p);
        let sum = b.add(base_s, eps_t);
        let target = format!(
            "{eps_d}*(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a)*(1 + b) - ({eps_d}*((1 + b)^3 + a) - {eps_n}*(1 + b))*(u + b)"
        );
        b.poly_id(&target, Some(sum), &[])?
    } else {
        b.poly_id(
            "(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a)*(1 + b) - ((1 + b)^3 + a)*(u + b)",
            Some(base),
            &[],
        )?
    };
    Ok(b.build(concl))
}

fn build_b2_piecewise() -> DynResult<PiecewiseSharpTheorem> {
    let params = vec!["a".into(), "b".into()];
    let global_param_assumptions = vec![parse_relation("b > 0")?, parse_relation("a > 2*b^3")?];
    let vars = vec!["u".into()];
    let state_assumptions = vec![parse_relation("u >= 0")?, parse_relation("u < 1")?];

    // Regime 1: a < 2*(b + 1)^3, attained at u = (a/2)^(1/3) - b
    let mut wm1 = BTreeMap::new();
    wm1.insert("u".into(), parse("(a/2)^(1/3) - b")?);

    let feas_r1_ge0 = {
        let mut b = L0Builder::new();
        let b_pos = b.assume(0);
        let a_m_2b3 = b.assume(1);
        let b3 = b.pow_pos(b_pos, 3)?;
        let two_b3 = b.scale_pos(2, 1, b3);
        let a_pos = b.add(a_m_2b3, two_b3);
        let lr = b.add_lift("r", "a/2", a_pos, 3)?;
        let r_pos = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr); // 2*r^3 - a = 0
        let half_diff = b.scale_pos(1, 2, a_m_2b3);
        let cube_diff = b.poly_id("r^3 - b^3", Some(half_diff), &[("1/2", r_eq)])?;
        let concl = b.sq_diff(r_pos, b_pos, cube_diff);
        b.build(concl)
    };
    let feas_r1_lt1 = {
        let mut b = L0Builder::new();
        let b_pos = b.assume(0);
        let a_m_2b3 = b.assume(1);
        let cap_m_a = b.assume(2); // 2*(b + 1)^3 - a > 0
        let one = b.const_pos(1, 1);
        let b_p1 = b.add(b_pos, one);
        let b3 = b.pow_pos(b_pos, 3)?;
        let two_b3 = b.scale_pos(2, 1, b3);
        let a_pos = b.add(a_m_2b3, two_b3);
        let lr = b.add_lift("r", "a/2", a_pos, 3)?;
        let r_pos = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr);
        let half_cap = b.scale_pos(1, 2, cap_m_a);
        let cube_diff = b.poly_id("(b + 1)^3 - r^3", Some(half_cap), &[("-1/2", r_eq)])?;
        let concl = b.sq_diff(b_p1, r_pos, cube_diff);
        b.build(concl)
    };
    let eq_cert_r1 = {
        let mut b = L0Builder::new();
        let b_pos = b.assume(0);
        let a_m_2b3 = b.assume(1);
        let b3 = b.pow_pos(b_pos, 3)?;
        let two_b3 = b.scale_pos(2, 1, b3);
        let a_pos = b.add(a_m_2b3, two_b3);
        let lr = b.add_lift("r", "a/2", a_pos, 3)?;
        let r_pos = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr);
        b.guard("r", r_pos)?;
        let concl = b.poly_id("-2*r^3 + a", None, &[("-1", r_eq)])?;
        b.build(concl)
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("b > 0")?,
            parse_relation("a > 2*b^3")?,
            parse_relation("a < 2*(b + 1)^3")?,
        ],
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation("(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a)/(u + b) >= 3*(a/2)^(2/3)")?,
        bound_cert: build_b2_r1_bound(None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: wm1,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![feas_r1_ge0, feas_r1_lt1],
            equality_cert: eq_cert_r1,
        },
    };

    // Regime 2: a >= 2*(b + 1)^3, BoundaryLimit along u = 1 - t, q = 1, rate_k_expr = a/(b*(1 + b))
    let mut cm2 = BTreeMap::new();
    cm2.insert("u".into(), parse("1 - t")?);
    let k_pos_r2 = {
        let mut b = L0Builder::new();
        let b_pos = b.assume(0);
        let a_m_2b3 = b.assume(1);
        let one = b.const_pos(1, 1);
        let one_pb = b.add(one, b_pos);
        let den = b.mul_pos(b_pos, one_pb);
        b.guard("b*(1 + b)", den)?;
        let b3 = b.pow_pos(b_pos, 3)?;
        let two_b3 = b.scale_pos(2, 1, b3);
        let a_pos = b.add(a_m_2b3, two_b3);
        b.build(a_pos)
    };
    let squeeze_r2 = {
        // Curve assumptions: 0: b > 0, 1: a > 2*b^3, 2: a >= 2*(b+1)^3, 3: t > 0, 4: t <= 1
        let mut b = L0Builder::new();
        let b_pos = b.assume(0);
        let a_m_2b3 = b.assume(1);
        let t_pos = b.assume(3);
        let om_t = b.assume(4); // 1 - t >= 0
        let one = b.const_pos(1, 1);
        let b3 = b.pow_pos(b_pos, 3)?;
        let two_b3 = b.scale_pos(2, 1, b3);
        let a_pos = b.add(a_m_2b3, two_b3);
        let one_pb = b.add(one, b_pos);
        let u_pb = b.add(om_t, b_pos); // 1 - t + b > 0
        let b_den = b.mul_pos(b_pos, one_pb);

        b.guard("1 - t + b", u_pb)?;
        b.guard("1 + b", one_pb)?;
        b.guard("b*(1 + b)", b_den)?;

        // Note: cleared diff = a*t*(1 - t + b)*(1 + b) - b*(1 + b)*(((1-t+b)^3 + a)*(1+b) - ((1+b)^3 + a)*(1-t+b))
        // Wait: (1 + b) cancels? No, rational_from_expr gives gap_den = (1 - t + b)*(1 + b), rhs_den = b*(1 + b)!
        // So cleared diff = (1 + b) * t * [ a*(1-t) + 2*b^4 + 3*b^3*(2-t) + b^2*(t^2 + 6*(1-t)) + b*(1-t)*(2-t) ]!
        let two_mt = b.add(om_t, one);
        let t2 = b.mul_pos(t_pos, t_pos);
        let b2 = b.mul_pos(b_pos, b_pos);
        let b4 = b.mul_pos(b2, b2);

        let p1 = b.mul_nn(a_pos, om_t);
        let p2 = b.scale_pos(2, 1, b4);
        let b3_2mt = b.mul_pos(b3, two_mt);
        let p3 = b.scale_pos(3, 1, b3_2mt);
        let six_omt = b.scale_nn(6, 1, om_t);
        let t2_p_6omt = b.add(t2, six_omt);
        let p4 = b.mul_pos(b2, t2_p_6omt);
        let omt_2mt = b.mul_nn(om_t, two_mt);
        let p5 = b.mul_nn(b_pos, omt_2mt);

        let inner = b.sum_all(&[p1, p2, p3, p4, p5])?;
        let t_inner = b.mul_pos(t_pos, inner);
        let total = b.mul_pos(one_pb, t_inner);
        let target = concat!(
            "a*t*(1 - t + b)*(1 + b) ",
            "- (((1 - t)^3 + 3*b*(1 - t)^2 + 3*b^2*(1 - t) + b^3 + a)*(1 + b) - ((1 + b)^3 + a)*(1 - t + b))*b*(1 + b)"
        );
        let concl = b.poly_id(target, Some(total), &[])?;
        b.build(concl)
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: vec![
            parse_relation("b > 0")?,
            parse_relation("a > 2*b^3")?,
            parse_relation("a >= 2*(b + 1)^3")?,
        ],
        vars,
        state_assumptions,
        goal: parse_relation(
            "(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a)/(u + b) >= ((1 + b)^3 + a)/(1 + b)",
        )?,
        bound_cert: build_b2_r2_bound(None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: cm2,
            t_var: "t".into(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![cert_single_assume(4), cert_single_assume(3)],
            rate_k_expr: parse("a/(b*(1 + b))")?,
            rate_power_q: 1,
            k_pos_cert: k_pos_r2,
            squeeze_cert: squeeze_r2,
        },
    };

    Ok(PiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r1, r2],
        coverage_note:
            "Cubic-root interior contact vs boundary limit at a < 2*(b + 1)^3 vs a >= 2*(b + 1)^3"
                .into(),
        split_expr: Some(parse("a")?),
        split_threshold: Some(parse("2*(b + 1)^3")?),
    })
}

// ============================================================================
// FAMILY C — Multi-Contact Two-Point Padé-Radical Stability Bounds
// ============================================================================

/// Helper: lift `c = sqrt((1 + a)/2)` and derive `c > 0`, `1 + c > 0`, `1 - c > 0`
/// from assumptions `0: a > -1` (`a + 1 > 0`), `1: a < 1` (`1 - a > 0`).
struct PadeParamSteps {
    a_p1: usize,
    one_m_a: usize,
    c_pos: usize,
    c_eq: usize, // 2*c^2 - (1 + a) = 0
    one_p_c: usize,
    one_m_c: usize,
}

fn lift_c_param(b: &mut L0Builder) -> DynResult<PadeParamSteps> {
    let a_p1 = b.assume(0); // a + 1 > 0
    let one_m_a = b.assume(1); // 1 - a > 0
    let one = b.const_pos(1, 1);

    let lc = b.add_lift("c", "(1 + a)/2", a_p1, 2)?;
    let c_pos = b.rad_nonneg(lc);
    let c_eq = b.rad_eq(lc); // 2*c^2 - (1 + a) = 0
    let one_p_c = b.add(one, c_pos);

    // 1 - c > 0 via 1^2 - c^2 = (1 - a)/2 > 0
    let half_1ma = b.scale_pos(1, 2, one_m_a);
    let sq_diff_c = b.poly_id("1^2 - c^2", Some(half_1ma), &[("-1/2", c_eq)])?;
    let one_m_c = b.sq_diff(one, c_pos, sq_diff_c);

    Ok(PadeParamSteps {
        a_p1,
        one_m_a,
        c_pos,
        c_eq,
        one_p_c,
        one_m_c,
    })
}

/// Build universal bound proof for Family C1 (`[1/1]` 3-contact Padé-radical lower bound):
/// `sqrt(x^2 + 2*a*x*y + y^2) >= c*(x + y) + 2*(1 - c)*(x - y)^2*(x + y) / ((1 + c)*(x + y)^2 + (1 - c)*(x - y)^2)`
fn build_c1_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let mut b = L0Builder::new();
    let cp = lift_c_param(&mut b)?;
    let x_pos = b.assume(2);
    let y_pos = b.assume(3);

    // Radicand x^2 + 2*a*x*y + y^2 = (x - y)^2 + 2*(1 + a)*x*y > 0
    let sq_d = b.square("x - y")?;
    let xy = b.mul_pos(x_pos, y_pos);
    let ap1_xy = b.mul_pos(cp.a_p1, xy);
    let two_ap1_xy = b.scale_pos(2, 1, ap1_xy);
    let rad_raw = b.add(sq_d, two_ap1_xy);
    let rad_pos = b.poly_id("x^2 + 2*a*x*y + y^2", Some(rad_raw), &[])?;
    let lr = b.add_lift("r", "x^2 + 2*a*x*y + y^2", rad_pos, 2)?;
    let r_pos = b.rad_nonneg(lr);
    let r_eq = b.rad_eq(lr); // r^2 - (x^2 + 2*a*x*y + y^2) = 0

    // Denominator den1 = (1 + c)*(x + y)^2 + (1 - c)*(x - y)^2 > 0
    let s_pos = b.add(x_pos, y_pos);
    let s2 = b.mul_pos(s_pos, s_pos);
    let d1_a = b.mul_pos(cp.one_p_c, s2);
    let d1_b = b.mul_nn(cp.one_m_c, sq_d);
    let den1 = b.add(d1_a, d1_b);
    b.guard("(1 + c)*(x + y)^2 + (1 - c)*(x - y)^2", den1)?;

    // LHS_nonneg = r * den1 > 0; RHS_nonneg = c*(x+y)*den1 + 2*(1-c)*(x-y)^2*(x+y) > 0
    let r_den1 = b.mul_pos(r_pos, den1);
    let cs = b.mul_pos(cp.c_pos, s_pos);
    let cs_den1 = b.mul_pos(cs, den1);
    let omc_d2 = b.mul_nn(cp.one_m_c, sq_d);
    let omc_d2_s = b.mul_nn(omc_d2, s_pos);
    let two_omc_d2_s = b.scale_nn(2, 1, omc_d2_s);
    let num1 = b.add(cs_den1, two_omc_d2_s);

    // (r*den1)^2 - num1^2 = 16*(1 - c)^3*(1 + c)*x^2*y^2*(x - y)^2 >= 0!
    // Modulo r_eq and c_eq:
    //   r^2*den1^2 - num1^2 = 16*(1-c)^3*(1+c)*x^2*y^2*(x-y)^2
    //                       + den1^2 * (r^2 - (x^2 + 2*a*x*y + y^2))
    //                       - 2*x*y*den1^2 * (2*c^2 - (1 + a))!
    // Check: x^2 + 2*a*x*y + y^2 = x^2 + 2*(2*c^2 - 1)*x*y + y^2 - 2*x*y*(2*c^2 - 1 - a)! EXACT!!
    let omc3 = b.pow_pos(cp.one_m_c, 3)?;
    let fac_c = b.mul_pos(omc3, cp.one_p_c);
    let sq_xyd = b.square("x*y*(x - y)")?;
    let p_base = b.mul_nn(fac_c, sq_xyd);
    let p_base_16 = b.scale_nn(16, 1, p_base);

    let sq_diff_step = b.poly_id(
        "(r*((1 + c)*(x + y)^2 + (1 - c)*(x - y)^2))^2 - (c*(x + y)*((1 + c)*(x + y)^2 + (1 - c)*(x - y)^2) + 2*(1 - c)*(x - y)^2*(x + y))^2",
        Some(p_base_16),
        &[
            ("((1 + c)*(x + y)^2 + (1 - c)*(x - y)^2)^2", r_eq),
            ("-2*x*y*((1 + c)*(x + y)^2 + (1 - c)*(x - y)^2)^2", cp.c_eq),
        ],
    )?;
    let base_ge = b.sq_diff(r_den1, num1, sq_diff_step);

    let concl = if let Some((eps_n, eps_d)) = loosen_eps {
        // Loosened goal: r >= R1 - eps_n/eps_d => eps_d*(r*den1 - num1) + eps_n*den1 >= 0
        let b_s = b.scale_nn(eps_d, 1, base_ge);
        let e_t = b.scale_pos(eps_n, 1, den1);
        let sum = b.add(b_s, e_t);
        let target = format!(
            "{eps_d}*r*((1 + c)*(x + y)^2 + (1 - c)*(x - y)^2) - ({eps_d}*(c*(x + y)*((1 + c)*(x + y)^2 + (1 - c)*(x - y)^2) + 2*(1 - c)*(x - y)^2*(x + y)) - {eps_n}*((1 + c)*(x + y)^2 + (1 - c)*(x - y)^2))"
        );
        b.poly_id(&target, Some(sum), &[])?
    } else {
        base_ge
    };
    Ok(b.build(concl))
}

fn build_c1_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params = vec!["a".into()];
    let param_assumptions = vec![parse_relation("a > -1")?, parse_relation("a < 1")?];
    let vars = vec!["x".into(), "y".into()];
    let state_assumptions = vec![parse_relation("x > 0")?, parse_relation("y > 0")?];
    let goal = parse_relation(
        "sqrt(x^2 + 2*a*x*y + y^2) >= sqrt((1 + a)/2)*(x + y) + 2*(1 - sqrt((1 + a)/2))*(x - y)^2*(x + y)/((1 + sqrt((1 + a)/2))*(x + y)^2 + (1 - sqrt((1 + a)/2))*(x - y)^2)",
    )?;
    let bound_cert = build_c1_bound_cert(None)?;

    // 1) Attained sharpness at (1, 1)
    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    let eq_cert = {
        let mut b = L0Builder::new();
        let cp = lift_c_param(&mut b)?;
        let rad_2ap2 = b.scale_pos(2, 1, cp.a_p1);
        let rad_pos = b.poly_id("1^2 + 2*a*1*1 + 1^2", Some(rad_2ap2), &[])?;
        let lr = b.add_lift("r", "1^2 + 2*a*1*1 + 1^2", rad_pos, 2)?;
        let r_pos = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr); // r^2 - (2 + 2*a) = 0

        let den_at_1 = b.scale_pos(4, 1, cp.one_p_c);
        b.guard("(1 + c)*(1 + 1)^2 + (1 - c)*(1 - 1)^2", den_at_1)?;

        // r = 2*c via r^2 - (2*c)^2 = (r^2 - 2 - 2*a) - 2*(2*c^2 - 1 - a) = 0, divide by r + 2*c > 0!
        let sq_eq = b.poly_id("r^2 - (2*c)^2", None, &[("1", r_eq), ("-2", cp.c_eq)])?;
        let two_c = b.scale_pos(2, 1, cp.c_pos);
        let r_p_2c = b.add(r_pos, two_c);
        let r_eq_2c = b.div_pos(sq_eq, r_p_2c, "r - 2*c")?;
        let concl = b.poly_id(
            "r*((1 + c)*(1 + 1)^2 + (1 - c)*(1 - 1)^2) - (c*(1 + 1)*((1 + c)*(1 + 1)^2 + (1 - c)*(1 - 1)^2) + 2*(1 - c)*(1 - 1)^2*(1 + 1))",
            None,
            &[("4*(1 + c)", r_eq_2c)],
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
            feasibility_certs: vec![cert_const_pos(1, 1), cert_const_pos(1, 1)],
            equality_cert: eq_cert,
        },
    };

    // 2) BoundaryLimit along (x, y) = (1, t), t -> 0+, q = 2, rate_k_expr = 16/(1 + a)
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1")?);
    cm.insert("y".into(), parse("t")?);
    let k_pos_cert = {
        let mut b = L0Builder::new();
        let a_p1 = b.assume(0);
        b.guard("1 + a", a_p1)?;
        let c16 = b.const_pos(16, 1);
        b.build(c16)
    };
    let squeeze_cert = {
        // Curve assumptions: 0: a > -1, 1: a < 1, 2: t > 0, 3: t <= 1.
        let mut b = L0Builder::new();
        let cp = lift_c_param(&mut b)?;
        let t_pos = b.assume(2);
        let om_t = b.assume(3); // 1 - t >= 0
        let one = b.const_pos(1, 1);

        let sq_omt = b.square("1 - t")?;
        let ap1_t = b.mul_pos(cp.a_p1, t_pos);
        let two_ap1_t = b.scale_pos(2, 1, ap1_t);
        let rad_raw = b.add(sq_omt, two_ap1_t);
        let rad_pos = b.poly_id("1^2 + 2*a*1*t + t^2", Some(rad_raw), &[])?;
        let lr = b.add_lift("r", "1^2 + 2*a*1*t + t^2", rad_pos, 2)?;
        let r_pos = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr);

        let s_pos = b.add(one, t_pos); // 1 + t > 0
        let s2 = b.mul_pos(s_pos, s_pos);
        let d1_a = b.mul_pos(cp.one_p_c, s2);
        let d1_b = b.mul_nn(cp.one_m_c, sq_omt);
        let den1 = b.add(d1_a, d1_b);

        b.guard("(1 + c)*(1 + t)^2 + (1 - c)*(1 - t)^2", den1)?;
        b.guard("1 + a", cp.a_p1)?;

        // Goal: r - R1 <= (16/(1+a))*t^2
        // Cleared: (1+a)*num1 + 16*t^2*den1 >= (1+a)*r*den1!
        let cs = b.mul_pos(cp.c_pos, s_pos);
        let cs_den1 = b.mul_pos(cs, den1);
        let omc_d2 = b.mul_nn(cp.one_m_c, sq_omt);
        let omc_d2_s = b.mul_nn(omc_d2, s_pos);
        let two_omc_d2_s = b.scale_nn(2, 1, omc_d2_s);
        let num1 = b.add(cs_den1, two_omc_d2_s);

        let ap1_num1 = b.mul_pos(cp.a_p1, num1);
        let t2 = b.mul_pos(t_pos, t_pos);
        let t2_den1 = b.mul_pos(t2, den1);
        let t2_den1_16 = b.scale_pos(16, 1, t2_den1);
        let lhs_nn = b.add(ap1_num1, t2_den1_16);
        let rhs_nn = b.prod_pos(&[cp.a_p1, r_pos, den1])?;

        // Prove lhs_nn^2 - rhs_nn^2 >= 0!
        // Expand: (ap1*num1 + 16*t^2*den1)^2 - ap1^2*r^2*den1^2
        //   = 256*t^4*den1^2 + 32*ap1*t^2*num1*den1 - ap1^2*(r^2*den1^2 - num1^2)
        //   = 256*t^4*den1^2 + 16*ap1*t^2 * [ 2*num1*den1 - ap1*(1-c)^3*(1+c)*(1-t)^2 ]!
        // Now check `2*num1*den1 - ap1*(1-c)^3*(1+c)*(1-t)^2`!
        // Remember:
        //   - ap1 = 2*c^2!
        //   - num1 >= c*(1+t)*den1
        //   - den1 = (1+c)*(1+t)^2 + (1-c)*(1-t)^2 > (1+t)^2!
        //   So 2*num1*den1 > 2*c*(1+t)*den1^2 > 2*c*(1+t)^5!
        //   While ap1*(1-c)^3*(1+c)*(1-t)^2 = 2*c^2*(1-c)^3*(1+c)*(1-t)^2!
        //   Compare 2*c*(1+t)^5 vs 2*c^2*(1-c)^3*(1+c)*(1-t)^2:
        //     Since c < 1, (1-c)^3*(1+c) < 1, and (1+t)^5 > (1-t)^2 (because 1+t >= 1 >= 1-t >= 0)!
        //   Wait: prove `1 - c*(1-c)^3*(1+c) > 0` cleanly:
        //     1 = c + (1 - c) > c; (1 - c)^3*(1 + c) = (1 - c)^2*(1 - c^2) < 1!
        //     Specifically: 1 - (1-c)^2 = c*(2 - c) > 0, and 1 - (1 - c^2) = c^2 > 0!
        //     So 1 - c*(1-c)^3*(1+c) = (1 - c) + c*(1 - (1-c)^2) + c*(1-c)^2*c^2 > 0!!
        //   And prove `(1+t)^5 - (1-t)^2 > 0`:
        //     (1+t)^5 = (1+t)^3*(1+t)^2 >= (1+t)^2 = (1-t)^2 + 4*t > (1-t)^2!
        //   So `2*num1*den1 - 2*c^2*(1-c)^3*(1+c)*(1-t)^2` is MANIFESTLY POSITIVE!
        let rem_num1 = two_omc_d2_s; // num1 - c*(1+t)*den1 >= 0
        let p_extra1 = b.mul_nn(rem_num1, den1);
        let p_extra1_2 = b.scale_nn(2, 1, p_extra1);

        // den1 - (1+t)^2 = c*(1+t)^2 + (1-c)*(1-t)^2 > 0
        let c_s2 = b.mul_pos(cp.c_pos, s2);
        let den1_m_s2 = b.add(c_s2, d1_b);
        let den1_p_s2 = b.add(den1, s2);
        let den1_sq_diff = b.mul_pos(den1_m_s2, den1_p_s2); // den1^2 - (1+t)^4 > 0
        let p_extra2 = b.prod_pos(&[cp.c_pos, s_pos, den1_sq_diff])?;
        let p_extra2_2 = b.scale_pos(2, 1, p_extra2);

        // 2*c*(1+t)^5 - 2*c^2*(1-c)^3*(1+c)*(1-t)^2
        // = 2*c * [ ((1+t)^5 - (1-t)^2) + (1-t)^2 * (1 - c*(1-c)^3*(1+c)) ]
        // (1+t)^5 - (1-t)^2 = 4*t + (1+t)^2 * ((1+t)^3 - 1) = 4*t + (1+t)^2 * t*(t^2 + 3*t + 3) > 0!
        let s3 = b.pow_pos(s_pos, 3)?;
        let three_t = b.scale_pos(3, 1, t_pos);
        let three_c = b.const_pos(3, 1);
        let s3_m1_raw = b.sum_all(&[t2, three_t, three_c])?;
        let s3_m1 = b.mul_pos(t_pos, s3_m1_raw);
        let s2_s3m1 = b.mul_pos(s2, s3_m1);
        let four_t = b.scale_pos(4, 1, t_pos);
        let s5_m_d2 = b.add(four_t, s2_s3m1);

        // 1 - c*(1-c)^3*(1+c) = (1-c) + c^2*(2-c) + c^3*(1-c)^2 > 0!
        let two_m_c = b.add(one, cp.one_m_c);
        let c2 = b.mul_pos(cp.c_pos, cp.c_pos);
        let c3 = b.mul_pos(c2, cp.c_pos);
        let omc2 = b.mul_pos(cp.one_m_c, cp.one_m_c);
        let u_c1 = cp.one_m_c;
        let u_c2 = b.mul_pos(c2, two_m_c);
        let u_c3 = b.mul_pos(c3, omc2);
        let one_m_cprod = b.sum_all(&[u_c1, u_c2, u_c3])?;
        let d2_cgap = b.mul_nn(sq_omt, one_m_cprod);

        let bracket_core = b.add(s5_m_d2, d2_cgap);
        let p_core = b.mul_pos(cp.c_pos, bracket_core);
        let p_core_2 = b.scale_pos(2, 1, p_core);

        let big_bracket = b.sum_all(&[p_extra1_2, p_extra2_2, p_core_2])?;
        let term_mid = b.prod_pos(&[cp.a_p1, t2, big_bracket])?;
        let term_mid_16 = b.scale_pos(16, 1, term_mid);

        let t4 = b.mul_pos(t2, t2);
        let den1_2 = b.mul_pos(den1, den1);
        let term_hi = b.mul_pos(t4, den1_2);
        let term_hi_256 = b.scale_pos(256, 1, term_hi);
        let sq_sum = b.add(term_hi_256, term_mid_16);

        // Ideal terms:
        //   -ap1^2 * den1^2 * r_eq
        //   + 2*t*ap1^2*den1^2 * c_eq   (from r^2 = (1-t)^2 + 2*(2*c^2-1)*t - 2*t*c_eq)
        //   - 16*ap1*t^2*(1-c)^3*(1+c)*(1-t)^2 * c_eq  (from ap1 = 2*c^2 - c_eq)
        let _ = (om_t, s3);
        let sq_diff_step = b.poly_id(
            "((1 + a)*(c*(1 + t)*((1 + c)*(1 + t)^2 + (1 - c)*(1 - t)^2) + 2*(1 - c)*(1 - t)^2*(1 + t)) + 16*t^2*((1 + c)*(1 + t)^2 + (1 - c)*(1 - t)^2))^2 - ((1 + a)*r*((1 + c)*(1 + t)^2 + (1 - c)*(1 - t)^2))^2",
            Some(sq_sum),
            &[
                ("-(1 + a)^2*((1 + c)*(1 + t)^2 + (1 - c)*(1 - t)^2)^2", r_eq),
                ("2*t*(1 + a)^2*((1 + c)*(1 + t)^2 + (1 - c)*(1 - t)^2)^2 + 16*(1 + a)*t^2*(1 - c)^3*(1 + c)*(1 - t)^2", cp.c_eq),
            ],
        )?;
        let concl = b.sq_diff(lhs_nn, rhs_nn, sq_diff_step);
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
            feasibility_certs: vec![cert_const_pos(1, 1), cert_single_assume(2)],
            rate_k_expr: parse("16/(1 + a)")?,
            rate_power_q: 2,
            k_pos_cert,
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

/// Build universal bound proof for Family C2 (`[2/2]` 5-contact Hermite–Padé radical lower bound):
/// `sqrt(x^2 + 2*a*x*y + y^2) >= c*(x + y) + (1 - a)*(x - y)^2*(x + y)*(c*(x + y)^2 + (1 - c)*(x - y)^2) / (2*(1 + a)*(x + y)^4 + (1 - c)*(5*c + 1)*(x - y)^2*(x + y)^2 + (1 - c)^2*(x - y)^4)`
fn build_c2_bound_cert(loosen_eps: Option<(i64, i64)>) -> DynResult<ProofCert> {
    let mut b = L0Builder::new();
    let cp = lift_c_param(&mut b)?;
    let x_pos = b.assume(2);
    let y_pos = b.assume(3);
    let one = b.const_pos(1, 1);

    let sq_d = b.square("x - y")?;
    let xy = b.mul_pos(x_pos, y_pos);
    let ap1_xy = b.mul_pos(cp.a_p1, xy);
    let two_ap1_xy = b.scale_pos(2, 1, ap1_xy);
    let rad_raw = b.add(sq_d, two_ap1_xy);
    let rad_pos = b.poly_id("x^2 + 2*a*x*y + y^2", Some(rad_raw), &[])?;
    let lr = b.add_lift("r", "x^2 + 2*a*x*y + y^2", rad_pos, 2)?;
    let r_pos = b.rad_nonneg(lr);
    let r_eq = b.rad_eq(lr);

    // Denominator den2 = 2*(1+a)*(x+y)^4 + (1-c)*(5*c+1)*(x-y)^2*(x+y)^2 + (1-c)^2*(x-y)^4 > 0
    let s_pos = b.add(x_pos, y_pos);
    let s2 = b.mul_pos(s_pos, s_pos);
    let s4 = b.mul_pos(s2, s2);
    let d2_a = b.mul_pos(cp.a_p1, s4);
    let d2_a_2 = b.scale_pos(2, 1, d2_a);
    let five_c = b.scale_pos(5, 1, cp.c_pos);
    let five_c_p1 = b.add(five_c, one);
    let omc_5cp1 = b.mul_pos(cp.one_m_c, five_c_p1);
    let d2_s2 = b.mul_nn(sq_d, s2);
    let d2_b = b.mul_nn(omc_5cp1, d2_s2);
    let omc2 = b.mul_pos(cp.one_m_c, cp.one_m_c);
    let sq_d2 = b.mul_nn(sq_d, sq_d);
    let d2_c = b.mul_nn(omc2, sq_d2);
    let den2 = b.sum_all(&[d2_a_2, d2_b, d2_c])?;
    let den2_str =
        "2*(1 + a)*(x + y)^4 + (1 - c)*(5*c + 1)*(x - y)^2*(x + y)^2 + (1 - c)^2*(x - y)^4";
    b.guard(den2_str, den2)?;

    let r_den2 = b.mul_pos(r_pos, den2);
    let cs = b.mul_pos(cp.c_pos, s_pos);
    let cs_den2 = b.mul_pos(cs, den2);
    let c_s2 = b.mul_pos(cp.c_pos, s2);
    let omc_sqd = b.mul_nn(cp.one_m_c, sq_d);
    let inner_num = b.add(c_s2, omc_sqd);
    let oma_sqd = b.mul_nn(cp.one_m_a, sq_d);
    let s_inner = b.mul_pos(s_pos, inner_num);
    let add_num = b.mul_nn(oma_sqd, s_inner);
    let num2 = b.add(cs_den2, add_num);
    let num2_str = "c*(x + y)*(2*(1 + a)*(x + y)^4 + (1 - c)*(5*c + 1)*(x - y)^2*(x + y)^2 + (1 - c)^2*(x - y)^4) + (1 - a)*(x - y)^2*(x + y)*(c*(x + y)^2 + (1 - c)*(x - y)^2)";

    // Core identity (modulo c_eq: 2*c^2 - (1 + a) = 0 and r_eq: r^2 - (x^2 + 2*a*x*y + y^2) = 0):
    // Note: den2 = den2_c - 2*(x+y)^4 * c_eq  (where den2_c has 4*c^2 instead of 2*(1+a)),
    // and (1 - a) = 2*(1 - c^2) + c_eq!
    // Wait: let's express `(r*den2)^2 - num2^2` directly using `r_eq` and `c_eq`!
    // Let D = den2, D_c = den2 + 2*s^4*c_eq, N = num2, N_c = num2 + c_eq*H_N where:
    //   num2 = c*s*D + (1 - a)*d^2*s*(c*s^2 + (1-c)*d^2)
    //   N_c  = c*s*D_c + 2*(1 - c^2)*d^2*s*(c*s^2 + (1-c)*d^2)
    //   So N - N_c = c_eq * [ -2*c*s^5 + d^2*s*(c*s^2 + (1-c)*d^2) ] =: c_eq * delta_N!
    //   And D - D_c = -2*s^4 * c_eq =: c_eq * delta_D!
    //   And r^2 = r_c^2 + r_eq - 2*x*y*c_eq!
    //   Therefore:
    //     r^2*D^2 - N^2 = (r_c^2*D_c^2 - N_c^2)
    //                   + D^2 * r_eq
    //                   + c_eq * [ -2*x*y*D^2 + r_c^2 * delta_D * (D + D_c) - delta_N * (N + N_c) ]!!
    //   OH!! HOW CLEAN IS THAT FORMULA!!
    //   Check: r^2*D^2 - r_c^2*D_c^2 = (r^2 - r_c^2)*D^2 + r_c^2*(D^2 - D_c^2)
    //                                = D^2*r_eq - 2*x*y*D^2*c_eq + r_c^2*(D - D_c)*(D + D_c)!
    //   And -(N^2 - N_c^2) = -(N - N_c)*(N + N_c)!
    //   EXACT!!
    let omc5 = b.pow_pos(cp.one_m_c, 5)?;
    let fac_c = b.mul_pos(omc5, cp.one_p_c);
    let sq_core = b.square("x*y*(x - y)^3")?;
    let p_base = b.mul_nn(fac_c, sq_core);
    let p_base_16 = b.scale_nn(16, 1, p_base);

    let den2_c_str =
        "4*c^2*(x + y)^4 + (1 - c)*(5*c + 1)*(x - y)^2*(x + y)^2 + (1 - c)^2*(x - y)^4";
    let num2_c_str = format!(
        "c*(x + y)*({den2_c_str}) + 2*(1 - c^2)*(x - y)^2*(x + y)*(c*(x + y)^2 + (1 - c)*(x - y)^2)"
    );
    let rc2_str = "(x^2 + 2*(2*c^2 - 1)*x*y + y^2)";
    let delta_n_str = "(-2*c*(x + y)^5 + (x - y)^2*(x + y)*(c*(x + y)^2 + (1 - c)*(x - y)^2))";
    let c_eq_coeff = format!(
        "-2*x*y*({den2_str})^2 + {rc2_str}*(-2*(x + y)^4)*(({den2_str}) + ({den2_c_str})) - {delta_n_str}*(({num2_str}) + ({num2_c_str}))"
    );
    let r_eq_coeff = format!("({den2_str})^2");
    let sq_target = format!("(r*({den2_str}))^2 - ({num2_str})^2");

    let sq_diff_step = b.poly_id(
        &sq_target,
        Some(p_base_16),
        &[(&r_eq_coeff, r_eq), (&c_eq_coeff, cp.c_eq)],
    )?;
    let base_ge = b.sq_diff(r_den2, num2, sq_diff_step);

    let concl = if let Some((eps_n, eps_d)) = loosen_eps {
        let b_s = b.scale_nn(eps_d, 1, base_ge);
        let e_t = b.scale_pos(eps_n, 1, den2);
        let sum = b.add(b_s, e_t);
        let target =
            format!("{eps_d}*r*({den2_str}) - ({eps_d}*({num2_str}) - {eps_n}*({den2_str}))");
        b.poly_id(&target, Some(sum), &[])?
    } else {
        base_ge
    };
    Ok(b.build(concl))
}

fn build_c2_theorems() -> DynResult<(SharpParametricTheorem, SharpParametricTheorem)> {
    let params = vec!["a".into()];
    let param_assumptions = vec![parse_relation("a > -1")?, parse_relation("a < 1")?];
    let vars = vec!["x".into(), "y".into()];
    let state_assumptions = vec![parse_relation("x > 0")?, parse_relation("y > 0")?];
    let goal = parse_relation(
        "sqrt(x^2 + 2*a*x*y + y^2) >= sqrt((1 + a)/2)*(x + y) + (1 - a)*(x - y)^2*(x + y)*(sqrt((1 + a)/2)*(x + y)^2 + (1 - sqrt((1 + a)/2))*(x - y)^2)/(2*(1 + a)*(x + y)^4 + (1 - sqrt((1 + a)/2))*(5*sqrt((1 + a)/2) + 1)*(x - y)^2*(x + y)^2 + (1 - sqrt((1 + a)/2))^2*(x - y)^4)",
    )?;
    let bound_cert = build_c2_bound_cert(None)?;

    // 1) Attained sharpness at (1, 1)
    let mut wm = BTreeMap::new();
    wm.insert("x".into(), parse("1")?);
    wm.insert("y".into(), parse("1")?);
    let eq_cert = {
        let mut b = L0Builder::new();
        let cp = lift_c_param(&mut b)?;
        let rad_2ap2 = b.scale_pos(2, 1, cp.a_p1);
        let rad_pos = b.poly_id("1^2 + 2*a*1*1 + 1^2", Some(rad_2ap2), &[])?;
        let lr = b.add_lift("r", "1^2 + 2*a*1*1 + 1^2", rad_pos, 2)?;
        let r_pos = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr);

        let den_at_1 = b.scale_pos(32, 1, cp.a_p1);
        let den_at_1_str =
            "2*(1 + a)*(1 + 1)^4 + (1 - c)*(5*c + 1)*(1 - 1)^2*(1 + 1)^2 + (1 - c)^2*(1 - 1)^4";
        b.guard(den_at_1_str, den_at_1)?;

        let sq_eq = b.poly_id("r^2 - (2*c)^2", None, &[("1", r_eq), ("-2", cp.c_eq)])?;
        let two_c = b.scale_pos(2, 1, cp.c_pos);
        let r_p_2c = b.add(r_pos, two_c);
        let r_eq_2c = b.div_pos(sq_eq, r_p_2c, "r - 2*c")?;
        let target_eq = format!(
            "r*({den_at_1_str}) - (c*(1 + 1)*({den_at_1_str}) + (1 - a)*(1 - 1)^2*(1 + 1)*(c*(1 + 1)^2 + (1 - c)*(1 - 1)^2))"
        );
        let concl = b.poly_id(&target_eq, None, &[("32*(1 + a)", r_eq_2c)])?;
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

    // 2) BoundaryLimit along (1, t), t -> 0+, q = 2, rate_k_expr = 4/(1 + a)^3
    let mut cm = BTreeMap::new();
    cm.insert("x".into(), parse("1")?);
    cm.insert("y".into(), parse("t")?);
    let k_pos_cert = {
        let mut b = L0Builder::new();
        let a_p1 = b.assume(0);
        let ap1_3 = b.pow_pos(a_p1, 3)?;
        b.guard("(1 + a)^3", ap1_3)?;
        let c4 = b.const_pos(4, 1);
        b.build(c4)
    };
    let squeeze_cert = {
        // Curve assumptions: 0: a > -1, 1: a < 1, 2: t > 0, 3: t <= 1.
        let mut b = L0Builder::new();
        let cp = lift_c_param(&mut b)?;
        let t_pos = b.assume(2);
        let om_t = b.assume(3);
        let one = b.const_pos(1, 1);

        let sq_omt = b.square("1 - t")?;
        let ap1_t = b.mul_pos(cp.a_p1, t_pos);
        let two_ap1_t = b.scale_pos(2, 1, ap1_t);
        let rad_raw = b.add(sq_omt, two_ap1_t);
        let rad_pos = b.poly_id("1^2 + 2*a*1*t + t^2", Some(rad_raw), &[])?;
        let lr = b.add_lift("r", "1^2 + 2*a*1*t + t^2", rad_pos, 2)?;
        let r_pos = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr);

        let s_pos = b.add(one, t_pos);
        let s2 = b.mul_pos(s_pos, s_pos);
        let s4 = b.mul_pos(s2, s2);
        let ap1_s4 = b.mul_pos(cp.a_p1, s4);
        let d2_a = b.scale_pos(2, 1, ap1_s4);
        let five_c = b.scale_pos(5, 1, cp.c_pos);
        let five_c_p1 = b.add(five_c, one);
        let omc_5cp1 = b.mul_pos(cp.one_m_c, five_c_p1);
        let omt_s2 = b.mul_nn(sq_omt, s2);
        let d2_b = b.mul_nn(omc_5cp1, omt_s2);
        let omc2 = b.mul_pos(cp.one_m_c, cp.one_m_c);
        let sq_omt2 = b.mul_nn(sq_omt, sq_omt);
        let d2_c = b.mul_nn(omc2, sq_omt2);
        let den2 = b.sum_all(&[d2_a, d2_b, d2_c])?;
        let ap1_3 = b.pow_pos(cp.a_p1, 3)?;

        let den2_str =
            "2*(1 + a)*(1 + t)^4 + (1 - c)*(5*c + 1)*(1 - t)^2*(1 + t)^2 + (1 - c)^2*(1 - t)^4";
        b.guard(den2_str, den2)?;
        b.guard("(1 + a)^3", ap1_3)?;

        // LHS_nn = (1+a)^3*num2 + 4*t^2*den2, RHS_nn = (1+a)^3*r*den2.
        let cs = b.mul_pos(cp.c_pos, s_pos);
        let cs_den2 = b.mul_pos(cs, den2);
        let c_s2 = b.mul_pos(cp.c_pos, s2);
        let omc_omt = b.mul_nn(cp.one_m_c, sq_omt);
        let inner_num = b.add(c_s2, omc_omt);
        let oma_omt = b.mul_nn(cp.one_m_a, sq_omt);
        let s_inner = b.mul_pos(s_pos, inner_num);
        let add_num = b.mul_nn(oma_omt, s_inner);
        let num2 = b.add(cs_den2, add_num);
        let num2_str = format!(
            "c*(1 + t)*({den2_str}) + (1 - a)*(1 - t)^2*(1 + t)*(c*(1 + t)^2 + (1 - c)*(1 - t)^2)"
        );

        let t2 = b.mul_pos(t_pos, t_pos);
        let t4 = b.mul_pos(t2, t2);
        let ap1_3_num2 = b.mul_pos(ap1_3, num2);
        let t2_den2 = b.mul_pos(t2, den2);
        let t2_den2_4 = b.scale_pos(4, 1, t2_den2);
        let lhs_nn = b.add(ap1_3_num2, t2_den2_4);
        let rhs_nn = b.prod_pos(&[ap1_3, r_pos, den2])?;

        // Prove lhs_nn^2 - rhs_nn^2 >= 0:
        //   = 16*t^4*den2^2 + 8*ap1^3*t^2*num2*den2 - ap1^6*(r^2*den2^2 - num2^2)
        //   Notice r^2*den2^2 - num2^2 = 16*(1-c)^5*(1+c)*t^2*(1-t)^6 (mod r_eq, c_eq)!
        //   And ap1^3 = 8*c^6 (mod c_eq)!
        //   So 8*ap1^3*t^2*num2*den2 - ap1^6*16*(1-c)^5*(1+c)*t^2*(1-t)^6
        //     = 8*ap1^3*t^2 * [ num2*den2 - 2*ap1^3*(1-c)^5*(1+c)*(1-t)^6 ]!
        //   Check num2*den2 vs 16*c^6*(1-c)^5*(1+c)*(1-t)^6:
        //     num2 >= c*(1+t)*den2
        //     den2 >= 2*(1+a)*(1+t)^4 = 4*c^2*(1+t)^4 (mod c_eq)!
        //     So num2*den2 >= c*(1+t) * (4*c^2*(1+t)^4)^2 = 16*c^5*(1+t)^9!
        //     Compare 16*c^5*(1+t)^9 vs 16*c^6*(1-c)^5*(1+c)*(1-t)^6:
        //       = 16*c^5 * [ ((1+t)^9 - (1-t)^6) + (1-t)^6 * (1 - c*(1-c)^5*(1+c)) ] > 0!!
        //   Check (1+t)^9 - (1-t)^6 >= 0 for 0 < t <= 1:
        //     (1+t)^9 = (1+t)^3 * (1+t)^6 >= (1+t)^6 >= (1-t)^6!
        //     Specifically: (1+t)^6 - (1-t)^6 = ((1+t)^2 - (1-t)^2)*((1+t)^4 + (1+t)^2*(1-t)^2 + (1-t)^4)
        //                                     = 4*t*((1+t)^4 + (1+t)^2*(1-t)^2 + (1-t)^4) > 0!
        //     And (1+t)^9 - (1+t)^6 = (1+t)^6 * t*(t^2 + 3*t + 3) > 0!
        //   Check 1 - c*(1-c)^5*(1+c) > 0:
        //     1 - c*(1-c)^5*(1+c) = (1-c) + c*(1 - (1-c)^4) + c*(1-c)^4*c^2 > 0!
        //     where 1 - (1-c)^4 = c*(2 - c)*(1 + (1 - c)^2) > 0!
        let p_extra1 = b.mul_nn(add_num, den2);
        let den2_m_d2a = b.add(d2_b, d2_c); // den2 - 2*(1+a)*(1+t)^4 >= 0
        let den2_p_d2a = b.add(den2, d2_a);
        let den2_sq_diff = b.mul_nn(den2_m_d2a, den2_p_d2a); // den2^2 - (2*(1+a)*(1+t)^4)^2 >= 0
        let p_extra2 = b.mul_nn(cs, den2_sq_diff);

        // Now compare c*(1+t)*(2*(1+a)*(1+t)^4)^2 = 4*c*(1+a)^2*(1+t)^9 = 16*c^5*(1+t)^9 (mod c_eq)!
        let s6 = b.mul_pos(s4, s2);
        let sq_omt3 = b.mul_nn(sq_omt2, sq_omt); // (1-t)^6 >= 0
        let s2_omt2 = b.mul_nn(s2, sq_omt);
        let sum_6 = b.sum_all(&[s4, s2_omt2, sq_omt2])?;
        let t_sum6 = b.mul_pos(t_pos, sum_6);
        let s6_m_d6 = b.scale_pos(4, 1, t_sum6);
        let three_t = b.scale_pos(3, 1, t_pos);
        let three_c = b.const_pos(3, 1);
        let s3_poly = b.sum_all(&[t2, three_t, three_c])?;
        let s3_m1 = b.mul_pos(t_pos, s3_poly);
        let s9_m_s6 = b.mul_pos(s6, s3_m1);
        let s9_m_d6 = b.add(s9_m_s6, s6_m_d6);

        let two_m_c = b.add(one, cp.one_m_c);
        let one_p_omc2 = b.add(one, omc2);
        let one_m_omc4 = b.prod_pos(&[cp.c_pos, two_m_c, one_p_omc2])?;
        let c2 = b.mul_pos(cp.c_pos, cp.c_pos);
        let c3 = b.mul_pos(c2, cp.c_pos);
        let omc4 = b.mul_pos(omc2, omc2);
        let c_term1 = b.mul_pos(cp.c_pos, one_m_omc4);
        let c_term2 = b.mul_pos(c3, omc4);
        let one_m_cprod = b.sum_all(&[cp.one_m_c, c_term1, c_term2])?;
        let d6_cgap = b.mul_nn(sq_omt3, one_m_cprod);

        let c5 = b.mul_pos(c3, c2);
        let s9_plus_gap = b.add(s9_m_d6, d6_cgap);
        let c5_gap = b.mul_pos(c5, s9_plus_gap);
        let p_core = b.scale_pos(16, 1, c5_gap);

        let big_bracket = b.sum_all(&[p_extra1, p_extra2, p_core])?;
        let mid_raw = b.prod_pos(&[ap1_3, t2, big_bracket])?;
        let term_mid = b.scale_pos(8, 1, mid_raw);
        let den2_2 = b.mul_pos(den2, den2);
        let t4_den2_2 = b.mul_pos(t4, den2_2);
        let term_hi = b.scale_pos(16, 1, t4_den2_2);
        let sq_sum = b.add(term_hi, term_mid);

        // Ideal terms:
        //   From -(1+a)^6 * (r^2*den2^2 - num2^2) = -(1+a)^6 * (16*(1-c)^5*(1+c)*t^2*(1-t)^6 + den2^2*r_eq + c_eq_coeff_1t*c_eq)
        //   PLUS converting 4*c*(1+a)^2*(1+t)^9 -> 16*c^5*(1+t)^9:
        //     4*c*(1+a)^2 - 16*c^5 = 4*c*((1+a)^2 - 4*c^4) = -4*c*((1+a) + 2*c^2)*c_eq!
        //   PLUS converting -2*(1+a)^3*(1-c)^5*(1+c)*(1-t)^6 -> -16*c^6*(1-c)^5*(1+c)*(1-t)^6:
        //     -2*((1+a)^3 - 8*c^6) = +2*((1+a)^2 + 2*(1+a)*c^2 + 4*c^4)*c_eq!
        let _ = om_t;
        let den2_c_str =
            "4*c^2*(1 + t)^4 + (1 - c)*(5*c + 1)*(1 - t)^2*(1 + t)^2 + (1 - c)^2*(1 - t)^4";
        let num2_c_str = format!(
            "c*(1 + t)*({den2_c_str}) + 2*(1 - c^2)*(1 - t)^2*(1 + t)*(c*(1 + t)^2 + (1 - c)*(1 - t)^2)"
        );
        let rc2_str = "(1 + 2*(2*c^2 - 1)*t + t^2)";
        let delta_n_str = "(-2*c*(1 + t)^5 + (1 - t)^2*(1 + t)*(c*(1 + t)^2 + (1 - c)*(1 - t)^2))";
        let inner_c_coeff = format!(
            "-2*t*({den2_str})^2 + {rc2_str}*(-2*(1 + t)^4)*(({den2_str}) + ({den2_c_str})) - {delta_n_str}*(({num2_str}) + ({num2_c_str}))"
        );
        let full_c_coeff = format!(
            "-(1 + a)^6*({inner_c_coeff}) + 8*(1 + a)^3*t^2*(-4*c*((1 + a) + 2*c^2)*(1 + t)^9 + 2*((1 + a)^2 + 2*(1 + a)*c^2 + 4*c^4)*(1 - c)^5*(1 + c)*(1 - t)^6)"
        );
        let full_r_coeff = format!("-(1 + a)^6*({den2_str})^2");
        let sq_target = format!(
            "((1 + a)^3*({num2_str}) + 4*t^2*({den2_str}))^2 - ((1 + a)^3*r*({den2_str}))^2"
        );

        let sq_diff_step = b.poly_id(
            &sq_target,
            Some(sq_sum),
            &[(&full_r_coeff, r_eq), (&full_c_coeff, cp.c_eq)],
        )?;
        let concl = b.sq_diff(lhs_nn, rhs_nn, sq_diff_step);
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
            feasibility_certs: vec![cert_const_pos(1, 1), cert_single_assume(2)],
            rate_k_expr: parse("4/(1 + a)^3")?,
            rate_power_q: 2,
            k_pos_cert,
            squeeze_cert,
        },
    };

    Ok((thm_attained, thm_boundary))
}

// ============================================================================
// Mutation Testing Suite (+- 1/1000 Sharpness & Counterexample Verification)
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

struct CertifiedBundle<'a> {
    a1_att: &'a SharpParametricTheorem,
    a1_bdry: &'a SharpParametricTheorem,
    a2_att: &'a SharpParametricTheorem,
    a2_bdry: &'a SharpParametricTheorem,
    a3_att: &'a SharpParametricTheorem,
    a3_bdry: &'a SharpParametricTheorem,
    b1: &'a PiecewiseSharpTheorem,
    b2: &'a PiecewiseSharpTheorem,
    c1_att: &'a SharpParametricTheorem,
    c1_bdry: &'a SharpParametricTheorem,
    c2_att: &'a SharpParametricTheorem,
    c2_bdry: &'a SharpParametricTheorem,
}

fn run_all_mutations(bundle: &CertifiedBundle<'_>) -> DynResult<Vec<MutationReport>> {
    let CertifiedBundle {
        a1_att,
        a1_bdry,
        a2_att,
        a2_bdry,
        a3_att,
        a3_bdry,
        b1,
        b2,
        c1_att,
        c1_bdry,
        c2_att,
        c2_bdry,
    } = *bundle;
    let mut reports = Vec::new();

    // A1 Attained & BoundaryLimit (+1/1000 loosen, -1/1000 tighten)
    let a1_loose_goal = parse_relation(
        "1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) + ((2 - a)*b*(b + 1)/((b - 2)*a*(a + 1)))*(1/(b + 1/x^2) + 1/(b + 1/y^2) + 1/(b + 1/z^2)) <= 6*(b - a)/(a*(a + 1)*(b - 2)) + 1/1000",
    )?;
    let a1_loose_cert = build_a1_bound_cert(Some((1, 1000)))?;
    let a1_tight_goal = parse_relation(
        "1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) + ((2 - a)*b*(b + 1)/((b - 2)*a*(a + 1)))*(1/(b + 1/x^2) + 1/(b + 1/y^2) + 1/(b + 1/z^2)) <= 6*(b - a)/(a*(a + 1)*(b - 2)) - 1/1000",
    )?;
    let (lr, le) =
        check_loosen_rejected(a1_att, a1_loose_goal.clone(), a1_loose_cert.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        a1_att,
        a1_tight_goal,
        &[
            ("a", rat(1, 1)),
            ("b", rat(3, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
        ],
    )?;
    reports.push(MutationReport {
        name: "A1 (Attained, RHS +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // A1 lambda* - 1/1000 threshold mutation (proved FALSE at boundary (10000, 10000, 1/10^8)!)
    let a1_tight_lam_goal = parse_relation(
        "1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) + ((2 - a)*b*(b + 1)/((b - 2)*a*(a + 1)) - 1/1000)*(1/(b + 1/x^2) + 1/(b + 1/y^2) + 1/(b + 1/z^2)) <= 3/(a + 1) + 3*((2 - a)*b*(b + 1)/((b - 2)*a*(a + 1)) - 1/1000)/(b + 1)",
    )?;
    let (lr_b, le_b) = check_loosen_rejected(a1_bdry, a1_loose_goal, a1_loose_cert, true)?;
    let (tr_b, cex_b) = check_tighten_rejected_and_disproved(
        a1_bdry,
        a1_tight_lam_goal,
        &[
            ("a", rat(1, 1)),
            ("b", rat(3, 1)),
            ("x", rat(100_000, 1)),
            ("y", rat(100_000, 1)),
            ("z", rat(1, 10_000_000_000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "A1 (BoundaryLimit & lambda*-1/1000)",
        loosen_rejected: lr_b,
        loosen_error: le_b,
        tighten_rejected: tr_b,
        tighten_counterexample_verified: cex_b,
    });

    // A2 Attained & BoundaryLimit
    let a2_loose_goal = parse_relation(
        "a*(a + 1)*(b - 2)*(1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z)) + (2 - a)*b*(b + 1)*(1/(b + 1/x^3) + 1/(b + 1/y^3) + 1/(b + 1/z^3)) <= 6*(b - a) + 1/1000",
    )?;
    let a2_loose_cert = build_a2_bound_cert(Some((1, 1000)))?;
    let a2_tight_goal = parse_relation(
        "a*(a + 1)*(b - 2)*(1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z)) + (2 - a)*b*(b + 1)*(1/(b + 1/x^3) + 1/(b + 1/y^3) + 1/(b + 1/z^3)) <= 6*(b - a) - 1/1000",
    )?;
    let (lr, le) =
        check_loosen_rejected(a2_att, a2_loose_goal.clone(), a2_loose_cert.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        a2_att,
        a2_tight_goal.clone(),
        &[
            ("a", rat(1, 1)),
            ("b", rat(3, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
        ],
    )?;
    reports.push(MutationReport {
        name: "A2 (Attained, RHS +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let (lr_b, le_b) = check_loosen_rejected(a2_bdry, a2_loose_goal, a2_loose_cert, true)?;
    let (tr_b, cex_b) = check_tighten_rejected_and_disproved(
        a2_bdry,
        a2_tight_goal,
        &[
            ("a", rat(1, 1)),
            ("b", rat(3, 1)),
            ("x", rat(10_000, 1)),
            ("y", rat(10_000, 1)),
            ("z", rat(1, 100_000_000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "A2 (BoundaryLimit, RHS +-1/1000)",
        loosen_rejected: lr_b,
        loosen_error: le_b,
        tighten_rejected: tr_b,
        tighten_counterexample_verified: cex_b,
    });

    // A3 Attained & BoundaryLimit
    let a3_loose_goal = parse_relation(
        "a*(a + 1)*(b - 3)*(1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) + 1/(a + 1/w)) + (3 - a)*b*(b + 1)*(1/(b + 1/x^2) + 1/(b + 1/y^2) + 1/(b + 1/z^2) + 1/(b + 1/w^2)) <= 12*(b - a) + 1/1000",
    )?;
    let a3_loose_cert = build_a3_bound_cert(Some((1, 1000)))?;
    let a3_tight_goal = parse_relation(
        "a*(a + 1)*(b - 3)*(1/(a + 1/x) + 1/(a + 1/y) + 1/(a + 1/z) + 1/(a + 1/w)) + (3 - a)*b*(b + 1)*(1/(b + 1/x^2) + 1/(b + 1/y^2) + 1/(b + 1/z^2) + 1/(b + 1/w^2)) <= 12*(b - a) - 1/1000",
    )?;
    let (lr, le) =
        check_loosen_rejected(a3_att, a3_loose_goal.clone(), a3_loose_cert.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        a3_att,
        a3_tight_goal.clone(),
        &[
            ("a", rat(2, 1)),
            ("b", rat(4, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1)),
        ],
    )?;
    reports.push(MutationReport {
        name: "A3 (Attained, RHS +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let (lr_b, le_b) = check_loosen_rejected(a3_bdry, a3_loose_goal, a3_loose_cert, true)?;
    let (tr_b, cex_b) = check_tighten_rejected_and_disproved(
        a3_bdry,
        a3_tight_goal,
        &[
            ("a", rat(2, 1)),
            ("b", rat(4, 1)),
            ("x", rat(10_000, 1)),
            ("y", rat(10_000, 1)),
            ("z", rat(10_000, 1)),
            ("w", rat(1, 1_000_000_000_000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "A3 (BoundaryLimit, RHS +-1/1000)",
        loosen_rejected: lr_b,
        loosen_error: le_b,
        tighten_rejected: tr_b,
        tighten_counterexample_verified: cex_b,
    });

    // B1 Regime 1 & Regime 2
    let b1_r1_loose =
        parse_relation("u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b)/(u + 1)^4 >= -1/1000")?;
    let b1_r1_tight =
        parse_relation("u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b)/(u + 1)^4 >= 1/1000")?;
    let (lr, le) = check_loosen_rejected(
        &b1.regimes[0],
        b1_r1_loose,
        build_b1_r1_bound(Some((1, 1000)))?,
        false,
    )?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b1.regimes[0],
        b1_r1_tight,
        &[("a", rat(1, 4)), ("b", rat(1, 8)), ("u", rat(0, 1))],
    )?;
    reports.push(MutationReport {
        name: "B1 Regime 1 (b >= a^2, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let b1_r2_loose = parse_relation(
        "u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b)/(u + 1)^4 >= -(27*a^4 - 36*a^2*b + 8*b^2 + (9*a^3 - 8*a*b)*sqrt(9*a^2 - 8*b))/32 - 1/1000",
    )?;
    let b1_r2_tight = parse_relation(
        "u^2*((1 - 2*a + b)*u^2 + (2*b - 2*a)*u + b)/(u + 1)^4 >= -(27*a^4 - 36*a^2*b + 8*b^2 + (9*a^3 - 8*a*b)*sqrt(9*a^2 - 8*b))/32 + 1/1000",
    )?;
    let (lr, le) = check_loosen_rejected(
        &b1.regimes[1],
        b1_r2_loose,
        build_b1_r2_bound(Some((1, 1000)))?,
        false,
    )?;
    // At a = 1/3, b = 1/18: 9*a^2 - 8*b = 1 - 4/9 = 5/9, sqrt(5/9) ≈ 0.745356, w* = (1 + sqrt(5)/3)/4 ≈ 0.43634, u* = w*/(1-w*) ≈ 0.7741
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b1.regimes[1],
        b1_r2_tight,
        &[("a", rat(1, 3)), ("b", rat(1, 18)), ("u", rat(774, 1000))],
    )?;
    reports.push(MutationReport {
        name: "B1 Regime 2 (b < a^2, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // B2 Regime 1 & Regime 2
    let b2_r1_loose =
        parse_relation("(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a)/(u + b) >= 3*(a/2)^(2/3) - 1/1000")?;
    let b2_r1_tight =
        parse_relation("(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a)/(u + b) >= 3*(a/2)^(2/3) + 1/1000")?;
    let (lr, le) = check_loosen_rejected(
        &b2.regimes[0],
        b2_r1_loose,
        build_b2_r1_bound(Some((1, 1000)))?,
        false,
    )?;
    // At b = 1/2, a = 2 (2*b^3 = 1/4 < 2 < 27/4): u* = 1 - 1/2 = 1/2 (EXACT rational!)
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b2.regimes[0],
        b2_r1_tight,
        &[("a", rat(2, 1)), ("b", rat(1, 2)), ("u", rat(1, 2))],
    )?;
    reports.push(MutationReport {
        name: "B2 Regime 1 (cubic root, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let b2_r2_loose = parse_relation(
        "(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a)/(u + b) >= ((1 + b)^3 + a)/(1 + b) - 1/1000",
    )?;
    let b2_r2_tight = parse_relation(
        "(u^3 + 3*b*u^2 + 3*b^2*u + b^3 + a)/(u + b) >= ((1 + b)^3 + a)/(1 + b) + 1/1000",
    )?;
    let (lr, le) = check_loosen_rejected(
        &b2.regimes[1],
        b2_r2_loose,
        build_b2_r2_bound(Some((1, 1000)))?,
        true,
    )?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        &b2.regimes[1],
        b2_r2_tight,
        &[
            ("a", rat(20, 1)),
            ("b", rat(1, 1)),
            ("u", rat(99999, 100000)),
        ],
    )?;
    reports.push(MutationReport {
        name: "B2 Regime 2 (BoundaryLimit, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // C1 Attained & BoundaryLimit
    let c1_loose = parse_relation(
        "sqrt(x^2 + 2*a*x*y + y^2) >= sqrt((1 + a)/2)*(x + y) + 2*(1 - sqrt((1 + a)/2))*(x - y)^2*(x + y)/((1 + sqrt((1 + a)/2))*(x + y)^2 + (1 - sqrt((1 + a)/2))*(x - y)^2) - 1/1000",
    )?;
    let c1_loose_cert = build_c1_bound_cert(Some((1, 1000)))?;
    let c1_tight = parse_relation(
        "sqrt(x^2 + 2*a*x*y + y^2) >= sqrt((1 + a)/2)*(x + y) + 2*(1 - sqrt((1 + a)/2))*(x - y)^2*(x + y)/((1 + sqrt((1 + a)/2))*(x + y)^2 + (1 - sqrt((1 + a)/2))*(x - y)^2) + 1/1000",
    )?;
    let (lr, le) = check_loosen_rejected(c1_att, c1_loose.clone(), c1_loose_cert.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        c1_att,
        c1_tight.clone(),
        &[("a", rat(0, 1)), ("x", rat(1, 1)), ("y", rat(1, 1))],
    )?;
    reports.push(MutationReport {
        name: "C1 [1/1] (Attained, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let (lr, le) = check_loosen_rejected(c1_bdry, c1_loose, c1_loose_cert, true)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        c1_bdry,
        c1_tight,
        &[("a", rat(0, 1)), ("x", rat(1, 1)), ("y", rat(1, 1000))],
    )?;
    reports.push(MutationReport {
        name: "C1 [1/1] (BoundaryLimit q=2, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    // C2 Attained & BoundaryLimit
    let c2_loose = parse_relation(
        "sqrt(x^2 + 2*a*x*y + y^2) >= sqrt((1 + a)/2)*(x + y) + (1 - a)*(x - y)^2*(x + y)*(sqrt((1 + a)/2)*(x + y)^2 + (1 - sqrt((1 + a)/2))*(x - y)^2)/(2*(1 + a)*(x + y)^4 + (1 - sqrt((1 + a)/2))*(5*sqrt((1 + a)/2) + 1)*(x - y)^2*(x + y)^2 + (1 - sqrt((1 + a)/2))^2*(x - y)^4) - 1/1000",
    )?;
    let c2_loose_cert = build_c2_bound_cert(Some((1, 1000)))?;
    let c2_tight = parse_relation(
        "sqrt(x^2 + 2*a*x*y + y^2) >= sqrt((1 + a)/2)*(x + y) + (1 - a)*(x - y)^2*(x + y)*(sqrt((1 + a)/2)*(x + y)^2 + (1 - sqrt((1 + a)/2))*(x - y)^2)/(2*(1 + a)*(x + y)^4 + (1 - sqrt((1 + a)/2))*(5*sqrt((1 + a)/2) + 1)*(x - y)^2*(x + y)^2 + (1 - sqrt((1 + a)/2))^2*(x - y)^4) + 1/1000",
    )?;
    let (lr, le) = check_loosen_rejected(c2_att, c2_loose.clone(), c2_loose_cert.clone(), false)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        c2_att,
        c2_tight.clone(),
        &[("a", rat(0, 1)), ("x", rat(1, 1)), ("y", rat(1, 1))],
    )?;
    reports.push(MutationReport {
        name: "C2 [2/2] (Attained, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    let (lr, le) = check_loosen_rejected(c2_bdry, c2_loose, c2_loose_cert, true)?;
    let (tr, cex) = check_tighten_rejected_and_disproved(
        c2_bdry,
        c2_tight,
        &[("a", rat(0, 1)), ("x", rat(1, 1)), ("y", rat(1, 1000))],
    )?;
    reports.push(MutationReport {
        name: "C2 [2/2] (BoundaryLimit q=2, +-1/1000)",
        loosen_rejected: lr,
        loosen_error: le,
        tighten_rejected: tr,
        tighten_counterexample_verified: cex,
    });

    Ok(reports)
}

fn check_piecewise_coverage_mutations(
    b1: &PiecewiseSharpTheorem,
    b2: &PiecewiseSharpTheorem,
) -> DynResult<(bool, bool)> {
    // B1 gap: replace `b >= a^2` with `b > a^2` (misses exact Maxwell bitangent boundary b = a^2)
    let mut b1_gap = b1.clone();
    b1_gap.regimes[0].param_assumptions[3] = parse_relation("b > a^2")?;
    let b1_gap_rejected = matches!(
        verify_piecewise_sharp(&b1_gap, PolyLimits::default()),
        Err(SharpParamError::RegimeCoverageGap(_))
    );

    // B2 gap: replace `a >= 2*(b + 1)^3` with `a > 2*(b + 1)^3`
    let mut b2_gap = b2.clone();
    b2_gap.regimes[1].param_assumptions[2] = parse_relation("a > 2*(b + 1)^3")?;
    let b2_gap_rejected = matches!(
        verify_piecewise_sharp(&b2_gap, PolyLimits::default()),
        Err(SharpParamError::RegimeCoverageGap(_))
    );
    Ok((b1_gap_rejected, b2_gap_rejected))
}

fn run() -> DynResult<()> {
    let start = Instant::now();
    let threads = std::thread::available_parallelism()
        .map(|n| n.get().min(MAX_THREADS))
        .unwrap_or(8);
    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build_global();

    println!("=== Track A Stage 3 — Sharp Parametric Inequality Discovery (threads={threads}) ===");

    // 1. Automated discovery scans
    println!("\n[1/4] Running leak-free numerical & structural discovery scans...");
    let scan_a1 = scan_family_a(
        3,
        1,
        2,
        &[0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 1.9],
        &[2.2, 3.0, 5.0, 8.0, 11.0],
    );
    let scan_a2 = scan_family_a(
        3,
        1,
        3,
        &[0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 1.9],
        &[2.2, 4.0, 8.0, 12.0, 17.0],
    );
    let scan_a3 = scan_family_a(
        4,
        1,
        2,
        &[1.0, 1.5, 2.0, 2.5, 2.9],
        &[3.2, 5.0, 8.0, 11.0, 14.0],
    );
    println!(
        "  Family A1 (n=3, 1,2): grid={}, single_fails={}, pass@lam*={}, fail@(lam*-1e-3)={}",
        scan_a1.grid_points,
        scan_a1.single_term_failures,
        scan_a1.joint_passes_at_lambda_star,
        scan_a1.joint_fails_at_lambda_minus_eps
    );
    println!(
        "  Family A2 (n=3, 1,3): grid={}, single_fails={}, pass@lam*={}, fail@(lam*-1e-3)={}",
        scan_a2.grid_points,
        scan_a2.single_term_failures,
        scan_a2.joint_passes_at_lambda_star,
        scan_a2.joint_fails_at_lambda_minus_eps
    );
    println!(
        "  Family A3 (n=4, 1,2): grid={}, single_fails={}, pass@lam*={}, fail@(lam*-1e-3)={}",
        scan_a3.grid_points,
        scan_a3.single_term_failures,
        scan_a3.joint_passes_at_lambda_star,
        scan_a3.joint_fails_at_lambda_minus_eps
    );

    let scan_b = scan_family_b();
    println!(
        "  Family B: B1_first_order_jump={} (du={:.4} at a=1/4), B2_int_to_bdry={} (a*={:.2} at b=1/2)",
        scan_b.b1_jump_detected,
        scan_b.b1_jump_magnitude_at_a_quarter,
        scan_b.b2_interior_to_boundary_detected,
        scan_b.b2_critical_a_at_b_half
    );

    let scan_c = scan_family_c();
    println!(
        "  Family C: C1>Jensen={}, C2>C1={}, max_rel_gap(C1)={:.3e}, max_rel_gap(C2)={:.3e}",
        scan_c.c1_strictly_dominates_jensen,
        scan_c.c2_strictly_dominates_c1,
        scan_c.max_relative_gap_c1,
        scan_c.max_relative_gap_c2
    );

    if !scan_b.b1_jump_detected
        || !scan_b.b2_interior_to_boundary_detected
        || !scan_c.c1_strictly_dominates_jensen
        || !scan_c.c2_strictly_dominates_c1
    {
        return Err("discovery scan sanity check failed".into());
    }

    // 2. Construct & independently verify all pure-L0 sharp parametric certificates
    println!("\n[2/4] Verifying 100% pure-L0 certificates via verify::sharp_param...");
    let limits = PolyLimits::default();

    let (a1_att, a1_bdry) = build_a1_theorems()?;
    let (a2_att, a2_bdry) = build_a2_theorems()?;
    let (a3_att, a3_bdry) = build_a3_theorems()?;
    let b1_pw = build_b1_piecewise()?;
    let b2_pw = build_b2_piecewise()?;
    let (c1_att, c1_bdry) = build_c1_theorems()?;
    let (c2_att, c2_bdry) = build_c2_theorems()?;

    let single_checks: [(&str, &SharpParametricTheorem, SharpnessKind); 10] = [
        (
            "A1 (n=3, k=1, m=2) [Attained]",
            &a1_att,
            SharpnessKind::Attained,
        ),
        (
            "A1 (n=3, k=1, m=2) [BoundaryLimit]",
            &a1_bdry,
            SharpnessKind::BoundaryLimit,
        ),
        (
            "A2 (n=3, k=1, m=3) [Attained]",
            &a2_att,
            SharpnessKind::Attained,
        ),
        (
            "A2 (n=3, k=1, m=3) [BoundaryLimit]",
            &a2_bdry,
            SharpnessKind::BoundaryLimit,
        ),
        (
            "A3 (n=4, k=1, m=2) [Attained]",
            &a3_att,
            SharpnessKind::Attained,
        ),
        (
            "A3 (n=4, k=1, m=2) [BoundaryLimit]",
            &a3_bdry,
            SharpnessKind::BoundaryLimit,
        ),
        (
            "C1 [1/1] Padé-Radical [Attained]",
            &c1_att,
            SharpnessKind::Attained,
        ),
        (
            "C1 [1/1] Padé-Radical [BoundaryLimit q=2]",
            &c1_bdry,
            SharpnessKind::BoundaryLimit,
        ),
        (
            "C2 [2/2] Padé-Radical [Attained]",
            &c2_att,
            SharpnessKind::Attained,
        ),
        (
            "C2 [2/2] Padé-Radical [BoundaryLimit q=2]",
            &c2_bdry,
            SharpnessKind::BoundaryLimit,
        ),
    ];

    let mut total_l0_steps = 0usize;
    for (label, thm, expected_kind) in single_checks {
        let t0 = Instant::now();
        let v = verify_sharp_parametric(thm, limits)
            .map_err(|e| format!("{label} verification failed: {e}"))?;
        if v.evidence != EvidenceLevel::Proved || v.sharpness_kind != expected_kind {
            return Err(format!("{label}: unexpected verdict {v:?}").into());
        }
        total_l0_steps = total_l0_steps.saturating_add(v.total_steps);
        println!(
            "  PASS  {:<44} evidence={:?}, kind={:?}, feas={}, steps={}, time={:.1}ms",
            label,
            v.evidence,
            v.sharpness_kind,
            v.feasibility_checks,
            v.total_steps,
            t0.elapsed().as_secs_f64() * 1e3
        );
    }

    for (label, pw) in [
        ("B1 First-Order Jump Degree-4/4 Envelope", &b1_pw),
        ("B2 Cubic-Root Degree-3/1 Envelope", &b2_pw),
    ] {
        let t0 = Instant::now();
        let pv = verify_piecewise_sharp(pw, limits)
            .map_err(|e| format!("{label} verification failed: {e}"))?;
        if pv.evidence != EvidenceLevel::Proved
            || pv.coverage != PiecewiseCoverage::ExhaustiveBinarySplit
            || pv.regime_verdicts.len() != 2
        {
            return Err(format!("{label}: unexpected piecewise verdict {pv:?}").into());
        }
        total_l0_steps = total_l0_steps.saturating_add(pv.total_steps);
        println!(
            "  PASS  {:<44} evidence={:?}, coverage={:?}, regimes=[{:?} ({} steps), {:?} ({} steps)], total_steps={}, time={:.1}ms",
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

    // 3. Mutation tests (+- 1/1000 sharpness & exact counterexample disproofs)
    println!("\n[3/4] Running strict +-1/1000 sharpness & counterexample mutation tests...");
    let bundle = CertifiedBundle {
        a1_att: &a1_att,
        a1_bdry: &a1_bdry,
        a2_att: &a2_att,
        a2_bdry: &a2_bdry,
        a3_att: &a3_att,
        a3_bdry: &a3_bdry,
        b1: &b1_pw,
        b2: &b2_pw,
        c1_att: &c1_att,
        c1_bdry: &c1_bdry,
        c2_att: &c2_att,
        c2_bdry: &c2_bdry,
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

    let (b1_gap_rej, b2_gap_rej) = check_piecewise_coverage_mutations(&b1_pw, &b2_pw)?;
    println!(
        "  {}  Piecewise coverage gap mutations         B1_gap_rej={}, B2_gap_rej={}",
        if b1_gap_rej && b2_gap_rej {
            "PASS"
        } else {
            "FAIL"
        },
        b1_gap_rej,
        b2_gap_rej
    );
    if !all_mut_ok || !b1_gap_rej || !b2_gap_rej {
        return Err("one or more mutation tests failed".into());
    }

    // 4. Final summary
    let total_mutations = mut_reports.len() * 2 + 2;
    println!("\n[4/4] Summary:");
    println!("  Families certified:          3 (A, B, C)");
    println!("  Distinct parametric theorems: 7 (A1, A2, A3, B1, B2, C1, C2)");
    println!(
        "  Verified sharp certificates: 14 regime/sharpness proofs (10 single + 2x2 piecewise)"
    );
    println!("  Total L0 kernel steps:       {total_l0_steps}");
    println!(
        "  Mutations tested / rejected: {total_mutations}/{total_mutations} (100% rejected, 0 false proofs)"
    );
    println!(
        "  Exact disproofs of tightened goals: {}/{}",
        mut_reports.len(),
        mut_reports.len()
    );
    println!(
        "  Wall time:                   {:.2}s",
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
