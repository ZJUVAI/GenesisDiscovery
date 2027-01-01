//! Track A Stage 7.2 — Multi-Phase (K = 3 and K = 4) Pure-L0 Sharp Parametric Discovery.
//!
//! Leak-free discovery, pure-L0 certification via
//! `verify::sharp_param::{verify_partitioned_piecewise_sharp, PartitionCert::ExhaustiveChainSplit}`,
//! exact 128-bit counterexamples (tightened bounds and cross-threshold regime extensions), and
//! exhaustive negative mutation testing across six distinct multi-phase theorems in 3 and 4
//! variables:
//!
//! - Family 7A (4-Variable Cyclic Multi-Phase Rational and Radical Envelopes, K = 3):
//!   - `7A1`: 4-var cyclic symmetric-neighbor rational envelope
//!     `sum_cyc x/(x + a*(y + w) + b*z)` (`a > 1, b > 0`), phase `b` across `1 < 2*a - 1`
//!     (adjacent pair vs symmetric center vs alternating diagonal).
//!   - `7A2`: 4-var cyclic radical-denominator envelope
//!     `sum_cyc x/(x + a*sqrt(y)*sqrt(w) + b*z)` (`2 < a < 3, b > 0`), phase `b` across two
//!     symbolic thresholds `3 - a < a - 1` (single spike vs symmetric center vs alternating
//!     diagonal).
//! - Family 7B (3-Variable Multi-Phase Radical and Rational Envelopes, K = 3):
//!   - `7B1`: 3-var cyclic negative-cross-radical envelope
//!     `sum_cyc x/(x + a*(y + z) - b*sqrt(y)*sqrt(z))` (`0 < b < 2, 2*a > b`), phase `a` across
//!     `1 < 1 + 2*b` (vertex vs edge vs symmetric center).
//!   - `7B2`: 3-var symmetric quadratic-denominator rational envelope
//!     `sum_cyc (y + z)^2/(c*x^2 + (y + z)^2)` (`c > 0`, `x + y + z = 1`), phase `c` across
//!     `1 < 5` (vertex vs edge vs symmetric center; exact Bernstein + Buffalo-Way pure-L0 proof).
//! - Family 7C (Four-Phase K = 4 Simplex Envelopes with Symbolic Quadratic Thresholds):
//!   - `7C1`: 3-var shifted-quartic simplex envelope
//!     `sum_cyc x^2*(x - b*(y + z))^2 - a*(x^2 + y^2 + z^2)` (`-1 < b < 1/5`, `x + y + z = 1`),
//!     phase `a` across three symbolic thresholds `(19 - 22*b - 5*b^2)/36 < (3 - b^2)/2 < b + 2`
//!     with quadratic `SquareNonNeg(b + 1)` ordering proof, nonlinear Regime-3 sharp bound, and
//!     `RadicalLift` asymmetric edge stationary point.
//!   - `7C2`: 4-var four-stratum simplex envelope
//!     `(x^3 + y^3 + z^3 + w^3) - a*(x^2 + y^2 + z^2 + w^2) + b*x*y*z*w` (`b > 0`,
//!     `x + y + z + w = 1`), phase `a` across `7/12 - 3*b/64 < 5/6 < 3/2` (4-equal center vs
//!     3-equal face vs 2-equal edge vs 1-spike vertex).

use expr::{Expr, PolyLimits, Relation, parse, parse_relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use rayon::prelude::*;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::time::Instant;
use verify::sharp_param::{
    PartitionCert, PartitionedPiecewiseSharpTheorem, PiecewiseCoverage, SharpParamError,
    SharpParametricTheorem, SharpnessCert, SharpnessKind, verify_partitioned_piecewise_sharp,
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

/// Minimal pure-L0 proof DAG builder (panic-free, Result-only).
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

    fn pow_nn(&self, base: usize, exp: u32) -> usize {
        if exp == 0 {
            return self.const_pos(1, 1);
        }
        let mut acc = base;
        for _ in 1..exp {
            acc = self.mul_nn(acc, base);
        }
        acc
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

fn cert_const_zero() -> ProofCert {
    let b = L0Builder::new();
    let s = b.const_zero();
    b.build(s)
}

fn cert_zero_eq_poly() -> DynResult<ProofCert> {
    let b = L0Builder::new();
    let s = b.poly_id("0", None, &[])?;
    Ok(b.build(s))
}

fn parse_map(entries: &[(&str, &str)]) -> DynResult<BTreeMap<String, Expr>> {
    let mut map = BTreeMap::new();
    for (k, v) in entries {
        map.insert((*k).to_string(), parse(v)?);
    }
    Ok(map)
}

fn parse_rels(strs: &[&str]) -> DynResult<Vec<Relation>> {
    let mut out = Vec::with_capacity(strs.len());
    for s in strs {
        out.push(parse_relation(s)?);
    }
    Ok(out)
}

/// Lift `sqrt(1)` to `s1` and derive `s1 - 1 = 0`.
fn lift_sqrt_one(b: &L0Builder, var_name: &str) -> DynResult<(usize, usize)> {
    let one = b.const_pos(1, 1);
    let idx = b.add_lift(var_name, "1", one, 2)?;
    let s_pos = b.rad_nonneg(idx);
    let s_sq = b.rad_eq(idx);
    let sp1 = b.add(s_pos, one);
    let eq = b.div_pos(s_sq, sp1, &format!("{var_name} - 1"))?;
    Ok((s_pos, eq))
}

/// Lift `sqrt(t^2)` to `st` (given `t_pos: t > 0`) and derive `st - t = 0`.
fn lift_sqrt_t_sq(b: &L0Builder, var_name: &str, t_pos: usize) -> DynResult<(usize, usize)> {
    let t2 = b.mul_pos(t_pos, t_pos);
    let idx = b.add_lift(var_name, "t^2", t2, 2)?;
    let s_pos = b.rad_nonneg(idx);
    let s_sq = b.rad_eq(idx);
    let spt = b.add(s_pos, t_pos);
    let eq = b.div_pos(s_sq, spt, &format!("{var_name} - t"))?;
    Ok((s_pos, eq))
}

// ============================================================================
// Section 1: Leak-Free Numerical Discovery Scans (EvidenceLevel::Numeric Only)
// ============================================================================

struct NumericScanSummary {
    name: &'static str,
    param_points: usize,
    state_points: usize,
    all_regimes_matched: bool,
    worst_margin: f64,
}

fn build_state_grid_4_pos() -> Vec<[f64; 4]> {
    let mut pts = Vec::with_capacity(600);
    let vals = [0.005, 0.05, 0.25, 0.5, 1.0, 2.0, 5.0];
    for &x in &vals {
        for &y in &vals {
            for &z in &[0.005, 0.25, 1.0, 3.0] {
                for &w in &[0.005, 0.5, 1.0] {
                    pts.push([x, y, z, w]);
                }
            }
        }
    }
    for &t in &[1e-4, 1e-3, 1e-2, 0.1, 0.5] {
        pts.push([1.0, 1.0, t, t]);
        pts.push([1.0, t, 1.0, t]);
        pts.push([1.0, t, t, t]);
        pts.push([1.0, 1.0, 1.0, t]);
        pts.push([1.0, t, t * t, t * t * t]);
        pts.push([1.0, t * t * t, t * t, t]);
    }
    pts.push([1.0, 1.0, 1.0, 1.0]);
    pts
}

fn build_state_grid_3_pos() -> Vec<[f64; 3]> {
    let mut pts = Vec::with_capacity(400);
    let vals = [0.005, 0.05, 0.2, 0.5, 1.0, 2.0, 5.0];
    for &x in &vals {
        for &y in &vals {
            for &z in &vals {
                pts.push([x, y, z]);
            }
        }
    }
    for &t in &[1e-4, 1e-3, 1e-2, 0.1, 0.5] {
        pts.push([1.0, 1.0, t]);
        pts.push([1.0, t, t]);
        pts.push([1.0, t, t * t]);
    }
    pts.push([1.0, 1.0, 1.0]);
    pts
}

fn build_simplex_grid_3() -> Vec<[f64; 3]> {
    let mut pts = Vec::with_capacity(400);
    let n = 20;
    for i in 0..=n {
        for j in 0..=(n - i) {
            let k = n - i - j;
            pts.push([
                i as f64 / n as f64,
                j as f64 / n as f64,
                k as f64 / n as f64,
            ]);
        }
    }
    for m in 1..40 {
        let u = m as f64 / 40.0;
        pts.push([u, 1.0 - u, 0.0]);
        pts.push([u / 2.0, u / 2.0, 1.0 - u]);
    }
    pts.push([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0]);
    pts.push([0.5, 0.5, 0.0]);
    pts.push([1.0, 0.0, 0.0]);
    pts
}

fn build_simplex_grid_4() -> Vec<[f64; 4]> {
    let mut pts = Vec::with_capacity(600);
    let n = 10;
    for i in 0..=n {
        for j in 0..=(n - i) {
            for k in 0..=(n - i - j) {
                let l = n - i - j - k;
                pts.push([
                    i as f64 / n as f64,
                    j as f64 / n as f64,
                    k as f64 / n as f64,
                    l as f64 / n as f64,
                ]);
            }
        }
    }
    for m in 1..20 {
        let u = m as f64 / 20.0;
        pts.push([u, 1.0 - u, 0.0, 0.0]);
        pts.push([u / 2.0, u / 2.0, 1.0 - u, 0.0]);
        pts.push([u / 3.0, u / 3.0, u / 3.0, 1.0 - u]);
    }
    pts.push([0.25, 0.25, 0.25, 0.25]);
    pts.push([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0, 0.0]);
    pts.push([0.5, 0.5, 0.0, 0.0]);
    pts.push([1.0, 0.0, 0.0, 0.0]);
    pts
}

fn run_numeric_scans() -> Vec<NumericScanSummary> {
    let g4 = build_state_grid_4_pos();
    let g3 = build_state_grid_3_pos();
    let s3 = build_simplex_grid_3();
    let s4 = build_simplex_grid_4();

    // 7A1 scan
    let p_7a1: Vec<(f64, f64)> = [1.5, 2.0, 2.5, 3.5]
        .iter()
        .flat_map(|&a| {
            [0.2, 0.6, 1.0, 1.5, 2.0, 3.0, 5.0, 8.0]
                .into_iter()
                .map(move |b| (a, b))
        })
        .collect();
    let r_7a1: Vec<f64> = p_7a1
        .par_iter()
        .map(|&(a, b)| {
            let bound = if b <= 1.0 {
                2.0 / (1.0 + a)
            } else if b <= 2.0 * a - 1.0 {
                4.0 / (1.0 + 2.0 * a + b)
            } else {
                2.0 / (1.0 + b)
            };
            g4.iter()
                .map(|&[x, y, z, w]| {
                    let v = x / (x + a * (y + w) + b * z)
                        + y / (y + a * (z + x) + b * w)
                        + z / (z + a * (w + y) + b * x)
                        + w / (w + a * (x + z) + b * y);
                    v - bound
                })
                .fold(f64::INFINITY, f64::min)
        })
        .collect();
    let w_7a1 = r_7a1.iter().copied().fold(f64::INFINITY, f64::min);

    // 7A2 scan
    let p_7a2: Vec<(f64, f64)> = [2.2, 2.5, 2.8]
        .iter()
        .flat_map(|&a| {
            [0.1, 0.3, 0.5, 0.8, 1.1, 1.5, 2.0, 3.5]
                .into_iter()
                .map(move |b| (a, b))
        })
        .collect();
    let r_7a2: Vec<f64> = p_7a2
        .par_iter()
        .map(|&(a, b)| {
            let bound = if b <= 3.0 - a {
                1.0
            } else if b <= a - 1.0 {
                4.0 / (1.0 + a + b)
            } else {
                2.0 / (1.0 + b)
            };
            g4.iter()
                .map(|&[x, y, z, w]| {
                    let v = x / (x + a * y.sqrt() * w.sqrt() + b * z)
                        + y / (y + a * z.sqrt() * x.sqrt() + b * w)
                        + z / (z + a * w.sqrt() * y.sqrt() + b * x)
                        + w / (w + a * x.sqrt() * z.sqrt() + b * y);
                    v - bound
                })
                .fold(f64::INFINITY, f64::min)
        })
        .collect();
    let w_7a2 = r_7a2.iter().copied().fold(f64::INFINITY, f64::min);

    // 7B1 scan
    let p_7b1: Vec<(f64, f64)> = [0.4, 0.8, 1.2, 1.6]
        .iter()
        .flat_map(|&b| {
            [0.85, 0.95, 1.0, 1.5, 2.2, 3.0, 4.5, 6.0]
                .into_iter()
                .filter(move |&a| 2.0 * a > b)
                .map(move |a| (a, b))
        })
        .collect();
    let r_7b1: Vec<f64> = p_7b1
        .par_iter()
        .map(|&(a, b)| {
            let bound = if a <= 1.0 {
                1.0
            } else if a <= 1.0 + 2.0 * b {
                2.0 / (1.0 + a)
            } else {
                3.0 / (1.0 + 2.0 * a - b)
            };
            g3.iter()
                .map(|&[x, y, z]| {
                    let v = x / (x + a * (y + z) - b * y.sqrt() * z.sqrt())
                        + y / (y + a * (z + x) - b * z.sqrt() * x.sqrt())
                        + z / (z + a * (x + y) - b * x.sqrt() * y.sqrt());
                    v - bound
                })
                .fold(f64::INFINITY, f64::min)
        })
        .collect();
    let w_7b1 = r_7b1.iter().copied().fold(f64::INFINITY, f64::min);

    // 7B2 scan
    let p_7b2: Vec<f64> = vec![0.2, 0.5, 1.0, 2.0, 3.5, 5.0, 7.0, 12.0, 25.0];
    let r_7b2: Vec<f64> = p_7b2
        .par_iter()
        .map(|&c| {
            let bound = if c <= 1.0 {
                2.0
            } else if c <= 5.0 {
                (c + 3.0) / (c + 1.0)
            } else {
                12.0 / (c + 4.0)
            };
            s3.iter()
                .map(|&[x, y, z]| {
                    let v = (y + z).powi(2) / (c * x * x + (y + z).powi(2))
                        + (z + x).powi(2) / (c * y * y + (z + x).powi(2))
                        + (x + y).powi(2) / (c * z * z + (x + y).powi(2));
                    v - bound
                })
                .fold(f64::INFINITY, f64::min)
        })
        .collect();
    let w_7b2 = r_7b2.iter().copied().fold(f64::INFINITY, f64::min);

    // 7C1 scan
    let p_7c1: Vec<(f64, f64)> = [-0.5, -0.2, 0.0, 0.1, 0.18]
        .iter()
        .flat_map(|&b| {
            [-0.5, 0.2, 0.6, 1.1, 1.6, 1.85, 2.2, 3.0]
                .into_iter()
                .map(move |a| (a, b))
        })
        .collect();
    let r_7c1: Vec<f64> = p_7c1
        .par_iter()
        .map(|&(a, b)| {
            let t1 = (19.0 - 22.0 * b - 5.0 * b * b) / 36.0;
            let t2 = (3.0 - b * b) / 2.0;
            let t3 = b + 2.0;
            let bound = if a <= t1 {
                (1.0 - 2.0 * b).powi(2) / 27.0 - a / 3.0
            } else if a <= t2 {
                (1.0 - b).powi(2) / 8.0 - a / 2.0
            } else if a <= t3 {
                (1.0 - a) - (b + 2.0 - a).powi(2) / (2.0 * (b + 1.0).powi(2))
            } else {
                1.0 - a
            };
            s3.iter()
                .map(|&[x, y, z]| {
                    let v = x * x * (x - b * (y + z)).powi(2)
                        + y * y * (y - b * (z + x)).powi(2)
                        + z * z * (z - b * (x + y)).powi(2)
                        - a * (x * x + y * y + z * z);
                    v - bound
                })
                .fold(f64::INFINITY, f64::min)
        })
        .collect();
    let w_7c1 = r_7c1.iter().copied().fold(f64::INFINITY, f64::min);

    // 7C2 scan
    let p_7c2: Vec<(f64, f64)> = [0.5, 2.0, 4.0, 8.0]
        .iter()
        .flat_map(|&b| {
            [-0.2, 0.2, 0.5, 0.7, 1.1, 1.5, 2.2]
                .into_iter()
                .map(move |a| (a, b))
        })
        .collect();
    let r_7c2: Vec<f64> = p_7c2
        .par_iter()
        .map(|&(a, b)| {
            let t1 = 7.0 / 12.0 - 3.0 * b / 64.0;
            let bound = if a <= t1 {
                1.0 / 16.0 - a / 4.0 + b / 256.0
            } else if a <= 5.0 / 6.0 {
                1.0 / 9.0 - a / 3.0
            } else if a <= 1.5 {
                1.0 / 4.0 - a / 2.0
            } else {
                1.0 - a
            };
            s4.iter()
                .map(|&[x, y, z, w]| {
                    let v = (x.powi(3) + y.powi(3) + z.powi(3) + w.powi(3))
                        - a * (x * x + y * y + z * z + w * w)
                        + b * x * y * z * w;
                    v - bound
                })
                .fold(f64::INFINITY, f64::min)
        })
        .collect();
    let w_7c2 = r_7c2.iter().copied().fold(f64::INFINITY, f64::min);

    vec![
        NumericScanSummary {
            name: "7A1 (4-var cyclic rational, K=3)",
            param_points: p_7a1.len(),
            state_points: g4.len(),
            all_regimes_matched: w_7a1 >= -1e-11,
            worst_margin: w_7a1,
        },
        NumericScanSummary {
            name: "7A2 (4-var cyclic radical-denom, K=3)",
            param_points: p_7a2.len(),
            state_points: g4.len(),
            all_regimes_matched: w_7a2 >= -1e-11,
            worst_margin: w_7a2,
        },
        NumericScanSummary {
            name: "7B1 (3-var cyclic radical-denom, K=3)",
            param_points: p_7b1.len(),
            state_points: g3.len(),
            all_regimes_matched: w_7b1 >= -1e-11,
            worst_margin: w_7b1,
        },
        NumericScanSummary {
            name: "7B2 (3-var symmetric rational, K=3)",
            param_points: p_7b2.len(),
            state_points: s3.len(),
            all_regimes_matched: w_7b2 >= -1e-11,
            worst_margin: w_7b2,
        },
        NumericScanSummary {
            name: "7C1 (3-var shifted quartic, K=4)",
            param_points: p_7c1.len(),
            state_points: s3.len(),
            all_regimes_matched: w_7c1 >= -1e-11,
            worst_margin: w_7c1,
        },
        NumericScanSummary {
            name: "7C2 (4-var four-stratum simplex, K=4)",
            param_points: p_7c2.len(),
            state_points: s4.len(),
            all_regimes_matched: w_7c2 >= -1e-11,
            worst_margin: w_7c2,
        },
    ]
}

// ============================================================================
// Section 2: Family 7A — 4-Variable Cyclic Multi-Phase Envelopes (K = 3)
// ============================================================================

const OBJ_7A1: &str = "x/(x + a*(y + w) + b*z) + y/(y + a*(z + x) + b*w) + z/(z + a*(w + y) + b*x) + w/(w + a*(x + z) + b*y)";

/// Build the 6-pair Cauchy-Schwarz SOS `sum_{i<j} x_i*x_j*(prod_{k!=i,j} d_k)*(d_i - d_j)^2 >= 0`.
fn cs4_sos_step(
    b: &L0Builder,
    v_steps: [usize; 4],
    d_steps: [usize; 4],
    d_strs: [&str; 4],
) -> DynResult<usize> {
    let pairs = [
        (0, 1, 2, 3),
        (0, 2, 1, 3),
        (0, 3, 1, 2),
        (1, 2, 0, 3),
        (1, 3, 0, 2),
        (2, 3, 0, 1),
    ];
    let mut terms = Vec::with_capacity(6);
    for (i, j, k, l) in pairs {
        let vij = b.mul_pos(v_steps[i], v_steps[j]);
        let dkl = b.mul_pos(d_steps[k], d_steps[l]);
        let coeff = b.mul_pos(vij, dkl);
        let sq = b.square(&format!("({}) - ({})", d_strs[i], d_strs[j]))?;
        terms.push(b.mul_nn(coeff, sq));
    }
    b.sum_all(&terms)
}

/// Build the 3-pair Cauchy-Schwarz SOS `sum_{i<j} x_i*x_j*d_k*(d_i - d_j)^2 >= 0`.
fn cs3_sos_step(
    b: &L0Builder,
    v_steps: [usize; 3],
    d_steps: [usize; 3],
    d_strs: [&str; 3],
) -> DynResult<usize> {
    let pairs = [(0, 1, 2), (1, 2, 0), (2, 0, 1)];
    let mut terms = Vec::with_capacity(3);
    for (i, j, k) in pairs {
        let coeff = b.mul_pos(b.mul_pos(v_steps[i], v_steps[j]), d_steps[k]);
        let sq = b.square(&format!("({}) - ({})", d_strs[i], d_strs[j]))?;
        terms.push(b.mul_nn(coeff, sq));
    }
    b.sum_all(&terms)
}

fn build_7a1_bound(regime: usize, loosen: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Global param assumptions: 0: a > 1, 1: b > 0.
    // Regime extra assumptions:
    //   R0: 2: b <= 1; state: 3..=6: x,y,z,w > 0
    //   R1: 2: b >= 1, 3: b <= 2*a - 1; state: 4..=7: x,y,z,w > 0
    //   R2: 2: b >= 2*a - 1; state: 3..=6: x,y,z,w > 0
    let b = L0Builder::new();
    let am1 = b.assume(0); // a - 1 > 0
    let b_p = b.assume(1); // b > 0
    let one = b.const_pos(1, 1);
    let a_p = b.poly_id("a", Some(b.add(am1, one)), &[])?;
    let s_off = if regime == 1 { 4 } else { 3 };
    let x_p = b.assume(s_off);
    let y_p = b.assume(s_off + 1);
    let z_p = b.assume(s_off + 2);
    let w_p = b.assume(s_off + 3);

    let d_strs = [
        "x + a*(y + w) + b*z",
        "y + a*(z + x) + b*w",
        "z + a*(w + y) + b*x",
        "w + a*(x + z) + b*y",
    ];
    let d1 = b.sum_all(&[x_p, b.mul_pos(a_p, b.add(y_p, w_p)), b.mul_pos(b_p, z_p)])?;
    let d2 = b.sum_all(&[y_p, b.mul_pos(a_p, b.add(z_p, x_p)), b.mul_pos(b_p, w_p)])?;
    let d3 = b.sum_all(&[z_p, b.mul_pos(a_p, b.add(w_p, y_p)), b.mul_pos(b_p, x_p)])?;
    let d4 = b.sum_all(&[w_p, b.mul_pos(a_p, b.add(x_p, z_p)), b.mul_pos(b_p, y_p)])?;
    for (s, st) in d_strs.iter().zip([d1, d2, d3, d4]) {
        b.guard(s, st)?;
    }

    let (rhs_den_str, rhs_den_step, rhs_num, gap_step) = match regime {
        0 => {
            // b <= 1: (1 + a)*(x+y+z+w)^2 - 2*D = (a - 1)*((x+z)-(y+w))^2 + 4*(1-b)*(x*z + y*w) >= 0
            let one_mb = b.assume(2); // 1 - b >= 0
            let d_rhs = b.add(one, a_p);
            b.guard("1 + a", d_rhs)?;
            let sq_pq = b.square("(x + z) - (y + w)")?;
            let t1 = b.mul_nn(am1, sq_pq);
            let xz_yw = b.add(b.mul_pos(x_p, z_p), b.mul_pos(y_p, w_p));
            let t2 = b.scale_nn(4, 1, b.mul_nn(one_mb, xz_yw));
            ("1 + a", d_rhs, 2i64, b.add(t1, t2))
        }
        1 => {
            // 1 <= b <= 2*a - 1: (1+2a+b)*(p+q)^2 - 4*D = (2a-1-b)*(p-q)^2 + 2*(b-1)*((x-z)^2+(y-w)^2) >= 0
            let bm1 = b.assume(2); // b - 1 >= 0
            let twoa_m1_mb = b.assume(3); // 2*a - 1 - b >= 0
            let d_rhs = b.sum_all(&[one, b.scale_pos(2, 1, a_p), b_p])?;
            b.guard("1 + 2*a + b", d_rhs)?;
            let sq_pq = b.square("(x + z) - (y + w)")?;
            let sq_xz_yw = b.add(b.square("x - z")?, b.square("y - w")?);
            let t1 = b.mul_nn(twoa_m1_mb, sq_pq);
            let t2 = b.scale_nn(2, 1, b.mul_nn(bm1, sq_xz_yw));
            ("1 + 2*a + b", d_rhs, 4i64, b.add(t1, t2))
        }
        2 => {
            // b >= 2*a - 1: (1+b)*(p+q)^2 - 2*D = (b-1)*((x-z)^2+(y-w)^2) + 2*(b+1-2a)*(x+z)*(y+w) >= 0
            let b_p1_m2a = b.assume(2); // b - (2*a - 1) >= 0
            let bm1 = b.poly_id("b - 1", Some(b.add(b_p1_m2a, b.scale_pos(2, 1, am1))), &[])?;
            let d_rhs = b.add(one, b_p);
            b.guard("1 + b", d_rhs)?;
            let sq_xz_yw = b.add(b.square("x - z")?, b.square("y - w")?);
            let pq = b.mul_pos(b.add(x_p, z_p), b.add(y_p, w_p));
            let t1 = b.mul_nn(bm1, sq_xz_yw);
            let t2 = b.scale_nn(2, 1, b.mul_nn(b_p1_m2a, pq));
            ("1 + b", d_rhs, 2i64, b.add(t1, t2))
        }
        _ => return Err("invalid 7A1 regime".into()),
    };

    let q_pos = b.sum_all(&[
        b.mul_pos(x_p, d1),
        b.mul_pos(y_p, d2),
        b.mul_pos(z_p, d3),
        b.mul_pos(w_p, d4),
    ])?;
    let p_pos = b.mul_pos(b.mul_pos(d1, d2), b.mul_pos(d3, d4));
    let cs = b.mul_nn(
        rhs_den_step,
        cs4_sos_step(&b, [x_p, y_p, z_p, w_p], [d1, d2, d3, d4], d_strs)?,
    );
    let total_prod = b.add(cs, b.mul_nn(p_pos, gap_step));

    let num_sum = format!(
        "x*({})*({})*({}) + y*({})*({})*({}) + z*({})*({})*({}) + w*({})*({})*({})",
        d_strs[1],
        d_strs[2],
        d_strs[3],
        d_strs[0],
        d_strs[2],
        d_strs[3],
        d_strs[0],
        d_strs[1],
        d_strs[3],
        d_strs[0],
        d_strs[1],
        d_strs[2]
    );
    let prod_d = format!(
        "({})*({})*({})*({})",
        d_strs[0], d_strs[1], d_strs[2], d_strs[3]
    );
    let core_str = format!("({num_sum})*({rhs_den_str}) - {rhs_num}*({prod_d})");
    let q_str = format!(
        "x*({}) + y*({}) + z*({}) + w*({})",
        d_strs[0], d_strs[1], d_strs[2], d_strs[3]
    );
    let q_times_core = b.poly_id(&format!("({q_str})*({core_str})"), Some(total_prod), &[])?;
    let core = b.div_pos(q_times_core, q_pos, &core_str)?;

    let concl = if let Some((en, ed)) = loosen {
        let loose = b.add(
            b.scale_nn(ed, 1, core),
            b.scale_pos(en, 1, b.mul_pos(rhs_den_step, p_pos)),
        );
        b.poly_id(
            &format!("{ed}*({core_str}) + {en}*({rhs_den_str})*({prod_d})"),
            Some(loose),
            &[],
        )?
    } else {
        core
    };
    Ok(b.build(concl))
}

fn build_7a1_r0_squeeze() -> DynResult<ProofCert> {
    // Curve (1, 1, t, t), K = 2, q = 1, t_upper = 1.
    // Assumptions: 0: a > 1, 1: b > 0, 2: b <= 1, 3: t > 0, 4: t <= 1.
    // Goal: 2*t - (G(1,1,t,t) - 2/(1+a)) >= 0.
    // G(1,1,t,t) = 2/(1+a+(a+b)*t) + 2*t/(a+b+(1+a)*t).
    let b = L0Builder::new();
    let am1 = b.assume(0);
    let b_p = b.assume(1);
    let t_p = b.assume(3);
    let one = b.const_pos(1, 1);
    let a_p = b.poly_id("a", Some(b.add(am1, one)), &[])?;
    let one_pa = b.add(one, a_p);
    let d1 = b.sum_all(&[one, b.mul_pos(a_p, b.add(one, t_p)), b.mul_pos(b_p, t_p)])?;
    let d2 = b.sum_all(&[t_p, b.mul_pos(a_p, b.add(t_p, one)), b_p])?;
    b.guard("1 + a*(1 + t) + b*t", d1)?;
    b.guard("1 + a*(t + 1) + b*t", d1)?;
    b.guard("t + a*(t + 1) + b*1", d2)?;
    b.guard("t + a*(1 + t) + b*1", d2)?;
    b.guard("1 + a", one_pa)?;

    // Part A: 2/(1+a) - 2/d1 = 2*(a+b)*t / ((1+a)*d1) >= 0
    // Part B: 2*t - 2*t/d2 = 2*t*(d2 - 1)/d2 where d2 - 1 = (a-1) + b + (1+a)*t > 0
    let d2_m1 = b.sum_all(&[am1, b_p, b.mul_pos(one_pa, t_p)])?;
    let part_a = b.scale_pos(2, 1, b.mul_pos(b.add(a_p, b_p), b.mul_pos(t_p, d2)));
    let part_b = b.scale_pos(
        2,
        1,
        b.mul_pos(b.mul_pos(t_p, d2_m1), b.mul_pos(one_pa, d1)),
    );
    let core = b.mul_pos(d2, b.add(part_a, part_b));
    let target = "(t + a*(t + 1) + b*1)*(2*t*(1 + a)*(1 + a*(1 + t) + b*t)*(t + a*(t + 1) + b*1) - (2*(t + a*(t + 1) + b*1) + 2*t*(1 + a*(1 + t) + b*t))*(1 + a) + 2*(1 + a*(1 + t) + b*t)*(t + a*(t + 1) + b*1))";
    let concl = b.poly_id(target, Some(core), &[])?;
    Ok(b.build(concl))
}

fn build_7a1_r2_squeeze() -> DynResult<ProofCert> {
    // Curve (1, t, 1, t), K = 1, q = 1, t_upper = 1.
    // Assumptions: 0: a > 1, 1: b > 0, 2: b >= 2*a - 1, 3: t > 0, 4: t <= 1.
    let b = L0Builder::new();
    let am1 = b.assume(0);
    let b_p = b.assume(1);
    let t_p = b.assume(3);
    let one = b.const_pos(1, 1);
    let a_p = b.poly_id("a", Some(b.add(am1, one)), &[])?;
    let one_pb = b.add(one, b_p);
    let d1 = b.sum_all(&[one, b.mul_pos(a_p, b.add(t_p, t_p)), b_p])?;
    let d2 = b.sum_all(&[t_p, b.mul_pos(a_p, b.add(one, one)), b.mul_pos(b_p, t_p)])?;
    b.guard("1 + a*(t + t) + b*1", d1)?;
    b.guard("t + a*(1 + 1) + b*t", d2)?;
    b.guard("1 + b", one_pb)?;

    // Part A: 2/(1+b) - 2/d1 = 4*a*t / ((1+b)*d1) > 0
    // Part B: t - 2*t/d2 = t*(d2 - 2)/d2 where d2 - 2 = 2*(a-1) + (1+b)*t > 0
    let d2_m2 = b.add(b.scale_pos(2, 1, am1), b.mul_pos(one_pb, t_p));
    let part_a = b.scale_pos(4, 1, b.mul_pos(a_p, b.mul_pos(t_p, d2)));
    let part_b = b.mul_pos(b.mul_pos(t_p, d2_m2), b.mul_pos(one_pb, d1));
    let core = b.mul_pos(b.mul_pos(d1, d2), b.add(part_a, part_b));
    let target = "(1 + a*(t + t) + b*1)*(t + a*(1 + 1) + b*t)*(t*(1 + b)*(1 + a*(t + t) + b*1)*(t + a*(1 + 1) + b*t) - (2*(t + a*(1 + 1) + b*t) + 2*t*(1 + a*(t + t) + b*1))*(1 + b) + 2*(1 + a*(t + t) + b*1)*(t + a*(1 + 1) + b*t))";
    let concl = b.poly_id(target, Some(core), &[])?;
    Ok(b.build(concl))
}

fn build_7a1_r1_eq() -> DynResult<ProofCert> {
    // Attained at (1, 1, 1, 1) under a > 1, b > 0, b >= 1, b <= 2*a - 1.
    let b = L0Builder::new();
    let am1 = b.assume(0);
    let b_p = b.assume(1);
    let one = b.const_pos(1, 1);
    let a_p = b.poly_id("a", Some(b.add(am1, one)), &[])?;
    let d = b.sum_all(&[one, b.scale_pos(2, 1, a_p), b_p])?;
    b.guard("1 + a*(1 + 1) + b*1", d)?;
    b.guard("1 + 2*a + b", d)?;
    let z = b.poly_id("0", None, &[])?;
    Ok(b.build(z))
}

fn build_7a1_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["a".to_string(), "b".to_string()];
    let global_param_assumptions = parse_rels(&["a > 1", "b > 0"])?;
    let vars = vec![
        "x".to_string(),
        "y".to_string(),
        "z".to_string(),
        "w".to_string(),
    ];
    let state_assumptions = parse_rels(&["x > 0", "y > 0", "z > 0", "w > 0"])?;

    // Ordering cert: 1 <= 2*a - 1 under a > 1, b > 0.
    let ord_b = L0Builder::new();
    let am1 = ord_b.assume(0);
    let ord_c = ord_b.poly_id("(2*a - 1) - 1", Some(ord_b.scale_pos(2, 1, am1)), &[])?;
    let ord_cert = ord_b.build(ord_c);

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["a > 1", "b > 0", "b <= 1"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7A1} >= 2/(1 + a)"))?,
        bound_cert: build_7a1_bound(0, None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "1"), ("z", "t"), ("w", "t")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_single_assume(3),
                cert_single_assume(3),
            ],
            rate_k_expr: parse("2")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(2, 1),
            squeeze_cert: build_7a1_r0_squeeze()?,
        },
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["a > 1", "b > 0", "b >= 1", "b <= 2*a - 1"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7A1} >= 4/(1 + 2*a + b)"))?,
        bound_cert: build_7a1_bound(1, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1"), ("y", "1"), ("z", "1"), ("w", "1")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
            ],
            equality_cert: build_7a1_r1_eq()?,
        },
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["a > 1", "b > 0", "b >= 2*a - 1"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7A1} >= 2/(1 + b)"))?,
        bound_cert: build_7a1_bound(2, None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "t"), ("z", "1"), ("w", "t")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_single_assume(3),
                cert_const_pos(1, 1),
                cert_single_assume(3),
            ],
            rate_k_expr: parse("1")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(1, 1),
            squeeze_cert: build_7a1_r2_squeeze()?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2],
        coverage_note: "Exhaustive K=3 chain split of b > 0 across 1 < 2*a - 1 (a > 1)".to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("b")?,
            thresholds: vec![parse("1")?, parse("2*a - 1")?],
            ordering_certs: vec![ord_cert],
        },
    })
}

// ---------- Theorem 7A2: 4-Var Cyclic Radical-Denominator Envelope (K = 3) ----------

const OBJ_7A2: &str = "x/(x + a*sqrt(y)*sqrt(w) + b*z) + y/(y + a*sqrt(z)*sqrt(x) + b*w) + z/(z + a*sqrt(w)*sqrt(y) + b*x) + w/(w + a*sqrt(x)*sqrt(z) + b*y)";

fn build_7a2_bound(regime: usize, loosen: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Global param assumptions: 0: a > 2, 1: a < 3, 2: b > 0.
    // Regime extra assumptions:
    //   R0: 3: b <= 3 - a; state: 4..=7: x,y,z,w > 0
    //   R1: 3: b >= 3 - a, 4: b <= a - 1; state: 5..=8: x,y,z,w > 0
    //   R2: 3: b >= a - 1; state: 4..=7: x,y,z,w > 0
    let b = L0Builder::new();
    let am2 = b.assume(0); // a - 2 > 0
    let three_ma = b.assume(1); // 3 - a > 0
    let b_p = b.assume(2); // b > 0
    let one = b.const_pos(1, 1);
    let two = b.const_pos(2, 1);
    let a_p = b.poly_id("a", Some(b.add(am2, two)), &[])?;
    let four_ma = b.poly_id("4 - a", Some(b.add(three_ma, one)), &[])?;

    let s_off = if regime == 1 { 5 } else { 4 };
    let x_p = b.assume(s_off);
    let y_p = b.assume(s_off + 1);
    let z_p = b.assume(s_off + 2);
    let w_p = b.assume(s_off + 3);

    // Lift u = sqrt(x), v = sqrt(y), r = sqrt(z), s = sqrt(w).
    let lu = b.add_lift("u", "x", x_p, 2)?;
    let lv = b.add_lift("v", "y", y_p, 2)?;
    let lr = b.add_lift("r", "z", z_p, 2)?;
    let ls = b.add_lift("s", "w", w_p, 2)?;
    let u_p = b.rad_nonneg(lu);
    let v_p = b.rad_nonneg(lv);
    let r_p = b.rad_nonneg(lr);
    let s_p = b.rad_nonneg(ls);
    let eq_u = b.rad_eq(lu);
    let eq_v = b.rad_eq(lv);
    let eq_r = b.rad_eq(lr);
    let eq_s = b.rad_eq(ls);

    let d_strs = [
        "x + a*v*s + b*z",
        "y + a*r*u + b*w",
        "z + a*s*v + b*x",
        "w + a*u*r + b*y",
    ];
    let d1 = b.sum_all(&[
        x_p,
        b.mul_pos(a_p, b.mul_pos(v_p, s_p)),
        b.mul_pos(b_p, z_p),
    ])?;
    let d2 = b.sum_all(&[
        y_p,
        b.mul_pos(a_p, b.mul_pos(r_p, u_p)),
        b.mul_pos(b_p, w_p),
    ])?;
    let d3 = b.sum_all(&[
        z_p,
        b.mul_pos(a_p, b.mul_pos(s_p, v_p)),
        b.mul_pos(b_p, x_p),
    ])?;
    let d4 = b.sum_all(&[
        w_p,
        b.mul_pos(a_p, b.mul_pos(u_p, r_p)),
        b.mul_pos(b_p, y_p),
    ])?;
    for (st_str, st_id) in d_strs.iter().zip([d1, d2, d3, d4]) {
        b.guard(st_str, st_id)?;
    }

    let ur = b.mul_pos(u_p, r_p);
    let vs = b.mul_pos(v_p, s_p);
    let sq_ur = b.square("u - r")?;
    let sq_vs = b.square("v - s")?;
    let sq_ab = b.square("u*r - v*s")?;
    let xz_p = b.add(x_p, z_p);
    let yw_p = b.add(y_p, w_p);

    // Helper: convert a polynomial identity from (u^2, v^2, r^2, s^2) to (x, y, z, w) using ideal.
    // Note: D = x*d1 + y*d2 + z*d3 + w*d4.
    let q_pos = b.sum_all(&[
        b.mul_pos(x_p, d1),
        b.mul_pos(y_p, d2),
        b.mul_pos(z_p, d3),
        b.mul_pos(w_p, d4),
    ])?;
    let p_pos = b.mul_pos(b.mul_pos(d1, d2), b.mul_pos(d3, d4));
    let q_str = format!(
        "x*({}) + y*({}) + z*({}) + w*({})",
        d_strs[0], d_strs[1], d_strs[2], d_strs[3]
    );
    let prod_d = format!(
        "({})*({})*({})*({})",
        d_strs[0], d_strs[1], d_strs[2], d_strs[3]
    );
    let num_sum = format!(
        "x*({})*({})*({}) + y*({})*({})*({}) + z*({})*({})*({}) + w*({})*({})*({})",
        d_strs[1],
        d_strs[2],
        d_strs[3],
        d_strs[0],
        d_strs[2],
        d_strs[3],
        d_strs[0],
        d_strs[1],
        d_strs[3],
        d_strs[0],
        d_strs[1],
        d_strs[2]
    );

    let (rhs_den_str, rhs_den_step, rhs_num, gap_in_xyzw, extra_pos_div) = match regime {
        0 => {
            // b <= 3 - a: (x+y+z+w)^2 - D = 2*X*Y + (4-a)*(X*B + Y*A) + 2*(1-b)*(A-B)^2 + 4*(3-a-b)*A*B
            let three_mab = b.assume(3); // 3 - a - b >= 0
            let one_mb = b.poly_id("1 - b", Some(b.add(three_mab, am2)), &[])?;
            let sos_u = b.sum_all(&[
                b.scale_nn(2, 1, b.mul_nn(sq_ur, sq_vs)),
                b.mul_nn(four_ma, b.add(b.mul_nn(sq_ur, vs), b.mul_nn(sq_vs, ur))),
                b.scale_nn(2, 1, b.mul_nn(one_mb, sq_ab)),
                b.scale_nn(4, 1, b.mul_nn(three_mab, b.mul_pos(ur, vs))),
            ])?;
            // Ideal conversion: replace u^2->x, v^2->y, r^2->z, s^2->w in (p+q)^2 - D!
            // In u,v,r,s: sos_u = (u^2+v^2+r^2+s^2)^2 - (u^2*(u^2+a*v*s+b*r^2) + ...)
            // Difference from (x+y+z+w)^2 - Q:
            // Let's write ideal coeffs explicitly!
            // Target = (x+y+z+w)^2 - (x*(x+a*v*s+b*z) + y*(y+a*r*u+b*w) + z*(z+a*s*v+b*x) + w*(w+a*u*r+b*y))
            // Wait: in (x,y,z,w,u,v,r,s):
            //   (x+y+z+w)^2 - Q = 2*(x+z)*(y+w) - a*((x+z)*v*s + (y+w)*u*r) + 2*(1-b)*(x*z + y*w)
            // And sos_u = 2*(u^2+r^2)*(v^2+s^2) - a*((u^2+r^2)*v*s + (v^2+s^2)*u*r) + 2*(1-b)*(u^2*r^2 + v^2*s^2)!
            // Difference (target - sos_u) =
            //   (u^2 - x)*(-2*(v^2+s^2) + a*v*s - 2*(1-b)*r^2)
            // + (r^2 - z)*(-2*(v^2+s^2) + a*v*s - 2*(1-b)*x)
            // + (v^2 - y)*(-2*(x+z) + a*u*r - 2*(1-b)*s^2)
            // + (s^2 - w)*(-2*(x+z) + a*u*r - 2*(1-b)*y)
            let gap_target = format!("(x + y + z + w)^2 - ({q_str})");
            let gap_xyzw = b.poly_id(
                &gap_target,
                Some(sos_u),
                &[
                    ("-2*(v^2 + s^2) + a*v*s - 2*(1 - b)*r^2", eq_u),
                    ("-2*(v^2 + s^2) + a*v*s - 2*(1 - b)*x", eq_r),
                    ("-2*(x + z) + a*u*r - 2*(1 - b)*s^2", eq_v),
                    ("-2*(x + z) + a*u*r - 2*(1 - b)*y", eq_s),
                ],
            )?;
            ("1", one, 1i64, gap_xyzw, None)
        }
        1 => {
            // 3 - a <= b <= a - 1:
            // 2*(a-2)*((1+a+b)*(x+y+z+w)^2 - 4*Q) = (a-1-b)*sos_low + (a+b-3)*sos_high
            let ab_m3 = b.assume(3); // b - (3 - a) >= 0
            let am1_mb = b.assume(4); // (a - 1) - b >= 0
            let d_rhs = b.sum_all(&[one, a_p, b_p])?;
            b.guard("1 + a + b", d_rhs)?;

            let sos_low = b.scale_nn(
                4,
                1,
                b.sum_all(&[
                    b.scale_nn(2, 1, b.mul_nn(sq_ur, sq_vs)),
                    b.mul_nn(four_ma, b.add(b.mul_nn(sq_ur, vs), b.mul_nn(sq_vs, ur))),
                    b.scale_nn(2, 1, b.mul_nn(am2, sq_ab)),
                ])?,
            );
            // Convert sos_low from u,v,r,s to x,y,z,w:
            // At b = 3 - a: 4*(2*(x+z)*(y+w) - a*((x+z)*v*s + (y+w)*u*r) + 2*(a-2)*(x*z + y*w))
            let low_target =
                "4*(2*(x + z)*(y + w) - a*((x + z)*v*s + (y + w)*u*r) + 2*(a - 2)*(x*z + y*w))";
            let low_xyzw = b.poly_id(
                low_target,
                Some(sos_low),
                &[
                    ("4*(-2*(v^2 + s^2) + a*v*s - 2*(a - 2)*r^2)", eq_u),
                    ("4*(-2*(v^2 + s^2) + a*v*s - 2*(a - 2)*x)", eq_r),
                    ("4*(-2*(x + z) + a*u*r - 2*(a - 2)*s^2)", eq_v),
                    ("4*(-2*(x + z) + a*u*r - 2*(a - 2)*y)", eq_s),
                ],
            )?;

            // sos_high directly in x,y,z,w,u,v,r,s!
            // 2*(a-2)*((x-z)^2 + (y-w)^2) + 2*a*((x+z)*(v-s)^2 + (y+w)*(u-r)^2)
            // Note (v-s)^2 = y + w - 2*v*s + (v^2-y) + (s^2-w)!
            let high_raw = b.add(
                b.scale_nn(
                    2,
                    1,
                    b.mul_nn(am2, b.add(b.square("x - z")?, b.square("y - w")?)),
                ),
                b.scale_nn(
                    2,
                    1,
                    b.mul_nn(a_p, b.add(b.mul_nn(xz_p, sq_vs), b.mul_nn(yw_p, sq_ur))),
                ),
            );
            let high_target = "2*(a - 2)*((x - z)^2 + (y - w)^2) + 2*a*((x + z)*(y + w - 2*v*s) + (y + w)*(x + z - 2*u*r))";
            let high_xyzw = b.poly_id(
                high_target,
                Some(high_raw),
                &[
                    ("-2*a*(y + w)", eq_u),
                    ("-2*a*(y + w)", eq_r),
                    ("-2*a*(x + z)", eq_v),
                    ("-2*a*(x + z)", eq_s),
                ],
            )?;

            let two_am2 = b.scale_pos(2, 1, am2);
            let combined = b.add(b.mul_nn(am1_mb, low_xyzw), b.mul_nn(ab_m3, high_xyzw));
            let gap_str = format!("(1 + a + b)*(x + y + z + w)^2 - 4*({q_str})");
            let scaled_gap = b.poly_id(&format!("(2*(a - 2))*({gap_str})"), Some(combined), &[])?;
            let gap_xyzw = b.div_pos(scaled_gap, two_am2, &gap_str)?;
            ("1 + a + b", d_rhs, 4i64, gap_xyzw, None::<usize>)
        }
        2 => {
            // b >= a - 1: (1+b)*(x+y+z+w)^2 - 2*Q = (b-1)*((x-z)^2+(y-w)^2)
            //   + a*((x+z)*(v-s)^2 + (y+w)*(u-r)^2) + 2*(b+1-a)*(x+z)*(y+w)
            let b_p1_ma = b.assume(3); // b - (a - 1) >= 0
            let bm1 = b.poly_id("b - 1", Some(b.add(b_p1_ma, am2)), &[])?;
            let d_rhs = b.add(one, b_p);
            b.guard("1 + b", d_rhs)?;
            let raw = b.sum_all(&[
                b.mul_nn(bm1, b.add(b.square("x - z")?, b.square("y - w")?)),
                b.mul_nn(a_p, b.add(b.mul_nn(xz_p, sq_vs), b.mul_nn(yw_p, sq_ur))),
                b.scale_nn(2, 1, b.mul_nn(b_p1_ma, b.mul_pos(xz_p, yw_p))),
            ])?;
            let gap_str = format!("(1 + b)*(x + y + z + w)^2 - 2*({q_str})");
            let gap_xyzw = b.poly_id(
                &gap_str,
                Some(raw),
                &[
                    ("-a*(y + w)", eq_u),
                    ("-a*(y + w)", eq_r),
                    ("-a*(x + z)", eq_v),
                    ("-a*(x + z)", eq_s),
                ],
            )?;
            ("1 + b", d_rhs, 2i64, gap_xyzw, None)
        }
        _ => return Err("invalid 7A2 regime".into()),
    };
    let _ = extra_pos_div;

    let cs = b.mul_nn(
        rhs_den_step,
        cs4_sos_step(&b, [x_p, y_p, z_p, w_p], [d1, d2, d3, d4], d_strs)?,
    );
    let total_prod = b.add(cs, b.mul_nn(p_pos, gap_in_xyzw));
    let core_str = if regime == 0 {
        format!("({num_sum}) - ({prod_d})")
    } else {
        format!("({num_sum})*({rhs_den_str}) - {rhs_num}*({prod_d})")
    };
    let q_times_core = b.poly_id(&format!("({q_str})*({core_str})"), Some(total_prod), &[])?;
    let core = b.div_pos(q_times_core, q_pos, &core_str)?;

    let concl = if let Some((en, ed)) = loosen {
        let loose = b.add(
            b.scale_nn(ed, 1, core),
            b.scale_pos(en, 1, b.mul_pos(rhs_den_step, p_pos)),
        );
        if regime == 0 {
            b.poly_id(
                &format!("{ed}*({core_str}) + {en}*({prod_d})"),
                Some(loose),
                &[],
            )?
        } else {
            b.poly_id(
                &format!("{ed}*({core_str}) + {en}*({rhs_den_str})*({prod_d})"),
                Some(loose),
                &[],
            )?
        }
    } else {
        core
    };
    Ok(b.build(concl))
}

fn build_7a2_r0_squeeze() -> DynResult<ProofCert> {
    // Curve (1, t^2, t^2, t^2), K = (b + 1)/b, q = 1, t_upper = 1.
    // Assumptions: 0: a > 2, 1: a < 3, 2: b > 0, 3: b <= 3 - a, 4: t > 0, 5: t <= 1.
    let b = L0Builder::new();
    let am2 = b.assume(0);
    let b_p = b.assume(2);
    let t_p = b.assume(4);
    let one_mt = b.assume(5); // 1 - t >= 0
    let one = b.const_pos(1, 1);
    let two = b.const_pos(2, 1);
    let a_p = b.poly_id("a", Some(b.add(am2, two)), &[])?;
    let one_pb = b.add(one, b_p);
    let one_pa = b.add(one, a_p);

    let (s1_pos, eq_s1) = lift_sqrt_one(&b, "s1")?;
    let (st_pos, eq_st) = lift_sqrt_t_sq(&b, "st", t_p)?;
    let t2 = b.mul_pos(t_p, t_p);

    // Denominators after substituting (1, t^2, t^2, t^2) and lifting sqrt(1)->s1, sqrt(t^2)->st:
    // d1: 1 + a*st*st + b*t^2
    // d2: t^2 + a*st*s1 + b*t^2
    // d3: t^2 + a*st*st + b*1
    // d4: t^2 + a*s1*st + b*t^2  (same poly as d2!)
    let d1 = b.sum_all(&[
        one,
        b.mul_pos(a_p, b.mul_pos(st_pos, st_pos)),
        b.mul_pos(b_p, t2),
    ])?;
    let d2 = b.sum_all(&[
        t2,
        b.mul_pos(a_p, b.mul_pos(st_pos, s1_pos)),
        b.mul_pos(b_p, t2),
    ])?;
    let d3 = b.sum_all(&[t2, b.mul_pos(a_p, b.mul_pos(st_pos, st_pos)), b_p])?;
    b.guard("1 + a*st*st + b*t^2", d1)?;
    b.guard("t^2 + a*st*s1 + b*t^2", d2)?;
    b.guard("t^2 + a*st*st + b*1", d3)?;
    b.guard("t^2 + a*s1*st + b*t^2", d2)?;
    b.guard("b", b_p)?;

    // In terms of t (modulo s1 = 1, st = t):
    // d1 = 1 + (a+b)*t^2, d2 = t*(a + (1+b)*t), d3 = b + (1+a)*t^2.
    // We prove: ((b+1)/b)*t - (P - 1) >= 0:
    //   (1 - 1/d1) + (t - 2*t^2/d2) + (t/b - t^2/d3) >= 0!
    let d1_t = b.add(one, b.mul_pos(b.add(a_p, b_p), t2));
    let d2_red = b.add(a_p, b.mul_pos(one_pb, t_p)); // d2 / t
    let d2_t = b.mul_pos(t_p, d2_red);
    let d3_t = b.add(b_p, b.mul_pos(one_pa, t2));

    // Term 1: (1 - 1/d1) = (a+b)*t^2 / d1
    let g1 = b.mul_pos(
        b.mul_pos(b.add(a_p, b_p), t2),
        b.mul_pos(b_p, b.mul_pos(d2_t, d3_t)),
    );
    // Term 2: (t - 2*t^2/d2) = t*(a-2 + (1+b)*t) / (a + (1+b)*t)
    // Multiply by b*d1_t*d2_t*d3_t -> t^2*(a-2+(1+b)*t)*b*d1_t*d3_t
    let g2 = b.mul_pos(
        b.mul_pos(t2, b.add(am2, b.mul_pos(one_pb, t_p))),
        b.mul_pos(b_p, b.mul_pos(d1_t, d3_t)),
    );
    // Term 3: (t/b - t^2/d3) = t*(b*(1-t) + (1+a)*t^2) / (b*d3_t)
    let g3 = b.mul_nn(
        b.mul_nn(t_p, b.add(b.mul_nn(b_p, one_mt), b.mul_pos(one_pa, t2))),
        b.mul_pos(d1_t, d2_t),
    );
    let core_t = b.sum_all(&[g1, g2, g3])?;

    // Rewrite numerator from (t) to (s1, st) using eq_s1: s1 - 1 = 0, eq_st: st - t = 0!
    // Target cleared numerator of: ((b + 1)/b)*t - (1/d1 + 2*t^2/d2 + t^2/d3 - 1) >= 0:
    // = (b + 1)*t*d1*d2*d3 - b*(d2*d3 + 2*t^2*d1*d3 + t^2*d1*d2 - d1*d2*d3)
    // = ((b + 1)*t + b)*d1*d2*d3 - b*(d2*d3 + 2*t^2*d1*d3 + t^2*d1*d2)
    // Let's factor difference using d1 - d1_t = a*(st+t)*(st-t), d2 - d2_t = a*(st*(s1-1) + (st-t)), d3 - d3_t = a*(st+t)*(st-t).
    let d1_s = "(1 + a*st*st + b*t^2)";
    let d2_s = "(t^2 + a*st*s1 + b*t^2)";
    let d3_s = "(t^2 + a*st*st + b*1)";
    let d1_ts = "(1 + (a + b)*t^2)";
    let d2_ts = "(t*(a + (1 + b)*t))";
    let d3_ts = "(b + (1 + a)*t^2)";
    // Wait: let's lift d1 = d1_t, d2 = d2_t, d3 = d3_t FIRST as Eq facts! That avoids writing giant ideal coeffs!
    let eq_d1 = b.poly_id(&format!("{d1_s} - {d1_ts}"), None, &[("a*(st + t)", eq_st)])?;
    let eq_d2 = b.poly_id(
        &format!("{d2_s} - {d2_ts}"),
        None,
        &[("a*st", eq_s1), ("a", eq_st)],
    )?;
    let eq_d3 = b.poly_id(&format!("{d3_s} - {d3_ts}"), None, &[("a*(st + t)", eq_st)])?;

    let target_t = format!(
        "((b + 1)*t + b)*{d1_ts}*{d2_ts}*{d3_ts} - b*({d2_ts}*{d3_ts} + 2*t^2*{d1_ts}*{d3_ts} + t^2*{d1_ts}*{d2_ts})"
    );
    let step_t = b.poly_id(&target_t, Some(core_t), &[])?;
    let target_s = format!(
        "((b + 1)*t + b)*{d1_s}*{d2_s}*{d3_s} - b*({d2_s}*{d3_s} + 2*t^2*{d1_s}*{d3_s} + t^2*{d1_s}*{d2_s})"
    );
    // Replace d1_ts->d1_s, d2_ts->d2_s, d3_ts->d3_s one by one!
    let c1 = format!("((b + 1)*t + b)*{d2_ts}*{d3_ts} - b*(2*t^2*{d3_ts} + t^2*{d2_ts})");
    let c2 = format!("((b + 1)*t + b)*{d1_s}*{d3_ts} - b*({d3_ts} + t^2*{d1_s})");
    let c3 = format!("((b + 1)*t + b)*{d1_s}*{d2_s} - b*({d2_s} + 2*t^2*{d1_s})");
    let step_s = b.poly_id(
        &target_s,
        Some(step_t),
        &[(&c1, eq_d1), (&c2, eq_d2), (&c3, eq_d3)],
    )?;
    let concl = b.mul_nn(d2, step_s);
    Ok(b.build(concl))
}

fn build_7a2_r2_squeeze() -> DynResult<ProofCert> {
    // Curve (1, t^2, 1, t^2), K = 1, q = 2, t_upper = 1.
    // Assumptions: 0: a > 2, 1: a < 3, 2: b > 0, 3: b >= a - 1, 4: t > 0, 5: t <= 1.
    let b = L0Builder::new();
    let am2 = b.assume(0);
    let b_p = b.assume(2);
    let t_p = b.assume(4);
    let one = b.const_pos(1, 1);
    let two = b.const_pos(2, 1);
    let a_p = b.poly_id("a", Some(b.add(am2, two)), &[])?;
    let one_pb = b.add(one, b_p);
    let t2 = b.mul_pos(t_p, t_p);

    let (s1_pos, eq_s1) = lift_sqrt_one(&b, "s1")?;
    let (st_pos, eq_st) = lift_sqrt_t_sq(&b, "st", t_p)?;

    let d1 = b.sum_all(&[one, b.mul_pos(a_p, b.mul_pos(st_pos, st_pos)), b_p])?;
    let d2 = b.sum_all(&[
        t2,
        b.mul_pos(a_p, b.mul_pos(s1_pos, s1_pos)),
        b.mul_pos(b_p, t2),
    ])?;
    b.guard("1 + a*st*st + b*1", d1)?;
    b.guard("t^2 + a*s1*s1 + b*t^2", d2)?;
    b.guard("1 + b", one_pb)?;

    let d1_t = b.add(one_pb, b.mul_pos(a_p, t2));
    let d2_t = b.add(a_p, b.mul_pos(one_pb, t2));
    // Gap: t^2 - (2/d1 + 2*t^2/d2 - 2/(1+b)) = (2/(1+b) - 2/d1) + (t^2 - 2*t^2/d2)
    let g1 = b.scale_pos(2, 1, b.mul_pos(a_p, b.mul_pos(t2, d2_t)));
    let g2 = b.mul_pos(
        b.mul_pos(t2, b.add(am2, b.mul_pos(one_pb, t2))),
        b.mul_pos(one_pb, d1_t),
    );
    let core_t = b.add(g1, g2);

    let d1_s = "(1 + a*st*st + b*1)";
    let d2_s = "(t^2 + a*s1*s1 + b*t^2)";
    let d1_ts = "(1 + b + a*t^2)";
    let d2_ts = "(a + (1 + b)*t^2)";
    let eq_d1 = b.poly_id(&format!("{d1_s} - {d1_ts}"), None, &[("a*(st + t)", eq_st)])?;
    let eq_d2 = b.poly_id(&format!("{d2_s} - {d2_ts}"), None, &[("a*(s1 + 1)", eq_s1)])?;

    let target_t =
        format!("(t^2*(1 + b) + 2)*{d1_ts}*{d2_ts} - (1 + b)*(2*{d2_ts} + 2*t^2*{d1_ts})");
    let step_t = b.poly_id(&target_t, Some(core_t), &[])?;
    let target_s = format!("(t^2*(1 + b) + 2)*{d1_s}*{d2_s} - (1 + b)*(2*{d2_s} + 2*t^2*{d1_s})");
    let c1 = format!("(t^2*(1 + b) + 2)*{d2_ts} - (1 + b)*2*t^2");
    let c2 = format!("(t^2*(1 + b) + 2)*{d1_s} - (1 + b)*2");
    let step_s = b.poly_id(&target_s, Some(step_t), &[(&c1, eq_d1), (&c2, eq_d2)])?;
    let concl = b.mul_nn(b.mul_pos(d1, d2), step_s);
    Ok(b.build(concl))
}

fn build_7a2_r1_eq() -> DynResult<ProofCert> {
    // Attained at (1, 1, 1, 1) under a > 2, a < 3, b > 0, b >= 3 - a, b <= a - 1.
    let b = L0Builder::new();
    let am2 = b.assume(0);
    let b_p = b.assume(2);
    let one = b.const_pos(1, 1);
    let two = b.const_pos(2, 1);
    let a_p = b.poly_id("a", Some(b.add(am2, two)), &[])?;
    let (s1_pos, eq_s1) = lift_sqrt_one(&b, "s1")?;
    let d1 = b.sum_all(&[one, b.mul_pos(a_p, b.mul_pos(s1_pos, s1_pos)), b_p])?;
    let d_rhs = b.sum_all(&[one, a_p, b_p])?;
    b.guard("1 + a*s1*s1 + b*1", d1)?;
    b.guard("1 + a + b", d_rhs)?;
    // Numerator: 4*(1 + a + b) - 4*(1 + a*s1*s1 + b) = -4*a*(s1 + 1)*(s1 - 1) = 0!
    let eq = b.poly_id(
        "4*(1 + a + b) - 4*(1 + a*s1*s1 + b*1)",
        None,
        &[("-4*a*(s1 + 1)", eq_s1)],
    )?;
    Ok(b.build(eq))
}

fn build_7a2_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["a".to_string(), "b".to_string()];
    let global_param_assumptions = parse_rels(&["a > 2", "a < 3", "b > 0"])?;
    let vars = vec![
        "x".to_string(),
        "y".to_string(),
        "z".to_string(),
        "w".to_string(),
    ];
    let state_assumptions = parse_rels(&["x > 0", "y > 0", "z > 0", "w > 0"])?;

    // Ordering cert: 3 - a <= a - 1 under a > 2, a < 3, b > 0.
    let ord_b = L0Builder::new();
    let am2 = ord_b.assume(0);
    let ord_c = ord_b.poly_id("(a - 1) - (3 - a)", Some(ord_b.scale_pos(2, 1, am2)), &[])?;
    let ord_cert = ord_b.build(ord_c);

    // Rate positivity cert for K = (b + 1)/b > 0 under a > 2, a < 3, b > 0, b <= 3 - a.
    let k0_b = L0Builder::new();
    let bp0 = k0_b.assume(2);
    k0_b.guard("b", bp0)?;
    let bp1 = k0_b.add(bp0, k0_b.const_pos(1, 1));
    let k0_cert = k0_b.build(bp1);

    // Curve feasibility cert for t^2 > 0 (t_pos at index 4).
    let t2_feas = || {
        let b = L0Builder::new();
        let tp = b.assume(4);
        let t2 = b.mul_pos(tp, tp);
        b.build(t2)
    };

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["a > 2", "a < 3", "b > 0", "b <= 3 - a"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7A2} >= 1"))?,
        bound_cert: build_7a2_bound(0, None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "t^2"), ("z", "t^2"), ("w", "t^2")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![cert_const_pos(1, 1), t2_feas(), t2_feas(), t2_feas()],
            rate_k_expr: parse("(b + 1)/b")?,
            rate_power_q: 1,
            k_pos_cert: k0_cert,
            squeeze_cert: build_7a2_r0_squeeze()?,
        },
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["a > 2", "a < 3", "b > 0", "b >= 3 - a", "b <= a - 1"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7A2} >= 4/(1 + a + b)"))?,
        bound_cert: build_7a2_bound(1, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1"), ("y", "1"), ("z", "1"), ("w", "1")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
            ],
            equality_cert: build_7a2_r1_eq()?,
        },
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["a > 2", "a < 3", "b > 0", "b >= a - 1"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7A2} >= 2/(1 + b)"))?,
        bound_cert: build_7a2_bound(2, None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "t^2"), ("z", "1"), ("w", "t^2")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                t2_feas(),
                cert_const_pos(1, 1),
                t2_feas(),
            ],
            rate_k_expr: parse("1")?,
            rate_power_q: 2,
            k_pos_cert: cert_const_pos(1, 1),
            squeeze_cert: build_7a2_r2_squeeze()?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2],
        coverage_note:
            "Exhaustive K=3 chain split of b > 0 across symbolic 3 - a < a - 1 (2 < a < 3)"
                .to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("b")?,
            thresholds: vec![parse("3 - a")?, parse("a - 1")?],
            ordering_certs: vec![ord_cert],
        },
    })
}

// ============================================================================
// Section 3: Family 7B — 3-Variable Multi-Phase Radical & Rational (K = 3)
// ============================================================================

const OBJ_7B1: &str = "x/(x + a*(y + z) - b*sqrt(y)*sqrt(z)) + y/(y + a*(z + x) - b*sqrt(z)*sqrt(x)) + z/(z + a*(x + y) - b*sqrt(x)*sqrt(y))";

fn build_7b1_bound(regime: usize, loosen: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Global param assumptions: 0: b > 0, 1: b < 2, 2: 2*a > b.
    // Regime extra assumptions:
    //   R0: 3: a <= 1; state: 4..=6: x,y,z > 0
    //   R1: 3: a >= 1, 4: a <= 1 + 2*b; state: 5..=7: x,y,z > 0
    //   R2: 3: a >= 1 + 2*b; state: 4..=6: x,y,z > 0
    let b = L0Builder::new();
    let b_p = b.assume(0); // b > 0
    let twoa_mb = b.assume(2); // 2*a - b > 0
    let one = b.const_pos(1, 1);
    let a_p = b.poly_id("a", Some(b.scale_pos(1, 2, b.add(twoa_mb, b_p))), &[])?;

    let s_off = if regime == 1 { 5 } else { 4 };
    let x_p = b.assume(s_off);
    let y_p = b.assume(s_off + 1);
    let z_p = b.assume(s_off + 2);

    let lu = b.add_lift("u", "x", x_p, 2)?;
    let lv = b.add_lift("v", "y", y_p, 2)?;
    let lw = b.add_lift("w", "z", z_p, 2)?;
    let u_p = b.rad_nonneg(lu);
    let v_p = b.rad_nonneg(lv);
    let w_p = b.rad_nonneg(lw);
    let eq_u = b.rad_eq(lu);
    let eq_v = b.rad_eq(lv);
    let eq_w = b.rad_eq(lw);

    // Denominator positivity: x + a*(y+z) - b*v*w = x + a*(v-w)^2 + (2*a - b)*v*w (mod v^2=y, w^2=z)!
    let d_strs = [
        "x + a*(y + z) - b*v*w",
        "y + a*(z + x) - b*w*u",
        "z + a*(x + y) - b*u*v",
    ];
    let d1_raw = b.sum_all(&[
        x_p,
        b.mul_nn(a_p, b.square("v - w")?),
        b.mul_pos(twoa_mb, b.mul_pos(v_p, w_p)),
    ])?;
    let d1 = b.poly_id(d_strs[0], Some(d1_raw), &[("-a", eq_v), ("-a", eq_w)])?;
    let d2_raw = b.sum_all(&[
        y_p,
        b.mul_nn(a_p, b.square("w - u")?),
        b.mul_pos(twoa_mb, b.mul_pos(w_p, u_p)),
    ])?;
    let d2 = b.poly_id(d_strs[1], Some(d2_raw), &[("-a", eq_w), ("-a", eq_u)])?;
    let d3_raw = b.sum_all(&[
        z_p,
        b.mul_nn(a_p, b.square("u - v")?),
        b.mul_pos(twoa_mb, b.mul_pos(u_p, v_p)),
    ])?;
    let d3 = b.poly_id(d_strs[2], Some(d3_raw), &[("-a", eq_u), ("-a", eq_v)])?;
    for (s, st) in d_strs.iter().zip([d1, d2, d3]) {
        b.guard(s, st)?;
    }

    let q_pos = b.sum_all(&[b.mul_pos(x_p, d1), b.mul_pos(y_p, d2), b.mul_pos(z_p, d3)])?;
    let p_pos = b.mul_pos(d1, b.mul_pos(d2, d3));
    let q_str = format!("x*({}) + y*({}) + z*({})", d_strs[0], d_strs[1], d_strs[2]);
    let prod_d = format!("({})*({})*({})", d_strs[0], d_strs[1], d_strs[2]);
    let num_sum = format!(
        "x*({})*({}) + y*({})*({}) + z*({})*({})",
        d_strs[1], d_strs[2], d_strs[2], d_strs[0], d_strs[0], d_strs[1]
    );

    // K(u,v,w) = 1/2*sum(u-v)^2*(u+v-w)^2 + sum u*v*(u-v)^2
    //          = (u^2+v^2+w^2)^2 - 4*(u^2*v^2+v^2*w^2+w^2*u^2) + u*v*w*(u+v+w)
    // In (x,y,z,u,v,w): K_xyz = (x+y+z)^2 - 4*(x*y+y*z+z*x) + u*v*w*(u+v+w).
    let build_k_xyz = || -> DynResult<usize> {
        let c_sum = b.sum_all(&[
            b.square("(u - v)*(u + v - w)")?,
            b.square("(v - w)*(v + w - u)")?,
            b.square("(w - u)*(w + u - v)")?,
        ])?;
        let b_sum = b.sum_all(&[
            b.mul_nn(b.mul_pos(u_p, v_p), b.square("u - v")?),
            b.mul_nn(b.mul_pos(v_p, w_p), b.square("v - w")?),
            b.mul_nn(b.mul_pos(w_p, u_p), b.square("w - u")?),
        ])?;
        let k_u = b.add(b.scale_nn(1, 2, c_sum), b_sum);
        // k_u = u^4 + v^4 + w^4 - 2*(u^2*v^2 + v^2*w^2 + w^2*u^2) + u*v*w*(u+v+w)
        // k_xyz = x^2 + y^2 + z^2 - 2*(x*y + y*z + z*x) + u*v*w*(u+v+w)
        // k_xyz - k_u = -(u^2 - x)*(u^2 + x - 2*v^2 - 2*w^2) - (v^2 - y)*(v^2 + y - 2*x - 2*w^2) - (w^2 - z)*(w^2 + z - 2*x - 2*y)
        b.poly_id(
            "(x + y + z)^2 - 4*(x*y + y*z + z*x) + u*v*w*(u + v + w)",
            Some(k_u),
            &[
                ("-(u^2 + x - 2*v^2 - 2*w^2)", eq_u),
                ("-(v^2 + y - 2*x - 2*w^2)", eq_v),
                ("-(w^2 + z - 2*x - 2*y)", eq_w),
            ],
        )
    };

    let uvw_sum = b.mul_pos(
        b.mul_pos(u_p, b.mul_pos(v_p, w_p)),
        b.sum_all(&[u_p, v_p, w_p])?,
    );

    let (rhs_den_str, rhs_den_step, rhs_num, gap_step) = match regime {
        0 => {
            // a <= 1: (x+y+z)^2 - Q = 2*(1-a)*(x*y+y*z+z*x) + b*u*v*w*(u+v+w) >= 0
            let one_ma = b.assume(3); // 1 - a >= 0
            let e2 = b.sum_all(&[
                b.mul_pos(x_p, y_p),
                b.mul_pos(y_p, z_p),
                b.mul_pos(z_p, x_p),
            ])?;
            let g_raw = b.add(
                b.scale_nn(2, 1, b.mul_nn(one_ma, e2)),
                b.mul_pos(b_p, uvw_sum),
            );
            // Note: u*v*w*(u+v+w) = u^2*v*w + v^2*w*u + w^2*u*v, convert to x*v*w + y*w*u + z*u*v!
            let gap = b.poly_id(
                &format!("(x + y + z)^2 - ({q_str})"),
                Some(g_raw),
                &[("-b*v*w", eq_u), ("-b*w*u", eq_v), ("-b*u*v", eq_w)],
            )?;
            ("1", one, 1i64, gap)
        }
        1 => {
            // 1 <= a <= 1 + 2*b:
            // (1 + a)*(x+y+z)^2 - 2*Q = (a - 1)*K_xyz + (1 + 2*b - a)*u*v*w*(u+v+w) >= 0
            let am1 = b.assume(3); // a - 1 >= 0
            let rem = b.assume(4); // 1 + 2*b - a >= 0
            let d_rhs = b.add(one, a_p);
            b.guard("1 + a", d_rhs)?;
            let k_xyz = build_k_xyz()?;
            let g_raw = b.add(b.mul_nn(am1, k_xyz), b.mul_nn(rem, uvw_sum));
            // Coeff of u*v*w*(u+v+w) in g_raw is (a - 1) + (1 + 2*b - a) = 2*b!
            // Convert 2*b*(u^2*v*w + v^2*w*u + w^2*u*v) -> 2*b*(x*v*w + y*w*u + z*u*v):
            let gap = b.poly_id(
                &format!("(1 + a)*(x + y + z)^2 - 2*({q_str})"),
                Some(g_raw),
                &[("-2*b*v*w", eq_u), ("-2*b*w*u", eq_v), ("-2*b*u*v", eq_w)],
            )?;
            ("1 + a", d_rhs, 2i64, gap)
        }
        2 => {
            // a >= 1 + 2*b:
            // (1 + 2*a - b)*(x+y+z)^2 - 3*Q = (a - 1 - 2*b)*((x-y)^2+(y-z)^2+(z-x)^2) + 3*b*K_xyz >= 0
            let a_m1_m2b = b.assume(3); // a - 1 - 2*b >= 0
            let d_rhs = b.poly_id("1 + 2*a - b", Some(b.add(one, twoa_mb)), &[])?;
            b.guard("1 + 2*a - b", d_rhs)?;
            let k_xyz = build_k_xyz()?;
            let sym_sq =
                b.sum_all(&[b.square("x - y")?, b.square("y - z")?, b.square("z - x")?])?;
            let g_raw = b.add(
                b.mul_nn(a_m1_m2b, sym_sq),
                b.scale_nn(3, 1, b.mul_nn(b_p, k_xyz)),
            );
            let gap = b.poly_id(
                &format!("(1 + 2*a - b)*(x + y + z)^2 - 3*({q_str})"),
                Some(g_raw),
                &[("-3*b*v*w", eq_u), ("-3*b*w*u", eq_v), ("-3*b*u*v", eq_w)],
            )?;
            ("1 + 2*a - b", d_rhs, 3i64, gap)
        }
        _ => return Err("invalid 7B1 regime".into()),
    };

    let cs = b.mul_nn(
        rhs_den_step,
        cs3_sos_step(&b, [x_p, y_p, z_p], [d1, d2, d3], d_strs)?,
    );
    let total_prod = b.add(cs, b.mul_nn(p_pos, gap_step));
    let core_str = if regime == 0 {
        format!("({num_sum}) - ({prod_d})")
    } else {
        format!("({num_sum})*({rhs_den_str}) - {rhs_num}*({prod_d})")
    };
    let q_times_core = b.poly_id(&format!("({q_str})*({core_str})"), Some(total_prod), &[])?;
    let core = b.div_pos(q_times_core, q_pos, &core_str)?;

    let concl = if let Some((en, ed)) = loosen {
        let loose = b.add(
            b.scale_nn(ed, 1, core),
            b.scale_pos(en, 1, b.mul_pos(rhs_den_step, p_pos)),
        );
        if regime == 0 {
            b.poly_id(
                &format!("{ed}*({core_str}) + {en}*({prod_d})"),
                Some(loose),
                &[],
            )?
        } else {
            b.poly_id(
                &format!("{ed}*({core_str}) + {en}*({rhs_den_str})*({prod_d})"),
                Some(loose),
                &[],
            )?
        }
    } else {
        core
    };
    Ok(b.build(concl))
}

fn build_7b1_r0_squeeze() -> DynResult<ProofCert> {
    // Curve (1, t^2, t^2), K = 2/(2*a - b), q = 1, t_upper = 1.
    // Assumptions: 0: b > 0, 1: b < 2, 2: 2*a > b, 3: a <= 1, 4: t > 0, 5: t <= 1.
    let b = L0Builder::new();
    let b_p = b.assume(0);
    let twoa_mb = b.assume(2);
    let t_p = b.assume(4);
    let one = b.const_pos(1, 1);
    let a_p = b.poly_id("a", Some(b.scale_pos(1, 2, b.add(twoa_mb, b_p))), &[])?;
    let t2 = b.mul_pos(t_p, t_p);

    let (s1_pos, eq_s1) = lift_sqrt_one(&b, "s1")?;
    let (st_pos, eq_st) = lift_sqrt_t_sq(&b, "st", t_p)?;

    // d1 = 1 + a*(t^2 + t^2) - b*st*st = 1 + (2*a - b)*t^2 (mod st = t)
    // d2 = t^2 + a*(t^2 + 1) - b*st*s1 = t^2 + a*(1 - t)^2 + (2*a - b)*t (mod s1=1, st=t)
    let d1_t = b.add(one, b.mul_pos(twoa_mb, t2));
    let d2_t = b.sum_all(&[
        t2,
        b.mul_nn(a_p, b.square("1 - t")?),
        b.mul_pos(twoa_mb, t_p),
    ])?;
    let d1_s = "(1 + a*(t^2 + t^2) - b*st*st)";
    let d2_s = "(t^2 + a*(t^2 + 1) - b*st*s1)";
    let d1_ts = "(1 + (2*a - b)*t^2)";
    let d2_ts = "(t^2 + a*(1 + t^2) - b*t)";
    let eq_d1 = b.poly_id(
        &format!("{d1_s} - {d1_ts}"),
        None,
        &[("-b*(st + t)", eq_st)],
    )?;
    let eq_d2 = b.poly_id(
        &format!("{d2_s} - {d2_ts}"),
        None,
        &[("-b*st", eq_s1), ("-b", eq_st)],
    )?;
    let d1 = b.poly_id(d1_s, Some(d1_t), &[("1", eq_d1)])?;
    let d2 = b.poly_id(d2_s, Some(d2_t), &[("1", eq_d2)])?;
    let _ = (s1_pos, st_pos);
    b.guard("1 + a*(t^2 + t^2) - b*st*st", d1)?;
    b.guard("t^2 + a*(t^2 + 1) - b*st*s1", d2)?;
    b.guard("t^2 + a*(1 + t^2) - b*s1*st", d2)?;
    b.guard("2*a - b", twoa_mb)?;

    // Gap: 2*t/(2*a - b) - (1/d1 + 2*t^2/d2 - 1) = (1 - 1/d1) + (2*t/(2a-b) - 2*t^2/d2)
    //   1 - 1/d1 = (2a-b)*t^2 / d1
    //   2*t/(2a-b) - 2*t^2/d2 = 2*t*(t^2 + a*(1-t)^2) / ((2a-b)*d2)
    let g1 = b.mul_pos(b.mul_pos(twoa_mb, twoa_mb), b.mul_pos(t2, d2_t));
    let g2 = b.scale_nn(
        2,
        1,
        b.mul_nn(
            b.mul_pos(t_p, b.add(t2, b.mul_nn(a_p, b.square("1 - t")?))),
            d1_t,
        ),
    );
    let core_t = b.add(g1, g2);

    let target_t =
        format!("(2*t + (2*a - b))*{d1_ts}*{d2_ts} - (2*a - b)*({d2_ts} + 2*t^2*{d1_ts})");
    let step_t = b.poly_id(&target_t, Some(core_t), &[])?;
    let target_s = format!("(2*t + (2*a - b))*{d1_s}*{d2_s} - (2*a - b)*({d2_s} + 2*t^2*{d1_s})");
    let c1 = format!("(2*t + (2*a - b))*{d2_ts} - (2*a - b)*2*t^2");
    let c2 = format!("(2*t + (2*a - b))*{d1_s} - (2*a - b)");
    let step_s = b.poly_id(&target_s, Some(step_t), &[(&c1, eq_d1), (&c2, eq_d2)])?;
    let concl = b.mul_nn(d2, step_s);
    Ok(b.build(concl))
}

fn build_7b1_r1_squeeze() -> DynResult<ProofCert> {
    // Curve (1, 1, t^2), K = 2 + 1/(2*a - b) = (4*a - 2*b + 1)/(2*a - b), q = 1, t_upper = 1.
    // Assumptions: 0: b > 0, 1: b < 2, 2: 2*a > b, 3: a >= 1, 4: a <= 1 + 2*b, 5: t > 0, 6: t <= 1.
    let b = L0Builder::new();
    let b_p = b.assume(0);
    let two_mb = b.assume(1); // 2 - b > 0
    let twoa_mb = b.assume(2);
    let am1 = b.assume(3); // a - 1 >= 0
    let t_p = b.assume(5);
    let one_mt = b.assume(6); // 1 - t >= 0
    let one = b.const_pos(1, 1);
    let a_p = b.poly_id("a", Some(b.scale_pos(1, 2, b.add(twoa_mb, b_p))), &[])?;
    let one_pa = b.add(one, a_p);
    let t2 = b.mul_pos(t_p, t_p);

    let (s1_pos, eq_s1) = lift_sqrt_one(&b, "s1")?;
    let (st_pos, eq_st) = lift_sqrt_t_sq(&b, "st", t_p)?;
    let _ = (s1_pos, st_pos);

    // d1 = 1 + a*(1 + t^2) - b*s1*st = 1 + a*(1 - t)^2 + (2*a - b)*t (mod s1=1, st=t)
    // d3 = t^2 + a*(1 + 1) - b*s1*s1 = t^2 + (2*a - b) (mod s1=1)
    let d1_t = b.sum_all(&[
        one,
        b.mul_nn(a_p, b.square("1 - t")?),
        b.mul_pos(twoa_mb, t_p),
    ])?;
    let d3_t = b.add(t2, twoa_mb);
    let d1_s = "(1 + a*(1 + t^2) - b*s1*st)";
    let d3_s = "(t^2 + a*(1 + 1) - b*s1*s1)";
    let d1_ts = "(1 + a + a*t^2 - b*t)";
    let d3_ts = "(t^2 + 2*a - b)";
    let eq_d1 = b.poly_id(
        &format!("{d1_s} - {d1_ts}"),
        None,
        &[("-b*st", eq_s1), ("-b", eq_st)],
    )?;
    let eq_d3 = b.poly_id(
        &format!("{d3_s} - {d3_ts}"),
        None,
        &[("-b*(s1 + 1)", eq_s1)],
    )?;
    let d1 = b.poly_id(d1_s, Some(d1_t), &[("1", eq_d1)])?;
    let d3 = b.poly_id(d3_s, Some(d3_t), &[("1", eq_d3)])?;
    b.guard("1 + a*(1 + t^2) - b*s1*st", d1)?;
    b.guard("1 + a*(t^2 + 1) - b*st*s1", d1)?;
    b.guard("t^2 + a*(1 + 1) - b*s1*s1", d3)?;
    b.guard("1 + a", one_pa)?;
    b.guard("2*a - b", twoa_mb)?;

    // Part A: 2*t - (2/d1 - 2/(1+a)) >= 0:
    //   2*t*(1+a)*d1_t - 2*(b*t - a*t^2) = 2*t*((1+a)*(a*(1-t)^2 + (2*a-b)*t) + (a-1) + (2-b) + a*t)
    let inner_a = b.sum_all(&[
        b.mul_nn(
            one_pa,
            b.add(b.mul_nn(a_p, b.square("1 - t")?), b.mul_pos(twoa_mb, t_p)),
        ),
        am1,
        two_mb,
        b.mul_pos(a_p, t_p),
    ])?;
    let part_a = b.scale_nn(
        2,
        1,
        b.mul_nn(b.mul_pos(t_p, inner_a), b.mul_pos(twoa_mb, d3_t)),
    );
    // Part B: t/(2*a-b) - t^2/d3_t = t*((2*a-b)*(1-t) + t^2) / ((2*a-b)*d3_t)
    let part_b = b.mul_nn(
        b.mul_nn(t_p, b.add(b.mul_nn(twoa_mb, one_mt), t2)),
        b.mul_pos(one_pa, d1_t),
    );
    let core_t = b.add(part_a, part_b);

    let target_t = format!(
        "(4*a - 2*b + 1)*t*(1 + a)*{d1_ts}*{d3_ts} - (2*a - b)*((2*{d3_ts} + t^2*{d1_ts})*(1 + a) - 2*{d1_ts}*{d3_ts})"
    );
    let step_t = b.poly_id(&target_t, Some(core_t), &[])?;
    let target_s = format!(
        "(4*a - 2*b + 1)*t*(1 + a)*{d1_s}*{d3_s} - (2*a - b)*((2*{d3_s} + t^2*{d1_s})*(1 + a) - 2*{d1_s}*{d3_s})"
    );
    let c1 = format!("(4*a - 2*b + 1)*t*(1 + a)*{d3_ts} - (2*a - b)*(t^2*(1 + a) - 2*{d3_ts})");
    let c3 = format!("(4*a - 2*b + 1)*t*(1 + a)*{d1_s} - (2*a - b)*(2*(1 + a) - 2*{d1_s})");
    let concl = b.poly_id(&target_s, Some(step_t), &[(&c1, eq_d1), (&c3, eq_d3)])?;
    Ok(b.build(concl))
}

fn build_7b1_r2_eq() -> DynResult<ProofCert> {
    // Attained at (1, 1, 1) under b > 0, b < 2, 2*a > b, a >= 1 + 2*b.
    let b = L0Builder::new();
    let twoa_mb = b.assume(2);
    let one = b.const_pos(1, 1);
    let (s1_pos, eq_s1) = lift_sqrt_one(&b, "s1")?;
    let _ = s1_pos;
    let d_rhs = b.poly_id("1 + 2*a - b", Some(b.add(one, twoa_mb)), &[])?;
    let d1 = b.poly_id(
        "1 + a*(1 + 1) - b*s1*s1",
        Some(d_rhs),
        &[("-b*(s1 + 1)", eq_s1)],
    )?;
    b.guard("1 + a*(1 + 1) - b*s1*s1", d1)?;
    b.guard("1 + 2*a - b", d_rhs)?;
    let eq = b.poly_id(
        "3*(1 + 2*a - b) - 3*(1 + a*(1 + 1) - b*s1*s1)",
        None,
        &[("3*b*(s1 + 1)", eq_s1)],
    )?;
    Ok(b.build(eq))
}

fn build_7b1_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["a".to_string(), "b".to_string()];
    let global_param_assumptions = parse_rels(&["b > 0", "b < 2", "2*a > b"])?;
    let vars = vec!["x".to_string(), "y".to_string(), "z".to_string()];
    let state_assumptions = parse_rels(&["x > 0", "y > 0", "z > 0"])?;

    // Ordering cert: 1 <= 1 + 2*b under b > 0, b < 2, 2*a > b.
    let ord_b = L0Builder::new();
    let bp = ord_b.assume(0);
    let ord_c = ord_b.poly_id("(1 + 2*b) - 1", Some(ord_b.scale_pos(2, 1, bp)), &[])?;
    let ord_cert = ord_b.build(ord_c);

    // K0 = 2/(2*a - b) > 0
    let k0_b = L0Builder::new();
    let tab0 = k0_b.assume(2);
    k0_b.guard("2*a - b", tab0)?;
    let two_k0 = k0_b.const_pos(2, 1);
    let k0_cert = k0_b.build(two_k0);

    // K1 = (4*a - 2*b + 1)/(2*a - b) > 0
    let k1_b = L0Builder::new();
    let tab1 = k1_b.assume(2);
    k1_b.guard("2*a - b", tab1)?;
    let num1 = k1_b.poly_id(
        "4*a - 2*b + 1",
        Some(k1_b.add(k1_b.scale_pos(2, 1, tab1), k1_b.const_pos(1, 1))),
        &[],
    )?;
    let k1_cert = k1_b.build(num1);

    let t2_feas = |t_idx: usize| {
        let b = L0Builder::new();
        let tp = b.assume(t_idx);
        let t2 = b.mul_pos(tp, tp);
        b.build(t2)
    };

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "b < 2", "2*a > b", "a <= 1"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7B1} >= 1"))?,
        bound_cert: build_7b1_bound(0, None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "t^2"), ("z", "t^2")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![cert_const_pos(1, 1), t2_feas(4), t2_feas(4)],
            rate_k_expr: parse("2/(2*a - b)")?,
            rate_power_q: 1,
            k_pos_cert: k0_cert,
            squeeze_cert: build_7b1_r0_squeeze()?,
        },
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "b < 2", "2*a > b", "a >= 1", "a <= 1 + 2*b"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7B1} >= 2/(1 + a)"))?,
        bound_cert: build_7b1_bound(1, None)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "1"), ("z", "t^2")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![cert_const_pos(1, 1), cert_const_pos(1, 1), t2_feas(5)],
            rate_k_expr: parse("(4*a - 2*b + 1)/(2*a - b)")?,
            rate_power_q: 1,
            k_pos_cert: k1_cert,
            squeeze_cert: build_7b1_r1_squeeze()?,
        },
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "b < 2", "2*a > b", "a >= 1 + 2*b"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7B1} >= 3/(1 + 2*a - b)"))?,
        bound_cert: build_7b1_bound(2, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1"), ("y", "1"), ("z", "1")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
            ],
            equality_cert: build_7b1_r2_eq()?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2],
        coverage_note: "Exhaustive K=3 chain split of a across 1 < 1 + 2*b (0 < b < 2, 2*a > b)"
            .to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("a")?,
            thresholds: vec![parse("1")?, parse("1 + 2*b")?],
            ordering_certs: vec![ord_cert],
        },
    })
}

// ---------- Theorem 7B2: 3-Var Symmetric Rational Envelope (K = 3) ----------

const OBJ_7B2: &str =
    "(y + z)^2/(c*x^2 + (y + z)^2) + (z + x)^2/(c*y^2 + (z + x)^2) + (x + y)^2/(c*z^2 + (x + y)^2)";

type BwR3Row = ((u32, u32, u32), &'static [(u32, i64)]);
type BwR2Row = ((u32, u32, u32), &'static [(u32, u32, i64)]);

/// Exact positive-integer Buffalo-Way table for 7B2 Regime 3 (`c >= 5`, `d = c - 5 >= 0`).
/// Entries: `((iz, iu, iv), &[(d_pow, coeff), ...])` where `hi = lo + u + v`, `mid = lo + u`.
const TABLE_7B2_R3: &[BwR3Row] = &[
    ((0, 0, 6), &[(0, 30), (1, 16), (2, 2)]),
    ((0, 1, 5), &[(0, 240), (1, 128), (2, 16)]),
    ((0, 2, 4), &[(0, 720), (1, 414), (2, 59), (3, 1)]),
    ((0, 3, 3), &[(0, 960), (1, 692), (2, 130), (3, 6)]),
    ((0, 4, 2), &[(0, 480), (1, 646), (2, 175), (3, 13)]),
    ((0, 5, 1), &[(1, 360), (2, 132), (3, 12)]),
    ((0, 6, 0), &[(1, 120), (2, 44), (3, 4)]),
    ((1, 0, 5), &[(0, 300), (1, 160), (2, 20)]),
    ((1, 1, 4), &[(0, 1890), (1, 1058), (2, 146), (3, 2)]),
    ((1, 2, 3), &[(0, 4230), (1, 2726), (2, 466), (3, 18)]),
    ((1, 3, 2), &[(0, 4020), (1, 3524), (2, 804), (3, 52)]),
    ((1, 4, 1), &[(0, 1800), (1, 2560), (2, 740), (3, 60)]),
    ((1, 5, 0), &[(0, 720), (1, 1024), (2, 296), (3, 24)]),
    ((2, 0, 4), &[(0, 1140), (1, 658), (2, 96), (3, 2)]),
    ((2, 1, 3), &[(0, 5610), (1, 3482), (2, 582), (3, 22)]),
    ((2, 2, 2), &[(0, 8190), (1, 6108), (2, 1254), (3, 72)]),
    ((2, 3, 1), &[(0, 5160), (1, 5252), (2, 1344), (3, 100)]),
    ((2, 4, 0), &[(0, 2580), (1, 2626), (2, 672), (3, 50)]),
    ((3, 0, 3), &[(0, 2220), (1, 1444), (2, 260), (3, 12)]),
    ((3, 1, 2), &[(0, 6030), (1, 4266), (2, 842), (3, 46)]),
    ((3, 2, 1), &[(0, 4770), (1, 4134), (2, 966), (3, 66)]),
    ((3, 3, 0), &[(0, 3180), (1, 2756), (2, 644), (3, 44)]),
    ((4, 0, 2), &[(0, 1350), (1, 1050), (2, 226), (3, 14)]),
    ((4, 1, 1), &[(0, 1350), (1, 1050), (2, 226), (3, 14)]),
    ((4, 2, 0), &[(0, 1350), (1, 1050), (2, 226), (3, 14)]),
];

/// Exact positive-integer Bernstein+Buffalo-Way table for 7B2 Regime 2 (`1 <= c <= 5`,
/// `p = 5 - c >= 0`, `q = c - 1 >= 0`, scaled by `64`).
/// Entries: `((iz, iu, iv), &[(p_pow, q_pow, coeff), ...])`.
const TABLE_7B2_R2: &[BwR2Row] = &[
    ((0, 0, 6), &[(3, 1, 1), (2, 2, 7), (1, 3, 11), (0, 4, 5)]),
    ((0, 1, 5), &[(3, 1, 8), (2, 2, 56), (1, 3, 88), (0, 4, 40)]),
    (
        (0, 2, 4),
        &[(3, 1, 24), (2, 2, 168), (1, 3, 264), (0, 4, 120)],
    ),
    (
        (0, 3, 3),
        &[(3, 1, 32), (2, 2, 224), (1, 3, 352), (0, 4, 160)],
    ),
    (
        (0, 4, 2),
        &[(3, 1, 16), (2, 2, 112), (1, 3, 176), (0, 4, 80)],
    ),
    (
        (1, 0, 5),
        &[(3, 1, 10), (2, 2, 70), (1, 3, 110), (0, 4, 50)],
    ),
    (
        (1, 1, 4),
        &[(4, 0, 1), (3, 1, 70), (2, 2, 452), (1, 3, 698), (0, 4, 315)],
    ),
    (
        (1, 2, 3),
        &[
            (4, 0, 7),
            (3, 1, 190),
            (2, 2, 1064),
            (1, 3, 1586),
            (0, 4, 705),
        ],
    ),
    (
        (1, 3, 2),
        &[
            (4, 0, 18),
            (3, 1, 260),
            (2, 2, 1136),
            (1, 3, 1564),
            (0, 4, 670),
        ],
    ),
    (
        (1, 4, 1),
        &[
            (4, 0, 20),
            (3, 1, 200),
            (2, 2, 640),
            (1, 3, 760),
            (0, 4, 300),
        ],
    ),
    (
        (1, 5, 0),
        &[(4, 0, 8), (3, 1, 80), (2, 2, 256), (1, 3, 304), (0, 4, 120)],
    ),
    (
        (2, 0, 4),
        &[(4, 0, 1), (3, 1, 45), (2, 2, 277), (1, 3, 423), (0, 4, 190)],
    ),
    (
        (2, 1, 3),
        &[
            (4, 0, 17),
            (3, 1, 306),
            (2, 2, 1496),
            (1, 3, 2142),
            (0, 4, 935),
        ],
    ),
    (
        (2, 2, 2),
        &[
            (4, 0, 67),
            (3, 1, 782),
            (2, 2, 2904),
            (1, 3, 3618),
            (0, 4, 1365),
        ],
    ),
    (
        (2, 3, 1),
        &[
            (4, 0, 100),
            (3, 1, 952),
            (2, 2, 2816),
            (1, 3, 2952),
            (0, 4, 860),
        ],
    ),
    (
        (2, 4, 0),
        &[
            (4, 0, 50),
            (3, 1, 476),
            (2, 2, 1408),
            (1, 3, 1476),
            (0, 4, 430),
        ],
    ),
    (
        (3, 0, 3),
        &[
            (4, 0, 10),
            (3, 1, 144),
            (2, 2, 628),
            (1, 3, 864),
            (0, 4, 370),
        ],
    ),
    (
        (3, 1, 2),
        &[
            (4, 0, 83),
            (3, 1, 862),
            (2, 2, 2832),
            (1, 3, 3186),
            (0, 4, 1005),
        ],
    ),
    (
        (3, 2, 1),
        &[
            (4, 0, 189),
            (3, 1, 1722),
            (2, 2, 4728),
            (1, 3, 4374),
            (0, 4, 795),
        ],
    ),
    (
        (3, 3, 0),
        &[
            (4, 0, 126),
            (3, 1, 1148),
            (2, 2, 3152),
            (1, 3, 2916),
            (0, 4, 530),
        ],
    ),
    (
        (4, 0, 2),
        &[
            (4, 0, 34),
            (3, 1, 323),
            (2, 2, 945),
            (1, 3, 945),
            (0, 4, 225),
        ],
    ),
    (
        (4, 1, 1),
        &[
            (4, 0, 159),
            (3, 1, 1398),
            (2, 2, 3600),
            (1, 3, 2970),
            (0, 4, 225),
        ],
    ),
    (
        (4, 2, 0),
        &[
            (4, 0, 159),
            (3, 1, 1398),
            (2, 2, 3600),
            (1, 3, 2970),
            (0, 4, 225),
        ],
    ),
    (
        (5, 0, 1),
        &[(4, 0, 50), (3, 1, 430), (2, 2, 1062), (1, 3, 810)],
    ),
    (
        (5, 1, 0),
        &[(4, 0, 100), (3, 1, 860), (2, 2, 2124), (1, 3, 1620)],
    ),
    (
        (6, 0, 0),
        &[(4, 0, 25), (3, 1, 215), (2, 2, 531), (1, 3, 405)],
    ),
];

/// Guard all three denominators `c*x^2 + (y + z)^2 > 0` on `c > 0, x+y+z = 1` via
/// `(1 + c)*(c*x^2 + (y + z)^2) = c + (c*x - (y + z))^2 > 0`.
fn guard_7b2_denoms(b: &L0Builder, c_p: usize, eq_sum: usize) -> DynResult<[usize; 3]> {
    let one = b.const_pos(1, 1);
    let one_pc = b.add(one, c_p);
    let specs = [
        ("c*x^2 + (y + z)^2", "c*x - (y + z)"),
        ("c*y^2 + (z + x)^2", "c*y - (z + x)"),
        ("c*z^2 + (x + y)^2", "c*z - (x + y)"),
    ];
    let mut out = [0usize; 3];
    for (idx, (d_str, sq_str)) in specs.iter().enumerate() {
        let sq = b.square(sq_str)?;
        let rhs_pos = b.add(c_p, sq);
        // (1 + c)*(c*x^2 + (y+z)^2) - (c + (c*x - (y+z))^2) = c*((x+y+z)^2 - 1)
        let prod = b.poly_id(
            &format!("(1 + c)*({d_str})"),
            Some(rhs_pos),
            &[("c*(x + y + z + 1)", eq_sum)],
        )?;
        let d_pos = b.div_pos(prod, one_pc, d_str)?;
        b.guard(d_str, d_pos)?;
        out[idx] = d_pos;
    }
    Ok(out)
}

fn build_7b2_r0_bound(loosen: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Assumptions: 0: c > 0, 1: c <= 1, 2: x >= 0, 3: y >= 0, 4: z >= 0, 5: x+y+z = 1.
    // L_c - 2 = (L_c - L_1) + (L_1 - 2) >= 0 (zero case splits!).
    // Direct cleared numerator of L_c - 2:
    //   sum_cyc (y+z)^2 * D_j * D_k - 2 * D1 * D2 * D3
    // Wait: let's write:
    //   (L_c - 2)*D1*D2*D3*E1*E2*E3 where E1 = x^2 + (y+z)^2 > 0!
    //   Actually L_c - L_1 = sum_cyc (1 - c)*x^2*(y+z)^2 / (D_i * E_i),
    //   and L_1 - 2 = 2*x*y*z*((x+y+z)^3 - 2*x*y*z) / (E1*E2*E3).
    //   Multiply both by D1*D2*D3*E1*E2*E3 > 0 and divide by E1*E2*E3 > 0 via DivPosFactor!
    let b = L0Builder::new();
    let c_p = b.assume(0);
    let one_mc = b.assume(1); // 1 - c >= 0
    let x_nn = b.assume(2);
    let y_nn = b.assume(3);
    let z_nn = b.assume(4);
    let eq_sum = b.assume(5);
    let [d1, d2, d3] = guard_7b2_denoms(&b, c_p, eq_sum)?;

    // Also prove E1 = x^2 + (y+z)^2 > 0 via 2*(x^2 + (y+z)^2) = 1 + (x - (y+z))^2 > 0!
    let one = b.const_pos(1, 1);
    let two = b.const_pos(2, 1);
    let e_specs = [
        ("x^2 + (y + z)^2", "x - (y + z)"),
        ("y^2 + (z + x)^2", "y - (z + x)"),
        ("z^2 + (x + y)^2", "z - (x + y)"),
    ];
    let mut e_steps = [0usize; 3];
    for (idx, (e_str, sq_str)) in e_specs.iter().enumerate() {
        let rhs_pos = b.add(one, b.square(sq_str)?);
        let prod = b.poly_id(
            &format!("2*({e_str})"),
            Some(rhs_pos),
            &[("x + y + z + 1", eq_sum)],
        )?;
        e_steps[idx] = b.div_pos(prod, two, e_str)?;
    }
    let [e1, e2, e3] = e_steps;
    let d123 = b.mul_pos(d1, b.mul_pos(d2, d3));
    let e123 = b.mul_pos(e1, b.mul_pos(e2, e3));

    // Term 1..3: (1-c) * x^2*(y+z)^2 * (D2*D3*E2*E3) + ...
    let t1 = b.mul_nn(
        one_mc,
        b.mul_nn(
            b.square("x*(y + z)")?,
            b.mul_pos(b.mul_pos(d2, d3), b.mul_pos(e2, e3)),
        ),
    );
    let t2 = b.mul_nn(
        one_mc,
        b.mul_nn(
            b.square("y*(z + x)")?,
            b.mul_pos(b.mul_pos(d3, d1), b.mul_pos(e3, e1)),
        ),
    );
    let t3 = b.mul_nn(
        one_mc,
        b.mul_nn(
            b.square("z*(x + y)")?,
            b.mul_pos(b.mul_pos(d1, d2), b.mul_pos(e1, e2)),
        ),
    );
    // Term 4: 2*x*y*z*(x^3 + y^3 + z^3 + 3*(x^2*y + x^2*z + y^2*x + y^2*z + z^2*x + z^2*y) + 4*x*y*z) * D1*D2*D3
    let xyz = b.mul_nn(x_nn, b.mul_nn(y_nn, z_nn));
    let x2 = b.mul_nn(x_nn, x_nn);
    let y2 = b.mul_nn(y_nn, y_nn);
    let z2 = b.mul_nn(z_nn, z_nn);
    let inner4 = b.sum_all(&[
        b.mul_nn(x2, x_nn),
        b.mul_nn(y2, y_nn),
        b.mul_nn(z2, z_nn),
        b.scale_nn(3, 1, b.mul_nn(x2, b.add(y_nn, z_nn))),
        b.scale_nn(3, 1, b.mul_nn(y2, b.add(z_nn, x_nn))),
        b.scale_nn(3, 1, b.mul_nn(z2, b.add(x_nn, y_nn))),
        b.scale_nn(4, 1, xyz),
    ])?;
    let t4 = b.scale_nn(2, 1, b.mul_nn(b.mul_nn(xyz, inner4), d123));

    let total = b.sum_all(&[t1, t2, t3, t4])?;
    let d1_s = "(c*x^2 + (y + z)^2)";
    let d2_s = "(c*y^2 + (z + x)^2)";
    let d3_s = "(c*z^2 + (x + y)^2)";
    let e_prod_s = "(x^2 + (y + z)^2)*(y^2 + (z + x)^2)*(z^2 + (x + y)^2)";
    let core_str = format!(
        "(y + z)^2*{d2_s}*{d3_s} + (z + x)^2*{d3_s}*{d1_s} + (x + y)^2*{d1_s}*{d2_s} - 2*{d1_s}*{d2_s}*{d3_s}"
    );
    let prod_id = b.poly_id(&format!("({e_prod_s})*({core_str})"), Some(total), &[])?;
    let core = b.div_pos(prod_id, e123, &core_str)?;

    let concl = if let Some((en, ed)) = loosen {
        let loose = b.add(b.scale_nn(ed, 1, core), b.scale_pos(en, 1, d123));
        b.poly_id(
            &format!("{ed}*({core_str}) + {en}*{d1_s}*{d2_s}*{d3_s}"),
            Some(loose),
            &[],
        )?
    } else {
        core
    };
    Ok(b.build(concl))
}

/// Build one ordered leaf (`hi >= mid >= lo >= 0`) of 7B2 Regime 2 (`1 <= c <= 5`) or Regime 3 (`c >= 5`).
/// `lo_idx` is the assumption index of `lo >= 0`; `u_idx` is `mid - lo >= 0`; `v_idx` is `hi - mid >= 0`.
fn build_7b2_ordered_leaf(
    regime: usize,
    lo_idx: usize,
    u_idx: usize,
    v_idx: usize,
    loosen: Option<(i64, i64)>,
) -> DynResult<ProofCert> {
    // R1 (1 <= c <= 5): 0: c > 0, 1: c >= 1, 2: c <= 5, 3..5: x,y,z>=0, 6: x+y+z=1, 7+: split assumes
    // R2 (c >= 5):      0: c > 0, 1: c >= 5, 2..4: x,y,z>=0, 5: x+y+z=1, 6+: split assumes
    let b = L0Builder::new();
    let c_p = b.assume(0);
    let eq_sum = if regime == 1 {
        b.assume(6)
    } else {
        b.assume(5)
    };
    let [d1, d2, d3] = guard_7b2_denoms(&b, c_p, eq_sum)?;
    let d123 = b.mul_pos(d1, b.mul_pos(d2, d3));

    let lo_nn = b.assume(lo_idx);
    let u_nn = b.assume(u_idx);
    let v_nn = b.assume(v_idx);

    // Precompute powers 0..=6 of lo, u, v
    let mut lo_pows = [0usize; 7];
    let mut u_pows = [0usize; 7];
    let mut v_pows = [0usize; 7];
    for k in 0..=6 {
        lo_pows[k] = b.pow_nn(lo_nn, k as u32);
        u_pows[k] = b.pow_nn(u_nn, k as u32);
        v_pows[k] = b.pow_nn(v_nn, k as u32);
    }

    let d1_s = "(c*x^2 + (y + z)^2)";
    let d2_s = "(c*y^2 + (z + x)^2)";
    let d3_s = "(c*z^2 + (x + y)^2)";
    let num_sum =
        format!("(y + z)^2*{d2_s}*{d3_s} + (z + x)^2*{d3_s}*{d1_s} + (x + y)^2*{d1_s}*{d2_s}");
    let prod_d = format!("{d1_s}*{d2_s}*{d3_s}");

    let (rhs_den_str, rhs_den_step, core_str, core) = if regime == 1 {
        let q_nn = b.assume(1); // c - 1 >= 0
        let p_nn = b.assume(2); // 5 - c >= 0
        let one = b.const_pos(1, 1);
        let d_rhs = b.add(one, c_p);
        b.guard("1 + c", d_rhs)?;

        let mut pq_pows = [[0usize; 5]; 5];
        for (ip, row) in pq_pows.iter_mut().enumerate() {
            let pp = b.pow_nn(p_nn, ip as u32);
            for (iq, slot) in row.iter_mut().enumerate().take(5 - ip) {
                let qq = b.pow_nn(q_nn, iq as u32);
                *slot = b.mul_nn(pp, qq);
            }
        }

        let mut row_sums = Vec::with_capacity(TABLE_7B2_R2.len());
        for &((iz, iu, iv), c_terms) in TABLE_7B2_R2 {
            let mut c_acc = Vec::with_capacity(c_terms.len());
            for &(ip, iq, coeff) in c_terms {
                c_acc.push(b.scale_nn(coeff, 1, pq_pows[ip as usize][iq as usize]));
            }
            let c_poly = b.sum_all(&c_acc)?;
            let mon = b.mul_nn(
                lo_pows[iz as usize],
                b.mul_nn(u_pows[iu as usize], v_pows[iv as usize]),
            );
            row_sums.push(b.mul_nn(mon, c_poly));
        }
        let sum_64 = b.sum_all(&row_sums)?;
        let scaled = b.scale_nn(1, 64, sum_64);
        let c_str = format!("({num_sum})*(1 + c) - (3 + c)*{prod_d}");
        let core = b.poly_id(&c_str, Some(scaled), &[])?;
        ("1 + c", d_rhs, c_str, core)
    } else {
        let d_nn = b.assume(1); // c - 5 >= 0
        let four = b.const_pos(4, 1);
        let d_rhs = b.add(c_p, four);
        b.guard("c + 4", d_rhs)?;

        let mut d_pows = [0usize; 4];
        for (k, slot) in d_pows.iter_mut().enumerate() {
            *slot = b.pow_nn(d_nn, k as u32);
        }

        let mut row_sums = Vec::with_capacity(TABLE_7B2_R3.len());
        for &((iz, iu, iv), d_terms) in TABLE_7B2_R3 {
            let mut d_acc = Vec::with_capacity(d_terms.len());
            for &(id, coeff) in d_terms {
                d_acc.push(b.scale_nn(coeff, 1, d_pows[id as usize]));
            }
            let d_poly = b.sum_all(&d_acc)?;
            let mon = b.mul_nn(
                lo_pows[iz as usize],
                b.mul_nn(u_pows[iu as usize], v_pows[iv as usize]),
            );
            row_sums.push(b.mul_nn(mon, d_poly));
        }
        let sum_all = b.sum_all(&row_sums)?;
        let c_str = format!("({num_sum})*(c + 4) - 12*{prod_d}");
        let core = b.poly_id(&c_str, Some(sum_all), &[])?;
        ("c + 4", d_rhs, c_str, core)
    };

    let concl = if let Some((en, ed)) = loosen {
        let loose = b.add(
            b.scale_nn(ed, 1, core),
            b.scale_pos(en, 1, b.mul_pos(rhs_den_step, d123)),
        );
        b.poly_id(
            &format!("{ed}*({core_str}) + {en}*({rhs_den_str})*{prod_d}"),
            Some(loose),
            &[],
        )?
    } else {
        core
    };
    Ok(b.build(concl))
}

/// Build the 6-leaf symmetric ordering CaseSplitCert for 7B2 Regime 2 or 3.
fn build_7b2_split_bound(regime: usize, loosen: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Base assumption count before splits:
    //   R1: 7 assumptions (0: c>0, 1: c>=1, 2: c<=5, 3: x>=0, 4: y>=0, 5: z>=0, 6: x+y+z=1)
    //   R2: 6 assumptions (0: c>0, 1: c>=5, 2: x>=0, 3: y>=0, 4: z>=0, 5: x+y+z=1)
    let base = if regime == 1 { 7usize } else { 6usize };
    let x_idx = base - 4;
    let y_idx = base - 3;
    let z_idx = base - 2;

    // Split 1: x - y  (base: x>=y or y>=x)
    // Branch x >= y (base = x - y >= 0):
    //   Split 2: y - z (base+1: y>=z or z>=y)
    //     Branch y >= z: x >= y >= z -> lo=z, u=y-z (base+1), v=x-y (base)
    let l_xyz = build_7b2_ordered_leaf(regime, z_idx, base + 1, base, loosen)?;
    //     Branch z >= y (base+1 = z - y >= 0):
    //       Split 3: x - z (base+2: x>=z or z>=x)
    //         x >= z >= y -> lo=y, u=z-y (base+1), v=x-z (base+2)
    let l_xzy = build_7b2_ordered_leaf(regime, y_idx, base + 1, base + 2, loosen)?;
    //         z >= x >= y -> lo=y, u=x-y (base), v=z-x (base+2)
    let l_zxy = build_7b2_ordered_leaf(regime, y_idx, base, base + 2, loosen)?;
    let b_xy_zy = cert_case_split("x - z", l_xzy, l_zxy)?;
    let b_xy = cert_case_split("y - z", l_xyz, b_xy_zy)?;

    // Branch y >= x (base = y - x >= 0):
    //   Split 2: x - z (base+1: x>=z or z>=x)
    //     Branch x >= z: y >= x >= z -> lo=z, u=x-z (base+1), v=y-x (base)
    let l_yxz = build_7b2_ordered_leaf(regime, z_idx, base + 1, base, loosen)?;
    //     Branch z >= x (base+1 = z - x >= 0):
    //       Split 3: y - z (base+2: y>=z or z>=y)
    //         y >= z >= x -> lo=x, u=z-x (base+1), v=y-z (base+2)
    let l_yzx = build_7b2_ordered_leaf(regime, x_idx, base + 1, base + 2, loosen)?;
    //         z >= y >= x -> lo=x, u=y-x (base), v=z-y (base+2)
    let l_zyx = build_7b2_ordered_leaf(regime, x_idx, base, base + 2, loosen)?;
    let b_yx_zx = cert_case_split("y - z", l_yzx, l_zyx)?;
    let b_yx = cert_case_split("x - z", l_yxz, b_yx_zx)?;

    cert_case_split("x - y", b_xy, b_yx)
}

fn build_7b2_bound(regime: usize, loosen: Option<(i64, i64)>) -> DynResult<ProofCert> {
    if regime == 0 {
        build_7b2_r0_bound(loosen)
    } else {
        build_7b2_split_bound(regime, loosen)
    }
}

fn build_7b2_eq(regime: usize) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    let c_p = b.assume(0);
    let one = b.const_pos(1, 1);
    match regime {
        0 => {
            // (1, 0, 0): denoms are c*1^2 + (0+0)^2 = c, and c*0^2 + (0+1)^2 = 1
            b.guard("c*1^2 + (0 + 0)^2", c_p)?;
            b.guard("c*0^2 + (0 + 1)^2", one)?;
            b.guard("c*0^2 + (1 + 0)^2", one)?;
        }
        1 => {
            // (1/2, 1/2, 0): denoms are c*(1/2)^2 + (1/2+0)^2 = (c+1)/4, and c*0^2 + (1/2+1/2)^2 = 1, and 1+c
            let one_pc = b.add(one, c_p);
            let q_den = b.poly_id(
                "c*(1/2)^2 + (1/2 + 0)^2",
                Some(b.scale_pos(1, 4, one_pc)),
                &[],
            )?;
            b.guard("c*(1/2)^2 + (1/2 + 0)^2", q_den)?;
            b.guard("c*(1/2)^2 + (0 + 1/2)^2", q_den)?;
            b.guard("c*0^2 + (1/2 + 1/2)^2", one)?;
            b.guard("1 + c", one_pc)?;
        }
        2 => {
            // (1/3, 1/3, 1/3): denoms are c*(1/3)^2 + (1/3+1/3)^2 = (c+4)/9, and c+4
            let cp4 = b.add(c_p, b.const_pos(4, 1));
            let t_den = b.poly_id(
                "c*(1/3)^2 + (1/3 + 1/3)^2",
                Some(b.scale_pos(1, 9, cp4)),
                &[],
            )?;
            b.guard("c*(1/3)^2 + (1/3 + 1/3)^2", t_den)?;
            b.guard("c + 4", cp4)?;
        }
        _ => return Err("invalid 7B2 regime".into()),
    }
    let z = b.poly_id("0", None, &[])?;
    Ok(b.build(z))
}

fn build_7b2_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["c".to_string()];
    let global_param_assumptions = parse_rels(&["c > 0"])?;
    let vars = vec!["x".to_string(), "y".to_string(), "z".to_string()];
    let state_assumptions = parse_rels(&["x >= 0", "y >= 0", "z >= 0", "x + y + z = 1"])?;

    let ord_b = L0Builder::new();
    let ord_c = ord_b.poly_id("5 - 1", Some(ord_b.const_pos(4, 1)), &[])?;
    let ord_cert = ord_b.build(ord_c);

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["c > 0", "c <= 1"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7B2} >= 2"))?,
        bound_cert: build_7b2_bound(0, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1"), ("y", "0"), ("z", "0")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_zero(),
                cert_const_zero(),
                cert_zero_eq_poly()?,
            ],
            equality_cert: build_7b2_eq(0)?,
        },
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["c > 0", "c >= 1", "c <= 5"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7B2} >= (3 + c)/(1 + c)"))?,
        bound_cert: build_7b2_bound(1, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1/2"), ("y", "1/2"), ("z", "0")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_zero(),
                cert_zero_eq_poly()?,
            ],
            equality_cert: build_7b2_eq(1)?,
        },
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["c > 0", "c >= 5"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7B2} >= 12/(c + 4)"))?,
        bound_cert: build_7b2_bound(2, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1/3"), ("y", "1/3"), ("z", "1/3")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_zero_eq_poly()?,
            ],
            equality_cert: build_7b2_eq(2)?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2],
        coverage_note: "Exhaustive K=3 chain split of c > 0 across 1 < 5".to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("c")?,
            thresholds: vec![parse("1")?, parse("5")?],
            ordering_certs: vec![ord_cert],
        },
    })
}

// ============================================================================
// Section 4: Family 7C — Four-Phase (K = 4) Simplex Envelopes (3-Var & 4-Var)
// ============================================================================

const OBJ_7C1: &str =
    "x^2*(x - b*(y + z))^2 + y^2*(y - b*(z + x))^2 + z^2*(z - b*(x + y))^2 - a*(x^2 + y^2 + z^2)";
const TAU1_7C1: &str = "19 - 22*b - 5*b^2";
const TAU2_7C1: &str = "54 - 18*b^2";
const TAU3_7C1: &str = "36*b + 72";

/// Build the pure-L0 SOS step for `36 * (J_{tau1(b), b} - edge_val(tau1(b), b))` on `x+y+z=1`:
/// `(1+b)*(11-b)*sum(x-y)^2*(x+y-z)^2 + 4*(1+b)*(1-5*b)*sum x*y*(x-y)^2 >= 0`.
fn build_7c1_tau1_sos(
    b: &L0Builder,
    bp1: usize,
    one_m5b: usize,
    x_nn: usize,
    y_nn: usize,
    z_nn: usize,
) -> DynResult<usize> {
    // 11 - b = (54 + (1 - 5*b))/5 > 0
    let eleven_mb = b.poly_id(
        "11 - b",
        Some(b.scale_pos(1, 5, b.add(b.const_pos(54, 1), one_m5b))),
        &[],
    )?;
    let c_sum = b.sum_all(&[
        b.square("(x - y)*(x + y - z)")?,
        b.square("(y - z)*(y + z - x)")?,
        b.square("(z - x)*(z + x - y)")?,
    ])?;
    let b_sum = b.sum_all(&[
        b.mul_nn(b.mul_nn(x_nn, y_nn), b.square("x - y")?),
        b.mul_nn(b.mul_nn(y_nn, z_nn), b.square("y - z")?),
        b.mul_nn(b.mul_nn(z_nn, x_nn), b.square("z - x")?),
    ])?;
    let t1 = b.mul_nn(b.mul_pos(bp1, eleven_mb), c_sum);
    let t2 = b.scale_nn(4, 1, b.mul_nn(b.mul_pos(bp1, one_m5b), b_sum));
    Ok(b.add(t1, t2))
}

fn build_7c1_bound(regime: usize, loosen: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Global param assumptions: 0: b > -1, 1: 5*b < 1.
    // Regime extra assumptions:
    //   R0: 2: a <= tau1; state: 3..5: x,y,z>=0, 6: x+y+z=1
    //   R1: 2: a >= tau1, 3: a <= tau2; state: 4..6: x,y,z>=0, 7: x+y+z=1
    //   R2: 2: a >= tau2, 3: a <= tau3; state: 4..6: x,y,z>=0, 7: x+y+z=1
    //   R3: 2: a >= tau3; state: 3..5: x,y,z>=0, 6: x+y+z=1
    let b = L0Builder::new();
    let bp1 = b.assume(0); // b + 1 > 0
    let one_m5b = b.assume(1); // 1 - 5*b > 0
    let two_mb = b.poly_id(
        "2 - b",
        Some(b.scale_pos(1, 5, b.add(b.const_pos(9, 1), one_m5b))),
        &[],
    )?;
    let s_off = if regime == 1 || regime == 2 { 4 } else { 3 };
    let x_nn = b.assume(s_off);
    let y_nn = b.assume(s_off + 1);
    let z_nn = b.assume(s_off + 2);
    let eq_sum = b.assume(s_off + 3); // x + y + z - 1 = 0
    let xyz = b.mul_nn(x_nn, b.mul_nn(y_nn, z_nn));
    let q_expr = b.sum_all(&[
        b.mul_nn(x_nn, y_nn),
        b.mul_nn(y_nn, z_nn),
        b.mul_nn(z_nn, x_nn),
    ])?;

    let (bound_num_str, bound_den_i, has_denom_bp1, core_step) = match regime {
        0 => {
            // 36*a <= 19 - 22*b - 5*b^2:
            // Goal: OBJ_7C1 >= ((1 - 2*b)^2 - 9*a)/27 (cleared numerator: 27*OBJ_7C1 - ((1 - 2*b)^2 - 9*a))
            let delta36 = b.assume(2); // (19 - 22*b - 5*b^2) - 36*a >= 0
            let sos1 = build_7c1_tau1_sos(&b, bp1, one_m5b, x_nn, y_nn, z_nn)?;
            let sym_sq =
                b.sum_all(&[b.square("x - y")?, b.square("y - z")?, b.square("z - x")?])?;
            let raw = b.scale_nn(
                27,
                1,
                b.add(
                    b.scale_nn(1, 36, sos1),
                    b.scale_nn(1, 108, b.mul_nn(delta36, sym_sq)),
                ),
            );
            let ideal_c = format!(
                "27*(({TAU1_7C1})/36)*(x^2 + y^2 + z^2)*(x + y + z + 1) + 27*((1 - 2*b)^2/27 - ({TAU1_7C1})/108)*(x + y + z + 1)*((x + y + z)^2 + 1) + 27*(({TAU1_7C1}) - 36*a)/108*(x + y + z + 1)"
            );
            let step = b.poly_id(
                &format!("27*({OBJ_7C1}) - ((1 - 2*b)^2 - 9*a)"),
                Some(raw),
                &[(&ideal_c, eq_sum)],
            )?;
            ("(1 - 2*b)^2 - 9*a", 27i64, false, step)
        }
        1 => {
            // 19 - 22*b - 5*b^2 <= 36*a <= 54 - 18*b^2:
            // Goal: OBJ_7C1 >= ((1 - b)^2 - 4*a)/8 (cleared numerator: 8*OBJ_7C1 - ((1 - b)^2 - 4*a))
            let a_mt1 = b.assume(2); // 36*a - (19 - 22*b - 5*b^2) >= 0
            let t2_ma = b.assume(3); // (54 - 18*b^2) - 36*a >= 0
            let thirtyfive_m13b = b.poly_id(
                "35 - 13*b",
                Some(b.scale_pos(
                    1,
                    5,
                    b.add(b.const_pos(162, 1), b.scale_pos(13, 1, one_m5b)),
                )),
                &[],
            )?;
            let w_pos = b.mul_pos(bp1, thirtyfive_m13b); // (b+1)*(35-13*b) = tau2 - tau1 > 0

            let sos1 = build_7c1_tau1_sos(&b, bp1, one_m5b, x_nn, y_nn, z_nn)?;
            let e1_raw = b.scale_nn(1, 36, sos1);
            let e1_ideal = format!(
                "(({TAU1_7C1})/36)*(x^2 + y^2 + z^2)*(x + y + z + 1) + ((1 - b)^2/8 - ({TAU1_7C1})/72)*(x + y + z + 1)*((x + y + z)^2 + 1)"
            );
            let e1 = b.poly_id(
                &format!(
                    "x^2*(x - b*(y + z))^2 + y^2*(y - b*(z + x))^2 + z^2*(z - b*(x + y))^2 - (({TAU1_7C1})/36)*(x^2 + y^2 + z^2) - ((1 - b)^2/8 - ({TAU1_7C1})/72)"
                ),
                Some(e1_raw),
                &[(&e1_ideal, eq_sum)],
            )?;

            let e2_raw = b.add(
                b.scale_nn(
                    1,
                    8,
                    b.mul_nn(
                        b.mul_pos(bp1, bp1),
                        b.square("4*(x*y + y*z + z*x) - (x + y + z)^2")?,
                    ),
                ),
                b.scale_nn(
                    2,
                    1,
                    b.mul_nn(
                        b.mul_pos(bp1, two_mb),
                        b.mul_nn(xyz, b.sum_all(&[x_nn, y_nn, z_nn])?),
                    ),
                ),
            );
            let e2_ideal = format!(
                "(({TAU2_7C1})/36)*(x^2 + y^2 + z^2)*(x + y + z + 1) + ((1 - b)^2/8 - ({TAU2_7C1})/72)*(x + y + z + 1)*((x + y + z)^2 + 1)"
            );
            let e2 = b.poly_id(
                &format!(
                    "x^2*(x - b*(y + z))^2 + y^2*(y - b*(z + x))^2 + z^2*(z - b*(x + y))^2 - (({TAU2_7C1})/36)*(x^2 + y^2 + z^2) - ((1 - b)^2/8 - ({TAU2_7C1})/72)"
                ),
                Some(e2_raw),
                &[(&e2_ideal, eq_sum)],
            )?;

            let combined = b.scale_nn(8, 1, b.add(b.mul_nn(a_mt1, e2), b.mul_nn(t2_ma, e1)));
            let target_str = format!("8*({OBJ_7C1}) - ((1 - b)^2 - 4*a)");
            let w_times = b.poly_id(
                &format!("((b + 1)*(35 - 13*b))*({target_str})"),
                Some(combined),
                &[],
            )?;
            let step = b.div_pos(w_times, w_pos, &target_str)?;
            ("(1 - b)^2 - 4*a", 8i64, false, step)
        }
        2 => {
            // 54 - 18*b^2 <= 36*a <= 36*b + 72:
            let d_rhs = b.scale_pos(2, 1, b.mul_pos(bp1, bp1));
            b.guard("2*(b + 1)^2", d_rhs)?;
            let sq = b.square("2*(b + 1)^2*(x*y + y*z + z*x) - (b + 2 - a)*(x + y + z)^2")?;
            let r_term = b.scale_nn(
                4,
                1,
                b.mul_nn(
                    b.mul_pos(b.mul_pos(bp1, b.mul_pos(bp1, bp1)), two_mb),
                    b.mul_nn(xyz, b.sum_all(&[x_nn, y_nn, z_nn])?),
                ),
            );
            let raw = b.add(sq, r_term);
            let target_str = format!("2*(b + 1)^2*(({OBJ_7C1}) - (1 - a)) + (b + 2 - a)^2");
            let ideal_c = "2*(b + 1)^2*a*(x^2 + y^2 + z^2)*(x + y + z + 1) + (2*(b + 1)^2*(1 - a) - (b + 2 - a)^2)*(x + y + z + 1)*((x + y + z)^2 + 1)";
            let step = b.poly_id(&target_str, Some(raw), &[(ideal_c, eq_sum)])?;
            ("", 1i64, true, step)
        }
        3 => {
            // 36*a >= 36*b + 72:
            let a_mt3 = b.scale_nn(1, 36, b.assume(2)); // a - (b + 2) >= 0
            let p1_nn = b.sum_all(&[x_nn, y_nn, z_nn])?;
            let p1_sq = b.mul_nn(p1_nn, p1_nn);
            let raw = b.sum_all(&[
                b.scale_nn(2, 1, b.mul_nn(a_mt3, b.mul_nn(q_expr, p1_sq))),
                b.scale_nn(
                    2,
                    1,
                    b.mul_nn(b.mul_pos(bp1, bp1), b.mul_nn(q_expr, q_expr)),
                ),
                b.scale_nn(2, 1, b.mul_nn(b.mul_pos(bp1, two_mb), b.mul_nn(xyz, p1_nn))),
            ])?;
            let ideal_c =
                "a*(x^2 + y^2 + z^2)*(x + y + z + 1) + (1 - a)*(x + y + z + 1)*((x + y + z)^2 + 1)";
            let step = b.poly_id(
                &format!("({OBJ_7C1}) - (1 - a)"),
                Some(raw),
                &[(ideal_c, eq_sum)],
            )?;
            ("1 - a", 1i64, false, step)
        }
        _ => return Err("invalid 7C1 regime".into()),
    };

    let concl = if let Some((en, ed)) = loosen {
        if has_denom_bp1 {
            let d_rhs = b.scale_pos(2, 1, b.mul_pos(bp1, bp1));
            let loose = b.add(b.scale_nn(ed, 1, core_step), b.scale_pos(en, 1, d_rhs));
            b.poly_id(
                &format!(
                    "{ed}*(2*(b + 1)^2*(({OBJ_7C1}) - (1 - a)) + (b + 2 - a)^2) + {en}*2*(b + 1)^2"
                ),
                Some(loose),
                &[],
            )?
        } else if bound_den_i == 1 {
            let loose = b.add(b.scale_nn(ed, 1, core_step), b.const_pos(en, 1));
            b.poly_id(
                &format!("{ed}*(({OBJ_7C1}) - ({bound_num_str})) + {en}"),
                Some(loose),
                &[],
            )?
        } else {
            let loose = b.add(
                b.scale_nn(ed, 1, core_step),
                b.const_pos(en * bound_den_i, 1),
            );
            b.poly_id(
                &format!(
                    "{ed}*({bound_den_i}*({OBJ_7C1}) - ({bound_num_str})) + {}",
                    en * bound_den_i
                ),
                Some(loose),
                &[],
            )?
        }
    } else {
        core_step
    };
    Ok(b.build(concl))
}

fn build_7c1_r2_feas_and_eq() -> DynResult<(Vec<ProofCert>, ProofCert)> {
    // Regime 2: 0: b > -1, 1: 5*b < 1, 2: 36*a >= 54 - 18*b^2, 3: 36*a <= 36*b + 72.
    // Witness: x = (b + 1 + sqrt(2*a + b^2 - 3))/(2*(b + 1)),
    //          y = (b + 1 - sqrt(2*a + b^2 - 3))/(2*(b + 1)), z = 0.
    // 1. x >= 0:
    let fx = {
        let b = L0Builder::new();
        let bp1 = b.assume(0);
        let a_mt2 = b.assume(2); // 36*a - (54 - 18*b^2) = 18*(2*a + b^2 - 3) >= 0
        let rad_nn = b.poly_id("2*a + b^2 - 3", Some(b.scale_nn(1, 18, a_mt2)), &[])?;
        let ls = b.add_lift("s", "2*a + b^2 - 3", rad_nn, 2)?;
        let s_nn = b.rad_nonneg(ls);
        let two_bp1 = b.scale_pos(2, 1, bp1);
        b.guard("2*(b + 1)", two_bp1)?;
        let num = b.add(bp1, s_nn);
        let concl = b.poly_id("(b + 1) + s", Some(num), &[])?;
        b.build(concl)
    };
    // 2. y >= 0: (b + 1) - s >= 0 via NonNegSquareDiff from (b+1)^2 - s^2 = 2*(b + 2 - a) >= 0!
    let fy = {
        let b = L0Builder::new();
        let bp1 = b.assume(0);
        let a_mt2 = b.assume(2);
        let t3_ma = b.assume(3); // (36*b + 72) - 36*a = 36*(b + 2 - a) >= 0
        let rad_nn = b.poly_id("2*a + b^2 - 3", Some(b.scale_nn(1, 18, a_mt2)), &[])?;
        let ls = b.add_lift("s", "2*a + b^2 - 3", rad_nn, 2)?;
        let s_nn = b.rad_nonneg(ls);
        let s_eq = b.rad_eq(ls);
        let two_bp1 = b.scale_pos(2, 1, bp1);
        b.guard("2*(b + 1)", two_bp1)?;
        let sq_diff = b.poly_id(
            "(b + 1)^2 - s^2",
            Some(b.scale_nn(1, 18, t3_ma)),
            &[("-1", s_eq)],
        )?;
        let diff = b.sq_diff(bp1, s_nn, sq_diff);
        b.build(diff)
    };
    // 3. z >= 0: ConstZero
    let fz = cert_const_zero();
    // 4. x + y + z = 1:
    let fsum = {
        let b = L0Builder::new();
        let bp1 = b.assume(0);
        let a_mt2 = b.assume(2);
        let rad_nn = b.poly_id("2*a + b^2 - 3", Some(b.scale_nn(1, 18, a_mt2)), &[])?;
        let _ls = b.add_lift("s", "2*a + b^2 - 3", rad_nn, 2)?;
        let two_bp1 = b.scale_pos(2, 1, bp1);
        b.guard("2*(b + 1)", two_bp1)?;
        let z = b.poly_id("0", None, &[])?;
        b.build(z)
    };
    // 5. Equality cert: J(x,y,0) - (1 - a - (b+2-a)^2/(2*(b+1)^2)) = 0 (mod s^2 = 2*a + b^2 - 3)
    let eq_cert = {
        let b = L0Builder::new();
        let bp1 = b.assume(0);
        let a_mt2 = b.assume(2);
        let rad_nn = b.poly_id("2*a + b^2 - 3", Some(b.scale_nn(1, 18, a_mt2)), &[])?;
        let ls = b.add_lift("s", "2*a + b^2 - 3", rad_nn, 2)?;
        let s_eq = b.rad_eq(ls);
        let d_rhs = b.scale_pos(2, 1, b.mul_pos(bp1, bp1));
        let two_bp1 = b.scale_pos(2, 1, bp1);
        b.guard("2*(b + 1)", two_bp1)?;
        b.guard("2*(b + 1)^2", d_rhs)?;
        // Check cleared denom: 0^2*(0-b*(x+y))^2 has denom 4*(b+1)^2 (since Poly::mul keeps d1*d2),
        // so term1+term2 (16*(b+1)^4) + term3 (4*(b+1)^2) -> 64*(b+1)^6; -a*(...) (4*(b+1)^2) -> 256*(b+1)^8;
        // -RHS (2*(b+1)^2) -> 512*(b+1)^10.
        // Cleared numerator = 512*(b+1)^10 * (s^2 - (2*a+b^2-3))^2 / (8*(b+1)^2)
        //                   = 64*(b+1)^8 * (s^2 - (2*a+b^2-3))^2.
        let eq = b.poly_id(
            "64*(b + 1)^8*(s^2 - (2*a + b^2 - 3))^2",
            None,
            &[("64*(b + 1)^8*(s^2 - (2*a + b^2 - 3))", s_eq)],
        )?;
        b.build(eq)
    };
    Ok((vec![fx, fy, fz, fsum], eq_cert))
}

fn build_7c1_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["a".to_string(), "b".to_string()];
    let global_param_assumptions = parse_rels(&["b > -1", "5*b < 1"])?;
    let vars = vec!["x".to_string(), "y".to_string(), "z".to_string()];
    let state_assumptions = parse_rels(&["x >= 0", "y >= 0", "z >= 0", "x + y + z = 1"])?;

    // Ordering cert 0: 19 - 22*b - 5*b^2 <= 54 - 18*b^2 under b > -1, 5*b < 1.
    // Difference = (b + 1)*(35 - 13*b) > 0.
    let ord0 = {
        let b = L0Builder::new();
        let bp1 = b.assume(0);
        let one_m5b = b.assume(1);
        let f2 = b.poly_id(
            "35 - 13*b",
            Some(b.scale_pos(
                1,
                5,
                b.add(b.const_pos(162, 1), b.scale_pos(13, 1, one_m5b)),
            )),
            &[],
        )?;
        let prod = b.mul_pos(bp1, f2);
        let c = b.poly_id(&format!("({TAU2_7C1}) - ({TAU1_7C1})"), Some(prod), &[])?;
        b.build(c)
    };

    // Ordering cert 1: 54 - 18*b^2 <= 36*b + 72 under b > -1, 5*b < 1.
    // Difference = 18*(b + 1)^2 >= 0 (non-trivial quadratic SquareNonNeg proof!).
    let ord1 = {
        let b = L0Builder::new();
        let sq = b.scale_nn(18, 1, b.square("b + 1")?);
        let c = b.poly_id(&format!("({TAU3_7C1}) - ({TAU2_7C1})"), Some(sq), &[])?;
        b.build(c)
    };

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > -1", "5*b < 1", &format!("36*a <= {TAU1_7C1}")])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7C1} >= ((1 - 2*b)^2 - 9*a)/27"))?,
        bound_cert: build_7c1_bound(0, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1/3"), ("y", "1/3"), ("z", "1/3")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_zero_eq_poly()?,
            ],
            equality_cert: cert_zero_eq_poly()?,
        },
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&[
            "b > -1",
            "5*b < 1",
            &format!("36*a >= {TAU1_7C1}"),
            &format!("36*a <= {TAU2_7C1}"),
        ])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7C1} >= ((1 - b)^2 - 4*a)/8"))?,
        bound_cert: build_7c1_bound(1, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1/2"), ("y", "1/2"), ("z", "0")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_zero(),
                cert_zero_eq_poly()?,
            ],
            equality_cert: cert_zero_eq_poly()?,
        },
    };

    let (r2_feas, r2_eq) = build_7c1_r2_feas_and_eq()?;
    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&[
            "b > -1",
            "5*b < 1",
            &format!("36*a >= {TAU2_7C1}"),
            &format!("36*a <= {TAU3_7C1}"),
        ])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7C1} >= 1 - a - (b + 2 - a)^2/(2*(b + 1)^2)"))?,
        bound_cert: build_7c1_bound(2, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[
                ("x", "(b + 1 + sqrt(2*a + b^2 - 3))/(2*(b + 1))"),
                ("y", "(b + 1 - sqrt(2*a + b^2 - 3))/(2*(b + 1))"),
                ("z", "0"),
            ])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: r2_feas,
            equality_cert: r2_eq,
        },
    };

    let r3 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > -1", "5*b < 1", &format!("36*a >= {TAU3_7C1}")])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7C1} >= 1 - a"))?,
        bound_cert: build_7c1_bound(3, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1"), ("y", "0"), ("z", "0")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_zero(),
                cert_const_zero(),
                cert_zero_eq_poly()?,
            ],
            equality_cert: cert_zero_eq_poly()?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2, r3],
        coverage_note:
            "Exhaustive K=4 chain split of 36*a across three symbolic thresholds (19-22*b-5*b^2) < (54-18*b^2) < (36*b+72) (-1 < b < 1/5)"
                .to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("36*a")?,
            thresholds: vec![parse(TAU1_7C1)?, parse(TAU2_7C1)?, parse(TAU3_7C1)?],
            ordering_certs: vec![ord0, ord1],
        },
    })
}

// ---------- Theorem 7C2: 4-Variable Four-Stratum Simplex Envelope (K = 4) ----------

const OBJ_7C2: &str = "(x^3 + y^3 + z^3 + w^3) - a*(x^2 + y^2 + z^2 + w^2) + b*x*y*z*w";
const TAU1_7C2: &str = "112 - 9*b";

/// Build the 3-family degree-4 symmetric SOS steps `(B2, B3, B4)` on `(x, y, z, w)`:
/// - `B2 = sum_{6 pairs} (u-v)^2*(2*u+2*v-r-s)^2`
/// - `B3 = sum_{6 pairs} u*v*(u-v)^2`
/// - `B4 = sum_{6 pairs} (u-v)^2*(r-s)^2`
fn build_7c2_deg4_basis(b: &L0Builder, v: [usize; 4]) -> DynResult<(usize, usize, usize)> {
    let names = ["x", "y", "z", "w"];
    let pairs = [
        (0, 1, 2, 3),
        (0, 2, 1, 3),
        (0, 3, 1, 2),
        (1, 2, 0, 3),
        (1, 3, 0, 2),
        (2, 3, 0, 1),
    ];
    let mut b2_terms = Vec::with_capacity(6);
    let mut b3_terms = Vec::with_capacity(6);
    let mut b4_terms = Vec::with_capacity(6);
    for (i, j, k, l) in pairs {
        let (ni, nj, nk, nl) = (names[i], names[j], names[k], names[l]);
        b2_terms.push(b.square(&format!("({ni} - {nj})*(2*{ni} + 2*{nj} - {nk} - {nl})"))?);
        b3_terms.push(b.mul_nn(b.mul_nn(v[i], v[j]), b.square(&format!("{ni} - {nj}"))?));
        b4_terms.push(b.square(&format!("({ni} - {nj})*({nk} - {nl})"))?);
    }
    Ok((
        b.sum_all(&b2_terms)?,
        b.sum_all(&b3_terms)?,
        b.sum_all(&b4_terms)?,
    ))
}

/// Build the 17-term degree-5 symmetric SOS for `p1^2 * (6*p3 - 5*p2*p1 + p1^3)`:
/// `2*sum_4 u*(u^2 - u*(v+r+s) + v*r+v*s+r*s)^2 + 3*sum_12 u*(v-r)^2*(u-v-r)^2 + 30*x*y*z*w*p1 >= 0`.
fn build_7c2_f2_sos(b: &L0Builder, v: [usize; 4]) -> DynResult<usize> {
    let names = ["x", "y", "z", "w"];
    let quads = [(0, 1, 2, 3), (1, 0, 2, 3), (2, 0, 1, 3), (3, 0, 1, 2)];
    let mut t_quad = Vec::with_capacity(4);
    let mut t_tri = Vec::with_capacity(12);
    for (i, j, k, l) in quads {
        let (ni, nj, nk, nl) = (names[i], names[j], names[k], names[l]);
        let sq = b.square(&format!(
            "{ni}^2 - {ni}*({nj} + {nk} + {nl}) + {nj}*{nk} + {nj}*{nl} + {nk}*{nl}"
        ))?;
        t_quad.push(b.mul_nn(v[i], sq));
        for (a_n, b_n) in [(nj, nk), (nj, nl), (nk, nl)] {
            let tsq = b.square(&format!("({a_n} - {b_n})*({ni} - {a_n} - {b_n})"))?;
            t_tri.push(b.mul_nn(v[i], tsq));
        }
    }
    let p1 = b.sum_all(&v)?;
    let xyzw = b.mul_nn(b.mul_nn(v[0], v[1]), b.mul_nn(v[2], v[3]));
    let s1 = b.scale_nn(2, 1, b.sum_all(&t_quad)?);
    let s2 = b.scale_nn(3, 1, b.sum_all(&t_tri)?);
    let s3 = b.scale_nn(30, 1, b.mul_nn(xyzw, p1));
    b.sum_all(&[s1, s2, s3])
}

/// Build exact pure-L0 step for `Psi_{tau1(b), b} - (1/9 - tau1(b)/3) >= 0` on `x+y+z+w = 1`.
fn build_7c2_at_tau1(b: &L0Builder, b_p: usize, v: [usize; 4], eq_sum: usize) -> DynResult<usize> {
    // 2*p1*(12*p3 - 7*p2*p1 + p1^3) = B2 + 12*B3 + 3*B4
    // 6*(3*p2*p1^2 - p1^4 + 64*x*y*z*w) = B2 + 20*B3 + 11*B4
    // So on p1 = 1:
    //   Psi_{tau1, b} - (1/9 - tau1/3) = (p3 - 7/12*p2 + 1/12) + (b/64)*(3*p2 - 1 + 64*xyzw)
    //   = 1/24*(B2 + 12*B3 + 3*B4) + b/384*(B2 + 20*B3 + 11*B4)
    let (b2, b3, b4) = build_7c2_deg4_basis(b, v)?;
    let f1_part = b.scale_nn(
        1,
        24,
        b.sum_all(&[b2, b.scale_nn(12, 1, b3), b.scale_nn(3, 1, b4)])?,
    );
    let g_part = b.scale_nn(
        1,
        384,
        b.mul_nn(
            b_p,
            b.sum_all(&[b2, b.scale_nn(20, 1, b3), b.scale_nn(11, 1, b4)])?,
        ),
    );
    let raw = b.add(f1_part, g_part);
    // Homogenized raw = p1*p3 - (7/12 - 3*b/64)*p2*p1^2 + b*x*y*z*w + (1/12 - b/64)*p1^4
    // Target = p3 - (7/12 - 3*b/64)*p2 + b*x*y*z*w - (1/9 - (7/12 - 3*b/64)/3)
    // Note: 1/9 - (7/12 - 3*b/64)/3 = 1/9 - 7/36 + b/64 = -1/12 + b/64!
    // So target - raw = -p3*(p1 - 1) + (7/12 - 3*b/64)*p2*(p1^2 - 1) - (1/12 - b/64)*(p1^4 - 1)!
    let p1 = "(x + y + z + w)";
    let p2 = "(x^2 + y^2 + z^2 + w^2)";
    let p3 = "(x^3 + y^3 + z^3 + w^3)";
    let tau1_frac = "(7/12 - 3*b/64)";
    let ideal_c =
        format!("-{p3} + {tau1_frac}*{p2}*({p1} + 1) - (1/12 - b/64)*({p1} + 1)*({p1}^2 + 1)");
    b.poly_id(
        &format!("{p3} - {tau1_frac}*{p2} + b*x*y*z*w - (1/9 - {tau1_frac}/3)"),
        Some(raw),
        &[(&ideal_c, eq_sum)],
    )
}

/// Build exact pure-L0 step for `Psi_{5/6, b} - (1/4 - 5/12) >= 0` on `x+y+z+w = 1`.
fn build_7c2_at_5_6(b: &L0Builder, b_p: usize, v: [usize; 4], eq_sum: usize) -> DynResult<usize> {
    let f2_sos = build_7c2_f2_sos(b, v)?;
    let xyzw = b.mul_nn(b.mul_nn(v[0], v[1]), b.mul_nn(v[2], v[3]));
    let raw = b.add(b.scale_nn(1, 6, f2_sos), b.mul_nn(b_p, xyzw));
    // raw = p1^2*(p3 - 5/6*p2*p1 + 1/6*p1^3) + b*x*y*z*w
    // target = p3 - 5/6*p2 + b*x*y*z*w + 1/6
    // target - raw = -p3*(p1^2 - 1) + 5/6*p2*(p1^3 - 1) - 1/6*(p1^5 - 1)
    let p1 = "(x + y + z + w)";
    let p2 = "(x^2 + y^2 + z^2 + w^2)";
    let p3 = "(x^3 + y^3 + z^3 + w^3)";
    let ideal_c = format!(
        "-{p3}*({p1} + 1) + (5/6)*{p2}*({p1}^2 + {p1} + 1) - (1/6)*({p1}^4 + {p1}^3 + {p1}^2 + {p1} + 1)"
    );
    b.poly_id(
        &format!("{p3} - (5/6)*{p2} + b*x*y*z*w + 1/6"),
        Some(raw),
        &[(&ideal_c, eq_sum)],
    )
}

fn build_7c2_bound(regime: usize, loosen: Option<(i64, i64)>) -> DynResult<ProofCert> {
    // Global param assumptions: 0: b > 0.
    // Regime extra assumptions:
    //   R0: 1: a <= tau1; state: 2..5: x,y,z,w>=0, 6: sum=1
    //   R1: 1: a >= tau1, 2: a <= 5/6; state: 3..6: x,y,z,w>=0, 7: sum=1
    //   R2: 1: a >= 5/6, 2: a <= 3/2; state: 3..6: x,y,z,w>=0, 7: sum=1
    //   R3: 1: a >= 3/2; state: 2..5: x,y,z,w>=0, 6: sum=1
    let b = L0Builder::new();
    let b_p = b.assume(0);
    let s_off = if regime == 1 || regime == 2 { 3 } else { 2 };
    let v = [
        b.assume(s_off),
        b.assume(s_off + 1),
        b.assume(s_off + 2),
        b.assume(s_off + 3),
    ];
    let eq_sum = b.assume(s_off + 4);
    let p1 = "(x + y + z + w)";
    let p2 = "(x^2 + y^2 + z^2 + w^2)";
    let p3 = "(x^3 + y^3 + z^3 + w^3)";

    let (bound_num_str, bound_den_i, core_step) = match regime {
        0 => {
            // 192*a <= 112 - 9*b:
            // Goal: OBJ_7C2 >= (16 - 64*a + b)/256 (cleared num: 256*OBJ_7C2 - (16 - 64*a + b))
            let delta192 = b.assume(1); // (112 - 9*b) - 192*a >= 0
            let at_t1 = build_7c2_at_tau1(&b, b_p, v, eq_sum)?;
            let sq6 = b.sum_all(&[
                b.square("x - y")?,
                b.square("x - z")?,
                b.square("x - w")?,
                b.square("y - z")?,
                b.square("y - w")?,
                b.square("z - w")?,
            ])?;
            let extra = b.scale_nn(1, 768, b.mul_nn(delta192, sq6));
            let raw = b.scale_nn(256, 1, b.add(at_t1, extra));
            let ideal_c = format!("256*((112 - 9*b)/192 - a)/4*({p1} + 1)");
            let step = b.poly_id(
                &format!("256*({OBJ_7C2}) - (16 - 64*a + b)"),
                Some(raw),
                &[(&ideal_c, eq_sum)],
            )?;
            ("16 - 64*a + b", 256i64, step)
        }
        1 => {
            // 112 - 9*b <= 192*a <= 160:
            // Goal: OBJ_7C2 >= (1 - 3*a)/9 (cleared num: 9*OBJ_7C2 - (1 - 3*a))
            // W = 160 - (112 - 9*b) = 48 + 9*b > 0
            let a_mt1 = b.assume(1); // 192*a - (112 - 9*b) >= 0
            let f56_ma = b.assume(2); // 160 - 192*a >= 0
            let at_t1 = build_7c2_at_tau1(&b, b_p, v, eq_sum)?;
            let at_56 = build_7c2_at_5_6(&b, b_p, v, eq_sum)?;
            let combined = b.scale_nn(9, 1, b.add(b.mul_nn(a_mt1, at_56), b.mul_nn(f56_ma, at_t1)));
            let w_pos = b.add(b.const_pos(48, 1), b.scale_pos(9, 1, b_p));
            let target_str = format!("9*({OBJ_7C2}) - (1 - 3*a)");
            let w_times = b.poly_id(&format!("(48 + 9*b)*({target_str})"), Some(combined), &[])?;
            let step = b.div_pos(w_times, w_pos, &target_str)?;
            ("1 - 3*a", 9i64, step)
        }
        2 => {
            // 160 <= 192*a <= 288:
            // Goal: OBJ_7C2 >= (1 - 2*a)/4 (cleared num: 4*OBJ_7C2 - (1 - 2*a))
            // W = 288 - 160 = 128
            let a_m56 = b.assume(1); // 192*a - 160 >= 0
            let t32_ma = b.assume(2); // 288 - 192*a >= 0
            let at_56 = build_7c2_at_5_6(&b, b_p, v, eq_sum)?;
            let e3 = b.sum_all(&[
                b.mul_nn(v[0], b.mul_nn(v[1], v[2])),
                b.mul_nn(v[0], b.mul_nn(v[1], v[3])),
                b.mul_nn(v[0], b.mul_nn(v[2], v[3])),
                b.mul_nn(v[1], b.mul_nn(v[2], v[3])),
            ])?;
            let xyzw = b.mul_nn(b.mul_nn(v[0], v[1]), b.mul_nn(v[2], v[3]));
            let at_32_raw = b.add(b.scale_nn(3, 1, e3), b.mul_nn(b_p, xyzw));
            let ideal_32 = format!("(3/2)*{p2} - (1/2)*({p1}^2 + {p1} + 1)");
            let at_32 = b.poly_id(
                &format!("{p3} - (3/2)*{p2} + b*x*y*z*w + 1/2"),
                Some(at_32_raw),
                &[(&ideal_32, eq_sum)],
            )?;
            let combined = b.scale_nn(
                1,
                32,
                b.add(b.mul_nn(a_m56, at_32), b.mul_nn(t32_ma, at_56)),
            );
            let step = b.poly_id(&format!("4*({OBJ_7C2}) - (1 - 2*a)"), Some(combined), &[])?;
            ("1 - 2*a", 4i64, step)
        }
        3 => {
            // 192*a >= 288:
            let a_m32 = b.scale_nn(1, 192, b.assume(1)); // a - 3/2 >= 0
            let e2 = b.sum_all(&[
                b.mul_nn(v[0], v[1]),
                b.mul_nn(v[0], v[2]),
                b.mul_nn(v[0], v[3]),
                b.mul_nn(v[1], v[2]),
                b.mul_nn(v[1], v[3]),
                b.mul_nn(v[2], v[3]),
            ])?;
            let e3 = b.sum_all(&[
                b.mul_nn(v[0], b.mul_nn(v[1], v[2])),
                b.mul_nn(v[0], b.mul_nn(v[1], v[3])),
                b.mul_nn(v[0], b.mul_nn(v[2], v[3])),
                b.mul_nn(v[1], b.mul_nn(v[2], v[3])),
            ])?;
            let xyzw = b.mul_nn(b.mul_nn(v[0], v[1]), b.mul_nn(v[2], v[3]));
            let raw = b.sum_all(&[
                b.scale_nn(3, 1, e3),
                b.scale_nn(2, 1, b.mul_nn(a_m32, e2)),
                b.mul_nn(b_p, xyzw),
            ])?;
            let ideal_c = format!("(3/2)*{p2} - (1/2)*({p1}^2 + {p1} + 1) - (a - 3/2)*({p1} + 1)");
            let step = b.poly_id(
                &format!("({OBJ_7C2}) - (1 - a)"),
                Some(raw),
                &[(&ideal_c, eq_sum)],
            )?;
            ("1 - a", 1i64, step)
        }
        _ => return Err("invalid 7C2 regime".into()),
    };

    let concl = if let Some((en, ed)) = loosen {
        if bound_den_i == 1 {
            let loose = b.add(b.scale_nn(ed, 1, core_step), b.const_pos(en, 1));
            b.poly_id(
                &format!("{ed}*(({OBJ_7C2}) - ({bound_num_str})) + {en}"),
                Some(loose),
                &[],
            )?
        } else {
            let loose = b.add(
                b.scale_nn(ed, 1, core_step),
                b.const_pos(en * bound_den_i, 1),
            );
            b.poly_id(
                &format!(
                    "{ed}*({bound_den_i}*({OBJ_7C2}) - ({bound_num_str})) + {}",
                    en * bound_den_i
                ),
                Some(loose),
                &[],
            )?
        }
    } else {
        core_step
    };
    Ok(b.build(concl))
}

fn build_7c2_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["a".to_string(), "b".to_string()];
    let global_param_assumptions = parse_rels(&["b > 0"])?;
    let vars = vec![
        "x".to_string(),
        "y".to_string(),
        "z".to_string(),
        "w".to_string(),
    ];
    let state_assumptions =
        parse_rels(&["x >= 0", "y >= 0", "z >= 0", "w >= 0", "x + y + z + w = 1"])?;

    // Ordering cert 0: 112 - 9*b <= 160 under b > 0.
    let ord0 = {
        let b = L0Builder::new();
        let bp = b.assume(0);
        let diff = b.add(b.const_pos(48, 1), b.scale_pos(9, 1, bp));
        let c = b.poly_id(&format!("160 - ({TAU1_7C2})"), Some(diff), &[])?;
        b.build(c)
    };
    // Ordering cert 1: 160 <= 288 under b > 0.
    let ord1 = {
        let b = L0Builder::new();
        let c = b.poly_id("288 - 160", Some(b.const_pos(128, 1)), &[])?;
        b.build(c)
    };

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", &format!("192*a <= {TAU1_7C2}")])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7C2} >= (16 - 64*a + b)/256"))?,
        bound_cert: build_7c2_bound(0, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1/4"), ("y", "1/4"), ("z", "1/4"), ("w", "1/4")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_zero_eq_poly()?,
            ],
            equality_cert: cert_zero_eq_poly()?,
        },
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", &format!("192*a >= {TAU1_7C2}"), "192*a <= 160"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7C2} >= (1 - 3*a)/9"))?,
        bound_cert: build_7c2_bound(1, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1/3"), ("y", "1/3"), ("z", "1/3"), ("w", "0")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_zero(),
                cert_zero_eq_poly()?,
            ],
            equality_cert: cert_zero_eq_poly()?,
        },
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "192*a >= 160", "192*a <= 288"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7C2} >= (1 - 2*a)/4"))?,
        bound_cert: build_7c2_bound(2, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1/2"), ("y", "1/2"), ("z", "0"), ("w", "0")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                cert_const_zero(),
                cert_const_zero(),
                cert_zero_eq_poly()?,
            ],
            equality_cert: cert_zero_eq_poly()?,
        },
    };

    let r3 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "192*a >= 288"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_7C2} >= 1 - a"))?,
        bound_cert: build_7c2_bound(3, None)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "1"), ("y", "0"), ("z", "0"), ("w", "0")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_zero(),
                cert_const_zero(),
                cert_const_zero(),
                cert_zero_eq_poly()?,
            ],
            equality_cert: cert_zero_eq_poly()?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2, r3],
        coverage_note:
            "Exhaustive K=4 chain split of 192*a across symbolic (112 - 9*b) < 160 < 288 (b > 0)"
                .to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("192*a")?,
            thresholds: vec![parse(TAU1_7C2)?, parse("160")?, parse("288")?],
            ordering_certs: vec![ord0, ord1],
        },
    })
}

// ============================================================================
// Section 5: Counterexamples (Tightened & Cross-Threshold) + Negative Mutations
// ============================================================================

fn verify_cex(
    params: &[String],
    param_assumptions: &[Relation],
    vars: &[String],
    state_assumptions: &[Relation],
    goal: &Relation,
    pts: &[(&str, BigRational)],
) -> DynResult<bool> {
    let mut variables = params.to_vec();
    variables.extend(vars.iter().cloned());
    let mut assumptions = param_assumptions.to_vec();
    assumptions.extend(state_assumptions.iter().cloned());
    let prob = Problem {
        variables,
        assumptions,
        goal: goal.clone(),
    };
    let mut assignment = BTreeMap::new();
    for (k, v) in pts {
        assignment.insert((*k).to_string(), v.clone());
    }
    let cert = CounterexampleCert {
        assignment,
        precision_bits: 128,
    };
    Ok(verify_counterexample(&prob, &cert).is_ok())
}

struct RegimeMutationResult {
    label: String,
    loosen_rejected: bool,
    tighten_rejected: bool,
    tighten_cex_verified: bool,
}

struct CrossThresholdResult {
    label: String,
    cex_verified: bool,
}

struct StructuralMutationResult {
    label: &'static str,
    rejected: bool,
    error_summary: String,
}

fn check_regime_bound_mutations(
    thm: &PartitionedPiecewiseSharpTheorem,
    regime_idx: usize,
    label: &str,
    loose_goal: Relation,
    loose_bound_cert: ProofCert,
    tight_goal: Relation,
    tight_cex_pts: &[(&str, BigRational)],
) -> DynResult<RegimeMutationResult> {
    let limits = PolyLimits::default();
    let is_bdry = matches!(
        thm.regimes[regime_idx].sharpness,
        SharpnessCert::BoundaryLimit { .. }
    );

    // 1. Loosened mutation: bound_cert succeeds, sharpness MUST fail!
    let mut loose_thm = thm.clone();
    loose_thm.regimes[regime_idx].goal = loose_goal;
    loose_thm.regimes[regime_idx].bound_cert = loose_bound_cert;
    let loosen_rejected = match verify_partitioned_piecewise_sharp(&loose_thm, limits) {
        Err(SharpParamError::RegimeFailed { index, source }) if index == regime_idx => {
            match *source {
                SharpParamError::EqualityProofFailed(_) => !is_bdry,
                SharpParamError::SqueezeProofFailed(_) => is_bdry,
                _ => false,
            }
        }
        _ => false,
    };

    // 2. Tightened mutation: bound_cert MUST fail, AND exact 128-bit counterexample disproves it!
    let mut tight_thm = thm.clone();
    tight_thm.regimes[regime_idx].goal = tight_goal.clone();
    let tighten_rejected = matches!(
        verify_partitioned_piecewise_sharp(&tight_thm, limits),
        Err(SharpParamError::RegimeFailed { index, source })
            if index == regime_idx && matches!(*source, SharpParamError::BoundProofFailed(_))
    );

    let r = &thm.regimes[regime_idx];
    let tighten_cex_verified = verify_cex(
        &r.params,
        &r.param_assumptions,
        &r.vars,
        &r.state_assumptions,
        &tight_goal,
        tight_cex_pts,
    )?;

    Ok(RegimeMutationResult {
        label: label.to_string(),
        loosen_rejected,
        tighten_rejected,
        tighten_cex_verified,
    })
}

fn run_regime_mutations(
    t7a1: &PartitionedPiecewiseSharpTheorem,
    t7a2: &PartitionedPiecewiseSharpTheorem,
    t7b1: &PartitionedPiecewiseSharpTheorem,
    t7b2: &PartitionedPiecewiseSharpTheorem,
    t7c1: &PartitionedPiecewiseSharpTheorem,
    t7c2: &PartitionedPiecewiseSharpTheorem,
) -> DynResult<Vec<RegimeMutationResult>> {
    let mut out = Vec::new();
    let eps = Some((1i64, 1000i64));

    // 7A1 (3 regimes)
    let rhs_7a1 = ["2/(1 + a)", "4/(1 + 2*a + b)", "2/(1 + b)"];
    let cex_7a1: [Vec<(&str, BigRational)>; 3] = [
        vec![
            ("a", rat(2, 1)),
            ("b", rat(1, 2)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 10_000)),
            ("w", rat(1, 10_000)),
        ],
        vec![
            ("a", rat(2, 1)),
            ("b", rat(2, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1)),
        ],
        vec![
            ("a", rat(2, 1)),
            ("b", rat(4, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 10_000)),
            ("z", rat(1, 1)),
            ("w", rat(1, 10_000)),
        ],
    ];
    for i in 0..3 {
        out.push(check_regime_bound_mutations(
            t7a1,
            i,
            &format!("7A1 R{} (+-1/1000)", i + 1),
            parse_relation(&format!("{OBJ_7A1} >= {} - 1/1000", rhs_7a1[i]))?,
            build_7a1_bound(i, eps)?,
            parse_relation(&format!("{OBJ_7A1} >= {} + 1/1000", rhs_7a1[i]))?,
            &cex_7a1[i],
        )?);
    }

    // 7A2 (3 regimes)
    let rhs_7a2 = ["1", "4/(1 + a + b)", "2/(1 + b)"];
    let cex_7a2: [Vec<(&str, BigRational)>; 3] = [
        vec![
            ("a", rat(5, 2)),
            ("b", rat(1, 4)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1_000_000)),
            ("z", rat(1, 1_000_000)),
            ("w", rat(1, 1_000_000)),
        ],
        vec![
            ("a", rat(5, 2)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1)),
        ],
        vec![
            ("a", rat(5, 2)),
            ("b", rat(2, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1_000_000)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1_000_000)),
        ],
    ];
    for i in 0..3 {
        out.push(check_regime_bound_mutations(
            t7a2,
            i,
            &format!("7A2 R{} (+-1/1000)", i + 1),
            parse_relation(&format!("{OBJ_7A2} >= {} - 1/1000", rhs_7a2[i]))?,
            build_7a2_bound(i, eps)?,
            parse_relation(&format!("{OBJ_7A2} >= {} + 1/1000", rhs_7a2[i]))?,
            &cex_7a2[i],
        )?);
    }

    // 7B1 (3 regimes)
    let rhs_7b1 = ["1", "2/(1 + a)", "3/(1 + 2*a - b)"];
    let cex_7b1: [Vec<(&str, BigRational)>; 3] = [
        vec![
            ("a", rat(3, 4)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1_000_000)),
            ("z", rat(1, 1_000_000)),
        ],
        vec![
            ("a", rat(2, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 100_000_000)),
        ],
        vec![
            ("a", rat(4, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
        ],
    ];
    for i in 0..3 {
        out.push(check_regime_bound_mutations(
            t7b1,
            i,
            &format!("7B1 R{} (+-1/1000)", i + 1),
            parse_relation(&format!("{OBJ_7B1} >= {} - 1/1000", rhs_7b1[i]))?,
            build_7b1_bound(i, eps)?,
            parse_relation(&format!("{OBJ_7B1} >= {} + 1/1000", rhs_7b1[i]))?,
            &cex_7b1[i],
        )?);
    }

    // 7B2 (3 regimes)
    let rhs_7b2 = ["2", "(3 + c)/(1 + c)", "12/(c + 4)"];
    let cex_7b2: [Vec<(&str, BigRational)>; 3] = [
        vec![
            ("c", rat(1, 2)),
            ("x", rat(1, 1)),
            ("y", rat(0, 1)),
            ("z", rat(0, 1)),
        ],
        vec![
            ("c", rat(3, 1)),
            ("x", rat(1, 2)),
            ("y", rat(1, 2)),
            ("z", rat(0, 1)),
        ],
        vec![
            ("c", rat(8, 1)),
            ("x", rat(1, 3)),
            ("y", rat(1, 3)),
            ("z", rat(1, 3)),
        ],
    ];
    for i in 0..3 {
        out.push(check_regime_bound_mutations(
            t7b2,
            i,
            &format!("7B2 R{} (+-1/1000)", i + 1),
            parse_relation(&format!("{OBJ_7B2} >= {} - 1/1000", rhs_7b2[i]))?,
            build_7b2_bound(i, eps)?,
            parse_relation(&format!("{OBJ_7B2} >= {} + 1/1000", rhs_7b2[i]))?,
            &cex_7b2[i],
        )?);
    }

    // 7C1 (4 regimes)
    let rhs_7c1 = [
        "((1 - 2*b)^2 - 9*a)/27",
        "((1 - b)^2 - 4*a)/8",
        "1 - a - (b + 2 - a)^2/(2*(b + 1)^2)",
        "1 - a",
    ];
    let cex_7c1: [Vec<(&str, BigRational)>; 4] = [
        vec![
            ("a", rat(0, 1)),
            ("b", rat(0, 1)),
            ("x", rat(1, 3)),
            ("y", rat(1, 3)),
            ("z", rat(1, 3)),
        ],
        vec![
            ("a", rat(1, 1)),
            ("b", rat(0, 1)),
            ("x", rat(1, 2)),
            ("y", rat(1, 2)),
            ("z", rat(0, 1)),
        ],
        vec![
            // Exact rational witness at b=0, a=13/8: s = sqrt(1/4) = 1/2 -> (3/4, 1/4, 0)
            ("a", rat(13, 8)),
            ("b", rat(0, 1)),
            ("x", rat(3, 4)),
            ("y", rat(1, 4)),
            ("z", rat(0, 1)),
        ],
        vec![
            ("a", rat(5, 2)),
            ("b", rat(0, 1)),
            ("x", rat(1, 1)),
            ("y", rat(0, 1)),
            ("z", rat(0, 1)),
        ],
    ];
    for i in 0..4 {
        out.push(check_regime_bound_mutations(
            t7c1,
            i,
            &format!("7C1 R{} (+-1/1000)", i + 1),
            parse_relation(&format!("{OBJ_7C1} >= {} - 1/1000", rhs_7c1[i]))?,
            build_7c1_bound(i, eps)?,
            parse_relation(&format!("{OBJ_7C1} >= {} + 1/1000", rhs_7c1[i]))?,
            &cex_7c1[i],
        )?);
    }

    // 7C2 (4 regimes)
    let rhs_7c2 = ["(16 - 64*a + b)/256", "(1 - 3*a)/9", "(1 - 2*a)/4", "1 - a"];
    let cex_7c2: [Vec<(&str, BigRational)>; 4] = [
        vec![
            ("a", rat(1, 4)),
            ("b", rat(1, 1)),
            ("x", rat(1, 4)),
            ("y", rat(1, 4)),
            ("z", rat(1, 4)),
            ("w", rat(1, 4)),
        ],
        vec![
            ("a", rat(3, 4)),
            ("b", rat(1, 1)),
            ("x", rat(1, 3)),
            ("y", rat(1, 3)),
            ("z", rat(1, 3)),
            ("w", rat(0, 1)),
        ],
        vec![
            ("a", rat(1, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 2)),
            ("y", rat(1, 2)),
            ("z", rat(0, 1)),
            ("w", rat(0, 1)),
        ],
        vec![
            ("a", rat(2, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(0, 1)),
            ("z", rat(0, 1)),
            ("w", rat(0, 1)),
        ],
    ];
    for i in 0..4 {
        out.push(check_regime_bound_mutations(
            t7c2,
            i,
            &format!("7C2 R{} (+-1/1000)", i + 1),
            parse_relation(&format!("{OBJ_7C2} >= {} - 1/1000", rhs_7c2[i]))?,
            build_7c2_bound(i, eps)?,
            parse_relation(&format!("{OBJ_7C2} >= {} + 1/1000", rhs_7c2[i]))?,
            &cex_7c2[i],
        )?);
    }

    Ok(out)
}

/// Verify that extending an adjacent regime's sharp bound across a transition threshold into the
/// neighboring regime is FALSE via exact 128-bit `verify::verify_counterexample` (24 extensions
/// across 12 first-order corners + 2 linear extensions across 7C1's C^1 bifurcations = 26).
fn run_cross_threshold_counterexamples(
    t7a1: &PartitionedPiecewiseSharpTheorem,
    t7a2: &PartitionedPiecewiseSharpTheorem,
    t7b1: &PartitionedPiecewiseSharpTheorem,
    t7b2: &PartitionedPiecewiseSharpTheorem,
    t7c1: &PartitionedPiecewiseSharpTheorem,
    t7c2: &PartitionedPiecewiseSharpTheorem,
) -> DynResult<Vec<CrossThresholdResult>> {
    let mut out = Vec::new();
    let mut check = |thm: &PartitionedPiecewiseSharpTheorem,
                     target_regime_idx: usize,
                     borrowed_bound_regime_idx: usize,
                     label: &str,
                     pts: &[(&str, BigRational)]|
     -> DynResult<()> {
        let target_r = &thm.regimes[target_regime_idx];
        let borrowed_goal = &thm.regimes[borrowed_bound_regime_idx].goal;
        let ok = verify_cex(
            &target_r.params,
            &target_r.param_assumptions,
            &target_r.vars,
            &target_r.state_assumptions,
            borrowed_goal,
            pts,
        )?;
        out.push(CrossThresholdResult {
            label: label.to_string(),
            cex_verified: ok,
        });
        Ok(())
    };

    // 7A1: tau1 = 1, tau2 = 2*a - 1 (test at a = 2 => tau1=1, tau2=3)
    // R1 bound (2/(1+a)) extended into R2 (b=2): fails at (1,1,1,1)
    check(
        t7a1,
        1,
        0,
        "7A1 R1 bound extended past tau1=1 into R2",
        &[
            ("a", rat(2, 1)),
            ("b", rat(2, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1)),
        ],
    )?;
    // R2 bound (4/(1+2a+b)) extended below tau1=1 into R1 (b=1/2): fails at (1,1,1/1000,1/1000)
    check(
        t7a1,
        0,
        1,
        "7A1 R2 bound extended below tau1=1 into R1",
        &[
            ("a", rat(2, 1)),
            ("b", rat(1, 2)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1000)),
            ("w", rat(1, 1000)),
        ],
    )?;
    // R2 bound extended past tau2=3 into R3 (b=4): fails at (1,1/1000,1,1/1000)
    check(
        t7a1,
        2,
        1,
        "7A1 R2 bound extended past tau2=2a-1 into R3",
        &[
            ("a", rat(2, 1)),
            ("b", rat(4, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1000)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1000)),
        ],
    )?;
    // R3 bound (2/(1+b)) extended below tau2=3 into R2 (b=2): fails at (1,1,1,1)
    check(
        t7a1,
        1,
        2,
        "7A1 R3 bound extended below tau2=2a-1 into R2",
        &[
            ("a", rat(2, 1)),
            ("b", rat(2, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1)),
        ],
    )?;

    // 7A2: a = 5/2 => tau1 = 1/2, tau2 = 3/2
    check(
        t7a2,
        1,
        0,
        "7A2 R1 bound extended past tau1=3-a into R2",
        &[
            ("a", rat(5, 2)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1)),
        ],
    )?;
    check(
        t7a2,
        0,
        1,
        "7A2 R2 bound extended below tau1=3-a into R1",
        &[
            ("a", rat(5, 2)),
            ("b", rat(1, 4)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1_000_000)),
            ("z", rat(1, 1_000_000)),
            ("w", rat(1, 1_000_000)),
        ],
    )?;
    check(
        t7a2,
        2,
        1,
        "7A2 R2 bound extended past tau2=a-1 into R3",
        &[
            ("a", rat(5, 2)),
            ("b", rat(2, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1_000_000)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1_000_000)),
        ],
    )?;
    check(
        t7a2,
        1,
        2,
        "7A2 R3 bound extended below tau2=a-1 into R2",
        &[
            ("a", rat(5, 2)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
            ("w", rat(1, 1)),
        ],
    )?;

    // 7B1: b = 1 => tau1 = 1, tau2 = 3
    check(
        t7b1,
        1,
        0,
        "7B1 R1 bound extended past tau1=1 into R2",
        &[
            ("a", rat(2, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1_000_000)),
        ],
    )?;
    check(
        t7b1,
        0,
        1,
        "7B1 R2 bound extended below tau1=1 into R1",
        &[
            ("a", rat(3, 4)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1_000_000)),
            ("z", rat(1, 1_000_000)),
        ],
    )?;
    check(
        t7b1,
        2,
        1,
        "7B1 R2 bound extended past tau2=1+2b into R3",
        &[
            ("a", rat(4, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1)),
        ],
    )?;
    check(
        t7b1,
        1,
        2,
        "7B1 R3 bound extended below tau2=1+2b into R2",
        &[
            ("a", rat(2, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(1, 1)),
            ("z", rat(1, 1_000_000)),
        ],
    )?;

    // 7B2: tau1 = 1, tau2 = 5
    check(
        t7b2,
        1,
        0,
        "7B2 R1 bound extended past tau1=1 into R2",
        &[
            ("c", rat(3, 1)),
            ("x", rat(1, 2)),
            ("y", rat(1, 2)),
            ("z", rat(0, 1)),
        ],
    )?;
    check(
        t7b2,
        0,
        1,
        "7B2 R2 bound extended below tau1=1 into R1",
        &[
            ("c", rat(1, 2)),
            ("x", rat(1, 1)),
            ("y", rat(0, 1)),
            ("z", rat(0, 1)),
        ],
    )?;
    check(
        t7b2,
        2,
        1,
        "7B2 R2 bound extended past tau2=5 into R3",
        &[
            ("c", rat(8, 1)),
            ("x", rat(1, 3)),
            ("y", rat(1, 3)),
            ("z", rat(1, 3)),
        ],
    )?;
    check(
        t7b2,
        1,
        2,
        "7B2 R3 bound extended below tau2=5 into R2",
        &[
            ("c", rat(3, 1)),
            ("x", rat(1, 2)),
            ("y", rat(1, 2)),
            ("z", rat(0, 1)),
        ],
    )?;

    // 7C1: b = 0 => tau1 = 19/36, tau2 = 3/2, tau3 = 2
    // tau1 is a first-order corner (both extensions are FALSE):
    check(
        t7c1,
        1,
        0,
        "7C1 R1 bound extended past tau1 into R2",
        &[
            ("a", rat(1, 1)),
            ("b", rat(0, 1)),
            ("x", rat(1, 2)),
            ("y", rat(1, 2)),
            ("z", rat(0, 1)),
        ],
    )?;
    check(
        t7c1,
        0,
        1,
        "7C1 R2 bound extended below tau1 into R1",
        &[
            ("a", rat(0, 1)),
            ("b", rat(0, 1)),
            ("x", rat(1, 3)),
            ("y", rat(1, 3)),
            ("z", rat(1, 3)),
        ],
    )?;
    // tau2 and tau3 are C^1-smooth second-order bifurcations:
    // extending the linear bounds (R2 into R3, R4 into R3) is FALSE (disproved below);
    // extending the parabolic R3 bound outside [tau2, tau3] is strictly sub-optimal (proved in L0 below).
    check(
        t7c1,
        2,
        1,
        "7C1 R2 linear bound extended past tau2 into R3",
        &[
            ("a", rat(13, 8)),
            ("b", rat(0, 1)),
            ("x", rat(3, 4)),
            ("y", rat(1, 4)),
            ("z", rat(0, 1)),
        ],
    )?;
    check(
        t7c1,
        2,
        3,
        "7C1 R4 linear bound extended below tau3 into R3",
        &[
            ("a", rat(13, 8)),
            ("b", rat(0, 1)),
            ("x", rat(3, 4)),
            ("y", rat(1, 4)),
            ("z", rat(0, 1)),
        ],
    )?;

    // 7C2: b = 1 => tau1 = 7/12 - 3/64 = 103/192, tau2 = 5/6, tau3 = 3/2
    check(
        t7c2,
        1,
        0,
        "7C2 R1 bound extended past tau1 into R2",
        &[
            ("a", rat(3, 4)),
            ("b", rat(1, 1)),
            ("x", rat(1, 3)),
            ("y", rat(1, 3)),
            ("z", rat(1, 3)),
            ("w", rat(0, 1)),
        ],
    )?;
    check(
        t7c2,
        0,
        1,
        "7C2 R2 bound extended below tau1 into R1",
        &[
            ("a", rat(1, 4)),
            ("b", rat(1, 1)),
            ("x", rat(1, 4)),
            ("y", rat(1, 4)),
            ("z", rat(1, 4)),
            ("w", rat(1, 4)),
        ],
    )?;
    check(
        t7c2,
        2,
        1,
        "7C2 R2 bound extended past tau2=5/6 into R3",
        &[
            ("a", rat(1, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 2)),
            ("y", rat(1, 2)),
            ("z", rat(0, 1)),
            ("w", rat(0, 1)),
        ],
    )?;
    check(
        t7c2,
        1,
        2,
        "7C2 R3 bound extended below tau2=5/6 into R2",
        &[
            ("a", rat(3, 4)),
            ("b", rat(1, 1)),
            ("x", rat(1, 3)),
            ("y", rat(1, 3)),
            ("z", rat(1, 3)),
            ("w", rat(0, 1)),
        ],
    )?;
    check(
        t7c2,
        3,
        2,
        "7C2 R3 bound extended past tau3=3/2 into R4",
        &[
            ("a", rat(2, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 1)),
            ("y", rat(0, 1)),
            ("z", rat(0, 1)),
            ("w", rat(0, 1)),
        ],
    )?;
    check(
        t7c2,
        2,
        3,
        "7C2 R4 bound extended below tau3=3/2 into R3",
        &[
            ("a", rat(1, 1)),
            ("b", rat(1, 1)),
            ("x", rat(1, 2)),
            ("y", rat(1, 2)),
            ("z", rat(0, 1)),
            ("w", rat(0, 1)),
        ],
    )?;

    Ok(out)
}

/// Prove in pure L0 that extending 7C1's parabolic R3 bound outside [tau2, tau3] is strictly
/// sub-optimal (loses sharpness everywhere strictly inside R2 or R4).
fn verify_7c1_c1_suboptimality(limits: PolyLimits) -> DynResult<(usize, usize)> {
    // 1. Strictly inside R2 (36*a < 54 - 18*b^2): C2 - C3 = (54 - 18*b^2 - 36*a)^2 / (2592*(b+1)^2) > 0
    // Goal: ((1 - b)^2 - 4*a)/8 > 1 - a - (b + 2 - a)^2/(2*(b + 1)^2)
    // Cleared numerator: 2*(b+1)^2*((1-b)^2 - 4*a) - 8*(2*(b+1)^2*(1-a) - (b+2-a)^2)
    //                  = 2*(3 - b^2 - 2*a)^2 = 2*((54 - 18*b^2 - 36*a)/18)^2 > 0!
    let p_r2 = Problem {
        variables: vec!["a".to_string(), "b".to_string()],
        assumptions: parse_rels(&["b > -1", "5*b < 1", &format!("36*a < {TAU2_7C1}")])?,
        goal: parse_relation("((1 - b)^2 - 4*a)/8 > 1 - a - (b + 2 - a)^2/(2*(b + 1)^2)")?,
    };
    let b1 = L0Builder::new();
    let bp1 = b1.assume(0);
    let diff_pos = b1.assume(2); // (54 - 18*b^2) - 36*a > 0
    let d_rhs = b1.scale_pos(2, 1, b1.mul_pos(bp1, bp1));
    b1.guard("2*(b + 1)^2", d_rhs)?;
    let sq_pos = b1.scale_pos(1, 162, b1.mul_pos(diff_pos, diff_pos));
    let c1 = b1.poly_id(
        "2*(b + 1)^2*((1 - b)^2 - 4*a) - 8*(2*(b + 1)^2*(1 - a) - (b + 2 - a)^2)",
        Some(sq_pos),
        &[],
    )?;
    let cert1 = b1.build(c1);
    verify_proof(&p_r2, &cert1, limits)?;

    // 2. Strictly inside R4 (36*a > 36*b + 72): C4 - C3 = (a - b - 2)^2 / (2*(b+1)^2) > 0
    let p_r4 = Problem {
        variables: vec!["a".to_string(), "b".to_string()],
        assumptions: parse_rels(&["b > -1", "5*b < 1", &format!("36*a > {TAU3_7C1}")])?,
        goal: parse_relation("1 - a > 1 - a - (b + 2 - a)^2/(2*(b + 1)^2)")?,
    };
    let b2 = L0Builder::new();
    let bp1_2 = b2.assume(0);
    let diff_pos2 = b2.assume(2); // 36*a - (36*b + 72) > 0
    let d_rhs2 = b2.scale_pos(2, 1, b2.mul_pos(bp1_2, bp1_2));
    b2.guard("2*(b + 1)^2", d_rhs2)?;
    let sq_pos2 = b2.scale_pos(1, 1296, b2.mul_pos(diff_pos2, diff_pos2));
    let c2 = b2.poly_id(
        "2*(b + 1)^2*(1 - a) - (2*(b + 1)^2*(1 - a) - (b + 2 - a)^2)",
        Some(sq_pos2),
        &[],
    )?;
    let cert2 = b2.build(c2);
    verify_proof(&p_r4, &cert2, limits)?;

    Ok((cert1.step_count(), cert2.step_count()))
}

fn run_structural_mutations(
    t7a1: &PartitionedPiecewiseSharpTheorem,
    t7a2: &PartitionedPiecewiseSharpTheorem,
    t7b1: &PartitionedPiecewiseSharpTheorem,
    t7b2: &PartitionedPiecewiseSharpTheorem,
    t7c1: &PartitionedPiecewiseSharpTheorem,
    t7c2: &PartitionedPiecewiseSharpTheorem,
) -> DynResult<Vec<StructuralMutationResult>> {
    let limits = PolyLimits::default();
    let mut out = Vec::new();
    let mut push_check = |label: &'static str,
                          mutated: &PartitionedPiecewiseSharpTheorem,
                          pred: fn(&SharpParamError) -> bool| {
        match verify_partitioned_piecewise_sharp(mutated, limits) {
            Err(e) => out.push(StructuralMutationResult {
                label,
                rejected: pred(&e),
                error_summary: format!("{e}"),
            }),
            Ok(_) => out.push(StructuralMutationResult {
                label,
                rejected: false,
                error_summary: "ACCEPTED (SOUNDNESS FAILURE)".to_string(),
            }),
        }
    };

    // 1. Inverted ordering_certs on 7A1 (swap thresholds 1 and 2*a - 1)
    let mut m1 = t7a1.clone();
    if let PartitionCert::ExhaustiveChainSplit { thresholds, .. } = &mut m1.partition {
        thresholds.swap(0, 1);
    }
    push_check("Inverted thresholds/ordering_certs (7A1)", &m1, |e| {
        matches!(e, SharpParamError::ThresholdOrderingProofFailed { .. })
    });

    // 2. Inverted ordering_certs on 7C1 symbolic quadratic boundary (swap tau2 and tau3)
    let mut m2 = t7c1.clone();
    if let PartitionCert::ExhaustiveChainSplit { thresholds, .. } = &mut m2.partition {
        thresholds.swap(1, 2);
    }
    push_check(
        "Inverted symbolic quadratic ordering_certs (7C1)",
        &m2,
        |e| matches!(e, SharpParamError::ThresholdOrderingProofFailed { .. }),
    );

    // 3. OrderingCertCountMismatch (drop ordering_cert from 7C1)
    let mut m3 = t7c1.clone();
    if let PartitionCert::ExhaustiveChainSplit { ordering_certs, .. } = &mut m3.partition {
        ordering_certs.pop();
    }
    push_check("Missing ordering_cert count mismatch (7C1)", &m3, |e| {
        matches!(e, SharpParamError::OrderingCertCountMismatch { .. })
    });

    // 4. Missing interior upper bound (7A1 R2 drops b <= 2*a - 1)
    let mut m4 = t7a1.clone();
    m4.regimes[1].param_assumptions.pop();
    push_check("Missing interior upper bound (7A1 R2)", &m4, |e| {
        matches!(e, SharpParamError::RegimeCoverageGap(_))
    });

    // 5. Missing interior lower bound (7C2 R2 drops a >= tau1)
    let mut m5 = t7c2.clone();
    m5.regimes[1].param_assumptions.remove(1);
    push_check("Missing interior lower bound (7C2 R2)", &m5, |e| {
        matches!(e, SharpParamError::RegimeCoverageGap(_))
    });

    // 6..11. Strict-strict boundary gap (< vs >) on ALL 6 theorems!
    let mut m6 = t7a1.clone();
    m6.regimes[0].param_assumptions[2] = parse_relation("b < 1")?;
    m6.regimes[1].param_assumptions[2] = parse_relation("b > 1")?;
    push_check("Strict-strict boundary gap at tau1 (7A1)", &m6, |e| {
        matches!(e, SharpParamError::RegimeCoverageGap(_))
    });

    let mut m7 = t7a2.clone();
    m7.regimes[1].param_assumptions[4] = parse_relation("b < a - 1")?;
    m7.regimes[2].param_assumptions[3] = parse_relation("b > a - 1")?;
    push_check("Strict-strict boundary gap at tau2 (7A2)", &m7, |e| {
        matches!(e, SharpParamError::RegimeCoverageGap(_))
    });

    let mut m8 = t7b1.clone();
    m8.regimes[0].param_assumptions[3] = parse_relation("a < 1")?;
    m8.regimes[1].param_assumptions[3] = parse_relation("a > 1")?;
    push_check("Strict-strict boundary gap at tau1 (7B1)", &m8, |e| {
        matches!(e, SharpParamError::RegimeCoverageGap(_))
    });

    let mut m9 = t7b2.clone();
    m9.regimes[1].param_assumptions[2] = parse_relation("c < 5")?;
    m9.regimes[2].param_assumptions[1] = parse_relation("c > 5")?;
    push_check("Strict-strict boundary gap at tau2 (7B2)", &m9, |e| {
        matches!(e, SharpParamError::RegimeCoverageGap(_))
    });

    let mut m10 = t7c1.clone();
    m10.regimes[1].param_assumptions[3] = parse_relation(&format!("36*a < {TAU2_7C1}"))?;
    m10.regimes[2].param_assumptions[2] = parse_relation(&format!("36*a > {TAU2_7C1}"))?;
    push_check("Strict-strict boundary gap at tau2 (7C1)", &m10, |e| {
        matches!(e, SharpParamError::RegimeCoverageGap(_))
    });

    let mut m11 = t7c2.clone();
    m11.regimes[2].param_assumptions[2] = parse_relation("192*a < 288")?;
    m11.regimes[3].param_assumptions[1] = parse_relation("192*a > 288")?;
    push_check("Strict-strict boundary gap at tau3 (7C2)", &m11, |e| {
        matches!(e, SharpParamError::RegimeCoverageGap(_))
    });

    // 12. Mismatched regime objective (7B1 R2 alters LHS)
    let mut m12 = t7b1.clone();
    m12.regimes[1].goal = parse_relation("x/(x + a*(y + z) - b*sqrt(y)*sqrt(z)) >= 2/(1 + a)")?;
    push_check("Mismatched regime objective LHS (7B1 R2)", &m12, |e| {
        matches!(e, SharpParamError::RegimeProblemMismatch { .. })
    });

    // 13. Mismatched regime objective (7C2 R3 drops + b*x*y*z*w)
    let mut m13 = t7c2.clone();
    m13.regimes[2].goal =
        parse_relation("(x^3 + y^3 + z^3 + w^3) - a*(x^2 + y^2 + z^2 + w^2) >= 1/4 - a/2")?;
    push_check("Mismatched regime objective LHS (7C2 R3)", &m13, |e| {
        matches!(e, SharpParamError::RegimeProblemMismatch { .. })
    });

    // 14. Fewer than 3 regimes (K = 2) under ExhaustiveChainSplit (7A1 truncated)
    let mut m14 = t7a1.clone();
    m14.regimes.truncate(2);
    push_check(
        "Fewer than 3 regimes (K=2) in ExhaustiveChainSplit (7A1)",
        &m14,
        |e| matches!(e, SharpParamError::RegimeCoverageGap(_)),
    );

    // 15. Wrong threshold count (K=4 with only 2 thresholds on 7C1)
    let mut m15 = t7c1.clone();
    if let PartitionCert::ExhaustiveChainSplit { thresholds, .. } = &mut m15.partition {
        thresholds.pop();
    }
    push_check("Threshold count mismatch for K=4 chain (7C1)", &m15, |e| {
        matches!(e, SharpParamError::RegimeCoverageGap(_))
    });

    Ok(out)
}

fn run() -> DynResult<()> {
    let wall_start = Instant::now();
    let threads = std::thread::available_parallelism()
        .map(|n| n.get().min(MAX_THREADS))
        .unwrap_or(8);
    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build_global();

    println!(
        "=== Track A Stage 7.2 — Multi-Phase (K = 3, K = 4) Pure-L0 Sharp Parametric Discovery (threads={threads}) ==="
    );

    // 1. Leak-free numerical discovery scans (strictly labeled EvidenceLevel::Numeric)
    println!("\n[1/4] Running leak-free numerical discovery scans (evidence: numeric)...");
    let scans = run_numeric_scans();
    for s in &scans {
        println!(
            "  [numeric] {:40} | params={:2} states={:3} | matched={} | min_margin={:+.3e}",
            s.name, s.param_points, s.state_points, s.all_regimes_matched, s.worst_margin
        );
        if !s.all_regimes_matched {
            return Err(format!("numeric scan failed for {}", s.name).into());
        }
    }

    // 2. Build and independently replay all 6 multi-phase theorems in pure L0
    println!(
        "\n[2/4] Verifying 6 multi-phase theorems via verify_partitioned_piecewise_sharp (ExhaustiveChainSplit)..."
    );
    let limits = PolyLimits::default();
    let t7a1 = build_7a1_theorem()?;
    let t7a2 = build_7a2_theorem()?;
    let t7b1 = build_7b1_theorem()?;
    let t7b2 = build_7b2_theorem()?;
    let t7c1 = build_7c1_theorem()?;
    let t7c2 = build_7c2_theorem()?;

    let all_theorems: [(&str, &PartitionedPiecewiseSharpTheorem); 6] = [
        ("7A1 (4-var cyclic rational, K=3)", &t7a1),
        ("7A2 (4-var cyclic radical-denom, K=3)", &t7a2),
        ("7B1 (3-var cyclic radical-denom, K=3)", &t7b1),
        ("7B2 (3-var symmetric rational, K=3)", &t7b2),
        ("7C1 (3-var shifted quartic, K=4)", &t7c1),
        ("7C2 (4-var four-stratum simplex, K=4)", &t7c2),
    ];

    let mut total_steps = 0usize;
    let mut total_regimes = 0usize;
    let mut k3_count = 0usize;
    let mut k4_count = 0usize;
    for (name, thm) in &all_theorems {
        let t0 = Instant::now();
        let verdict = verify_partitioned_piecewise_sharp(thm, limits)
            .map_err(|e| format!("{name} verification failed: {e}"))?;
        let dt_ms = t0.elapsed().as_secs_f64() * 1000.0;
        if verdict.evidence != EvidenceLevel::Proved
            || verdict.coverage != PiecewiseCoverage::ExhaustiveChainSplit
        {
            return Err(format!("{name} returned unexpected verdict: {verdict:?}").into());
        }
        let k = verdict.regime_verdicts.len();
        if k == 3 {
            k3_count += 1;
        } else if k == 4 {
            k4_count += 1;
        }
        let regime_sum: usize = verdict.regime_verdicts.iter().map(|r| r.total_steps).sum();
        let ord_steps = verdict.total_steps.saturating_sub(regime_sum);
        let kinds: Vec<&str> = verdict
            .regime_verdicts
            .iter()
            .map(|r| match r.sharpness_kind {
                SharpnessKind::Attained => "Att",
                SharpnessKind::BoundaryLimit => "Bdry",
            })
            .collect();
        let r_steps: Vec<usize> = verdict
            .regime_verdicts
            .iter()
            .map(|r| r.total_steps)
            .collect();
        total_steps = total_steps.saturating_add(verdict.total_steps);
        total_regimes += k;
        println!(
            "  [proved]  {:40} | K={} | ord_steps={:2} | regime_steps={:?} | total={:5} | kinds={:?} | {:.1} ms",
            name, k, ord_steps, r_steps, verdict.total_steps, kinds, dt_ms
        );
    }
    println!(
        "  Totals: 6 theorems ({k3_count} K=3, {k4_count} K=4), {total_regimes} regimes, {total_steps} L0 steps (0 false proofs)."
    );

    // 3. Exact 128-bit counterexamples (tightened bounds + cross-threshold extensions)
    println!("\n[3/4] Running per-regime bound mutations and exact 128-bit counterexamples...");
    let reg_muts = run_regime_mutations(&t7a1, &t7a2, &t7b1, &t7b2, &t7c1, &t7c2)?;
    let mut reg_mut_rejected = 0usize;
    let mut tight_cex_ok = 0usize;
    for r in &reg_muts {
        if r.loosen_rejected {
            reg_mut_rejected += 1;
        }
        if r.tighten_rejected {
            reg_mut_rejected += 1;
        }
        if r.tighten_cex_verified {
            tight_cex_ok += 1;
        }
        println!(
            "  {:24} | loosen_rej={} | tighten_rej={} | tighten_cex={}",
            r.label, r.loosen_rejected, r.tighten_rejected, r.tighten_cex_verified
        );
        if !r.loosen_rejected || !r.tighten_rejected || !r.tighten_cex_verified {
            return Err(format!("regime mutation or counterexample failed for {}", r.label).into());
        }
    }

    println!("\n  Cross-threshold regime-extension counterexamples (128-bit exact):");
    let cross_cex = run_cross_threshold_counterexamples(&t7a1, &t7a2, &t7b1, &t7b2, &t7c1, &t7c2)?;
    let mut cross_cex_ok = 0usize;
    for c in &cross_cex {
        if c.cex_verified {
            cross_cex_ok += 1;
        }
        println!("  [disproved={}] {}", c.cex_verified, c.label);
        if !c.cex_verified {
            return Err(format!("cross-threshold counterexample failed: {}", c.label).into());
        }
    }
    let (sub_r2_steps, sub_r4_steps) = verify_7c1_c1_suboptimality(limits)?;
    println!(
        "  [proved]         7C1 C^1-bifurcation strict sub-optimality of parabolic R3 outside [tau2, tau3] ({sub_r2_steps} + {sub_r4_steps} L0 steps)"
    );

    // 4. ExhaustiveChainSplit structural negative mutation battery
    println!("\n[4/4] Running ExhaustiveChainSplit structural negative mutation battery...");
    let struct_muts = run_structural_mutations(&t7a1, &t7a2, &t7b1, &t7b2, &t7c1, &t7c2)?;
    let mut struct_rej = 0usize;
    for m in &struct_muts {
        if m.rejected {
            struct_rej += 1;
        }
        println!(
            "  [rejected={}] {:54} | {}",
            m.rejected, m.label, m.error_summary
        );
        if !m.rejected {
            return Err(format!("structural mutation was not rejected: {}", m.label).into());
        }
    }

    let total_muts_tested = reg_muts.len() * 2 + struct_muts.len();
    let total_muts_rejected = reg_mut_rejected + struct_rej;
    let total_cex_tested = reg_muts.len() + cross_cex.len();
    let total_cex_verified = tight_cex_ok + cross_cex_ok;
    let wall_s = wall_start.elapsed().as_secs_f64();

    println!("\n=== Stage 7.2 Summary ===");
    println!(
        "  Multi-phase theorems verified (proved): 6 ({k3_count} K=3, {k4_count} K=4; {total_regimes} regimes)"
    );
    println!("  Total pure-L0 steps replayed:           {total_steps} (0 false proofs)");
    println!(
        "  Exact 128-bit counterexamples verified: {total_cex_verified}/{total_cex_tested} ({tight_cex_ok} tightened + {cross_cex_ok} cross-threshold)"
    );
    println!(
        "  Negative mutations rejected:            {total_muts_rejected}/{total_muts_tested} (0 accepted)"
    );
    println!("  Wall time:                              {wall_s:.2} s");
    Ok(())
}

fn main() {
    if let Err(err) = run() {
        eprintln!("sharp_stage7 error: {err}");
        std::process::exit(1);
    }
}
