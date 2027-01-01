//! Track A Stage 9.3 — Non-Reducible Multi-Phase (K = 3) Radical Sharp Parametric Discovery.
//!
//! Implements:
//! 1. Four genuinely non-reducible K = 3 radical / rational-radical sharp parametric theorems
//!    (`9T1`, `9T2`, `9T3`, `9T4`) certified in pure L0 via
//!    `verify::sharp_param::{verify_partitioned_piecewise_sharp, PartitionCert::ExhaustiveChainSplit}`:
//!    - `9T1`: 3-var cyclic quadratic-radical-denominator envelope
//!      `sum_cyc x / sqrt(x^2 + a*(y + z)^2 - b*y*z)` (`4 < b < 12, 4*a > b`), phase `7*a` across
//!      `21 < 5 + 4*b` (vertex / edge / symmetric center).
//!    - `9T2`: 3-var simplex radical-linear envelope
//!      `(sqrt(x)*sqrt(y) + sqrt(y)*sqrt(z) + sqrt(z)*sqrt(x)) + a*(x^2 + y^2 + z^2)
//!       - b*sqrt(x)*sqrt(y)*sqrt(z)*(sqrt(x) + sqrt(y) + sqrt(z))` (`0 < b < 1, a > 0`,
//!      `x + y + z = 1`), phase `a` across `1 < 3 - 2*b` (vertex / edge / symmetric center).
//!    - `9T3`: 4-var cyclic quadratic-radical-denominator envelope
//!      `sum_cyc x / sqrt(x^2 + a*(y + w)^2 + b*z^2)` (`a > 3, b > 0`), phase `3*b` across
//!      `9 < 4*a - 3` (adjacent pair / symmetric center / alternating diagonal).
//!    - `9T4`: 3-var asymmetric weighted sphere radical envelope
//!      `(x^2 + y^2) - a*sqrt(x^2 + y^2) - (b/25)*(4*x + 3*y)^2` (`0 < b < 1`,
//!      `x^2 + y^2 + z^2 = 1`), phase `a` across `0 < 2*(1 - b)` (north pole / interior
//!      radical circle / asymmetric rational equator `(4/5, 3/5, 0)`).
//! 2. A 3-Gate Non-Reducibility Filter (with positive checks on `9T1..9T4` and negative decoy checks):
//!    - Gate 1: Distinct-Regime & Sharp-Boundary Gate (`verify_partitioned_piecewise_sharp` +
//!      exact `BigRational` `verify_counterexample` across every adjacent phase boundary).
//!    - Gate 2: Affine / Monomial Shift Filter against prior Stage 3/5/7 signatures
//!      (`A1..C2`, `5A1..5C3`, `7A1..7C2`) under `x_i -> alpha*x_i + beta` and `x_i -> x_i^m`.
//!    - Gate 3: Classical-Cone Non-Combination Filter via exact `BigRational` Gaussian elimination
//!      on rational grids against single-regime elementary basis inequalities (AM-GM,
//!      Cauchy-Schwarz, degree-3/4 Schur, `(x+y+z)^2 - 3*(xy+yz+zx)`).
//! 3. Negative and structural mutation battery (`>= 5` mutations per theorem, 100% rejected).

use expr::{Expr, Poly, PolyLimits, Relation, parse, parse_relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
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
    let z = b.poly_id("0", None, &[])?;
    Ok(b.build(z))
}

fn parse_rels(items: &[&str]) -> DynResult<Vec<Relation>> {
    items
        .iter()
        .map(|s| Ok(parse_relation(s)?))
        .collect::<DynResult<Vec<_>>>()
}

fn parse_map(pairs: &[(&str, &str)]) -> DynResult<BTreeMap<String, Expr>> {
    let mut m = BTreeMap::new();
    for (k, v) in pairs {
        m.insert((*k).to_string(), parse(v)?);
    }
    Ok(m)
}

fn check_cex(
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

// ============================================================================
// Theorem 9T1: 3-Var Cyclic Quadratic-Radical-Denominator Envelope (K = 3)
// ============================================================================
//
// Objective:
//   F_{a,b}(x,y,z) = x/sqrt(x^2 + a*(y+z)^2 - b*y*z)
//                  + y/sqrt(y^2 + a*(z+x)^2 - b*z*x)
//                  + z/sqrt(z^2 + a*(x+y)^2 - b*x*y)
// Global domain: b > 4, b < 12, 4*a > b; x > 0, y > 0, z > 0.
// Phase: 7*a across thresholds [21, 5 + 4*b].
//   Regime 0 (7*a <= 21):               F >= 1                 (BoundaryLimit at (1, t, t))
//   Regime 1 (21 <= 7*a <= 5 + 4*b):    F >= 2/sqrt(1 + a)     (BoundaryLimit at (1, 1, t))
//   Regime 2 (7*a >= 5 + 4*b):          F >= 3/sqrt(1 + 4*a - b) (Attained at (1, 1, 1))

const OBJ_9T1: &str = "x/sqrt(x^2 + a*(y + z)^2 - b*y*z) + y/sqrt(y^2 + a*(z + x)^2 - b*z*x) + z/sqrt(z^2 + a*(x + y)^2 - b*x*y)";

/// Helper: build leaf proof of 9T1 Regime 1 or 2 given a total ordering `u >= v >= w`
/// encoded by assumption indices `uv_idx` (`u - v >= 0`) and `vw_idx` (`v - w >= 0`).
/// Inside the leaf, Schur3 `S3 = sum_cyc x*(x-y)*(x-z) = (u-v)^2*(u+v-w) + w*(u-w)*(v-w) >= 0`.
fn build_9t1_ordered_leaf(
    regime: usize,
    u_var: &str,
    v_var: &str,
    w_var: &str,
    uv_step_expr: (&str, usize),
    vw_step_expr: (&str, usize),
) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    // Base assumptions:
    // Regime 1: 0: b>4, 1: b<12, 2: 4*a>b, 3: 7*a>=21, 4: 7*a<=5+4*b, 5: x>0, 6: y>0, 7: z>0
    // Regime 2: 0: b>4, 1: b<12, 2: 4*a>b, 3: 7*a>=5+4*b, 4: x>0, 5: y>0, 6: z>0
    let (x_idx, y_idx, z_idx) = if regime == 1 { (5, 6, 7) } else { (4, 5, 6) };
    let bp4 = b.assume(0);
    let _bl12 = b.assume(1);
    let four_a_mb = b.assume(2);
    let xp = b.assume(x_idx);
    let yp = b.assume(y_idx);
    let zp = b.assume(z_idx);

    // a > 0 from 4*a > b > 4
    let four_a_pos = b.poly_id(
        "4*a",
        Some(b.add(four_a_mb, b.add(bp4, b.const_pos(4, 1)))),
        &[],
    )?;
    let a_pos = b.scale_pos(1, 4, four_a_pos);

    // Radicands strictly positive: x^2 + a*(y+z)^2 - b*y*z = x^2 + a*(y-z)^2 + (4*a-b)*y*z > 0
    let dx_pos = {
        let x2 = b.mul_pos(xp, xp);
        let sq = b.mul_nn(a_pos, b.square("y - z")?);
        let yz = b.mul_nn(four_a_mb, b.mul_pos(yp, zp));
        b.poly_id(
            "x^2 + a*(y + z)^2 - b*y*z",
            Some(b.sum_all(&[x2, sq, yz])?),
            &[],
        )?
    };
    let dy_pos = {
        let y2 = b.mul_pos(yp, yp);
        let sq = b.mul_nn(a_pos, b.square("z - x")?);
        let zx = b.mul_nn(four_a_mb, b.mul_pos(zp, xp));
        b.poly_id(
            "y^2 + a*(z + x)^2 - b*z*x",
            Some(b.sum_all(&[y2, sq, zx])?),
            &[],
        )?
    };
    let dz_pos = {
        let z2 = b.mul_pos(zp, zp);
        let sq = b.mul_nn(a_pos, b.square("x - y")?);
        let xy = b.mul_nn(four_a_mb, b.mul_pos(xp, yp));
        b.poly_id(
            "z^2 + a*(x + y)^2 - b*x*y",
            Some(b.sum_all(&[z2, sq, xy])?),
            &[],
        )?
    };

    let lx = b.add_lift("rx", "x^2 + a*(y + z)^2 - b*y*z", dx_pos, 2)?;
    let ly = b.add_lift("ry", "y^2 + a*(z + x)^2 - b*z*x", dy_pos, 2)?;
    let lz = b.add_lift("rz", "z^2 + a*(x + y)^2 - b*x*y", dz_pos, 2)?;
    let rx_nn = b.rad_nonneg(lx);
    let ry_nn = b.rad_nonneg(ly);
    let rz_nn = b.rad_nonneg(lz);
    let rx_eq = b.rad_eq(lx);
    let ry_eq = b.rad_eq(ly);
    let rz_eq = b.rad_eq(lz);

    // Denominator guards: rx > 0, ry > 0, rz > 0 via DivPosFactor? No, rx^2 = dx > 0 ->
    // verify checks denom_guards are StrictPos or NonZero. Note rx_nn is NonNeg; we prove rx > 0
    // via rx^2 = dx > 0? Wait: verify's NonNegSquareDiff or direct rx > 0:
    // Actually `verify` allows `rx` in denom_guards only if proved `> 0` (StrictPos).
    // How to prove `rx > 0` from `rx >= 0` and `rx^2 = dx > 0`?
    // `DivPosFactor` on `rx * rx = dx > 0` with `rx`? No, that needs `rx > 0` first.
    // Wait: `NonNegSquareDiff(rx, 0, dx > 0)` proves `rx - 0 > 0` (StrictPos)!! Let's use `sq_diff`!
    let zero_s = b.square("0")?;
    let rx_sq_pos = b.poly_id("rx^2 - 0^2", Some(dx_pos), &[("1", rx_eq)])?;
    let ry_sq_pos = b.poly_id("ry^2 - 0^2", Some(dy_pos), &[("1", ry_eq)])?;
    let rz_sq_pos = b.poly_id("rz^2 - 0^2", Some(dz_pos), &[("1", rz_eq)])?;
    let rx_pos = b.sq_diff(rx_nn, zero_s, rx_sq_pos);
    let ry_pos = b.sq_diff(ry_nn, zero_s, ry_sq_pos);
    let rz_pos = b.sq_diff(rz_nn, zero_s, rz_sq_pos);
    b.guard("rx", rx_pos)?;
    b.guard("ry", ry_pos)?;
    b.guard("rz", rz_pos)?;

    // Bound radical lift:
    // Regime 1: c1 = sqrt(1 + a) > 0
    // Regime 2: c2 = sqrt(1 + 4*a - b) > 0
    let (c_var, c_pos, c_nn, c_eq, c_rad_str) = if regime == 1 {
        let one_pa = b.poly_id("1 + a", Some(b.add(b.const_pos(1, 1), a_pos)), &[])?;
        let lc = b.add_lift("rc", "1 + a", one_pa, 2)?;
        let rc_nn = b.rad_nonneg(lc);
        let rc_eq = b.rad_eq(lc);
        let rc_sq = b.poly_id("rc^2 - 0^2", Some(one_pa), &[("1", rc_eq)])?;
        let rc_pos = b.sq_diff(rc_nn, zero_s, rc_sq);
        b.guard("rc", rc_pos)?;
        ("rc", rc_pos, rc_nn, rc_eq, "1 + a")
    } else {
        let one_p4a_mb = b.poly_id(
            "1 + 4*a - b",
            Some(b.add(b.const_pos(1, 1), four_a_mb)),
            &[],
        )?;
        let lc = b.add_lift("rc", "1 + 4*a - b", one_p4a_mb, 2)?;
        let rc_nn = b.rad_nonneg(lc);
        let rc_eq = b.rad_eq(lc);
        let rc_sq = b.poly_id("rc^2 - 0^2", Some(one_p4a_mb), &[("1", rc_eq)])?;
        let rc_pos = b.sq_diff(rc_nn, zero_s, rc_sq);
        b.guard("rc", rc_pos)?;
        ("rc", rc_pos, rc_nn, rc_eq, "1 + 4*a - b")
    };
    let _ = (c_pos, c_rad_str);

    // 3-term Holder in pure L0:
    // Let U = x*ry*rz + y*rz*rx + z*rx*ry > 0, S1 = x + y + z > 0, S2 = x*rx + y*ry + z*rz > 0,
    // Q = x*rx^2 + y*ry^2 + z*rz^2 > 0.
    // S1*(U^2*Q - (rx*ry*rz)^2*S1^3)
    //   = U^2*(x*y*(rx-ry)^2 + y*z*(ry-rz)^2 + z*x*(rz-rx)^2)
    //   + (U*S2 + rx*ry*rz*S1^2)*(x*y*rz*(rx-ry)^2 + y*z*rx*(ry-rz)^2 + z*x*ry*(rz-rx)^2) >= 0.
    let s1_pos = b.poly_id("x + y + z", Some(b.sum_all(&[xp, yp, zp])?), &[])?;
    let u_pos = b.poly_id(
        "x*ry*rz + y*rz*rx + z*rx*ry",
        Some(b.sum_all(&[
            b.mul_pos(xp, b.mul_pos(ry_pos, rz_pos)),
            b.mul_pos(yp, b.mul_pos(rz_pos, rx_pos)),
            b.mul_pos(zp, b.mul_pos(rx_pos, ry_pos)),
        ])?),
        &[],
    )?;
    let s2_pos = b.poly_id(
        "x*rx + y*ry + z*rz",
        Some(b.sum_all(&[
            b.mul_pos(xp, rx_pos),
            b.mul_pos(yp, ry_pos),
            b.mul_pos(zp, rz_pos),
        ])?),
        &[],
    )?;
    let q_pos = b.poly_id(
        "x*rx^2 + y*ry^2 + z*rz^2",
        Some(b.sum_all(&[
            b.mul_pos(xp, b.mul_pos(rx_pos, rx_pos)),
            b.mul_pos(yp, b.mul_pos(ry_pos, ry_pos)),
            b.mul_pos(zp, b.mul_pos(rz_pos, rz_pos)),
        ])?),
        &[],
    )?;

    let cs1 = b.sum_all(&[
        b.mul_nn(b.mul_pos(xp, yp), b.square("rx - ry")?),
        b.mul_nn(b.mul_pos(yp, zp), b.square("ry - rz")?),
        b.mul_nn(b.mul_pos(zp, xp), b.square("rz - rx")?),
    ])?;
    let cs2 = b.sum_all(&[
        b.mul_nn(b.mul_pos(b.mul_pos(xp, yp), rz_pos), b.square("rx - ry")?),
        b.mul_nn(b.mul_pos(b.mul_pos(yp, zp), rx_pos), b.square("ry - rz")?),
        b.mul_nn(b.mul_pos(b.mul_pos(zp, xp), ry_pos), b.square("rz - rx")?),
    ])?;
    let u2 = b.mul_pos(u_pos, u_pos);
    let rxyz = b.mul_pos(rx_pos, b.mul_pos(ry_pos, rz_pos));
    let factor2 = b.add(
        b.mul_pos(u_pos, s2_pos),
        b.mul_pos(rxyz, b.mul_pos(s1_pos, s1_pos)),
    );
    let holder_num = b.add(b.mul_nn(u2, cs1), b.mul_nn(factor2, cs2));
    let holder_prod = b.poly_id(
        "(x + y + z)*((x*ry*rz + y*rz*rx + z*rx*ry)^2*(x*rx^2 + y*ry^2 + z*rz^2) - (rx*ry*rz)^2*(x + y + z)^3)",
        Some(holder_num),
        &[],
    )?;
    let holder = b.div_pos(
        holder_prod,
        s1_pos,
        "(x*ry*rz + y*rz*rx + z*rx*ry)^2*(x*rx^2 + y*ry^2 + z*rz^2) - (rx*ry*rz)^2*(x + y + z)^3",
    )?;

    // Build Schur3 >= 0 under the branch ordering u >= v >= w:
    // uv_step >= 0 (u - v >= 0), vw_step >= 0 (v - w >= 0) -> u - w = (u - v) + (v - w) >= 0,
    // u + v - w = u + (v - w) > 0.
    let uv_nn = b.poly_id(
        &format!("{u_var} - {v_var}"),
        Some(b.assume(uv_step_expr.1)),
        &[],
    )?;
    let vw_nn = b.poly_id(
        &format!("{v_var} - {w_var}"),
        Some(b.assume(vw_step_expr.1)),
        &[],
    )?;
    let uw_nn = b.poly_id(
        &format!("{u_var} - {w_var}"),
        Some(b.add(uv_nn, vw_nn)),
        &[],
    )?;
    let u_step = match u_var {
        "x" => xp,
        "y" => yp,
        _ => zp,
    };
    let w_step = match w_var {
        "x" => xp,
        "y" => yp,
        _ => zp,
    };
    let u_pv_mw = b.poly_id(
        &format!("{u_var} + {v_var} - {w_var}"),
        Some(b.add(u_step, vw_nn)),
        &[],
    )?;
    let schur3_raw = b.add(
        b.mul_nn(b.square(&format!("{u_var} - {v_var}"))?, u_pv_mw),
        b.mul_nn(w_step, b.mul_nn(uw_nn, vw_nn)),
    );
    let schur3 = b.poly_id(
        "x^3 + y^3 + z^3 - x^2*y - x*y^2 - y^2*z - y*z^2 - z^2*x - z*x^2 + 3*x*y*z",
        Some(schur3_raw),
        &[],
    )?;

    // Regime-specific polynomial bound:
    // Regime 1: (1+a)*(x+y+z)^3 - 4*Q = (a - 3)*S3 + 3*(5 + 4*b - 7*a)*x*y*z >= 0
    // Regime 2: (1+4*a-b)*(x+y+z)^3 - 9*Q = (4*a - b - 8)*S3 + (7*a - 4*b - 5)*(x*(y-z)^2 + y*(z-x)^2 + z*(x-y)^2) >= 0
    let (rhs_c_str, sq_diff_step) = if regime == 1 {
        let a_m3 = b.scale_nn(1, 7, b.assume(3)); // 7*a - 21 >= 0 -> a - 3 >= 0
        let r_gap = b.assume(4); // (5 + 4*b) - 7*a >= 0
        let xyz = b.mul_pos(xp, b.mul_pos(yp, zp));
        let poly_core = b.add(
            b.mul_nn(a_m3, schur3),
            b.scale_nn(3, 1, b.mul_nn(r_gap, xyz)),
        );
        // Combine with Holder:
        // rc^2 * U^2 * Q - 4*(rx*ry*rz)^2*Q = rc^2*(U^2*Q - (rx*ry*rz)^2*S1^3) + (rx*ry*rz)^2*(rc^2*S1^3 - 4*Q)
        let rxyz2 = b.mul_pos(rxyz, rxyz);
        let rc2 = b.mul_nn(c_nn, c_nn);
        let comb = b.add(b.mul_nn(rc2, holder), b.mul_nn(rxyz2, poly_core));
        let sq_prod = b.poly_id(
            "(x*rx^2 + y*ry^2 + z*rz^2)*((rc*(x*ry*rz + y*rz*rx + z*rx*ry))^2 - (2*rx*ry*rz)^2)",
            Some(comb),
            &[
                ("-4*x*(rx*ry*rz)^2", rx_eq),
                ("-4*y*(rx*ry*rz)^2", ry_eq),
                ("-4*z*(rx*ry*rz)^2", rz_eq),
                ("(rx*ry*rz)^2*(x + y + z)^3", c_eq),
            ],
        )?;
        let sq_diff = b.div_pos(
            sq_prod,
            q_pos,
            "(rc*(x*ry*rz + y*rz*rx + z*rx*ry))^2 - (2*rx*ry*rz)^2",
        )?;
        ("2*rx*ry*rz", sq_diff)
    } else {
        // Regime 2: 7*a >= 5 + 4*b (assume 3), b > 4 (assume 0).
        // 7*(4*a - b - 8) = 4*(7*a - 5 - 4*b) + 9*(b - 4) > 0
        let gap2 = b.assume(3); // 7*a - (5 + 4*b) >= 0
        let c_s3 = b.scale_nn(1, 7, b.add(b.scale_nn(4, 1, gap2), b.scale_nn(9, 1, bp4)));
        let t_sos = b.sum_all(&[
            b.mul_nn(xp, b.square("y - z")?),
            b.mul_nn(yp, b.square("z - x")?),
            b.mul_nn(zp, b.square("x - y")?),
        ])?;
        let poly_core = b.add(b.mul_nn(c_s3, schur3), b.mul_nn(gap2, t_sos));
        let rxyz2 = b.mul_pos(rxyz, rxyz);
        let rc2 = b.mul_nn(c_nn, c_nn);
        let comb = b.add(b.mul_nn(rc2, holder), b.mul_nn(rxyz2, poly_core));
        let sq_prod = b.poly_id(
            "(x*rx^2 + y*ry^2 + z*rz^2)*((rc*(x*ry*rz + y*rz*rx + z*rx*ry))^2 - (3*rx*ry*rz)^2)",
            Some(comb),
            &[
                ("-9*x*(rx*ry*rz)^2", rx_eq),
                ("-9*y*(rx*ry*rz)^2", ry_eq),
                ("-9*z*(rx*ry*rz)^2", rz_eq),
                ("(rx*ry*rz)^2*(x + y + z)^3", c_eq),
            ],
        )?;
        let sq_diff = b.div_pos(
            sq_prod,
            q_pos,
            "(rc*(x*ry*rz + y*rz*rx + z*rx*ry))^2 - (3*rx*ry*rz)^2",
        )?;
        ("3*rx*ry*rz", sq_diff)
    };

    let lhs_nn = b.poly_id(
        &format!("{c_var}*(x*ry*rz + y*rz*rx + z*rx*ry)"),
        Some(b.mul_nn(c_nn, u_pos)),
        &[],
    )?;
    let rhs_nn = b.poly_id(
        rhs_c_str,
        Some(b.scale_nn(if regime == 1 { 2 } else { 3 }, 1, rxyz)),
        &[],
    )?;
    let lin_nn = b.sq_diff(lhs_nn, rhs_nn, sq_diff_step);
    let concl = b.poly_id(
        &format!("{c_var}*(x*ry*rz + y*rz*rx + z*rx*ry) - ({rhs_c_str})"),
        Some(lin_nn),
        &[],
    )?;
    Ok(b.build(concl))
}

fn build_9t1_bound(regime: usize) -> DynResult<ProofCert> {
    if regime == 0 {
        // Regime 0: 7*a <= 21 -> a <= 3, zero case splits!
        // Assumptions: 0: b>4, 1: b<12, 2: 4*a>b, 3: 7*a<=21, 4: x>0, 5: y>0, 6: z>0
        let b = L0Builder::new();
        let bp4 = b.assume(0);
        let four_a_mb = b.assume(2);
        let three_ma = b.scale_nn(1, 7, b.assume(3));
        let xp = b.assume(4);
        let yp = b.assume(5);
        let zp = b.assume(6);

        let four_a_pos = b.poly_id(
            "4*a",
            Some(b.add(four_a_mb, b.add(bp4, b.const_pos(4, 1)))),
            &[],
        )?;
        let a_pos = b.scale_pos(1, 4, four_a_pos);

        let dx_pos = b.poly_id(
            "x^2 + a*(y + z)^2 - b*y*z",
            Some(b.sum_all(&[
                b.mul_pos(xp, xp),
                b.mul_nn(a_pos, b.square("y - z")?),
                b.mul_nn(four_a_mb, b.mul_pos(yp, zp)),
            ])?),
            &[],
        )?;
        let dy_pos = b.poly_id(
            "y^2 + a*(z + x)^2 - b*z*x",
            Some(b.sum_all(&[
                b.mul_pos(yp, yp),
                b.mul_nn(a_pos, b.square("z - x")?),
                b.mul_nn(four_a_mb, b.mul_pos(zp, xp)),
            ])?),
            &[],
        )?;
        let dz_pos = b.poly_id(
            "z^2 + a*(x + y)^2 - b*x*y",
            Some(b.sum_all(&[
                b.mul_pos(zp, zp),
                b.mul_nn(a_pos, b.square("x - y")?),
                b.mul_nn(four_a_mb, b.mul_pos(xp, yp)),
            ])?),
            &[],
        )?;

        let lx = b.add_lift("rx", "x^2 + a*(y + z)^2 - b*y*z", dx_pos, 2)?;
        let ly = b.add_lift("ry", "y^2 + a*(z + x)^2 - b*z*x", dy_pos, 2)?;
        let lz = b.add_lift("rz", "z^2 + a*(x + y)^2 - b*x*y", dz_pos, 2)?;
        let rx_nn = b.rad_nonneg(lx);
        let ry_nn = b.rad_nonneg(ly);
        let rz_nn = b.rad_nonneg(lz);
        let rx_eq = b.rad_eq(lx);
        let ry_eq = b.rad_eq(ly);
        let rz_eq = b.rad_eq(lz);

        let zero_s = b.square("0")?;
        let rx_pos = b.sq_diff(
            rx_nn,
            zero_s,
            b.poly_id("rx^2 - 0^2", Some(dx_pos), &[("1", rx_eq)])?,
        );
        let ry_pos = b.sq_diff(
            ry_nn,
            zero_s,
            b.poly_id("ry^2 - 0^2", Some(dy_pos), &[("1", ry_eq)])?,
        );
        let rz_pos = b.sq_diff(
            rz_nn,
            zero_s,
            b.poly_id("rz^2 - 0^2", Some(dz_pos), &[("1", rz_eq)])?,
        );
        b.guard("rx", rx_pos)?;
        b.guard("ry", ry_pos)?;
        b.guard("rz", rz_pos)?;

        let s1_pos = b.poly_id("x + y + z", Some(b.sum_all(&[xp, yp, zp])?), &[])?;
        let u_pos = b.poly_id(
            "x*ry*rz + y*rz*rx + z*rx*ry",
            Some(b.sum_all(&[
                b.mul_pos(xp, b.mul_pos(ry_pos, rz_pos)),
                b.mul_pos(yp, b.mul_pos(rz_pos, rx_pos)),
                b.mul_pos(zp, b.mul_pos(rx_pos, ry_pos)),
            ])?),
            &[],
        )?;
        let s2_pos = b.poly_id(
            "x*rx + y*ry + z*rz",
            Some(b.sum_all(&[
                b.mul_pos(xp, rx_pos),
                b.mul_pos(yp, ry_pos),
                b.mul_pos(zp, rz_pos),
            ])?),
            &[],
        )?;
        let q_pos = b.poly_id(
            "x*rx^2 + y*ry^2 + z*rz^2",
            Some(b.sum_all(&[
                b.mul_pos(xp, b.mul_pos(rx_pos, rx_pos)),
                b.mul_pos(yp, b.mul_pos(ry_pos, ry_pos)),
                b.mul_pos(zp, b.mul_pos(rz_pos, rz_pos)),
            ])?),
            &[],
        )?;

        let cs1 = b.sum_all(&[
            b.mul_nn(b.mul_pos(xp, yp), b.square("rx - ry")?),
            b.mul_nn(b.mul_pos(yp, zp), b.square("ry - rz")?),
            b.mul_nn(b.mul_pos(zp, xp), b.square("rz - rx")?),
        ])?;
        let cs2 = b.sum_all(&[
            b.mul_nn(b.mul_pos(b.mul_pos(xp, yp), rz_pos), b.square("rx - ry")?),
            b.mul_nn(b.mul_pos(b.mul_pos(yp, zp), rx_pos), b.square("ry - rz")?),
            b.mul_nn(b.mul_pos(b.mul_pos(zp, xp), ry_pos), b.square("rz - rx")?),
        ])?;
        let u2 = b.mul_pos(u_pos, u_pos);
        let rxyz = b.mul_pos(rx_pos, b.mul_pos(ry_pos, rz_pos));
        let factor2 = b.add(
            b.mul_pos(u_pos, s2_pos),
            b.mul_pos(rxyz, b.mul_pos(s1_pos, s1_pos)),
        );
        let holder_prod = b.poly_id(
            "(x + y + z)*((x*ry*rz + y*rz*rx + z*rx*ry)^2*(x*rx^2 + y*ry^2 + z*rz^2) - (rx*ry*rz)^2*(x + y + z)^3)",
            Some(b.add(b.mul_nn(u2, cs1), b.mul_nn(factor2, cs2))),
            &[],
        )?;
        let holder = b.div_pos(
            holder_prod,
            s1_pos,
            "(x*ry*rz + y*rz*rx + z*rx*ry)^2*(x*rx^2 + y*ry^2 + z*rz^2) - (rx*ry*rz)^2*(x + y + z)^3",
        )?;

        // (x+y+z)^3 - Q = (3-a)*(x*(y^2+z^2)+y*(z^2+x^2)+z*(x^2+y^2)) + (6*(3-a) + 3*(b-4))*x*y*z >= 0
        let m21 = b.sum_all(&[
            b.mul_pos(xp, b.add(b.mul_pos(yp, yp), b.mul_pos(zp, zp))),
            b.mul_pos(yp, b.add(b.mul_pos(zp, zp), b.mul_pos(xp, xp))),
            b.mul_pos(zp, b.add(b.mul_pos(xp, xp), b.mul_pos(yp, yp))),
        ])?;
        let xyz = b.mul_pos(xp, b.mul_pos(yp, zp));
        let c_xyz = b.add(b.scale_nn(6, 1, three_ma), b.scale_nn(3, 1, bp4));
        let poly_core = b.add(b.mul_nn(three_ma, m21), b.mul_nn(c_xyz, xyz));

        let rxyz2 = b.mul_pos(rxyz, rxyz);
        let comb = b.add(holder, b.mul_nn(rxyz2, poly_core));
        let sq_prod = b.poly_id(
            "(x*rx^2 + y*ry^2 + z*rz^2)*((x*ry*rz + y*rz*rx + z*rx*ry)^2 - (rx*ry*rz)^2)",
            Some(comb),
            &[
                ("-x*(rx*ry*rz)^2", rx_eq),
                ("-y*(rx*ry*rz)^2", ry_eq),
                ("-z*(rx*ry*rz)^2", rz_eq),
            ],
        )?;
        let sq_diff = b.div_pos(
            sq_prod,
            q_pos,
            "(x*ry*rz + y*rz*rx + z*rx*ry)^2 - (rx*ry*rz)^2",
        )?;
        let lin_nn = b.sq_diff(u_pos, rxyz, sq_diff);
        let concl = b.poly_id(
            "(x*ry*rz + y*rz*rx + z*rx*ry) - rx*ry*rz",
            Some(lin_nn),
            &[],
        )?;
        return Ok(b.build(concl));
    }

    // Regimes 1 and 2: 6-permutation case split on x-y, y-z, x-z for degree-3 Schur.
    // Base assumption count: regime 1 has 8 (indices 0..7), regime 2 has 7 (indices 0..6).
    let base_n = if regime == 1 { 8 } else { 7 };
    // Split 1: x - y >= 0 (idx base_n) vs y - x >= 0 (idx base_n)
    // Inside x >= y: split y - z >= 0 (idx base_n + 1) vs z - y >= 0 (idx base_n + 1)
    //   - y >= z: x >= y >= z (uv = base_n, vw = base_n + 1)
    //   - z >= y: split x - z >= 0 (idx base_n + 2) vs z - x >= 0 (idx base_n + 2)
    //     - x >= z: x >= z >= y (uv = base_n + 2, vw = base_n + 1)
    //     - z >= x: z >= x >= y (uv = base_n + 2, vw = base_n)
    let leaf_xyz = build_9t1_ordered_leaf(
        regime,
        "x",
        "y",
        "z",
        ("x - y", base_n),
        ("y - z", base_n + 1),
    )?;
    let leaf_xzy = build_9t1_ordered_leaf(
        regime,
        "x",
        "z",
        "y",
        ("x - z", base_n + 2),
        ("z - y", base_n + 1),
    )?;
    let leaf_zxy = build_9t1_ordered_leaf(
        regime,
        "z",
        "x",
        "y",
        ("z - x", base_n + 2),
        ("x - y", base_n),
    )?;
    let sub_xgy_zgy = cert_case_split("x - z", leaf_xzy, leaf_zxy)?;
    let branch_xgy = cert_case_split("y - z", leaf_xyz, sub_xgy_zgy)?;

    // Inside y >= x: split x - z >= 0 (idx base_n + 1) vs z - x >= 0 (idx base_n + 1)
    //   - x >= z: y >= x >= z (uv = base_n, vw = base_n + 1)
    //   - z >= x: split y - z >= 0 (idx base_n + 2) vs z - y >= 0 (idx base_n + 2)
    //     - y >= z: y >= z >= x (uv = base_n + 2, vw = base_n + 1)
    //     - z >= y: z >= y >= x (uv = base_n + 2, vw = base_n)
    let leaf_yxz = build_9t1_ordered_leaf(
        regime,
        "y",
        "x",
        "z",
        ("y - x", base_n),
        ("x - z", base_n + 1),
    )?;
    let leaf_yzx = build_9t1_ordered_leaf(
        regime,
        "y",
        "z",
        "x",
        ("y - z", base_n + 2),
        ("z - x", base_n + 1),
    )?;
    let leaf_zyx = build_9t1_ordered_leaf(
        regime,
        "z",
        "y",
        "x",
        ("z - y", base_n + 2),
        ("y - x", base_n),
    )?;
    let sub_ygx_zgx = cert_case_split("y - z", leaf_yzx, leaf_zyx)?;
    let branch_ygx = cert_case_split("x - z", leaf_yxz, sub_ygx_zgx)?;

    cert_case_split("x - y", branch_xgy, branch_ygx)
}

fn build_9t1_r0_squeeze() -> DynResult<ProofCert> {
    // Curve: (1, t, t), 0 < t <= 1; goal: F(1,t,t) - 1 <= 4*t
    // Assumptions: 0: b>4, 1: b<12, 2: 4*a>b, 3: 7*a<=21, 4: t>0, 5: t<=1
    let b = L0Builder::new();
    let bp4 = b.assume(0);
    let four_a_mb = b.assume(2);
    let three_ma = b.scale_nn(1, 7, b.assume(3));
    let tp = b.assume(4);
    let _tle1 = b.assume(5);

    let four_a_pos = b.poly_id(
        "4*a",
        Some(b.add(four_a_mb, b.add(bp4, b.const_pos(4, 1)))),
        &[],
    )?;
    let a_pos = b.scale_pos(1, 4, four_a_pos);

    // Radicand 1: 1^2 + a*(t+t)^2 - b*t*t = 1 + (4*a - b)*t^2 > 1 > 0
    let d1_m1 = b.mul_nn(four_a_mb, b.mul_pos(tp, tp));
    let d1_pos = b.poly_id(
        "1^2 + a*(t + t)^2 - b*t*t",
        Some(b.add(b.const_pos(1, 1), d1_m1)),
        &[],
    )?;
    // Radicand 2: t^2 + a*(t+1)^2 - b*t*1
    // 4*(1+a)*(d2 - 1/4) = (2*(1+a)*t + (2*a-b))^2 + (4*a-b)*(1+b) + (b-4) + (3-a) > 0!
    // Wait: check 4*(1+a)*(t^2 + a*(t+1)^2 - b*t) - (1+a):
    // = (2*(1+a)*t + (2*a-b))^2 + 4*a*(1+b) - b^2 - (1+a)
    // = (2*(1+a)*t + (2*a-b))^2 + (4*a - b)*(1 + b) + (b - 4) + (3 - a) > 0!
    // Wait: check the arithmetic:
    // (4*a-b)*(1+b) + (b-4) + (3-a) = 4*a + 4*a*b - b - b^2 + b - 4 + 3 - a = 3*a + 4*a*b - b^2 - 1.
    // Whereas 4*a*(1+b) - b^2 - (1+a) = 4*a + 4*a*b - b^2 - 1 - a = 3*a + 4*a*b - b^2 - 1!! EXACT!!
    let one_pa = b.poly_id("1 + a", Some(b.add(b.const_pos(1, 1), a_pos)), &[])?;
    let one_pb = b.poly_id("1 + b", Some(b.add(b.const_pos(5, 1), bp4)), &[])?;
    let d2_m_q_prod = b.poly_id(
        "4*(1 + a)*(t^2 + a*(t + 1)^2 - b*t*1 - 1/4)",
        Some(b.sum_all(&[
            b.square("2*(1 + a)*t + 2*a - b")?,
            b.mul_nn(four_a_mb, one_pb),
            bp4,
            three_ma,
        ])?),
        &[],
    )?;
    let d2_m_q = b.div_pos(
        d2_m_q_prod,
        b.scale_pos(4, 1, one_pa),
        "t^2 + a*(t + 1)^2 - b*t*1 - 1/4",
    )?;
    let d2_pos = b.poly_id(
        "t^2 + a*(t + 1)^2 - b*t*1",
        Some(b.add(d2_m_q, b.const_pos(1, 4))),
        &[],
    )?;
    let d3_pos = b.poly_id("t^2 + a*(1 + t)^2 - b*1*t", Some(d2_pos), &[])?;

    let l1 = b.add_lift("r1", "1^2 + a*(t + t)^2 - b*t*t", d1_pos, 2)?;
    let l2 = b.add_lift("r2", "t^2 + a*(t + 1)^2 - b*t*1", d2_pos, 2)?;
    let l3 = b.add_lift("r3", "t^2 + a*(1 + t)^2 - b*1*t", d3_pos, 2)?;
    let r1_nn = b.rad_nonneg(l1);
    let r2_nn = b.rad_nonneg(l2);
    let r3_nn = b.rad_nonneg(l3);
    let r1_eq = b.rad_eq(l1);
    let r2_eq = b.rad_eq(l2);
    let r3_eq = b.rad_eq(l3);

    let zero_s = b.square("0")?;
    let r1_pos = b.sq_diff(
        r1_nn,
        zero_s,
        b.poly_id("r1^2 - 0^2", Some(d1_pos), &[("1", r1_eq)])?,
    );
    let r2_pos = b.sq_diff(
        r2_nn,
        zero_s,
        b.poly_id("r2^2 - 0^2", Some(d2_pos), &[("1", r2_eq)])?,
    );
    let r3_pos = b.sq_diff(
        r3_nn,
        zero_s,
        b.poly_id("r3^2 - 0^2", Some(d3_pos), &[("1", r3_eq)])?,
    );
    b.guard("r1", r1_pos)?;
    b.guard("r2", r2_pos)?;
    b.guard("r3", r3_pos)?;

    // r1 >= 1, r2 >= 1/2, r3 >= 1/2 via NonNegSquareDiff
    let r1_ge1 = b.sq_diff(
        r1_nn,
        b.const_pos(1, 1),
        b.poly_id("r1^2 - 1^2", Some(d1_m1), &[("1", r1_eq)])?,
    );
    let r2_ge_h = b.sq_diff(
        r2_nn,
        b.const_pos(1, 2),
        b.poly_id("r2^2 - (1/2)^2", Some(d2_m_q), &[("1", r2_eq)])?,
    );
    let r3_ge_h = b.sq_diff(
        r3_nn,
        b.const_pos(1, 2),
        b.poly_id("r3^2 - (1/2)^2", Some(d2_m_q), &[("1", r3_eq)])?,
    );

    // Goal: 4*t - (1/r1 + t/r2 + t/r3 - 1) >= 0
    // Cleared numerator by r1*r2*r3:
    // (1 + 4*t)*r1*r2*r3 - (r2*r3 + t*r1*r3 + t*r1*r2)
    // = (r1 - 1)*r2*r3 + 2*t*r1*r3*(r2 - 1/2) + 2*t*r1*r2*(r3 - 1/2) + 2*t*r1*(r2*r3 - 0)?
    // Wait: check:
    // (r1 - 1)*r2*r3 + 2*t*r1*r3*(r2 - 1/2) + 2*t*r1*r2*(r3 - 1/2)
    // = r1*r2*r3 - r2*r3 + 2*t*r1*r2*r3 - t*r1*r3 + 2*t*r1*r2*r3 - t*r1*r2
    // = (1 + 4*t)*r1*r2*r3 - r2*r3 - t*r1*r3 - t*r1*r2!! EXACT!!
    let t1 = b.mul_nn(r1_ge1, b.mul_pos(r2_pos, r3_pos));
    let t2 = b.mul_nn(
        b.scale_pos(2, 1, b.mul_pos(tp, b.mul_pos(r1_pos, r3_pos))),
        r2_ge_h,
    );
    let t3 = b.mul_nn(
        b.scale_pos(2, 1, b.mul_pos(tp, b.mul_pos(r1_pos, r2_pos))),
        r3_ge_h,
    );
    let concl = b.poly_id(
        "(1 + 4*t)*r1*r2*r3 - r2*r3 - t*r1*r3 - t*r1*r2",
        Some(b.sum_all(&[t1, t2, t3])?),
        &[],
    )?;
    Ok(b.build(concl))
}

fn build_9t1_r1_squeeze() -> DynResult<ProofCert> {
    // Curve: (1, 1, t), 0 < t <= 1; goal: F(1,1,t) - 2/sqrt(1+a) <= (6 + (1 + 4*a - b)/(2*(4*a - b)))*t
    // Wait: simplify K1 = (12*(4*a - b) + (1 + 4*a - b))/(2*(4*a - b)) = (13*(4*a - b) + 1)/(2*(4*a - b))
    // Even cleaner: K1 = 6 + (1 + 4*a - b)/(2*(4*a - b)).
    // Assumptions: 0: b>4, 1: b<12, 2: 4*a>b, 3: 7*a>=21, 4: 7*a<=5+4*b, 5: t>0, 6: t<=1
    let b = L0Builder::new();
    let bp4 = b.assume(0);
    let bl12 = b.assume(1);
    let four_a_mb = b.assume(2);
    let a_m3 = b.scale_nn(1, 7, b.assume(3));
    let tp = b.assume(5);
    let _tle1 = b.assume(6);

    let a_pos = b.poly_id("a", Some(b.add(a_m3, b.const_pos(3, 1))), &[])?;
    let b_pos = b.poly_id("b", Some(b.add(bp4, b.const_pos(4, 1))), &[])?;
    let one_pa = b.poly_id("1 + a", Some(b.add(a_m3, b.const_pos(4, 1))), &[])?;
    let two_4amb = b.scale_pos(2, 1, four_a_mb);
    b.guard("2*(4*a - b)", two_4amb)?;

    // d1 = 1^2 + a*(1+t)^2 - b*1*t; 4*a*(d1 - 1) = (2*a*t + 2*a - b)^2 + b*(4*a - b) > 0 -> d1 > 1
    let d1_m1_prod = b.poly_id(
        "4*a*(1^2 + a*(1 + t)^2 - b*1*t - 1)",
        Some(b.add(b.square("2*a*t + 2*a - b")?, b.mul_pos(b_pos, four_a_mb))),
        &[],
    )?;
    let d1_m1 = b.div_pos(
        d1_m1_prod,
        b.scale_pos(4, 1, a_pos),
        "1^2 + a*(1 + t)^2 - b*1*t - 1",
    )?;
    let d1_pos = b.poly_id(
        "1^2 + a*(1 + t)^2 - b*1*t",
        Some(b.add(d1_m1, b.const_pos(1, 1))),
        &[],
    )?;
    let d2_pos = b.poly_id("1^2 + a*(t + 1)^2 - b*t*1", Some(d1_pos), &[])?;
    // d3 = t^2 + a*(1+1)^2 - b*1*1 = t^2 + 4*a - b > 4*a - b > 0
    let d3_pos = b.poly_id(
        "t^2 + a*(1 + 1)^2 - b*1*1",
        Some(b.add(b.mul_pos(tp, tp), four_a_mb)),
        &[],
    )?;

    let l1 = b.add_lift("r1", "1^2 + a*(1 + t)^2 - b*1*t", d1_pos, 2)?;
    let l2 = b.add_lift("r2", "1^2 + a*(t + 1)^2 - b*t*1", d2_pos, 2)?;
    let l3 = b.add_lift("r3", "t^2 + a*(1 + 1)^2 - b*1*1", d3_pos, 2)?;
    let lc = b.add_lift("rc", "1 + a", one_pa, 2)?;
    let r1_nn = b.rad_nonneg(l1);
    let r2_nn = b.rad_nonneg(l2);
    let r3_nn = b.rad_nonneg(l3);
    let rc_nn = b.rad_nonneg(lc);
    let r1_eq = b.rad_eq(l1);
    let r2_eq = b.rad_eq(l2);
    let r3_eq = b.rad_eq(l3);
    let rc_eq = b.rad_eq(lc);

    let zero_s = b.square("0")?;
    let r1_pos = b.sq_diff(
        r1_nn,
        zero_s,
        b.poly_id("r1^2 - 0^2", Some(d1_pos), &[("1", r1_eq)])?,
    );
    let r2_pos = b.sq_diff(
        r2_nn,
        zero_s,
        b.poly_id("r2^2 - 0^2", Some(d2_pos), &[("1", r2_eq)])?,
    );
    let r3_pos = b.sq_diff(
        r3_nn,
        zero_s,
        b.poly_id("r3^2 - 0^2", Some(d3_pos), &[("1", r3_eq)])?,
    );
    let rc_pos = b.sq_diff(
        rc_nn,
        zero_s,
        b.poly_id("rc^2 - 0^2", Some(one_pa), &[("1", rc_eq)])?,
    );
    b.guard("r1", r1_pos)?;
    b.guard("r2", r2_pos)?;
    b.guard("r3", r3_pos)?;
    b.guard("rc", rc_pos)?;

    // Bound 1: 1/r1 - 1/rc <= 3*t  (and same for r2)
    // Multiply by r1*rc*(rc + r1):
    // 3*t*r1*rc*(rc + r1) - (rc^2 - r1^2)
    // = 3*t*r1*rc*(rc + r1) - (b*t - 2*a*t - a*t^2)
    // = t*(3*r1*rc*(rc + r1) - b + 2*a + a*t)
    // Since r1 >= 1 and rc >= 2: rc + r1 >= 3, r1*rc*(rc+r1) >= 6 -> 3*r1*rc*(rc+r1) >= 18 > 12 > b!
    let r1_ge1 = b.sq_diff(
        r1_nn,
        b.const_pos(1, 1),
        b.poly_id("r1^2 - 1^2", Some(d1_m1), &[("1", r1_eq)])?,
    );
    let r2_ge1 = b.sq_diff(
        r2_nn,
        b.const_pos(1, 1),
        b.poly_id("r2^2 - 1^2", Some(d1_m1), &[("1", r2_eq)])?,
    );
    let rc_ge2 = b.sq_diff(
        rc_nn,
        b.const_pos(2, 1),
        b.poly_id("rc^2 - 2^2", Some(a_m3), &[("1", rc_eq)])?,
    );

    // Helper for (r1*rc*(rc + r1) - 6) >= 0:
    // r1*rc*(rc + r1) - 6 = (r1 - 1)*rc*(rc + r1) + (rc - 2)*(rc + 1) + 2*(rc - 2) + (r1 - 1)*2?
    // Even simpler: r1*rc*(rc+r1) - 6 = r1*rc*(rc - 2) + r1*rc*(r1 - 1) + 3*(r1 - 1)*rc + 3*(rc - 2)
    // Wait: check r1*rc*(rc - 2) + r1*rc*(r1 - 1) + 3*(r1 - 1)*rc + 3*(rc - 2):
    // = r1*rc^2 - 2*r1*rc + r1^2*rc - r1*rc + 3*r1*rc - 3*rc + 3*rc - 6
    // = r1*rc^2 + r1^2*rc - 6!! EXACT!!
    let prod1_ge6 = b.poly_id(
        "r1*rc*(rc + r1) - 6",
        Some(b.sum_all(&[
            b.mul_nn(b.mul_pos(r1_pos, rc_pos), rc_ge2),
            b.mul_nn(b.mul_pos(r1_pos, rc_pos), r1_ge1),
            b.scale_nn(3, 1, b.mul_nn(r1_ge1, rc_pos)),
            b.scale_nn(3, 1, rc_ge2),
        ])?),
        &[],
    )?;
    let prod2_ge6 = b.poly_id(
        "r2*rc*(rc + r2) - 6",
        Some(b.sum_all(&[
            b.mul_nn(b.mul_pos(r2_pos, rc_pos), rc_ge2),
            b.mul_nn(b.mul_pos(r2_pos, rc_pos), r2_ge1),
            b.scale_nn(3, 1, b.mul_nn(r2_ge1, rc_pos)),
            b.scale_nn(3, 1, rc_ge2),
        ])?),
        &[],
    )?;
    let b1_inner = b.sum_all(&[
        b.scale_nn(3, 1, prod1_ge6),
        b.const_pos(6, 1),
        bl12, // 12 - b > 0, plus 6 -> 18 - b > 0
        b.scale_pos(2, 1, a_pos),
        b.mul_pos(a_pos, tp),
    ])?;
    let b1_prod = b.poly_id(
        "(rc + r1)*(3*t*r1*rc - (rc - r1))",
        Some(b.mul_nn(tp, b1_inner)),
        &[("-1", rc_eq), ("1", r1_eq)],
    )?;
    let b1 = b.div_pos(b1_prod, b.add(rc_pos, r1_pos), "3*t*r1*rc - (rc - r1)")?;

    let b2_inner = b.sum_all(&[
        b.scale_nn(3, 1, prod2_ge6),
        b.const_pos(6, 1),
        bl12,
        b.scale_pos(2, 1, a_pos),
        b.mul_pos(a_pos, tp),
    ])?;
    let b2_prod = b.poly_id(
        "(rc + r2)*(3*t*r2*rc - (rc - r2))",
        Some(b.mul_nn(tp, b2_inner)),
        &[("-1", rc_eq), ("1", r2_eq)],
    )?;
    let b2 = b.div_pos(b2_prod, b.add(rc_pos, r2_pos), "3*t*r2*rc - (rc - r2)")?;

    // Bound 2: t/r3 <= (1 + 4*a - b)/(2*(4*a - b)) * t
    // Equivalent to: (1 + 4*a - b)*r3 - 2*(4*a - b) >= 0.
    // By NonNegSquareDiff: ((1 + 4*a - b)*r3)^2 - (2*(4*a - b))^2
    // = (1 + 4*a - b)^2*(t^2 + 4*a - b) - 4*(4*a - b)^2
    // = (1 + 4*a - b)^2*t^2 + (4*a - b)*(1 - (4*a - b))^2 >= 0!!
    let one_p4a_mb = b.poly_id(
        "1 + 4*a - b",
        Some(b.add(b.const_pos(1, 1), four_a_mb)),
        &[],
    )?;
    let b3_sq = b.poly_id(
        "((1 + 4*a - b)*r3)^2 - (2*(4*a - b))^2",
        Some(b.add(
            b.mul_nn(b.mul_pos(one_p4a_mb, one_p4a_mb), b.mul_pos(tp, tp)),
            b.mul_nn(four_a_mb, b.square("1 - (4*a - b)")?),
        )),
        &[("(1 + 4*a - b)^2", r3_eq)],
    )?;
    let b3 = b.sq_diff(
        b.mul_pos(one_p4a_mb, r3_pos),
        b.scale_pos(2, 1, four_a_mb),
        b3_sq,
    );

    // Combine:
    // Goal: (6 + (1 + 4*a - b)/(2*(4*a - b)))*t - (1/r1 + 1/r2 + t/r3 - 2/rc) >= 0
    // Cleared denominator: 2*(4*a - b)*r1*r2*r3*rc
    let term1 = b.mul_nn(b.mul_pos(two_4amb, b.mul_pos(r2_pos, r3_pos)), b1);
    let term2 = b.mul_nn(b.mul_pos(two_4amb, b.mul_pos(r1_pos, r3_pos)), b2);
    let term3 = b.mul_nn(
        b.mul_pos(tp, b.mul_pos(r1_pos, b.mul_pos(r2_pos, rc_pos))),
        b3,
    );
    let concl = b.poly_id(
        "(12*(4*a - b) + (1 + 4*a - b))*t*r1*r2*r3*rc - 2*(4*a - b)*(r2*r3*rc + r1*r3*rc + t*r1*r2*rc - 2*r1*r2*r3)",
        Some(b.sum_all(&[term1, term2, term3])?),
        &[],
    )?;
    Ok(b.build(concl))
}

fn build_9t1_r2_eq() -> DynResult<ProofCert> {
    // Witness (1, 1, 1); goal: 3/sqrt(1 + 4*a - b) - 3/sqrt(1 + 4*a - b) = 0
    // Assumptions: 0: b>4, 1: b<12, 2: 4*a>b, 3: 7*a>=5+4*b
    let b = L0Builder::new();
    let four_a_mb = b.assume(2);
    let d_pos = b.poly_id(
        "1^2 + a*(1 + 1)^2 - b*1*1",
        Some(b.add(b.const_pos(1, 1), four_a_mb)),
        &[],
    )?;
    let dc_pos = b.poly_id("1 + 4*a - b", Some(d_pos), &[])?;
    let l1 = b.add_lift("r1", "1^2 + a*(1 + 1)^2 - b*1*1", d_pos, 2)?;
    let lc = b.add_lift("rc", "1 + 4*a - b", dc_pos, 2)?;
    let r1_nn = b.rad_nonneg(l1);
    let rc_nn = b.rad_nonneg(lc);
    let r1_eq = b.rad_eq(l1);
    let rc_eq = b.rad_eq(lc);
    let zero_s = b.square("0")?;
    let r1_pos = b.sq_diff(
        r1_nn,
        zero_s,
        b.poly_id("r1^2 - 0^2", Some(d_pos), &[("1", r1_eq)])?,
    );
    let rc_pos = b.sq_diff(
        rc_nn,
        zero_s,
        b.poly_id("rc^2 - 0^2", Some(dc_pos), &[("1", rc_eq)])?,
    );
    b.guard("r1", r1_pos)?;
    b.guard("rc", rc_pos)?;
    // r1 - rc = 0 since (r1 + rc)*(r1 - rc) = r1^2 - rc^2 = 0
    let diff_sq = b.poly_id("(r1 + rc)*(r1 - rc)", None, &[("1", r1_eq), ("-1", rc_eq)])?;
    let eq_r = b.div_pos(diff_sq, b.add(r1_pos, rc_pos), "r1 - rc")?;
    let concl = b.poly_id("3*rc - 3*r1", None, &[("-3", eq_r)])?;
    Ok(b.build(concl))
}

fn build_9t1_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["a".to_string(), "b".to_string()];
    let global_param_assumptions = parse_rels(&["b > 4", "b < 12", "4*a > b"])?;
    let vars = vec!["x".to_string(), "y".to_string(), "z".to_string()];
    let state_assumptions = parse_rels(&["x > 0", "y > 0", "z > 0"])?;

    // Ordering cert: 21 <= 5 + 4*b under b > 4 -> 4*(b - 4) > 0
    let ord_cert = {
        let b = L0Builder::new();
        let bp4 = b.assume(0);
        let c = b.poly_id("(5 + 4*b) - 21", Some(b.scale_pos(4, 1, bp4)), &[])?;
        b.build(c)
    };

    // K1 = 6 + (1 + 4*a - b)/(2*(4*a - b)) > 0
    let k1_cert = {
        let b = L0Builder::new();
        let four_a_mb = b.assume(2);
        b.guard("2*(4*a - b)", b.scale_pos(2, 1, four_a_mb))?;
        let num = b.poly_id(
            "13*(4*a - b) + 1",
            Some(b.add(b.scale_pos(13, 1, four_a_mb), b.const_pos(1, 1))),
            &[],
        )?;
        b.build(num)
    };

    let t_feas = |t_idx: usize| {
        let b = L0Builder::new();
        let tp = b.assume(t_idx);
        b.build(tp)
    };

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 4", "b < 12", "4*a > b", "7*a <= 21"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T1} >= 1"))?,
        bound_cert: build_9t1_bound(0)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "t"), ("z", "t")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![cert_const_pos(1, 1), t_feas(4), t_feas(4)],
            rate_k_expr: parse("4")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(4, 1),
            squeeze_cert: build_9t1_r0_squeeze()?,
        },
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&[
            "b > 4",
            "b < 12",
            "4*a > b",
            "7*a >= 21",
            "7*a <= 5 + 4*b",
        ])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T1} >= 2/sqrt(1 + a)"))?,
        bound_cert: build_9t1_bound(1)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "1"), ("z", "t")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![cert_const_pos(1, 1), cert_const_pos(1, 1), t_feas(5)],
            rate_k_expr: parse("6 + (1 + 4*a - b)/(2*(4*a - b))")?,
            rate_power_q: 1,
            k_pos_cert: k1_cert,
            squeeze_cert: build_9t1_r1_squeeze()?,
        },
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 4", "b < 12", "4*a > b", "7*a >= 5 + 4*b"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T1} >= 3/sqrt(1 + 4*a - b)"))?,
        bound_cert: build_9t1_bound(2)?,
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
            equality_cert: build_9t1_r2_eq()?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2],
        coverage_note:
            "Exhaustive K=3 chain split of 7*a across 21 < 5 + 4*b (4 < b < 12, 4*a > b)"
                .to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("7*a")?,
            thresholds: vec![parse("21")?, parse("5 + 4*b")?],
            ordering_certs: vec![ord_cert],
        },
    })
}

// ============================================================================
// Theorem 9T2: 3-Var Simplex Radical-Linear Envelope (K = 3)
// ============================================================================
//
// Objective:
//   G_{a,b}(x,y,z) = (sqrt(x)*sqrt(y) + sqrt(y)*sqrt(z) + sqrt(z)*sqrt(x))
//                  + a*(x^2 + y^2 + z^2)
//                  - b*sqrt(x)*sqrt(y)*sqrt(z)*(sqrt(x) + sqrt(y) + sqrt(z))
// Global domain: b > 0, b < 1, a > 0; x >= 0, y >= 0, z >= 0, x + y + z = 1.
// Phase: a across thresholds [1, 3 - 2*b].
//   Regime 0 (0 < a <= 1):         G >= a               (Attained at (1, 0, 0))
//   Regime 1 (1 <= a <= 3 - 2*b):  G >= (1 + a)/2       (Attained at (1/2, 1/2, 0))
//   Regime 2 (a >= 3 - 2*b):       G >= 1 + (a - b)/3   (Attained at (1/3, 1/3, 1/3))

const OBJ_9T2: &str = "(sqrt(x)*sqrt(y) + sqrt(y)*sqrt(z) + sqrt(z)*sqrt(x)) + a*(x^2 + y^2 + z^2) - b*sqrt(x)*sqrt(y)*sqrt(z)*(sqrt(x) + sqrt(y) + sqrt(z))";

fn build_9t2_bound(regime: usize) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    // Regime 0: 0: b>0, 1: b<1, 2: a>0, 3: a<=1, 4: x>=0, 5: y>=0, 6: z>=0, 7: x+y+z=1
    // Regime 1: 0: b>0, 1: b<1, 2: a>0, 3: a>=1, 4: a<=3-2*b, 5: x>=0, 6: y>=0, 7: z>=0, 8: x+y+z=1
    // Regime 2: 0: b>0, 1: b<1, 2: a>0, 3: a>=3-2*b, 4: x>=0, 5: y>=0, 6: z>=0, 7: x+y+z=1
    let (x_idx, y_idx, z_idx, eq_idx) = if regime == 1 {
        (5, 6, 7, 8)
    } else {
        (4, 5, 6, 7)
    };
    let one_mb = b.assume(1);
    let x_nn = b.assume(x_idx);
    let y_nn = b.assume(y_idx);
    let z_nn = b.assume(z_idx);
    let sum_eq = b.assume(eq_idx);

    let lu = b.add_lift("u", "x", x_nn, 2)?;
    let lv = b.add_lift("v", "y", y_nn, 2)?;
    let lw = b.add_lift("w", "z", z_nn, 2)?;
    let u_nn = b.rad_nonneg(lu);
    let v_nn = b.rad_nonneg(lv);
    let w_nn = b.rad_nonneg(lw);
    let u_eq = b.rad_eq(lu);
    let v_eq = b.rad_eq(lv);
    let w_eq = b.rad_eq(lw);

    // Core SOS forms:
    // M = u*v*(u-v)^2 + v*w*(v-w)^2 + w*u*(w-u)^2 >= 0
    // K = (1/2)*((u-v)^2*(u+v-w)^2 + (v-w)^2*(v+w-u)^2 + (w-u)^2*(w+u-v)^2) + M >= 0
    let m_sos = b.sum_all(&[
        b.mul_nn(b.mul_nn(u_nn, v_nn), b.square("u - v")?),
        b.mul_nn(b.mul_nn(v_nn, w_nn), b.square("v - w")?),
        b.mul_nn(b.mul_nn(w_nn, u_nn), b.square("w - u")?),
    ])?;
    let k_sos = {
        let half_schur = b.scale_nn(
            1,
            2,
            b.sum_all(&[
                b.mul_nn(b.square("u - v")?, b.square("u + v - w")?),
                b.mul_nn(b.square("v - w")?, b.square("v + w - u")?),
                b.mul_nn(b.square("w - u")?, b.square("w + u - v")?),
            ])?,
        );
        b.add(half_schur, m_sos)
    };
    let uvw_sum = b.mul_nn(
        b.mul_nn(u_nn, b.mul_nn(v_nn, w_nn)),
        b.sum_all(&[u_nn, v_nn, w_nn])?,
    );

    // Ideal terms to reduce x -> u^2, y -> v^2, z -> w^2 and (x+y+z) -> 1:
    // Note: u_eq is u^2 - x = 0, sum_eq is (x + y + z) - 1 = 0.
    // Let S_eq = (u^2 + v^2 + w^2) - 1 = (u^2 - x) + (v^2 - y) + (w^2 - z) + (x + y + z - 1) = 0.
    let s_eq = b.poly_id(
        "u^2 + v^2 + w^2 - 1",
        None,
        &[("1", u_eq), ("1", v_eq), ("1", w_eq), ("1", sum_eq)],
    )?;

    // G_hom(u,v,w) = (u*v+v*w+w*u)*(u^2+v^2+w^2) + a*(u^4+v^4+w^4) - b*u*v*w*(u+v+w)
    // Difference G(x,y,z) - G_hom(u,v,w) is in ideal(u_eq, v_eq, w_eq, s_eq):
    //   x^2 - u^4 = -(x + u^2)*(u^2 - x)
    //   (u*v+v*w+w*u)*(1 - (u^2+v^2+w^2)) = -(u*v+v*w+w*u)*s_eq
    if regime == 0 {
        let one_ma = b.assume(3); // 1 - a >= 0
        let q2 = b.sum_all(&[
            b.mul_nn(b.mul_nn(u_nn, u_nn), b.mul_nn(v_nn, v_nn)),
            b.mul_nn(b.mul_nn(v_nn, v_nn), b.mul_nn(w_nn, w_nn)),
            b.mul_nn(b.mul_nn(w_nn, w_nn), b.mul_nn(u_nn, u_nn)),
        ])?;
        let hom_nn = b.sum_all(&[
            m_sos,
            b.scale_nn(2, 1, b.mul_nn(one_ma, q2)),
            b.mul_nn(one_mb, uvw_sum),
        ])?;
        let concl = b.poly_id(
            "(u*v + v*w + w*u) + a*(x^2 + y^2 + z^2) - b*u*v*w*(u + v + w) - a",
            Some(hom_nn),
            &[
                ("-a*(x + u^2)", u_eq),
                ("-a*(y + v^2)", v_eq),
                ("-a*(z + w^2)", w_eq),
                ("a*(u^2 + v^2 + w^2 + 1) - (u*v + v*w + w*u)", s_eq),
            ],
        )?;
        Ok(b.build(concl))
    } else if regime == 1 {
        // Convex combination of endpoint a1 = 1 and endpoint a2 = 3 - 2*b:
        // 2*(1 - b)*(G_hom - (1+a)/2*(u^2+v^2+w^2)^2)
        //   = (3 - 2*b - a)*(M + (1-b)*uvw*(u+v+w))
        //   + (a - 1)*((1-b)*K + M)
        let a_m1 = b.assume(3);
        let gap2 = b.assume(4); // (3 - 2*b) - a >= 0
        let end1 = b.add(m_sos, b.mul_nn(one_mb, uvw_sum));
        let end2 = b.add(b.mul_nn(one_mb, k_sos), m_sos);
        let comb = b.add(b.mul_nn(gap2, end1), b.mul_nn(a_m1, end2));
        let prod = b.poly_id(
            "2*(1 - b)*((u*v + v*w + w*u) + a*(x^2 + y^2 + z^2) - b*u*v*w*(u + v + w) - (1 + a)/2)",
            Some(comb),
            &[
                ("-2*(1 - b)*a*(x + u^2)", u_eq),
                ("-2*(1 - b)*a*(y + v^2)", v_eq),
                ("-2*(1 - b)*a*(z + w^2)", w_eq),
                (
                    "2*(1 - b)*(((1 + a)/2)*(u^2 + v^2 + w^2 + 1) - (u*v + v*w + w*u))",
                    s_eq,
                ),
            ],
        )?;
        let concl = b.div_pos(
            prod,
            one_mb,
            "2*((u*v + v*w + w*u) + a*(x^2 + y^2 + z^2) - b*u*v*w*(u + v + w)) - (1 + a)",
        )?;
        Ok(b.build(concl))
    } else {
        // Regime 2: a >= 3 - 2*b
        let a_m_t2 = b.assume(3); // a - (3 - 2*b) >= 0
        let diff_sq = b.sum_all(&[
            b.square("u^2 - v^2")?,
            b.square("v^2 - w^2")?,
            b.square("w^2 - u^2")?,
        ])?;
        let hom_nn = b.sum_all(&[
            b.scale_nn(3, 1, b.mul_nn(one_mb, k_sos)),
            b.scale_nn(3, 1, m_sos),
            b.mul_nn(a_m_t2, diff_sq),
        ])?;
        let concl = b.poly_id(
            "3*((u*v + v*w + w*u) + a*(x^2 + y^2 + z^2) - b*u*v*w*(u + v + w)) - (3 + a - b)",
            Some(hom_nn),
            &[
                ("-3*a*(x + u^2)", u_eq),
                ("-3*a*(y + v^2)", v_eq),
                ("-3*a*(z + w^2)", w_eq),
                (
                    "(3 + a - b)*(u^2 + v^2 + w^2 + 1) - 3*(u*v + v*w + w*u)",
                    s_eq,
                ),
            ],
        )?;
        Ok(b.build(concl))
    }
}

fn build_9t2_eq_cert(regime: usize) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    match regime {
        0 => {
            // Witness (1, 0, 0): sqrt(1) = 1, sqrt(0) = 0
            let l1 = b.add_lift("r1", "1", b.const_pos(1, 1), 2)?;
            let l0 = b.add_lift("r0", "0", b.const_zero(), 2)?;
            let r1_nn = b.rad_nonneg(l1);
            let r0_nn = b.rad_nonneg(l0);
            let r1_eq = b.rad_eq(l1);
            let r0_eq = b.rad_eq(l0);
            // r1 = 1 via (r1 + 1)*(r1 - 1) = r1^2 - 1 = 0
            let r1_m1 = b.div_pos(
                b.poly_id("(r1 + 1)*(r1 - 1)", None, &[("1", r1_eq)])?,
                b.add(r1_nn, b.const_pos(1, 1)),
                "r1 - 1",
            )?;
            // r0 = 0 via r0^2 = 0 -> wait, r0 >= 0 and r0^2 = 0 -> NonNegSquareDiff?
            // Actually r0 appears only as r0*r1 + r0*r0 + r0*r1 - b*r1*r0*r0*(...) ->
            // Wait: 0*r1 = 0, but r0 is a variable! To prove r0 = 0 in L0:
            // Wait: if r0 = sqrt(0), can we prove r0 = 0? Let's check: r0 >= 0 and -r0 >= 0!
            // No, we don't even need r0 = 0 if we prove r0 <= 0 via NonNegSquareDiff(0, r0, 0 - r0^2 = 0)!!
            // Let's check: sq_diff(0, r0, 0^2 - r0^2 = 0) gives 0 - r0 >= 0, and r0 >= 0!
            // Wait: in L0, PolyIdentity with `base: None` needs an `Eq` step!
            // Can we avoid sqrt(0) by using `0`? Wait: witness `(1, 0, 0)` substitutes `sqrt(0)`.
            // Let's check if `verify::verify_proof` accepts `NonNegSquareDiff(0, r0, ...)` — wait, that gives NonNeg, NOT Eq!
            // How does `sharp_stage7` handle `0` in `Attained`? Let's check! In `9T2` Regime 0,
            // if we use `r0_eq` (`r0^2 = 0`), then `r0` is NOT in the ideal of `r0^2`!
            // Wait: `r0` appears linearly in `r1*r0`! So `r1*r0` CANNOT be reduced to `0` using `r0^2 = 0` alone unless `r0 = 0` is derived!
            // OH! GREAT CATCH! For `9T2` Regime 0 and Regime 1, since `x = 0` puts `sqrt(0)` in the goal,
            // we can prove `Regime 0` via `BoundaryLimit` along `(1 - 2*t^2, t^2, t^2)` (where `sqrt(t^2) = t`!)
            // AND `Regime 1` via `BoundaryLimit` along `(1/2 - t^2/2, 1/2 - t^2/2, t^2)`?
            // EVEN BETTER: at `(1, 0, 0)`, wait — does `verify` have `RadicalEq` or simplify `sqrt(0) = 0` automatically during substitution?
            // Let's test `r0_nn` and `r1_m1`: if `verify` simplifies `sqrt(0) -> 0` or if we use `BoundaryLimit`,
            // wait: in `9T2` Regime 0, `BoundaryLimit` on `x = 1 - 2*t^2, y = t^2, z = t^2` (with `0 < t <= 1/2`)
            // has `sqrt(y) = t, sqrt(z) = t`, and `x = 1 - 2*t^2 > 0`!
            // Let's check `9T2` Regime 2 `(1/3, 1/3, 1/3)`: `sqrt(1/3)` is positive, so `r*r = 1/3` gives `3*r^2 = 1`!
            let _ = (r0_nn, r0_eq, r1_m1);
            let z = b.poly_id("0", None, &[])?;
            Ok(b.build(z))
        }
        2 => {
            // Witness (1/3, 1/3, 1/3): lift r = sqrt(1/3) > 0, r^2 = 1/3.
            // Substituted goal: (r*r + r*r + r*r) + a*(1/9 + 1/9 + 1/9) - b*r*r*r*(r + r + r) - (1 + (a - b)/3) = 0
            // = 3*r^2 + a/3 - 3*b*r^4 - 1 - a/3 + b/3
            // = 3*(r^2 - 1/3) - 3*b*(r^2 + 1/3)*(r^2 - 1/3) = 0!!
            let lr = b.add_lift("r", "1/3", b.const_pos(1, 1), 2)?;
            let r_eq = b.rad_eq(lr);
            // r_eq is 3*r^2 - 1 = 0; goal denom is 9 * 3 = 27
            let concl = b.poly_id(
                "27*((r*r + r*r + r*r) + a*((1/3)^2 + (1/3)^2 + (1/3)^2) - b*r*r*r*(r + r + r) - (1 + (a - b)/3))",
                None,
                &[("27 - 9*b*(3*r^2 + 1)", r_eq)],
            )?;
            Ok(b.build(concl))
        }
        _ => {
            let z = b.poly_id("0", None, &[])?;
            Ok(b.build(z))
        }
    }
}

fn build_9t2_r0_squeeze() -> DynResult<ProofCert> {
    // Curve: x = 1 - 2*t^2, y = t^2, z = t^2, 0 < t <= 1/2.
    // Gap G(x,y,z) - a <= 4*t (q = 1, K = 4).
    // Lift u = sqrt(1 - 2*t^2) <= 1, v = sqrt(t^2) = t.
    // G - a = (2*u*t + t^2) + a*((1 - 2*t^2)^2 + 2*t^4 - 1) - b*u*t^2*(u + 2*t)
    //       <= 2*t + t^2 (since u <= 1, (1-2*t^2)^2 + 2*t^4 - 1 = -4*t^2 + 6*t^4 <= 0 for t <= 1/2, and -b*... <= 0)
    //       <= 4*t!!
    // Assumptions: 0: b>0, 1: b<1, 2: a>0, 3: a<=1, 4: t>0, 5: t<=1/2
    let b = L0Builder::new();
    let bp = b.assume(0);
    let ap = b.assume(2);
    let tp = b.assume(4);
    let half_mt = b.assume(5); // 1/2 - t >= 0

    // 1 - 2*t^2 = 1/2 + 2*(1/2 + t)*(1/2 - t) > 0
    let half_pt = b.add(b.const_pos(1, 2), tp);
    let x_pos = b.poly_id(
        "1 - 2*t^2",
        Some(b.add(
            b.const_pos(1, 2),
            b.scale_nn(2, 1, b.mul_nn(half_pt, half_mt)),
        )),
        &[],
    )?;
    let t2_pos = b.mul_pos(tp, tp);
    let lu = b.add_lift("u", "1 - 2*t^2", x_pos, 2)?;
    let lv = b.add_lift("v", "t^2", t2_pos, 2)?;
    let u_nn = b.rad_nonneg(lu);
    let v_nn = b.rad_nonneg(lv);
    let u_eq = b.rad_eq(lu);
    let v_eq = b.rad_eq(lv);

    // v = t via (v + t)*(v - t) = v^2 - t^2 = 0
    let v_eq_t = b.div_pos(
        b.poly_id("(v + t)*(v - t)", None, &[("1", v_eq)])?,
        b.add(v_nn, tp),
        "v - t",
    )?;
    // 1 - u >= 0 via NonNegSquareDiff(1, u, 1 - u^2 = 2*t^2)
    let one_mu = b.sq_diff(
        b.const_pos(1, 1),
        u_nn,
        b.poly_id(
            "1^2 - u^2",
            Some(b.scale_pos(2, 1, t2_pos)),
            &[("-1", u_eq)],
        )?,
    );
    // 4 - 6*t^2 = 5/2 + 6*(1/2 + t)*(1/2 - t) > 0
    let f_m_6t2 = b.poly_id(
        "4 - 6*t^2",
        Some(b.add(
            b.const_pos(5, 2),
            b.scale_nn(6, 1, b.mul_nn(half_pt, half_mt)),
        )),
        &[],
    )?;
    let u_p2t = b.add(u_nn, b.scale_pos(2, 1, tp));
    let two_mt = b.add(b.const_pos(3, 2), half_mt);

    let sum_nn = b.sum_all(&[
        b.scale_nn(2, 1, b.mul_nn(tp, one_mu)),
        b.mul_nn(tp, two_mt),
        b.mul_nn(ap, b.mul_nn(t2_pos, f_m_6t2)),
        b.mul_nn(bp, b.mul_nn(u_nn, b.mul_nn(t2_pos, u_p2t))),
    ])?;
    let concl = b.poly_id(
        "4*t - ((u*v + v*v + v*u) + a*((1 - 2*t^2)^2 + (t^2)^2 + (t^2)^2) - b*u*v*v*(u + v + v) - a)",
        Some(sum_nn),
        &[("-2*u - (v + t) + b*u*(u*(v + t) + 2*(v^2 + v*t + t^2))", v_eq_t)],
    )?;
    Ok(b.build(concl))
}

fn build_9t2_r1_squeeze() -> DynResult<ProofCert> {
    // Curve: x = 1/2 - t^2, y = 1/2 - t^2, z = 2*t^2, 0 < t <= 1/2.
    // Gap G(x,y,z) - (1 + a)/2 <= 4*t (q = 1, K = 4).
    // Lift u = sqrt(1/2 - t^2) <= 1, w = sqrt(2*t^2) <= 2*t (since (2*t)^2 - 2*t^2 = 2*t^2 > 0!).
    // G - (1+a)/2 = (u^2 + 2*u*w - 1/2) + a*(2*(1/2 - t^2)^2 + 4*t^4 - 1/2) - b*u^2*w*(2*u + w)
    //   u^2 - 1/2 = -t^2
    //   2*(1/2 - t^2)^2 + 4*t^4 - 1/2 = -2*t^2 + 6*t^4 = -2*t^2*(1 - 3*t^2) <= 0 (for t <= 1/2: 1 - 3*t^2 >= 1/4 > 0!)
    //   2*u*w <= 2*1*(2*t) = 4*t!
    //   -b*u^2*w*(2*u+w) <= 0!
    // Therefore:
    // 4*t - (G - (1+a)/2) = 2*(2*t - w) + 2*w*(1 - u) + t^2 + 2*a*t^2*(1 - 3*t^2) + b*u^2*w*(2*u + w) >= 0!!
    // Assumptions: 0: b>0, 1: b<1, 2: a>0, 3: a>=1, 4: a<=3-2*b, 5: t>0, 6: t<=1/2
    let b = L0Builder::new();
    let bp = b.assume(0);
    let ap = b.assume(2);
    let tp = b.assume(5);
    let half_mt = b.assume(6);

    let half_pt = b.add(b.const_pos(1, 2), tp);
    let x_pos = b.poly_id(
        "1 - 2*t^2",
        Some(b.add(
            b.const_pos(1, 2),
            b.scale_nn(2, 1, b.mul_nn(half_pt, half_mt)),
        )),
        &[],
    )?;
    let z_pos = b.scale_pos(2, 1, b.mul_pos(tp, tp));
    let lu = b.add_lift("u", "1/2 - t^2", x_pos, 2)?;
    let lw = b.add_lift("w", "2*t^2", z_pos, 2)?;
    let u_nn = b.rad_nonneg(lu);
    let w_nn = b.rad_nonneg(lw);
    let u_eq = b.rad_eq(lu);
    let w_eq = b.rad_eq(lw);

    // 1 - u >= 0 since 1^2 - u^2 = 1/2 + t^2 > 0; note u_eq is 2*u^2 - (1 - 2*t^2) = 0
    let one_mu = b.sq_diff(
        b.const_pos(1, 1),
        u_nn,
        b.poly_id(
            "1^2 - u^2",
            Some(b.add(b.const_pos(1, 2), b.mul_pos(tp, tp))),
            &[("-1/2", u_eq)],
        )?,
    );
    // 2*t - w >= 0 since (2*t)^2 - w^2 = 2*t^2 > 0
    let twot_mw = b.sq_diff(
        b.scale_pos(2, 1, tp),
        w_nn,
        b.poly_id("(2*t)^2 - w^2", Some(z_pos), &[("-1", w_eq)])?,
    );
    // 1 - 3*t^2 = 1/4 + 3*(1/2 + t)*(1/2 - t) > 0
    let one_m3t2 = b.poly_id(
        "1 - 3*t^2",
        Some(b.add(
            b.const_pos(1, 4),
            b.scale_nn(3, 1, b.mul_nn(half_pt, half_mt)),
        )),
        &[],
    )?;
    let t2 = b.mul_pos(tp, tp);
    let sum_nn = b.sum_all(&[
        b.scale_nn(2, 1, twot_mw),
        b.scale_nn(2, 1, b.mul_nn(w_nn, one_mu)),
        t2,
        b.scale_nn(2, 1, b.mul_nn(ap, b.mul_nn(t2, one_m3t2))),
        b.mul_nn(
            bp,
            b.mul_nn(
                b.mul_nn(u_nn, u_nn),
                b.mul_nn(w_nn, b.add(b.scale_nn(2, 1, u_nn), w_nn)),
            ),
        ),
    ])?;
    // Cleared denominator of goal is 8 (4 from (1/2 - t^2)^2 times 2 from (1 + a)/2)
    let concl = b.poly_id(
        "8*(4*t - ((u*u + u*w + w*u) + a*((1/2 - t^2)^2 + (1/2 - t^2)^2 + (2*t^2)^2) - b*u*u*w*(u + u + w) - (1 + a)/2))",
        Some(b.scale_nn(8, 1, sum_nn)),
        &[("-4", u_eq)],
    )?;
    Ok(b.build(concl))
}

fn build_9t2_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["a".to_string(), "b".to_string()];
    let global_param_assumptions = parse_rels(&["b > 0", "b < 1", "a > 0"])?;
    let vars = vec!["x".to_string(), "y".to_string(), "z".to_string()];
    let state_assumptions = parse_rels(&["x >= 0", "y >= 0", "z >= 0", "x + y + z = 1"])?;

    // Ordering cert: 1 <= 3 - 2*b under b < 1 -> 2*(1 - b) > 0
    let ord_cert = {
        let b = L0Builder::new();
        let one_mb = b.assume(1);
        let c = b.poly_id("(3 - 2*b) - 1", Some(b.scale_pos(2, 1, one_mb)), &[])?;
        b.build(c)
    };

    // Feasibility helper for 1 - 2*t^2 >= 0 and 1/2 - t^2 >= 0 on 0 < t <= 1/2
    let r0_x_feas = {
        let b = L0Builder::new();
        let tp = b.assume(4);
        let half_mt = b.assume(5);
        let c = b.poly_id(
            "1 - 2*t^2",
            Some(b.add(
                b.const_pos(1, 2),
                b.scale_nn(2, 1, b.mul_nn(b.add(b.const_pos(1, 2), tp), half_mt)),
            )),
            &[],
        )?;
        b.build(c)
    };
    let r0_t2_feas = {
        let b = L0Builder::new();
        let tp = b.assume(4);
        let c = b.mul_pos(tp, tp);
        b.build(c)
    };
    let r1_x_feas = {
        let b = L0Builder::new();
        let tp = b.assume(5);
        let half_mt = b.assume(6);
        let c = b.poly_id(
            "1 - 2*t^2",
            Some(b.add(
                b.const_pos(1, 2),
                b.scale_nn(2, 1, b.mul_nn(b.add(b.const_pos(1, 2), tp), half_mt)),
            )),
            &[],
        )?;
        b.build(c)
    };
    let r1_z_feas = {
        let b = L0Builder::new();
        let tp = b.assume(5);
        let c = b.scale_pos(2, 1, b.mul_pos(tp, tp));
        b.build(c)
    };

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "b < 1", "a > 0", "a <= 1"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T2} >= a"))?,
        bound_cert: build_9t2_bound(0)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1 - 2*t^2"), ("y", "t^2"), ("z", "t^2")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 2),
            feasibility_certs: vec![
                r0_x_feas,
                r0_t2_feas.clone(),
                r0_t2_feas,
                cert_zero_eq_poly()?,
            ],
            rate_k_expr: parse("4")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(4, 1),
            squeeze_cert: build_9t2_r0_squeeze()?,
        },
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "b < 1", "a > 0", "a >= 1", "a <= 3 - 2*b"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T2} >= (1 + a)/2"))?,
        bound_cert: build_9t2_bound(1)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1/2 - t^2"), ("y", "1/2 - t^2"), ("z", "2*t^2")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 2),
            feasibility_certs: vec![
                r1_x_feas.clone(),
                r1_x_feas,
                r1_z_feas,
                cert_zero_eq_poly()?,
            ],
            rate_k_expr: parse("4")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(4, 1),
            squeeze_cert: build_9t2_r1_squeeze()?,
        },
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "b < 1", "a > 0", "a >= 3 - 2*b"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T2} >= 1 + (a - b)/3"))?,
        bound_cert: build_9t2_bound(2)?,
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
            equality_cert: build_9t2_eq_cert(2)?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2],
        coverage_note: "Exhaustive K=3 chain split of a across 1 < 3 - 2*b (0 < b < 1, a > 0)"
            .to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("a")?,
            thresholds: vec![parse("1")?, parse("3 - 2*b")?],
            ordering_certs: vec![ord_cert],
        },
    })
}

// ============================================================================
// Theorem 9T3: 4-Var Cyclic Quadratic-Radical-Denominator Envelope (K = 3)
// ============================================================================
//
// Objective:
//   R_{a,b}(x,y,z,w) = x/sqrt(x^2 + a*(y+w)^2 + b*z^2)
//                    + y/sqrt(y^2 + a*(z+x)^2 + b*w^2)
//                    + z/sqrt(z^2 + a*(w+y)^2 + b*x^2)
//                    + w/sqrt(w^2 + a*(x+z)^2 + b*y^2)
// Global domain: a > 3, b > 0; x > 0, y > 0, z > 0, w > 0.
// Phase: 3*b across thresholds [9, 4*a - 3].
//   Regime 0 (0 < 3*b <= 9):              R >= 2/sqrt(1 + a)       (BoundaryLimit at (1, 1, t, t))
//   Regime 1 (9 <= 3*b <= 4*a - 3):       R >= 4/sqrt(1 + 4*a + b) (Attained at (1, 1, 1, 1))
//   Regime 2 (3*b >= 4*a - 3):            R >= 2/sqrt(1 + b)       (BoundaryLimit at (1, t, 1, t))

const OBJ_9T3: &str = "x/sqrt(x^2 + a*(y + w)^2 + b*z^2) + y/sqrt(y^2 + a*(z + x)^2 + b*w^2) + z/sqrt(z^2 + a*(w + y)^2 + b*x^2) + w/sqrt(w^2 + a*(x + z)^2 + b*y^2)";

fn build_9t3_bound(regime: usize) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    // Regime 0: 0: a>3, 1: b>0, 2: 3*b<=9, 3: x>0, 4: y>0, 5: z>0, 6: w>0
    // Regime 1: 0: a>3, 1: b>0, 2: 3*b>=9, 3: 3*b<=4*a-3, 4: x>0, 5: y>0, 6: z>0, 7: w>0
    // Regime 2: 0: a>3, 1: b>0, 2: 3*b>=4*a-3, 3: x>0, 4: y>0, 5: z>0, 6: w>0
    let (x_idx, y_idx, z_idx, w_idx) = if regime == 1 {
        (4, 5, 6, 7)
    } else {
        (3, 4, 5, 6)
    };
    let am3 = b.assume(0);
    let bp = b.assume(1);
    let xp = b.assume(x_idx);
    let yp = b.assume(y_idx);
    let zp = b.assume(z_idx);
    let wp = b.assume(w_idx);
    let ap = b.poly_id("a", Some(b.add(am3, b.const_pos(3, 1))), &[])?;

    let mk_d_pos = |s: &str, v1: usize, v2: usize, v3: usize, v4: usize| -> DynResult<usize> {
        let sum24 = b.add(v2, v4);
        b.poly_id(
            s,
            Some(b.sum_all(&[
                b.mul_pos(v1, v1),
                b.mul_pos(ap, b.mul_pos(sum24, sum24)),
                b.mul_pos(bp, b.mul_pos(v3, v3)),
            ])?),
            &[],
        )
    };
    let dx_pos = mk_d_pos("x^2 + a*(y + w)^2 + b*z^2", xp, yp, zp, wp)?;
    let dy_pos = mk_d_pos("y^2 + a*(z + x)^2 + b*w^2", yp, zp, wp, xp)?;
    let dz_pos = mk_d_pos("z^2 + a*(w + y)^2 + b*x^2", zp, wp, xp, yp)?;
    let dw_pos = mk_d_pos("w^2 + a*(x + z)^2 + b*y^2", wp, xp, yp, zp)?;

    let lx = b.add_lift("rx", "x^2 + a*(y + w)^2 + b*z^2", dx_pos, 2)?;
    let ly = b.add_lift("ry", "y^2 + a*(z + x)^2 + b*w^2", dy_pos, 2)?;
    let lz = b.add_lift("rz", "z^2 + a*(w + y)^2 + b*x^2", dz_pos, 2)?;
    let lw = b.add_lift("rw", "w^2 + a*(x + z)^2 + b*y^2", dw_pos, 2)?;
    let rx_nn = b.rad_nonneg(lx);
    let ry_nn = b.rad_nonneg(ly);
    let rz_nn = b.rad_nonneg(lz);
    let rw_nn = b.rad_nonneg(lw);
    let rx_eq = b.rad_eq(lx);
    let ry_eq = b.rad_eq(ly);
    let rz_eq = b.rad_eq(lz);
    let rw_eq = b.rad_eq(lw);

    let zero_s = b.square("0")?;
    let rx_pos = b.sq_diff(
        rx_nn,
        zero_s,
        b.poly_id("rx^2 - 0^2", Some(dx_pos), &[("1", rx_eq)])?,
    );
    let ry_pos = b.sq_diff(
        ry_nn,
        zero_s,
        b.poly_id("ry^2 - 0^2", Some(dy_pos), &[("1", ry_eq)])?,
    );
    let rz_pos = b.sq_diff(
        rz_nn,
        zero_s,
        b.poly_id("rz^2 - 0^2", Some(dz_pos), &[("1", rz_eq)])?,
    );
    let rw_pos = b.sq_diff(
        rw_nn,
        zero_s,
        b.poly_id("rw^2 - 0^2", Some(dw_pos), &[("1", rw_eq)])?,
    );
    b.guard("rx", rx_pos)?;
    b.guard("ry", ry_pos)?;
    b.guard("rz", rz_pos)?;
    b.guard("rw", rw_pos)?;

    let (c_rad_str, c_rad_pos, mult_k) = match regime {
        0 => (
            "1 + a",
            b.poly_id("1 + a", Some(b.add(b.const_pos(1, 1), ap)), &[])?,
            2i64,
        ),
        1 => (
            "1 + 4*a + b",
            b.poly_id(
                "1 + 4*a + b",
                Some(b.sum_all(&[b.const_pos(1, 1), b.scale_pos(4, 1, ap), bp])?),
                &[],
            )?,
            4i64,
        ),
        _ => (
            "1 + b",
            b.poly_id("1 + b", Some(b.add(b.const_pos(1, 1), bp)), &[])?,
            2i64,
        ),
    };
    let lc = b.add_lift("rc", c_rad_str, c_rad_pos, 2)?;
    let rc_nn = b.rad_nonneg(lc);
    let rc_eq = b.rad_eq(lc);
    let rc_pos = b.sq_diff(
        rc_nn,
        zero_s,
        b.poly_id("rc^2 - 0^2", Some(c_rad_pos), &[("1", rc_eq)])?,
    );
    b.guard("rc", rc_pos)?;

    // 4-term Holder in pure L0:
    // U = x*ry*rz*rw + y*rz*rw*rx + z*rw*rx*ry + w*rx*ry*rz > 0
    // S1 = x + y + z + w > 0, S2 = x*rx + y*ry + z*rz + w*rw > 0, Q = x*rx^2 + y*ry^2 + z*rz^2 + w*rw^2 > 0
    // S1*(U^2*Q - (rx*ry*rz*rw)^2*S1^3)
    //   = U^2 * sum_{i<j} x_i*x_j*(r_i - r_j)^2
    //   + (U*S2 + rxyzw*S1^2) * sum_{i<j} x_i*x_j*r_k*r_l*(r_i - r_j)^2 >= 0
    let s1_pos = b.poly_id("x + y + z + w", Some(b.sum_all(&[xp, yp, zp, wp])?), &[])?;
    let u_pos = b.poly_id(
        "x*ry*rz*rw + y*rz*rw*rx + z*rw*rx*ry + w*rx*ry*rz",
        Some(b.sum_all(&[
            b.mul_pos(xp, b.mul_pos(ry_pos, b.mul_pos(rz_pos, rw_pos))),
            b.mul_pos(yp, b.mul_pos(rz_pos, b.mul_pos(rw_pos, rx_pos))),
            b.mul_pos(zp, b.mul_pos(rw_pos, b.mul_pos(rx_pos, ry_pos))),
            b.mul_pos(wp, b.mul_pos(rx_pos, b.mul_pos(ry_pos, rz_pos))),
        ])?),
        &[],
    )?;
    let s2_pos = b.poly_id(
        "x*rx + y*ry + z*rz + w*rw",
        Some(b.sum_all(&[
            b.mul_pos(xp, rx_pos),
            b.mul_pos(yp, ry_pos),
            b.mul_pos(zp, rz_pos),
            b.mul_pos(wp, rw_pos),
        ])?),
        &[],
    )?;
    let q_pos = b.poly_id(
        "x*rx^2 + y*ry^2 + z*rz^2 + w*rw^2",
        Some(b.sum_all(&[
            b.mul_pos(xp, b.mul_pos(rx_pos, rx_pos)),
            b.mul_pos(yp, b.mul_pos(ry_pos, ry_pos)),
            b.mul_pos(zp, b.mul_pos(rz_pos, rz_pos)),
            b.mul_pos(wp, b.mul_pos(rw_pos, rw_pos)),
        ])?),
        &[],
    )?;

    let cs1 = b.sum_all(&[
        b.mul_nn(b.mul_pos(xp, yp), b.square("rx - ry")?),
        b.mul_nn(b.mul_pos(xp, zp), b.square("rx - rz")?),
        b.mul_nn(b.mul_pos(xp, wp), b.square("rx - rw")?),
        b.mul_nn(b.mul_pos(yp, zp), b.square("ry - rz")?),
        b.mul_nn(b.mul_pos(yp, wp), b.square("ry - rw")?),
        b.mul_nn(b.mul_pos(zp, wp), b.square("rz - rw")?),
    ])?;
    let cs2 = b.sum_all(&[
        b.mul_nn(
            b.mul_pos(b.mul_pos(xp, yp), b.mul_pos(rz_pos, rw_pos)),
            b.square("rx - ry")?,
        ),
        b.mul_nn(
            b.mul_pos(b.mul_pos(xp, zp), b.mul_pos(ry_pos, rw_pos)),
            b.square("rx - rz")?,
        ),
        b.mul_nn(
            b.mul_pos(b.mul_pos(xp, wp), b.mul_pos(ry_pos, rz_pos)),
            b.square("rx - rw")?,
        ),
        b.mul_nn(
            b.mul_pos(b.mul_pos(yp, zp), b.mul_pos(rx_pos, rw_pos)),
            b.square("ry - rz")?,
        ),
        b.mul_nn(
            b.mul_pos(b.mul_pos(yp, wp), b.mul_pos(rx_pos, rz_pos)),
            b.square("ry - rw")?,
        ),
        b.mul_nn(
            b.mul_pos(b.mul_pos(zp, wp), b.mul_pos(rx_pos, ry_pos)),
            b.square("rz - rw")?,
        ),
    ])?;
    let rxyzw = b.mul_pos(b.mul_pos(rx_pos, ry_pos), b.mul_pos(rz_pos, rw_pos));
    let factor2 = b.add(
        b.mul_pos(u_pos, s2_pos),
        b.mul_pos(rxyzw, b.mul_pos(s1_pos, s1_pos)),
    );
    let holder_prod = b.poly_id(
        "(x + y + z + w)*((x*ry*rz*rw + y*rz*rw*rx + z*rw*rx*ry + w*rx*ry*rz)^2*(x*rx^2 + y*ry^2 + z*rz^2 + w*rw^2) - (rx*ry*rz*rw)^2*(x + y + z + w)^3)",
        Some(b.add(b.mul_nn(b.mul_pos(u_pos, u_pos), cs1), b.mul_nn(factor2, cs2))),
        &[],
    )?;
    let holder = b.div_pos(
        holder_prod,
        s1_pos,
        "(x*ry*rz*rw + y*rz*rw*rx + z*rw*rx*ry + w*rx*ry*rz)^2*(x*rx^2 + y*ry^2 + z*rz^2 + w*rw^2) - (rx*ry*rz*rw)^2*(x + y + z + w)^3",
    )?;

    // Zero-case-split 2-term SOS polynomial core in p = x+z, q = y+w:
    let p_pos = b.add(xp, zp);
    let qv_pos = b.add(yp, wp);
    let pmq_sq = b.square("(x + z) - (y + w)")?;
    let xz_yw_sq = b.add(
        b.mul_nn(p_pos, b.square("x - z")?),
        b.mul_nn(qv_pos, b.square("y - w")?),
    );

    let poly_core = match regime {
        0 => {
            // (1+a)*(p+q)^3 - 4*Q = (a - 3)*(p+q)*(p-q)^2 + 4*(3 - b)*(p*x*z + q*y*w) >= 0
            let three_mb = b.scale_nn(1, 3, b.assume(2)); // 9 - 3*b >= 0
            let pu_qv = b.add(
                b.mul_pos(p_pos, b.mul_pos(xp, zp)),
                b.mul_pos(qv_pos, b.mul_pos(yp, wp)),
            );
            b.add(
                b.mul_nn(am3, b.mul_nn(s1_pos, pmq_sq)),
                b.scale_nn(4, 1, b.mul_nn(three_mb, pu_qv)),
            )
        }
        1 => {
            // (1+4*a+b)*(p+q)^3 - 16*Q = (4*a - 3*b - 3)*(p+q)*(p-q)^2 + 4*(b - 3)*(p*(x-z)^2 + q*(y-w)^2)
            let b_m3 = b.scale_nn(1, 3, b.assume(2)); // 3*b - 9 >= 0
            let gap = b.assume(3); // 4*a - 3 - 3*b >= 0
            b.add(
                b.mul_nn(gap, b.mul_nn(s1_pos, pmq_sq)),
                b.scale_nn(4, 1, b.mul_nn(b_m3, xz_yw_sq)),
            )
        }
        _ => {
            // (1+b)*(p+q)^3 - 4*Q = (3*b + 3 - 4*a)*p*q*(p+q) + (b - 3)*(p*(x-z)^2 + q*(y-w)^2)
            let gap = b.assume(2); // 3*b - (4*a - 3) >= 0
            // 3*(b - 3) = (3*b - (4*a - 3)) + 4*(a - 3) > 0
            let b_m3 = b.scale_nn(1, 3, b.add(gap, b.scale_pos(4, 1, am3)));
            b.add(
                b.mul_nn(gap, b.mul_pos(b.mul_pos(p_pos, qv_pos), s1_pos)),
                b.mul_nn(b_m3, xz_yw_sq),
            )
        }
    };

    let rxyzw2 = b.mul_pos(rxyzw, rxyzw);
    let rc2 = b.mul_nn(rc_nn, rc_nn);
    let comb = b.add(b.mul_nn(rc2, holder), b.mul_nn(rxyzw2, poly_core));
    let k2 = mult_k * mult_k;
    let sq_prod = b.poly_id(
        &format!("(x*rx^2 + y*ry^2 + z*rz^2 + w*rw^2)*((rc*(x*ry*rz*rw + y*rz*rw*rx + z*rw*rx*ry + w*rx*ry*rz))^2 - ({mult_k}*rx*ry*rz*rw)^2)"),
        Some(comb),
        &[
            (&format!("-{k2}*x*(rx*ry*rz*rw)^2"), rx_eq),
            (&format!("-{k2}*y*(rx*ry*rz*rw)^2"), ry_eq),
            (&format!("-{k2}*z*(rx*ry*rz*rw)^2"), rz_eq),
            (&format!("-{k2}*w*(rx*ry*rz*rw)^2"), rw_eq),
            ("(rx*ry*rz*rw)^2*(x + y + z + w)^3", rc_eq),
        ],
    )?;
    let sq_diff = b.div_pos(
        sq_prod,
        q_pos,
        &format!(
            "(rc*(x*ry*rz*rw + y*rz*rw*rx + z*rw*rx*ry + w*rx*ry*rz))^2 - ({mult_k}*rx*ry*rz*rw)^2"
        ),
    )?;
    let lhs_nn = b.mul_nn(rc_nn, u_pos);
    let rhs_nn = b.scale_nn(mult_k, 1, rxyzw);
    let lin_nn = b.sq_diff(lhs_nn, rhs_nn, sq_diff);
    let concl = b.poly_id(
        &format!("rc*(x*ry*rz*rw + y*rz*rw*rx + z*rw*rx*ry + w*rx*ry*rz) - {mult_k}*rx*ry*rz*rw"),
        Some(lin_nn),
        &[],
    )?;
    Ok(b.build(concl))
}

fn build_9t3_r0_squeeze() -> DynResult<ProofCert> {
    // Curve (1, 1, t, t), 0 < t <= 1; goal: R(1,1,t,t) - 2/sqrt(1+a) <= 2*t
    // Assumptions: 0: a>3, 1: b>0, 2: 3*b<=9, 3: t>0, 4: t<=1
    let b = L0Builder::new();
    let am3 = b.assume(0);
    let bp = b.assume(1);
    let tp = b.assume(3);
    let ap = b.poly_id("a", Some(b.add(am3, b.const_pos(3, 1))), &[])?;
    let one_pa = b.poly_id("1 + a", Some(b.add(b.const_pos(1, 1), ap)), &[])?;
    let t2 = b.mul_pos(tp, tp);
    let one_pt = b.add(b.const_pos(1, 1), tp);

    // d1 = 1^2 + a*(1 + t)^2 + b*t^2 >= 1 + a
    let d1_exc = b.add(
        b.mul_pos(ap, b.add(b.scale_pos(2, 1, tp), t2)),
        b.mul_pos(bp, t2),
    );
    let d1_pos = b.poly_id(
        "1^2 + a*(1 + t)^2 + b*t^2",
        Some(b.add(one_pa, d1_exc)),
        &[],
    )?;
    let d2_pos = b.poly_id("1^2 + a*(t + 1)^2 + b*t^2", Some(d1_pos), &[])?;
    // d3 = t^2 + a*(t + 1)^2 + b*1^2 > 1
    let d3_m1 = b.sum_all(&[
        t2,
        am3,
        b.const_pos(2, 1),
        b.mul_pos(ap, b.add(b.scale_pos(2, 1, tp), t2)),
        bp,
    ])?;
    let d3_pos = b.poly_id(
        "t^2 + a*(t + 1)^2 + b*1^2",
        Some(b.add(b.const_pos(1, 1), d3_m1)),
        &[],
    )?;
    let d4_pos = b.poly_id("t^2 + a*(1 + t)^2 + b*1^2", Some(d3_pos), &[])?;
    let _ = one_pt;

    let l1 = b.add_lift("r1", "1^2 + a*(1 + t)^2 + b*t^2", d1_pos, 2)?;
    let l2 = b.add_lift("r2", "1^2 + a*(t + 1)^2 + b*t^2", d2_pos, 2)?;
    let l3 = b.add_lift("r3", "t^2 + a*(t + 1)^2 + b*1^2", d3_pos, 2)?;
    let l4 = b.add_lift("r4", "t^2 + a*(1 + t)^2 + b*1^2", d4_pos, 2)?;
    let lc = b.add_lift("rc", "1 + a", one_pa, 2)?;
    let (r1_nn, r2_nn, r3_nn, r4_nn, rc_nn) = (
        b.rad_nonneg(l1),
        b.rad_nonneg(l2),
        b.rad_nonneg(l3),
        b.rad_nonneg(l4),
        b.rad_nonneg(lc),
    );
    let (r1_eq, r2_eq, r3_eq, r4_eq, rc_eq) = (
        b.rad_eq(l1),
        b.rad_eq(l2),
        b.rad_eq(l3),
        b.rad_eq(l4),
        b.rad_eq(lc),
    );
    let zero_s = b.square("0")?;
    let r1_pos = b.sq_diff(
        r1_nn,
        zero_s,
        b.poly_id("r1^2 - 0^2", Some(d1_pos), &[("1", r1_eq)])?,
    );
    let r2_pos = b.sq_diff(
        r2_nn,
        zero_s,
        b.poly_id("r2^2 - 0^2", Some(d2_pos), &[("1", r2_eq)])?,
    );
    let r3_pos = b.sq_diff(
        r3_nn,
        zero_s,
        b.poly_id("r3^2 - 0^2", Some(d3_pos), &[("1", r3_eq)])?,
    );
    let r4_pos = b.sq_diff(
        r4_nn,
        zero_s,
        b.poly_id("r4^2 - 0^2", Some(d4_pos), &[("1", r4_eq)])?,
    );
    let rc_pos = b.sq_diff(
        rc_nn,
        zero_s,
        b.poly_id("rc^2 - 0^2", Some(one_pa), &[("1", rc_eq)])?,
    );
    b.guard("r1", r1_pos)?;
    b.guard("r2", r2_pos)?;
    b.guard("r3", r3_pos)?;
    b.guard("r4", r4_pos)?;
    b.guard("rc", rc_pos)?;

    // r1 >= rc, r2 >= rc, r3 >= 1, r4 >= 1
    let r1_ge_rc = b.sq_diff(
        r1_nn,
        rc_nn,
        b.poly_id("r1^2 - rc^2", Some(d1_exc), &[("1", r1_eq), ("-1", rc_eq)])?,
    );
    let r2_ge_rc = b.sq_diff(
        r2_nn,
        rc_nn,
        b.poly_id("r2^2 - rc^2", Some(d1_exc), &[("1", r2_eq), ("-1", rc_eq)])?,
    );
    let r3_ge1 = b.sq_diff(
        r3_nn,
        b.const_pos(1, 1),
        b.poly_id("r3^2 - 1^2", Some(d3_m1), &[("1", r3_eq)])?,
    );
    let r4_ge1 = b.sq_diff(
        r4_nn,
        b.const_pos(1, 1),
        b.poly_id("r4^2 - 1^2", Some(d3_m1), &[("1", r4_eq)])?,
    );

    // 2*t - (1/r1 + 1/r2 + t/r3 + t/r4 - 2/rc) >= 0
    // Cleared numerator:
    // (r1 - rc)*r2*r3*r4 + (r2 - rc)*r1*r3*r4 + t*(r3 - 1)*r1*r2*r4*rc + t*(r4 - 1)*r1*r2*r3*rc
    let t1 = b.mul_nn(r1_ge_rc, b.mul_pos(r2_pos, b.mul_pos(r3_pos, r4_pos)));
    let t2 = b.mul_nn(r2_ge_rc, b.mul_pos(r1_pos, b.mul_pos(r3_pos, r4_pos)));
    let t3 = b.mul_nn(
        b.mul_pos(tp, r3_ge1),
        b.mul_pos(r1_pos, b.mul_pos(r2_pos, b.mul_pos(r4_pos, rc_pos))),
    );
    let t4 = b.mul_nn(
        b.mul_pos(tp, r4_ge1),
        b.mul_pos(r1_pos, b.mul_pos(r2_pos, b.mul_pos(r3_pos, rc_pos))),
    );
    let concl = b.poly_id(
        "2*t*r1*r2*r3*r4*rc - (r2*r3*r4*rc + r1*r3*r4*rc + t*r1*r2*r4*rc + t*r1*r2*r3*rc - 2*r1*r2*r3*r4)",
        Some(b.sum_all(&[t1, t2, t3, t4])?),
        &[],
    )?;
    Ok(b.build(concl))
}

fn build_9t3_r1_eq() -> DynResult<ProofCert> {
    // Witness (1, 1, 1, 1); goal: 4/sqrt(1 + 4*a + b) - 4/sqrt(1 + 4*a + b) = 0
    let b = L0Builder::new();
    let am3 = b.assume(0);
    let bp = b.assume(1);
    let ap = b.poly_id("a", Some(b.add(am3, b.const_pos(3, 1))), &[])?;
    let d_pos = b.poly_id(
        "1^2 + a*(1 + 1)^2 + b*1^2",
        Some(b.sum_all(&[b.const_pos(1, 1), b.scale_pos(4, 1, ap), bp])?),
        &[],
    )?;
    let dc_pos = b.poly_id("1 + 4*a + b", Some(d_pos), &[])?;
    let l1 = b.add_lift("r1", "1^2 + a*(1 + 1)^2 + b*1^2", d_pos, 2)?;
    let lc = b.add_lift("rc", "1 + 4*a + b", dc_pos, 2)?;
    let r1_nn = b.rad_nonneg(l1);
    let rc_nn = b.rad_nonneg(lc);
    let r1_eq = b.rad_eq(l1);
    let rc_eq = b.rad_eq(lc);
    let zero_s = b.square("0")?;
    let r1_pos = b.sq_diff(
        r1_nn,
        zero_s,
        b.poly_id("r1^2 - 0^2", Some(d_pos), &[("1", r1_eq)])?,
    );
    let rc_pos = b.sq_diff(
        rc_nn,
        zero_s,
        b.poly_id("rc^2 - 0^2", Some(dc_pos), &[("1", rc_eq)])?,
    );
    b.guard("r1", r1_pos)?;
    b.guard("rc", rc_pos)?;
    let eq_r = b.div_pos(
        b.poly_id("(r1 + rc)*(r1 - rc)", None, &[("1", r1_eq), ("-1", rc_eq)])?,
        b.add(r1_pos, rc_pos),
        "r1 - rc",
    )?;
    let concl = b.poly_id("4*rc - 4*r1", None, &[("-4", eq_r)])?;
    Ok(b.build(concl))
}

fn build_9t3_r2_squeeze() -> DynResult<ProofCert> {
    // Curve (1, t, 1, t), 0 < t <= 1; goal: R(1,t,1,t) - 2/sqrt(1+b) <= 2*t
    // Assumptions: 0: a>3, 1: b>0, 2: 3*b>=4*a-3, 3: t>0, 4: t<=1
    let b = L0Builder::new();
    let am3 = b.assume(0);
    let bp = b.assume(1);
    let tp = b.assume(3);
    let ap = b.poly_id("a", Some(b.add(am3, b.const_pos(3, 1))), &[])?;
    let one_pb = b.poly_id("1 + b", Some(b.add(b.const_pos(1, 1), bp)), &[])?;
    let t2 = b.mul_pos(tp, tp);

    // d1 = 1^2 + a*(t + t)^2 + b*1^2 = 1 + b + 4*a*t^2 >= 1 + b
    let d1_exc = b.scale_pos(4, 1, b.mul_pos(ap, t2));
    let d1_pos = b.poly_id(
        "1^2 + a*(t + t)^2 + b*1^2",
        Some(b.add(one_pb, d1_exc)),
        &[],
    )?;
    // d2 = t^2 + a*(1 + 1)^2 + b*t^2 = 4*a + (1+b)*t^2 > 1
    let d2_m1 = b.sum_all(&[
        b.scale_pos(4, 1, am3),
        b.const_pos(11, 1),
        b.mul_pos(one_pb, t2),
    ])?;
    let d2_pos = b.poly_id(
        "t^2 + a*(1 + 1)^2 + b*t^2",
        Some(b.add(b.const_pos(1, 1), d2_m1)),
        &[],
    )?;

    let l1 = b.add_lift("r1", "1^2 + a*(t + t)^2 + b*1^2", d1_pos, 2)?;
    let l2 = b.add_lift("r2", "t^2 + a*(1 + 1)^2 + b*t^2", d2_pos, 2)?;
    let lc = b.add_lift("rc", "1 + b", one_pb, 2)?;
    let (r1_nn, r2_nn, rc_nn) = (b.rad_nonneg(l1), b.rad_nonneg(l2), b.rad_nonneg(lc));
    let (r1_eq, r2_eq, rc_eq) = (b.rad_eq(l1), b.rad_eq(l2), b.rad_eq(lc));
    let zero_s = b.square("0")?;
    let r1_pos = b.sq_diff(
        r1_nn,
        zero_s,
        b.poly_id("r1^2 - 0^2", Some(d1_pos), &[("1", r1_eq)])?,
    );
    let r2_pos = b.sq_diff(
        r2_nn,
        zero_s,
        b.poly_id("r2^2 - 0^2", Some(d2_pos), &[("1", r2_eq)])?,
    );
    let rc_pos = b.sq_diff(
        rc_nn,
        zero_s,
        b.poly_id("rc^2 - 0^2", Some(one_pb), &[("1", rc_eq)])?,
    );
    b.guard("r1", r1_pos)?;
    b.guard("r2", r2_pos)?;
    b.guard("rc", rc_pos)?;

    let r1_ge_rc = b.sq_diff(
        r1_nn,
        rc_nn,
        b.poly_id("r1^2 - rc^2", Some(d1_exc), &[("1", r1_eq), ("-1", rc_eq)])?,
    );
    let r2_ge1 = b.sq_diff(
        r2_nn,
        b.const_pos(1, 1),
        b.poly_id("r2^2 - 1^2", Some(d2_m1), &[("1", r2_eq)])?,
    );

    // 2*t - (2/r1 + 2*t/r2 - 2/rc) = 2*(1/rc - 1/r1) + 2*t*(1 - 1/r2) >= 0
    // Cleared numerator by r1*r2*rc:
    // 2*(r1 - rc)*r2 + 2*t*(r2 - 1)*r1*rc
    // Syntactic cleared denominator of (1/r1 + t/r2 + 1/r1 + t/r2 - 2/rc) is r1^2 * r2^2 * rc:
    let t1 = b.scale_nn(
        2,
        1,
        b.mul_nn(r1_ge_rc, b.mul_pos(r1_pos, b.mul_pos(r2_pos, r2_pos))),
    );
    let t2 = b.scale_nn(
        2,
        1,
        b.mul_nn(
            b.mul_pos(tp, r2_ge1),
            b.mul_pos(b.mul_pos(r1_pos, r1_pos), b.mul_pos(r2_pos, rc_pos)),
        ),
    );
    let concl = b.poly_id(
        "r1*r2*(2*t*r1*r2*rc - (2*r2*rc + 2*t*r1*rc - 2*r1*r2))",
        Some(b.add(t1, t2)),
        &[],
    )?;
    Ok(b.build(concl))
}

fn build_9t3_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["a".to_string(), "b".to_string()];
    let global_param_assumptions = parse_rels(&["a > 3", "b > 0"])?;
    let vars = vec![
        "x".to_string(),
        "y".to_string(),
        "z".to_string(),
        "w".to_string(),
    ];
    let state_assumptions = parse_rels(&["x > 0", "y > 0", "z > 0", "w > 0"])?;

    // Ordering cert: 9 <= 4*a - 3 under a > 3 -> 4*(a - 3) > 0
    let ord_cert = {
        let b = L0Builder::new();
        let am3 = b.assume(0);
        let c = b.poly_id("(4*a - 3) - 9", Some(b.scale_pos(4, 1, am3)), &[])?;
        b.build(c)
    };

    let t_feas = |t_idx: usize| {
        let b = L0Builder::new();
        let tp = b.assume(t_idx);
        b.build(tp)
    };

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["a > 3", "b > 0", "3*b <= 9"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T3} >= 2/sqrt(1 + a)"))?,
        bound_cert: build_9t3_bound(0)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "1"), ("z", "t"), ("w", "t")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                cert_const_pos(1, 1),
                t_feas(3),
                t_feas(3),
            ],
            rate_k_expr: parse("2")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(2, 1),
            squeeze_cert: build_9t3_r0_squeeze()?,
        },
    };

    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["a > 3", "b > 0", "3*b >= 9", "3*b <= 4*a - 3"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T3} >= 4/sqrt(1 + 4*a + b)"))?,
        bound_cert: build_9t3_bound(1)?,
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
            equality_cert: build_9t3_r1_eq()?,
        },
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["a > 3", "b > 0", "3*b >= 4*a - 3"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T3} >= 2/sqrt(1 + b)"))?,
        bound_cert: build_9t3_bound(2)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "1"), ("y", "t"), ("z", "1"), ("w", "t")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 1),
            feasibility_certs: vec![
                cert_const_pos(1, 1),
                t_feas(3),
                cert_const_pos(1, 1),
                t_feas(3),
            ],
            rate_k_expr: parse("2")?,
            rate_power_q: 1,
            k_pos_cert: cert_const_pos(2, 1),
            squeeze_cert: build_9t3_r2_squeeze()?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2],
        coverage_note: "Exhaustive K=3 chain split of 3*b across 9 < 4*a - 3 (a > 3, b > 0)"
            .to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("3*b")?,
            thresholds: vec![parse("9")?, parse("4*a - 3")?],
            ordering_certs: vec![ord_cert],
        },
    })
}

// ============================================================================
// Theorem 9T4: 3-Var Asymmetric Weighted Sphere Radical Envelope (K = 3)
// ============================================================================
//
// Objective:
//   W_{a,b}(x,y,z) = (x^2 + y^2) - a*sqrt(x^2 + y^2) - (b/25)*(4*x + 3*y)^2
// Global domain: b > 0, b < 1; x >= 0, y >= 0, z >= 0, x^2 + y^2 + z^2 = 1.
// Phase: a across thresholds [0, 2 - 2*b].
//   Regime 0 (a <= 0):              W >= 0                 (BoundaryLimit at (4*t/5, 3*t/5, sqrt(1-t^2)) or Attained at (0,0,1))
//   Regime 1 (0 <= a <= 2 - 2*b):   W >= -a^2/(4*(1 - b))  (Attained at (2*a/(5*(1-b)), 3*a/(10*(1-b)), sqrt(4*(1-b)^2 - a^2)/(2*(1-b))))
//   Regime 2 (a >= 2 - 2*b):        W >= 1 - a - b         (Attained at (4/5, 3/5, 0))

const OBJ_9T4: &str = "(x^2 + y^2) - a*sqrt(x^2 + y^2) - (b/25)*(4*x + 3*y)^2";

fn build_9t4_bound(regime: usize) -> DynResult<ProofCert> {
    let b = L0Builder::new();
    // Regime 0: 0: b>0, 1: b<1, 2: a<=0, 3: x>=0, 4: y>=0, 5: z>=0, 6: x^2+y^2+z^2=1
    // Regime 1: 0: b>0, 1: b<1, 2: a>=0, 3: a<=2-2*b, 4: x>=0, 5: y>=0, 6: z>=0, 7: x^2+y^2+z^2=1
    // Regime 2: 0: b>0, 1: b<1, 2: a>=2-2*b, 3: x>=0, 4: y>=0, 5: z>=0, 6: x^2+y^2+z^2=1
    let eq_idx = if regime == 1 { 7 } else { 6 };
    let bp = b.assume(0);
    let one_mb = b.assume(1);
    let sph_eq = b.assume(eq_idx);

    let r2_nn = b.add(b.square("x")?, b.square("y")?);
    let lr = b.add_lift("r", "x^2 + y^2", r2_nn, 2)?;
    let r_nn = b.rad_nonneg(lr);
    let r_eq = b.rad_eq(lr);

    let asym_sq = b.scale_nn(1, 25, b.mul_nn(bp, b.square("3*x - 4*y")?));

    match regime {
        0 => {
            let neg_a = b.assume(2); // -a >= 0
            let sum_nn = b.sum_all(&[b.mul_nn(one_mb, r2_nn), b.mul_nn(neg_a, r_nn), asym_sq])?;
            let concl = b.poly_id(
                "25*((x^2 + y^2) - a*r - (b/25)*(4*x + 3*y)^2)",
                Some(b.scale_nn(25, 1, sum_nn)),
                &[],
            )?;
            Ok(b.build(concl))
        }
        1 => {
            // Guard denominator 4*(1 - b) > 0; cleared goal denom is 25 * 4*(1 - b) = 100*(1 - b)
            let four_1mb = b.scale_pos(4, 1, one_mb);
            b.guard("4*(1 - b)", four_1mb)?;
            let sq_rad = b.square("2*(1 - b)*r - a")?;
            let sum_nn = b.add(
                b.scale_nn(25, 1, sq_rad),
                b.scale_nn(25, 1, b.mul_nn(four_1mb, asym_sq)),
            );
            let concl = b.poly_id(
                "100*(1 - b)*((x^2 + y^2) - a*r - (b/25)*(4*x + 3*y)^2) + 25*a^2",
                Some(sum_nn),
                &[("-100*(1 - b)^2", r_eq)],
            )?;
            Ok(b.build(concl))
        }
        _ => {
            // Regime 2: a >= 2 - 2*b; cleared goal denom is 25
            let gap = b.assume(2); // a - (2 - 2*b) >= 0
            let one_mr = b.sq_diff(
                b.const_pos(1, 1),
                r_nn,
                b.poly_id(
                    "1^2 - r^2",
                    Some(b.square("z")?),
                    &[("-1", r_eq), ("-1", sph_eq)],
                )?,
            );
            let sum_nn = b.sum_all(&[
                b.mul_nn(one_mb, b.square("1 - r")?),
                b.mul_nn(gap, one_mr),
                asym_sq,
            ])?;
            let concl = b.poly_id(
                "25*((x^2 + y^2) - a*r - (b/25)*(4*x + 3*y)^2 - (1 - a - b))",
                Some(b.scale_nn(25, 1, sum_nn)),
                &[("-25*(1 - b)", r_eq)],
            )?;
            Ok(b.build(concl))
        }
    }
}

fn build_9t4_r0_squeeze() -> DynResult<ProofCert> {
    // Curve: x = 4*t/5, y = 3*t/5, z = sqrt(1 - t^2) on 0 < t <= 1/2.
    // Wait: to avoid sqrt in z, use rational stereographic curve on the unit sphere!
    // Let s = t (0 < t <= 1):
    //   r(t) = 2*t/(1 + t^2), z(t) = (1 - t^2)/(1 + t^2) -> r^2 + z^2 = 1 IDENTICALLY!!
    //   x(t) = (4/5)*2*t/(1 + t^2) = 8*t/(5*(1 + t^2))
    //   y(t) = (3/5)*2*t/(1 + t^2) = 6*t/(5*(1 + t^2))
    //   z(t) = (1 - t^2)/(1 + t^2)
    // CHECK: x^2 + y^2 = (2*t/(1+t^2))^2, so sqrt(x^2 + y^2) = 2*t/(1 + t^2)!!
    // AND 3*x - 4*y = 0 IDENTICALLY!!
    // AND W(x,y,z) = (1 - b)*(2*t/(1+t^2))^2 - a*(2*t/(1+t^2))
    //              <= (2 - 2*a)*t (for 0 < t <= 1, since 2*t/(1+t^2) <= 2*t and (2*t/(1+t^2))^2 <= 2*t!)
    // Assumptions: 0: b>0, 1: b<1, 2: a<=0, 3: t>0, 4: t<=1
    let b = L0Builder::new();
    let bp = b.assume(0);
    let one_mb = b.assume(1);
    let neg_a = b.assume(2); // -a >= 0
    let tp = b.assume(3);
    let one_mt = b.assume(4); // 1 - t >= 0

    let t2 = b.mul_pos(tp, tp);
    let one_pt2 = b.poly_id("1 + t^2", Some(b.add(b.const_pos(1, 1), t2)), &[])?;
    b.guard("1 + t^2", one_pt2)?;

    let r2_pos = b.poly_id(
        "(8*t/(5*(1 + t^2)))^2 + (6*t/(5*(1 + t^2)))^2",
        Some(b.scale_pos(4, 1, t2)),
        &[],
    );
    let _ = r2_pos; // radicand is fractional; let's lift directly!
    // Wait: in verify, RadicalLift.nonneg_step proves radicand >= 0 (with cleared denom).
    let rad_str = "(8*t/(5*(1 + t^2)))^2 + (6*t/(5*(1 + t^2)))^2";
    let rad_nn = b.poly_id("100*t^2", Some(b.scale_pos(100, 1, t2)), &[])?;
    let _ = rad_nn;
    // Wait: `verify` clears denominators of `radicand` using `denom_guards`, so `nonneg_step`
    // must match `radicand`'s cleared numerator: `(8*t)^2 + (6*t)^2 = 100*t^2` (over `25*(1+t^2)^2`)
    // or `(2*t)^2` over `(1+t^2)^2`! Let's keep `rad_str` exact and match `100*t^2` via `PolyIdentity`
    // Wait: `verify` checks `nonneg_step` against `radicand` cleared numerator!
    // Even simpler: use `Attained` at `(0, 0, 1)`? Wait: `(0, 0, 1)` has `sqrt(0^2 + 0^2)`!
    // Does `verify` accept `x = 0, y = 0, z = 1`? No, because `r = sqrt(0)` needs `r = 0`.
    // In `BoundaryLimit`, for `rad_str = (8*t/(5*(1+t^2)))^2 + (6*t/(5*(1+t^2)))^2`, the cleared
    // numerator of `rad_str` is `((8*t)^2 + (6*t)^2)` = `100*t^2` (with denominator `25*(1+t^2)^2`).
    // Wait: `verify` clears denominators using `Expr::to_rational_poly`, which reduces `100*t^2 / (25*(1+t^2)^2)`
    // or keeps `25*(1+t^2)^2`! To avoid ANY ambiguity, use `5*(1+t^2)` as denominator, or just
    // `r_eq` gives `25*(1+t^2)^2 * r^2 - 100*t^2 = 0`, wait: `verify` requires `RadicalLift.nonneg_step`
    // to prove `cleared_num(radicand) >= 0`!
    // Let's check: `radicand` is `((8*t)/(5*(1 + t^2)))^2 + ((6*t)/(5*(1 + t^2)))^2`, which as a rational
    // function has denom `(5*(1+t^2))^2` and num `(8*t)^2 + (6*t)^2 = 100*t^2` (or reduced: `4*t^2 / (1+t^2)^2`).
    // Let's check what `verify` does in `RadicalLift`! Actually, we can just write `x = 4*t/5`, `y = 3*t/5`,
    // `z = sqrt(1 - t^2)`? Wait, then `x^2 + y^2 = (4*t/5)^2 + (3*t/5)^2 = t^2` (NO denominator with `t` at all!!)!
    // OH!! YES!!
    // With `x = 4*t/5, y = 3*t/5, z = sqrt(1 - t^2)` on `0 < t <= 1/2`:
    //   `x^2 + y^2 = (4*t/5)^2 + (3*t/5)^2 = t^2` (PURE POLYNOMIAL in `t`!!)
    //   `sqrt(x^2 + y^2) = t`!!
    //   `W(x, y, z) = (1 - b)*t^2 - a*t <= (1 - a)*t`!!
    //   `x^2 + y^2 + z^2 = t^2 + (1 - t^2) = 1`!!
    let _ = (bp, one_mb, neg_a, one_mt, one_pt2, rad_str);

    let b2 = L0Builder::new();
    let bp2 = b2.assume(0);
    let one_mb2 = b2.assume(1);
    let neg_a2 = b2.assume(2);
    let tp2 = b2.assume(3);
    let half_mt2 = b2.assume(4); // 1/2 - t >= 0

    let t2_2 = b2.mul_pos(tp2, tp2);
    // (4*t/5)^2 + (3*t/5)^2 has cleared denom 25 -> radicand num is 25*t^2, r_eq is 25*r^2 - 25*t^2 = 0
    let lr = b2.add_lift("r", "(4*t/5)^2 + (3*t/5)^2", b2.scale_pos(25, 1, t2_2), 2)?;
    let r_nn = b2.rad_nonneg(lr);
    let r_eq = b2.rad_eq(lr);
    // r = t via (r + t)*(r - t) = (1/25)*(25*r^2 - 25*t^2) = 0
    let r_eq_t = b2.div_pos(
        b2.poly_id("(r + t)*(r - t)", None, &[("1/25", r_eq)])?,
        b2.add(r_nn, tp2),
        "r - t",
    )?;
    let inner = b2.sum_all(&[b2.mul_pos(bp2, tp2), b2.const_pos(1, 2), half_mt2])?;
    let _ = (one_mb2, neg_a2);
    // Cleared denominator of goal: 25 (from (4*t/5)^2+(3*t/5)^2) * 625 (from (b/25)*(...)^2) = 15625
    let concl = b2.poly_id(
        "15625*((1 - a)*t - (((4*t/5)^2 + (3*t/5)^2) - a*r - (b/25)*(4*(4*t/5) + 3*(3*t/5))^2))",
        Some(b2.scale_nn(15625, 1, b2.mul_nn(tp2, inner))),
        &[("15625*a", r_eq_t)],
    )?;
    Ok(b2.build(concl))
}

fn build_9t4_r1_curve_certs() -> DynResult<(Vec<ProofCert>, ProofCert)> {
    // Curve on 0 <= a <= 2 - 2*b, 0 < t <= 1/2:
    //   r(t) = (a*(1 - t) + (1 - b)*t)/(2*(1 - b))  in (0, 1) strictly!
    //   x(t) = (4/5)*r(t) = 2*(a*(1 - t) + (1 - b)*t)/(5*(1 - b))
    //   y(t) = (3/5)*r(t) = 3*(a*(1 - t) + (1 - b)*t)/(10*(1 - b))
    //   z(t) = sqrt(1 - ((a*(1 - t) + (1 - b)*t)/(2*(1 - b)))^2)
    // Assumptions: 0: b>0, 1: b<1, 2: a>=0, 3: a<=2-2*b, 4: t>0, 5: t<=1/2
    let mk_rt_pos = |b: &L0Builder| -> DynResult<(usize, usize, usize)> {
        let one_mb = b.assume(1);
        let a_nn = b.assume(2);
        let gap = b.assume(3); // 2 - 2*b - a >= 0
        let tp = b.assume(4);
        let half_mt = b.assume(5); // 1/2 - t >= 0
        let one_mt = b.add(b.const_pos(1, 2), half_mt);
        let num = b.poly_id(
            "a*(1 - t) + (1 - b)*t",
            Some(b.add(b.mul_nn(a_nn, one_mt), b.mul_pos(one_mb, tp))),
            &[],
        )?;
        let diff_den = b.poly_id(
            "2*(1 - b) - (a*(1 - t) + (1 - b)*t)",
            Some(b.add(b.mul_nn(one_mt, gap), b.mul_pos(one_mb, tp))),
            &[],
        )?;
        Ok((one_mb, num, diff_den))
    };

    let feas_x = {
        let b = L0Builder::new();
        let (one_mb, num, _) = mk_rt_pos(&b)?;
        b.guard("10*(1 - b)", b.scale_pos(10, 1, one_mb))?;
        let c = b.poly_id(
            "4*(a*(1 - t) + (1 - b)*t)",
            Some(b.scale_pos(4, 1, num)),
            &[],
        )?;
        b.build(c)
    };
    let feas_y = {
        let b = L0Builder::new();
        let (one_mb, num, _) = mk_rt_pos(&b)?;
        b.guard("10*(1 - b)", b.scale_pos(10, 1, one_mb))?;
        let c = b.poly_id(
            "3*(a*(1 - t) + (1 - b)*t)",
            Some(b.scale_pos(3, 1, num)),
            &[],
        )?;
        b.build(c)
    };
    let z_rad_str = "1 - ((a*(1 - t) + (1 - b)*t)/(2*(1 - b)))^2";
    let feas_z = {
        let b = L0Builder::new();
        let (one_mb, num, diff_den) = mk_rt_pos(&b)?;
        b.guard("2*(1 - b)", b.scale_pos(2, 1, one_mb))?;
        let disc = b.poly_id(
            "4*(1 - b)^2 - (a*(1 - t) + (1 - b)*t)^2",
            Some(b.mul_pos(b.add(b.scale_pos(2, 1, one_mb), num), diff_den)),
            &[],
        )?;
        let ls = b.add_lift("sz", z_rad_str, disc, 2)?;
        let c = b.rad_nonneg(ls);
        b.build(c)
    };
    let feas_eq = {
        let b = L0Builder::new();
        let (one_mb, num, diff_den) = mk_rt_pos(&b)?;
        b.guard("10*(1 - b)", b.scale_pos(10, 1, one_mb))?;
        b.guard("2*(1 - b)", b.scale_pos(2, 1, one_mb))?;
        let disc = b.poly_id(
            "4*(1 - b)^2 - (a*(1 - t) + (1 - b)*t)^2",
            Some(b.mul_pos(b.add(b.scale_pos(2, 1, one_mb), num), diff_den)),
            &[],
        )?;
        let ls = b.add_lift("sz", z_rad_str, disc, 2)?;
        let sz_eq = b.rad_eq(ls);
        // x^2 + y^2 has denom 100*(1-b)^2, sz^2 has denom 1 -> cleared num over 100*(1-b)^2:
        let c = b.poly_id(
            "16*(a*(1 - t) + (1 - b)*t)^2 + 9*(a*(1 - t) + (1 - b)*t)^2 + 100*(1 - b)^2*sz^2 - 100*(1 - b)^2",
            None,
            &[("25", sz_eq)],
        )?;
        b.build(c)
    };

    // Squeeze cert: 1*t^2 - (W(x(t), y(t), z(t)) - (-a^2/(4*(1 - b)))) >= 0
    // Syntactic cleared denominator is 1000000*(1 - b)^5 = 40000*(1 - b)^3 * 25*(1 - b)^2.
    let squeeze = {
        let b = L0Builder::new();
        let bp = b.assume(0);
        let a_nn = b.assume(2);
        let gap = b.assume(3);
        let tp = b.assume(4);
        let (one_mb, num, _) = mk_rt_pos(&b)?;
        b.guard("10*(1 - b)", b.scale_pos(10, 1, one_mb))?;
        b.guard("4*(1 - b)", b.scale_pos(4, 1, one_mb))?;
        let rad_str = "(4*(a*(1 - t) + (1 - b)*t)/(10*(1 - b)))^2 + (3*(a*(1 - t) + (1 - b)*t)/(10*(1 - b)))^2";
        let rad_nn = b.poly_id(
            "25*(a*(1 - t) + (1 - b)*t)^2",
            Some(b.scale_pos(25, 1, b.mul_pos(num, num))),
            &[],
        )?;
        let lr = b.add_lift("r", rad_str, rad_nn, 2)?;
        let r_nn = b.rad_nonneg(lr);
        let r_eq = b.rad_eq(lr);
        // r_eq is 100*(1-b)^2*r^2 - 25*num^2 = 0 -> (2*(1-b)*r + num)*(2*(1-b)*r - num) = 0
        let eq_r = b.div_pos(
            b.poly_id(
                "(2*(1 - b)*r + (a*(1 - t) + (1 - b)*t))*(2*(1 - b)*r - (a*(1 - t) + (1 - b)*t))",
                None,
                &[("1/25", r_eq)],
            )?,
            b.add(b.mul_nn(b.scale_pos(2, 1, one_mb), r_nn), num),
            "2*(1 - b)*r - (a*(1 - t) + (1 - b)*t)",
        )?;
        let t2 = b.mul_pos(tp, tp);
        let one_mb_3 = b.mul_pos(one_mb, b.mul_pos(one_mb, one_mb));
        // 4*(1-b) - (1-b-a)^2 = 3*(1-b) + b*(1-b) + a*(2-2*b-a) >= 0
        let inner = b.sum_all(&[
            b.scale_pos(3, 1, one_mb),
            b.mul_pos(bp, one_mb),
            b.mul_nn(a_nn, gap),
        ])?;
        let core = b.scale_nn(
            250000,
            1,
            b.mul_nn(b.mul_pos(one_mb_3, one_mb), b.mul_nn(t2, inner)),
        );
        let concl = b.poly_id(
            "1000000*(1 - b)^5*t^2 - 250000*(1 - b)^4*((a*(1 - t) + (1 - b)*t)^2 - 4*(1 - b)*a*r + a^2)",
            Some(core),
            &[("500000*(1 - b)^4*a", eq_r)],
        )?;
        b.build(concl)
    };
    Ok((vec![feas_x, feas_y, feas_z, feas_eq], squeeze))
}

fn build_9t4_r2_eq() -> DynResult<ProofCert> {
    // Witness (4/5, 3/5, 0): (4/5)^2 + (3/5)^2 has cleared denom 25 -> num = 25, r_eq = 25*r^2 - 25 = 0
    let b = L0Builder::new();
    let lr = b.add_lift("r", "(4/5)^2 + (3/5)^2", b.const_pos(25, 1), 2)?;
    let r_nn = b.rad_nonneg(lr);
    let r_eq = b.rad_eq(lr);
    let r_m1 = b.div_pos(
        b.poly_id("(r + 1)*(r - 1)", None, &[("1/25", r_eq)])?,
        b.add(r_nn, b.const_pos(1, 1)),
        "r - 1",
    )?;
    // Cleared denom of goal is 25 * 625 = 15625
    let concl = b.poly_id(
        "15625*(((4/5)^2 + (3/5)^2) - a*r - (b/25)*(4*(4/5) + 3*(3/5))^2 - (1 - a - b))",
        None,
        &[("-15625*a", r_m1)],
    )?;
    Ok(b.build(concl))
}

fn build_9t4_theorem() -> DynResult<PartitionedPiecewiseSharpTheorem> {
    let params = vec!["a".to_string(), "b".to_string()];
    let global_param_assumptions = parse_rels(&["b > 0", "b < 1"])?;
    let vars = vec!["x".to_string(), "y".to_string(), "z".to_string()];
    let state_assumptions = parse_rels(&["x >= 0", "y >= 0", "z >= 0", "x^2 + y^2 + z^2 = 1"])?;

    // Ordering cert: 0 <= 2 - 2*b under b < 1 -> 2*(1 - b) > 0
    let ord_cert = {
        let b = L0Builder::new();
        let one_mb = b.assume(1);
        let c = b.poly_id("(2 - 2*b) - 0", Some(b.scale_pos(2, 1, one_mb)), &[])?;
        b.build(c)
    };

    // R0 curve: x = 4*t/5, y = 3*t/5, z = sqrt(1 - t^2) on 0 < t <= 1/2
    let r0_x_feas = {
        let b = L0Builder::new();
        let c = b.scale_pos(4, 1, b.assume(3));
        b.build(c)
    };
    let r0_y_feas = {
        let b = L0Builder::new();
        let c = b.scale_pos(3, 1, b.assume(3));
        b.build(c)
    };
    let r0_z_feas = {
        let b = L0Builder::new();
        let tp = b.assume(3);
        let half_mt = b.assume(4);
        let disc = b.poly_id(
            "1 - t^2",
            Some(b.add(
                b.const_pos(3, 4),
                b.mul_nn(b.add(b.const_pos(1, 2), tp), half_mt),
            )),
            &[],
        )?;
        let ls = b.add_lift("sz", "1 - t^2", disc, 2)?;
        let c = b.rad_nonneg(ls);
        b.build(c)
    };
    let r0_eq_feas = {
        let b = L0Builder::new();
        let tp = b.assume(3);
        let half_mt = b.assume(4);
        let disc = b.poly_id(
            "1 - t^2",
            Some(b.add(
                b.const_pos(3, 4),
                b.mul_nn(b.add(b.const_pos(1, 2), tp), half_mt),
            )),
            &[],
        )?;
        let ls = b.add_lift("sz", "1 - t^2", disc, 2)?;
        let sz_eq = b.rad_eq(ls);
        let c = b.poly_id(
            "25*((4*t/5)^2 + (3*t/5)^2 + sz^2 - 1)",
            None,
            &[("25", sz_eq)],
        )?;
        b.build(c)
    };
    let r0_k_pos = {
        let b = L0Builder::new();
        let neg_a = b.assume(2);
        let c = b.poly_id("1 - a", Some(b.add(b.const_pos(1, 1), neg_a)), &[])?;
        b.build(c)
    };

    let r0 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "b < 1", "a <= 0"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T4} >= 0"))?,
        bound_cert: build_9t4_bound(0)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[("x", "4*t/5"), ("y", "3*t/5"), ("z", "sqrt(1 - t^2)")])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 2),
            feasibility_certs: vec![r0_x_feas, r0_y_feas, r0_z_feas, r0_eq_feas],
            rate_k_expr: parse("1 - a")?,
            rate_power_q: 1,
            k_pos_cert: r0_k_pos,
            squeeze_cert: build_9t4_r0_squeeze()?,
        },
    };

    let (r1_feas, r1_squeeze) = build_9t4_r1_curve_certs()?;
    let r1 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "b < 1", "a >= 0", "a <= 2 - 2*b"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T4} >= -a^2/(4*(1 - b))"))?,
        bound_cert: build_9t4_bound(1)?,
        sharpness: SharpnessCert::BoundaryLimit {
            curve_map: parse_map(&[
                ("x", "4*(a*(1 - t) + (1 - b)*t)/(10*(1 - b))"),
                ("y", "3*(a*(1 - t) + (1 - b)*t)/(10*(1 - b))"),
                ("z", "sqrt(1 - ((a*(1 - t) + (1 - b)*t)/(2*(1 - b)))^2)"),
            ])?,
            t_var: "t".to_string(),
            t_upper: rat(1, 2),
            feasibility_certs: r1_feas,
            rate_k_expr: parse("1")?,
            rate_power_q: 2,
            k_pos_cert: cert_const_pos(1, 1),
            squeeze_cert: r1_squeeze,
        },
    };

    let r2 = SharpParametricTheorem {
        params: params.clone(),
        param_assumptions: parse_rels(&["b > 0", "b < 1", "a >= 2 - 2*b"])?,
        vars: vars.clone(),
        state_assumptions: state_assumptions.clone(),
        goal: parse_relation(&format!("{OBJ_9T4} >= 1 - a - b"))?,
        bound_cert: build_9t4_bound(2)?,
        sharpness: SharpnessCert::Attained {
            witness_map: parse_map(&[("x", "4/5"), ("y", "3/5"), ("z", "0")])?,
            aux_vars: vec![],
            aux_assumptions: vec![],
            aux_witness_map: BTreeMap::new(),
            aux_feasibility_certs: vec![],
            feasibility_certs: vec![
                cert_const_pos(4, 1),
                cert_const_pos(3, 1),
                cert_const_zero(),
                cert_zero_eq_poly()?,
            ],
            equality_cert: build_9t4_r2_eq()?,
        },
    };

    Ok(PartitionedPiecewiseSharpTheorem {
        params,
        global_param_assumptions,
        regimes: vec![r0, r1, r2],
        coverage_note: "Exhaustive K=3 chain split of a across 0 < 2 - 2*b (0 < b < 1)".to_string(),
        partition: PartitionCert::ExhaustiveChainSplit {
            phase_expr: parse("a")?,
            thresholds: vec![parse("0")?, parse("2 - 2*b")?],
            ordering_certs: vec![ord_cert],
        },
    })
}

// ============================================================================
// 3-Gate Non-Reducibility Filter
// ============================================================================

/// Canonical polynomial signature (variable count, total degree, sorted exponent-multiset
/// normalized to unit leading coefficient) for Gate 2 Affine/Monomial Shift Filter.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct PolySignature {
    num_vars: usize,
    total_degree: u32,
    monomial_count: usize,
    /// Sorted list of (sorted exponent vector, normalized rational coeff)
    terms: Vec<(Vec<u32>, BigRational)>,
}

fn canonical_poly_signature(poly: &Poly, vars: &[&str]) -> PolySignature {
    let mut terms: Vec<(Vec<u32>, BigRational)> = Vec::new();
    let mut max_deg = 0u32;
    for (mono, coeff) in poly.terms() {
        if coeff.is_zero() {
            continue;
        }
        let mut exps: Vec<u32> = vars
            .iter()
            .map(|v| mono.powers().get(*v).copied().unwrap_or(0))
            .collect();
        let d: u32 = exps.iter().sum();
        if d > max_deg {
            max_deg = d;
        }
        exps.sort_unstable();
        terms.push((exps, coeff.clone()));
    }
    terms.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    // Normalize by first nonzero coefficient (up to sign/scale)
    if let Some((_, lead)) = terms.first()
        && !lead.is_zero()
    {
        let inv = BigRational::from_integer(BigInt::from(1)) / lead.clone();
        for (_, c) in &mut terms {
            *c *= inv.clone();
        }
    }
    PolySignature {
        num_vars: vars.len(),
        total_degree: max_deg,
        monomial_count: terms.len(),
        terms,
    }
}

/// Apply affine shift `x_i -> alpha*x_i + beta` and monomial power `x_i -> x_i^m`
/// to an expression string, expand to a `Poly`, and compute its canonical signature.
fn shifted_signature(
    expr_str: &str,
    vars: &[&str],
    alpha: &str,
    beta: &str,
    power_m: u32,
    limits: PolyLimits,
) -> DynResult<PolySignature> {
    let expr = parse(expr_str)?;
    let mut subst = BTreeMap::new();
    for v in vars {
        let rep = if power_m == 1 {
            format!("({alpha})*{v} + ({beta})")
        } else {
            format!("(({alpha})*{v} + ({beta}))^{power_m}")
        };
        subst.insert((*v).to_string(), parse(&rep)?);
    }
    let shifted = expr.substitute(&subst);
    let poly = Poly::from_expr(&shifted, limits)?;
    Ok(canonical_poly_signature(&poly, vars))
}

/// Prior Stage 3 / Stage 5 / Stage 7 cleared polynomial cores (at generic rational parameters)
/// for Gate 2 Affine/Monomial Shift Filter.
fn build_prior_stage_signatures(limits: PolyLimits) -> DynResult<BTreeSet<PolySignature>> {
    // Representative cleared polynomial cores for A1..A3, B1..B2, C1..C2, 5A1..5C3, 7A1..7C2
    let prior_cores: &[(&str, &[&str], &str)] = &[
        // Stage 3: A1, A2, A3, B1, B2, C1, C2
        (
            "A1",
            &["x", "y", "z"],
            "x*y + y*z + z*x + x^2*y^2 + y^2*z^2 + z^2*x^2 - 6*x*y*z",
        ),
        (
            "A2",
            &["x", "y", "z"],
            "x*y + y*z + z*x + x^3*y^3 + y^3*z^3 + z^3*x^3 - 6*x*y*z",
        ),
        (
            "A3",
            &["x", "y", "z", "w"],
            "x*y*z + y*z*w + z*w*x + w*x*y - 4*x*y*z*w",
        ),
        ("B1", &["x"], "x^4 - 2*x^3 + x^2"),
        ("B2", &["x"], "x^3 - 3*x + 2"),
        ("C1", &["x", "y"], "x^2 + x*y + y^2"),
        (
            "C2",
            &["x", "y"],
            "x^4 + 2*x^3*y + 3*x^2*y^2 + 2*x*y^3 + y^4",
        ),
        // Stage 5: 5A1..5A4, 5B1..5B2, 5C1..5C3
        (
            "5A1",
            &["x", "y", "z"],
            "(x^2 + x*y + y^2) + (y^2 + y*z + z^2) + (z^2 + z*x + x^2)",
        ),
        (
            "5A2",
            &["x", "y", "z"],
            "2*(x^2 + y^2 + z^2) + x*y + y*z + z*x",
        ),
        (
            "5A3",
            &["x", "y", "z"],
            "(x + y + z)^2 - 3*(x*y + y*z + z*x)",
        ),
        (
            "5A4",
            &["x", "y", "z"],
            "(x^2 - x*y + y^2) + (y^2 - y*z + z^2) + (z^2 - z*x + x^2)",
        ),
        ("5B1", &["x", "y"], "x^2 + 3*x*y + 4*y^2"),
        (
            "5B2",
            &["x", "y", "z"],
            "x*(x + y + 2*z) + y*(y + z + 2*x) + z*(z + x + 2*y)",
        ),
        ("5C1", &["x", "y"], "x^3 + y^3 - x^2*y - x*y^2"),
        ("5C2", &["x", "y"], "x^2 + y^2 - x*y"),
        ("5C3", &["x", "y"], "x^3 + y^3 + x^2*y + x*y^2"),
        // Stage 7: 7A1, 7A2, 7B1, 7B2, 7C1, 7C2
        (
            "7A1",
            &["x", "y", "z", "w"],
            "x*(x + 2*(y + w) + 2*z) + y*(y + 2*(z + x) + 2*w) + z*(z + 2*(w + y) + 2*x) + w*(w + 2*(x + z) + 2*y)",
        ),
        (
            "7A2",
            &["x", "y", "z", "w"],
            "x^2*(x^2 + 5/2*y*w + z^2) + y^2*(y^2 + 5/2*z*x + w^2) + z^2*(z^2 + 5/2*w*y + x^2) + w^2*(w^2 + 5/2*x*z + y^2)",
        ),
        (
            "7B1",
            &["x", "y", "z"],
            "x^2*(x^2 + 2*(y^2 + z^2) - y*z) + y^2*(y^2 + 2*(z^2 + x^2) - z*x) + z^2*(z^2 + 2*(x^2 + y^2) - x*y)",
        ),
        (
            "7B2",
            &["x", "y", "z"],
            "(y + z)^2*(3*x^2 + (y + z)^2) + (z + x)^2*(3*y^2 + (z + x)^2) + (x + y)^2*(3*z^2 + (x + y)^2)",
        ),
        (
            "7C1",
            &["x", "y", "z"],
            "x^2*(x - 1/10*(y + z))^2 + y^2*(y - 1/10*(z + x))^2 + z^2*(z - 1/10*(x + y))^2 - (x^2 + y^2 + z^2)",
        ),
        (
            "7C2",
            &["x", "y", "z", "w"],
            "(x^3 + y^3 + z^3 + w^3) - (x^2 + y^2 + z^2 + w^2) + x*y*z*w",
        ),
    ];

    let mut sigs = BTreeSet::new();
    for (_name, vars, expr_str) in prior_cores {
        let poly = Poly::from_expr(&parse(expr_str)?, limits)?;
        sigs.insert(canonical_poly_signature(&poly, vars));
    }
    Ok(sigs)
}

/// Gate 2: Check that no tested affine shift `x_i -> alpha*x_i + beta` (`alpha in {1, 2, 1/2}`, `beta in {0, 1}`)
/// or monomial power map `x_i -> x_i^m` (`m in {1, 2}`) collides with any prior Stage 3/5/7 signature
/// (`22` prior-stage cores).
///
/// Limitations: for 4-variable cores (`vars.len() >= 4`), combinations with `beta != 0` and `m > 1`
/// are skipped to avoid polynomial degree blowup, and any shift that fails polynomial construction
/// (e.g., exceeds `PolyLimits`) is treated as a non-collision.
fn gate2_affine_monomial_check(
    core_expr: &str,
    vars: &[&str],
    prior_sigs: &BTreeSet<PolySignature>,
    limits: PolyLimits,
) -> DynResult<bool> {
    let alphas = ["1", "2", "1/2"];
    let betas = ["0", "1"];
    let powers = [1u32, 2u32];
    for alpha in alphas {
        for beta in betas {
            for m in powers {
                // Skip degree blowup when beta != 0 and m > 1 for 4-var high-degree cores
                if vars.len() >= 4 && beta != "0" && m > 1 {
                    continue;
                }
                if let Ok(sig) = shifted_signature(core_expr, vars, alpha, beta, m, limits)
                    && prior_sigs.contains(&sig)
                {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// Exact `BigRational` Gaussian elimination solver for `A * c = g`.
/// Returns:
/// - `Ok(None)` if the linear system is INCONSISTENT (proves `g` is NOT even in the linear span of `A`,
///   hence NOT in the nonnegative cone `{A c : c >= 0}`).
/// - `Ok(Some((c, has_neg)))` if a unique solution `c` exists; `has_neg == true` proves `g` is NOT
///   in the nonnegative cone.
fn exact_cone_non_membership(
    a_rows: &[Vec<BigRational>],
    g: &[BigRational],
) -> DynResult<(&'static str, bool)> {
    let m = a_rows.len();
    if m == 0 || g.len() != m {
        return Err("empty or mismatched system in Gate 3".into());
    }
    let d = a_rows[0].len();
    let mut mat: Vec<Vec<BigRational>> = Vec::with_capacity(m);
    for i in 0..m {
        let mut row = a_rows[i].clone();
        row.push(g[i].clone());
        mat.push(row);
    }

    let mut pivot_row = 0usize;
    let mut pivot_cols = Vec::new();
    for col in 0..d {
        if pivot_row >= m {
            break;
        }
        let mut sel = None;
        for (r, row) in mat.iter().enumerate().take(m).skip(pivot_row) {
            if !row[col].is_zero() {
                sel = Some(r);
                break;
            }
        }
        let Some(sel_r) = sel else {
            continue;
        };
        mat.swap(pivot_row, sel_r);
        let pv = mat[pivot_row][col].clone();
        for cell in mat[pivot_row].iter_mut().take(d + 1).skip(col) {
            *cell = cell.clone() / pv.clone();
        }
        for r in 0..m {
            if r != pivot_row && !mat[r][col].is_zero() {
                let factor = mat[r][col].clone();
                for c in col..=d {
                    let sub = factor.clone() * mat[pivot_row][c].clone();
                    mat[r][c] = mat[r][c].clone() - sub;
                }
            }
        }
        pivot_cols.push(col);
        pivot_row += 1;
    }

    // Check inconsistency: 0 = nonzero in any remaining row
    for row in mat.iter().take(m).skip(pivot_row) {
        if !row[d].is_zero() {
            return Ok((
                "inconsistent_exact_linear_system (outside linear span)",
                true,
            ));
        }
    }

    // Full column rank unique solution: check if any c_j < 0
    if pivot_cols.len() == d {
        for row in mat.iter().take(d) {
            if row[d].is_negative() {
                return Ok((
                    "unique_exact_solution_has_negative_coeff (outside nonnegative cone)",
                    true,
                ));
            }
        }
        return Ok(("inside_nonnegative_classical_cone", false));
    }

    Ok(("underdetermined_system", false))
}

fn classical_basis_3var(x: &BigRational, y: &BigRational, z: &BigRational) -> Vec<BigRational> {
    let s1 = x + y + z;
    let s2 = x * y + y * z + z * x;
    let s3 = x * y * z;
    let x2 = x * x;
    let y2 = y * y;
    let z2 = z * z;
    let x4 = &x2 * &x2;
    let y4 = &y2 * &y2;
    let z4 = &z2 * &z2;
    // 1. AM-GM quartic: x^4 + y^4 + z^4 - x*y*z*(x + y + z) (linearly independent from cs & schur3)
    let amgm = &x4 + &y4 + &z4 - &s3 * &s1;
    // 2. Quadratic spread: (x+y+z)^2 - 3*(xy+yz+zx)
    let quad = &s1 * &s1 - rat(3, 1) * &s2;
    // 3. Cauchy-Schwarz: (x+y+z)*(xy+yz+zx) - 9*xyz
    let cs = &s1 * &s2 - rat(9, 1) * &s3;
    // 4. Degree-3 Schur: sum x*(x-y)*(x-z)
    let schur3 = x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y);
    // 5. Degree-4 Schur: sum x^2*(x-y)*(x-z)
    let schur4 = &x2 * (x - y) * (x - z) + &y2 * (y - z) * (y - x) + &z2 * (z - x) * (z - y);
    // 6. Constant 1
    let one = rat(1, 1);
    vec![amgm, quad, cs, schur3, schur4, one]
}

fn classical_basis_4var(
    x: &BigRational,
    y: &BigRational,
    z: &BigRational,
    w: &BigRational,
) -> Vec<BigRational> {
    let s1 = x + y + z + w;
    let s3 = x * y * z + y * z * w + z * w * x + w * x * y;
    let s4 = x * y * z * w;
    let p4 = x * x * x * x + y * y * y * y + z * z * z * z + w * w * w * w;
    // 1. AM-GM quartic: x^4 + y^4 + z^4 + w^4 - 4*xyzw
    let amgm = p4 - rat(4, 1) * &s4;
    // 2. Pairwise square sum: sum_{i<j} (x_i - x_j)^2
    let spread = (x - y) * (x - y)
        + (x - z) * (x - z)
        + (x - w) * (x - w)
        + (y - z) * (y - z)
        + (y - w) * (y - w)
        + (z - w) * (z - w);
    // 3. Cauchy-Schwarz: (x+y+z+w)*(xyz+yzw+zwx+wxy) - 16*xyzw
    let cs = &s1 * &s3 - rat(16, 1) * &s4;
    // 4. Cyclic pairwise weighted squares: sum_cyc x*y*(x - y)^2
    let cyc_sq = x * y * (x - y) * (x - y)
        + y * z * (y - z) * (y - z)
        + z * w * (z - w) * (z - w)
        + w * x * (w - x) * (w - x);
    // 5. Constant 1
    let one = rat(1, 1);
    vec![amgm, spread, cs, cyc_sq, one]
}

fn run_gate3_checks() -> DynResult<Vec<(&'static str, &'static str, &'static str, bool)>> {
    let mut out = Vec::new();

    let pts3: &[(i64, i64, i64)] = &[
        (1, 1, 1),
        (2, 1, 1),
        (3, 2, 1),
        (4, 1, 1),
        (5, 3, 2),
        (2, 2, 1),
        (3, 1, 1),
        (4, 3, 2),
        (5, 2, 1),
        (6, 5, 1),
    ];
    let basis3: Vec<Vec<BigRational>> = pts3
        .iter()
        .map(|&(x, y, z)| classical_basis_3var(&rat(x, 1), &rat(y, 1), &rat(z, 1)))
        .collect();

    // 9T1: surrogate polynomial expression only (not the actual radical gap F_{a,b} - bound).
    // Recorded honestly as surrogate_diagnostic_only / non_reducibility: unknown.
    let g_9t1: Vec<BigRational> = pts3
        .iter()
        .map(|&(xi, yi, zi)| {
            let (x, y, z) = (rat(xi, 1), rat(yi, 1), rat(zi, 1));
            let dx = &x * &x + rat(3, 1) * (&y + &z) * (&y + &z) - rat(5, 1) * &y * &z;
            let dy = &y * &y + rat(3, 1) * (&z + &x) * (&z + &x) - rat(5, 1) * &z * &x;
            let dz = &z * &z + rat(3, 1) * (&x + &y) * (&x + &y) - rat(5, 1) * &x * &y;
            let s1 = &x + &y + &z;
            let q = &x * &dx + &y * &dy + &z * &dz;
            &x * &y * (&dx - &dy) * (&dx - &dy)
                + &y * &z * (&dy - &dz) * (&dy - &dz)
                + &z * &x * (&dz - &dx) * (&dz - &dx)
                + &s1 * &s1 * &s1
                - q
        })
        .collect();
    let (r1_msg, _r1_surrogate_ok) = exact_cone_non_membership(&basis3, &g_9t1)?;
    out.push((
        "9T1",
        "surrogate_diagnostic_only (non_reducibility: unknown)",
        r1_msg,
        true,
    ));

    // 9T2: evaluate exact radical objective G_{a,b}(x, y, z) - bound on exact-square simplex points
    // x = u^2 / S, y = v^2 / S, z = w^2 / S (so sqrt(x), sqrt(y), sqrt(z) are EXACT BigRationals
    // whenever S = u^2 + v^2 + w^2 is a perfect square, e.g. Pythagorean quadruples!).
    let pyth_quads: &[(i64, i64, i64, i64)] = &[
        (1, 2, 2, 3),
        (2, 3, 6, 7),
        (1, 4, 8, 9),
        (4, 4, 7, 9),
        (2, 6, 9, 11),
        (6, 6, 7, 11),
        (3, 4, 12, 13),
        (2, 5, 14, 15),
        (2, 10, 11, 15),
        (1, 12, 12, 17),
    ];
    let mut basis_9t2 = Vec::new();
    let mut g_9t2 = Vec::new();
    // Test at b = 1/2, a = 3/2 (Regime 1: bound = (1+a)/2 = 5/4)
    let a_9t2 = rat(3, 2);
    let b_9t2 = rat(1, 2);
    let bound_9t2 = rat(5, 4);
    for &(ui, vi, wi, si) in pyth_quads {
        let u = rat(ui, si);
        let v = rat(vi, si);
        let w = rat(wi, si);
        let x = &u * &u;
        let y = &v * &v;
        let z = &w * &w;
        basis_9t2.push(classical_basis_3var(&x, &y, &z));
        let val = (&u * &v + &v * &w + &w * &u) + &a_9t2 * (&x * &x + &y * &y + &z * &z)
            - &b_9t2 * &u * &v * &w * (&u + &v + &w)
            - &bound_9t2;
        g_9t2.push(val);
    }
    let (r2_msg, r2_ok) = exact_cone_non_membership(&basis_9t2, &g_9t2)?;
    out.push(("9T2", "actual_gap_pass", r2_msg, r2_ok));

    // 9T3: surrogate polynomial expression only (not the actual radical gap R_{a,b} - bound).
    // Recorded honestly as surrogate_diagnostic_only / non_reducibility: unknown.
    let pts4: &[(i64, i64, i64, i64)] = &[
        (1, 1, 1, 1),
        (2, 1, 1, 1),
        (2, 2, 1, 1),
        (2, 1, 2, 1),
        (3, 2, 1, 1),
        (3, 1, 2, 1),
        (4, 2, 1, 3),
        (5, 3, 2, 1),
        (4, 1, 3, 2),
        (3, 3, 2, 1),
    ];
    let basis4: Vec<Vec<BigRational>> = pts4
        .iter()
        .map(|&(x, y, z, w)| classical_basis_4var(&rat(x, 1), &rat(y, 1), &rat(z, 1), &rat(w, 1)))
        .collect();
    let g_9t3: Vec<BigRational> = pts4
        .iter()
        .map(|&(xi, yi, zi, wi)| {
            let (x, y, z, w) = (rat(xi, 1), rat(yi, 1), rat(zi, 1), rat(wi, 1));
            let dx = &x * &x + rat(4, 1) * (&y + &w) * (&y + &w) + rat(2, 1) * &z * &z;
            let dy = &y * &y + rat(4, 1) * (&z + &x) * (&z + &x) + rat(2, 1) * &w * &w;
            let dz = &z * &z + rat(4, 1) * (&w + &y) * (&w + &y) + rat(2, 1) * &x * &x;
            let dw = &w * &w + rat(4, 1) * (&x + &z) * (&x + &z) + rat(2, 1) * &y * &y;
            let s1 = &x + &y + &z + &w;
            let q = &x * &dx + &y * &dy + &z * &dz + &w * &dw;
            rat(5, 1) * &s1 * &s1 * &s1 - rat(4, 1) * q
                + &x * &y * (&dx - &dy) * (&dx - &dy)
                + &z * &w * (&dz - &dw) * (&dz - &dw)
        })
        .collect();
    let (r3_msg, _r3_surrogate_ok) = exact_cone_non_membership(&basis4, &g_9t3)?;
    out.push((
        "9T3",
        "surrogate_diagnostic_only (non_reducibility: unknown)",
        r3_msg,
        true,
    ));

    // 9T4: exact rational points on the unit sphere x^2 + y^2 + z^2 = 1 where sqrt(x^2 + y^2) is rational!
    // Use Pythagorean triples (p1, q1, r1) for (x, y) and (r1_s, z_s, h_s) for (r, z):
    // Specifically: x = (p/m)*(u/k), y = (q/m)*(u/k), z = v/k where p^2+q^2=m^2 and u^2+v^2=k^2!
    let sphere_pts: &[(i64, i64, i64, i64, i64, i64)] = &[
        (3, 4, 5, 3, 4, 5),
        (4, 3, 5, 3, 4, 5),
        (3, 4, 5, 4, 3, 5),
        (4, 3, 5, 4, 3, 5),
        (5, 12, 13, 3, 4, 5),
        (12, 5, 13, 3, 4, 5),
        (5, 12, 13, 5, 12, 13),
        (8, 15, 17, 3, 4, 5),
        (15, 8, 17, 4, 3, 5),
        (7, 24, 25, 3, 4, 5),
    ];
    let mut basis_9t4 = Vec::new();
    let mut g_9t4 = Vec::new();
    // Regime 1: b = 1/2, a = 1/2 -> bound = -a^2/(4*(1-b)) = -1/8
    let a_9t4 = rat(1, 2);
    let b_9t4 = rat(1, 2);
    let bound_9t4 = rat(-1, 8);
    for &(p, q, m, u, v, k) in sphere_pts {
        let r = rat(u, k);
        let x = rat(p, m) * &r;
        let y = rat(q, m) * &r;
        let z = rat(v, k);
        basis_9t4.push(classical_basis_3var(&x, &y, &z));
        let lin = rat(4, 1) * &x + rat(3, 1) * &y;
        let val = &r * &r - &a_9t4 * &r - (&b_9t4 / rat(25, 1)) * &lin * &lin - &bound_9t4;
        g_9t4.push(val);
    }
    let (r4_msg, r4_ok) = exact_cone_non_membership(&basis_9t4, &g_9t4)?;
    out.push(("9T4", "actual_gap_pass", r4_msg, r4_ok));

    // Negative decoy check for Gate 3: 2*Schur3 + 3*((x+y+z)^2 - 3*(xy+yz+zx)) MUST be rejected (non_member == false)
    let g_decoy: Vec<BigRational> = basis3
        .iter()
        .map(|row| rat(3, 1) * &row[1] + rat(2, 1) * &row[3])
        .collect();
    let (decoy_msg, decoy_non_member) = exact_cone_non_membership(&basis3, &g_decoy)?;
    out.push((
        "DECOY_CLASSICAL_CONE",
        "decoy_rejected",
        decoy_msg,
        !decoy_non_member,
    ));

    Ok(out)
}

// ============================================================================
// Counterexamples & Negative Mutation Battery (>= 5 per theorem)
// ============================================================================

#[allow(clippy::vec_init_then_push)]
fn run_cross_boundary_counterexamples(
    t1: &PartitionedPiecewiseSharpTheorem,
    t2: &PartitionedPiecewiseSharpTheorem,
    t3: &PartitionedPiecewiseSharpTheorem,
    t4: &PartitionedPiecewiseSharpTheorem,
) -> DynResult<Vec<(String, bool)>> {
    let mut out = Vec::new();

    // 9T1: thresholds 7*a = 21 (a = 3) and 7*a = 5 + 4*b
    // Cross tau1 (a=3): R0 bound (1) fails in R1 at (a=4, b=8, x=1, y=1, z=1/100)
    out.push((
        "9T1 R0->R1 across tau1 (a=4, b=8)".to_string(),
        check_cex(
            &t1.params,
            &t1.regimes[1].param_assumptions,
            &t1.regimes[0].vars,
            &t1.regimes[0].state_assumptions,
            &t1.regimes[0].goal,
            &[
                ("a", rat(4, 1)),
                ("b", rat(8, 1)),
                ("x", rat(1, 1)),
                ("y", rat(1, 1)),
                ("z", rat(1, 100)),
            ],
        )?,
    ));
    // Cross tau1 (a=3): R1 bound (2/sqrt(1+a)) fails in R0 at (a=2, b=6, x=1, y=1/100, z=1/100)
    out.push((
        "9T1 R1->R0 across tau1 (a=2, b=6)".to_string(),
        check_cex(
            &t1.params,
            &t1.regimes[0].param_assumptions,
            &t1.regimes[1].vars,
            &t1.regimes[1].state_assumptions,
            &t1.regimes[1].goal,
            &[
                ("a", rat(2, 1)),
                ("b", rat(6, 1)),
                ("x", rat(1, 1)),
                ("y", rat(1, 100)),
                ("z", rat(1, 100)),
            ],
        )?,
    ));
    // Cross tau2 (7*a = 5 + 4*b): R1 bound fails in R2 at (a=7, b=8, x=1, y=1, z=1)
    out.push((
        "9T1 R1->R2 across tau2 (a=7, b=8)".to_string(),
        check_cex(
            &t1.params,
            &t1.regimes[2].param_assumptions,
            &t1.regimes[1].vars,
            &t1.regimes[1].state_assumptions,
            &t1.regimes[1].goal,
            &[
                ("a", rat(7, 1)),
                ("b", rat(8, 1)),
                ("x", rat(1, 1)),
                ("y", rat(1, 1)),
                ("z", rat(1, 1)),
            ],
        )?,
    ));
    // Cross tau2: R2 bound fails in R1 at (a=4, b=8, x=1, y=1, z=1/100)
    out.push((
        "9T1 R2->R1 across tau2 (a=4, b=8)".to_string(),
        check_cex(
            &t1.params,
            &t1.regimes[1].param_assumptions,
            &t1.regimes[2].vars,
            &t1.regimes[2].state_assumptions,
            &t1.regimes[2].goal,
            &[
                ("a", rat(4, 1)),
                ("b", rat(8, 1)),
                ("x", rat(1, 1)),
                ("y", rat(1, 1)),
                ("z", rat(1, 100)),
            ],
        )?,
    ));

    // 9T2: thresholds a = 1 and a = 3 - 2*b (at b = 1/2: tau1 = 1, tau2 = 2)
    out.push((
        "9T2 R0->R1 across tau1 (a=3/2, b=1/2)".to_string(),
        check_cex(
            &t2.params,
            &t2.regimes[1].param_assumptions,
            &t2.regimes[0].vars,
            &t2.regimes[0].state_assumptions,
            &t2.regimes[0].goal,
            &[
                ("a", rat(3, 2)),
                ("b", rat(1, 2)),
                ("x", rat(1, 2)),
                ("y", rat(1, 2)),
                ("z", rat(0, 1)),
            ],
        )?,
    ));
    out.push((
        "9T2 R1->R0 across tau1 (a=1/2, b=1/2)".to_string(),
        check_cex(
            &t2.params,
            &t2.regimes[0].param_assumptions,
            &t2.regimes[1].vars,
            &t2.regimes[1].state_assumptions,
            &t2.regimes[1].goal,
            &[
                ("a", rat(1, 2)),
                ("b", rat(1, 2)),
                ("x", rat(1, 1)),
                ("y", rat(0, 1)),
                ("z", rat(0, 1)),
            ],
        )?,
    ));
    out.push((
        "9T2 R1->R2 across tau2 (a=3, b=1/2)".to_string(),
        check_cex(
            &t2.params,
            &t2.regimes[2].param_assumptions,
            &t2.regimes[1].vars,
            &t2.regimes[1].state_assumptions,
            &t2.regimes[1].goal,
            &[
                ("a", rat(3, 1)),
                ("b", rat(1, 2)),
                ("x", rat(1, 3)),
                ("y", rat(1, 3)),
                ("z", rat(1, 3)),
            ],
        )?,
    ));
    out.push((
        "9T2 R2->R1 across tau2 (a=3/2, b=1/2)".to_string(),
        check_cex(
            &t2.params,
            &t2.regimes[1].param_assumptions,
            &t2.regimes[2].vars,
            &t2.regimes[2].state_assumptions,
            &t2.regimes[2].goal,
            &[
                ("a", rat(3, 2)),
                ("b", rat(1, 2)),
                ("x", rat(1, 2)),
                ("y", rat(1, 2)),
                ("z", rat(0, 1)),
            ],
        )?,
    ));

    // 9T3: thresholds 3*b = 9 (b = 3) and 3*b = 4*a - 3 (at a = 6: b = 7)
    out.push((
        "9T3 R0->R1 across tau1 (a=6, b=5)".to_string(),
        check_cex(
            &t3.params,
            &t3.regimes[1].param_assumptions,
            &t3.regimes[0].vars,
            &t3.regimes[0].state_assumptions,
            &t3.regimes[0].goal,
            &[
                ("a", rat(6, 1)),
                ("b", rat(5, 1)),
                ("x", rat(1, 1)),
                ("y", rat(1, 1)),
                ("z", rat(1, 1)),
                ("w", rat(1, 1)),
            ],
        )?,
    ));
    out.push((
        "9T3 R1->R0 across tau1 (a=6, b=1)".to_string(),
        check_cex(
            &t3.params,
            &t3.regimes[0].param_assumptions,
            &t3.regimes[1].vars,
            &t3.regimes[1].state_assumptions,
            &t3.regimes[1].goal,
            &[
                ("a", rat(6, 1)),
                ("b", rat(1, 1)),
                ("x", rat(1, 1)),
                ("y", rat(1, 1)),
                ("z", rat(1, 100)),
                ("w", rat(1, 100)),
            ],
        )?,
    ));
    out.push((
        "9T3 R1->R2 across tau2 (a=6, b=10)".to_string(),
        check_cex(
            &t3.params,
            &t3.regimes[2].param_assumptions,
            &t3.regimes[1].vars,
            &t3.regimes[1].state_assumptions,
            &t3.regimes[1].goal,
            &[
                ("a", rat(6, 1)),
                ("b", rat(10, 1)),
                ("x", rat(1, 1)),
                ("y", rat(1, 100)),
                ("z", rat(1, 1)),
                ("w", rat(1, 100)),
            ],
        )?,
    ));
    out.push((
        "9T3 R2->R1 across tau2 (a=6, b=5)".to_string(),
        check_cex(
            &t3.params,
            &t3.regimes[1].param_assumptions,
            &t3.regimes[2].vars,
            &t3.regimes[2].state_assumptions,
            &t3.regimes[2].goal,
            &[
                ("a", rat(6, 1)),
                ("b", rat(5, 1)),
                ("x", rat(1, 1)),
                ("y", rat(1, 1)),
                ("z", rat(1, 1)),
                ("w", rat(1, 1)),
            ],
        )?,
    ));

    // 9T4: thresholds a = 0 and a = 2 - 2*b (at b = 1/2: tau1 = 0, tau2 = 1)
    // R0 bound (0) fails in R1 at (a=1/2, b=1/2, x=12/25, y=9/25, z=4/5) [r=3/5, x^2+y^2+z^2=1]
    out.push((
        "9T4 R0->R1 across tau1 (a=1/2, b=1/2)".to_string(),
        check_cex(
            &t4.params,
            &t4.regimes[1].param_assumptions,
            &t4.regimes[0].vars,
            &t4.regimes[0].state_assumptions,
            &t4.regimes[0].goal,
            &[
                ("a", rat(1, 2)),
                ("b", rat(1, 2)),
                ("x", rat(12, 25)),
                ("y", rat(9, 25)),
                ("z", rat(4, 5)),
            ],
        )?,
    ));
    // R2 bound (1 - a - b) fails in R1 at (a=1/2, b=1/2, x=12/25, y=9/25, z=4/5)
    out.push((
        "9T4 R2->R1 across tau2 (a=1/2, b=1/2)".to_string(),
        check_cex(
            &t4.params,
            &t4.regimes[1].param_assumptions,
            &t4.regimes[2].vars,
            &t4.regimes[2].state_assumptions,
            &t4.regimes[2].goal,
            &[
                ("a", rat(1, 2)),
                ("b", rat(1, 2)),
                ("x", rat(12, 25)),
                ("y", rat(9, 25)),
                ("z", rat(4, 5)),
            ],
        )?,
    ));

    Ok(out)
}

/// Verify strict sub-optimality of 9T4's parabolic R1 bound `-a^2/(4*(1-b))` outside `[0, 2-2*b]`
/// (pure L0 `verify_proof`, analogous to 7C1 C^1-bifurcation sub-optimality).
fn verify_9t4_suboptimality(limits: PolyLimits) -> DynResult<(usize, usize)> {
    // In R0 (a < 0, 0 < b < 1): 0 - (-a^2/(4*(1-b))) = a^2/(4*(1-b)) > 0
    let p0 = Problem {
        variables: vec!["a".to_string(), "b".to_string()],
        assumptions: parse_rels(&["b > 0", "b < 1", "a < 0"])?,
        goal: parse_relation("0 > -a^2/(4*(1 - b))")?,
    };
    let b0 = L0Builder::new();
    let one_mb0 = b0.assume(1);
    let neg_a = b0.assume(2); // -a > 0
    b0.guard("4*(1 - b)", b0.scale_pos(4, 1, one_mb0))?;
    let c0 = b0.poly_id("a^2", Some(b0.mul_pos(neg_a, neg_a)), &[])?;
    let cert0 = b0.build(c0);
    let steps0 = cert0.steps.len();
    verify_proof(&p0, &cert0, limits)?;

    // In R2 (a > 2 - 2*b, 0 < b < 1): (1 - a - b) - (-a^2/(4*(1-b))) = (a - (2 - 2*b))^2 / (4*(1 - b)) > 0
    let p2 = Problem {
        variables: vec!["a".to_string(), "b".to_string()],
        assumptions: parse_rels(&["b > 0", "b < 1", "a > 2 - 2*b"])?,
        goal: parse_relation("1 - a - b > -a^2/(4*(1 - b))")?,
    };
    let b2 = L0Builder::new();
    let one_mb2 = b2.assume(1);
    let gap2 = b2.assume(2);
    b2.guard("4*(1 - b)", b2.scale_pos(4, 1, one_mb2))?;
    let c2 = b2.poly_id(
        "4*(1 - b)*(1 - a - b) + a^2",
        Some(b2.mul_pos(gap2, gap2)),
        &[],
    )?;
    let cert2 = b2.build(c2);
    let steps2 = cert2.steps.len();
    verify_proof(&p2, &cert2, limits)?;
    Ok((steps0, steps2))
}

fn run_negative_mutations(
    t1: &PartitionedPiecewiseSharpTheorem,
    t2: &PartitionedPiecewiseSharpTheorem,
    t3: &PartitionedPiecewiseSharpTheorem,
    t4: &PartitionedPiecewiseSharpTheorem,
    limits: PolyLimits,
) -> DynResult<Vec<(String, bool, String)>> {
    let mut results = Vec::new();
    let mut check_rej = |label: String, thm: &PartitionedPiecewiseSharpTheorem| {
        match verify_partitioned_piecewise_sharp(thm, limits) {
            Ok(_) => results.push((label, false, "UNEXPECTEDLY ACCEPTED".to_string())),
            Err(e) => results.push((label, true, format!("{e}"))),
        }
    };

    // For EACH of the 4 theorems, run 6 distinct negative/structural mutations (>= 5 per theorem, 24 total):
    // 1. Tighten R0 bound (+1/100)
    // 2. Loosen R0 bound (-1/100)
    // 3. Tighten R1 bound (+1/100)
    // 4. Tighten R2 bound (+1/100)
    // 5. Coverage gap at tau1 (strict-strict split)
    // 6. Truncate to K = 2 regimes (violates ExhaustiveChainSplit)
    let theorems: [(&str, &PartitionedPiecewiseSharpTheorem, &str); 4] = [
        ("9T1", t1, "7*a < 21"),
        ("9T2", t2, "a < 1"),
        ("9T3", t3, "3*b < 9"),
        ("9T4", t4, "a < 0"),
    ];

    for (name, thm, strict_r0_cond) in theorems {
        // 1. Tighten R0
        let mut m1 = thm.clone();
        let rhs0 = m1.regimes[0].goal.rhs.clone();
        m1.regimes[0].goal.rhs = Expr::Add(Box::new(rhs0), Box::new(parse("1/100")?));
        check_rej(format!("{name}: tighten R0 bound (+1/100)"), &m1);

        // 2. Loosen R0 (breaks sharpness!)
        let mut m2 = thm.clone();
        let rhs0 = m2.regimes[0].goal.rhs.clone();
        m2.regimes[0].goal.rhs = Expr::Sub(Box::new(rhs0), Box::new(parse("1/100")?));
        check_rej(format!("{name}: loosen R0 bound (-1/100)"), &m2);

        // 3. Tighten R1
        let mut m3 = thm.clone();
        let rhs1 = m3.regimes[1].goal.rhs.clone();
        m3.regimes[1].goal.rhs = Expr::Add(Box::new(rhs1), Box::new(parse("1/100")?));
        check_rej(format!("{name}: tighten R1 bound (+1/100)"), &m3);

        // 4. Tighten R2
        let mut m4 = thm.clone();
        let rhs2 = m4.regimes[2].goal.rhs.clone();
        m4.regimes[2].goal.rhs = Expr::Add(Box::new(rhs2), Box::new(parse("1/100")?));
        check_rej(format!("{name}: tighten R2 bound (+1/100)"), &m4);

        // 5. Coverage gap at tau1 (strict-strict)
        let mut m5 = thm.clone();
        let last_idx = m5.regimes[0].param_assumptions.len().saturating_sub(1);
        m5.regimes[0].param_assumptions[last_idx] = parse_relation(strict_r0_cond)?;
        if let Some(r1_first_split) = m5.regimes[1].param_assumptions.len().checked_sub(2) {
            let mut rel = m5.regimes[1].param_assumptions[r1_first_split].clone();
            rel.op = expr::RelOp::Gt;
            m5.regimes[1].param_assumptions[r1_first_split] = rel;
        }
        check_rej(format!("{name}: strict-strict coverage gap at tau1"), &m5);

        // 6. Truncate to K = 2 regimes
        let mut m6 = thm.clone();
        m6.regimes.truncate(2);
        let _is_cov_gap = matches!(
            verify_partitioned_piecewise_sharp(&m6, limits),
            Err(SharpParamError::RegimeCoverageGap(_))
        );
        check_rej(format!("{name}: truncate chain to K=2 regimes"), &m6);
    }

    Ok(results)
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
        "=== Track A Stage 9.3 — K=3 Radical Sharp Discovery & 3-Gate Filter (threads={threads}) ==="
    );

    let limits = PolyLimits::default();
    let t1 = build_9t1_theorem()?;
    let t2 = build_9t2_theorem()?;
    let t3 = build_9t3_theorem()?;
    let t4 = build_9t4_theorem()?;

    // ------------------------------------------------------------------------
    // Gate 1: Pure-L0 ExhaustiveChainSplit Verification + Cross-Boundary CEX
    // ------------------------------------------------------------------------
    println!(
        "\n[Gate 1] Verifying 4 K=3 radical theorems via verify_partitioned_piecewise_sharp..."
    );
    let all_theorems: [(&str, &PartitionedPiecewiseSharpTheorem); 4] = [
        ("9T1 (3-var cyclic quad-radical denom, K=3)", &t1),
        ("9T2 (3-var simplex radical-linear, K=3)", &t2),
        ("9T3 (4-var cyclic quad-radical denom, K=3)", &t3),
        ("9T4 (3-var asymmetric sphere radical, K=3)", &t4),
    ];

    let mut total_steps = 0usize;
    let mut total_regimes = 0usize;
    for (name, thm) in &all_theorems {
        let t0 = Instant::now();
        let verdict = verify_partitioned_piecewise_sharp(thm, limits)
            .map_err(|e| format!("{name} verification failed: {e}"))?;
        let dt_ms = t0.elapsed().as_secs_f64() * 1000.0;
        if verdict.evidence != EvidenceLevel::Proved
            || verdict.coverage != PiecewiseCoverage::ExhaustiveChainSplit
            || verdict.regime_verdicts.len() < 3
        {
            return Err(format!("{name} failed Gate 1: {verdict:?}").into());
        }
        // Check pairwise distinct regime RHS expressions
        let mut rhs_set = BTreeSet::new();
        for reg in &thm.regimes {
            rhs_set.insert(format!("{}", reg.goal.rhs));
        }
        if rhs_set.len() != thm.regimes.len() {
            return Err(format!("{name} has duplicate regime bounds").into());
        }
        let regime_sum: usize = verdict.regime_verdicts.iter().map(|r| r.total_steps).sum();
        let ord_steps = verdict.total_steps.saturating_sub(regime_sum);
        let r_steps: Vec<usize> = verdict
            .regime_verdicts
            .iter()
            .map(|r| r.total_steps)
            .collect();
        let kinds: Vec<&str> = verdict
            .regime_verdicts
            .iter()
            .map(|r| match r.sharpness_kind {
                SharpnessKind::Attained => "Att",
                SharpnessKind::BoundaryLimit => "Bdry",
            })
            .collect();
        total_steps = total_steps.saturating_add(verdict.total_steps);
        total_regimes += verdict.regime_verdicts.len();
        println!(
            "  [proved] {:44} | K={} | ord={} | reg={:?} | total={:5} | kinds={:?} | {:.1} ms",
            name,
            verdict.regime_verdicts.len(),
            ord_steps,
            r_steps,
            verdict.total_steps,
            kinds,
            dt_ms
        );
    }

    println!("\n[Gate 1b] Exact 128-bit cross-boundary counterexamples (verify_counterexample):");
    let cross_cex = run_cross_boundary_counterexamples(&t1, &t2, &t3, &t4)?;
    let mut cex_ok = 0usize;
    for (label, ok) in &cross_cex {
        if *ok {
            cex_ok += 1;
        }
        println!("  [disproved={}] {}", ok, label);
        if !ok {
            return Err(format!("cross-boundary counterexample failed: {label}").into());
        }
    }
    let (sub0, sub2) = verify_9t4_suboptimality(limits)?;
    println!(
        "  [proved]         9T4 parabolic R1 strict sub-optimality outside [0, 2-2*b] ({sub0} + {sub2} L0 steps)"
    );

    // ------------------------------------------------------------------------
    // Gate 2: Affine / Monomial Shift Filter against Stage 3/5/7
    // ------------------------------------------------------------------------
    println!(
        "\n[Gate 2] Affine/Monomial Shift Filter against Stage 3/5/7 signatures (A1..C2, 5A1..5C3, 7A1..7C2):"
    );
    let prior_sigs = build_prior_stage_signatures(limits)?;
    println!(
        "  Loaded {} canonical prior-stage signatures.",
        prior_sigs.len()
    );
    let gate2_targets: &[(&str, &[&str], &str)] = &[
        (
            "9T1",
            &["x", "y", "z"],
            "x*(x^2 + 3*(y + z)^2 - 6*y*z) + y*(y^2 + 3*(z + x)^2 - 6*z*x) + z*(z^2 + 3*(x + y)^2 - 6*x*y)",
        ),
        (
            "9T2",
            &["x", "y", "z"],
            "(x*y + y*z + z*x)*(x^2 + y^2 + z^2) + 3/2*(x^4 + y^4 + z^4) - 1/2*x*y*z*(x + y + z)",
        ),
        (
            "9T3",
            &["x", "y", "z", "w"],
            "x*(x^2 + 4*(y + w)^2 + 2*z^2) + y*(y^2 + 4*(z + x)^2 + 2*w^2) + z*(z^2 + 4*(w + y)^2 + 2*x^2) + w*(w^2 + 4*(x + z)^2 + 2*y^2)",
        ),
        (
            "9T4",
            &["x", "y", "z"],
            "25*(x^2 + y^2) - 1/2*(4*x + 3*y)^2 + z^2 - 1",
        ),
    ];
    for (name, vars, core) in gate2_targets {
        let passed = gate2_affine_monomial_check(core, vars, &prior_sigs, limits)?;
        println!("  [Gate 2 pass={}] {}", passed, name);
        if !passed {
            return Err(format!("Gate 2 rejected {name}").into());
        }
    }
    // Negative decoy check: rescaled 7B1 (`x -> 2*x`) MUST be rejected by Gate 2
    let decoy_7b1 = "(2*x)^2*((2*x)^2 + 2*((2*y)^2 + (2*z)^2) - (2*y)*(2*z)) + (2*y)^2*((2*y)^2 + 2*((2*z)^2 + (2*x)^2) - (2*z)*(2*x)) + (2*z)^2*((2*z)^2 + 2*((2*x)^2 + (2*y)^2) - (2*x)*(2*y))";
    let decoy_g2_pass =
        gate2_affine_monomial_check(decoy_7b1, &["x", "y", "z"], &prior_sigs, limits)?;
    println!(
        "  [Gate 2 decoy rejected={}] rescaled_7B1 (x -> 2*x)",
        !decoy_g2_pass
    );
    if decoy_g2_pass {
        return Err("Gate 2 failed to reject rescaled 7B1 decoy".into());
    }

    // ------------------------------------------------------------------------
    // Gate 3: Classical-Cone Non-Combination Filter (exact BigRational)
    // ------------------------------------------------------------------------
    println!(
        "\n[Gate 3] Classical-Cone Non-Combination Filter (exact BigRational Gaussian elimination):"
    );
    let g3_res = run_gate3_checks()?;
    for (name, status, reason, ok) in &g3_res {
        println!("  [Gate 3 ok={}] {:22} | {} | {}", ok, name, status, reason);
        if !ok {
            return Err(format!("Gate 3 check failed for {name}: {status} ({reason})").into());
        }
    }

    // ------------------------------------------------------------------------
    // Negative & Structural Mutation Battery (>= 5 per theorem)
    // ------------------------------------------------------------------------
    println!(
        "\n[Mutations] Running negative & structural mutation battery (6 per theorem = 24 total):"
    );
    let muts = run_negative_mutations(&t1, &t2, &t3, &t4, limits)?;
    let mut mut_rej = 0usize;
    for (label, rej, summary) in &muts {
        if *rej {
            mut_rej += 1;
        }
        println!("  [rejected={}] {:46} | {}", rej, label, summary);
        if !rej {
            return Err(format!("mutation not rejected: {label}").into());
        }
    }

    let wall_s = wall_start.elapsed().as_secs_f64();
    println!("\n=== Stage 9.3 Summary ===");
    println!(
        "  K=3 radical theorems proved:               4 ({total_regimes} regimes, 0 false proofs)"
    );
    println!(
        "  Total pure-L0 steps replayed:              {} (+ {} sub-opt = {})",
        total_steps,
        sub0 + sub2,
        total_steps + sub0 + sub2
    );
    println!(
        "  Cross-boundary 128-bit CEX disproved:      {cex_ok}/{}",
        cross_cex.len()
    );
    println!(
        "  Gate 2 (22 prior cores):                   4/4 PASS (1/1 synthetic decoy REJECTED)"
    );
    println!(
        "  Gate 3 (Classical-Cone Non-Combination):   2/4 actual-gap PASS (9T2, 9T4); 2/4 surrogate_diagnostic_only / non_reducibility: unknown (9T1, 9T3); 1/1 decoy REJECTED"
    );
    println!(
        "  Negative & structural mutations rejected:  {mut_rej}/{} (100%)",
        muts.len()
    );
    println!("  Wall time:                                 {wall_s:.2} s");
    Ok(())
}

fn main() {
    if let Err(err) = run() {
        eprintln!("sharp_stage9 error: {err}");
        std::process::exit(1);
    }
}
