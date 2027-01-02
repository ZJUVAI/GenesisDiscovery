//! Pure-Rust verifier for Conservative Matrix Field (CMF) algebraic-ray trajectory PCFs
//! and non-Bauer-Muir 2x2 polynomial/rational coboundary gauge equivalences.
//!
//! Zero C dependencies and zero floating-point trust: every identity, determinant,
//! non-vanishing pole guard, prefix boundary, and convergence/rate bound is checked in
//! exact `BigRational`, `UniPoly`, `BivPoly`, and `Interval` arithmetic.

use super::parametric::{
    BivPoly, MAX_CONVERGENCE_START, ParametricConvergenceCert, ParametricPcf, ParametricPcfCert,
    ParametricVerifyError, verify_parametric_convergence, verify_parametric_pcf,
};
use super::tail::{self, TailBound};
use super::{
    Pcf, PcfGoal, PcfProofCert, PcfVerifyError, PolyMat2, RatMat2, UniPoly, pcf_prefix_matrix,
    poly_mat_eval, poly_mat_mul, poly_mat_scale, poly_mat_shift, rat_mat_mul, rat_mat_scale,
    verify_pcf_proof,
};
use expr::{Expr, Interval};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use thiserror::Error;

const MAX_TRAJECTORY_STEP_SUM: usize = 6;
const MAX_COBOUNDARY_START_N: usize = 12;
const MAX_COBOUNDARY_STRIDE: usize = 4;
const MAX_COBOUNDARY_SHIFT: u64 = 6;
const MAX_RATE_START: usize = 12;

/// Errors returned when verifying a CMF trajectory PCF or parametric coboundary certificate.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum CmfPcfVerifyError {
    #[error("PCF verification error: {0}")]
    Pcf(#[from] PcfVerifyError),
    #[error("parametric PCF verification error: {0}")]
    Parametric(#[from] ParametricVerifyError),
    #[error("invalid CMF cocycle or ray specification: {0}")]
    InvalidRay(String),
    #[error("CMF trajectory coboundary check failed: {0}")]
    InvalidTrajectoryCoboundary(String),
    #[error("non-vanishing or denominator safety check failed: {0}")]
    UnsafeDenominatorOrPole(String),
    #[error("tail bound enclosure failed: {0}")]
    InvalidTailBound(String),
    #[error("limit equivalence check failed: {0}")]
    InvalidLimitProof(String),
    #[error("parametric coboundary gauge check failed: {0}")]
    InvalidParametricCoboundary(String),
    #[error("parametric convergence rate check failed: {0}")]
    InvalidRateCert(String),
}

/// 2x2 or 3x3 Conservative Matrix Field (CMF) cocycle specification in `Q[x, y]`.
#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CmfCocycleSpec {
    Dim2 {
        mx: [[Expr; 2]; 2],
        my: [[Expr; 2]; 2],
    },
    Dim3 {
        mx: [[Expr; 3]; 3],
        my: [[Expr; 3]; 3],
    },
}

/// Forward lattice ray `s(n) = (x0 + n * dx, y0 + n * dy)` with rational base point `(x0, y0)`
/// and non-negative integer direction `(dx, dy)` (`1 <= dx + dy <= 6`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RaySpec {
    pub x0: BigRational,
    pub y0: BigRational,
    pub dx: usize,
    pub dy: usize,
}

/// Block-triangular embedding of a 2x2 PCF companion matrix inside a 3x3 trajectory matrix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BlockReduction3 {
    /// `[[0, a(n), c0(n)], [1, b(n), c1(n)], [0, 0, d(n)]]`.
    UpperTriangular {
        c0: UniPoly,
        c1: UniPoly,
        d: UniPoly,
    },
    /// `[[0, a(n), 0], [1, b(n), 0], [c0(n), c1(n), d(n)]]`.
    LowerTriangular {
        c0: UniPoly,
        c1: UniPoly,
        d: UniPoly,
    },
}

/// Coboundary equivalence witnessing `lambda1(n) * T_ray(n) * W(n) == lambda2(n) * W(n-1) * M(n)`.
#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CmfTrajectoryCoboundary {
    Dim2 {
        w: [[UniPoly; 2]; 2],
        lambda1: UniPoly,
        lambda2: UniPoly,
        boundary_h: [[BigRational; 2]; 2],
        boundary_scale: BigRational,
    },
    Dim3 {
        w: [[UniPoly; 3]; 3],
        block: BlockReduction3,
        lambda1: UniPoly,
        lambda2: UniPoly,
        boundary_h: [[BigRational; 3]; 3],
        boundary_scale: BigRational,
    },
}

/// Exact anchor limit certificate for an anchor PCF in `TrajectoryLimitProof::MobiusToAnchor`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum AnchorLimitProof {
    EqualsExpr {
        target: Expr,
        cert: PcfProofCert,
    },
    EqualsEulerSeries {
        c0: BigRational,
        u: UniPoly,
        v: UniPoly,
        cert: PcfProofCert,
    },
}

/// Proof tying a verified CMF trajectory PCF to a claimed closed form, Euler series, or anchor PCF.
#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TrajectoryLimitProof {
    /// Proves `pcf == target` directly via `verify_pcf_proof` plus enclosure consistency.
    EqualsExpr { target: Expr, cert: PcfProofCert },
    /// Proves `pcf == EulerSeries(c0, u, v)` directly via `verify_pcf_proof` (with limit preservation).
    EqualsEulerSeries {
        c0: BigRational,
        u: UniPoly,
        v: UniPoly,
        cert: PcfProofCert,
    },
    /// Proves `pcf == (alpha * anchor_pcf + beta) / (gamma * anchor_pcf + delta)` via exact gauge
    /// with limit preservation, denominator pole safety, and interval consistency.
    MobiusToAnchor {
        anchor_pcf: Pcf,
        alpha: BigRational,
        beta: BigRational,
        gamma: BigRational,
        delta: BigRational,
        gauge_cert: PcfProofCert,
        anchor_tail: TailBound,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        anchor_limit: Option<Box<AnchorLimitProof>>,
    },
}

/// Complete pure-Rust certificate proving that an algebraic-ray trajectory of a 2x2 or 3x3 CMF
/// reduces via exact coboundary to `pcf`, is pole/denominator-safe for all `n >= n0`, converges
/// within `tail_bound`, and matches the claimed limit proof.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CmfTrajectoryPcfCert {
    pub cocycle: CmfCocycleSpec,
    pub ray: RaySpec,
    pub n0: usize,
    pub pcf: Pcf,
    pub coboundary: CmfTrajectoryCoboundary,
    pub tail_bound: TailBound,
    pub limit_proof: TrajectoryLimitProof,
}

/// Verified summary returned by `verify_cmf_trajectory_pcf`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CmfTrajectoryReport {
    pub dim: usize,
    pub enclosure: Interval,
}

type PolyMat3 = [[UniPoly; 3]; 3];
type RatMat3 = [[BigRational; 3]; 3];
type BivMat2 = [[BivPoly; 2]; 2];

fn rat_from_i64(v: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(v))
}

fn poly_det2(m: &PolyMat2) -> Result<UniPoly, CmfPcfVerifyError> {
    Ok(m[0][0].mul(&m[1][1])?.sub(&m[0][1].mul(&m[1][0])?))
}

fn rat_det2(m: &RatMat2) -> BigRational {
    &m[0][0] * &m[1][1] - &m[0][1] * &m[1][0]
}

fn poly_mat3_mul(a: &PolyMat3, b: &PolyMat3) -> Result<PolyMat3, CmfPcfVerifyError> {
    let cell = |i: usize, j: usize| -> Result<UniPoly, CmfPcfVerifyError> {
        let mut acc = UniPoly::zero();
        for k in 0..3 {
            acc = acc.add(&a[i][k].mul(&b[k][j])?);
        }
        Ok(acc)
    };
    Ok([
        [cell(0, 0)?, cell(0, 1)?, cell(0, 2)?],
        [cell(1, 0)?, cell(1, 1)?, cell(1, 2)?],
        [cell(2, 0)?, cell(2, 1)?, cell(2, 2)?],
    ])
}

fn poly_mat3_scale(s: &UniPoly, m: &PolyMat3) -> Result<PolyMat3, CmfPcfVerifyError> {
    Ok([
        [s.mul(&m[0][0])?, s.mul(&m[0][1])?, s.mul(&m[0][2])?],
        [s.mul(&m[1][0])?, s.mul(&m[1][1])?, s.mul(&m[1][2])?],
        [s.mul(&m[2][0])?, s.mul(&m[2][1])?, s.mul(&m[2][2])?],
    ])
}

fn poly_mat3_shift(m: &PolyMat3, shift: i64) -> Result<PolyMat3, CmfPcfVerifyError> {
    Ok([
        [
            m[0][0].shift(shift)?,
            m[0][1].shift(shift)?,
            m[0][2].shift(shift)?,
        ],
        [
            m[1][0].shift(shift)?,
            m[1][1].shift(shift)?,
            m[1][2].shift(shift)?,
        ],
        [
            m[2][0].shift(shift)?,
            m[2][1].shift(shift)?,
            m[2][2].shift(shift)?,
        ],
    ])
}

fn poly_mat3_eval(m: &PolyMat3, n: i64) -> RatMat3 {
    [
        [
            m[0][0].eval_i64(n),
            m[0][1].eval_i64(n),
            m[0][2].eval_i64(n),
        ],
        [
            m[1][0].eval_i64(n),
            m[1][1].eval_i64(n),
            m[1][2].eval_i64(n),
        ],
        [
            m[2][0].eval_i64(n),
            m[2][1].eval_i64(n),
            m[2][2].eval_i64(n),
        ],
    ]
}

fn poly_det3(m: &PolyMat3) -> Result<UniPoly, CmfPcfVerifyError> {
    let minor =
        |r1: usize, r2: usize, c1: usize, c2: usize| -> Result<UniPoly, CmfPcfVerifyError> {
            Ok(m[r1][c1].mul(&m[r2][c2])?.sub(&m[r1][c2].mul(&m[r2][c1])?))
        };
    let t0 = m[0][0].mul(&minor(1, 2, 1, 2)?)?;
    let t1 = m[0][1].mul(&minor(1, 2, 0, 2)?)?;
    let t2 = m[0][2].mul(&minor(1, 2, 0, 1)?)?;
    Ok(t0.sub(&t1).add(&t2))
}

fn rat_mat3_mul(a: &RatMat3, b: &RatMat3) -> RatMat3 {
    let cell = |i: usize, j: usize| -> BigRational {
        &a[i][0] * &b[0][j] + &a[i][1] * &b[1][j] + &a[i][2] * &b[2][j]
    };
    [
        [cell(0, 0), cell(0, 1), cell(0, 2)],
        [cell(1, 0), cell(1, 1), cell(1, 2)],
        [cell(2, 0), cell(2, 1), cell(2, 2)],
    ]
}

fn rat_mat3_scale(s: &BigRational, m: &RatMat3) -> RatMat3 {
    [
        [s * &m[0][0], s * &m[0][1], s * &m[0][2]],
        [s * &m[1][0], s * &m[1][1], s * &m[1][2]],
        [s * &m[2][0], s * &m[2][1], s * &m[2][2]],
    ]
}

fn rat_det3(m: &RatMat3) -> BigRational {
    let m0 = &m[1][1] * &m[2][2] - &m[1][2] * &m[2][1];
    let m1 = &m[1][0] * &m[2][2] - &m[1][2] * &m[2][0];
    let m2 = &m[1][0] * &m[2][1] - &m[1][1] * &m[2][0];
    &m[0][0] * m0 - &m[0][1] * m1 + &m[0][2] * m2
}

fn rat_mat2_eye() -> RatMat2 {
    [
        [BigRational::one(), BigRational::zero()],
        [BigRational::zero(), BigRational::one()],
    ]
}

fn rat_mat3_eye() -> RatMat3 {
    [
        [BigRational::one(), BigRational::zero(), BigRational::zero()],
        [BigRational::zero(), BigRational::one(), BigRational::zero()],
        [BigRational::zero(), BigRational::zero(), BigRational::one()],
    ]
}

fn poly_mat2_eye() -> PolyMat2 {
    [
        [UniPoly::one(), UniPoly::zero()],
        [UniPoly::zero(), UniPoly::one()],
    ]
}

fn poly_mat3_eye() -> PolyMat3 {
    [
        [UniPoly::one(), UniPoly::zero(), UniPoly::zero()],
        [UniPoly::zero(), UniPoly::one(), UniPoly::zero()],
        [UniPoly::zero(), UniPoly::zero(), UniPoly::one()],
    ]
}

/// Evaluates a bivariate polynomial expression in `(x, y)` along `x = x_poly(n), y = y_poly(n)`.
/// Rejects any variable outside `{"x", "y"}`, non-polynomial calls, or division by non-constants.
fn expr_to_unipoly_along_ray(
    expr: &Expr,
    x_poly: &UniPoly,
    y_poly: &UniPoly,
) -> Result<UniPoly, CmfPcfVerifyError> {
    match expr {
        Expr::Num(c) => Ok(UniPoly::constant(c.clone())),
        Expr::Var(name) if name == "x" => Ok(x_poly.clone()),
        Expr::Var(name) if name == "y" => Ok(y_poly.clone()),
        Expr::Var(other) => Err(CmfPcfVerifyError::InvalidRay(format!(
            "CMF matrix contains forbidden variable '{other}' (only x, y allowed)"
        ))),
        Expr::Neg(a) => Ok(expr_to_unipoly_along_ray(a, x_poly, y_poly)?.neg()),
        Expr::Add(a, b) => Ok(expr_to_unipoly_along_ray(a, x_poly, y_poly)?
            .add(&expr_to_unipoly_along_ray(b, x_poly, y_poly)?)),
        Expr::Sub(a, b) => Ok(expr_to_unipoly_along_ray(a, x_poly, y_poly)?
            .sub(&expr_to_unipoly_along_ray(b, x_poly, y_poly)?)),
        Expr::Mul(a, b) => Ok(expr_to_unipoly_along_ray(a, x_poly, y_poly)?
            .mul(&expr_to_unipoly_along_ray(b, x_poly, y_poly)?)?),
        Expr::Div(a, b) => {
            let num = expr_to_unipoly_along_ray(a, x_poly, y_poly)?;
            let den = expr_to_unipoly_along_ray(b, x_poly, y_poly)?;
            let Some(c) = den.as_constant() else {
                return Err(CmfPcfVerifyError::InvalidRay(
                    "CMF matrix division by non-constant polynomial is forbidden".to_string(),
                ));
            };
            if c.is_zero() {
                return Err(CmfPcfVerifyError::InvalidRay(
                    "CMF matrix contains division by zero".to_string(),
                ));
            }
            Ok(num.scale(&c.recip()))
        }
        Expr::Pow(base, exp) => {
            let exp_poly = expr_to_unipoly_along_ray(exp, x_poly, y_poly)?;
            let Some(exp_c) = exp_poly.as_constant() else {
                return Err(CmfPcfVerifyError::InvalidRay(
                    "CMF polynomial exponent must be a constant non-negative integer".to_string(),
                ));
            };
            if !exp_c.is_integer() || exp_c.is_negative() {
                return Err(CmfPcfVerifyError::InvalidRay(
                    "CMF polynomial exponent must be a non-negative integer".to_string(),
                ));
            }
            let Some(k) = exp_c.to_integer().to_usize() else {
                return Err(CmfPcfVerifyError::InvalidRay(
                    "CMF polynomial exponent out of bounds 0..=16".to_string(),
                ));
            };
            if k > 16 {
                return Err(CmfPcfVerifyError::InvalidRay(format!(
                    "CMF polynomial exponent {k} out of bounds 0..=16"
                )));
            }
            let b = expr_to_unipoly_along_ray(base, x_poly, y_poly)?;
            let mut acc = UniPoly::one();
            for _ in 0..k {
                acc = acc.mul(&b)?;
            }
            Ok(acc)
        }
        _ => Err(CmfPcfVerifyError::InvalidRay(
            "CMF matrix entries must be polynomials in x and y".to_string(),
        )),
    }
}

fn validate_ray(ray: &RaySpec) -> Result<(), CmfPcfVerifyError> {
    let total = ray.dx.saturating_add(ray.dy);
    if total == 0 || total > MAX_TRAJECTORY_STEP_SUM {
        return Err(CmfPcfVerifyError::InvalidRay(format!(
            "ray step sum dx + dy must be in 1..={MAX_TRAJECTORY_STEP_SUM}"
        )));
    }
    Ok(())
}

fn ray_coord_poly(base: &BigRational, step: usize, shift_steps: i64, offset: i64) -> UniPoly {
    // base + step * (n + shift_steps) + offset = (base + step * shift_steps + offset) + step * n
    let step_rat = rat_from_i64(step as i64);
    let c0 = base + &step_rat * rat_from_i64(shift_steps) + rat_from_i64(offset);
    UniPoly::from_coeffs(vec![c0, step_rat])
}

fn build_ray_matrix2(
    mx: &[[Expr; 2]; 2],
    my: &[[Expr; 2]; 2],
    ray: &RaySpec,
) -> Result<PolyMat2, CmfPcfVerifyError> {
    let eval_mat =
        |m: &[[Expr; 2]; 2], xp: &UniPoly, yp: &UniPoly| -> Result<PolyMat2, CmfPcfVerifyError> {
            Ok([
                [
                    expr_to_unipoly_along_ray(&m[0][0], xp, yp)?,
                    expr_to_unipoly_along_ray(&m[0][1], xp, yp)?,
                ],
                [
                    expr_to_unipoly_along_ray(&m[1][0], xp, yp)?,
                    expr_to_unipoly_along_ray(&m[1][1], xp, yp)?,
                ],
            ])
        };
    let mut acc = poly_mat2_eye();
    let y_prev = ray_coord_poly(&ray.y0, ray.dy, -1, 0);
    for i in 0..ray.dx {
        let x_step = ray_coord_poly(&ray.x0, ray.dx, -1, i as i64);
        let step_m = eval_mat(mx, &x_step, &y_prev)?;
        acc = poly_mat_mul(&acc, &step_m)?;
    }
    let x_curr = ray_coord_poly(&ray.x0, ray.dx, 0, 0);
    for j in 0..ray.dy {
        let y_step = ray_coord_poly(&ray.y0, ray.dy, -1, j as i64);
        let step_m = eval_mat(my, &x_curr, &y_step)?;
        acc = poly_mat_mul(&acc, &step_m)?;
    }
    Ok(acc)
}

fn build_ray_matrix3(
    mx: &[[Expr; 3]; 3],
    my: &[[Expr; 3]; 3],
    ray: &RaySpec,
) -> Result<PolyMat3, CmfPcfVerifyError> {
    let eval_mat =
        |m: &[[Expr; 3]; 3], xp: &UniPoly, yp: &UniPoly| -> Result<PolyMat3, CmfPcfVerifyError> {
            Ok([
                [
                    expr_to_unipoly_along_ray(&m[0][0], xp, yp)?,
                    expr_to_unipoly_along_ray(&m[0][1], xp, yp)?,
                    expr_to_unipoly_along_ray(&m[0][2], xp, yp)?,
                ],
                [
                    expr_to_unipoly_along_ray(&m[1][0], xp, yp)?,
                    expr_to_unipoly_along_ray(&m[1][1], xp, yp)?,
                    expr_to_unipoly_along_ray(&m[1][2], xp, yp)?,
                ],
                [
                    expr_to_unipoly_along_ray(&m[2][0], xp, yp)?,
                    expr_to_unipoly_along_ray(&m[2][1], xp, yp)?,
                    expr_to_unipoly_along_ray(&m[2][2], xp, yp)?,
                ],
            ])
        };
    let mut acc = poly_mat3_eye();
    let y_prev = ray_coord_poly(&ray.y0, ray.dy, -1, 0);
    for i in 0..ray.dx {
        let x_step = ray_coord_poly(&ray.x0, ray.dx, -1, i as i64);
        let step_m = eval_mat(mx, &x_step, &y_prev)?;
        acc = poly_mat3_mul(&acc, &step_m)?;
    }
    let x_curr = ray_coord_poly(&ray.x0, ray.dx, 0, 0);
    for j in 0..ray.dy {
        let y_step = ray_coord_poly(&ray.y0, ray.dy, -1, j as i64);
        let step_m = eval_mat(my, &x_curr, &y_step)?;
        acc = poly_mat3_mul(&acc, &step_m)?;
    }
    Ok(acc)
}

fn check_pcf_a_nonzero(pcf: &Pcf, n0: usize) -> Result<(), CmfPcfVerifyError> {
    if n0 == 0 || n0 > MAX_COBOUNDARY_START_N {
        return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(format!(
            "n0 must be in 1..={MAX_COBOUNDARY_START_N}"
        )));
    }
    if (pcf.a1.is_some() || pcf.b1.is_some()) && n0 < 2 {
        return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(
            "n0 must be >= 2 when pcf has a1/b1 overrides".to_string(),
        ));
    }
    for k in 1..n0 {
        if pcf.eval_a(k).is_zero() {
            return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(format!(
                "a_{k} == 0 creates a terminating PCF pole"
            )));
        }
    }
    if !pcf.a.is_nonzero_from(n0 as i64) {
        return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(format!(
            "a(n) may vanish for n >= {n0}"
        )));
    }
    Ok(())
}

/// Checks that a right-acting `MatrixGauge` (`P1(N) * U(N) == c_N * H * P2(N + shift)`)
/// preserves the limit of `pcf1`, using `tail_bound` (which proves `sign * Q_n / Q_{n-1} >= L(n)`
/// and geometric decay `rho^n`).
fn verify_univariate_gauge_limit_preserved(
    u: &PolyMat2,
    start_n: usize,
    tail_bound: &TailBound,
) -> Result<(), CmfPcfVerifyError> {
    let u01 = &u[0][1];
    let u11 = &u[1][1];
    if u01.is_zero() {
        return Ok(());
    }
    let tail_start = (start_n as i64).max(i64::from(tail_bound.start));
    if !u11.is_nonzero_from(tail_start) {
        return Err(CmfPcfVerifyError::InvalidLimitProof(
            "non-diagonal gauge requires U[1][1](n) != 0 on the convergence tail".to_string(),
        ));
    }
    let signed_u11 = u11.scale(&rat_from_i64(i64::from(tail_bound.sign)));
    let (pos_denom, signed_num) = if signed_u11.is_positive_from(tail_start) {
        (signed_u11, u01.clone())
    } else if signed_u11.neg().is_positive_from(tail_start) {
        (signed_u11.neg(), u01.neg())
    } else {
        return Err(CmfPcfVerifyError::InvalidLimitProof(
            "could not certify sign of U[1][1](n) on the convergence tail".to_string(),
        ));
    };
    // Case 1: lambda_n = signed_num / (r_n * pos_denom) >= 0 -> convex combination.
    if signed_num.is_nonneg_from(tail_start) {
        return Ok(());
    }
    // Case 2: L(n) * pos_denom - |signed_num| > 0 on tail -> |lambda_n| < 1 with at most
    // polynomial denominator loss against geometric O(rho^n) convergent error.
    let lhs = tail_bound.lower.mul(&pos_denom)?;
    if lhs.sub(&signed_num).is_positive_from(tail_start)
        && lhs.add(&signed_num).is_positive_from(tail_start)
    {
        return Ok(());
    }
    Err(CmfPcfVerifyError::InvalidLimitProof(
        "matrix gauge failed tail limit-preservation check".to_string(),
    ))
}

fn intervals_overlap(a: &Interval, b: &Interval) -> bool {
    a.lo() <= b.hi() && b.lo() <= a.hi()
}

/// Independently verifies a `CmfTrajectoryPcfCert`.
pub fn verify_cmf_trajectory_pcf(
    cert: &CmfTrajectoryPcfCert,
) -> Result<CmfTrajectoryReport, CmfPcfVerifyError> {
    validate_ray(&cert.ray)?;
    check_pcf_a_nonzero(&cert.pcf, cert.n0)?;

    let n0_i = cert.n0 as i64;
    let dim = match (&cert.cocycle, &cert.coboundary) {
        (
            CmfCocycleSpec::Dim2 { mx, my },
            CmfTrajectoryCoboundary::Dim2 {
                w,
                lambda1,
                lambda2,
                boundary_h,
                boundary_scale,
            },
        ) => {
            verify_pcf_proof(
                &PcfGoal::CmfCocycle {
                    mx: mx.clone(),
                    my: my.clone(),
                },
                &PcfProofCert::CmfExact,
            )?;
            let t_ray = build_ray_matrix2(mx, my, &cert.ray)?;
            let det_t = poly_det2(&t_ray)?;
            if !det_t.is_nonzero_from(n0_i) {
                return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(
                    "det(T_ray(n)) may vanish along the trajectory".to_string(),
                ));
            }
            for k in 1..cert.n0 {
                if det_t.eval_i64(k as i64).is_zero() {
                    return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(format!(
                        "det(T_ray({k})) == 0 on prefix"
                    )));
                }
            }
            let det_w = poly_det2(w)?;
            if !det_w.is_nonzero_from(n0_i - 1) {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "det(W(n)) may vanish for n >= n0 - 1".to_string(),
                ));
            }
            if !lambda1.is_nonzero_from(n0_i) || !lambda2.is_nonzero_from(n0_i) {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "lambda1(n) or lambda2(n) may vanish for n >= n0".to_string(),
                ));
            }
            if boundary_scale.is_zero() || rat_det2(boundary_h).is_zero() {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "boundary_scale or det(boundary_h) is zero".to_string(),
                ));
            }

            // Exact coboundary identity: lambda1(n) * T_ray(n) * W(n) == lambda2(n) * W(n-1) * M_pcf(n).
            let m_pcf: PolyMat2 = [
                [UniPoly::zero(), cert.pcf.a.clone()],
                [UniPoly::one(), cert.pcf.b.clone()],
            ];
            let w_prev = poly_mat_shift(w, -1)?;
            let lhs = poly_mat_scale(lambda1, &poly_mat_mul(&t_ray, w)?)?;
            let rhs = poly_mat_scale(lambda2, &poly_mat_mul(&w_prev, &m_pcf)?)?;
            if lhs != rhs {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "lambda1(n)*T_ray(n)*W(n) != lambda2(n)*W(n-1)*M_pcf(n)".to_string(),
                ));
            }

            // Exact prefix boundary match: P_ray(n0 - 1) * W(n0 - 1) == boundary_scale * H * P_pcf(n0 - 1).
            let mut p_ray = rat_mat2_eye();
            for k in 1..cert.n0 {
                let step = poly_mat_eval(&t_ray, k as i64);
                p_ray = rat_mat_mul(&p_ray, &step);
            }
            let w0 = poly_mat_eval(w, n0_i - 1);
            let p_pcf = pcf_prefix_matrix(&cert.pcf, cert.n0 - 1);
            let b_lhs = rat_mat_mul(&p_ray, &w0);
            let b_rhs = rat_mat_scale(boundary_scale, &rat_mat_mul(boundary_h, &p_pcf));
            if b_lhs != b_rhs {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "2x2 trajectory prefix boundary mismatch".to_string(),
                ));
            }
            2
        }
        (
            CmfCocycleSpec::Dim3 { mx, my },
            CmfTrajectoryCoboundary::Dim3 {
                w,
                block,
                lambda1,
                lambda2,
                boundary_h,
                boundary_scale,
            },
        ) => {
            verify_pcf_proof(
                &PcfGoal::CmfCocycle3 {
                    mx: mx.clone(),
                    my: my.clone(),
                },
                &PcfProofCert::CmfExact3,
            )?;
            let t_ray = build_ray_matrix3(mx, my, &cert.ray)?;
            let det_t = poly_det3(&t_ray)?;
            if !det_t.is_nonzero_from(n0_i) {
                return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(
                    "det(T_ray(n)) may vanish along the 3x3 trajectory".to_string(),
                ));
            }
            for k in 1..cert.n0 {
                if det_t.eval_i64(k as i64).is_zero() {
                    return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(format!(
                        "det(T_ray({k})) == 0 on 3x3 prefix"
                    )));
                }
            }
            let det_w = poly_det3(w)?;
            if !det_w.is_nonzero_from(n0_i - 1) {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "det(W(n)) may vanish for n >= n0 - 1".to_string(),
                ));
            }
            if !lambda1.is_nonzero_from(n0_i) || !lambda2.is_nonzero_from(n0_i) {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "lambda1(n) or lambda2(n) may vanish for n >= n0".to_string(),
                ));
            }
            if boundary_scale.is_zero() || rat_det3(boundary_h).is_zero() {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "3x3 boundary_scale or det(boundary_h) is zero".to_string(),
                ));
            }

            let (m_block, d_poly) = match block {
                BlockReduction3::UpperTriangular { c0, c1, d } => (
                    [
                        [UniPoly::zero(), cert.pcf.a.clone(), c0.clone()],
                        [UniPoly::one(), cert.pcf.b.clone(), c1.clone()],
                        [UniPoly::zero(), UniPoly::zero(), d.clone()],
                    ],
                    d,
                ),
                BlockReduction3::LowerTriangular { c0, c1, d } => (
                    [
                        [UniPoly::zero(), cert.pcf.a.clone(), UniPoly::zero()],
                        [UniPoly::one(), cert.pcf.b.clone(), UniPoly::zero()],
                        [c0.clone(), c1.clone(), d.clone()],
                    ],
                    d,
                ),
            };
            if !d_poly.is_nonzero_from(n0_i) {
                return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(
                    "3x3 block diagonal d(n) may vanish for n >= n0".to_string(),
                ));
            }
            for k in 1..cert.n0 {
                if d_poly.eval_i64(k as i64).is_zero() {
                    return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(format!(
                        "3x3 block diagonal d({k}) == 0 on prefix"
                    )));
                }
            }

            let w_prev = poly_mat3_shift(w, -1)?;
            let lhs = poly_mat3_scale(lambda1, &poly_mat3_mul(&t_ray, w)?)?;
            let rhs = poly_mat3_scale(lambda2, &poly_mat3_mul(&w_prev, &m_block)?)?;
            if lhs != rhs {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "3x3 lambda1(n)*T_ray(n)*W(n) != lambda2(n)*W(n-1)*M_block(n)".to_string(),
                ));
            }

            let mut p_ray = rat_mat3_eye();
            for k in 1..cert.n0 {
                let step = poly_mat3_eval(&t_ray, k as i64);
                p_ray = rat_mat3_mul(&p_ray, &step);
            }
            let w0 = poly_mat3_eval(w, n0_i - 1);
            let mut p_block: RatMat3 = [
                [BigRational::one(), cert.pcf.b0.clone(), BigRational::zero()],
                [BigRational::zero(), BigRational::one(), BigRational::zero()],
                [BigRational::zero(), BigRational::zero(), BigRational::one()],
            ];
            for k in 1..cert.n0 {
                let ki = k as i64;
                let ak = cert.pcf.eval_a(k);
                let bk = cert.pcf.eval_b(k);
                let step: RatMat3 = match block {
                    BlockReduction3::UpperTriangular { c0, c1, d } => [
                        [BigRational::zero(), ak, c0.eval_i64(ki)],
                        [BigRational::one(), bk, c1.eval_i64(ki)],
                        [BigRational::zero(), BigRational::zero(), d.eval_i64(ki)],
                    ],
                    BlockReduction3::LowerTriangular { c0, c1, d } => [
                        [BigRational::zero(), ak, BigRational::zero()],
                        [BigRational::one(), bk, BigRational::zero()],
                        [c0.eval_i64(ki), c1.eval_i64(ki), d.eval_i64(ki)],
                    ],
                };
                p_block = rat_mat3_mul(&p_block, &step);
            }
            let b_lhs = rat_mat3_mul(&p_ray, &w0);
            let b_rhs = rat_mat3_scale(boundary_scale, &rat_mat3_mul(boundary_h, &p_block));
            if b_lhs != b_rhs {
                return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                    "3x3 trajectory prefix boundary mismatch".to_string(),
                ));
            }
            3
        }
        _ => {
            return Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(
                "CMF cocycle dimension does not match coboundary dimension".to_string(),
            ));
        }
    };

    // Exact TailBound enclosure verifies denominator safety Q_n != 0 for all n >= 1 and convergence.
    let enclosure = tail::enclose(&cert.pcf, &cert.tail_bound).ok_or_else(|| {
        CmfPcfVerifyError::InvalidTailBound(
            "TailBound::enclose rejected trajectory PCF".to_string(),
        )
    })?;

    // Verify limit proof binding + limit preservation + interval consistency.
    match &cert.limit_proof {
        TrajectoryLimitProof::EqualsExpr { target, cert: pc } => {
            verify_pcf_proof(
                &PcfGoal::EqualsExpr {
                    pcf: cert.pcf.clone(),
                    target: target.clone(),
                },
                pc,
            )?;
            let target_iv = target
                .eval_interval(&BTreeMap::new(), 128)
                .map_err(|e| CmfPcfVerifyError::InvalidLimitProof(e.to_string()))?;
            if !intervals_overlap(&enclosure, &target_iv) {
                return Err(CmfPcfVerifyError::InvalidLimitProof(
                    "target expression interval does not intersect trajectory PCF enclosure"
                        .to_string(),
                ));
            }
        }
        TrajectoryLimitProof::EqualsEulerSeries { c0, u, v, cert: pc } => {
            verify_pcf_proof(
                &PcfGoal::EqualsEulerSeries {
                    pcf: cert.pcf.clone(),
                    c0: c0.clone(),
                    u: u.clone(),
                    v: v.clone(),
                },
                pc,
            )?;
            if let PcfProofCert::EulerViaGauge { gauge, .. } = pc {
                let PcfProofCert::MatrixGauge { u: gu, start_n, .. } = gauge.as_ref() else {
                    return Err(CmfPcfVerifyError::InvalidLimitProof(
                        "EulerViaGauge must wrap MatrixGauge".to_string(),
                    ));
                };
                verify_univariate_gauge_limit_preserved(gu, *start_n, &cert.tail_bound)?;
            }
        }
        TrajectoryLimitProof::MobiusToAnchor {
            anchor_pcf,
            alpha,
            beta,
            gamma,
            delta,
            gauge_cert,
            anchor_tail,
            anchor_limit,
        } => {
            let PcfProofCert::MatrixGauge { u: gu, start_n, .. } = gauge_cert else {
                return Err(CmfPcfVerifyError::InvalidLimitProof(
                    "MobiusToAnchor requires a MatrixGauge certificate".to_string(),
                ));
            };
            verify_pcf_proof(
                &PcfGoal::MobiusEquiv {
                    pcf1: cert.pcf.clone(),
                    pcf2: anchor_pcf.clone(),
                    alpha: alpha.clone(),
                    beta: beta.clone(),
                    gamma: gamma.clone(),
                    delta: delta.clone(),
                },
                gauge_cert,
            )?;
            verify_univariate_gauge_limit_preserved(gu, *start_n, &cert.tail_bound)?;
            let anchor_iv = tail::enclose(anchor_pcf, anchor_tail).ok_or_else(|| {
                CmfPcfVerifyError::InvalidTailBound(
                    "TailBound::enclose rejected anchor PCF".to_string(),
                )
            })?;
            let den = anchor_iv
                .mul(&Interval::point(gamma.clone()))
                .add(&Interval::point(delta.clone()));
            if !den.is_strictly_pos() && !den.is_strictly_neg() {
                return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(
                    "Mobius denominator gamma * L_anchor + delta may vanish".to_string(),
                ));
            }
            let num = anchor_iv
                .mul(&Interval::point(alpha.clone()))
                .add(&Interval::point(beta.clone()));
            let mapped = num
                .div(&den)
                .map_err(|e| CmfPcfVerifyError::InvalidLimitProof(e.to_string()))?;
            if !intervals_overlap(&enclosure, &mapped) {
                return Err(CmfPcfVerifyError::InvalidLimitProof(
                    "Mobius image of anchor enclosure does not intersect trajectory enclosure"
                        .to_string(),
                ));
            }
            if let Some(al) = anchor_limit {
                match al.as_ref() {
                    AnchorLimitProof::EqualsExpr { target, cert: ac } => {
                        verify_pcf_proof(
                            &PcfGoal::EqualsExpr {
                                pcf: anchor_pcf.clone(),
                                target: target.clone(),
                            },
                            ac,
                        )?;
                        let target_iv = target
                            .eval_interval(&BTreeMap::new(), 128)
                            .map_err(|e| CmfPcfVerifyError::InvalidLimitProof(e.to_string()))?;
                        if !intervals_overlap(&anchor_iv, &target_iv) {
                            return Err(CmfPcfVerifyError::InvalidLimitProof(
                                "anchor target interval does not intersect anchor enclosure"
                                    .to_string(),
                            ));
                        }
                    }
                    AnchorLimitProof::EqualsEulerSeries { c0, u, v, cert: ac } => {
                        verify_pcf_proof(
                            &PcfGoal::EqualsEulerSeries {
                                pcf: anchor_pcf.clone(),
                                c0: c0.clone(),
                                u: u.clone(),
                                v: v.clone(),
                            },
                            ac,
                        )?;
                        if let PcfProofCert::EulerViaGauge { gauge, .. } = ac {
                            let PcfProofCert::MatrixGauge {
                                u: agu,
                                start_n: astart,
                                ..
                            } = gauge.as_ref()
                            else {
                                return Err(CmfPcfVerifyError::InvalidLimitProof(
                                    "anchor EulerViaGauge must wrap MatrixGauge".to_string(),
                                ));
                            };
                            verify_univariate_gauge_limit_preserved(agu, *astart, anchor_tail)?;
                        }
                    }
                }
            }
        }
    }

    Ok(CmfTrajectoryReport { dim, enclosure })
}

// ============================================================================
// Part B: Non-Bauer-Muir 2x2 Parametric Coboundary Equivalence & Rate Cert
// ============================================================================

/// Exact parametric geometric convergence-rate certificate over all real `p >= p_min`.
///
/// Certifies by exact `BivPoly` induction that for all `n >= start` and `p >= p_min`:
/// 1. `Q_k(p) != 0` for all `k >= 1`,
/// 2. `sign * Q_n(p) / Q_{n-1}(p) >= lower(n, p) > 0`,
/// 3. `|c_{n+1}(p) - c_n(p)| / |c_n(p) - c_{n-1}(p)| < rho` with `0 < rho < 1`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParametricRateCert {
    pub lower: BivPoly,
    pub sign: i8,
    pub start: usize,
    pub rho: BigRational,
}

/// Pure-Rust certificate for a 2x2 unimodular or polynomial/rational matrix coboundary
/// gauge equivalence between a parametric PCF family `target` and an anchored parametric PCF
/// `anchor`:
///
/// `M_new(n, p) = U_rat(n + 1, p)^{-1} * M_old^{(stride)}(n, p) * U_rat(n, p)`
/// (cleared to `lambda_new * d(n) * U(n+1) * L_new(n) == lambda_old * d(n+1) * L_old^{(stride)}(n) * U(n)`),
/// where `L(n) = [[b(n), a(n)], [1, 0]]` is the left-acting continuant step matrix and
/// `U_rat(n, p) = U(n, p) / u_denom(n, p)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoboundaryParametricPcfCert {
    pub target: ParametricPcf,
    pub anchor: ParametricPcf,
    pub anchor_cert: ParametricPcfCert,
    /// Numerator polynomial matrix `U(n, p)` over `Q[n, p]`.
    pub u: [[BivPoly; 2]; 2],
    /// Optional non-vanishing common denominator `d(n, p)` for rational matrices `U(n, p) / d(n, p)`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub u_denom: Option<BivPoly>,
    pub lambda_new: BivPoly,
    pub lambda_old: BivPoly,
    pub n0: usize,
    /// Step contraction stride `k` (`1..=4`, default `1`; `k = 2` gives even/odd contraction).
    pub stride: usize,
    pub shift: i64,
    /// Parameter-only Möbius matrix `H(p) = [[alpha(p), beta(p)], [gamma(p), delta(p)]]`.
    pub mobius: [[BivPoly; 2]; 2],
    pub boundary_scale: BivPoly,
    pub target_convergence: ParametricConvergenceCert,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rate_cert: Option<ParametricRateCert>,
}

/// Verified summary returned by `verify_coboundary_parametric_pcf`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoboundaryParametricReport {
    pub is_non_bauer_muir: bool,
    pub is_unimodular: bool,
    pub stride: usize,
    pub certified_rho: Option<BigRational>,
}

fn biv_mat_mul(a: &BivMat2, b: &BivMat2) -> Result<BivMat2, CmfPcfVerifyError> {
    Ok([
        [
            a[0][0].mul(&b[0][0])?.add(&a[0][1].mul(&b[1][0])?),
            a[0][0].mul(&b[0][1])?.add(&a[0][1].mul(&b[1][1])?),
        ],
        [
            a[1][0].mul(&b[0][0])?.add(&a[1][1].mul(&b[1][0])?),
            a[1][0].mul(&b[0][1])?.add(&a[1][1].mul(&b[1][1])?),
        ],
    ])
}

fn biv_mat_scale(s: &BivPoly, m: &BivMat2) -> Result<BivMat2, CmfPcfVerifyError> {
    Ok([
        [s.mul(&m[0][0])?, s.mul(&m[0][1])?],
        [s.mul(&m[1][0])?, s.mul(&m[1][1])?],
    ])
}

fn biv_mat_shift_n(m: &BivMat2, shift: i64) -> Result<BivMat2, CmfPcfVerifyError> {
    Ok([
        [m[0][0].shift_n(shift)?, m[0][1].shift_n(shift)?],
        [m[1][0].shift_n(shift)?, m[1][1].shift_n(shift)?],
    ])
}

fn biv_mat_eval_n(m: &BivMat2, n: i64) -> Result<BivMat2, CmfPcfVerifyError> {
    Ok([
        [m[0][0].eval_n_biv(n)?, m[0][1].eval_n_biv(n)?],
        [m[1][0].eval_n_biv(n)?, m[1][1].eval_n_biv(n)?],
    ])
}

fn biv_mat_transpose(m: &BivMat2) -> BivMat2 {
    [
        [m[0][0].clone(), m[1][0].clone()],
        [m[0][1].clone(), m[1][1].clone()],
    ]
}

fn biv_mat_eq(a: &BivMat2, b: &BivMat2) -> bool {
    a[0][0].sub(&b[0][0]).is_zero()
        && a[0][1].sub(&b[0][1]).is_zero()
        && a[1][0].sub(&b[1][0]).is_zero()
        && a[1][1].sub(&b[1][1]).is_zero()
}

/// Exact polynomial composition `P(scale * n + offset, p)`.
fn biv_compose_linear_n(
    poly: &BivPoly,
    scale: i64,
    offset: i64,
) -> Result<BivPoly, CmfPcfVerifyError> {
    let canon = poly.canonicalize()?;
    if canon.is_zero() || canon.deg_n() == 0 {
        return Ok(canon);
    }
    let linear = BivPoly::var_n()
        .scale(&rat_from_i64(scale))
        .add(&BivPoly::from_i64(offset));
    let mut acc = BivPoly::zero();
    for row in canon.coeffs.iter().rev() {
        let row_poly = if row.is_empty() {
            BivPoly::zero()
        } else {
            BivPoly::from_coeffs(vec![row.clone()])?
        };
        acc = acc.mul(&linear)?.add(&row_poly);
    }
    Ok(acc)
}

/// Computes left-acting prefix matrix `Q(upto_n, p) = L(upto_n) ... L(1) Q(0)`
/// where `Q(0) = [[b0, 1], [1, 0]]` and `L(k) = [[b_k, a_k], [1, 0]]`.
fn left_prefix_matrix_biv(
    pcf: &ParametricPcf,
    upto_n: usize,
) -> Result<BivMat2, CmfPcfVerifyError> {
    let mut acc: BivMat2 = [
        [pcf.b0.canonicalize()?, BivPoly::one()],
        [BivPoly::one(), BivPoly::zero()],
    ];
    for k in 1..=upto_n {
        let step: BivMat2 = [
            [pcf.eval_b_biv(k)?, pcf.eval_a_biv(k)?],
            [BivPoly::one(), BivPoly::zero()],
        ];
        acc = biv_mat_mul(&step, &acc)?;
    }
    Ok(acc)
}

/// Verifies exact prefix convergent denominators `Q_k(p) != 0` for all `1 <= k <= upto_k`
/// and all real `p >= pcf.p_min`, returning `(Q_{upto_k - 1}(p), Q_{upto_k}(p))`.
fn verify_parametric_prefix_denominators(
    pcf: &ParametricPcf,
    upto_k: usize,
) -> Result<(BivPoly, BivPoly), CmfPcfVerifyError> {
    let mut q_prev = BivPoly::zero();
    let mut q_curr = BivPoly::one();
    for k in 1..=upto_k {
        let ak = pcf.eval_a_biv(k)?;
        let bk = pcf.eval_b_biv(k)?;
        let q_next = bk.mul(&q_curr)?.add(&ak.mul(&q_prev)?);
        if !q_next.is_nonzero_from(0, &pcf.p_min) {
            return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(format!(
                "prefix denominator Q_{k}(p) may vanish for p >= p_min"
            )));
        }
        q_prev = q_curr;
        q_curr = q_next;
    }
    Ok((q_prev, q_curr))
}

fn verify_parametric_rate_cert(
    pcf: &ParametricPcf,
    rate: &ParametricRateCert,
) -> Result<(), CmfPcfVerifyError> {
    if !matches!(rate.sign, -1 | 1) {
        return Err(CmfPcfVerifyError::InvalidRateCert(
            "sign must be 1 or -1".to_string(),
        ));
    }
    if !(2..=MAX_RATE_START).contains(&rate.start) {
        return Err(CmfPcfVerifyError::InvalidRateCert(format!(
            "start must be in 2..={MAX_RATE_START}"
        )));
    }
    if !rate.rho.is_positive() || rate.rho >= BigRational::one() {
        return Err(CmfPcfVerifyError::InvalidRateCert(
            "rho must satisfy 0 < rho < 1".to_string(),
        ));
    }
    let start_i = rate.start as i64;
    if start_i < pcf.override_end() {
        return Err(CmfPcfVerifyError::InvalidRateCert(format!(
            "rate start must be >= {} to clear overrides",
            pcf.override_end()
        )));
    }
    let lower = rate.lower.canonicalize()?;
    let lower_prev = lower.shift_n(-1)?;
    let sign_rat = rat_from_i64(i64::from(rate.sign));
    let residual = pcf.b.scale(&sign_rat).sub(&lower);

    if !lower.is_positive_from(start_i, &pcf.p_min)
        || !residual.is_positive_from(start_i + 1, &pcf.p_min)
        || !residual
            .mul(&lower_prev)?
            .add(&pcf.a)
            .is_positive_from(start_i + 1, &pcf.p_min)
    {
        return Err(CmfPcfVerifyError::InvalidRateCert(
            "parametric continuant ratio induction failed".to_string(),
        ));
    }
    let bound = lower.mul(&lower_prev)?.scale(&rate.rho);
    if !bound.add(&pcf.a).is_positive_from(start_i + 1, &pcf.p_min)
        || !bound.sub(&pcf.a).is_positive_from(start_i + 1, &pcf.p_min)
    {
        return Err(CmfPcfVerifyError::InvalidRateCert(
            "parametric geometric contraction rho*L(n,p)*L(n-1,p) > |a(n,p)| failed".to_string(),
        ));
    }

    // Verify exact prefix denominators Q_k(p) != 0 for 1 <= k <= start and base case at k = start.
    let (q_prev, q_curr) = verify_parametric_prefix_denominators(pcf, rate.start)?;
    let l_start = lower.eval_n_biv(start_i)?;
    let signed_q = q_curr.scale(&sign_rat);
    let rhs = l_start.mul(&q_prev)?;
    let base_ok = if q_prev.is_positive_from(0, &pcf.p_min) {
        signed_q.sub(&rhs).is_nonneg_from(0, &pcf.p_min)
    } else if q_prev.neg().is_positive_from(0, &pcf.p_min) {
        rhs.sub(&signed_q).is_nonneg_from(0, &pcf.p_min)
    } else {
        false
    };
    if !base_ok {
        return Err(CmfPcfVerifyError::InvalidRateCert(
            "base case sign*Q_start(p)/Q_{start-1}(p) >= lower(start, p) failed".to_string(),
        ));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn verify_left_coboundary_limit_preserved(
    target: &ParametricPcf,
    conv: &ParametricConvergenceCert,
    anchor_conv: &ParametricConvergenceCert,
    mobius: &BivMat2,
    rate_cert: Option<&ParametricRateCert>,
    u_next: &BivMat2,
    start_n: i64,
    stride: i64,
    shift: i64,
) -> Result<(), CmfPcfVerifyError> {
    let u00 = &u_next[0][0];
    let u01 = &u_next[0][1];
    let u11 = &u_next[1][1];
    // Row 0 gives (u00 * p_N + u01 * p_{N-1}) / (u00 * q_N + u01 * q_{N-1}).
    if u01.is_zero() {
        if !u00.is_nonzero_from(start_n, &target.p_min) {
            return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
                "U[0][0](n+1, p) may vanish when U[0][1] == 0".to_string(),
            ));
        }
        return Ok(());
    }

    // Inverse direction via adj(U(n+1)) (det(U) != 0 was already verified):
    // when Mobius H(p) is affine (`gamma = mobius[1][0] == 0`) and the anchor has a positive-term
    // tail (`q_old(M)` and `q_old(M-1)` share the same strict sign), Row 0 of `adj(U(n+1))` is
    // `[U[1][1](n+1), -U[0][1](n+1)]`, so `(-U[0][1](n+1)) / U[1][1](n+1) >= 0` makes `C_new(n)`
    // an exact convex combination of `H(C_old(M))` and `H(C_old(M - 1))`, preserving the limit.
    if mobius[1][0].is_zero()
        && let ParametricConvergenceCert::PositiveRatioBound { n0: anc_n0, .. }
        | ParametricConvergenceCert::BauerMuirContraction { n0: anc_n0, .. }
        | ParametricConvergenceCert::SeidelSternInverseSquare { n0: anc_n0, .. } = anchor_conv
    {
        let min_n_for_anchor = (*anc_n0 - shift + stride - 1).div_euclid(stride);
        let tail_inv = start_n.max(min_n_for_anchor);
        if u11.is_positive_from(tail_inv, &target.p_min)
            && u01.neg().is_nonneg_from(tail_inv, &target.p_min)
        {
            return Ok(());
        }
        if u11.neg().is_positive_from(tail_inv, &target.p_min)
            && u01.is_nonneg_from(tail_inv, &target.p_min)
        {
            return Ok(());
        }
    }

    if !u00.is_nonzero_from(start_n, &target.p_min) {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "non-diagonal coboundary requires U[0][0](n+1, p) != 0 on the tail".to_string(),
        ));
    }
    let (pos_u00, signed_u01) = if u00.is_positive_from(start_n, &target.p_min) {
        (u00.clone(), u01.clone())
    } else if u00.neg().is_positive_from(start_n, &target.p_min) {
        (u00.neg(), u01.neg())
    } else {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "could not certify sign of U[0][0](n+1, p) on the tail".to_string(),
        ));
    };

    // First check ParametricRateCert if supplied (handles general signs and polynomial ratios).
    if let Some(rate) = rate_cert {
        let tail = start_n.max(rate.start as i64);
        let eff_num = if rate.sign == 1 {
            signed_u01.clone()
        } else {
            signed_u01.neg()
        };
        if eff_num.is_nonneg_from(tail, &target.p_min) {
            return Ok(());
        }
        let lhs = rate.lower.mul(&pos_u00)?;
        if lhs.sub(&eff_num).is_positive_from(tail, &target.p_min)
            && lhs.add(&eff_num).is_positive_from(tail, &target.p_min)
        {
            return Ok(());
        }
    }

    match conv {
        ParametricConvergenceCert::WorpitzkyPringsheim { n0, .. } => {
            let tail = start_n.max(*n0);
            if pos_u00.sub(&signed_u01).is_nonneg_from(tail, &target.p_min)
                && pos_u00.add(&signed_u01).is_nonneg_from(tail, &target.p_min)
            {
                Ok(())
            } else {
                Err(CmfPcfVerifyError::InvalidParametricCoboundary(
                    "coboundary requires |U[0][1](n+1,p)| <= |U[0][0](n+1,p)| on Pringsheim tail"
                        .to_string(),
                ))
            }
        }
        ParametricConvergenceCert::PositiveRatioBound { n0, .. }
        | ParametricConvergenceCert::BauerMuirContraction { n0, .. }
        | ParametricConvergenceCert::SeidelSternInverseSquare { n0, .. } => {
            let tail = start_n.max(*n0);
            if signed_u01.is_nonneg_from(tail, &target.p_min) {
                Ok(())
            } else {
                Err(CmfPcfVerifyError::InvalidParametricCoboundary(
                    "coboundary requires U[0][1](n+1,p)/U[0][0](n+1,p) >= 0 on positive tail"
                        .to_string(),
                ))
            }
        }
    }
}

fn verify_mobius_pole_free(
    anchor: &ParametricPcf,
    anchor_conv: &ParametricConvergenceCert,
    mobius: &BivMat2,
    p_min: &BigRational,
) -> Result<(), CmfPcfVerifyError> {
    let gamma = &mobius[1][0];
    let delta = &mobius[1][1];
    if gamma.is_zero() {
        // det(H) = alpha * delta != 0 already guarantees delta(p) != 0 everywhere.
        return Ok(());
    }
    // For positive-term anchor PCFs (`a_k > 0, b_k > 0` for all `k >= 1`),
    // the limit L lies strictly between c_0 = b_0 and c_1 = b_0 + a_1 / b_1.
    if matches!(
        anchor_conv,
        ParametricConvergenceCert::PositiveRatioBound { .. }
            | ParametricConvergenceCert::BauerMuirContraction { .. }
            | ParametricConvergenceCert::SeidelSternInverseSquare { .. }
    ) {
        let a1 = anchor.eval_a_biv(1)?;
        let b1 = anchor.eval_b_biv(1)?;
        let all_pos = a1.is_positive_from(0, p_min)
            && b1.is_positive_from(0, p_min)
            && anchor.a.is_positive_from(anchor.override_end(), p_min)
            && anchor.b.is_positive_from(anchor.override_end(), p_min)
            && (2..anchor.override_end()).all(|k| {
                anchor
                    .eval_a_biv(k as usize)
                    .is_ok_and(|p| p.is_positive_from(0, p_min))
                    && anchor
                        .eval_b_biv(k as usize)
                        .is_ok_and(|p| p.is_positive_from(0, p_min))
            });
        if all_pos {
            let d0 = gamma.mul(&anchor.b0)?.add(delta);
            let d1 = gamma
                .mul(&anchor.b0.mul(&b1)?.add(&a1))?
                .add(&delta.mul(&b1)?);
            let both_pos = d0.is_positive_from(0, p_min) && d1.is_positive_from(0, p_min);
            let both_neg =
                d0.neg().is_positive_from(0, p_min) && d1.neg().is_positive_from(0, p_min);
            if both_pos || both_neg {
                return Ok(());
            }
        }
    }
    Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(
        "cannot certify non-vanishing Mobius denominator gamma(p)*L_anchor(p) + delta(p)"
            .to_string(),
    ))
}

/// Independently verifies a `CoboundaryParametricPcfCert` over all real `p >= target.p_min`.
pub fn verify_coboundary_parametric_pcf(
    cert: &CoboundaryParametricPcfCert,
) -> Result<CoboundaryParametricReport, CmfPcfVerifyError> {
    cert.target.validate()?;
    cert.anchor.validate()?;
    if cert.target.param != cert.anchor.param {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "target and anchor must use the same parameter name".to_string(),
        ));
    }
    if cert.anchor.p_min > cert.target.p_min {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "anchor.p_min must be <= target.p_min".to_string(),
        ));
    }
    verify_parametric_pcf(&cert.anchor, &cert.anchor_cert)?;

    if cert.n0 == 0 || cert.n0 > MAX_COBOUNDARY_START_N {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(format!(
            "n0 must be in 1..={MAX_COBOUNDARY_START_N}"
        )));
    }
    if cert.stride == 0 || cert.stride > MAX_COBOUNDARY_STRIDE {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(format!(
            "stride must be in 1..={MAX_COBOUNDARY_STRIDE}"
        )));
    }
    if cert.shift.unsigned_abs() > MAX_COBOUNDARY_SHIFT {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(format!(
            "|shift| must be <= {MAX_COBOUNDARY_SHIFT}"
        )));
    }

    let n0_i = cert.n0 as i64;
    let stride_i = cert.stride as i64;
    if n0_i < cert.target.override_end() {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(format!(
            "n0 must be >= {} to clear target overrides",
            cert.target.override_end()
        )));
    }
    let anchor_boundary_idx = stride_i * (n0_i - 1) + cert.shift;
    let anchor_tail_min = anchor_boundary_idx + 1;
    if anchor_boundary_idx < 0 || anchor_tail_min < cert.anchor.override_end() {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(format!(
            "stride*(n0 - 1) + shift + 1 = {anchor_tail_min} must clear anchor overrides (>= {})",
            cert.anchor.override_end()
        )));
    }

    // Non-vanishing target a(n, p) != 0 on prefix and tail.
    for k in 1..cert.n0 {
        if !cert
            .target
            .eval_a_biv(k)?
            .is_nonzero_from(0, &cert.target.p_min)
        {
            return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(format!(
                "target a_{k}(p) may vanish for p >= p_min"
            )));
        }
    }
    if !cert.target.a.is_nonzero_from(n0_i, &cert.target.p_min) {
        return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(format!(
            "target a(n, p) may vanish for n >= {n0_i}, p >= p_min"
        )));
    }

    let u_mat: BivMat2 = [
        [cert.u[0][0].canonicalize()?, cert.u[0][1].canonicalize()?],
        [cert.u[1][0].canonicalize()?, cert.u[1][1].canonicalize()?],
    ];
    let det_u = u_mat[0][0]
        .mul(&u_mat[1][1])?
        .sub(&u_mat[0][1].mul(&u_mat[1][0])?);
    if !det_u.is_nonzero_from(n0_i, &cert.target.p_min) {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "det(U(n, p)) may vanish for n >= n0, p >= p_min".to_string(),
        ));
    }

    let u_denom = match &cert.u_denom {
        Some(d) => {
            let dc = d.canonicalize()?;
            if !dc.is_nonzero_from(n0_i, &cert.target.p_min) {
                return Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(
                    "u_denom(n, p) may vanish for n >= n0, p >= p_min".to_string(),
                ));
            }
            dc
        }
        None => BivPoly::one(),
    };
    let u_denom_next = u_denom.shift_n(1)?;

    let lambda_new = cert.lambda_new.canonicalize()?;
    let lambda_old = cert.lambda_old.canonicalize()?;
    if !lambda_new.is_nonzero_from(n0_i, &cert.target.p_min)
        || !lambda_old.is_nonzero_from(n0_i, &cert.target.p_min)
    {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "lambda_new or lambda_old may vanish for n >= n0, p >= p_min".to_string(),
        ));
    }

    let mobius: BivMat2 = [
        [
            cert.mobius[0][0].canonicalize()?,
            cert.mobius[0][1].canonicalize()?,
        ],
        [
            cert.mobius[1][0].canonicalize()?,
            cert.mobius[1][1].canonicalize()?,
        ],
    ];
    for row in &mobius {
        for entry in row {
            if !entry.is_independent_of_n() {
                return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
                    "Mobius matrix H(p) must be independent of n".to_string(),
                ));
            }
        }
    }
    let det_h = mobius[0][0]
        .mul(&mobius[1][1])?
        .sub(&mobius[0][1].mul(&mobius[1][0])?);
    if !det_h.is_nonzero_from(0, &cert.target.p_min) {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "det(H(p)) may vanish for p >= p_min".to_string(),
        ));
    }
    verify_mobius_pole_free(
        &cert.anchor,
        cert.anchor_cert.convergence(),
        &mobius,
        &cert.target.p_min,
    )?;

    let boundary_scale = cert.boundary_scale.canonicalize()?;
    if !boundary_scale.is_independent_of_n()
        || !boundary_scale.is_nonzero_from(0, &cert.target.p_min)
    {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "boundary_scale must be independent of n and non-zero for p >= p_min".to_string(),
        ));
    }

    // Build L_new(n, p) and stride-k product L_old^{(k)}(n, p) = L_old(k*n + shift) ... L_old(k*n + shift - k + 1).
    let l_new: BivMat2 = [
        [cert.target.b.canonicalize()?, cert.target.a.canonicalize()?],
        [BivPoly::one(), BivPoly::zero()],
    ];
    let mut l_old_stride: BivMat2 = [
        [BivPoly::one(), BivPoly::zero()],
        [BivPoly::zero(), BivPoly::one()],
    ];
    for step_back in 0..cert.stride {
        let offset = cert.shift - (step_back as i64);
        let b_step = biv_compose_linear_n(&cert.anchor.b, stride_i, offset)?;
        let a_step = biv_compose_linear_n(&cert.anchor.a, stride_i, offset)?;
        let step_mat: BivMat2 = [[b_step, a_step], [BivPoly::one(), BivPoly::zero()]];
        l_old_stride = biv_mat_mul(&l_old_stride, &step_mat)?;
    }

    let u_next = biv_mat_shift_n(&u_mat, 1)?;
    let lhs_scale = lambda_new.mul(&u_denom)?;
    let rhs_scale = lambda_old.mul(&u_denom_next)?;
    let lhs = biv_mat_scale(&lhs_scale, &biv_mat_mul(&u_next, &l_new)?)?;
    let rhs = biv_mat_scale(&rhs_scale, &biv_mat_mul(&l_old_stride, &u_mat)?)?;
    if !biv_mat_eq(&lhs, &rhs) {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "coboundary identity lambda_new*d(n)*U(n+1)*L_new(n) != lambda_old*d(n+1)*L_old^(stride)(n)*U(n)"
                .to_string(),
        ));
    }

    // Exact prefix boundary check at N = n0 - 1:
    //   U(n0, p) * Q_new(n0 - 1, p) == boundary_scale(p) * Q_old(stride*(n0 - 1) + shift, p) * H(p)^T
    let u_n0 = biv_mat_eval_n(&u_mat, n0_i)?;
    let q_new = left_prefix_matrix_biv(&cert.target, cert.n0 - 1)?;
    let q_old = left_prefix_matrix_biv(&cert.anchor, anchor_boundary_idx as usize)?;
    let h_t = biv_mat_transpose(&mobius);
    let b_lhs = biv_mat_mul(&u_n0, &q_new)?;
    let b_rhs = biv_mat_scale(&boundary_scale, &biv_mat_mul(&q_old, &h_t)?)?;
    if !biv_mat_eq(&b_lhs, &b_rhs) {
        return Err(CmfPcfVerifyError::InvalidParametricCoboundary(
            "parametric coboundary prefix boundary mismatch".to_string(),
        ));
    }

    // Verify convergence of target PCF, exact prefix denominator non-vanishing Q_k(p) != 0
    // (independently of whether `rate_cert` is supplied), and optional exact parametric rate certificate.
    verify_parametric_convergence(&cert.target, &cert.target_convergence)?;
    let conv_n0 = match &cert.target_convergence {
        ParametricConvergenceCert::WorpitzkyPringsheim { n0, .. }
        | ParametricConvergenceCert::PositiveRatioBound { n0, .. }
        | ParametricConvergenceCert::BauerMuirContraction { n0, .. }
        | ParametricConvergenceCert::SeidelSternInverseSquare { n0, .. } => *n0 as usize,
    };
    let prefix_end = cert.n0.max(conv_n0);
    verify_parametric_prefix_denominators(&cert.target, prefix_end)?;
    let certified_rho = if let Some(rate) = &cert.rate_cert {
        verify_parametric_rate_cert(&cert.target, rate)?;
        Some(rate.rho.clone())
    } else {
        None
    };

    // Verify limit preservation of the coboundary row 0.
    verify_left_coboundary_limit_preserved(
        &cert.target,
        &cert.target_convergence,
        cert.anchor_cert.convergence(),
        &mobius,
        cert.rate_cert.as_ref(),
        &u_next,
        n0_i,
        stride_i,
        cert.shift,
    )?;

    // Check if U is unimodular over Q(n, p) (det(U) == +/- u_denom^2) and non-Bauer-Muir.
    let denom_sq = u_denom.mul(&u_denom)?;
    let is_unimodular = det_u.sub(&denom_sq).is_zero() || det_u.add(&denom_sq).is_zero();
    let is_non_bauer_muir = !u_mat[1][0].is_zero() || cert.stride > 1;
    let _ = MAX_CONVERGENCE_START;

    Ok(CoboundaryParametricReport {
        is_non_bauer_muir,
        is_unimodular,
        stride: cert.stride,
        certified_rho,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    fn ln2_cmf2_cert() -> Result<CmfTrajectoryPcfCert, Box<dyn std::error::Error>> {
        let mx = [
            [parse("x + 1")?, parse("x + y + 2")?],
            [parse("0")?, parse("-(x + y + 2)")?],
        ];
        let my = [
            [parse("y + 1")?, parse("-(x + y + 2)")?],
            [parse("0")?, parse("2*(x + y + 2)")?],
        ];
        // Diagonal ray s(n) = (1 + n, 1 + n):
        // T_ray(n) = [[(n+1)^2, 3*(n+1)*(2n+3)], [0, -4*(n+1)*(2n+3)]]
        let pcf = Pcf {
            b0: rat(0, 1),
            a1: Some(rat(-1, 1)),
            b1: Some(rat(12, 1)),
            a: UniPoly::from_i64(&[0, -4, 8]), // 4*n*(2n - 1) = 8n^2 - 4n
            b: UniPoly::from_i64(&[4, 7]),     // 7n + 4
        };
        let w = [
            [UniPoly::from_i64(&[-9, -6]), UniPoly::zero()], // -3*(2n + 3)
            [UniPoly::from_i64(&[1, 1]), UniPoly::from_i64(&[4, 12, 8])], // n+1, 4*(n+1)*(2n+1)
        ];
        let lambda1 = UniPoly::from_i64(&[0, 1, -2]); // -n*(2n - 1)
        let lambda2 = UniPoly::from_i64(&[3, 8, 7, 2]); // (n+1)^2*(2n+3)
        let boundary_h = [[rat(-720, 1), rat(0, 1)], [rat(0, 1), rat(-80, 1)]];
        let tail_bound = TailBound {
            lower: UniPoly::from_i64(&[3, 6]),
            sign: 1,
            start: 2,
            depth: 32,
            rho: rat(1, 4),
        };
        let limit_proof = TrajectoryLimitProof::EqualsEulerSeries {
            c0: rat(0, 1),
            u: UniPoly::from_i64(&[0, -1]),
            v: UniPoly::from_i64(&[4, 8]),
            cert: PcfProofCert::EulerDirect,
        };
        Ok(CmfTrajectoryPcfCert {
            cocycle: CmfCocycleSpec::Dim2 { mx, my },
            ray: RaySpec {
                x0: rat(1, 1),
                y0: rat(1, 1),
                dx: 1,
                dy: 1,
            },
            n0: 2,
            pcf,
            coboundary: CmfTrajectoryCoboundary::Dim2 {
                w,
                lambda1,
                lambda2,
                boundary_h,
                boundary_scale: rat(1, 1),
            },
            tail_bound,
            limit_proof,
        })
    }

    fn conj3_expr(c: [[i64; 3]; 3], m: &[[Expr; 3]; 3], cinv: [[i64; 3]; 3]) -> [[Expr; 3]; 3] {
        let lin_comb = |terms: [(i64, &Expr); 3]| -> Expr {
            let mut acc = Expr::int(0);
            for (coeff, e) in terms {
                if coeff != 0 {
                    acc = Expr::mk_add(acc, Expr::mk_mul(Expr::int(coeff), e.clone()));
                }
            }
            acc
        };
        let cm: [[Expr; 3]; 3] = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                lin_comb([
                    (c[i][0], &m[0][j]),
                    (c[i][1], &m[1][j]),
                    (c[i][2], &m[2][j]),
                ])
            })
        });
        std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                lin_comb([
                    (cinv[0][j], &cm[i][0]),
                    (cinv[1][j], &cm[i][1]),
                    (cinv[2][j], &cm[i][2]),
                ])
            })
        })
    }

    fn stride2_coboundary_cert() -> Result<CoboundaryParametricPcfCert, Box<dyn std::error::Error>>
    {
        // Anchor: Euler PCF for u = -1, v = p + 1 (p >= 2):
        // b0 = 0, a1 = -1, b1 = p + 1, a(n, p) = p + 1, b(n, p) = p.
        let anchor = ParametricPcf {
            param: "p".to_string(),
            p_min: rat(2, 1),
            b0: BivPoly::zero(),
            a1: Some(BivPoly::from_i64(-1)),
            b1: Some(BivPoly::from_i64_grid(&[&[1, 1]])?),
            a2: None,
            b2: None,
            a_overrides: vec![],
            b_overrides: vec![],
            a: BivPoly::from_i64_grid(&[&[1, 1]])?,
            b: BivPoly::from_i64_grid(&[&[0, 1]])?,
        };
        let anchor_cert = ParametricPcfCert::EulerDirect {
            c0: BivPoly::zero(),
            u: BivPoly::from_i64(-1),
            v: BivPoly::from_i64_grid(&[&[1, 1]])?,
            convergence: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 1),
            },
        };
        // Accelerated stride-2 target scaled by 1/2:
        // b0 = 0, a1 = -p/2, b1 = (p+1)^2/2, a(n,p) = -(p+1)^2/4, b(n,p) = (p^2+2p+2)/2.
        let target = ParametricPcf {
            param: "p".to_string(),
            p_min: rat(2, 1),
            b0: BivPoly::zero(),
            a1: Some(BivPoly::from_coeffs(vec![vec![rat(0, 1), rat(-1, 2)]])?),
            b1: Some(BivPoly::from_coeffs(vec![vec![
                rat(1, 2),
                rat(1, 1),
                rat(1, 2),
            ]])?),
            a2: None,
            b2: None,
            a_overrides: vec![],
            b_overrides: vec![],
            a: BivPoly::from_coeffs(vec![vec![rat(-1, 4), rat(-1, 2), rat(-1, 4)]])?,
            b: BivPoly::from_coeffs(vec![vec![rat(1, 1), rat(1, 1), rat(1, 2)]])?,
        };
        let u = [
            [BivPoly::from_i64(2), BivPoly::from_i64_grid(&[&[-1, -1]])?],
            [BivPoly::zero(), BivPoly::from_i64_grid(&[&[0, 1]])?],
        ];
        let mobius = [
            [BivPoly::one(), BivPoly::zero()],
            [BivPoly::zero(), BivPoly::one()],
        ];
        let rate_cert = ParametricRateCert {
            lower: BivPoly::from_coeffs(vec![vec![rat(0, 1), rat(1, 1), rat(1, 2)]])?,
            sign: 1,
            start: 2,
            rho: rat(1, 4),
        };
        Ok(CoboundaryParametricPcfCert {
            target,
            anchor,
            anchor_cert,
            u,
            u_denom: Some(BivPoly::from_i64(2)),
            lambda_new: BivPoly::from_i64(2),
            lambda_old: BivPoly::one(),
            n0: 2,
            stride: 2,
            shift: -1,
            mobius,
            boundary_scale: BivPoly::from_i64_grid(&[&[0, 1]])?,
            target_convergence: ParametricConvergenceCert::WorpitzkyPringsheim {
                n0: 2,
                delta: rat(1, 2),
            },
            rate_cert: Some(rate_cert),
        })
    }

    #[test]
    fn verify_cmf2_ln2_diagonal_ray_trajectory() -> Result<(), Box<dyn std::error::Error>> {
        let cert = ln2_cmf2_cert()?;
        let report = verify_cmf_trajectory_pcf(&cert)?;
        assert_eq!(report.dim, 2);
        // The Euler series sum_{k>=1} prod_{j=1}^k (-j)/(4*(2j+1)) equals -(1/12) + 1/120 - ...
        assert!(report.enclosure.hi().is_negative());
        Ok(())
    }

    #[test]
    fn verify_cmf3_dense_trajectory_block_reduction() -> Result<(), Box<dyn std::error::Error>> {
        let base = ln2_cmf2_cert()?;
        let CmfCocycleSpec::Dim2 { mx: mx2, my: my2 } = base.cocycle else {
            return Err("expected Dim2 base cocycle".into());
        };
        let sx = parse("(x + 1)*(x + y + 2)")?;
        let sy = parse("(y + 1)*(x + y + 2)")?;
        let z = Expr::int(0);
        let mx_diag = [
            [mx2[0][0].clone(), mx2[0][1].clone(), z.clone()],
            [mx2[1][0].clone(), mx2[1][1].clone(), z.clone()],
            [z.clone(), z.clone(), sx],
        ];
        let my_diag = [
            [my2[0][0].clone(), my2[0][1].clone(), z.clone()],
            [my2[1][0].clone(), my2[1][1].clone(), z.clone()],
            [z.clone(), z, sy],
        ];
        let c = [[1, 0, 1], [0, 1, 1], [1, 1, 3]];
        let cinv = [[2, 1, -1], [1, 2, -1], [-1, -1, 1]];
        let mx3 = conj3_expr(c, &mx_diag, cinv);
        let my3 = conj3_expr(c, &my_diag, cinv);

        let CmfTrajectoryCoboundary::Dim2 {
            w: w2,
            lambda1,
            lambda2,
            boundary_h: h2,
            boundary_scale,
        } = base.coboundary
        else {
            return Err("expected Dim2 base coboundary".into());
        };
        // W3(n) = C * diag(W2(n), 1)
        let w_diag: PolyMat3 = [
            [w2[0][0].clone(), w2[0][1].clone(), UniPoly::zero()],
            [w2[1][0].clone(), w2[1][1].clone(), UniPoly::zero()],
            [UniPoly::zero(), UniPoly::zero(), UniPoly::one()],
        ];
        let c_poly: PolyMat3 = [
            [
                UniPoly::from_i64(&[1]),
                UniPoly::zero(),
                UniPoly::from_i64(&[1]),
            ],
            [
                UniPoly::zero(),
                UniPoly::from_i64(&[1]),
                UniPoly::from_i64(&[1]),
            ],
            [
                UniPoly::from_i64(&[1]),
                UniPoly::from_i64(&[1]),
                UniPoly::from_i64(&[3]),
            ],
        ];
        let w3 = poly_mat3_mul(&c_poly, &w_diag)?;
        // d(n) = -2*n*(2n - 1)*(n + 1) = 2n - 2n^2 - 4n^3
        let d_poly = UniPoly::from_i64(&[0, 2, -2, -4]);
        let h_diag: RatMat3 = [
            [h2[0][0].clone(), h2[0][1].clone(), rat(0, 1)],
            [h2[1][0].clone(), h2[1][1].clone(), rat(0, 1)],
            [rat(0, 1), rat(0, 1), rat(-20, 1)],
        ];
        let c_rat: RatMat3 = [
            [rat(1, 1), rat(0, 1), rat(1, 1)],
            [rat(0, 1), rat(1, 1), rat(1, 1)],
            [rat(1, 1), rat(1, 1), rat(3, 1)],
        ];
        let h3 = rat_mat3_mul(&c_rat, &h_diag);

        let cert3 = CmfTrajectoryPcfCert {
            cocycle: CmfCocycleSpec::Dim3 { mx: mx3, my: my3 },
            ray: base.ray,
            n0: base.n0,
            pcf: base.pcf,
            coboundary: CmfTrajectoryCoboundary::Dim3 {
                w: w3,
                block: BlockReduction3::UpperTriangular {
                    c0: UniPoly::zero(),
                    c1: UniPoly::zero(),
                    d: d_poly,
                },
                lambda1,
                lambda2,
                boundary_h: h3,
                boundary_scale,
            },
            tail_bound: base.tail_bound,
            limit_proof: base.limit_proof,
        };
        let report = verify_cmf_trajectory_pcf(&cert3)?;
        assert_eq!(report.dim, 3);
        Ok(())
    }

    #[test]
    fn reject_cmf_trajectory_with_a_pole() -> Result<(), Box<dyn std::error::Error>> {
        let mut cert = ln2_cmf2_cert()?;
        cert.pcf.a1 = Some(rat(0, 1));
        assert!(matches!(
            verify_cmf_trajectory_pcf(&cert),
            Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(_))
        ));

        let mut cert2 = ln2_cmf2_cert()?;
        // a(n) = (n - 2)*(8n - 4) vanishes at n = 2 == n0.
        cert2.pcf.a = UniPoly::from_i64(&[8, -20, 8]);
        assert!(matches!(
            verify_cmf_trajectory_pcf(&cert2),
            Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(_))
        ));
        Ok(())
    }

    #[test]
    fn reject_cmf_trajectory_with_broken_cocycle_or_singular_w()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut bad_cocycle = ln2_cmf2_cert()?;
        if let CmfCocycleSpec::Dim2 { ref mut mx, .. } = bad_cocycle.cocycle {
            mx[0][1] = parse("x + y + 3")?;
        }
        assert!(matches!(
            verify_cmf_trajectory_pcf(&bad_cocycle),
            Err(CmfPcfVerifyError::Pcf(PcfVerifyError::InvalidCmfCocycle(_)))
        ));

        let mut bad_w = ln2_cmf2_cert()?;
        if let CmfTrajectoryCoboundary::Dim2 { ref mut w, .. } = bad_w.coboundary {
            w[0][0] = UniPoly::zero();
        }
        assert!(matches!(
            verify_cmf_trajectory_pcf(&bad_w),
            Err(CmfPcfVerifyError::InvalidTrajectoryCoboundary(_))
        ));
        Ok(())
    }

    #[test]
    fn verify_coboundary_parametric_stride2_acceleration() -> Result<(), Box<dyn std::error::Error>>
    {
        let cert = stride2_coboundary_cert()?;
        let report = verify_coboundary_parametric_pcf(&cert)?;
        assert!(report.is_non_bauer_muir);
        assert_eq!(report.stride, 2);
        assert_eq!(report.certified_rho, Some(rat(1, 4)));
        Ok(())
    }

    #[test]
    fn verify_coboundary_parametric_dense_non_bauer_muir_step1()
    -> Result<(), Box<dyn std::error::Error>> {
        // Dense non-Bauer-Muir U(n, p) = L_old(n, p) = [[p, p+1], [1, 0]] with U[1][0] = 1 != 0,
        // shift = +1, stride = 1: U(n+1)^{-1} * L_old(n+1) * U(n) == L_old(n) == L_new(n).
        let anchor = ParametricPcf {
            param: "p".to_string(),
            p_min: rat(2, 1),
            b0: BivPoly::zero(),
            a1: Some(BivPoly::from_i64(-1)),
            b1: Some(BivPoly::from_i64_grid(&[&[1, 1]])?),
            a2: None,
            b2: None,
            a_overrides: vec![],
            b_overrides: vec![],
            a: BivPoly::from_i64_grid(&[&[1, 1]])?,
            b: BivPoly::from_i64_grid(&[&[0, 1]])?,
        };
        let anchor_cert = ParametricPcfCert::EulerDirect {
            c0: BivPoly::zero(),
            u: BivPoly::from_i64(-1),
            v: BivPoly::from_i64_grid(&[&[1, 1]])?,
            convergence: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 1),
            },
        };
        let u = [
            [
                BivPoly::from_i64_grid(&[&[0, 1]])?,
                BivPoly::from_i64_grid(&[&[1, 1]])?,
            ],
            [BivPoly::one(), BivPoly::zero()],
        ];
        // Boundary at n0 = 2: U(2) * Q_new(1) == L_old(2) * Q_old(1) == Q_old(2).
        let cert = CoboundaryParametricPcfCert {
            target: anchor.clone(),
            anchor,
            anchor_cert,
            u,
            u_denom: None,
            lambda_new: BivPoly::one(),
            lambda_old: BivPoly::one(),
            n0: 2,
            stride: 1,
            shift: 1,
            mobius: [
                [BivPoly::one(), BivPoly::zero()],
                [BivPoly::zero(), BivPoly::one()],
            ],
            boundary_scale: BivPoly::one(),
            target_convergence: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 1),
            },
            rate_cert: None,
        };
        let report = verify_coboundary_parametric_pcf(&cert)?;
        assert!(report.is_non_bauer_muir);
        assert_eq!(report.stride, 1);
        Ok(())
    }

    #[test]
    fn verify_cmf_trajectory_mobius_to_anchor_and_reject_pole()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut cert = ln2_cmf2_cert()?;
        let anchor_pcf = cert.pcf.clone();
        let anchor_tail = cert.tail_bound.clone();
        // Trivial identity Mobius equivalence with MatrixGauge U = I_2, anchor proved via EulerDirect.
        cert.limit_proof = TrajectoryLimitProof::MobiusToAnchor {
            anchor_pcf: anchor_pcf.clone(),
            alpha: rat(1, 1),
            beta: rat(0, 1),
            gamma: rat(0, 1),
            delta: rat(1, 1),
            gauge_cert: PcfProofCert::MatrixGauge {
                u: [
                    [UniPoly::one(), UniPoly::zero()],
                    [UniPoly::zero(), UniPoly::one()],
                ],
                lambda1: UniPoly::one(),
                lambda2: UniPoly::one(),
                start_n: 2,
                shift: 0,
                boundary_scale: rat(1, 1),
            },
            anchor_tail: anchor_tail.clone(),
            anchor_limit: Some(Box::new(AnchorLimitProof::EqualsEulerSeries {
                c0: rat(0, 1),
                u: UniPoly::from_i64(&[0, -1]),
                v: UniPoly::from_i64(&[4, 8]),
                cert: PcfProofCert::EulerDirect,
            })),
        };
        let report = verify_cmf_trajectory_pcf(&cert)?;
        assert_eq!(report.dim, 2);

        // Mutation: forbidden extra variable 'z' in CMF cocycle must be rejected.
        let mut bad_var = ln2_cmf2_cert()?;
        if let CmfCocycleSpec::Dim2 { ref mut mx, .. } = bad_var.cocycle {
            mx[0][0] = parse("x + z")?;
        }
        assert!(verify_cmf_trajectory_pcf(&bad_var).is_err());
        Ok(())
    }

    #[test]
    fn reject_coboundary_parametric_singular_u_and_bad_rate()
    -> Result<(), Box<dyn std::error::Error>> {
        // Mutation 1: singular U(n, p) (det(U) == 0).
        let mut singular = stride2_coboundary_cert()?;
        singular.u[1][1] = BivPoly::zero();
        assert!(matches!(
            verify_coboundary_parametric_pcf(&singular),
            Err(CmfPcfVerifyError::InvalidParametricCoboundary(_))
        ));

        // Mutation 2: U determinant vanishes at p = 2 (det(U) = 2*(p - 2)).
        let mut boundary_singular = stride2_coboundary_cert()?;
        boundary_singular.u[1][1] = BivPoly::from_i64_grid(&[&[-2, 1]])?;
        assert!(matches!(
            verify_coboundary_parametric_pcf(&boundary_singular),
            Err(CmfPcfVerifyError::InvalidParametricCoboundary(_))
        ));

        // Mutation 3: overly aggressive rho rate bound (rho = 1/100 fails at p = 2).
        let mut bad_rate = stride2_coboundary_cert()?;
        if let Some(ref mut rc) = bad_rate.rate_cert {
            rc.rho = rat(1, 100);
        }
        assert!(matches!(
            verify_coboundary_parametric_pcf(&bad_rate),
            Err(CmfPcfVerifyError::InvalidRateCert(_))
        ));
        // Mutation 4: u_denom vanishes at p = 2 (pole in rational matrix U(n,p)/d(n,p)).
        let mut bad_denom = stride2_coboundary_cert()?;
        bad_denom.u_denom = Some(BivPoly::from_i64_grid(&[&[-2, 1]])?);
        assert!(matches!(
            verify_coboundary_parametric_pcf(&bad_denom),
            Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(_))
        ));

        // Mutation 5: shift == i64::MIN must reject cleanly without arithmetic overflow.
        let mut min_shift = stride2_coboundary_cert()?;
        min_shift.shift = i64::MIN;
        assert!(matches!(
            verify_coboundary_parametric_pcf(&min_shift),
            Err(CmfPcfVerifyError::InvalidParametricCoboundary(_))
        ));
        Ok(())
    }

    #[test]
    fn reject_coboundary_parametric_zero_b1_without_rate_cert()
    -> Result<(), Box<dyn std::error::Error>> {
        // Anchor: EulerDirect with u = -1, v(n, p) = (n - 1)*p + 1 (p >= 3),
        // giving a1 = -1, b1 = 1, a(n, p) = (n - 2)*p + 1, b(n, p) = (n - 1)*p.
        let v_poly = BivPoly::from_i64_grid(&[&[1, -1], &[0, 1]])?;
        let anchor_a = BivPoly::from_i64_grid(&[&[1, -2], &[0, 1]])?;
        let anchor_b = BivPoly::from_i64_grid(&[&[0, -1], &[0, 1]])?;
        let anchor = ParametricPcf {
            param: "p".to_string(),
            p_min: rat(3, 1),
            b0: BivPoly::zero(),
            a1: Some(BivPoly::from_i64(-1)),
            b1: Some(BivPoly::one()),
            a2: None,
            b2: None,
            a_overrides: vec![],
            b_overrides: vec![],
            a: anchor_a.clone(),
            b: anchor_b.clone(),
        };
        let anchor_cert = ParametricPcfCert::EulerDirect {
            c0: BivPoly::zero(),
            u: BivPoly::from_i64(-1),
            v: v_poly,
            convergence: ParametricConvergenceCert::BauerMuirContraction {
                n0: 2,
                eps: rat(1, 1),
            },
        };

        // Bauer-Muir coboundary with w = -1 produces b1_new = b1_old + w(1) = 0 (making Q_1 = 0),
        // while scaling step n = 2 by -1 keeps a_k > 0 and b_k > 0 for all k >= 2 so that
        // BauerMuirContraction(n0 = 4), coboundary identity, and prefix boundary all pass!
        let w = BivPoly::from_i64(-1);
        let phi = BivPoly::from_i64_grid(&[&[0, -3], &[0, 2]])?; // (2n - 3)*p
        let phi_m1 = phi.shift_n(-1)?;
        let phi_m2 = phi.shift_n(-2)?;
        let a_m1 = anchor_a.shift_n(-1)?;
        let b_new = anchor_b.add(&w).mul(&phi_m1)?.sub(&w.mul(&phi)?);
        let a_new = a_m1.mul(&phi)?.mul(&phi_m2)?;

        let u_next: BivMat2 = [
            [
                anchor_a.sub(&w.mul(&anchor_b)?),
                w.mul(&anchor_a)?.mul(&phi_m1)?.neg(),
            ],
            [w.neg(), anchor_a.mul(&phi_m1)?],
        ];
        let u_mat = biv_mat_shift_n(&u_next, -1)?;

        let phi_at_1 = phi.eval_n_biv(1)?;
        let phi_at_2 = phi.eval_n_biv(2)?;
        let phi_at_3 = phi.eval_n_biv(3)?;
        let b2_old = anchor.eval_b_biv(2)?;
        // Step n = 2 scaled by -1: negate (a2_new, b2_new, a3_new) and boundary_scale.
        let b2_new = phi_at_1.mul(&b2_old.add(&w))?.neg();
        let a2_new = phi_at_2.mul(&phi_at_1)?.neg();
        let a3_new = a_new.eval_n_biv(3)?.neg();
        let b3_new = b_new.eval_n_biv(3)?;
        let boundary_scale = phi_at_3.mul(&phi_at_2)?.mul(&phi_at_1)?.neg();

        let target = ParametricPcf {
            param: "p".to_string(),
            p_min: rat(3, 1),
            b0: BivPoly::zero(),
            a1: Some(BivPoly::from_i64(-1)),
            b1: Some(BivPoly::zero()), // Q_1(p) = 0!
            a2: Some(a2_new),
            b2: Some(b2_new),
            a_overrides: vec![(3, a3_new.eval_n(0))],
            b_overrides: vec![(3, b3_new.eval_n(0))],
            a: a_new,
            b: b_new,
        };
        let target_convergence = ParametricConvergenceCert::BauerMuirContraction {
            n0: 4,
            eps: rat(1, 1),
        };
        // Sanity check: convergence cert itself accepts b1 = 0, so rejection MUST come from Q_1 = 0.
        verify_parametric_convergence(&target, &target_convergence)?;

        let cert = CoboundaryParametricPcfCert {
            target,
            anchor,
            anchor_cert,
            u: u_mat,
            u_denom: None,
            lambda_new: BivPoly::one(),
            lambda_old: phi,
            n0: 4,
            stride: 1,
            shift: 0,
            mobius: [
                [BivPoly::one(), BivPoly::zero()],
                [BivPoly::zero(), BivPoly::one()],
            ],
            boundary_scale,
            target_convergence,
            rate_cert: None,
        };
        assert!(matches!(
            verify_coboundary_parametric_pcf(&cert),
            Err(CmfPcfVerifyError::UnsafeDenominatorOrPole(ref msg)) if msg.contains("Q_1")
        ));
        Ok(())
    }
}
