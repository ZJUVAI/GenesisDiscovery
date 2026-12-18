//! Data structures for problems, evidence levels, L0 DAG proof certificates,
//! and exact counterexample certificates.

use expr::{Expr, Relation};
use num_rational::BigRational;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Strictly mutually exclusive evidence levels. Never merge levels in reports.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EvidenceLevel {
    Proved,
    Disproved,
    Numeric,
    Known,
    Checked,
    Unknown,
}

/// A formal mathematical problem: assumptions |- goal.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Problem {
    pub variables: Vec<String>,
    pub assumptions: Vec<Relation>,
    pub goal: Relation,
}

fn default_radical_degree() -> u32 {
    2
}

/// Auxiliary variable introduction for `radicand^(1/degree)` (default `degree = 2` for `sqrt`):
/// requires a verified step proving `radicand >= 0`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RadicalLift {
    pub var: String,
    pub radicand: Expr,
    pub nonneg_step: usize,
    #[serde(default = "default_radical_degree")]
    pub degree: u32,
}

/// Homogenization normalization `scale_sum = 1`.
/// Sound only when all assumptions and goal are homogeneous in `problem.variables`
/// AND either `pos_sum_step` proves `scale_sum > 0` or `check_origin` is true
/// (in which case the verifier checks all assumptions and goal at the origin).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Homogenization {
    pub scale_sum: Expr,
    pub pos_sum_step: Option<usize>,
    pub check_origin: bool,
}

/// Minimal L0 atomic rules forming a composable DAG certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum L0Rule {
    /// Introduce `problem.assumptions[index]`.
    Assume(usize),
    /// Exact strictly positive rational constant `c > 0` => `Gt(c)`.
    ConstPos(BigRational),
    /// Exact zero constant => `Eq(0)`.
    ConstZero,
    /// Ordered field axiom: `P^2 >= 0` for polynomial `P`.
    SquareNonNeg(Expr),
    /// Sum of non-negative (or strictly positive) facts: `Ge+Ge=>Ge`, `Gt+Ge=>Gt`, `Gt+Gt=>Gt`.
    AddNonNeg(usize, usize),
    /// Product of non-negative facts: `Ge*Ge=>Ge` (also accepts `Gt`).
    MulNonNeg(usize, usize),
    /// Product of strictly positive facts: `Gt*Gt=>Gt`.
    MulPos(usize, usize),
    /// Weaken strict inequality: `Gt(A) => Ge(A)`.
    WeakenGtToGe(usize),
    /// Exact polynomial identity modulo verified `Eq` facts:
    /// if `base` is `None`: checks `target == sum(h_i * E_i)` => `Eq(target)`.
    /// if `base` is `Some(b)`: checks `target - base == sum(h_i * E_i)` => preserves predicate of `b`.
    PolyIdentity {
        target: Expr,
        base: Option<usize>,
        ideal_terms: Vec<(Expr, usize)>,
    },
    /// Strict sign implies non-zero: `Gt(A) => Ne(A)`.
    InvertPos(usize),
    /// Strict negative implies non-zero: `Gt(-A) => Ne(A)`.
    InvertNeg(usize),
    /// Positive multiplier cancellation:
    /// given `Ge(P)` (or `Gt(P)`) and `Gt(M)`, checks `P == M * quotient` => `Ge(quotient)` (or `Gt`).
    DivPosFactor {
        product_step: usize,
        pos_factor_step: usize,
        quotient: Expr,
    },
    /// Non-negative square/cube difference (ordered-field monotonicity of `x^k` on `x >= 0`, `k in {2, 3}`):
    /// given `Ge/Gt(A)`, `Ge/Gt(B)`, and `Ge(A^k - B^k)` (or `Gt(A^k - B^k)`),
    /// derives `Ge(A - B)` (or `Gt(A - B)`).
    NonNegSquareDiff {
        lhs_nonneg: usize,
        rhs_nonneg: usize,
        sq_diff: usize,
    },
    /// Introduce `r >= 0` for `radical_lifts[idx]` (requires `nonneg_step < current_step`).
    RadicalNonNeg(usize),
    /// Introduce `r^2 - radicand = 0` for `radical_lifts[idx]` (requires `nonneg_step < current_step`).
    RadicalEq(usize),
    /// Introduce `scale_sum - 1 = 0` for a validated `homogenization`.
    HomogUnit,
}

/// Ordered-field totality case split: `split_expr >= 0` OR `-split_expr >= 0`.
/// When `abs(split_expr)` appears in the problem, it is replaced by `split_expr` in
/// `nonneg_branch` and by `-split_expr` in `nonpos_branch`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseSplitCert {
    pub split_expr: Expr,
    pub nonneg_branch: Box<ProofCert>,
    pub nonpos_branch: Box<ProofCert>,
}

/// A self-contained L0 DAG proof certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofCert {
    #[serde(default)]
    pub radical_lifts: Vec<RadicalLift>,
    #[serde(default)]
    pub homogenization: Option<Homogenization>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub case_split: Option<Box<CaseSplitCert>>,
    pub steps: Vec<L0Rule>,
    /// Syntactic denominator guards: `(denominator_expr, step_id)` proving `Gt(Q)`, `Gt(-Q)`, or `Ne(Q)`.
    #[serde(default)]
    pub denom_guards: Vec<(Expr, usize)>,
    pub conclusion: usize,
}

impl ProofCert {
    pub fn step_count(&self) -> usize {
        if let Some(cs) = &self.case_split {
            1 + cs.nonneg_branch.step_count() + cs.nonpos_branch.step_count()
        } else {
            self.steps.len()
        }
    }
}

/// An exact rational (or rational-interval) counterexample certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CounterexampleCert {
    pub assignment: BTreeMap<String, BigRational>,
    #[serde(default = "default_precision_bits")]
    pub precision_bits: u32,
}

fn default_precision_bits() -> u32 {
    128
}
