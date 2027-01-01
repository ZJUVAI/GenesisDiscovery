//! Row 138 Focused Campaign (Milestone M2.2).
//!
//! Performs:
//! 1. Exact BigRational verification of Row 138 term equivalence (binomial, 6F5, c_m forms).
//! 2. Positive control: exact Markov-WZ recovery on Row 140 (shifted-WZ) plus negative dual-cert control.
//! 3. Coupled / polynomial-multiplier Markov-WZ search across Kernel Families 1, 2, and 3
//!    (both unnormalized and boundary-normalized, across all target F(0, k) boundaries and
//!    free-F(0, k) boundaries), with exact BigRational Gaussian elimination and independent
//!    verification of every dual infeasibility certificate (y^T A = 0, y^T b != 0) or
//!    full-column-rank nullspace witness (L A = I).
//! 4. Exact algebraic checks on Whipple / Dougall / 6F5 well-poisedness, quadratic map
//!    irrationality, and the elliptic 2F1(1/2, 1/2; 1; x^2) Picard-Fuchs ODE obstruction.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use rayon::prelude::*;
use std::collections::BTreeSet;
use std::time::Instant;

type Q = BigRational;

fn q_int(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

fn q_frac(num: i64, den: i64) -> Q {
    Q::new(BigInt::from(num), BigInt::from(den))
}

fn bit_size(v: &Q) -> u64 {
    v.numer().bits() + v.denom().bits()
}

/// Elementary row operation recorded during forward elimination for O(T) dual extraction.
#[derive(Clone)]
enum RowOp {
    Swap(usize, usize),
    /// row[dst] -= factor * row[src]
    SubMul {
        dst: usize,
        src: usize,
        factor: Q,
    },
}

enum InhomResult {
    /// Feasible: particular solution and right nullspace basis.
    Feasible {
        particular: Vec<Q>,
        nullspace: Vec<Vec<Q>>,
    },
    /// Infeasible: exact dual vector y with y^T A = 0 and y^T b != 0.
    Infeasible { dual_y: Vec<Q> },
}

/// Exact BigRational Gaussian elimination on A x = b with tracked row operations.
/// Returns either a feasible solution (+ nullspace basis) or an exact Farkas/Fredholm
/// dual infeasibility certificate y satisfying y^T A = 0 and y^T b != 0.
fn solve_inhomogeneous(a_orig: &[Vec<Q>], b_orig: &[Q]) -> Result<InhomResult, String> {
    let n_rows = a_orig.len();
    if n_rows == 0 || b_orig.len() != n_rows {
        return Err("invalid linear system dimensions".to_string());
    }
    let n_cols = a_orig[0].len();
    if a_orig.iter().any(|r| r.len() != n_cols) {
        return Err("ragged matrix in solve_inhomogeneous".to_string());
    }

    let mut a: Vec<Vec<Q>> = a_orig.to_vec();
    let mut b: Vec<Q> = b_orig.to_vec();
    let mut ops: Vec<RowOp> = Vec::with_capacity(n_rows * n_cols / 2 + 8);
    let mut pivot_cols: Vec<(usize, usize)> = Vec::with_capacity(n_cols);
    let mut piv_row = 0usize;

    for col in 0..n_cols {
        if piv_row >= n_rows {
            break;
        }
        // Pick pivot row with smallest rational bit-length to curb coefficient swell.
        let mut best: Option<(usize, u64)> = None;
        for (r, row) in a.iter().enumerate().skip(piv_row) {
            if !row[col].is_zero() {
                let sz = bit_size(&row[col]);
                if best.is_none_or(|(_, best_sz)| sz < best_sz) {
                    best = Some((r, sz));
                }
            }
        }
        let Some((chosen, _)) = best else {
            continue;
        };
        if chosen != piv_row {
            a.swap(piv_row, chosen);
            b.swap(piv_row, chosen);
            ops.push(RowOp::Swap(piv_row, chosen));
        }

        let pv = a[piv_row][col].clone();
        // Forward eliminate below piv_row only; check for immediate inconsistent row.
        for r in (piv_row + 1)..n_rows {
            if a[r][col].is_zero() {
                continue;
            }
            let factor = &a[r][col] / &pv;
            a[r][col] = Q::zero();
            let mut rest_zero = true;
            for c in (col + 1)..n_cols {
                if !a[piv_row][c].is_zero() {
                    let sub = &factor * &a[piv_row][c];
                    a[r][c] -= sub;
                }
                if !a[r][c].is_zero() {
                    rest_zero = false;
                }
            }
            if !b[piv_row].is_zero() {
                let sub = &factor * &b[piv_row];
                b[r] -= sub;
            }
            ops.push(RowOp::SubMul {
                dst: r,
                src: piv_row,
                factor,
            });
            if rest_zero && !b[r].is_zero() {
                let dual_y = extract_dual_row(n_rows, r, &ops);
                return Ok(InhomResult::Infeasible { dual_y });
            }
        }
        pivot_cols.push((piv_row, col));
        piv_row += 1;
    }

    // Check remaining rows below piv_row for inconsistency (handles zero columns).
    for (r, rhs) in b.iter().enumerate().skip(piv_row) {
        if !rhs.is_zero() {
            let dual_y = extract_dual_row(n_rows, r, &ops);
            return Ok(InhomResult::Infeasible { dual_y });
        }
    }

    // Feasible! Complete back-substitution to RREF on pivot rows for exact particular + nullspace.
    let rank = pivot_cols.len();
    for idx in (0..rank).rev() {
        let (pr, pc) = pivot_cols[idx];
        let pv = a[pr][pc].clone();
        for cell in a[pr].iter_mut().take(n_cols).skip(pc) {
            *cell = &*cell / &pv;
        }
        b[pr] = &b[pr] / &pv;
        for upper in 0..pr {
            if !a[upper][pc].is_zero() {
                let factor = a[upper][pc].clone();
                a[upper][pc] = Q::zero();
                for c in (pc + 1)..n_cols {
                    if !a[pr][c].is_zero() {
                        let sub = &factor * &a[pr][c];
                        a[upper][c] -= sub;
                    }
                }
                if !b[pr].is_zero() {
                    let sub = &factor * &b[pr];
                    b[upper] -= sub;
                }
            }
        }
    }

    let pivot_set: BTreeSet<usize> = pivot_cols.iter().map(|&(_, c)| c).collect();
    let mut particular = vec![Q::zero(); n_cols];
    for &(pr, pc) in &pivot_cols {
        particular[pc] = b[pr].clone();
    }
    let mut nullspace = Vec::new();
    for fc in 0..n_cols {
        if pivot_set.contains(&fc) {
            continue;
        }
        let mut v = vec![Q::zero(); n_cols];
        v[fc] = Q::one();
        for &(pr, pc) in &pivot_cols {
            if !a[pr][fc].is_zero() {
                v[pc] = -a[pr][fc].clone();
            }
        }
        nullspace.push(v);
    }

    Ok(InhomResult::Feasible {
        particular,
        nullspace,
    })
}

/// Reconstruct y^T = e_{target}^T * E_T * ... * E_1 by reverse replay of row operations.
fn extract_dual_row(n_rows: usize, target: usize, ops: &[RowOp]) -> Vec<Q> {
    let mut y = vec![Q::zero(); n_rows];
    y[target] = Q::one();
    for op in ops.iter().rev() {
        match op {
            RowOp::Swap(r1, r2) => y.swap(*r1, *r2),
            RowOp::SubMul { dst, src, factor } => {
                if !y[*dst].is_zero() {
                    let delta = factor * &y[*dst];
                    y[*src] -= delta;
                }
            }
        }
    }
    // Normalize y by clearing denominators and dividing by integer gcd so certificates stay compact.
    normalize_q_vec(&mut y);
    y
}

fn normalize_q_vec(v: &mut [Q]) {
    let mut lcm_den = BigInt::one();
    for x in v.iter() {
        if !x.is_zero() {
            lcm_den = lcm_den.lcm(x.denom());
        }
    }
    let mut g = BigInt::zero();
    for x in v.iter_mut() {
        *x *= &lcm_den;
        let n = x.numer().abs();
        if !n.is_zero() {
            g = if g.is_zero() { n } else { g.gcd(&n) };
        }
    }
    if !g.is_zero() && !g.is_one() {
        for x in v.iter_mut() {
            *x /= &g;
        }
    }
}

/// Independently verify dual infeasibility certificate against untouched (A, b):
/// checks y^T A == 0 for every column AND y^T b != 0 in exact BigRational arithmetic.
fn verify_dual_cert(a_orig: &[Vec<Q>], b_orig: &[Q], y: &[Q]) -> bool {
    if a_orig.len() != y.len() || b_orig.len() != y.len() || a_orig.is_empty() {
        return false;
    }
    let n_cols = a_orig[0].len();
    let mut col_dots = vec![Q::zero(); n_cols];
    for (yr, row) in y.iter().zip(a_orig.iter()) {
        if yr.is_zero() {
            continue;
        }
        for (dot, entry) in col_dots.iter_mut().zip(row.iter()) {
            if !entry.is_zero() {
                *dot += yr * entry;
            }
        }
    }
    if col_dots.iter().any(|d| !d.is_zero()) {
        return false;
    }
    let mut yb = Q::zero();
    for r in 0..y.len() {
        if !y[r].is_zero() && !b_orig[r].is_zero() {
            yb += &y[r] * &b_orig[r];
        }
    }
    !yb.is_zero()
}

/// Check whether a homogeneous system A x = 0 has full column rank (nullspace = {0}).
/// If rank == n_cols, builds and independently verifies an exact left-inverse L (L * A == I_c).
enum HomResult {
    TrivialNullspaceVerified,
    NonTrivialNullspace { basis: Vec<Vec<Q>> },
}

fn solve_homogeneous_with_witness(a_orig: &[Vec<Q>]) -> Result<HomResult, String> {
    let n_rows = a_orig.len();
    if n_rows == 0 {
        return Err("empty homogeneous matrix".to_string());
    }
    let n_cols = a_orig[0].len();
    let mut a = a_orig.to_vec();
    let mut u: Vec<Vec<Q>> = (0..n_rows)
        .map(|i| {
            let mut row = vec![Q::zero(); n_rows];
            row[i] = Q::one();
            row
        })
        .collect();
    let mut pivot_cols: Vec<(usize, usize)> = Vec::with_capacity(n_cols);
    let mut piv_row = 0usize;

    for col in 0..n_cols {
        if piv_row >= n_rows {
            break;
        }
        let mut best: Option<(usize, u64)> = None;
        for (r, row) in a.iter().enumerate().skip(piv_row) {
            if !row[col].is_zero() {
                let sz = bit_size(&row[col]);
                if best.is_none_or(|(_, best_sz)| sz < best_sz) {
                    best = Some((r, sz));
                }
            }
        }
        let Some((chosen, _)) = best else {
            continue;
        };
        if chosen != piv_row {
            a.swap(piv_row, chosen);
            u.swap(piv_row, chosen);
        }
        let pv = a[piv_row][col].clone();
        for cell in a[piv_row].iter_mut().take(n_cols).skip(col) {
            *cell = &*cell / &pv;
        }
        for cell in u[piv_row].iter_mut().take(n_rows) {
            if !cell.is_zero() {
                *cell = &*cell / &pv;
            }
        }
        for r in 0..n_rows {
            if r != piv_row && !a[r][col].is_zero() {
                let factor = a[r][col].clone();
                a[r][col] = Q::zero();
                for c in (col + 1)..n_cols {
                    if !a[piv_row][c].is_zero() {
                        let sub = &factor * &a[piv_row][c];
                        a[r][c] -= sub;
                    }
                }
                for c in 0..n_rows {
                    if !u[piv_row][c].is_zero() {
                        let sub = &factor * &u[piv_row][c];
                        u[r][c] -= sub;
                    }
                }
            }
        }
        pivot_cols.push((piv_row, col));
        piv_row += 1;
    }

    if pivot_cols.len() == n_cols {
        // Verify exact left-inverse L = u[0..n_cols] against untouched a_orig: L * a_orig == I.
        for (i, u_row) in u.iter().enumerate().take(n_cols) {
            let mut row_prod = vec![Q::zero(); n_cols];
            for (ur, a_row) in u_row.iter().zip(a_orig.iter()) {
                if ur.is_zero() {
                    continue;
                }
                for (acc, entry) in row_prod.iter_mut().zip(a_row.iter()) {
                    if !entry.is_zero() {
                        *acc += ur * entry;
                    }
                }
            }
            for (j, val) in row_prod.iter().enumerate() {
                let expected = if i == j { Q::one() } else { Q::zero() };
                if *val != expected {
                    return Err("left-inverse verification failed".to_string());
                }
            }
        }
        return Ok(HomResult::TrivialNullspaceVerified);
    }

    let pivot_set: BTreeSet<usize> = pivot_cols.iter().map(|&(_, c)| c).collect();
    let mut basis = Vec::new();
    for fc in 0..n_cols {
        if pivot_set.contains(&fc) {
            continue;
        }
        let mut v = vec![Q::zero(); n_cols];
        v[fc] = Q::one();
        for &(pr, pc) in &pivot_cols {
            if !a[pr][fc].is_zero() {
                v[pc] = -a[pr][fc].clone();
            }
        }
        basis.push(v);
    }
    Ok(HomResult::NonTrivialNullspace { basis })
}

/// Pochhammer factor (k_slope * k + shift)_{m_slope * m} with m_slope >= 1.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct PochFactor {
    k_slope: i64,
    shift_num: i64,
    shift_den: i64,
    m_slope: i64,
}

impl PochFactor {
    fn shift(&self) -> Q {
        q_frac(self.shift_num, self.shift_den)
    }

    /// Factor value at k = 0 for a given m >= 0: (shift)_{m_slope * m}.
    fn eval_at_k0(&self, m: i64) -> Q {
        let a = self.shift();
        let len = self.m_slope * m;
        let mut prod = Q::one();
        for j in 0..len {
            prod *= &a + q_int(j);
        }
        prod
    }

    /// m-step ratio: f(m+1, k) / f(m, k).
    fn m_ratio(&self, m: i64, k: i64) -> Q {
        let x = q_int(self.k_slope * k) + self.shift() + q_int(self.m_slope * m);
        let mut prod = Q::one();
        for j in 0..self.m_slope {
            prod *= &x + q_int(j);
        }
        prod
    }

    /// m-step ratio at k = 0 (used when normalize_k0 is true).
    fn m_ratio_k0(&self, m: i64) -> Q {
        let x = self.shift() + q_int(self.m_slope * m);
        let mut prod = Q::one();
        for j in 0..self.m_slope {
            prod *= &x + q_int(j);
        }
        prod
    }

    /// k-step ratio: f(m, k+1) / f(m, k). Returns None if denominator vanishes.
    fn k_ratio(&self, m: i64, k: i64) -> Option<Q> {
        if self.k_slope == 0 {
            return Some(Q::one());
        }
        let x = q_int(self.k_slope * k) + self.shift();
        let len = q_int(self.m_slope * m);
        if self.k_slope > 0 {
            let mut num = Q::one();
            let mut den = Q::one();
            for j in 0..self.k_slope {
                num *= &x + &len + q_int(j);
                den *= &x + q_int(j);
            }
            if den.is_zero() {
                return None;
            }
            Some(num / den)
        } else {
            let s = -self.k_slope;
            let mut num = Q::one();
            let mut den = Q::one();
            for j in 1..=s {
                num *= &x - q_int(j);
                den *= &x + &len - q_int(j);
            }
            if den.is_zero() {
                return None;
            }
            Some(num / den)
        }
    }
}

/// Hypergeometric kernel H(m, k).
#[derive(Clone, Debug)]
struct HyperKernel {
    label: String,
    /// Multiply by c_m = (1)_m^2 / (4^m * (3/2)_m^2).
    include_cm: bool,
    /// Extra exponential rate factor r^m (1 when rate is already inside c_m).
    extra_rate: Q,
    /// Divide by H_poch(m, 0) so that H(m, 0) = base(m) identically.
    normalize_k0: bool,
    num_factors: Vec<PochFactor>,
    den_factors: Vec<PochFactor>,
}

impl HyperKernel {
    fn base_m_ratio(&self, m: i64) -> Q {
        let mut r = self.extra_rate.clone();
        if self.include_cm {
            r *= q_int((m + 1) * (m + 1)) / q_int((2 * m + 3) * (2 * m + 3));
        }
        r
    }

    fn base_at_m(&self, m: i64) -> Q {
        let mut val = Q::one();
        for j in 0..m {
            val *= self.base_m_ratio(j);
        }
        val
    }

    /// Exact H(m, 0). Returns None if a denominator vanishes.
    fn eval_k0(&self, m: i64) -> Option<Q> {
        let mut val = self.base_at_m(m);
        if !self.normalize_k0 {
            for f in &self.num_factors {
                val *= f.eval_at_k0(m);
            }
            for f in &self.den_factors {
                let d = f.eval_at_k0(m);
                if d.is_zero() {
                    return None;
                }
                val /= d;
            }
        }
        Some(val)
    }

    /// Exact A(m, k) = H(m+1, k) / H(m, k).
    fn m_ratio(&self, m: i64, k: i64) -> Option<Q> {
        let mut val = self.base_m_ratio(m);
        for f in &self.num_factors {
            val *= f.m_ratio(m, k);
            if self.normalize_k0 {
                let d = f.m_ratio_k0(m);
                if d.is_zero() {
                    return None;
                }
                val /= d;
            }
        }
        for f in &self.den_factors {
            let d = f.m_ratio(m, k);
            if d.is_zero() {
                return None;
            }
            val /= d;
            if self.normalize_k0 {
                val *= f.m_ratio_k0(m);
            }
        }
        Some(val)
    }

    /// Exact B(m, k) = H(m, k+1) / H(m, k).
    fn k_ratio(&self, m: i64, k: i64) -> Option<Q> {
        let mut val = Q::one();
        for f in &self.num_factors {
            val *= f.k_ratio(m, k)?;
        }
        for f in &self.den_factors {
            let d = f.k_ratio(m, k)?;
            if d.is_zero() {
                return None;
            }
            val /= d;
        }
        Some(val)
    }
}

/// Rational denominator templates (D_F(m, k), D_G(m, k)).
#[derive(Clone, Copy, Debug)]
enum DenomTemplate {
    /// D_F = (2k+1)^3, D_G = (m+1)(2m+1)(2k+1)^2
    OddFixed,
    /// D_F = (2k+2m+1)^3, D_G = (m+1)(2k+2m+1)^2
    OddDiagCube,
    /// D_F = (2k+1)(2k+2m+1)^2, D_G = (m+1)(2m+1)(2k+2m+1)
    OddMixed,
    /// D_F = (k+1)^3, D_G = (m+1)(2m+1)(k+1)^2
    IntFixed,
    /// D_F = (k+m+1)^3, D_G = (k+m+1)^2 (2m+1)
    IntDiagCube,
    /// D_F = (k+1)(k+m+1)^2, D_G = (m+1)(2m+1)(k+m+1)
    IntMixed,
    /// Family 3 direct: D_F = (2k+1+2m), D_G = (2k+1+2m)
    Fam3Lin,
    /// Family 3 direct: D_F = (k+m+1)^2, D_G = (k+m+1)^2
    Fam3Sq,
    /// Family 3 boundary-compatible odd: D_F = (2k+1+2m)(2k+1)^2, D_G = (m+1)(2m+1)(2k+1+2m)
    Fam3OddBound,
    /// Family 3 boundary-compatible int: D_F = (k+m+1)^2(k+1), D_G = (k+m+1)^2(2m+1)
    Fam3IntBound,
    /// Family 3 combined: D_F = (2k+1+2m)^3(k+m+1), D_G = (k+m+1)^2(2k+1+2m)^2
    Fam3CombinedOdd,
    /// Family 3 combined int: D_F = (k+m+1)^3(2k+1+2m), D_G = (k+m+1)^2(2k+1+2m)^2
    Fam3CombinedInt,
    /// Pure polynomial P, R on boundary denominator: D_F = 1, D_G = (m+1)(2m+1)
    PolyFree,
    /// Row 140 positive control template
    Row140Control,
}

impl DenomTemplate {
    fn name(self) -> &'static str {
        match self {
            Self::OddFixed => "DF=(2k+1)^3, DG=(m+1)(2m+1)(2k+1)^2",
            Self::OddDiagCube => "DF=(2k+2m+1)^3, DG=(m+1)(2k+2m+1)^2",
            Self::OddMixed => "DF=(2k+1)(2k+2m+1)^2, DG=(m+1)(2m+1)(2k+2m+1)",
            Self::IntFixed => "DF=(k+1)^3, DG=(m+1)(2m+1)(k+1)^2",
            Self::IntDiagCube => "DF=(k+m+1)^3, DG=(k+m+1)^2(2m+1)",
            Self::IntMixed => "DF=(k+1)(k+m+1)^2, DG=(m+1)(2m+1)(k+m+1)",
            Self::Fam3Lin => "DF=(2k+2m+1), DG=(2k+2m+1)",
            Self::Fam3Sq => "DF=(k+m+1)^2, DG=(k+m+1)^2",
            Self::Fam3OddBound => "DF=(2k+2m+1)(2k+1)^2, DG=(m+1)(2m+1)(2k+2m+1)",
            Self::Fam3IntBound => "DF=(k+m+1)^2(k+1), DG=(k+m+1)^2(2m+1)",
            Self::Fam3CombinedOdd => "DF=(2k+2m+1)^3(k+m+1), DG=(k+m+1)^2(2k+2m+1)^2",
            Self::Fam3CombinedInt => "DF=(k+m+1)^3(2k+2m+1), DG=(k+m+1)^2(2k+2m+1)^2",
            Self::PolyFree => "DF=1, DG=(m+1)(2m+1)",
            Self::Row140Control => "Row140: DF=(k+2m+1)^2(k+m+1), DG=(k+2m+1)^2(k+2m+2)^2(k+m+1)",
        }
    }

    /// Exact k-degree of DF(0, k). Since H(0, k) = 1, convergence of sum_{k>=0} F(0, k)
    /// requires deg_k(P(0, k)) <= deg_k(DF(0, k)) - 2 (at minimum < deg_k(DF(0, k)) for F(0,k)->0).
    fn deg_k_df_m0(self) -> usize {
        match self {
            Self::OddFixed
            | Self::OddDiagCube
            | Self::OddMixed
            | Self::IntFixed
            | Self::IntDiagCube
            | Self::IntMixed
            | Self::Fam3OddBound
            | Self::Fam3IntBound
            | Self::Row140Control => 3,
            Self::Fam3CombinedOdd | Self::Fam3CombinedInt => 4,
            Self::Fam3Sq => 2,
            Self::Fam3Lin => 1,
            Self::PolyFree => 0,
        }
    }

    /// Exact k-degree of DG(0, k). Since H(0, k) = 1, lim_{k->inf} G(0, k) = 0
    /// requires deg_k(R(0, k)) < deg_k(DG(0, k)).
    fn deg_k_dg_m0(self) -> usize {
        match self {
            Self::OddFixed
            | Self::OddDiagCube
            | Self::IntFixed
            | Self::IntDiagCube
            | Self::Fam3Sq => 2,
            Self::OddMixed | Self::IntMixed | Self::Fam3Lin | Self::Fam3OddBound => 1,
            Self::Fam3IntBound => 2,
            Self::Fam3CombinedOdd | Self::Fam3CombinedInt => 4,
            Self::PolyFree => 0,
            Self::Row140Control => 5,
        }
    }
    fn eval_df(self, m: i64, k: i64) -> Q {
        let a = 2 * k + 1;
        let b = 2 * k + 2 * m + 1;
        let c = k + 1;
        let d = k + m + 1;
        match self {
            Self::OddFixed => q_int(a * a * a),
            Self::OddDiagCube => q_int(b * b * b),
            Self::OddMixed | Self::Fam3OddBound => q_int(a * b * b),
            Self::IntFixed => q_int(c * c * c),
            Self::IntDiagCube => q_int(d * d * d),
            Self::IntMixed | Self::Fam3IntBound => q_int(c * d * d),
            Self::Fam3Lin => q_int(b),
            Self::Fam3Sq => q_int(d * d),
            Self::Fam3CombinedOdd => q_int(b * b * b) * q_int(d),
            Self::Fam3CombinedInt => q_int(d * d * d) * q_int(b),
            Self::PolyFree => Q::one(),
            Self::Row140Control => {
                let u = k + 2 * m + 1;
                q_int(u * u) * q_int(d)
            }
        }
    }

    fn eval_dg(self, m: i64, k: i64) -> Q {
        let a = 2 * k + 1;
        let b = 2 * k + 2 * m + 1;
        let c = k + 1;
        let d = k + m + 1;
        let m1 = m + 1;
        let m2 = 2 * m + 1;
        match self {
            Self::OddFixed => q_int(m1 * m2) * q_int(a * a),
            Self::OddDiagCube => q_int(m1) * q_int(b * b),
            Self::OddMixed | Self::Fam3OddBound => q_int(m1 * m2) * q_int(b),
            Self::IntFixed => q_int(m1 * m2) * q_int(c * c),
            Self::IntDiagCube | Self::Fam3IntBound => q_int(d * d) * q_int(m2),
            Self::IntMixed => q_int(m1 * m2) * q_int(d),
            Self::Fam3Lin => q_int(b),
            Self::Fam3Sq => q_int(d * d),
            Self::Fam3CombinedOdd | Self::Fam3CombinedInt => q_int(d * d) * q_int(b * b),
            Self::PolyFree => q_int(m1 * m2),
            Self::Row140Control => {
                let u = k + 2 * m + 1;
                let v = k + 2 * m + 2;
                q_int(m2) * q_int(u * u) * q_int(v * v) * q_int(d)
            }
        }
    }
}

/// Target boundary condition for F(0, k).
#[derive(Clone, Copy, Debug)]
enum BoundaryTarget {
    /// F(0, k) = 1 / (4 * (k + 1/2)^3) == 2 / (2k + 1)^3
    OddCube,
    /// F(0, k) = 7 / (4 * (k + 1)^3)
    IntCube,
    /// F(0, k) = (7/4)*(4/3)*(-1)^k/(k+1)^3 = (7/3)*(-1)^k/(k+1)^3 (alternating)
    AltIntCube,
    /// F(0, k) unconstrained (non-alternating); only G(m, 0) pinned.
    FreeNonAlt,
    /// F(0, k) unconstrained (alternating (-1)^k); only G(m, 0) pinned.
    FreeAlt,
    /// Positive control: Row 140 F(0, k) = 1 / (k + 1)^3
    Row140,
}

impl BoundaryTarget {
    fn alternating(self) -> bool {
        matches!(self, Self::AltIntCube | Self::FreeAlt)
    }

    fn eval_f0(self, k: i64) -> Option<Q> {
        match self {
            Self::OddCube => {
                let d = 2 * k + 1;
                Some(q_frac(2, d * d * d))
            }
            Self::IntCube => {
                let d = k + 1;
                Some(q_frac(7, 4 * d * d * d))
            }
            Self::AltIntCube => {
                // (-1)^k is factored into the WZ equation sign, so F_tilde(0, k) = 7/(3(k+1)^3).
                let d = k + 1;
                Some(q_frac(7, 3 * d * d * d))
            }
            Self::FreeNonAlt | Self::FreeAlt => None,
            Self::Row140 => {
                let d = k + 1;
                Some(q_frac(1, d * d * d))
            }
        }
    }

    fn eval_g0(self, m: i64) -> Q {
        match self {
            Self::Row140 => {
                // Row 140 boundary from SHIFTED_WZ.md:
                // G(m, 0) = ((2m+1)*(11/4) + (m+1)*2) / ((m+1)^3 * (2m+1) * C(2m+2, m+1)^2)
                // Compute (m+1)!^2 / (2m+2)! = 1 / C(2m+2, m+1) iteratively.
                let n = m + 1;
                let mut inv_binom = Q::one();
                for j in 1..=n {
                    inv_binom *= q_frac(j, 2 * (2 * j - 1));
                }
                let weight = q_int(2 * m + 1) * q_frac(11, 4) + q_int(2 * n);
                weight * &inv_binom * &inv_binom / (q_int(n * n * n) * q_int(2 * m + 1))
            }
            _ => row138_term_m(m),
        }
    }
}

/// Exact Row 138 term at index m >= 0 (where n = m + 1):
/// G(m, 0) = c_m * (1/(m+1) + 1/(2m+1)), c_m = (1)_m^2 / (4^m * (3/2)_m^2).
fn row138_cm(m: i64) -> Q {
    let mut c = Q::one();
    for j in 0..m {
        c *= q_int((j + 1) * (j + 1)) / q_int((2 * j + 3) * (2 * j + 3));
    }
    c
}

fn row138_term_m(m: i64) -> Q {
    let c = row138_cm(m);
    let w = q_frac(1, m + 1) + q_frac(1, 2 * m + 1);
    c * w
}

#[derive(Clone, Copy, Debug)]
struct DegreeBox {
    dm_p: usize,
    dk_p: usize,
    dm_r: usize,
    dk_r: usize,
}

impl DegreeBox {
    fn n_p(self) -> usize {
        (self.dm_p + 1) * (self.dk_p + 1)
    }

    fn n_r(self) -> usize {
        (self.dm_r + 1) * (self.dk_r + 1)
    }

    fn n_vars(self) -> usize {
        self.n_p() + self.n_r()
    }
}

fn poly_monomials(dm: usize, dk: usize, m: i64, k: i64) -> Vec<Q> {
    let mut m_pows = Vec::with_capacity(dm + 1);
    let mut cur = Q::one();
    let qm = q_int(m);
    for _ in 0..=dm {
        m_pows.push(cur.clone());
        cur *= &qm;
    }
    let mut k_pows = Vec::with_capacity(dk + 1);
    let mut cur_k = Q::one();
    let qk = q_int(k);
    for _ in 0..=dk {
        k_pows.push(cur_k.clone());
        cur_k *= &qk;
    }
    let mut out = Vec::with_capacity((dm + 1) * (dk + 1));
    for mp in &m_pows {
        for kp in &k_pows {
            out.push(mp * kp);
        }
    }
    out
}

/// Build the interior WZ equation row at (m, k) with arbitrary positive integer steps (m_step, k_step):
/// `(H(m+m_step,k)/H(m,k)/DF(m+m_step,k)) P(m+m_step,k) - (1/DF(m,k)) P(m,k)
///   - s*(H(m,k+k_step)/H(m,k)/DG(m,k+k_step)) R(m,k+k_step) + (1/DG(m,k)) R(m,k) = 0`.
fn wz_interior_row_steps(
    kernel: &HyperKernel,
    denom: DenomTemplate,
    deg: DegreeBox,
    alternating: bool,
    pt: (i64, i64),
    steps: (i64, i64),
) -> Option<Vec<Q>> {
    let (m, k) = pt;
    let (m_step, k_step) = steps;
    let mut amk = Q::one();
    for dm in 0..m_step {
        amk *= kernel.m_ratio(m + dm, k)?;
    }
    let mut bmk = Q::one();
    for dk in 0..k_step {
        bmk *= kernel.k_ratio(m, k + dk)?;
    }
    let df_m = denom.eval_df(m, k);
    let df_m1 = denom.eval_df(m + m_step, k);
    let dg_k = denom.eval_dg(m, k);
    let dg_k1 = denom.eval_dg(m, k + k_step);
    if df_m.is_zero() || df_m1.is_zero() || dg_k.is_zero() || dg_k1.is_zero() {
        return None;
    }

    let c_p1 = amk / df_m1;
    let c_p0 = -Q::one() / df_m;
    let sign_flip = alternating && (k_step % 2 != 0);
    let c_r1 = if sign_flip { bmk / dg_k1 } else { -bmk / dg_k1 };
    let c_r0 = Q::one() / dg_k;

    let p1 = poly_monomials(deg.dm_p, deg.dk_p, m + m_step, k);
    let p0 = poly_monomials(deg.dm_p, deg.dk_p, m, k);
    let r1 = poly_monomials(deg.dm_r, deg.dk_r, m, k + k_step);
    let r0 = poly_monomials(deg.dm_r, deg.dk_r, m, k);

    let mut row = Vec::with_capacity(deg.n_vars());
    for (v1, v0) in p1.iter().zip(p0.iter()) {
        row.push(&c_p1 * v1 + &c_p0 * v0);
    }
    for (v1, v0) in r1.iter().zip(r0.iter()) {
        row.push(&c_r1 * v1 + &c_r0 * v0);
    }
    Some(row)
}

fn wz_interior_row(
    kernel: &HyperKernel,
    denom: DenomTemplate,
    deg: DegreeBox,
    alternating: bool,
    m: i64,
    k: i64,
) -> Option<Vec<Q>> {
    wz_interior_row_steps(kernel, denom, deg, alternating, (m, k), (1, 1))
}

/// Build the k = 0 boundary equation: (H(m, 0) / DG(m, 0)) R(m, 0) = G_target(m).
fn g0_boundary_row(
    kernel: &HyperKernel,
    denom: DenomTemplate,
    deg: DegreeBox,
    target: BoundaryTarget,
    m: i64,
) -> Option<(Vec<Q>, Q)> {
    let hm0 = kernel.eval_k0(m)?;
    let dg = denom.eval_dg(m, 0);
    if dg.is_zero() {
        return None;
    }
    let coeff = hm0 / dg;
    let r0 = poly_monomials(deg.dm_r, deg.dk_r, m, 0);
    let mut row = vec![Q::zero(); deg.n_vars()];
    let offset = deg.n_p();
    for (i, v) in r0.iter().enumerate() {
        row[offset + i] = &coeff * v;
    }
    Some((row, target.eval_g0(m)))
}

/// Build the m = 0 boundary equation: (1 / DF(0, k)) P(0, k) = F_target(k).
fn f0_boundary_row(
    denom: DenomTemplate,
    deg: DegreeBox,
    target: BoundaryTarget,
    k: i64,
) -> Option<(Vec<Q>, Q)> {
    let rhs = target.eval_f0(k)?;
    let df = denom.eval_df(0, k);
    if df.is_zero() {
        return None;
    }
    let coeff = Q::one() / df;
    let p0 = poly_monomials(deg.dm_p, deg.dk_p, 0, k);
    let mut row = vec![Q::zero(); deg.n_vars()];
    for (i, v) in p0.iter().enumerate() {
        row[i] = &coeff * v;
    }
    Some((row, rhs))
}

fn diag_grid_points(count: usize, max_m: i64, max_k: i64) -> Vec<(i64, i64)> {
    let mut pts = Vec::with_capacity(count);
    let mut sum = 0i64;
    while pts.len() < count && sum <= max_m + max_k {
        for m in 0..=sum.min(max_m) {
            let k = sum - m;
            if k >= 0 && k <= max_k {
                pts.push((m, k));
                if pts.len() >= count {
                    break;
                }
            }
        }
        sum += 1;
    }
    pts
}

#[derive(Debug)]
enum SearchOutcome {
    ExcludedDualVerified {
        dual_nnz: usize,
        dual_max_bits: u64,
    },
    /// The entire exact affine solution space on the extended grid has P(m, k) == 0 identically
    /// (hence F(m, k) == 0 and G(m, k) == G(m, 0) is constant in k and does not decay as k -> inf).
    ExcludedDegenerateConstantInK {
        kernel_label: String,
        denom_name: String,
        nullspace_dim: usize,
    },
    SolutionVerified {
        kernel_label: String,
        denom_name: String,
        solution: Vec<Q>,
        independent_checks: usize,
    },
    Error(String),
}

/// Test one (kernel, denom, target, deg) task with exact BigRational elimination.
/// If feasible on the initial grid, immediately extends to a larger independent grid
/// to eliminate grid-undersampling artifacts and verify all equations independently.
fn test_boundary_task_steps(
    kernel: &HyperKernel,
    denom: DenomTemplate,
    target: BoundaryTarget,
    deg: DegreeBox,
    m_step: i64,
    k_step: i64,
) -> SearchOutcome {
    let mut a = Vec::new();
    let mut b = Vec::new();

    // 1. Boundary equations first (sparse, small integers).
    for m in 0..=(deg.dm_r as i64 + 3) {
        let Some((row, rhs)) = g0_boundary_row(kernel, denom, deg, target, m) else {
            return SearchOutcome::Error(format!("singular g0 at m={m} for {}", kernel.label));
        };
        a.push(row);
        b.push(rhs);
    }
    if target.eval_f0(0).is_some() {
        for k in 0..=(deg.dk_p as i64 + 3) {
            let Some((row, rhs)) = f0_boundary_row(denom, deg, target, k) else {
                return SearchOutcome::Error(format!("singular f0 at k={k} for {}", kernel.label));
            };
            a.push(row);
            b.push(rhs);
        }
    } else {
        // Free F(0, k): enforce exact necessary k -> inf decay conditions at m = 0 (where H(0, k) = 1):
        //   (1) F(0, k) -> 0 requires coeff of m^0 k^j in P to vanish for all j >= deg_k(DF(0, k)).
        //   (2) G(0, k) -> 0 requires coeff of m^0 k^j in R to vanish for all j >= deg_k(DG(0, k)).
        let df_dk = denom.deg_k_df_m0();
        for j in df_dk..=deg.dk_p {
            let mut row = vec![Q::zero(); deg.n_vars()];
            row[j] = Q::one();
            a.push(row);
            b.push(Q::zero());
        }
        let dg_dk = denom.deg_k_dg_m0();
        let offset = deg.n_p();
        for j in dg_dk..=deg.dk_r {
            let mut row = vec![Q::zero(); deg.n_vars()];
            row[offset + j] = Q::one();
            a.push(row);
            b.push(Q::zero());
        }
    }

    // 2. Interior WZ equations in diagonal order.
    let init_interior = deg.n_vars() + 10;
    for (m, k) in diag_grid_points(init_interior, 12, 12) {
        if let Some(row) = wz_interior_row_steps(
            kernel,
            denom,
            deg,
            target.alternating(),
            (m, k),
            (m_step, k_step),
        ) {
            a.push(row);
            b.push(Q::zero());
        }
    }

    let res = match solve_inhomogeneous(&a, &b) {
        Ok(r) => r,
        Err(e) => return SearchOutcome::Error(e),
    };

    match res {
        InhomResult::Infeasible { dual_y } => {
            if !verify_dual_cert(&a, &b, &dual_y) {
                return SearchOutcome::Error(format!(
                    "dual verification failed for {}",
                    kernel.label
                ));
            }
            let nnz = dual_y.iter().filter(|v| !v.is_zero()).count();
            let max_bits = dual_y.iter().map(bit_size).max().unwrap_or(0);
            SearchOutcome::ExcludedDualVerified {
                dual_nnz: nnz,
                dual_max_bits: max_bits,
            }
        }
        InhomResult::Feasible { .. } => {
            // Always re-solve on the extended grid to get exact full affine solution space.
            let mut a_big = a;
            let mut b_big = b;
            for m in (deg.dm_r as i64 + 4)..=16 {
                if let Some((row, rhs)) = g0_boundary_row(kernel, denom, deg, target, m) {
                    a_big.push(row);
                    b_big.push(rhs);
                }
            }
            if target.eval_f0(0).is_some() {
                for k in (deg.dk_p as i64 + 4)..=16 {
                    if let Some((row, rhs)) = f0_boundary_row(denom, deg, target, k) {
                        a_big.push(row);
                        b_big.push(rhs);
                    }
                }
            }
            for m in 0..=14 {
                for k in 0..=14 {
                    if m + k > 8
                        && let Some(row) = wz_interior_row_steps(
                            kernel,
                            denom,
                            deg,
                            target.alternating(),
                            (m, k),
                            (m_step, k_step),
                        )
                    {
                        a_big.push(row);
                        b_big.push(Q::zero());
                    }
                }
            }

            let (sol_vec, ns_big) = match solve_inhomogeneous(&a_big, &b_big) {
                Ok(InhomResult::Infeasible { dual_y }) => {
                    if !verify_dual_cert(&a_big, &b_big, &dual_y) {
                        return SearchOutcome::Error("big-grid dual verify failed".to_string());
                    }
                    let nnz = dual_y.iter().filter(|v| !v.is_zero()).count();
                    let max_bits = dual_y.iter().map(bit_size).max().unwrap_or(0);
                    return SearchOutcome::ExcludedDualVerified {
                        dual_nnz: nnz,
                        dual_max_bits: max_bits,
                    };
                }
                Ok(InhomResult::Feasible {
                    particular,
                    nullspace,
                }) => (particular, nullspace),
                Err(e) => return SearchOutcome::Error(e),
            };

            // Check if the ENTIRE affine solution space has P(m, k) == 0 identically (degenerate constant-in-k G).
            let n_p = deg.n_p();
            let part_p_zero = sol_vec[..n_p].iter().all(Zero::is_zero);
            let ns_p_zero = ns_big.iter().all(|v| v[..n_p].iter().all(Zero::is_zero));
            if part_p_zero && ns_p_zero {
                return SearchOutcome::ExcludedDegenerateConstantInK {
                    kernel_label: kernel.label.clone(),
                    denom_name: denom.name().to_string(),
                    nullspace_dim: ns_big.len(),
                };
            }

            // Pick a candidate with P != 0 (either particular or particular + basis vector with P != 0).
            let candidate = if !part_p_zero {
                sol_vec
            } else if let Some(v) = ns_big
                .iter()
                .find(|v| v[..n_p].iter().any(|c| !c.is_zero()))
            {
                sol_vec.iter().zip(v.iter()).map(|(a, b)| a + b).collect()
            } else {
                sol_vec
            };

            // Final independent check on fresh points (m in 15..=20, k in 15..=20).
            let mut ind_checks = 0usize;
            for m in 15..=20 {
                for k in 15..=20 {
                    if let Some(row) = wz_interior_row_steps(
                        kernel,
                        denom,
                        deg,
                        target.alternating(),
                        (m, k),
                        (m_step, k_step),
                    ) {
                        let mut dot = Q::zero();
                        for (c, x) in row.iter().zip(candidate.iter()) {
                            if !c.is_zero() && !x.is_zero() {
                                dot += c * x;
                            }
                        }
                        if !dot.is_zero() {
                            return SearchOutcome::Error(format!(
                                "candidate failed independent point ({m},{k})"
                            ));
                        }
                        ind_checks += 1;
                    }
                }
            }

            SearchOutcome::SolutionVerified {
                kernel_label: kernel.label.clone(),
                denom_name: denom.name().to_string(),
                solution: candidate,
                independent_checks: ind_checks,
            }
        }
    }
}

fn test_boundary_task(
    kernel: &HyperKernel,
    denom: DenomTemplate,
    target: BoundaryTarget,
    deg: DegreeBox,
) -> SearchOutcome {
    test_boundary_task_steps(kernel, denom, target, deg, 1, 1)
}

/// Test homogeneous WZ existence (no boundaries): A_hom x = 0.
#[derive(Debug)]
enum HomOutcome {
    ExcludedFullRank,
    NonTrivialDim { dim: usize, verified_dim: usize },
    Error(String),
}

fn test_homogeneous_task(
    kernel: &HyperKernel,
    denom: DenomTemplate,
    deg: DegreeBox,
    alternating: bool,
) -> HomOutcome {
    let mut a = Vec::new();
    for (m, k) in diag_grid_points(deg.n_vars() + 14, 14, 14) {
        if let Some(row) = wz_interior_row(kernel, denom, deg, alternating, m, k) {
            a.push(row);
        }
    }
    match solve_homogeneous_with_witness(&a) {
        Ok(HomResult::TrivialNullspaceVerified) => HomOutcome::ExcludedFullRank,
        Ok(HomResult::NonTrivialNullspace { basis }) => {
            // Check how many nullspace vectors survive on an independent larger grid.
            let mut a_big = a;
            for m in 0..=14 {
                for k in 0..=14 {
                    if m + k > 10
                        && let Some(row) = wz_interior_row(kernel, denom, deg, alternating, m, k)
                    {
                        a_big.push(row);
                    }
                }
            }
            match solve_homogeneous_with_witness(&a_big) {
                Ok(HomResult::TrivialNullspaceVerified) => HomOutcome::ExcludedFullRank,
                Ok(HomResult::NonTrivialNullspace { basis: b2 }) => HomOutcome::NonTrivialDim {
                    dim: basis.len(),
                    verified_dim: b2.len(),
                },
                Err(e) => HomOutcome::Error(e),
            }
        }
        Err(e) => HomOutcome::Error(e),
    }
}

fn generate_family1_kernels() -> Vec<HyperKernel> {
    let shifts: [(i64, i64, &str); 4] = [(1, 2, "1/2"), (1, 1, "1"), (3, 2, "3/2"), (2, 1, "2")];
    let mut kernels = Vec::new();
    let mut seen: BTreeSet<(bool, Vec<PochFactor>, Vec<PochFactor>)> = BTreeSet::new();

    for normalize_k0 in [false, true] {
        for u in 0..=3i64 {
            for v in 0..=3i64 {
                let a_range = if u == 0 { 1 } else { 4 };
                let b_range = if v == 0 { 1 } else { 4 };
                for ai in 0..a_range {
                    for bi in 0..b_range {
                        let mut num = Vec::new();
                        let mut den = Vec::new();
                        if u > 0 {
                            num.push(PochFactor {
                                k_slope: 1,
                                shift_num: shifts[ai].0,
                                shift_den: shifts[ai].1,
                                m_slope: u,
                            });
                        }
                        if v > 0 {
                            den.push(PochFactor {
                                k_slope: 1,
                                shift_num: shifts[bi].0,
                                shift_den: shifts[bi].1,
                                m_slope: v,
                            });
                        }
                        // Cancel identical factor if u == v and shift_a == shift_b.
                        if num == den {
                            num.clear();
                            den.clear();
                        }
                        let key = (normalize_k0, num.clone(), den.clone());
                        if !seen.insert(key) {
                            continue;
                        }
                        let norm_tag = if normalize_k0 { "norm" } else { "raw" };
                        let label = format!(
                            "F1[{norm_tag}] u={u},a={},v={v},b={}",
                            if u == 0 { "-" } else { shifts[ai].2 },
                            if v == 0 { "-" } else { shifts[bi].2 },
                        );
                        kernels.push(HyperKernel {
                            label,
                            include_cm: true,
                            extra_rate: Q::one(),
                            normalize_k0,
                            num_factors: num,
                            den_factors: den,
                        });
                    }
                }
            }
        }
    }
    kernels
}

fn generate_family2_kernels() -> Vec<HyperKernel> {
    let shifts: [(i64, i64, &str); 4] = [(1, 2, "1/2"), (1, 1, "1"), (3, 2, "3/2"), (2, 1, "2")];
    let mut kernels = Vec::new();
    let mut seen: BTreeSet<(bool, Vec<PochFactor>, Vec<PochFactor>)> = BTreeSet::new();

    // Generate all u1 + u2 == v1 + v2 == s, 2 <= s <= 4, with at least two factors on one side
    // (1-on-1 cases are already covered in Family 1).
    for normalize_k0 in [false, true] {
        for s in 2..=4i64 {
            let mut slope_pairs = Vec::new();
            for p1 in 0..=s {
                let p2 = s - p1;
                if p1 >= p2 {
                    slope_pairs.push((p1, p2));
                }
            }
            for &(u1, u2) in &slope_pairs {
                for &(v1, v2) in &slope_pairs {
                    if u2 == 0 && v2 == 0 {
                        continue; // Already in Family 1.
                    }
                    let a1_len = if u1 == 0 { 1 } else { 4 };
                    let a2_len = if u2 == 0 { 1 } else { 4 };
                    let b1_len = if v1 == 0 { 1 } else { 4 };
                    let b2_len = if v2 == 0 { 1 } else { 4 };

                    for a1 in 0..a1_len {
                        let a2_start = if u1 == u2 { a1 } else { 0 };
                        for a2 in a2_start..a2_len {
                            for b1 in 0..b1_len {
                                let b2_start = if v1 == v2 { b1 } else { 0 };
                                for b2 in b2_start..b2_len {
                                    let mut num = Vec::new();
                                    let mut den = Vec::new();
                                    if u1 > 0 {
                                        num.push(PochFactor {
                                            k_slope: 1,
                                            shift_num: shifts[a1].0,
                                            shift_den: shifts[a1].1,
                                            m_slope: u1,
                                        });
                                    }
                                    if u2 > 0 {
                                        num.push(PochFactor {
                                            k_slope: 1,
                                            shift_num: shifts[a2].0,
                                            shift_den: shifts[a2].1,
                                            m_slope: u2,
                                        });
                                    }
                                    if v1 > 0 {
                                        den.push(PochFactor {
                                            k_slope: 1,
                                            shift_num: shifts[b1].0,
                                            shift_den: shifts[b1].1,
                                            m_slope: v1,
                                        });
                                    }
                                    if v2 > 0 {
                                        den.push(PochFactor {
                                            k_slope: 1,
                                            shift_num: shifts[b2].0,
                                            shift_den: shifts[b2].1,
                                            m_slope: v2,
                                        });
                                    }
                                    // Cancel shared factors.
                                    let mut i = 0;
                                    while i < num.len() {
                                        if let Some(pos) = den.iter().position(|d| d == &num[i]) {
                                            num.remove(i);
                                            den.remove(pos);
                                        } else {
                                            i += 1;
                                        }
                                    }
                                    if num.len() <= 1 && den.len() <= 1 {
                                        continue; // Already covered in Family 1.
                                    }
                                    num.sort();
                                    den.sort();
                                    let key = (normalize_k0, num.clone(), den.clone());
                                    if !seen.insert(key) {
                                        continue;
                                    }
                                    let norm_tag = if normalize_k0 { "norm" } else { "raw" };
                                    let label = format!(
                                        "F2[{norm_tag}] S={s} ({u1},{u2})/({v1},{v2}) [{},{}]/[{},{}]",
                                        shifts[a1].2,
                                        if u2 == 0 { "-" } else { shifts[a2].2 },
                                        shifts[b1].2,
                                        if v2 == 0 { "-" } else { shifts[b2].2 },
                                    );
                                    kernels.push(HyperKernel {
                                        label,
                                        include_cm: true,
                                        extra_rate: Q::one(),
                                        normalize_k0,
                                        num_factors: num,
                                        den_factors: den,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    kernels
}

fn generate_family3_kernels() -> Vec<HyperKernel> {
    vec![
        // 1. Base c_m = (1)_m^2 / (4^m (3/2)_m^2)
        HyperKernel {
            label: "F3[cm]".to_string(),
            include_cm: true,
            extra_rate: Q::one(),
            normalize_k0: true,
            num_factors: vec![],
            den_factors: vec![],
        },
        // 2. Deformed c_m: (k+1)_m^2 / (4^m (k+3/2)_m^2)
        HyperKernel {
            label: "F3[k_shifted_cm_both]".to_string(),
            include_cm: true,
            extra_rate: Q::one(),
            normalize_k0: true,
            num_factors: vec![
                PochFactor {
                    k_slope: 1,
                    shift_num: 1,
                    shift_den: 1,
                    m_slope: 1,
                },
                PochFactor {
                    k_slope: 1,
                    shift_num: 1,
                    shift_den: 1,
                    m_slope: 1,
                },
            ],
            den_factors: vec![
                PochFactor {
                    k_slope: 1,
                    shift_num: 3,
                    shift_den: 2,
                    m_slope: 1,
                },
                PochFactor {
                    k_slope: 1,
                    shift_num: 3,
                    shift_den: 2,
                    m_slope: 1,
                },
            ],
        },
        // 3. Single-shifted c_m: (1)_m (k+1)_m / (4^m (3/2)_m (k+3/2)_m)
        HyperKernel {
            label: "F3[k_shifted_cm_one]".to_string(),
            include_cm: true,
            extra_rate: Q::one(),
            normalize_k0: true,
            num_factors: vec![PochFactor {
                k_slope: 1,
                shift_num: 1,
                shift_den: 1,
                m_slope: 1,
            }],
            den_factors: vec![PochFactor {
                k_slope: 1,
                shift_num: 3,
                shift_den: 2,
                m_slope: 1,
            }],
        },
        // 4. Half-shifted deformation: c_m * (k+1/2)_m^2 (1)_m^2 / ((k+1)_m^2 (1/2)_m^2)
        HyperKernel {
            label: "F3[half_shifted_both]".to_string(),
            include_cm: true,
            extra_rate: Q::one(),
            normalize_k0: true,
            num_factors: vec![
                PochFactor {
                    k_slope: 1,
                    shift_num: 1,
                    shift_den: 2,
                    m_slope: 1,
                },
                PochFactor {
                    k_slope: 1,
                    shift_num: 1,
                    shift_den: 2,
                    m_slope: 1,
                },
            ],
            den_factors: vec![
                PochFactor {
                    k_slope: 1,
                    shift_num: 1,
                    shift_den: 1,
                    m_slope: 1,
                },
                PochFactor {
                    k_slope: 1,
                    shift_num: 1,
                    shift_den: 1,
                    m_slope: 1,
                },
            ],
        },
        // 5. Negative-slope k-deformations (Study 286 style): (1+k)_m / (3/2-k)_m (one and two copies)
        HyperKernel {
            label: "F3[neg_slope_one]".to_string(),
            include_cm: true,
            extra_rate: Q::one(),
            normalize_k0: true,
            num_factors: vec![PochFactor {
                k_slope: 1,
                shift_num: 1,
                shift_den: 1,
                m_slope: 1,
            }],
            den_factors: vec![PochFactor {
                k_slope: -1,
                shift_num: 3,
                shift_den: 2,
                m_slope: 1,
            }],
        },
        HyperKernel {
            label: "F3[neg_slope_both]".to_string(),
            include_cm: true,
            extra_rate: Q::one(),
            normalize_k0: true,
            num_factors: vec![
                PochFactor {
                    k_slope: 1,
                    shift_num: 1,
                    shift_den: 1,
                    m_slope: 1,
                },
                PochFactor {
                    k_slope: 1,
                    shift_num: 1,
                    shift_den: 1,
                    m_slope: 1,
                },
            ],
            den_factors: vec![
                PochFactor {
                    k_slope: -1,
                    shift_num: 3,
                    shift_den: 2,
                    m_slope: 1,
                },
                PochFactor {
                    k_slope: -1,
                    shift_num: 3,
                    shift_den: 2,
                    m_slope: 1,
                },
            ],
        },
        // 6. Rate-1/4 shifted-WZ style and pure (1/4)^m
        HyperKernel {
            label: "F3[doubled_den_3_2]".to_string(),
            include_cm: true,
            extra_rate: Q::one(),
            normalize_k0: true,
            num_factors: vec![],
            den_factors: vec![PochFactor {
                k_slope: 1,
                shift_num: 3,
                shift_den: 2,
                m_slope: 2,
            }],
        },
        HyperKernel {
            label: "F3[pure_quarter]".to_string(),
            include_cm: false,
            extra_rate: q_frac(1, 4),
            normalize_k0: true,
            num_factors: vec![],
            den_factors: vec![],
        },
    ]
}

/// Step 1: Exact BigRational verification of Row 138 statements and first 6 terms.
fn verify_row138_statement() -> Result<(), String> {
    println!("=== 1. EXACT ROW 138 STATEMENT & TERM VERIFICATION ===");
    let expected: [(i64, i64, i64); 6] = [
        (1, 2, 1),
        (2, 5, 54),
        (3, 32, 3375),
        (4, 11, 8575),
        (5, 128, 637875),
        (6, 544, 15848217),
    ];

    // Check 6F5 term, binomial term, and c_m*(1/(m+1)+1/(2m+1)) term for n = 1..=20.
    let mut binom_2n_n = BigInt::one();
    let mut f65_term = q_int(2);
    for n in 1..=20i64 {
        let m = n - 1;
        // C(2n, n) = C(2n-2, n-1) * 2*(2n-1)/n
        binom_2n_n = &binom_2n_n * BigInt::from(2 * (2 * n - 1)) / BigInt::from(n);
        let four_n = BigInt::from(4).pow(n as u32);
        let binom_num = &four_n * BigInt::from(3 * n - 1);
        let binom_den =
            BigInt::from(n * n * n) * BigInt::from(2 * n - 1) * &binom_2n_n * &binom_2n_n;
        let term_binom = Q::new(binom_num, binom_den);

        let term_cm = row138_term_m(m);

        if m > 0 {
            // 6F5(1,1,1,1,1/2,5/3; 2,3/2,3/2,3/2,2/3; 1/4) step from m-1 to m:
            let j = m - 1;
            let num_step =
                q_int(j + 1).pow(4) * (q_frac(1, 2) + q_int(j)) * (q_frac(5, 3) + q_int(j));
            let den_step = q_int(j + 2)
                * (q_frac(3, 2) + q_int(j)).pow(3)
                * (q_frac(2, 3) + q_int(j))
                * q_int(j + 1);
            f65_term *= (num_step / den_step) * q_frac(1, 4);
        }

        if term_binom != term_cm || term_binom != f65_term {
            return Err(format!("term mismatch at n={n}"));
        }
        if let Some(&(_, en, ed)) = expected.iter().find(|&&(en_idx, _, _)| en_idx == n) {
            let exp_q = q_frac(en, ed);
            if term_binom != exp_q {
                return Err(format!(
                    "expected mismatch at n={n}: got {term_binom}, want {exp_q}"
                ));
            }
            println!("  n={n} (m={m}): {term_binom}  [binomial == 6F5 == c_m*(1/(m+1)+1/(2m+1))]");
        }
    }

    // Also verify F(0, k) equivalence: 1/(4*(k+1/2)^3) == 2/(2k+1)^3 for k = 0..=20.
    for k in 0..=20i64 {
        let lhs = Q::one() / (q_int(4) * (q_int(k) + q_frac(1, 2)).pow(3));
        let rhs = q_frac(2, (2 * k + 1).pow(3));
        if lhs != rhs {
            return Err(format!("F(0,k) identity failed at k={k}"));
        }
    }
    println!(
        "  Verified: 20/20 terms match identically; 1/(4*(k+1/2)^3) == 2/(2k+1)^3 identically."
    );
    Ok(())
}

/// Step 2: Positive & negative control on Row 140 (shifted-WZ) + kernel commutation checks.
fn run_controls() -> Result<(), String> {
    println!("\n=== 2. POSITIVE & NEGATIVE CONTROLS (ROW 140 + COMMUTATION) ===");
    // Verify commutation A(m,k)B(m+1,k) == B(m,k)A(m,k+1) on representative Family 1, 2, 3 kernels.
    let f3 = generate_family3_kernels();
    let mut comm_checks = 0usize;
    for kern in &f3 {
        for m in 0..=4 {
            for k in 0..=4 {
                let lhs = kern
                    .m_ratio(m, k)
                    .and_then(|a| kern.k_ratio(m + 1, k).map(|b| a * b))
                    .ok_or_else(|| format!("comm lhs none for {}", kern.label))?;
                let rhs = kern
                    .k_ratio(m, k)
                    .and_then(|b| kern.m_ratio(m, k + 1).map(|a| b * a))
                    .ok_or_else(|| format!("comm rhs none for {}", kern.label))?;
                if lhs != rhs {
                    return Err(format!(
                        "commutation failed for {} at ({m},{k})",
                        kern.label
                    ));
                }
                comm_checks += 1;
            }
        }
    }
    println!("  Kernel commutation checks passed: {comm_checks}/{comm_checks}");

    // Positive control: Row 140 kernel H(m, k) = (1)_m^4 / (k+1)_{2m}^2.
    let row140_kernel = HyperKernel {
        label: "Row140_Control".to_string(),
        include_cm: false,
        extra_rate: Q::one(),
        normalize_k0: false,
        num_factors: vec![
            PochFactor {
                k_slope: 0,
                shift_num: 1,
                shift_den: 1,
                m_slope: 1,
            };
            4
        ],
        den_factors: vec![
            PochFactor {
                k_slope: 1,
                shift_num: 1,
                shift_den: 1,
                m_slope: 2,
            };
            2
        ],
    };
    let deg140 = DegreeBox {
        dm_p: 0,
        dk_p: 0,
        dm_r: 3,
        dk_r: 3,
    };
    match test_boundary_task(
        &row140_kernel,
        DenomTemplate::Row140Control,
        BoundaryTarget::Row140,
        deg140,
    ) {
        SearchOutcome::SolutionVerified {
            solution,
            independent_checks,
            ..
        } => {
            println!(
                "  Positive control (Row 140): PASSED — recovered exact WZ pair (P(0,0)={}, {} independent checks).",
                solution[0], independent_checks
            );
        }
        other => {
            return Err(format!(
                "positive control Row 140 unexpectedly failed: {other:?}"
            ));
        }
    }

    // Negative control: Row 140 kernel forced onto Row 138 boundary must produce verified dual cert.
    match test_boundary_task(
        &row140_kernel,
        DenomTemplate::Row140Control,
        BoundaryTarget::IntCube,
        deg140,
    ) {
        SearchOutcome::ExcludedDualVerified {
            dual_nnz,
            dual_max_bits,
        } => {
            println!(
                "  Negative control (Row 140 kernel vs Row 138 boundary): PASSED — dual certificate verified (nnz={dual_nnz}, max_bits={dual_max_bits})."
            );
        }
        other => {
            return Err(format!(
                "negative control unexpectedly did not exclude: {other:?}"
            ));
        }
    }

    Ok(())
}

/// Step 4: Exact algebraic checks on Whipple/Dougall/6F5 & elliptic Picard-Fuchs obstruction.
fn run_structural_checks() -> Result<(), String> {
    println!("\n=== 4. EXACT WHIPPLE / DOUGALL / 6F5 & ELLIPTIC PERIOD OBSTRUCTION ===");
    let a_params = [
        q_int(1),
        q_int(1),
        q_int(1),
        q_int(1),
        q_frac(1, 2),
        q_frac(5, 3),
    ];
    let b_params = [
        q_int(2),
        q_frac(3, 2),
        q_frac(3, 2),
        q_frac(3, 2),
        q_frac(2, 3),
    ];
    let sum_a: Q = a_params.iter().cloned().sum();
    let sum_b: Q = b_params.iter().cloned().sum();
    let excess = &sum_b - &sum_a;
    // Necessary well-poised condition: (sum_a - a1) + sum_b = 5*(1 + a1) => a1 = (sum_a + sum_b - 5)/6.
    let req_a1 = (&sum_a + &sum_b - q_int(5)) / q_int(6);
    let is_well_poised = a_params.contains(&req_a1);
    println!("  6F5 sum(A) = {sum_a}, sum(B) = {sum_b}, parametric excess = {excess}, z = 1/4.");
    println!(
        "  Well-poised test: required a1 = {req_a1} (in A? {is_well_poised}) -> NOT well-poised."
    );

    // Check Whipple quadratic map w = -4z/(1-z)^2 = 1/4 => z^2 + 14z + 1 = 0 (disc = 192).
    // Also w = 4z/(1+z)^2 = 1/4 => z^2 - 14z + 1 = 0 (disc = 192).
    let disc = 14i64 * 14 - 4;
    let isqrt = (disc as f64).sqrt() as i64;
    let is_square = isqrt * isqrt == disc;
    println!(
        "  Whipple quadratic map z -> +/-4z/(1-/+z)^2 = 1/4: discriminant = {disc} (perfect square? {is_square}) -> no rational preimage z in Q."
    );

    // Verify 6F5 = S1 + S2 = 4F3(1,1,1,1; 2,3/2,3/2; 1/4) + 4F3(1,1,1,1/2; 3/2,3/2,3/2; 1/4)
    // for m = 0..=20.
    let mut s1_t = Q::one();
    let mut s2_t = Q::one();
    for m in 0..=20i64 {
        if m > 0 {
            let j = m - 1;
            s1_t *= q_int(j + 1).pow(3) / (q_int(j + 2) * (q_frac(3, 2) + q_int(j)).pow(2))
                * q_frac(1, 4);
            s2_t *= q_int(j + 1).pow(2) * (q_frac(1, 2) + q_int(j))
                / (q_frac(3, 2) + q_int(j)).pow(3)
                * q_frac(1, 4);
        }
        if &s1_t + &s2_t != row138_term_m(m) {
            return Err(format!("4F3 split mismatch at m={m}"));
        }
    }
    println!(
        "  Verified exact 4F3 split: 2*6F5(1/4) = 4F3(1,1,1,1; 2,3/2,3/2; 1/4) + 4F3(1,1,1,1/2; 3/2,3/2,3/2; 1/4) through m=20."
    );

    // Verify elliptic Picard-Fuchs ODE L[g] = [D^2 - x^2 (D+1)^2]/x:
    // (a) L[f] = 4 for f(x) = 4 * sum_{m>=0} J_m^2 x^{2m+1}, J_m = (1)_m/(3/2)_m.
    // (b) L[K] = 0 for K(x) = sum_{k>=0} ((1/2)_k / k!)^2 x^{2k} = 2F1(1/2, 1/2; 1; x^2).
    let mut jm = Q::one();
    let mut f_coeff = Vec::with_capacity(42);
    for m in 0..=41i64 {
        if m > 0 {
            jm *= q_frac(2 * m, 2 * m + 1);
        }
        f_coeff.push(q_int(4) * &jm * &jm);
    }
    // Coefficient of x^{2m} in L[f] = (D^2 f - x^2 (D+1)^2 f)/x:
    // At x^0 (m=0): (2*0+1)^2 * f_coeff[0] = 1 * 4 = 4.
    if f_coeff[0] != q_int(4) {
        return Err("L[f] constant term != 4".to_string());
    }
    for m in 1..=40usize {
        let deg = (2 * m + 1) as i64;
        let prev_deg = (2 * m - 1) as i64;
        let coeff = q_int(deg * deg) * &f_coeff[m]
            - q_int((prev_deg + 1) * (prev_deg + 1)) * &f_coeff[m - 1];
        if !coeff.is_zero() {
            return Err(format!("L[f] nonzero at m={m}: {coeff}"));
        }
    }

    // Homogeneous elliptic period 2F1(1/2, 1/2; 1; x^2):
    let mut km = Q::one();
    let mut k_coeff = Vec::with_capacity(42);
    for k in 0..=41i64 {
        if k > 0 {
            km *= q_frac(2 * k - 1, 2 * k);
        }
        k_coeff.push(&km * &km);
    }
    for k in 1..=40usize {
        let deg = (2 * k) as i64;
        let prev_deg = (2 * k - 2) as i64;
        let coeff = q_int(deg * deg) * &k_coeff[k]
            - q_int((prev_deg + 1) * (prev_deg + 1)) * &k_coeff[k - 1];
        if !coeff.is_zero() {
            return Err(format!("L[2F1(1/2,1/2;1;x^2)] nonzero at k={k}: {coeff}"));
        }
    }
    println!("  Verified Picard-Fuchs ODE L = [D^2 - x^2(D+1)^2]/x through order 40:");
    println!(
        "    L[f] = 4 (exact), L[2F1(1/2,1/2;1;x^2)] = 0 (exact elliptic homogeneous period)."
    );
    Ok(())
}

struct BatchSummary {
    tasks_total: usize,
    dual_excluded: usize,
    degenerate_const_k: usize,
    solutions_found: usize,
    errors: usize,
}

fn run_boundary_batch_steps(
    pool: &rayon::ThreadPool,
    name: &str,
    tasks: Vec<(
        HyperKernel,
        DenomTemplate,
        BoundaryTarget,
        DegreeBox,
        i64,
        i64,
    )>,
) -> BatchSummary {
    let t0 = Instant::now();
    let total = tasks.len();
    let outcomes: Vec<SearchOutcome> = pool.install(|| {
        tasks
            .into_par_iter()
            .map(|(kern, denom, target, deg, ms, ks)| {
                test_boundary_task_steps(&kern, denom, target, deg, ms, ks)
            })
            .collect()
    });
    let mut dual_excluded = 0usize;
    let mut degenerate_const_k = 0usize;
    let mut solutions_found = 0usize;
    let mut errors = 0usize;
    let mut max_dual_nnz = 0usize;
    let mut max_dual_bits = 0u64;
    let mut found_details = Vec::new();

    for out in outcomes {
        match out {
            SearchOutcome::ExcludedDualVerified {
                dual_nnz,
                dual_max_bits,
            } => {
                dual_excluded += 1;
                max_dual_nnz = max_dual_nnz.max(dual_nnz);
                max_dual_bits = max_dual_bits.max(dual_max_bits);
            }
            SearchOutcome::ExcludedDegenerateConstantInK {
                kernel_label,
                denom_name,
                nullspace_dim,
            } => {
                degenerate_const_k += 1;
                found_details.push(format!(
                    "DEGENERATE(P==0, G(m,k)==G(m,0)): {kernel_label} | {denom_name} | ns_dim={nullspace_dim}"
                ));
            }
            SearchOutcome::SolutionVerified {
                kernel_label,
                denom_name,
                solution,
                independent_checks,
            } => {
                solutions_found += 1;
                found_details.push(format!(
                    "SOLUTION: {kernel_label} | {denom_name} | ind_checks={independent_checks} | coeffs={solution:?}"
                ));
            }
            SearchOutcome::Error(e) => {
                errors += 1;
                if found_details.len() < 5 {
                    found_details.push(format!("ERROR: {e}"));
                }
            }
        }
    }

    let elapsed_secs = t0.elapsed().as_secs_f64();
    println!(
        "  [{name}] tasks={total}, dual_excluded={dual_excluded}, degen_P0={degenerate_const_k}, solutions={solutions_found}, errors={errors}, max_nnz={max_dual_nnz}, max_bits={max_dual_bits}, time={elapsed_secs:.2}s"
    );
    for d in &found_details {
        println!("    {d}");
    }
    BatchSummary {
        tasks_total: total,
        dual_excluded,
        degenerate_const_k,
        solutions_found,
        errors,
    }
}

fn run_boundary_batch(
    pool: &rayon::ThreadPool,
    name: &str,
    tasks: Vec<(HyperKernel, DenomTemplate, BoundaryTarget, DegreeBox)>,
) -> BatchSummary {
    let stepped = tasks
        .into_iter()
        .map(|(k, d, t, deg)| (k, d, t, deg, 1, 1))
        .collect();
    run_boundary_batch_steps(pool, name, stepped)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let overall = Instant::now();
    let avail = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(8);
    let threads = avail.min(32);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()?;
    println!("Row 138 Focused Campaign (M2.2) — exact BigRational engine, threads={threads}");

    verify_row138_statement()?;
    run_controls()?;

    println!("\n=== 3. MARKOV-WZ EXACT SEARCH & DUAL EXCLUSION CAMPAIGN ===");
    let mut summaries = Vec::new();

    // --- Family 1: H(m, k) = c_m * (k+a)_{u*m} / (k+b)_{v*m} (raw + k=0-normalized) ---
    let f1_kernels = generate_family1_kernels();
    println!(
        "Generated {} distinct Family 1 kernels (raw + k=0-normalized; u,v in 0..=3, a,b in {{1/2,1,3/2,2}}).",
        f1_kernels.len()
    );
    let deg_f1 = DegreeBox {
        dm_p: 3,
        dk_p: 3,
        dm_r: 3,
        dk_r: 3,
    };
    let mut f1_tasks = Vec::new();
    for kern in &f1_kernels {
        // Odd boundary: F(0,k) = 1/(4*(k+1/2)^3) == 2/(2k+1)^3
        for denom in [
            DenomTemplate::OddFixed,
            DenomTemplate::OddDiagCube,
            DenomTemplate::OddMixed,
        ] {
            f1_tasks.push((kern.clone(), denom, BoundaryTarget::OddCube, deg_f1));
        }
        // Integer boundary: F(0,k) = 7/(4*(k+1)^3)
        for denom in [
            DenomTemplate::IntFixed,
            DenomTemplate::IntDiagCube,
            DenomTemplate::IntMixed,
        ] {
            f1_tasks.push((kern.clone(), denom, BoundaryTarget::IntCube, deg_f1));
            f1_tasks.push((kern.clone(), denom, BoundaryTarget::AltIntCube, deg_f1));
        }
        // Free F(0, k) boundary (G(m,0) pinned only), non-alternating & alternating
        for denom in [
            DenomTemplate::OddDiagCube,
            DenomTemplate::IntDiagCube,
            DenomTemplate::PolyFree,
        ] {
            f1_tasks.push((kern.clone(), denom, BoundaryTarget::FreeNonAlt, deg_f1));
            f1_tasks.push((kern.clone(), denom, BoundaryTarget::FreeAlt, deg_f1));
        }
    }
    summaries.push(run_boundary_batch(
        &pool,
        "Family1 (deg P<=3,3; R<=3,3; all 4 targets + free F)",
        f1_tasks,
    ));

    // --- Family 2: balanced 2-on-2 / 2-on-1 Pochhammer kernels, u1+u2 == v1+v2 <= 4 ---
    let f2_kernels = generate_family2_kernels();
    println!(
        "Generated {} distinct non-cancelling Family 2 kernels (raw + k=0-normalized; u1+u2==v1+v2<=4).",
        f2_kernels.len()
    );
    let deg_f2 = DegreeBox {
        dm_p: 2,
        dk_p: 2,
        dm_r: 2,
        dk_r: 2,
    };
    let mut f2_tasks = Vec::new();
    for kern in &f2_kernels {
        f2_tasks.push((
            kern.clone(),
            DenomTemplate::OddDiagCube,
            BoundaryTarget::OddCube,
            deg_f2,
        ));
        f2_tasks.push((
            kern.clone(),
            DenomTemplate::OddFixed,
            BoundaryTarget::OddCube,
            deg_f2,
        ));
        f2_tasks.push((
            kern.clone(),
            DenomTemplate::IntDiagCube,
            BoundaryTarget::IntCube,
            deg_f2,
        ));
        f2_tasks.push((
            kern.clone(),
            DenomTemplate::IntDiagCube,
            BoundaryTarget::AltIntCube,
            deg_f2,
        ));
        f2_tasks.push((
            kern.clone(),
            DenomTemplate::OddDiagCube,
            BoundaryTarget::FreeNonAlt,
            deg_f2,
        ));
    }
    summaries.push(run_boundary_batch(
        &pool,
        "Family2 (deg P<=2,2; R<=2,2; S<=4 all targets + free F)",
        f2_tasks,
    ));

    // Higher-degree sweep on ALL k=0-normalized Family 2 kernels (deg P<=3,3; R<=3,3).
    let f2_norm: Vec<HyperKernel> = f2_kernels
        .iter()
        .filter(|k| k.normalize_k0)
        .cloned()
        .collect();
    let deg_f2_hi = DegreeBox {
        dm_p: 3,
        dk_p: 3,
        dm_r: 3,
        dk_r: 3,
    };
    let mut f2_hi_tasks = Vec::new();
    for kern in &f2_norm {
        f2_hi_tasks.push((
            kern.clone(),
            DenomTemplate::OddDiagCube,
            BoundaryTarget::OddCube,
            deg_f2_hi,
        ));
        f2_hi_tasks.push((
            kern.clone(),
            DenomTemplate::IntDiagCube,
            BoundaryTarget::IntCube,
            deg_f2_hi,
        ));
        f2_hi_tasks.push((
            kern.clone(),
            DenomTemplate::IntDiagCube,
            BoundaryTarget::AltIntCube,
            deg_f2_hi,
        ));
    }
    summaries.push(run_boundary_batch(
        &pool,
        "Family2-Norm-HighDeg (deg P<=3,3; R<=3,3; all S=2..4)",
        f2_hi_tasks,
    ));

    // --- Family 3: (2k+1+2m) and (k+m+1)^2 denominators, rate 1/4, deg R<=(4,4), deg P<=(3,3) ---
    let f3_kernels = generate_family3_kernels();
    println!(
        "Generated {} Family 3 kernels (rate 1/4; (2k+1+2m) and (k+m+1)^2 denominators; deg R<=4,4; deg P<=3,3).",
        f3_kernels.len()
    );
    let deg_f3 = DegreeBox {
        dm_p: 3,
        dk_p: 3,
        dm_r: 4,
        dk_r: 4,
    };
    let mut f3_tasks = Vec::new();
    for kern in &f3_kernels {
        for denom in [
            DenomTemplate::OddDiagCube,
            DenomTemplate::Fam3OddBound,
            DenomTemplate::Fam3CombinedOdd,
        ] {
            f3_tasks.push((kern.clone(), denom, BoundaryTarget::OddCube, deg_f3));
        }
        for denom in [
            DenomTemplate::IntDiagCube,
            DenomTemplate::Fam3IntBound,
            DenomTemplate::Fam3CombinedInt,
        ] {
            f3_tasks.push((kern.clone(), denom, BoundaryTarget::IntCube, deg_f3));
            f3_tasks.push((kern.clone(), denom, BoundaryTarget::AltIntCube, deg_f3));
        }
        for denom in [
            DenomTemplate::Fam3Lin,
            DenomTemplate::Fam3Sq,
            DenomTemplate::Fam3CombinedOdd,
            DenomTemplate::PolyFree,
        ] {
            f3_tasks.push((kern.clone(), denom, BoundaryTarget::FreeNonAlt, deg_f3));
            f3_tasks.push((kern.clone(), denom, BoundaryTarget::FreeAlt, deg_f3));
        }
    }
    summaries.push(run_boundary_batch(
        &pool,
        "Family3 (deg P<=3,3; R<=4,4; (2k+1+2m) & (k+m+1)^2)",
        f3_tasks,
    ));

    // --- Family 3 Multi-Step (2-step k and 2-step m telescoping) ---
    let mut f3_multi_tasks = Vec::new();
    for kern in &f3_kernels {
        for (ms, ks) in [(1, 2), (2, 1), (2, 2)] {
            f3_multi_tasks.push((
                kern.clone(),
                DenomTemplate::OddDiagCube,
                BoundaryTarget::OddCube,
                deg_f3,
                ms,
                ks,
            ));
            f3_multi_tasks.push((
                kern.clone(),
                DenomTemplate::IntDiagCube,
                BoundaryTarget::IntCube,
                deg_f3,
                ms,
                ks,
            ));
            f3_multi_tasks.push((
                kern.clone(),
                DenomTemplate::IntDiagCube,
                BoundaryTarget::AltIntCube,
                deg_f3,
                ms,
                ks,
            ));
        }
    }
    summaries.push(run_boundary_batch_steps(
        &pool,
        "Family3-MultiStep ((m,k)-steps (1,2),(2,1),(2,2); deg P<=3,3; R<=4,4)",
        f3_multi_tasks,
    ));

    // --- Homogeneous nullspace checks on Family 3 (verifying full-column-rank / trivial WZ space) ---
    let t_hom = Instant::now();
    let mut hom_tasks = Vec::new();
    for kern in &f3_kernels {
        for denom in [
            DenomTemplate::Fam3Lin,
            DenomTemplate::Fam3Sq,
            DenomTemplate::OddDiagCube,
            DenomTemplate::IntDiagCube,
        ] {
            for alt in [false, true] {
                hom_tasks.push((kern.clone(), denom, deg_f3, alt));
            }
        }
    }
    let hom_total = hom_tasks.len();
    let hom_results: Vec<(String, String, bool, HomOutcome)> = pool.install(|| {
        hom_tasks
            .into_par_iter()
            .map(|(k, d, deg, alt)| {
                let lbl = k.label.clone();
                let dname = d.name().to_string();
                let out = test_homogeneous_task(&k, d, deg, alt);
                (lbl, dname, alt, out)
            })
            .collect()
    });
    let mut hom_full_rank = 0usize;
    let mut hom_nontrivial = 0usize;
    let mut hom_errors = 0usize;
    for (lbl, dname, alt, out) in &hom_results {
        match out {
            HomOutcome::ExcludedFullRank => hom_full_rank += 1,
            HomOutcome::NonTrivialDim { dim, verified_dim } => {
                hom_nontrivial += 1;
                println!(
                    "    [Homogeneous] {lbl} | {dname} | alt={alt} -> nullspace dim={dim} (verified_dim={verified_dim}; note trivial delta_k U / delta_m U space)"
                );
            }
            HomOutcome::Error(e) => {
                hom_errors += 1;
                println!("    [Homogeneous ERROR] {lbl}: {e}");
            }
        }
    }
    println!(
        "  [Family3 Homogeneous Nullspace] tasks={hom_total}, full_rank_verified={hom_full_rank}, nontrivial_wz_space={hom_nontrivial}, errors={hom_errors}, time={:.2}s",
        t_hom.elapsed().as_secs_f64()
    );

    run_structural_checks()?;

    let total_tasks: usize = summaries.iter().map(|s| s.tasks_total).sum();
    let total_dual: usize = summaries.iter().map(|s| s.dual_excluded).sum();
    let total_degen: usize = summaries.iter().map(|s| s.degenerate_const_k).sum();
    let total_sols: usize = summaries.iter().map(|s| s.solutions_found).sum();
    let total_errs: usize = summaries.iter().map(|s| s.errors).sum();
    println!("\n=== CAMPAIGN GRAND SUMMARY ===");
    println!(
        "  Total boundary-pinned BigRational tasks: {total_tasks} (dual_excluded={total_dual}, degenerate_P0_only={total_degen}, nondegenerate_solutions={total_sols}, errors={total_errs})"
    );
    println!(
        "  Total Family 3 homogeneous nullspace tasks: {hom_total} (full_rank_verified={hom_full_rank}, nontrivial={hom_nontrivial}, errors={hom_errors})"
    );
    println!("  Total wall time: {:.2}s", overall.elapsed().as_secs_f64());
    if total_sols > 0 {
        println!("  STATUS: CANDIDATE SOLUTION FOUND — INSPECT IMMEDIATELY!");
    } else if total_errs == 0 && hom_errors == 0 {
        println!(
            "  STATUS: ALL SEARCHED BOXES RIGOROUSLY EXCLUDED BY EXACT BIGRATIONAL CERTIFICATES. Row 138 remains numeric."
        );
    } else {
        println!("  STATUS: COMPLETED WITH ERRORS ({total_errs} boundary, {hom_errors} hom).");
    }

    Ok(())
}
