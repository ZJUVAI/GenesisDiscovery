//! Pure-Rust Polynomial Continued Fraction (PCF) symbolic prover and leak-free discovery engine.
//! Every `Proved` result is independently verified by `verify::verify_pcf_proof`;
//! every `Disproved` result is independently verified by `verify::verify_pcf_disproof`.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use verify::{
    EvidenceLevel, Pcf, PcfDisproofCert, PcfGoal, PcfProofCert, UniPoly, verify_pcf_disproof,
    verify_pcf_proof,
};

#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone)]
pub enum PcfSolveOutcome {
    Proved(PcfProofCert),
    Disproved(PcfDisproofCert),
    Unknown { reason: String },
}

impl PcfSolveOutcome {
    pub fn evidence(&self) -> EvidenceLevel {
        match self {
            Self::Proved(_) => EvidenceLevel::Proved,
            Self::Disproved(_) => EvidenceLevel::Disproved,
            Self::Unknown { .. } => EvidenceLevel::Unknown,
        }
    }
}

/// Exact rational RREF nullspace solver for homogeneous linear system `A * x = 0`.
/// Returns a basis of the nullspace (each vector has length `num_cols`).
fn rational_nullspace(mut rows: Vec<Vec<BigRational>>, num_cols: usize) -> Vec<Vec<BigRational>> {
    let mut pivot_cols: Vec<usize> = Vec::new();
    let mut r = 0usize;
    for c in 0..num_cols {
        if r >= rows.len() {
            break;
        }
        let Some(piv) = (r..rows.len()).find(|&i| !rows[i][c].is_zero()) else {
            continue;
        };
        rows.swap(r, piv);
        let pv = rows[r][c].clone();
        for cell in &mut rows[r][c..num_cols] {
            *cell = &*cell / &pv;
        }
        for i in 0..rows.len() {
            if i == r || rows[i][c].is_zero() {
                continue;
            }
            let factor = rows[i][c].clone();
            let piv_row = rows[r][c..num_cols].to_vec();
            for (j, pv_val) in piv_row.iter().enumerate() {
                rows[i][c + j] = &rows[i][c + j] - &factor * pv_val;
            }
        }
        pivot_cols.push(c);
        r += 1;
    }

    let mut is_pivot = vec![false; num_cols];
    for &c in &pivot_cols {
        is_pivot[c] = true;
    }
    let mut basis = Vec::new();
    for free_col in 0..num_cols {
        if is_pivot[free_col] {
            continue;
        }
        let mut vec = vec![BigRational::zero(); num_cols];
        vec[free_col] = BigRational::one();
        for (row_idx, &pcol) in pivot_cols.iter().enumerate() {
            vec[pcol] = -&rows[row_idx][free_col];
        }
        basis.push(vec);
    }
    basis
}

fn pcf_prefix_mat(pcf: &Pcf, upto_n: usize) -> [[BigRational; 2]; 2] {
    let mut acc = [
        [BigRational::one(), pcf.b0.clone()],
        [BigRational::zero(), BigRational::one()],
    ];
    for n in 1..=upto_n {
        let step = [
            [BigRational::zero(), pcf.eval_a(n)],
            [BigRational::one(), pcf.eval_b(n)],
        ];
        acc = [
            [
                &acc[0][0] * &step[0][0] + &acc[0][1] * &step[1][0],
                &acc[0][0] * &step[0][1] + &acc[0][1] * &step[1][1],
            ],
            [
                &acc[1][0] * &step[0][0] + &acc[1][1] * &step[1][0],
                &acc[1][0] * &step[0][1] + &acc[1][1] * &step[1][1],
            ],
        ];
    }
    acc
}

/// Try exact RREF solve for `lambda1(n)*M1(n)*U(n) == lambda2(n)*U(n-1)*M2(n + shift)` and boundary match
/// with `deg(U_ij) <= max_u_deg`.
#[allow(clippy::too_many_arguments)]
fn solve_gauge_for_lambdas(
    goal: &PcfGoal,
    pcf1: &Pcf,
    pcf2: &Pcf,
    alpha: &BigRational,
    beta: &BigRational,
    gamma: &BigRational,
    delta: &BigRational,
    lambda1: &UniPoly,
    lambda2: &UniPoly,
    start_n: usize,
    shift: i64,
    max_u_deg: usize,
) -> Option<PcfProofCert> {
    let start2_i = start_n as i64 + shift;
    if start2_i < 1 {
        return None;
    }
    let d_len = max_u_deg + 1;
    // Unknowns: u00[0..d_len], u01[0..d_len], u10[0..d_len], u11[0..d_len], boundary_scale (1).
    let num_cols = 4 * d_len + 1;
    let scale_col = 4 * d_len;
    let idx = |entry: usize, k: usize| entry * d_len + k;

    // Precompute monomial basis polynomials `n^k` and `(n-1)^k`.
    let mut nk = Vec::with_capacity(d_len);
    let mut n1k = Vec::with_capacity(d_len);
    for k in 0..d_len {
        let mut c = vec![BigRational::zero(); k + 1];
        c[k] = BigRational::one();
        let p = UniPoly::from_coeffs(c);
        let p_prev = p.shift(-1).ok()?;
        nk.push(p);
        n1k.push(p_prev);
    }

    // Build polynomial equations for the 4 entries of:
    //   E(n) = lambda1(n)*M1(n)*U(n) - lambda2(n)*U(n-1)*M2(n + shift) == 0.
    let pcf2_a_s = pcf2.a.shift(shift).ok()?;
    let pcf2_b_s = pcf2.b.shift(shift).ok()?;
    let l1_a1 = lambda1.mul(&pcf1.a).ok()?;
    let l1_b1 = lambda1.mul(&pcf1.b).ok()?;
    let l2_a2 = lambda2.mul(&pcf2_a_s).ok()?;
    let l2_b2 = lambda2.mul(&pcf2_b_s).ok()?;

    let max_eq_deg = (l1_a1.degree().max(l1_b1.degree()).max(lambda1.degree()))
        .max(l2_a2.degree().max(l2_b2.degree()).max(lambda2.degree()))
        + max_u_deg;

    let mut rows: Vec<Vec<BigRational>> = Vec::new();
    let mut add_poly_eq = |terms: &[(usize, UniPoly)]| {
        for deg in 0..=max_eq_deg {
            let mut row = vec![BigRational::zero(); num_cols];
            let mut nonzero = false;
            for (col, poly) in terms {
                if let Some(c) = poly.coeffs.get(deg)
                    && !c.is_zero()
                {
                    row[*col] = &row[*col] + c;
                    nonzero = true;
                }
            }
            if nonzero {
                rows.push(row);
            }
        }
    };

    // Entry (0, 0)
    let mut t00 = Vec::new();
    for k in 0..d_len {
        t00.push((idx(2, k), l1_a1.mul(&nk[k]).ok()?));
        t00.push((idx(1, k), lambda2.mul(&n1k[k]).ok()?.neg()));
    }
    add_poly_eq(&t00);

    // Entry (0, 1)
    let mut t01 = Vec::new();
    for k in 0..d_len {
        t01.push((idx(3, k), l1_a1.mul(&nk[k]).ok()?));
        t01.push((idx(0, k), l2_a2.mul(&n1k[k]).ok()?.neg()));
        t01.push((idx(1, k), l2_b2.mul(&n1k[k]).ok()?.neg()));
    }
    add_poly_eq(&t01);

    // Entry (1, 0)
    let mut t10 = Vec::new();
    for k in 0..d_len {
        t10.push((idx(0, k), lambda1.mul(&nk[k]).ok()?));
        t10.push((idx(2, k), l1_b1.mul(&nk[k]).ok()?));
        t10.push((idx(3, k), lambda2.mul(&n1k[k]).ok()?.neg()));
    }
    add_poly_eq(&t10);

    // Entry (1, 1)
    let mut t11 = Vec::new();
    for k in 0..d_len {
        t11.push((idx(1, k), lambda1.mul(&nk[k]).ok()?));
        t11.push((idx(3, k), l1_b1.mul(&nk[k]).ok()?));
        t11.push((idx(2, k), l2_a2.mul(&n1k[k]).ok()?.neg()));
        t11.push((idx(3, k), l2_b2.mul(&n1k[k]).ok()?.neg()));
    }
    add_poly_eq(&t11);

    // Boundary equations: `P1(start_n - 1) * U(start_n - 1) - s * H * P2(start_n - 1 + shift) == 0`.
    let p1 = pcf_prefix_mat(pcf1, start_n - 1);
    let p2 = pcf_prefix_mat(pcf2, (start2_i - 1) as usize);
    let h = [
        [alpha.clone(), beta.clone()],
        [gamma.clone(), delta.clone()],
    ];
    let hp2 = [
        [
            &h[0][0] * &p2[0][0] + &h[0][1] * &p2[1][0],
            &h[0][0] * &p2[0][1] + &h[0][1] * &p2[1][1],
        ],
        [
            &h[1][0] * &p2[0][0] + &h[1][1] * &p2[1][0],
            &h[1][0] * &p2[0][1] + &h[1][1] * &p2[1][1],
        ],
    ];
    let n0 = BigRational::from_integer(BigInt::from((start_n - 1) as i64));
    let mut n0_pows = vec![BigRational::one(); d_len];
    for k in 1..d_len {
        n0_pows[k] = &n0_pows[k - 1] * &n0;
    }

    for r_i in 0..2 {
        for (c_j, hp2_val) in hp2[r_i].iter().enumerate() {
            let mut row = vec![BigRational::zero(); num_cols];
            // (P1 * U)_{r_i, c_j} = P1[r_i][0] * U[0][c_j](n0) + P1[r_i][1] * U[1][c_j](n0)
            let e0 = c_j; // 0 for u00, 1 for u01
            let e1 = 2 + c_j; // 2 for u10, 3 for u11
            for (k, n0_k) in n0_pows.iter().enumerate() {
                row[idx(e0, k)] = &p1[r_i][0] * n0_k;
                row[idx(e1, k)] = &p1[r_i][1] * n0_k;
            }
            row[scale_col] = -hp2_val;
            rows.push(row);
        }
    }

    let basis = rational_nullspace(rows, num_cols);
    for vec in basis {
        if vec[scale_col].is_zero() {
            continue;
        }
        let u00 = UniPoly::from_coeffs(vec[0..d_len].to_vec());
        let u01 = UniPoly::from_coeffs(vec[d_len..2 * d_len].to_vec());
        let u10 = UniPoly::from_coeffs(vec[2 * d_len..3 * d_len].to_vec());
        let u11 = UniPoly::from_coeffs(vec[3 * d_len..4 * d_len].to_vec());
        let cert = PcfProofCert::MatrixGauge {
            u: [[u00, u01], [u10, u11]],
            lambda1: lambda1.clone(),
            lambda2: lambda2.clone(),
            start_n,
            shift,
            boundary_scale: vec[scale_col].clone(),
        };
        if verify_pcf_proof(goal, &cert).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Search for an exact `MatrixGauge` certificate proving a `MobiusEquiv` goal.
fn find_matrix_gauge(
    goal: &PcfGoal,
    pcf1: &Pcf,
    pcf2: &Pcf,
    alpha: &BigRational,
    beta: &BigRational,
    gamma: &BigRational,
    delta: &BigRational,
) -> Option<PcfProofCert> {
    let min_start =
        if pcf1.a1.is_some() || pcf1.b1.is_some() || pcf2.a1.is_some() || pcf2.b1.is_some() {
            2
        } else {
            1
        };

    // Candidate `(lambda1, lambda2)` pairs covering constant scaling, polynomial equivalence,
    // Bauer-Muir transforms, and ratio cancellations:
    let mut lambda_pairs: Vec<(UniPoly, UniPoly)> = vec![(UniPoly::one(), UniPoly::one())];

    // Constant ratio `b1 / b2` or leading-coeff ratio!
    if let (Some(c1), Some(c2)) = (pcf1.b.coeffs.last(), pcf2.b.coeffs.last())
        && !c1.is_zero()
        && !c2.is_zero()
    {
        lambda_pairs.push((UniPoly::one(), UniPoly::constant(c1 / c2)));
        lambda_pairs.push((UniPoly::constant(c2 / c1), UniPoly::one()));
    }
    // Polynomial gauge candidates from `b1(n), b2(n)` and `b1(n-1), b2(n-1)` and `n, 2n-1, 2n+1`!
    if !pcf1.b.is_zero() && !pcf2.b.is_zero() {
        if let Ok(b2_prev) = pcf2.b.shift(-1) {
            lambda_pairs.push((b2_prev, pcf1.b.clone()));
        }
        if let Ok(b1_prev) = pcf1.b.shift(-1) {
            lambda_pairs.push((pcf2.b.clone(), b1_prev));
        }
        lambda_pairs.push((pcf2.b.clone(), pcf1.b.clone()));
        lambda_pairs.push((pcf1.b.clone(), pcf2.b.clone()));
    }
    // Common small linear factors (for polynomial equivalence & Bauer-Muir `q(n)` cancellations).
    for lin in [
        UniPoly::from_i64(&[0, 1]),  // n
        UniPoly::from_i64(&[1, 1]),  // n + 1
        UniPoly::from_i64(&[-1, 1]), // n - 1
        UniPoly::from_i64(&[1, 2]),  // 2n + 1
        UniPoly::from_i64(&[-1, 2]), // 2n - 1
    ] {
        lambda_pairs.push((UniPoly::one(), lin.clone()));
        lambda_pairs.push((lin.clone(), UniPoly::one()));
        if let Ok(lin_prev) = lin.shift(-1) {
            lambda_pairs.push((lin_prev.clone(), lin.clone()));
            lambda_pairs.push((lin, lin_prev));
        }
    }

    for shift in [0i64, 1, -1, 2, -2, 3] {
        let min_s = min_start.max((1 - shift).max(1) as usize);
        let starts = if shift == 0 {
            vec![min_s, min_s + 1]
        } else {
            vec![min_s]
        };
        let max_degs: &[usize] = if shift == 0 { &[0, 1, 2, 3] } else { &[0, 1] };
        for start_n in starts {
            for (l1, l2) in &lambda_pairs {
                for &max_u_deg in max_degs {
                    if let Some(cert) = solve_gauge_for_lambdas(
                        goal, pcf1, pcf2, alpha, beta, gamma, delta, l1, l2, start_n, shift,
                        max_u_deg,
                    ) {
                        return Some(cert);
                    }
                }
            }
        }
    }
    None
}

/// Solve a `PcfGoal` symbolically (100% verified by `verify_pcf_proof` or `verify_pcf_disproof`).
pub fn solve_pcf(goal: &PcfGoal) -> PcfSolveOutcome {
    // Step 1: Fast rigorous disproof for positive-term PCFs via exact rational enclosures.
    for depth in [8usize, 16, 32, 64, 128] {
        let dcert = PcfDisproofCert {
            depth,
            precision_bits: 128,
        };
        if verify_pcf_disproof(goal, &dcert).is_ok() {
            return PcfSolveOutcome::Disproved(dcert);
        }
    }

    // Step 2: Symbolic proving rules.
    match goal {
        PcfGoal::EqualsExpr { .. } => {
            let cert = PcfProofCert::ConstantQuadratic;
            if verify_pcf_proof(goal, &cert).is_ok() {
                return PcfSolveOutcome::Proved(cert);
            }
            PcfSolveOutcome::Unknown {
                reason: "pcf_expr_not_proved".to_string(),
            }
        }
        PcfGoal::EqualsEulerSeries { pcf, c0, u, v } => {
            if verify_pcf_proof(goal, &PcfProofCert::EulerDirect).is_ok() {
                return PcfSolveOutcome::Proved(PcfProofCert::EulerDirect);
            }
            if let Ok(v_prev) = v.shift(-1)
                && let Ok(uv) = u.mul(&v_prev)
            {
                let intermediate = Pcf {
                    b0: c0.clone(),
                    a1: Some(u.eval_i64(1)),
                    b1: Some(v.eval_i64(1)),
                    a: uv.neg(),
                    b: v.add(u),
                };
                let eq_goal = PcfGoal::MobiusEquiv {
                    pcf1: pcf.clone(),
                    pcf2: intermediate.clone(),
                    alpha: BigRational::one(),
                    beta: BigRational::zero(),
                    gamma: BigRational::zero(),
                    delta: BigRational::one(),
                };
                if let Some(gauge) = find_matrix_gauge(
                    &eq_goal,
                    pcf,
                    &intermediate,
                    &BigRational::one(),
                    &BigRational::zero(),
                    &BigRational::zero(),
                    &BigRational::one(),
                ) {
                    let cert = PcfProofCert::EulerViaGauge {
                        intermediate,
                        gauge: Box::new(gauge),
                    };
                    if verify_pcf_proof(goal, &cert).is_ok() {
                        return PcfSolveOutcome::Proved(cert);
                    }
                }
            }
            PcfSolveOutcome::Unknown {
                reason: "pcf_euler_not_proved".to_string(),
            }
        }
        PcfGoal::MobiusEquiv {
            pcf1,
            pcf2,
            alpha,
            beta,
            gamma,
            delta,
        } => {
            if let Some(cert) = find_matrix_gauge(goal, pcf1, pcf2, alpha, beta, gamma, delta) {
                return PcfSolveOutcome::Proved(cert);
            }
            PcfSolveOutcome::Unknown {
                reason: "pcf_gauge_not_found".to_string(),
            }
        }
        PcfGoal::CmfCocycle { .. } => {
            if verify_pcf_proof(goal, &PcfProofCert::CmfExact).is_ok() {
                return PcfSolveOutcome::Proved(PcfProofCert::CmfExact);
            }
            PcfSolveOutcome::Unknown {
                reason: "cmf_cocycle_not_proved".to_string(),
            }
        }
        PcfGoal::CmfCocycle3 { .. } => {
            if verify_pcf_proof(goal, &PcfProofCert::CmfExact3).is_ok() {
                return PcfSolveOutcome::Proved(PcfProofCert::CmfExact3);
            }
            PcfSolveOutcome::Unknown {
                reason: "cmf_cocycle3_not_proved".to_string(),
            }
        }
    }
}

/// Leak-free PCF discovery budget (zero benchmark access).
#[derive(Debug, Clone)]
pub struct PcfDiscoveryBudget {
    pub max_candidates: usize,
    pub eval_depth: usize,
}

impl Default for PcfDiscoveryBudget {
    fn default() -> Self {
        Self {
            max_candidates: 400,
            eval_depth: 64,
        }
    }
}

/// A discovered PCF relation with strictly separated `EvidenceLevel` (`Proved` vs `Numeric`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiscoveredPcf {
    pub pcf: Pcf,
    pub constant_name: String,
    pub relation: String,
    pub evidence: EvidenceLevel,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof: Option<PcfProofCert>,
}

/// Leak-free PCF discovery engine: enumerates small-coefficient positive PCFs,
/// identifies exact quadratic constants (`Proved` via `ConstantQuadratic`) and numerical
/// Möbius matches to fundamental constants (`Numeric` — never conflated with `Proved`).
pub fn discover_pcfs(budget: &PcfDiscoveryBudget) -> Vec<DiscoveredPcf> {
    let mut found = Vec::new();
    let mut tested = 0usize;

    // 1. Constant positive PCFs `a(n) = A, b(n) = B` -> 100% L0-proved quadratic irrationals!
    for a in 1..=6i64 {
        for b in 1..=6i64 {
            if tested >= budget.max_candidates {
                return found;
            }
            tested += 1;
            let disc = b * b + 4 * a;
            // Skip perfect squares (rational limits) to focus on quadratic irrationals.
            let isqrt = (disc as f64).sqrt().round() as i64;
            if isqrt * isqrt == disc {
                continue;
            }
            let pcf = Pcf {
                b0: BigRational::zero(),
                a1: None,
                b1: None,
                a: UniPoly::from_i64(&[a]),
                b: UniPoly::from_i64(&[b]),
            };
            let target_str = format!("(sqrt({disc}) - {b}) / 2");
            if let Ok(target) = expr::parse(&target_str) {
                let goal = PcfGoal::EqualsExpr {
                    pcf: pcf.clone(),
                    target,
                };
                if let PcfSolveOutcome::Proved(cert) = solve_pcf(&goal) {
                    found.push(DiscoveredPcf {
                        pcf,
                        constant_name: format!("sqrt({disc})"),
                        relation: format!("x = {target_str}"),
                        evidence: EvidenceLevel::Proved,
                        proof: Some(cert),
                    });
                }
            }
        }
    }

    // 2. Linear/quadratic PCFs matched numerically against fundamental constants (`EvidenceLevel::Numeric`)
    //    and automatically upgraded to `EvidenceLevel::Proved` whenever a MatrixGauge certificate is found.
    let targets: &[(&str, f64)] = &[
        ("e", std::f64::consts::E),
        ("pi", std::f64::consts::PI),
        ("ln2", std::f64::consts::LN_2),
        ("pi^2/6", std::f64::consts::PI * std::f64::consts::PI / 6.0),
        ("zeta3", 1.202_056_903_159_594_2),
        ("catalan", 0.915_965_594_177_219),
    ];

    for a2 in [0i64, 1, 4] {
        for a1 in [0i64, 1, 2] {
            for a0 in [0i64, 1, 2] {
                if a2 == 0 && a1 == 0 {
                    continue;
                }
                for b1 in [0i64, 1, 2] {
                    for b0 in [1i64, 2, 3] {
                        if tested >= budget.max_candidates {
                            return found;
                        }
                        tested += 1;
                        let pcf = Pcf {
                            b0: BigRational::zero(),
                            a1: None,
                            b1: None,
                            a: UniPoly::from_i64(&[a0, a1, a2]),
                            b: UniPoly::from_i64(&[b0, b1]),
                        };
                        if !pcf.is_all_positive() {
                            continue;
                        }
                        let Some((c1, c2)) = pcf.adjacent_convergents(budget.eval_depth) else {
                            continue;
                        };
                        let (Some(v1), Some(v2)) = (c1.to_f64(), c2.to_f64()) else {
                            continue;
                        };
                        if (v1 - v2).abs() > 1e-10 {
                            continue;
                        }
                        let x = 0.5 * (v1 + v2);
                        'target_loop: for &(name, c_val) in targets {
                            for p in -2..=2i64 {
                                for q in -2..=2i64 {
                                    for r in 0..=2i64 {
                                        for s in -2..=2i64 {
                                            if p * s - q * r == 0 || (p == 0 && r == 0) {
                                                continue;
                                            }
                                            let den = (r as f64) * c_val + (s as f64);
                                            if den.abs() < 1e-6 {
                                                continue;
                                            }
                                            let cand = ((p as f64) * c_val + (q as f64)) / den;
                                            if (x - cand).abs() < 1e-11 {
                                                // Attempt automatic L0 symbolic upgrade (`Numeric` -> `Proved`)
                                                // against canonical Euler-series PCFs for `name`!
                                                let mut upgraded_cert: Option<PcfProofCert> = None;
                                                let bi = |v: i64| {
                                                    BigRational::from_integer(BigInt::from(v))
                                                };
                                                let euler_refs: Vec<(Pcf, [BigRational; 4])> =
                                                    match name {
                                                        "e" => {
                                                            // Ref 1: e^{-1} = sum_{k=0}^inf (-1)^k/k! (u=-1, v=n)
                                                            // => e = 1/y => (p*e + q)/(r*e + s) = (q*y + p)/(s*y + r)
                                                            let e_inv = Pcf {
                                                                b0: BigRational::one(),
                                                                a1: Some(bi(-1)),
                                                                b1: Some(bi(1)),
                                                                a: UniPoly::from_i64(&[-1, 1]),
                                                                b: UniPoly::from_i64(&[-1, 1]),
                                                            };
                                                            // Ref 2: e = 1 + sum_{k=1}^inf 1/k! (u=1, v=n)
                                                            let e_pos = Pcf {
                                                                b0: BigRational::one(),
                                                                a1: Some(bi(1)),
                                                                b1: Some(bi(1)),
                                                                a: UniPoly::from_i64(&[1, -1]),
                                                                b: UniPoly::from_i64(&[1, 1]),
                                                            };
                                                            vec![
                                                                (
                                                                    e_inv,
                                                                    [bi(q), bi(p), bi(s), bi(r)],
                                                                ),
                                                                (
                                                                    e_pos,
                                                                    [bi(p), bi(q), bi(r), bi(s)],
                                                                ),
                                                            ]
                                                        }
                                                        "ln2" => {
                                                            let ln2_ref = Pcf {
                                                                b0: BigRational::one(),
                                                                a1: Some(bi(-1)),
                                                                b1: Some(bi(2)),
                                                                a: UniPoly::from_i64(&[0, 0, 1]),
                                                                b: UniPoly::from_i64(&[1]),
                                                            };
                                                            vec![(
                                                                ln2_ref,
                                                                [bi(p), bi(q), bi(r), bi(s)],
                                                            )]
                                                        }
                                                        "pi" => {
                                                            let pi4_ref = Pcf {
                                                                b0: BigRational::one(),
                                                                a1: Some(bi(-1)),
                                                                b1: Some(bi(3)),
                                                                a: UniPoly::from_i64(&[1, -4, 4]),
                                                                b: UniPoly::from_i64(&[2]),
                                                            };
                                                            vec![(
                                                                pi4_ref,
                                                                [
                                                                    bi(4 * p),
                                                                    bi(q),
                                                                    bi(4 * r),
                                                                    bi(s),
                                                                ],
                                                            )]
                                                        }
                                                        _ => vec![],
                                                    };
                                                for (ref_pcf, [al, be, ga, de]) in euler_refs {
                                                    let eq_goal = PcfGoal::MobiusEquiv {
                                                        pcf1: pcf.clone(),
                                                        pcf2: ref_pcf,
                                                        alpha: al,
                                                        beta: be,
                                                        gamma: ga,
                                                        delta: de,
                                                    };
                                                    if let PcfSolveOutcome::Proved(cert) =
                                                        solve_pcf(&eq_goal)
                                                    {
                                                        upgraded_cert = Some(cert);
                                                        break;
                                                    }
                                                }
                                                let (ev, op_sym) = if upgraded_cert.is_some() {
                                                    (EvidenceLevel::Proved, "=")
                                                } else {
                                                    (EvidenceLevel::Numeric, "~=")
                                                };
                                                found.push(DiscoveredPcf {
                                                    pcf: pcf.clone(),
                                                    constant_name: name.to_string(),
                                                    relation: format!(
                                                        "x {op_sym} ({p}*{name} + {q}) / ({r}*{name} + {s})"
                                                    ),
                                                    evidence: ev,
                                                    proof: upgraded_cert,
                                                });
                                                break 'target_loop;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    found
}
