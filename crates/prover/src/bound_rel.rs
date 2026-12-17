//! Discovery engines:
//! - `bound`: find tightest constant `C*` via canonical witnesses + multi-start numerical
//!   optimization + rational snapping, prove via L0 SOS, and verify tightness.
//! - `relation`: determine exact relation (`=`, `>`, `>=`, `<`, `<=`, or `incomparable`)
//!   backed by L0 proofs or exact counterexamples.

use crate::counterexample::{find_counterexample, snap_rational};
use crate::strategy::{BoundOutcome, ProverConfig, RelationOutcome, SolveOutcome, Strategy};
use expr::{Expr, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{ToPrimitive, Zero};
use std::collections::BTreeMap;
use verify::{EvidenceLevel, Problem};

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn next_f64(&mut self) -> f64 {
        (self.next_u64() as f64) / (u64::MAX as f64)
    }
}

/// Numerical multi-start infimum/supremum search over simple domains/constraints to discover
/// non-obvious tight rational constants `C*` (never trusted without `verify` proof!).
fn numerical_opt_bound(problem: &Problem, is_ge: bool) -> Option<f64> {
    let n = problem.variables.len();
    if n == 0 || n > 6 {
        return None;
    }
    let mut is_pos = false;
    let mut is_nonneg = false;
    let mut is_unit = false;
    let mut sum_target: Option<f64> = None;
    let mut prod_target: Option<f64> = None;
    let mut sq_target: Option<f64> = None;
    let mut generic_eq: Option<&Relation> = None;

    for a in &problem.assumptions {
        match (&a.lhs, a.op, &a.rhs) {
            (Expr::Var(_), RelOp::Gt, Expr::Num(r)) if r.is_zero() => is_pos = true,
            (Expr::Var(_), RelOp::Ge, Expr::Num(r)) if r.is_zero() => is_nonneg = true,
            (Expr::Var(_), RelOp::Lt, Expr::Num(r))
                if *r == BigRational::from_integer(BigInt::from(1)) =>
            {
                is_unit = true;
            }
            (_, RelOp::Eq, _) => {
                let s = a.lhs.to_string().replace(' ', "");
                let rv = a.rhs.eval_f64(&BTreeMap::new());
                let sum_s = problem.variables.join("+");
                let prod_s = problem.variables.join("*");
                let sq_s = problem
                    .variables
                    .iter()
                    .map(|v| format!("{v}^2"))
                    .collect::<Vec<_>>()
                    .join("+");
                if let Some(k) = rv
                    && k > 0.0
                {
                    if s == sum_s {
                        sum_target = Some(k);
                    } else if s == prod_s {
                        prod_target = Some(k);
                    } else if s == sq_s {
                        sq_target = Some(k);
                    } else if generic_eq.is_none() {
                        generic_eq = Some(a);
                    }
                } else if generic_eq.is_none() {
                    generic_eq = Some(a);
                }
            }
            _ => {}
        }
    }

    let eval_eq_scaled = |eq: &Relation, vals: &[f64], t: f64| -> Option<f64> {
        let env: BTreeMap<String, f64> = problem
            .variables
            .iter()
            .cloned()
            .zip(vals.iter().map(|v| v * t))
            .collect();
        Some(eq.lhs.eval_f64(&env)? - eq.rhs.eval_f64(&env)?)
    };

    let project = |vals: &mut [f64]| -> bool {
        for v in vals.iter_mut() {
            if is_unit {
                *v = v.clamp(1e-4, 1.0 - 1e-4);
            } else if is_pos {
                *v = v.max(1e-4);
            } else if is_nonneg {
                *v = v.max(0.0);
            }
        }
        if let Some(k) = sum_target {
            let s: f64 = vals.iter().sum();
            if s <= 1e-12 {
                return false;
            }
            for v in vals.iter_mut() {
                *v *= k / s;
            }
        } else if let Some(k) = prod_target {
            if n < 2 {
                return false;
            }
            let mut p = 1.0;
            for v in &vals[..n - 1] {
                if *v <= 1e-6 {
                    return false;
                }
                p *= *v;
            }
            vals[n - 1] = k / p;
        } else if let Some(k) = sq_target {
            let s2: f64 = vals.iter().map(|v| v * v).sum();
            if s2 <= 1e-12 {
                return false;
            }
            let sc = (k / s2).sqrt();
            for v in vals.iter_mut() {
                *v *= sc;
            }
        } else if let Some(eq) = generic_eq {
            // General 1D radial scaling projection `x -> t * x` via bisection on `t > 0`.
            // Handles `ab+bc+ca = K`, `a+b+c = abc`, `1/a+1/b+1/c = K`, `a^3+b^3+c^3 = K`, etc.
            let mut lo = 1e-3f64;
            let mut hi = 1e2f64;
            let Some(mut f_lo) = eval_eq_scaled(eq, vals, lo) else {
                return false;
            };
            let Some(f_hi) = eval_eq_scaled(eq, vals, hi) else {
                return false;
            };
            if f_lo * f_hi > 0.0 {
                return false;
            }
            for _ in 0..36 {
                let mid = (lo * hi).sqrt();
                let Some(f_mid) = eval_eq_scaled(eq, vals, mid) else {
                    return false;
                };
                if f_mid.abs() < 1e-10 {
                    lo = mid;
                    hi = mid;
                    break;
                }
                if f_lo * f_mid <= 0.0 {
                    hi = mid;
                } else {
                    lo = mid;
                    f_lo = f_mid;
                }
            }
            let t = (lo * hi).sqrt();
            for v in vals.iter_mut() {
                *v *= t;
            }
        }
        true
    };

    let eval_pt = |vals: &[f64]| -> Option<f64> {
        let env: BTreeMap<String, f64> = problem
            .variables
            .iter()
            .cloned()
            .zip(vals.iter().copied())
            .collect();
        // Verify all assumptions numerically.
        for a in &problem.assumptions {
            let lv = a.lhs.eval_f64(&env)?;
            let rv = a.rhs.eval_f64(&env)?;
            let ok = match a.op {
                RelOp::Eq => (lv - rv).abs() <= 1e-5 * (1.0 + lv.abs() + rv.abs()),
                RelOp::Ge => lv >= rv - 1e-7,
                RelOp::Gt => lv > rv,
                RelOp::Le => lv <= rv + 1e-7,
                RelOp::Lt => lv < rv,
                RelOp::Ne => (lv - rv).abs() > 1e-7,
            };
            if !ok {
                return None;
            }
        }
        problem.goal.lhs.eval_f64(&env)
    };

    let mut rng = Rng(0xA076_1D64_78BD_642F ^ (n as u64));
    let mut best: Option<f64> = None;

    for start in 0..24 {
        let mut x: Vec<f64> = (0..n)
            .map(|_| {
                let u = rng.next_f64();
                if is_unit {
                    0.05 + 0.9 * u
                } else if is_pos || is_nonneg {
                    if start == 0 {
                        1.0
                    } else {
                        10.0_f64.powf(u * 2.4 - 1.2)
                    }
                } else {
                    (u - 0.5) * 6.0
                }
            })
            .collect();
        if !project(&mut x) {
            continue;
        }
        let Some(mut cur_v) = eval_pt(&x) else {
            continue;
        };
        let mut step = 0.5;
        for _ in 0..50 {
            let mut improved = false;
            for d in 0..n {
                for dir in [-1.0, 1.0] {
                    let mut cand = x.clone();
                    cand[d] += dir * step;
                    if !project(&mut cand) {
                        continue;
                    }
                    if let Some(cv) = eval_pt(&cand) {
                        let better = if is_ge {
                            cv < cur_v - 1e-10
                        } else {
                            cv > cur_v + 1e-10
                        };
                        if better {
                            x = cand;
                            cur_v = cv;
                            improved = true;
                        }
                    }
                }
            }
            if !improved {
                step *= 0.5;
                if step < 1e-6 {
                    break;
                }
            }
        }
        best = Some(match best {
            None => cur_v,
            Some(b) => {
                if is_ge {
                    b.min(cur_v)
                } else {
                    b.max(cur_v)
                }
            }
        });
    }
    best
}

/// Solve a `bound` discovery problem where `goal` has unknown symbol `C` on the RHS
/// (e.g., `a/(b+c) + b/(c+a) + c/(a+b) >= C`).
pub fn solve_bound(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
) -> BoundOutcome {
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return BoundOutcome {
            constant: None,
            proof: None,
            witness: None,
            evidence: EvidenceLevel::Unknown,
            reason: Some("transcendental_unsupported".to_string()),
        };
    }

    let is_ge = matches!(problem.goal.op, RelOp::Ge | RelOp::Gt);
    let n = problem.variables.len();
    let mut trial_points: Vec<Vec<BigRational>> = Vec::new();
    let r = |num: i64, den: i64| BigRational::new(BigInt::from(num), BigInt::from(den));
    let n_i = n.max(1) as i64;
    for k in [1i64, 2, 3, 4, n_i, 2 * n_i] {
        trial_points.push(vec![r(k, n_i); n]);
    }
    for k in [0i64, -1, 1, 2] {
        trial_points.push(vec![r(k, 1); n]);
    }
    for c in [1i64, 2, 3, 4] {
        if n >= 1 {
            let mut p1 = vec![r(0, 1); n];
            p1[0] = r(c, 1);
            trial_points.push(p1);
        }
        if n >= 2 {
            let mut p2 = vec![r(0, 1); n];
            p2[0] = r(c, 2);
            p2[1] = r(c, 2);
            trial_points.push(p2);
            let mut p3 = vec![r(0, 1); n];
            p3[0] = r(c, 1);
            p3[1] = r(c, 1);
            trial_points.push(p3);
        }
    }

    let mut candidates: Vec<(BigRational, Option<BTreeMap<String, BigRational>>)> = Vec::new();
    for raw in trial_points {
        let pt: BTreeMap<String, BigRational> =
            problem.variables.iter().cloned().zip(raw).collect();
        let feasible = problem.assumptions.iter().all(|a| {
            let (Ok(lv), Ok(rv)) = (a.lhs.eval_rational(&pt), a.rhs.eval_rational(&pt)) else {
                return false;
            };
            match a.op {
                RelOp::Eq => lv == rv,
                RelOp::Ge => lv >= rv,
                RelOp::Gt => lv > rv,
                RelOp::Le => lv <= rv,
                RelOp::Lt => lv < rv,
                RelOp::Ne => lv != rv,
            }
        });
        if feasible
            && let Ok(c_val) = problem.goal.lhs.eval_rational(&pt)
            && !candidates.iter().any(|(c, _)| c == &c_val)
        {
            candidates.push((c_val, Some(pt)));
        }
    }

    // Also run multi-start numerical optimizer once to discover tight rational constants not hit by canonical points!
    // Require tight agreement (< 1e-6) and clean denominator (<= 60) so irrational optima are never falsely snapped.
    let num_opt = numerical_opt_bound(problem, is_ge);
    if let Some(opt_v) = num_opt
        && let Some(snapped) = snap_rational(opt_v, 60)
        && let Some(sf) = snapped.to_f64()
        && (sf - opt_v).abs() < 1e-6
        && !candidates.iter().any(|(c, _)| c == &snapped)
    {
        candidates.push((snapped, None));
    }

    // Sort so tightest constant (smallest for `>=`, largest for `<=`) is tried first, cap to top 2!
    if is_ge {
        candidates.sort_by(|a, b| a.0.cmp(&b.0));
    } else {
        candidates.sort_by(|a, b| b.0.cmp(&a.0));
    }
    candidates.truncate(2);

    for (cand, witness) in candidates {
        // Guard against proving a loose bound when numerical optimizer found a strictly tighter value!
        if let Some(opt_v) = num_opt
            && let Some(cf) = cand.to_f64()
        {
            let is_loose = if is_ge {
                cf < opt_v - 1e-3
            } else {
                cf > opt_v + 1e-3
            };
            if is_loose {
                continue;
            }
        }
        let mut sub = BTreeMap::new();
        sub.insert("C".to_string(), Expr::Num(cand.clone()));
        let inst_problem = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: Relation {
                lhs: problem.goal.lhs.substitute(&sub),
                op: problem.goal.op,
                rhs: problem.goal.rhs.substitute(&sub),
            },
        };
        if let SolveOutcome::Proved(cert) = strategy.solve(&inst_problem, config) {
            return BoundOutcome {
                constant: Some(cand),
                proof: Some(cert),
                witness,
                evidence: EvidenceLevel::Proved,
                reason: None,
            };
        }
    }

    BoundOutcome {
        constant: None,
        proof: None,
        witness: None,
        evidence: EvidenceLevel::Unknown,
        reason: Some("bound_not_proved".to_string()),
    }
}

/// Solve a `relation` prediction task between `problem.goal.lhs` and `problem.goal.rhs`.
pub fn solve_relation(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
) -> RelationOutcome {
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return RelationOutcome {
            relation: None,
            evidence: EvidenceLevel::Unknown,
            proofs: vec![],
            counterexamples: vec![],
            reason: Some("transcendental_unsupported".to_string()),
        };
    }

    let make_prob = |op: RelOp| Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: Relation {
            lhs: problem.goal.lhs.clone(),
            op,
            rhs: problem.goal.rhs.clone(),
        },
    };

    // 1. Test equality `=`.
    if let SolveOutcome::Proved(cert) = strategy.solve(&make_prob(RelOp::Eq), config) {
        return RelationOutcome {
            relation: Some("=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![cert],
            counterexamples: vec![],
            reason: None,
        };
    }

    // 2. Test `>=` (and upgrade to strict `>` if no equality point exists and `Gt` is proved!).
    let ge_prob = make_prob(RelOp::Ge);
    if let SolveOutcome::Proved(ge_cert) = strategy.solve(&ge_prob, config) {
        let gt_prob = make_prob(RelOp::Gt);
        if find_counterexample(&gt_prob, 256).is_none()
            && let SolveOutcome::Proved(gt_cert) = strategy.solve(&gt_prob, config)
        {
            return RelationOutcome {
                relation: Some(">".to_string()),
                evidence: EvidenceLevel::Proved,
                proofs: vec![gt_cert],
                counterexamples: vec![],
                reason: None,
            };
        }
        return RelationOutcome {
            relation: Some(">=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![ge_cert],
            counterexamples: vec![],
            reason: None,
        };
    }

    // 3. Test `<=` (and upgrade to strict `<` if no equality point exists and `Lt` is proved!).
    let le_prob = make_prob(RelOp::Le);
    if let SolveOutcome::Proved(le_cert) = strategy.solve(&le_prob, config) {
        let lt_prob = make_prob(RelOp::Lt);
        if find_counterexample(&lt_prob, 256).is_none()
            && let SolveOutcome::Proved(lt_cert) = strategy.solve(&lt_prob, config)
        {
            return RelationOutcome {
                relation: Some("<".to_string()),
                evidence: EvidenceLevel::Proved,
                proofs: vec![lt_cert],
                counterexamples: vec![],
                reason: None,
            };
        }
        return RelationOutcome {
            relation: Some("<=".to_string()),
            evidence: EvidenceLevel::Proved,
            proofs: vec![le_cert],
            counterexamples: vec![],
            reason: None,
        };
    }

    // 4. If both `>=` and `<=` have exact counterexamples, then `lhs` and `rhs` are provably incomparable!
    if let (Some(ce_ge), Some(ce_le)) = (
        find_counterexample(&ge_prob, config.max_counterexample_samples),
        find_counterexample(&le_prob, config.max_counterexample_samples),
    ) {
        return RelationOutcome {
            relation: Some("incomparable".to_string()),
            evidence: EvidenceLevel::Disproved,
            proofs: vec![],
            counterexamples: vec![ce_ge, ce_le],
            reason: None,
        };
    }

    RelationOutcome {
        relation: None,
        evidence: EvidenceLevel::Unknown,
        proofs: vec![],
        counterexamples: vec![],
        reason: Some("relation_undetermined".to_string()),
    }
}
