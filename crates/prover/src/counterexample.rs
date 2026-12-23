//! Fast numerical counterexample search with continued-fraction rational snapping.
//! Every returned counterexample is independently verified by `verify::verify_counterexample`.

use expr::{Expr, RelOp, Relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::BTreeMap;
use verify::{CounterexampleCert, Problem, verify_counterexample};

/// Snap a finite f64 to a nearby exact `BigRational` via continued fractions.
pub fn snap_rational(x: f64, max_denom: i64) -> Option<BigRational> {
    if !x.is_finite() {
        return None;
    }
    if x.abs() < 1e-12 {
        return Some(BigRational::zero());
    }
    let sign = if x < 0.0 { -1i64 } else { 1i64 };
    let mut val = x.abs();
    let mut p0: i128 = 0;
    let mut q0: i128 = 1;
    let mut p1: i128 = 1;
    let mut q1: i128 = 0;
    for _ in 0..32 {
        let a = val.floor() as i128;
        let p2 = a.saturating_mul(p1).saturating_add(p0);
        let q2 = a.saturating_mul(q1).saturating_add(q0);
        if q2 > max_denom as i128 || q2 <= 0 {
            break;
        }
        p0 = p1;
        q0 = q1;
        p1 = p2;
        q1 = q2;
        let frac = val - (a as f64);
        if frac < 1e-11 {
            break;
        }
        val = 1.0 / frac;
        if val > 1e12 {
            break;
        }
    }
    if q1 <= 0 {
        return None;
    }
    Some(BigRational::new(
        BigInt::from(p1 * sign as i128),
        BigInt::from(q1),
    ))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VarDomain {
    Any,
    NonNeg,
    Pos,
}

#[derive(Debug, Clone)]
enum EqualityConstraint {
    SumConst(Vec<String>, f64),
    ProdOne(Vec<String>),
}

fn infer_domains(problem: &Problem) -> (BTreeMap<String, VarDomain>, Vec<EqualityConstraint>) {
    let mut doms: BTreeMap<String, VarDomain> = problem
        .variables
        .iter()
        .map(|v| (v.clone(), VarDomain::Any))
        .collect();
    let mut eqs = Vec::new();
    for a in &problem.assumptions {
        match (&a.lhs, a.op, &a.rhs) {
            (Expr::Var(v), RelOp::Gt, Expr::Num(r)) if r.is_zero() => {
                doms.insert(v.clone(), VarDomain::Pos);
            }
            (Expr::Var(v), RelOp::Ge, Expr::Num(r)) if r.is_zero() => {
                if doms.get(v) != Some(&VarDomain::Pos) {
                    doms.insert(v.clone(), VarDomain::NonNeg);
                }
            }
            (_, RelOp::Eq, _) => {
                if let Some(c) = detect_eq_constraint(a, &problem.variables) {
                    eqs.push(c);
                }
            }
            _ => {}
        }
    }
    (doms, eqs)
}

fn detect_eq_constraint(rel: &Relation, vars: &[String]) -> Option<EqualityConstraint> {
    // Detect `a + b + ... = const` or `a * b * ... = 1`.
    let rhs_val = rel.rhs.eval_f64(&BTreeMap::new())?;
    let mut sum_vars = Vec::new();
    if collect_linear_sum(&rel.lhs, &mut sum_vars) && sum_vars.len() == vars.len() {
        return Some(EqualityConstraint::SumConst(sum_vars, rhs_val));
    }
    let mut prod_vars = Vec::new();
    if (rhs_val - 1.0).abs() < 1e-12
        && collect_var_prod(&rel.lhs, &mut prod_vars)
        && prod_vars.len() == vars.len()
    {
        return Some(EqualityConstraint::ProdOne(prod_vars));
    }
    None
}

fn collect_linear_sum(e: &Expr, out: &mut Vec<String>) -> bool {
    match e {
        Expr::Var(v) => {
            out.push(v.clone());
            true
        }
        Expr::Add(a, b) => collect_linear_sum(a, out) && collect_linear_sum(b, out),
        _ => false,
    }
}

fn collect_var_prod(e: &Expr, out: &mut Vec<String>) -> bool {
    match e {
        Expr::Var(v) => {
            out.push(v.clone());
            true
        }
        Expr::Mul(a, b) => collect_var_prod(a, out) && collect_var_prod(b, out),
        _ => false,
    }
}

/// Apply simple equality constraint projection on rational assignments when possible.
fn project_assignment(
    vars: &[String],
    raw: &[BigRational],
    eqs: &[EqualityConstraint],
) -> Option<BTreeMap<String, BigRational>> {
    let mut map: BTreeMap<String, BigRational> =
        vars.iter().cloned().zip(raw.iter().cloned()).collect();
    for eq in eqs {
        match eq {
            EqualityConstraint::SumConst(vs, target) => {
                let target_r = snap_rational(*target, 1000)?;
                if target_r.is_zero() {
                    // Set last variable to negative sum of others.
                    let last = vs.last()?;
                    let mut s = BigRational::zero();
                    for v in &vs[..vs.len() - 1] {
                        s += map.get(v)?;
                    }
                    map.insert(last.clone(), -s);
                } else {
                    let mut s = BigRational::zero();
                    for v in vs {
                        s += map.get(v)?;
                    }
                    if s.is_zero() {
                        return None;
                    }
                    let factor = &target_r / &s;
                    for v in vs {
                        if let Some(val) = map.get_mut(v) {
                            *val = &*val * &factor;
                        }
                    }
                }
            }
            EqualityConstraint::ProdOne(vs) => {
                let last = vs.last()?;
                let mut prod = BigRational::from_integer(BigInt::from(1));
                for v in &vs[..vs.len() - 1] {
                    let val = map.get(v)?;
                    if val.is_zero() {
                        return None;
                    }
                    prod *= val;
                }
                map.insert(last.clone(), prod.recip());
            }
        }
    }
    Some(map)
}

/// Deterministic xorshift64 PRNG for reproducible counterexample search.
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

/// Search for an exact counterexample and independently verify it via `verify_counterexample`.
pub fn find_counterexample(problem: &Problem, max_samples: usize) -> Option<CounterexampleCert> {
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    let n = problem.variables.len();
    if n == 0 {
        let cert = CounterexampleCert {
            assignment: BTreeMap::new(),
            precision_bits: 128,
        };
        return verify_counterexample(problem, &cert)
            .is_ok()
            .then_some(cert);
    }

    let (doms, eqs) = infer_domains(problem);
    let r = |num: i64, den: i64| BigRational::new(BigInt::from(num), BigInt::from(den));

    // Phase 1: high-value structured rational points (origin, equal, asymmetric, boundary, negatives).
    let mut structured: Vec<Vec<BigRational>> = vec![
        vec![r(0, 1); n],
        vec![r(1, 1); n],
        vec![r(2, 1); n],
        vec![r(-1, 1); n],
        (0..n).map(|i| r((i as i64) + 1, 1)).collect(),
        (0..n).map(|i| r((i as i64) + 1, 2)).collect(),
    ];
    for k in 0..n {
        let mut pt = vec![r(1, 1); n];
        pt[k] = r(2, 1);
        structured.push(pt);
        let mut pt_big = vec![r(1, 1); n];
        pt_big[k] = r(10, 1);
        structured.push(pt_big);
        let mut pt_zero = vec![r(1, 1); n];
        pt_zero[k] = r(0, 1);
        structured.push(pt_zero);
        let mut pt_neg = vec![r(1, 1); n];
        pt_neg[k] = r(-1, 1);
        structured.push(pt_neg);
    }
    if n >= 2 {
        let mut alt = vec![r(1, 1); n];
        alt[0] = r(1, 10);
        alt[1] = r(10, 1);
        structured.push(alt);
    }

    for raw in structured {
        if let Some(assignment) = project_assignment(&problem.variables, &raw, &eqs) {
            let cert = CounterexampleCert {
                assignment,
                precision_bits: 128,
            };
            if verify_counterexample(problem, &cert).is_ok() {
                return Some(cert);
            }
        }
    }

    // Phase 2: deterministic random sampling with rational snapping + fast f64 pre-screen.
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15 ^ (n as u64));
    let mut f64_env = BTreeMap::new();
    for sample_idx in 0..max_samples {
        let mut raw = Vec::with_capacity(n);
        for v in &problem.variables {
            let u = rng.next_f64();
            let val = match doms.get(v).copied().unwrap_or(VarDomain::Any) {
                VarDomain::Pos => {
                    // Mix small and large positive values via log-uniform distribution.
                    if sample_idx % 3 == 0 {
                        (10.0_f64).powf(u * 4.0 - 2.0)
                    } else {
                        0.05 + u * 5.0
                    }
                }
                VarDomain::NonNeg => {
                    if u < 0.1 {
                        0.0
                    } else {
                        u * 5.0
                    }
                }
                VarDomain::Any => (u - 0.5) * 10.0,
            };
            let snapped = snap_rational(val, 200)?;
            raw.push(snapped);
        }
        let Some(assignment) = project_assignment(&problem.variables, &raw, &eqs) else {
            continue;
        };
        // Fast f64 pre-screen before invoking exact BigRational/Interval verifier.
        f64_env.clear();
        let mut all_f64 = true;
        for (k, v) in &assignment {
            let Some(fv) = num_traits::ToPrimitive::to_f64(v) else {
                all_f64 = false;
                break;
            };
            f64_env.insert(k.clone(), fv);
        }
        if !all_f64 {
            continue;
        }
        let (Some(lv), Some(rv)) = (
            problem.goal.lhs.eval_f64(&f64_env),
            problem.goal.rhs.eval_f64(&f64_env),
        ) else {
            continue;
        };
        let diff = lv - rv;
        let looks_violated = match problem.goal.op {
            RelOp::Ge => diff < -1e-9,
            RelOp::Gt => diff <= 1e-12,
            RelOp::Le => diff > 1e-9,
            RelOp::Lt => diff >= -1e-12,
            RelOp::Eq => diff.abs() > 1e-9,
            RelOp::Ne => diff.abs() < 1e-12,
        };
        if !looks_violated {
            continue;
        }
        let cert = CounterexampleCert {
            assignment,
            precision_bits: 128,
        };
        if verify_counterexample(problem, &cert).is_ok() {
            return Some(cert);
        }
    }
    None
}

/// Probe a small exact grid. A point is diagnostic only.
pub fn domain_violation(p: &verify::Problem) -> Option<verify::DomainViolationCert> {
    let mut requirements = p.goal.lhs.requirements();
    requirements.extend(p.goal.rhs.requirements());
    if requirements.is_empty() {
        return None;
    }
    for seed in 0..(3usize.saturating_pow(p.variables.len() as u32).min(27)) {
        let mut code = seed;
        let assignment = p
            .variables
            .iter()
            .map(|name| {
                let v = [0, 1, -1][code % 3];
                code /= 3;
                (
                    name.clone(),
                    num_rational::BigRational::from_integer(v.into()),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>();
        for requirement in &requirements {
            let cert = verify::DomainViolationCert {
                assignment: assignment.clone(),
                requirement: requirement.clone(),
            };
            if verify::verify_domain_violation(p, &cert) {
                return Some(cert);
            }
        }
    }
    None
}
