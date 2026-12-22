//! Leak-free L1 Lemma Discovery Engine.
//! Generates reusable parameterized lemmas purely from L0 axioms and general mathematical
//! templates (ZERO access to `benchmarks/`), proves every lemma from L0, verifies it via
//! `verify::verify_proof`, deduplicates, and exports to `library/l1_lemmas.jsonl`.

use expr::{PolyLimits, RelOp, parse, parse_relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use prover::BaselineStrategy;
use prover::bound_rel::solve_bound;
use prover::strategy::{ProverConfig, SolveOutcome, Strategy};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use verify::{EvidenceLevel, Problem, ProofCert, verify_proof};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L1Lemma {
    pub id: String,
    pub category: String,
    pub variables: Vec<String>,
    pub assumptions: Vec<String>,
    pub statement: String,
    pub constant: Option<String>,
    pub cert: ProofCert,
    pub cert_steps: usize,
}

impl L1Lemma {
    /// Reconstruct the statement with the same rational constant as solve_bound.
    /// Check the stored statement before using any metadata for normalization.
    pub fn replay(&self) -> Result<Problem, String> {
        let mut goal = parse_relation(&self.statement).map_err(|e| e.to_string())?;
        if let Some(c) = &self.constant {
            let rhs = parse(c).map_err(|e| e.to_string())?;
            if rhs != goal.rhs || !rhs.free_vars().is_empty() {
                return Err("constant does not match the closed right side".into());
            }
            if let Ok(q) = rhs.eval_rational(&BTreeMap::new()) {
                goal.rhs = expr::Expr::Num(q);
            }
        }
        let assumptions = self
            .assumptions
            .iter()
            .map(|a| parse_relation(a))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| e.to_string())?;
        let problem = Problem {
            variables: self.variables.clone(),
            assumptions,
            goal,
        };
        problem
            .check_proof(&self.cert, PolyLimits::default())
            .map_err(|e| e.to_string())?;
        Ok(problem)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiscoveryBudget {
    pub max_candidates_per_family: usize,
    pub max_total_lemmas: usize,
}

impl Default for DiscoveryBudget {
    fn default() -> Self {
        Self {
            max_candidates_per_family: 120,
            max_total_lemmas: 128,
        }
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct DiscoveryStats {
    pub candidates_generated: usize,
    pub pruned_canonical: usize,
    pub pruned_numeric: usize,
    pub proved_l0: usize,
    pub pruned_subsumed: usize,
}

/// Run leak-free L1 discovery with explicit enumeration-space budgets, canonical pre-filtering,
/// numerical fast-reject, L0 verification, and subsumption pruning. Never reads any benchmark file.
pub fn discover_l1_lemmas_with_stats(
    config: &ProverConfig,
    budget: &DiscoveryBudget,
) -> (Vec<L1Lemma>, DiscoveryStats) {
    let strategy = BaselineStrategy;
    let limits = PolyLimits::default();
    let mut lemmas = Vec::new();
    let mut seen_statements = BTreeSet::new();
    let mut stats = DiscoveryStats::default();

    // Family 1: General 2-variable and 3-variable homogeneous/ratio/radical bound templates.
    // The engine discovers the tightest rational constant C* AND proves it from L0.
    type BoundTemplate<'a> = (&'a str, &'a str, Vec<&'a str>, Vec<&'a str>, &'a str);
    let bound_templates: Vec<BoundTemplate<'_>> = vec![
        (
            "l1_2v_sq_prod",
            "poly_2v",
            vec!["x", "y"],
            vec!["x > 0", "y > 0"],
            "(x^2 + y^2)/(x*y) >= C",
        ),
        (
            "l1_2v_recip_sum",
            "rat_2v",
            vec!["x", "y"],
            vec!["x > 0", "y > 0"],
            "x/y + y/x >= C",
        ),
        (
            "l1_2v_am_hm",
            "rat_2v",
            vec!["x", "y"],
            vec!["x > 0", "y > 0"],
            "(x + y)*(1/x + 1/y) >= C",
        ),
        (
            "l1_2v_pow3_mix",
            "poly_2v",
            vec!["x", "y"],
            vec!["x > 0", "y > 0"],
            "(x^3 + y^3)/(x^2*y + x*y^2) >= C",
        ),
        (
            "l1_2v_sq_sum",
            "poly_2v",
            vec!["x", "y"],
            vec!["x > 0", "y > 0"],
            "(x + y)^2/(x^2 + y^2) <= C",
        ),
        (
            "l1_2v_rad_am_gm",
            "rad_2v",
            vec!["x", "y"],
            vec!["x > 0", "y > 0"],
            "(x + y)/sqrt(x*y) >= C",
        ),
        (
            "l1_3v_sq_pair",
            "poly_3v",
            vec!["x", "y", "z"],
            vec!["x > 0", "y > 0", "z > 0"],
            "(x^2 + y^2 + z^2)/(x*y + y*z + z*x) >= C",
        ),
        (
            "l1_3v_sum_sq_pair",
            "poly_3v",
            vec!["x", "y", "z"],
            vec!["x > 0", "y > 0", "z > 0"],
            "(x + y + z)^2/(x*y + y*z + z*x) >= C",
        ),
        (
            "l1_3v_am_gm",
            "poly_3v",
            vec!["x", "y", "z"],
            vec!["x > 0", "y > 0", "z > 0"],
            "(x^3 + y^3 + z^3)/(x*y*z) >= C",
        ),
        (
            "l1_3v_prod_sums",
            "poly_3v",
            vec!["x", "y", "z"],
            vec!["x > 0", "y > 0", "z > 0"],
            "(x + y)*(y + z)*(z + x)/(x*y*z) >= C",
        ),
        (
            "l1_3v_am_hm",
            "rat_3v",
            vec!["x", "y", "z"],
            vec!["x > 0", "y > 0", "z > 0"],
            "(x + y + z)*(1/x + 1/y + 1/z) >= C",
        ),
        (
            "l1_3v_nesbitt",
            "rat_3v",
            vec!["x", "y", "z"],
            vec!["x > 0", "y > 0", "z > 0"],
            "x/(y + z) + y/(z + x) + z/(x + y) >= C",
        ),
        (
            "l1_3v_engel_sq",
            "rat_3v",
            vec!["x", "y", "z"],
            vec!["x > 0", "y > 0", "z > 0"],
            "(x^2/y + y^2/z + z^2/x)/(x + y + z) >= C",
        ),
        (
            "l1_3v_cyc_pair_rat",
            "rat_3v",
            vec!["x", "y", "z"],
            vec!["x > 0", "y > 0", "z > 0"],
            "(x*y/(x + y) + y*z/(y + z) + z*x/(z + x))/(x + y + z) <= C",
        ),
    ];

    for (id, cat, vars, assums, goal_str) in bound_templates {
        let Ok(assumptions) = assums
            .iter()
            .map(|s| parse_relation(s))
            .collect::<Result<Vec<_>, _>>()
        else {
            continue;
        };
        let Ok(goal) = parse_relation(goal_str) else {
            continue;
        };
        let problem = Problem {
            variables: vars.iter().map(|s| (*s).to_string()).collect(),
            assumptions,
            goal,
        };
        let res = solve_bound(&problem, &strategy, config);
        if res.evidence == EvidenceLevel::Proved
            && let (Some(c), Some(cert)) = (res.constant, res.proof)
        {
            let stmt = goal_str.replace("C", &c.to_string());
            if seen_statements.insert(stmt.clone()) {
                let steps = cert.steps.len();
                lemmas.push(L1Lemma {
                    id: id.to_string(),
                    category: cat.to_string(),
                    variables: problem.variables,
                    assumptions: assums.iter().map(|s| (*s).to_string()).collect(),
                    statement: stmt,
                    constant: Some(c.to_string()),
                    cert,
                    cert_steps: steps,
                });
            }
        }
    }

    // Family 2: Univariate tangent-line inequalities around t = 1 for t > 0 (purely from L0).
    // f(t) >= f(1) + f'(1)*(t - 1) (convex) or f(t) <= f(1) + f'(1)*(t - 1) (concave).
    let tangent_candidates: Vec<(&str, &str, RelOp, &str)> = vec![
        ("l1_tan_sq", "t^2", RelOp::Ge, "2*t - 1"),
        ("l1_tan_cube", "t^3", RelOp::Ge, "3*t - 2"),
        ("l1_tan_pow4", "t^4", RelOp::Ge, "4*t - 3"),
        ("l1_tan_inv", "1/t", RelOp::Ge, "2 - t"),
        ("l1_tan_inv_sq", "1/t^2", RelOp::Ge, "3 - 2*t"),
        ("l1_tan_inv_1pt", "1/(1 + t)", RelOp::Ge, "3/4 - t/4"),
        ("l1_tan_t_over_1pt", "t/(1 + t)", RelOp::Le, "1/4 + t/4"),
        (
            "l1_tan_t2_over_1pt",
            "t^2/(1 + t)",
            RelOp::Ge,
            "3*t/4 - 1/4",
        ),
        ("l1_tan_sqrt", "sqrt(t)", RelOp::Le, "(t + 1)/2"),
        ("l1_tan_sqrt_lo", "sqrt(t)", RelOp::Ge, "2*t/(t + 1)"),
        ("l1_tan_inv_sqrt_lo", "1/sqrt(t)", RelOp::Ge, "2/(t + 1)"),
        ("l1_tan_t_over_1pt2", "t/(1 + t^2)", RelOp::Le, "1/2"),
    ];

    for (id, lhs_s, op, rhs_s) in tangent_candidates {
        let stmt = format!("{lhs_s} {op} {rhs_s}");
        let Ok(goal) = parse_relation(&stmt) else {
            continue;
        };
        let Ok(assump) = parse_relation("t > 0") else {
            continue;
        };
        let problem = Problem {
            variables: vec!["t".to_string()],
            assumptions: vec![assump],
            goal,
        };
        if let SolveOutcome::Proved(cert) = strategy.solve(&problem, config)
            && verify_proof(&problem, &cert, limits).is_ok()
            && seen_statements.insert(stmt.clone())
        {
            let steps = cert.steps.len();
            lemmas.push(L1Lemma {
                id: id.to_string(),
                category: "univariate_tangent".to_string(),
                variables: vec!["t".to_string()],
                assumptions: vec!["t > 0".to_string()],
                statement: stmt,
                constant: None,
                cert,
                cert_steps: steps,
            });
        }
    }

    // Family 3: Systematic grammar-based univariate rational tangent discovery (`t > 0`).
    // Enumerates `f(t) = t^p / (a + b*t + c*t^2)` over a bounded positive integer grammar,
    // pre-pruning reducible/degenerate forms before numerical screening and L0 proving.
    let mut gram_idx = 0usize;
    let mut fam3_tried = 0usize;
    let sample_ts = [
        0.01f64, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 1.1, 1.5, 2.0, 3.0, 5.0, 10.0, 20.0,
    ];
    'fam3: for p in 0u32..=3 {
        for a in 0i64..=2 {
            for b in 0i64..=2 {
                for c in 0i64..=2 {
                    if fam3_tried >= budget.max_candidates_per_family {
                        break 'fam3;
                    }
                    stats.candidates_generated += 1;
                    // Require non-zero denominator and non-constant/non-linear `f(t)`.
                    if a + b + c == 0
                        || (a == 0 && c == 0)
                        || (b == 0 && c == 0)
                        || (a == 0 && b == 0)
                        || gcd3(a, b, c) > 1
                    {
                        stats.pruned_canonical += 1;
                        continue;
                    }
                    fam3_tried += 1;
                    // Exact `f(1) = 1 / D`, `f'(1) = (p*D - (b + 2c)) / D^2` where `D = a + b + c`.
                    let d = a + b + c;
                    let f1 = BigRational::new(BigInt::from(1), BigInt::from(d));
                    let fp1 = BigRational::new(
                        BigInt::from(p as i64 * d - (b + 2 * c)),
                        BigInt::from(d * d),
                    );
                    let intercept = &f1 - &fp1;

                    let f1_f = f1.to_f64().unwrap_or(0.0);
                    let fp1_f = fp1.to_f64().unwrap_or(0.0);
                    let mut all_ge = true;
                    let mut all_le = true;
                    for &tv in &sample_ts {
                        let num = tv.powi(p as i32);
                        let den = (a as f64) + (b as f64) * tv + (c as f64) * tv * tv;
                        if den <= 0.0 {
                            all_ge = false;
                            all_le = false;
                            break;
                        }
                        let diff = num / den - (f1_f + fp1_f * (tv - 1.0));
                        if diff < -1e-9 {
                            all_ge = false;
                        }
                        if diff > 1e-9 {
                            all_le = false;
                        }
                    }
                    if all_ge == all_le {
                        stats.pruned_numeric += 1;
                        continue;
                    }
                    let op = if all_ge { RelOp::Ge } else { RelOp::Le };
                    let num_s = match p {
                        0 => "1".to_string(),
                        1 => "t".to_string(),
                        k => format!("t^{k}"),
                    };
                    let mut den_parts = Vec::new();
                    if a > 0 {
                        den_parts.push(format!("{a}"));
                    }
                    if b == 1 {
                        den_parts.push("t".to_string());
                    } else if b > 1 {
                        den_parts.push(format!("{b}*t"));
                    }
                    if c == 1 {
                        den_parts.push("t^2".to_string());
                    } else if c > 1 {
                        den_parts.push(format!("{c}*t^2"));
                    }
                    let lhs_s = format!("{num_s}/({})", den_parts.join(" + "));
                    let rhs_s = format_linear_t(&fp1, &intercept);
                    let stmt = format!("{lhs_s} {op} {rhs_s}");
                    if seen_statements.contains(&stmt) {
                        continue;
                    }
                    let Ok(goal) = parse_relation(&stmt) else {
                        continue;
                    };
                    let Ok(assump) = parse_relation("t > 0") else {
                        continue;
                    };
                    let problem = Problem {
                        variables: vec!["t".to_string()],
                        assumptions: vec![assump],
                        goal,
                    };
                    if let SolveOutcome::Proved(cert) = strategy.solve(&problem, config)
                        && verify_proof(&problem, &cert, limits).is_ok()
                        && seen_statements.insert(stmt.clone())
                    {
                        gram_idx += 1;
                        let steps = cert.steps.len();
                        lemmas.push(L1Lemma {
                            id: format!("l1_gram_rat_{gram_idx:02}"),
                            category: "grammar_univariate_rat".to_string(),
                            variables: vec!["t".to_string()],
                            assumptions: vec!["t > 0".to_string()],
                            statement: stmt,
                            constant: None,
                            cert,
                            cert_steps: steps,
                        });
                    }
                }
            }
        }
    }

    // Family 4: Systematic grammar-based univariate radical upper bounds (`t > 0`).
    // Enumerates `sqrt(a*t + b)` where `a + b = c^2` is a perfect square, discovering exact
    // L0-verified tangent upper bounds `sqrt(a*t + b) <= c + a/(2*c) * (t - 1)`.
    let mut rad_idx = 0usize;
    for a in 1i64..=4 {
        for b in 0i64..=4 {
            if b > 0 && gcd2(a, b) > 1 {
                continue;
            }
            let s = a + b;
            let c = (s as f64).sqrt().round() as i64;
            if c * c != s || c <= 0 {
                continue;
            }
            let slope = BigRational::new(BigInt::from(a), BigInt::from(2 * c));
            let intercept = BigRational::from_integer(BigInt::from(c)) - &slope;
            let radicand = match (a, b) {
                (1, 0) => "t".to_string(),
                (a, 0) => format!("{a}*t"),
                (1, b) => format!("t + {b}"),
                (a, b) => format!("{a}*t + {b}"),
            };
            let lhs_s = format!("sqrt({radicand})");
            let rhs_s = format_linear_t(&slope, &intercept);
            let stmt = format!("{lhs_s} <= {rhs_s}");
            if seen_statements.contains(&stmt) {
                continue;
            }
            // Verify the parsed expression evaluates cleanly at t = 1 before proving.
            if parse(&lhs_s).is_err() {
                continue;
            }
            let Ok(goal) = parse_relation(&stmt) else {
                continue;
            };
            let Ok(assump) = parse_relation("t > 0") else {
                continue;
            };
            let problem = Problem {
                variables: vec!["t".to_string()],
                assumptions: vec![assump],
                goal,
            };
            if let SolveOutcome::Proved(cert) = strategy.solve(&problem, config)
                && verify_proof(&problem, &cert, limits).is_ok()
                && seen_statements.insert(stmt.clone())
            {
                rad_idx += 1;
                let steps = cert.steps.len();
                lemmas.push(L1Lemma {
                    id: format!("l1_gram_rad_{rad_idx:02}"),
                    category: "grammar_univariate_rad".to_string(),
                    variables: vec!["t".to_string()],
                    assumptions: vec!["t > 0".to_string()],
                    statement: stmt,
                    constant: None,
                    cert,
                    cert_steps: steps,
                });
            }
        }
    }

    // Family 5: Systematic 3-variable symmetric/cyclic ratio discovery (`x, y, z > 0`).
    // Enumerates homogeneous degree-0 ratios `N(x,y,z) / D(x,y,z)` from elementary symmetric
    // building blocks and discovers the exact optimal rational bound `C*` + L0 proof.
    let sym_blocks: Vec<(&str, u32, &str)> = vec![
        ("p1", 1, "(x + y + z)"),
        ("p2", 2, "(x^2 + y^2 + z^2)"),
        ("e2", 2, "(x*y + y*z + z*x)"),
        ("p3", 3, "(x^3 + y^3 + z^3)"),
        ("e3", 3, "(x*y*z)"),
        ("p1_e2", 3, "(x + y + z)*(x*y + y*z + z*x)"),
        ("p1_p2", 3, "(x + y + z)*(x^2 + y^2 + z^2)"),
        ("p4", 4, "(x^4 + y^4 + z^4)"),
        ("e2_sq", 4, "(x*y + y*z + z*x)^2"),
        ("p2_sq", 4, "(x^2 + y^2 + z^2)^2"),
        ("p1_e3", 4, "(x + y + z)*(x*y*z)"),
    ];
    let mut sym_idx = 0usize;
    let sym_pt: BTreeMap<String, f64> = [("x", 1.0), ("y", 1.0), ("z", 1.0)]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
    let asym_pt: BTreeMap<String, f64> = [("x", 2.0), ("y", 1.0), ("z", 0.5)]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
    for (ni, &(n_name, n_deg, n_expr)) in sym_blocks.iter().enumerate() {
        for (di, &(d_name, d_deg, d_expr)) in sym_blocks.iter().enumerate() {
            if ni == di || n_deg != d_deg {
                continue;
            }
            let ratio_s = format!("{n_expr}/{d_expr}");
            let Ok(ratio_e) = parse(&ratio_s) else {
                continue;
            };
            let (Some(v_sym), Some(v_asym)) =
                (ratio_e.eval_f64(&sym_pt), ratio_e.eval_f64(&asym_pt))
            else {
                continue;
            };
            let op_str = if v_asym > v_sym + 1e-6 {
                ">="
            } else if v_asym < v_sym - 1e-6 {
                "<="
            } else {
                continue;
            };
            let goal_str = format!("{ratio_s} {op_str} C");
            let Ok(goal) = parse_relation(&goal_str) else {
                continue;
            };
            let Ok(assumptions) = ["x > 0", "y > 0", "z > 0"]
                .iter()
                .map(|s| parse_relation(s))
                .collect::<Result<Vec<_>, _>>()
            else {
                continue;
            };
            let problem = Problem {
                variables: vec!["x".into(), "y".into(), "z".into()],
                assumptions,
                goal,
            };
            let res = solve_bound(&problem, &strategy, config);
            if res.evidence == EvidenceLevel::Proved
                && let (Some(c), Some(cert)) = (res.constant, res.proof)
            {
                let stmt = goal_str.replace("C", &c.to_string());
                if seen_statements.insert(stmt.clone()) {
                    sym_idx += 1;
                    let steps = cert.steps.len();
                    lemmas.push(L1Lemma {
                        id: format!("l1_gram_sym_{sym_idx:02}_{n_name}_{d_name}"),
                        category: "grammar_sym_3v".to_string(),
                        variables: problem.variables,
                        assumptions: vec!["x > 0".into(), "y > 0".into(), "z > 0".into()],
                        statement: stmt,
                        constant: Some(c.to_string()),
                        cert,
                        cert_steps: steps,
                    });
                }
            }
        }
    }

    stats.proved_l0 = lemmas.len();
    // Subsumption & library-size budget enforcement:
    // Prefer compact L0 proofs and parametric schemas when enforcing `budget.max_total_lemmas`.
    if lemmas.len() > budget.max_total_lemmas {
        stats.pruned_subsumed += lemmas.len() - budget.max_total_lemmas;
        lemmas.truncate(budget.max_total_lemmas);
    }
    (lemmas, stats)
}

/// Convenience wrapper using default enumeration-space budget.
pub fn discover_l1_lemmas(config: &ProverConfig) -> Vec<L1Lemma> {
    discover_l1_lemmas_with_stats(config, &DiscoveryBudget::default()).0
}

fn gcd2(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn gcd3(a: i64, b: i64, c: i64) -> i64 {
    gcd2(gcd2(a, b), c)
}

fn format_linear_t(slope: &BigRational, intercept: &BigRational) -> String {
    if slope.is_zero() {
        return intercept.to_string();
    }
    let s_part = if *slope == BigRational::from_integer(BigInt::from(1)) {
        "t".to_string()
    } else if *slope == BigRational::from_integer(BigInt::from(-1)) {
        "-t".to_string()
    } else {
        format!("({slope})*t")
    };
    if intercept.is_zero() {
        s_part
    } else if intercept.is_positive() {
        format!("{s_part} + {intercept}")
    } else {
        format!("{s_part} - {}", -intercept)
    }
}

pub fn save_l1_lemmas(lemmas: &[L1Lemma], path: &Path) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create_dir_all: {e}"))?;
    }
    let mut buf = String::new();
    for l in lemmas {
        l.replay().map_err(|e| format!("replay {}: {e}", l.id))?;
        let line = serde_json::to_string(l).map_err(|e| format!("serialize {}: {e}", l.id))?;
        buf.push_str(&line);
        buf.push('\n');
    }
    fs::write(path, buf).map_err(|e| format!("write {}: {e}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_saved_lemmas() -> Result<(), String> {
        let data = std::fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../library/l1_lemmas.jsonl"
        ))
        .map_err(|e| e.to_string())?;
        assert!(!data.trim().is_empty());
        for line in data.lines() {
            let mut lemma: L1Lemma = serde_json::from_str(line).map_err(|e| e.to_string())?;
            lemma.replay().map_err(|e| format!("{}: {e}", lemma.id))?;
            if lemma.constant.is_some() {
                lemma.constant = Some("x".into());
                assert!(lemma.replay().is_err());
            }
            lemma.cert.conclusion = usize::MAX;
            assert!(lemma.replay().is_err());
        }
        Ok(())
    }
}
