//! Leak-free L1 Lemma Discovery Engine.
//! Generates reusable parameterized lemmas purely from L0 axioms and general mathematical
//! templates (ZERO access to `benchmarks/`), proves every lemma from L0, verifies it via
//! `verify::verify_proof`, deduplicates, and exports to `library/l1_lemmas.jsonl`.

use crate::BaselineStrategy;
use crate::bound_rel::solve_bound;
use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{PolyLimits, RelOp, parse_relation};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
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

/// Run leak-free L1 discovery from general elementary templates (2-var, 3-var, univariate
/// convex/concave tangent bounds). Never reads any benchmark file.
pub fn discover_l1_lemmas(config: &ProverConfig) -> Vec<L1Lemma> {
    let strategy = BaselineStrategy;
    let limits = PolyLimits::default();
    let mut lemmas = Vec::new();
    let mut seen_statements = BTreeSet::new();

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

    lemmas
}

pub fn save_l1_lemmas(lemmas: &[L1Lemma], path: &Path) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create_dir_all: {e}"))?;
    }
    let mut buf = String::new();
    for l in lemmas {
        let line = serde_json::to_string(l).map_err(|e| format!("serialize {}: {e}", l.id))?;
        buf.push_str(&line);
        buf.push('\n');
    }
    fs::write(path, buf).map_err(|e| format!("write {}: {e}", path.display()))
}
