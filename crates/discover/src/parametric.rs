//! Research-Grade Parametric Sharp-Constant Inequality Discovery Harness (Zero Benchmark Leakage).
//!
//! Explores high-dimensional (3-5 variable), weighted asymmetric, and constrained parametric
//! inequality families to discover sharp constants `C*(params)` via:
//!   1. Multi-start numerical optimization + exact algebraic constant recognition (`solve_bound`),
//!   2. Exact counterexample screening,
//!   3. Independent pure-L0 proof verification (`verify::verify_proof`).
//!
//! Every exported candidate strictly separates `EvidenceLevel` (`Proved` vs `Numeric`) and sets
//! `literature_checked: false` so novelty is never claimed prior to a literature check.

use expr::{PolyLimits, parse_relation};
use prover::BaselineStrategy;
use prover::bound_rel::solve_bound;
use prover::strategy::ProverConfig;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use verify::{EvidenceLevel, Problem, ProofCert, verify_proof};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParametricCandidate {
    pub id: String,
    pub family: String,
    pub params: BTreeMap<String, i64>,
    pub variables: Vec<String>,
    pub assumptions: Vec<String>,
    pub template_goal: String,
    pub sharp_constant: String,
    pub evidence: EvidenceLevel,
    pub literature_checked: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cert: Option<ProofCert>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cert_steps: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct ParametricDiscoveryBudget {
    pub max_candidates: usize,
}

impl Default for ParametricDiscoveryBudget {
    fn default() -> Self {
        Self { max_candidates: 40 }
    }
}

/// Run leak-free parametric sharp-constant discovery across weighted 3-var/4-var/5-var families.
pub fn discover_parametric_bounds(budget: &ParametricDiscoveryBudget) -> Vec<ParametricCandidate> {
    let strategy = BaselineStrategy;
    let config = ProverConfig::default();
    let limits = PolyLimits::default();
    let mut results = Vec::new();
    let mut tested = 0usize;

    let mut try_item = |id: String,
                        family: &str,
                        params: BTreeMap<String, i64>,
                        vars: Vec<&str>,
                        assumps: Vec<&str>,
                        goal_str: String| {
        if tested >= budget.max_candidates {
            return;
        }
        tested += 1;
        let Ok(parsed_assumps) = assumps
            .iter()
            .map(|s| parse_relation(s))
            .collect::<Result<Vec<_>, _>>()
        else {
            return;
        };
        let Ok(goal) = parse_relation(&goal_str) else {
            return;
        };
        let prob = Problem {
            variables: vars.iter().map(|s| (*s).to_string()).collect(),
            assumptions: parsed_assumps,
            goal,
        };
        let outcome = solve_bound(&prob, &strategy, &config);
        if outcome.evidence == EvidenceLevel::Proved
            && let (Some(c_expr), Some(cert)) = (outcome.constant, outcome.proof)
        {
            // Independent L0 re-verification on the concrete bound problem!
            let mut sub = BTreeMap::new();
            sub.insert("C".to_string(), c_expr.clone());
            let concrete = Problem {
                variables: prob.variables.clone(),
                assumptions: prob.assumptions.clone(),
                goal: expr::Relation {
                    lhs: prob.goal.lhs.substitute(&sub),
                    op: prob.goal.op,
                    rhs: prob.goal.rhs.substitute(&sub),
                },
            };
            if verify_proof(&concrete, &cert, limits).is_ok() {
                let steps = cert.step_count();
                results.push(ParametricCandidate {
                    id,
                    family: family.to_string(),
                    params,
                    variables: vars.iter().map(|s| (*s).to_string()).collect(),
                    assumptions: assumps.iter().map(|s| (*s).to_string()).collect(),
                    template_goal: goal_str,
                    sharp_constant: c_expr.to_string(),
                    evidence: EvidenceLevel::Proved,
                    literature_checked: false,
                    witness: outcome
                        .witness
                        .map(|w| w.into_iter().map(|(k, v)| (k, v.to_string())).collect()),
                    cert: Some(cert),
                    cert_steps: Some(steps),
                });
            }
        }
    };

    // Family 1: Weighted asymmetric 3-var Nesbitt/cyclic rational family:
    // `a/(p*b + q*c) + b/(p*c + q*a) + c/(p*a + q*b) >= C*(p, q)` (`a, b, c > 0`).
    for p in 1..=4i64 {
        for q in 1..=4i64 {
            if p == 1 && q == 1 {
                continue; // classic Nesbitt
            }
            let mut params = BTreeMap::new();
            params.insert("p".to_string(), p);
            params.insert("q".to_string(), q);
            try_item(
                format!("param_nesbitt3_p{p}_q{q}"),
                "weighted_cyclic_3var_rational",
                params,
                vec!["a", "b", "c"],
                vec!["a > 0", "b > 0", "c > 0"],
                format!("a/({p}*b + {q}*c) + b/({p}*c + {q}*a) + c/({p}*a + {q}*b) >= C"),
            );
        }
    }

    // Family 2: Weighted 4-var cyclic rational family (Shapiro-type asymmetric weights):
    // `a/(p*b + q*c + r*d) + ... >= C*(p, q, r)` (`a, b, c, d > 0`).
    for (p, q, r) in [
        (1, 2, 1),
        (2, 1, 1),
        (1, 1, 2),
        (1, 2, 3),
        (2, 3, 1),
        (3, 1, 2),
    ] {
        let mut params = BTreeMap::new();
        params.insert("p".to_string(), p);
        params.insert("q".to_string(), q);
        params.insert("r".to_string(), r);
        try_item(
            format!("param_shapiro4_p{p}_q{q}_r{r}"),
            "weighted_cyclic_4var_rational",
            params,
            vec!["a", "b", "c", "d"],
            vec!["a > 0", "b > 0", "c > 0", "d > 0"],
            format!(
                "a/({p}*b + {q}*c + {r}*d) + b/({p}*c + {q}*d + {r}*a) + c/({p}*d + {q}*a + {r}*b) + d/({p}*a + {q}*b + {r}*c) >= C"
            ),
        );
    }

    // Family 3: 4-variable constrained separable rational family on `a^2+b^2+c^2+d^2 = 4`:
    // `1/(p + q*a^2) + 1/(p + q*b^2) + 1/(p + q*c^2) + 1/(p + q*d^2) <= C*(p, q)`.
    for (p, q) in [(3, 1), (5, 1), (7, 1), (5, 2), (7, 3), (9, 2)] {
        let mut params = BTreeMap::new();
        params.insert("p".to_string(), p);
        params.insert("q".to_string(), q);
        try_item(
            format!("param_sphere4_p{p}_q{q}"),
            "constrained_4var_sphere_rational",
            params,
            vec!["a", "b", "c", "d"],
            vec!["a > 0", "b > 0", "c > 0", "d > 0", "a^2+b^2+c^2+d^2 = 4"],
            format!("1/({p}+{q}*a^2) + 1/({p}+{q}*b^2) + 1/({p}+{q}*c^2) + 1/({p}+{q}*d^2) <= C"),
        );
    }

    // Family 4: 5-variable cyclic rational family:
    // `a/(p*b + q*c) + b/(p*c + q*d) + c/(p*d + q*e) + d/(p*e + q*a) + e/(p*a + q*b) >= C*(p, q)`.
    for (p, q) in [(1, 1), (1, 2), (2, 1), (2, 3)] {
        let mut params = BTreeMap::new();
        params.insert("p".to_string(), p);
        params.insert("q".to_string(), q);
        try_item(
            format!("param_cyclic5_p{p}_q{q}"),
            "weighted_cyclic_5var_rational",
            params,
            vec!["a", "b", "c", "d", "e"],
            vec!["a > 0", "b > 0", "c > 0", "d > 0", "e > 0"],
            format!(
                "a/({p}*b+{q}*c) + b/({p}*c+{q}*d) + c/({p}*d+{q}*e) + d/({p}*e+{q}*a) + e/({p}*a+{q}*b) >= C"
            ),
        );
    }

    results
}
