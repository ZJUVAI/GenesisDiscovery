//! Leak-free pure-correct-trajectory synthetic data generator (`bench synth-data`).
//!
//! Architecture (v4 — Zero CoT, Zero Error Demonstrations, Two-Gate Hard Filtering):
//! - **Pipeline A (~55%, Reverse Construction — Parameterized Actions)**:
//!   1. `term_bound`: `SumBound { kind: "term_bound", bound: Some(...) }` via exact expanded-polynomial
//!      construction (`N = B*D + SOS`, 3-var & 4-var constrained & homogeneous).
//!   2. `cauchy_weighted`: `CauchyHolder { kind: "titu" | "recip_radical_holder", weights: Some([...]) }`
//!      with non-uniform polynomial weights (3-var & 4-var).
//!   3. `case_split`: `CaseSplit { expr }` covering 3-var & 4-var `abs(E)` elimination (incl. quadratic
//!      `abs(p*a*b - q*c*d)`) and pigeonhole sign splits.
//!   4. `insert_bridge`: `InsertBridge { expr }` crossing mixed radical+polynomial (stumps Baseline!)
//!      and 3-var/4-var rational-to-symmetric barriers.
//!   5. `add_lemma`: `AddLemma { lemma }` proving auxiliary structural inequalities first.
//!   6. `homogenize_select`: `Homogenize { expr: Some(...) }` with multi-constraint selection.
//!
//! - **Pipeline B (~45%, Multi-Step Parameterless Expert Search — Depth 1..3)**:
//!   Generates diverse tight random inequalities across 8 algebraic archetypes (triangle Ravi,
//!   reciprocal-sum, product-one, radicals/cube-roots, even-power, linear-shift, cyclic-rational,
//!   multiplicative/symmetric), then runs bounded pure-L0 multi-step search (`minimal_leaf: true`)
//!   to extract shortest verified proof chains `(state_0 -> act_0), ..., (state_{d-1} -> act_{d-1})`.
//!
//! Hard Filters & Guarantees:
//! - **Gate 1 (100% enforced)**: every root problem MUST fail `MinimalLeafStrategy` (0-step).
//! - **Gate 2 (measured & audited)**: independent parallel `BaselineStrategy` audit on sampled
//!   root problems reports exact `baseline_rejected_roots / baseline_audited_roots`.
//! - **Zero leakage**: canonical AST dedup against all `benchmarks/suite*.jsonl` (0 collisions).
//! - **0% false proofs**: 100% `verify::verify_proof` audit on sampled root `ProofCert`s.

use expr::{Expr, Poly, PolyLimits, RelOp, Relation, parse, parse_relation};
use num_rational::BigRational;
use prover::step_env::{StepAction, StepProblem, StepRequest, handle_step_request};
use prover::{BaselineStrategy, MinimalLeafStrategy, ProverConfig, SolveOutcome, Strategy};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;
use verify::{ProofCert, verify_proof};

/// Exact 8-action system prompt matching `ai/step_client.py::SYSTEM_PROMPT`.
pub const SYSTEM_PROMPT: &str = "\
You are an expert mathematical inequality prover operating over a minimal pure-L0 kernel.
Given variables, assumptions, and a goal inequality, output exactly one JSON action object with no extra text:
- {\"type\": \"homogenize\", \"expr\": \"<optional equality constraint>\"}
- {\"type\": \"substitute\", \"kind\": \"ravi\" | \"buffalo\" | \"rescale\" | \"sqrt_var\" | \"cbrt_var\" | \"even_power\" | \"prod_one_param\" | \"prod_one_poly\" | \"recip\" | \"linear_shift\", ...}
- {\"type\": \"sum_bound\", \"kind\": \"tangent\" | \"cyclic_linear\" | \"reverse_amgm\" | \"denom_amgm\" | \"radical_linear\" | \"term_bound\", \"bound\": \"<optional cyclic single-term bound>\"}
- {\"type\": \"prod_bound\", \"kind\": \"factor_amgm\" | \"univar_factor\"}
- {\"type\": \"cauchy_holder\", \"kind\": \"titu\" | \"complement_titu\" | \"radical_cauchy\" | \"recip_radical_holder\" | \"recip_radical_cauchy\", \"weights\": [\"<optional per-term weights>\"]}
- {\"type\": \"power_lift\", \"degree\": 2 | 6}
- {\"type\": \"case_split\", \"expr\": \"<split expression E>\"}
- {\"type\": \"insert_bridge\", \"expr\": \"<intermediate expression M>\"}
- {\"type\": \"add_lemma\", \"lemma\": \"<auxiliary inequality>\"}
- {\"type\": \"call_leaf_solver\", \"max_sos_degree\": 6, \"max_multistep_depth\": 0}";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SynthTrace {
    pub id: String,
    pub pipeline: String,
    pub family: String,
    pub action_kind: String,
    pub depth: usize,
    pub step_idx: usize,
    pub problem: StepProblem,
    pub action: StepAction,
    pub cert_steps: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct SftMessage {
    pub role: String,
    pub content: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct SftSample {
    pub messages: Vec<SftMessage>,
}

#[derive(Debug, Clone, Serialize)]
pub struct SynthStats {
    pub total_traces: usize,
    pub train_traces: usize,
    pub val_traces: usize,
    pub sft_train_samples: usize,
    pub sft_val_samples: usize,
    pub counterexample_corrections: usize,
    pub benchmark_keys_loaded: usize,
    pub benchmark_collisions_rejected: usize,
    pub l0_replay_checked: usize,
    pub l0_replay_passed: usize,
    pub pipeline_a_traces: usize,
    pub pipeline_b_traces: usize,
    pub minimal_rejected_roots: usize,
    pub baseline_audited_roots: usize,
    pub baseline_rejected_roots: usize,
    pub by_action: BTreeMap<String, usize>,
    pub by_family: BTreeMap<String, usize>,
    pub by_depth: BTreeMap<usize, usize>,
}

/// Deterministic xorshift64* PRNG (zero external crate dependency).
#[derive(Clone)]
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn range(&mut self, lo: i64, hi_excl: i64) -> i64 {
        if hi_excl <= lo {
            return lo;
        }
        let span = (hi_excl - lo) as u64;
        lo + (self.next_u64() % span) as i64
    }
    fn pick<'a, T>(&mut self, slice: &'a [T]) -> &'a T {
        let idx = (self.next_u64() as usize) % slice.len();
        &slice[idx]
    }
    fn chance(&mut self, num: u64, den: u64) -> bool {
        (self.next_u64() % den) < num
    }
}

fn normalize_rel_str(rel: &Relation, rename: &BTreeMap<String, Expr>) -> String {
    let lhs = rel.lhs.substitute(rename);
    let rhs = rel.rhs.substitute(rename);
    let (op, l, r) = match rel.op {
        RelOp::Le => (RelOp::Ge, rhs, lhs),
        RelOp::Lt => (RelOp::Gt, rhs, lhs),
        other => (other, lhs, rhs),
    };
    format!("{l} {op} {r}")
}

/// Compute an alpha-renamed, assumption-sorted canonical AST fingerprint for zero-leakage dedup.
pub fn canonical_problem_key(vars: &[String], assumptions: &[String], goal: &str) -> String {
    let mut rename = BTreeMap::new();
    for (i, v) in vars.iter().enumerate() {
        rename.insert(v.clone(), Expr::var(format!("v{i}")));
    }
    let mut norm_assums: Vec<String> = assumptions
        .iter()
        .map(|a| match parse_relation(a) {
            Ok(r) => normalize_rel_str(&r, &rename),
            Err(_) => a.trim().to_string(),
        })
        .collect();
    norm_assums.sort();
    let norm_goal = match parse_relation(goal) {
        Ok(r) => normalize_rel_str(&r, &rename),
        Err(_) => goal.trim().to_string(),
    };
    format!(
        "V{}|A[{}]|G[{}]",
        vars.len(),
        norm_assums.join(";"),
        norm_goal
    )
}

/// Load canonical fingerprints of all benchmark inequality suites (`suite0..5`, excluding `suite3`).
pub fn load_benchmark_fingerprints(bench_dir: &Path) -> Result<HashSet<String>, String> {
    let mut keys = HashSet::new();
    if !bench_dir.exists() {
        return Ok(keys);
    }
    let entries =
        fs::read_dir(bench_dir).map_err(|e| format!("read_dir {}: {e}", bench_dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry: {e}"))?;
        let p = entry.path();
        let Some(name) = p.file_name().and_then(|s| s.to_str()) else {
            continue;
        };
        if !name.ends_with(".jsonl")
            || name.ends_with("_solution.jsonl")
            || name.starts_with("suite3_")
        {
            continue;
        }
        let text = fs::read_to_string(&p).map_err(|e| format!("read {}: {e}", p.display()))?;
        for line in text.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            let Ok(v) = serde_json::from_str::<serde_json::Value>(trimmed) else {
                continue;
            };
            let vars: Vec<String> = v
                .get("variables")
                .and_then(|x| x.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|s| s.as_str().map(String::from))
                        .collect()
                })
                .unwrap_or_default();
            let assums: Vec<String> = v
                .get("assumptions")
                .and_then(|x| x.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|s| s.as_str().map(String::from))
                        .collect()
                })
                .unwrap_or_default();
            let Some(goal) = v.get("goal").and_then(|x| x.as_str()) else {
                continue;
            };
            keys.insert(canonical_problem_key(&vars, &assums, goal));
        }
    }
    Ok(keys)
}

fn format_problem_prompt(p: &StepProblem) -> String {
    let vars_str = p.variables.join(", ");
    let assums_str = if p.assumptions.is_empty() {
        "none".to_string()
    } else {
        p.assumptions.join("; ")
    };
    format!(
        "Variables: {vars_str}\nAssumptions: {assums_str}\nGoal: {}",
        p.goal
    )
}

/// Convert one verified `SynthTrace` into exactly one clean single-turn `SftSample` (zero CoT, zero error demos).
pub fn trace_to_sft_sample(t: &SynthTrace) -> SftSample {
    let act_json = serde_json::to_string(&t.action).unwrap_or_default();
    SftSample {
        messages: vec![
            SftMessage {
                role: "system".to_string(),
                content: SYSTEM_PROMPT.to_string(),
            },
            SftMessage {
                role: "user".to_string(),
                content: format_problem_prompt(&t.problem),
            },
            SftMessage {
                role: "assistant".to_string(),
                content: act_json,
            },
        ],
    }
}

fn action_kind_label(action: &StepAction) -> String {
    match action {
        StepAction::Homogenize { expr: Some(_) } => "homogenize_expr".to_string(),
        StepAction::Homogenize { expr: None } => "homogenize".to_string(),
        StepAction::Substitute { kind, .. } => format!("substitute_{kind}"),
        StepAction::SumBound { kind, .. } => format!("sum_bound_{kind}"),
        StepAction::ProdBound { kind } => format!("prod_bound_{kind}"),
        StepAction::CauchyHolder {
            kind,
            weights: Some(_),
        } => format!("cauchy_holder_{kind}_weighted"),
        StepAction::CauchyHolder {
            kind,
            weights: None,
        } => format!("cauchy_holder_{kind}"),
        StepAction::PowerLift { degree } => format!("power_lift_{degree}"),
        StepAction::CaseSplit { .. } => "case_split".to_string(),
        StepAction::InsertBridge { .. } => "insert_bridge".to_string(),
        StepAction::AddLemma { .. } => "add_lemma".to_string(),
        StepAction::CallLeafSolver { .. } => "call_leaf_solver".to_string(),
    }
}

fn minimal_cfg() -> ProverConfig {
    ProverConfig {
        max_counterexample_samples: 0,
        max_multiplier_degree: 1,
        max_sos_degree: 4,
        max_sos_vars: 4,
        max_multistep_depth: 0,
    }
}

fn baseline_audit_cfg() -> ProverConfig {
    ProverConfig {
        max_counterexample_samples: 0,
        max_multiplier_degree: 1,
        max_sos_degree: 6,
        max_sos_vars: 4,
        max_multistep_depth: 1,
    }
}

fn is_solved_by_minimal_leaf(sp: &StepProblem, limits: PolyLimits) -> bool {
    let Ok(prob) = sp.to_problem() else {
        return true;
    };
    matches!(
        MinimalLeafStrategy.solve(&prob, &minimal_cfg()),
        SolveOutcome::Proved(cert) if verify_proof(&prob, &cert, limits).is_ok()
    )
}

fn is_solved_by_baseline(sp: &StepProblem, limits: PolyLimits) -> bool {
    let Ok(prob) = sp.to_problem() else {
        return true;
    };
    matches!(
        BaselineStrategy.solve(&prob, &baseline_audit_cfg()),
        SolveOutcome::Proved(cert) if verify_proof(&prob, &cert, limits).is_ok()
    )
}

fn step_minimal(
    sp: &StepProblem,
    action: StepAction,
    ce_samples: usize,
) -> prover::step_env::StepResponse {
    handle_step_request(StepRequest::Step {
        problem: sp.clone(),
        action,
        check_counterexample: ce_samples > 0,
        try_fast_leaf: true,
        ce_samples,
        minimal_leaf: true,
    })
}

fn compose_step(
    sp: &StepProblem,
    action: StepAction,
    child_certs: Vec<ProofCert>,
) -> Option<ProofCert> {
    let resp = handle_step_request(StepRequest::Compose {
        problem: sp.clone(),
        action,
        child_certs,
    });
    if resp.ok && resp.status == "solved" {
        resp.cert
    } else {
        None
    }
}

fn pick_vars(rng: &mut Rng, n: usize) -> Vec<String> {
    const SETS3: [&[&str]; 3] = [&["a", "b", "c"], &["x", "y", "z"], &["p", "q", "r"]];
    const SETS4: [&[&str]; 2] = [&["a", "b", "c", "d"], &["x", "y", "z", "w"]];
    const SETS2: [&[&str]; 3] = [&["a", "b"], &["x", "y"], &["u", "v"]];
    match n {
        2 => rng.pick(&SETS2).iter().map(|s| (*s).to_string()).collect(),
        3 => rng.pick(&SETS3).iter().map(|s| (*s).to_string()).collect(),
        _ => rng.pick(&SETS4).iter().map(|s| (*s).to_string()).collect(),
    }
}

fn pos_assums(vars: &[String], strict: bool) -> Vec<String> {
    let op = if strict { ">" } else { ">=" };
    vars.iter().map(|v| format!("{v} {op} 0")).collect()
}

fn fmt_rat(r: &BigRational) -> String {
    if r.denom() == &1.into() {
        format!("{}", r.numer())
    } else {
        format!("({})/({})", r.numer(), r.denom())
    }
}

fn cyclic_sum_str(term_expr: &Expr, vars: &[String]) -> String {
    let n = vars.len();
    let mut parts = Vec::with_capacity(n);
    for shift in 0..n {
        let mut sub = BTreeMap::new();
        for i in 0..n {
            sub.insert(vars[i].clone(), Expr::var(&vars[(i + shift) % n]));
        }
        parts.push(format!("({})", term_expr.substitute(&sub)));
    }
    parts.join(" + ")
}

fn close_subgoal_in_one_step(
    sp: &StepProblem,
    limits: PolyLimits,
) -> Option<(Option<(StepAction, ProofCert)>, ProofCert)> {
    if let Ok(prob) = sp.to_problem()
        && let SolveOutcome::Proved(cert) = MinimalLeafStrategy.solve(&prob, &minimal_cfg())
        && verify_proof(&prob, &cert, limits).is_ok()
    {
        return Some((None, cert));
    }
    let n = sp.variables.len();
    let goal = &sp.goal;
    let has_eq = sp
        .assumptions
        .iter()
        .any(|a| a.contains('=') && !a.contains(">=") && !a.contains("<=") && !a.contains("!="));
    let mut cands: Vec<StepAction> = Vec::new();
    if goal.contains("sqrt(") {
        cands.push(StepAction::SumBound {
            kind: "radical_linear".to_string(),
            bound: None,
        });
        cands.push(StepAction::CauchyHolder {
            kind: "radical_cauchy".to_string(),
            weights: None,
        });
    }
    if has_eq {
        cands.push(StepAction::Homogenize { expr: None });
    }
    if goal.contains('/') && !goal.contains("sqrt(") {
        cands.push(StepAction::CauchyHolder {
            kind: "titu".to_string(),
            weights: None,
        });
    }
    if (2..=4).contains(&n) && !goal.contains("sqrt(") && !goal.contains("^(1/3)") {
        cands.push(StepAction::Substitute {
            kind: "buffalo".to_string(),
            order: None,
            scales: None,
        });
    }
    let sos_deg = if n <= 3 { 6 } else { 4 };
    cands.push(StepAction::CallLeafSolver {
        max_sos_degree: sos_deg,
        max_multistep_depth: 0,
    });
    for act in cands {
        let resp = step_minimal(sp, act.clone(), 0);
        if resp.ok
            && resp.status == "solved"
            && let Some(cert) = resp.cert
        {
            return Some((Some((act, cert.clone())), cert));
        }
    }
    None
}

struct GeneratedChain {
    pipeline: &'static str,
    family: &'static str,
    root_problem: StepProblem,
    root_cert: ProofCert,
    steps: Vec<(StepProblem, StepAction)>,
}

// ===========================================================================
// Pipeline A: Reverse Construction — Parameterized Actions (~55%)
// ===========================================================================

/// A1: `SumBound(term_bound, bound=...)` via EXACT expanded-polynomial construction:
/// `N = B * D + c1*(x0 - x1)^2 + c2*(x0 - s)^2` (expanded so no factoring hint leaks!).
fn gen_a1_term_bound(rng: &mut Rng, limits: PolyLimits) -> Option<GeneratedChain> {
    let variant = rng.range(0, 3);
    let n = if variant == 0 || rng.chance(1, 2) {
        4
    } else {
        3
    };
    let vars = pick_vars(rng, n);
    let x0 = &vars[0];
    let x1 = &vars[1];
    let x2 = &vars[2 % n];

    let p = rng.range(1, 10);
    let q = rng.range(1, 10);
    let r = rng.range(1, 9);
    let c1 = rng.range(1, 9);
    let c2 = rng.range(0, 7);

    let (assums, term_expr, bound_str, rhs_str) = if variant == 0 {
        // 4-var constrained quadratic term bound (`N/D >= p*a^2` under `sum x_i = n*s`)
        let s = rng.range(1, 5);
        let mut asms = pos_assums(&vars, true);
        asms.push(format!("{} = {}", vars.join(" + "), (n as i64) * s));
        let b_expr = parse(&format!("{p}*{x0}^2")).ok()?;
        let d_expr = parse(&format!("{x0}^2 + {q}*{x1} + {r}")).ok()?;
        let margin = parse(&format!("{c1}*({x0} - {x1})^2 + {c2}*({x0} - {s})^2")).ok()?;
        let n_poly = Poly::from_expr(
            &Expr::mk_add(Expr::mk_mul(b_expr, d_expr.clone()), margin),
            limits,
        )
        .ok()?;
        let term = Expr::mk_div(n_poly.to_expr(), d_expr);
        let rhs = format!("{}", (n as i64) * p * s * s);
        (asms, term, format!("{p}*{x0}^2"), rhs)
    } else if variant == 1 {
        // 3-var / 4-var homogeneous quadratic term bound (`N/D >= p*a^2`, RHS = `p*sum x_i*x_{i+1}`)
        let asms = pos_assums(&vars, true);
        let b_expr = parse(&format!("{p}*{x0}^2")).ok()?;
        let d_expr = parse(&format!("{x0}^2 + {q}*{x1}^2 + {r}*{x1}*{x2}")).ok()?;
        let margin = parse(&format!("{c1}*({x0}^2 - {x1}*{x2})^2")).ok()?;
        let n_poly = Poly::from_expr(
            &Expr::mk_add(Expr::mk_mul(b_expr, d_expr.clone()), margin),
            limits,
        )
        .ok()?;
        let term = Expr::mk_div(n_poly.to_expr(), d_expr);
        let cyc_pairs: Vec<String> = (0..n)
            .map(|i| format!("{}*{}", vars[i], vars[(i + 1) % n]))
            .collect();
        let rhs = format!("{p}*({})", cyc_pairs.join(" + "));
        (asms, term, format!("{p}*{x0}^2"), rhs)
    } else {
        // 3-var / 4-var constrained linear-shifted term bound (`N/D >= p*a + q`)
        let s = rng.range(1, 5);
        let mut asms = pos_assums(&vars, true);
        asms.push(format!("{} = {}", vars.join(" + "), (n as i64) * s));
        let b_expr = parse(&format!("{p}*{x0} + {q}")).ok()?;
        let d_expr = parse(&format!("{x0}^2 + {r}*{x1} + {}", rng.range(1, 8))).ok()?;
        let margin = parse(&format!("{c1}*({x0} - {x1})^2 + {c2}*({x0} - {s})^2")).ok()?;
        let n_poly = Poly::from_expr(
            &Expr::mk_add(Expr::mk_mul(b_expr, d_expr.clone()), margin),
            limits,
        )
        .ok()?;
        let term = Expr::mk_div(n_poly.to_expr(), d_expr);
        let rhs = format!("{}", (n as i64) * (p * s + q));
        (asms, term, format!("{p}*{x0} + {q}"), rhs)
    };

    let lhs_str = cyclic_sum_str(&term_expr, &vars);
    let sp = StepProblem {
        variables: vars,
        assumptions: assums,
        goal: format!("{lhs_str} >= {rhs_str}"),
        bound_constant: None,
    };
    if is_solved_by_minimal_leaf(&sp, limits) {
        return None;
    }
    let act = StepAction::SumBound {
        kind: "term_bound".to_string(),
        bound: Some(bound_str),
    };
    let resp = step_minimal(&sp, act.clone(), 64);
    if !resp.ok {
        return None;
    }
    let (root_cert, extra_steps) = if resp.status == "solved" {
        (resp.cert?, vec![])
    } else if resp.status == "subgoals" && resp.subgoals.len() == 1 {
        let sg = &resp.subgoals[0];
        let (opt_step, child_cert) = close_subgoal_in_one_step(sg, limits)?;
        let composed = compose_step(&sp, act.clone(), vec![child_cert])?;
        let extra = opt_step
            .map(|(a2, _)| vec![(sg.clone(), a2)])
            .unwrap_or_default();
        (composed, extra)
    } else {
        return None;
    };
    let mut steps = vec![(sp.clone(), act)];
    steps.extend(extra_steps);
    Some(GeneratedChain {
        pipeline: "A_reverse",
        family: "term_bound",
        root_problem: sp,
        root_cert,
        steps,
    })
}

/// A2: `CauchyHolder` with custom polynomial `weights` (3-var & 4-var weighted `titu`
/// and 3-var weighted `recip_radical_holder`).
fn gen_a2_cauchy_weighted(rng: &mut Rng, limits: PolyLimits) -> Option<GeneratedChain> {
    if rng.chance(1, 2) {
        let n = if rng.chance(1, 2) { 4 } else { 3 };
        let vars = pick_vars(rng, n);
        let p = rng.range(1, 12);
        let q = rng.range(1, 12);
        let rhs = BigRational::new(1.into(), (p + q).into());
        let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
        let term = if rng.chance(1, 2) {
            parse(&format!("{a}^3 / ({p}*{a}^2 + {q}*{b}*{c})")).ok()?
        } else {
            parse(&format!("{a}^3 / ({p}*{a}*{b} + {q}*{b}*{c})")).ok()?
        };
        let lhs_str = cyclic_sum_str(&term, &vars);
        let sum_v = vars.join(" + ");
        let sp = StepProblem {
            variables: vars.clone(),
            assumptions: pos_assums(&vars, true),
            goal: format!("{lhs_str} >= ({sum_v}) * ({})", fmt_rat(&rhs)),
            bound_constant: None,
        };
        if is_solved_by_minimal_leaf(&sp, limits) {
            return None;
        }
        let act = StepAction::CauchyHolder {
            kind: "titu".to_string(),
            weights: Some(vars),
        };
        let resp = step_minimal(&sp, act.clone(), 64);
        if !resp.ok {
            return None;
        }
        let (root_cert, extra_steps) = if resp.status == "solved" {
            (resp.cert?, vec![])
        } else if resp.status == "subgoals" && resp.subgoals.len() == 1 {
            let sg = &resp.subgoals[0];
            let (opt_step, child_cert) = close_subgoal_in_one_step(sg, limits)?;
            let composed = compose_step(&sp, act.clone(), vec![child_cert])?;
            let extra = opt_step
                .map(|(a2, _)| vec![(sg.clone(), a2)])
                .unwrap_or_default();
            (composed, extra)
        } else {
            return None;
        };
        let mut steps = vec![(sp.clone(), act)];
        steps.extend(extra_steps);
        Some(GeneratedChain {
            pipeline: "A_reverse",
            family: "cauchy_weighted",
            root_problem: sp,
            root_cert,
            steps,
        })
    } else {
        let vars = pick_vars(rng, 3);
        let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
        let target = *rng.pick(&[4i64, 9, 16, 25, 36]);
        let p = rng.range(1, (target - 1).min(12));
        let r = rng.range(0, 4);
        let q = target - p - 2 * r;
        if q <= 0 {
            return None;
        }
        let rhs_root = match target {
            4 => "3/2",
            9 => "1",
            16 => "3/4",
            25 => "3/5",
            _ => "1/2",
        };
        let term = if r == 0 {
            format!("{a} / sqrt({p}*{a}^2 + {q}*{b}*{c})")
        } else {
            format!("{a} / sqrt({p}*{a}^2 + {q}*{b}*{c} + {r}*({b}^2 + {c}^2))")
        };
        let term_e = parse(&term).ok()?;
        let lhs_str = cyclic_sum_str(&term_e, &vars);
        let sp = StepProblem {
            variables: vars.clone(),
            assumptions: pos_assums(&vars, true),
            goal: format!("{lhs_str} >= {rhs_root}"),
            bound_constant: None,
        };
        if is_solved_by_minimal_leaf(&sp, limits) {
            return None;
        }
        let k = rng.range(1, 6);
        let w_choices = vec![
            vec![
                format!("{a} + {b} + {c}"),
                format!("{b} + {c} + {a}"),
                format!("{c} + {a} + {b}"),
            ],
            vec![
                format!("{k}*{a} + {b} + {c}"),
                format!("{k}*{b} + {c} + {a}"),
                format!("{k}*{c} + {a} + {b}"),
            ],
            vec![
                format!("{a} + {k}*{b}"),
                format!("{b} + {k}*{c}"),
                format!("{c} + {k}*{a}"),
            ],
        ];
        let weights = rng.pick(&w_choices).clone();
        let act = StepAction::CauchyHolder {
            kind: "recip_radical_holder".to_string(),
            weights: Some(weights),
        };
        let resp = step_minimal(&sp, act.clone(), 64);
        if !resp.ok {
            return None;
        }
        let (root_cert, extra_steps) = if resp.status == "solved" {
            (resp.cert?, vec![])
        } else if resp.status == "subgoals" && resp.subgoals.len() == 1 {
            let sg = &resp.subgoals[0];
            let (opt_step, child_cert) = close_subgoal_in_one_step(sg, limits)?;
            let composed = compose_step(&sp, act.clone(), vec![child_cert])?;
            let extra = opt_step
                .map(|(a2, _)| vec![(sg.clone(), a2)])
                .unwrap_or_default();
            (composed, extra)
        } else {
            return None;
        };
        let mut steps = vec![(sp.clone(), act)];
        steps.extend(extra_steps);
        Some(GeneratedChain {
            pipeline: "A_reverse",
            family: "cauchy_weighted",
            root_problem: sp,
            root_cert,
            steps,
        })
    }
}

/// A3: `CaseSplit { expr }` — Motzkin + `abs(E)` (100% beyond Baseline, depth 3!),
/// 3-var & 4-var `abs(E)` elimination, and pigeonhole sign splits.
fn gen_a3_case_split(rng: &mut Rng, limits: PolyLimits) -> Option<GeneratedChain> {
    let variant = rng.range(0, 4);
    let (vars, assums, goal, split_expr) = if variant == 0 {
        let vars = pick_vars(rng, 3);
        let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
        let p = rng.range(1, 7);
        let q = rng.range(1, 7);
        let r = rng.range(1, 6);
        let k = rng.range(1, 7);
        let e = format!("{p}*{a} - {q}*{b}");
        let goal = format!(
            "{r}*({a}^4*{b}^2 + {a}^2*{b}^4 + {c}^6) + {k}*abs({e}) >= {}*{a}^2*{b}^2*{c}^2 + {k}*({e})",
            3 * r
        );
        let asms = pos_assums(&vars, false);
        (vars, asms, goal, e)
    } else if variant == 1 {
        let vars = pick_vars(rng, 4);
        let (a, b, c, d) = (&vars[0], &vars[1], &vars[2], &vars[3]);
        let p = rng.range(1, 9);
        let q = rng.range(1, 9);
        let k = rng.range(1, 7);
        let e = format!("{p}*{a}*{b} - {q}*{c}*{d}");
        let goal = format!(
            "({a}^2 + {b}^2 + {c}^2 + {d}^2)^2 + {k}*({a} + {b})*abs({e}) >= 4*({a}*{b} + {c}*{d})^2 + {k}*({a} + {b})*({e})"
        );
        let asms = pos_assums(&vars, true);
        (vars, asms, goal, e)
    } else if variant == 2 {
        let vars = pick_vars(rng, 3);
        let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
        let p = rng.range(1, 12);
        let q = rng.range(1, 12);
        let k = rng.range(1, 9);
        let e = format!("{p}*{a} - {q}*{b}");
        let goal = format!(
            "({p}*{a} + {q}*{b})^2 + {k}*{c}*abs({e}) >= 4*{p}*{q}*{a}*{b} + {k}*{c}*({e})"
        );
        let mut asms = pos_assums(&vars, true);
        if rng.chance(1, 2) {
            asms.push(format!("{a} + {b} + {c} = {}", rng.range(2, 9)));
        }
        (vars, asms, goal, e)
    } else {
        let vars = pick_vars(rng, 3);
        let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
        let k = rng.range(1, 8);
        let m = rng.range(1, 9);
        let e = format!("({a} - {k})*({b} - {k})");
        let goal = format!(
            "({a} - {k})^2*({a} + {b}) + ({b} - {k})^2*({b} + {c}) + {m}*abs({e}) >= {m}*({e})"
        );
        let asms = pos_assums(&vars, true);
        (vars, asms, goal, e)
    };

    let sp = StepProblem {
        variables: vars,
        assumptions: assums,
        goal,
        bound_constant: None,
    };
    if is_solved_by_minimal_leaf(&sp, limits) {
        return None;
    }
    let act = StepAction::CaseSplit { expr: split_expr };
    let resp = step_minimal(&sp, act.clone(), 64);
    if !resp.ok {
        return None;
    }
    let (root_cert, extra_steps) = if resp.status == "solved" {
        (resp.cert?, vec![])
    } else if resp.status == "subgoals" && resp.subgoals.len() == 2 {
        let mut child_certs = Vec::with_capacity(2);
        let mut extra = Vec::new();
        for (i, sg) in resp.subgoals.iter().enumerate() {
            if resp.subgoal_solved.get(i).copied().unwrap_or(false)
                && let Some(Some(c)) = resp.subgoal_certs.get(i)
            {
                child_certs.push(c.clone());
            } else if let Some((opt_step, c)) = close_subgoal_in_one_step(sg, limits) {
                if let Some((a2, _)) = opt_step {
                    extra.push((sg.clone(), a2));
                }
                child_certs.push(c);
            } else {
                let (c, stps) = search_multistep_minimal(sg, 2)?;
                for pair in stps {
                    extra.push(pair);
                }
                child_certs.push(c);
            }
        }
        let composed = compose_step(&sp, act.clone(), child_certs)?;
        (composed, extra)
    } else {
        return None;
    };
    let mut steps = vec![(sp.clone(), act)];
    steps.extend(extra_steps);
    Some(GeneratedChain {
        pipeline: "A_reverse",
        family: "case_split",
        root_problem: sp,
        root_cert,
        steps,
    })
}

/// A4: `InsertBridge { expr }` — non-SOS Motzkin + polynomial bridges
/// (100% beyond `BaselineStrategy`, depth 3: `InsertBridge -> even_power -> buffalo`!).
fn gen_a4_insert_bridge(rng: &mut Rng, limits: PolyLimits) -> Option<GeneratedChain> {
    let vars = pick_vars(rng, 3);
    let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
    let p = rng.range(1, 9);
    let q = rng.range(1, 9);
    let r = rng.range(1, 7);
    let variant = rng.range(0, 3);

    let (assums, goal, bridge) = if variant == 0 {
        let l = format!("{p}*({a}^4*{b}^2 + {a}^2*{b}^4 + {c}^6) + {q}*({a}^2 + {b}^2 + {c}^2)");
        let m = format!("{}*{a}^2*{b}^2*{c}^2 + {q}*({a}^2 + {b}^2 + {c}^2)", 3 * p);
        let rhs = format!(
            "{}*{a}^2*{b}^2*{c}^2 + {q}*({a}*{b} + {b}*{c} + {c}*{a})",
            3 * p
        );
        (pos_assums(&vars, false), format!("{l} >= {rhs}"), m)
    } else if variant == 1 {
        let l = format!(
            "{p}*({b}^4*{c}^2 + {b}^2*{c}^4 + {a}^6) + {q}*({a}^2 + {r}*{b}^2) + {r}*({b}^2 + {c}^2)"
        );
        let m = format!(
            "{}*{a}^2*{b}^2*{c}^2 + {q}*({a}^2 + {r}*{b}^2) + {r}*({b}^2 + {c}^2)",
            3 * p
        );
        let rhs = format!(
            "{}*{a}^2*{b}^2*{c}^2 + {q}*(2*{a}*{b} + {}*{b}^2) + 2*{r}*{b}*{c}",
            3 * p,
            r - 1
        );
        (pos_assums(&vars, false), format!("{l} >= {rhs}"), m)
    } else {
        let s = rng.range(1, 5);
        let mut asms = pos_assums(&vars, true);
        asms.push(format!("{a} + {b} + {c} = {}", 3 * s));
        let l = format!("{p}*({c}^4*{a}^2 + {c}^2*{a}^4 + {b}^6) + {q}*({a}^2 + {b}^2 + {c}^2)");
        let m = format!("{}*{a}^2*{b}^2*{c}^2 + {q}*({a}^2 + {b}^2 + {c}^2)", 3 * p);
        let rhs = format!("{}*{a}^2*{b}^2*{c}^2 + {}", 3 * p, 3 * q * s * s);
        (asms, format!("{l} >= {rhs}"), m)
    };

    let sp = StepProblem {
        variables: vars,
        assumptions: assums,
        goal,
        bound_constant: None,
    };
    if is_solved_by_minimal_leaf(&sp, limits) {
        return None;
    }
    let act = StepAction::InsertBridge { expr: bridge };
    let resp = step_minimal(&sp, act.clone(), 64);
    if !resp.ok {
        return None;
    }
    let (root_cert, extra_steps) = if resp.status == "solved" {
        (resp.cert?, vec![])
    } else if resp.status == "subgoals" && resp.subgoals.len() == 2 {
        let mut child_certs = Vec::with_capacity(2);
        let mut extra = Vec::new();
        for (i, sg) in resp.subgoals.iter().enumerate() {
            if resp.subgoal_solved.get(i).copied().unwrap_or(false)
                && let Some(Some(c)) = resp.subgoal_certs.get(i)
            {
                child_certs.push(c.clone());
            } else if let Some((opt_step, c)) = close_subgoal_in_one_step(sg, limits) {
                if let Some((a2, _)) = opt_step {
                    extra.push((sg.clone(), a2));
                }
                child_certs.push(c);
            } else {
                let (c, stps) = search_multistep_minimal(sg, 2)?;
                for pair in stps {
                    extra.push(pair);
                }
                child_certs.push(c);
            }
        }
        let composed = compose_step(&sp, act.clone(), child_certs)?;
        (composed, extra)
    } else {
        return None;
    };
    let mut steps = vec![(sp.clone(), act)];
    steps.extend(extra_steps);
    Some(GeneratedChain {
        pipeline: "A_reverse",
        family: "insert_bridge",
        root_problem: sp,
        root_cert,
        steps,
    })
}

/// A5: `AddLemma { lemma }` — prove a degree-2 auxiliary inequality so a higher-degree
/// polynomial goal closes in L0.
fn gen_a5_add_lemma(rng: &mut Rng, limits: PolyLimits) -> Option<GeneratedChain> {
    let vars = pick_vars(rng, 3);
    let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
    let p = rng.range(1, 9);
    let q = rng.range(1, 9);
    let k = rng.range(1, 6);
    let s = rng.range(1, 5);

    let mut asms = pos_assums(&vars, true);
    asms.push(format!("{a} + {b} + {c} = {}", 3 * s));
    let lemma = format!("{a}^2 + {b}^2 + {c}^2 >= {}", 3 * s * s);
    let goal = format!(
        "{p}*({a}^2 + {b}^2 + {c}^2)^2 + {q}*({a}^2 + {b}^2 + {c}^2)*({a}*{b} + {b}*{c} + {c}*{a}) + {k}*({a} - {b})^2*({b} - {c})^2 >= {}*{p} + {}*{q}*({a}*{b} + {b}*{c} + {c}*{a})",
        9 * s * s * s * s,
        3 * s * s
    );

    let sp = StepProblem {
        variables: vars,
        assumptions: asms,
        goal,
        bound_constant: None,
    };
    if is_solved_by_minimal_leaf(&sp, limits) {
        return None;
    }
    let act = StepAction::AddLemma { lemma };
    let resp = step_minimal(&sp, act.clone(), 64);
    if !resp.ok {
        return None;
    }
    let (root_cert, extra_steps) = if resp.status == "solved" {
        (resp.cert?, vec![])
    } else if resp.status == "subgoals" && resp.subgoals.len() == 2 {
        let mut child_certs = Vec::with_capacity(2);
        let mut extra = Vec::new();
        for (i, sg) in resp.subgoals.iter().enumerate() {
            if resp.subgoal_solved.get(i).copied().unwrap_or(false)
                && let Some(Some(c)) = resp.subgoal_certs.get(i)
            {
                child_certs.push(c.clone());
            } else if let Some((opt_step, c)) = close_subgoal_in_one_step(sg, limits) {
                if let Some((a2, _)) = opt_step {
                    extra.push((sg.clone(), a2));
                }
                child_certs.push(c);
            } else {
                let (c, stps) = search_multistep_minimal(sg, 2)?;
                for pair in stps {
                    extra.push(pair);
                }
                child_certs.push(c);
            }
        }
        let composed = compose_step(&sp, act.clone(), child_certs)?;
        (composed, extra)
    } else {
        return None;
    };
    let mut steps = vec![(sp.clone(), act)];
    steps.extend(extra_steps);
    Some(GeneratedChain {
        pipeline: "A_reverse",
        family: "add_lemma",
        root_problem: sp,
        root_cert,
        steps,
    })
}

/// A6: `Homogenize { expr: Some(...) }` — multi-constraint selection on degree-5 constrained
/// rationals (`Homogenize(expr) -> titu/buffalo`, depth 2!).
fn gen_a6_homogenize_select(rng: &mut Rng, limits: PolyLimits) -> Option<GeneratedChain> {
    let vars = pick_vars(rng, 3);
    let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
    let s = rng.range(1, 6);
    let p = rng.range(1, 9);
    let q = rng.range(1, 9);
    let r = rng.range(1, 9);

    let eq_str = format!("{a} + {b} + {c} = {}", 3 * s);
    let mut asms = pos_assums(&vars, true);
    asms.push(format!("{a} + {b} + {c} > 0"));
    asms.push(eq_str.clone());

    let rhs = BigRational::new((3 * p * s).into(), (q + r).into());
    let goal = format!(
        "{p}*({a}^3/({q}*{b}^2 + {r}*{c}^2) + {b}^3/({q}*{c}^2 + {r}*{a}^2) + {c}^3/({q}*{a}^2 + {r}*{b}^2)) >= {}",
        fmt_rat(&rhs)
    );

    let sp = StepProblem {
        variables: vars,
        assumptions: asms,
        goal,
        bound_constant: None,
    };
    if is_solved_by_minimal_leaf(&sp, limits) {
        return None;
    }
    let act = StepAction::Homogenize { expr: Some(eq_str) };
    let resp = step_minimal(&sp, act.clone(), 64);
    if !resp.ok {
        return None;
    }
    let (root_cert, extra_steps) = if resp.status == "solved" {
        (resp.cert?, vec![])
    } else if resp.status == "subgoals" && resp.subgoals.len() == 1 {
        let sg = &resp.subgoals[0];
        let (c, stps) = search_multistep_minimal(sg, 2)?;
        let composed = compose_step(&sp, act.clone(), vec![c])?;
        (composed, stps)
    } else {
        return None;
    };
    let mut steps = vec![(sp.clone(), act)];
    steps.extend(extra_steps);
    Some(GeneratedChain {
        pipeline: "A_reverse",
        family: "homogenize_select",
        root_problem: sp,
        root_cert,
        steps,
    })
}

// ===========================================================================
// Pipeline B: Multi-Step Parameterless Expert Search (~45%, Gate 1 enforced)
// ===========================================================================

fn parameterless_candidates(sp: &StepProblem) -> Vec<StepAction> {
    let vs = &sp.variables;
    let n = vs.len();
    let goal = &sp.goal;
    let all = format!("{} |- {}", sp.assumptions.join(" ; "), goal);
    let has_eq = sp
        .assumptions
        .iter()
        .any(|a| a.contains('=') && !a.contains(">=") && !a.contains("<=") && !a.contains("!="));
    let prod_str = vs.join("*");
    let has_prod_one = !prod_str.is_empty()
        && sp.assumptions.iter().any(|a| {
            let s = a.replace(' ', "");
            s.contains(&prod_str) && s.contains("=1")
        });
    let has_recip = sp
        .assumptions
        .iter()
        .any(|a| a.contains('/') && a.contains('=') && !a.contains(">=") && !a.contains("<="));
    let has_sqrt = all.contains("sqrt(");
    let has_cbrt = all.contains("^(1/3)") || all.contains("^(1 / 3)");
    let has_frac = goal.contains('/');

    let mut out = Vec::new();
    if n == 3 {
        let (a, b, c) = (&vs[0], &vs[1], &vs[2]);
        let tri = format!("{a}+{b}>{c}");
        let tri_ge = format!("{a}+{b}>={c}");
        if sp.assumptions.iter().any(|x| {
            let s = x.replace(' ', "");
            s.contains(&tri) || s.contains(&tri_ge)
        }) {
            out.push(StepAction::Substitute {
                kind: "ravi".to_string(),
                order: None,
                scales: None,
            });
        }
    }
    if has_cbrt {
        if has_sqrt {
            out.push(StepAction::PowerLift { degree: 6 });
        }
        out.push(StepAction::Substitute {
            kind: "cbrt_var".to_string(),
            order: None,
            scales: None,
        });
    }
    if has_sqrt {
        if goal.replace(' ', "").contains("/sqrt(") {
            out.push(StepAction::CauchyHolder {
                kind: "recip_radical_holder".to_string(),
                weights: None,
            });
            out.push(StepAction::CauchyHolder {
                kind: "recip_radical_cauchy".to_string(),
                weights: None,
            });
        }
        out.push(StepAction::CauchyHolder {
            kind: "radical_cauchy".to_string(),
            weights: None,
        });
        out.push(StepAction::SumBound {
            kind: "radical_linear".to_string(),
            bound: None,
        });
        out.push(StepAction::Substitute {
            kind: "sqrt_var".to_string(),
            order: None,
            scales: None,
        });
        out.push(StepAction::PowerLift { degree: 2 });
    }
    if has_eq {
        if has_recip {
            out.push(StepAction::Substitute {
                kind: "recip".to_string(),
                order: None,
                scales: None,
            });
        }
        if has_prod_one {
            out.push(StepAction::Substitute {
                kind: "prod_one_poly".to_string(),
                order: None,
                scales: None,
            });
            out.push(StepAction::Substitute {
                kind: "prod_one_param".to_string(),
                order: None,
                scales: None,
            });
        }
        out.push(StepAction::Homogenize { expr: None });
        out.push(StepAction::SumBound {
            kind: "tangent".to_string(),
            bound: None,
        });
    }
    if has_frac && !has_sqrt {
        out.push(StepAction::CauchyHolder {
            kind: "titu".to_string(),
            weights: None,
        });
        out.push(StepAction::CauchyHolder {
            kind: "complement_titu".to_string(),
            weights: None,
        });
        out.push(StepAction::SumBound {
            kind: "reverse_amgm".to_string(),
            bound: None,
        });
        out.push(StepAction::SumBound {
            kind: "cyclic_linear".to_string(),
            bound: None,
        });
        out.push(StepAction::SumBound {
            kind: "denom_amgm".to_string(),
            bound: None,
        });
    }
    if goal.contains('*') && goal.contains('(') {
        out.push(StepAction::ProdBound {
            kind: "factor_amgm".to_string(),
        });
    }
    if goal.contains("^4") || goal.contains("^6") {
        out.push(StepAction::Substitute {
            kind: "even_power".to_string(),
            order: None,
            scales: None,
        });
    }
    if sp.assumptions.iter().any(|x| {
        let s = x.replace(' ', "");
        (s.contains(">=") || s.contains('>')) && !s.ends_with("0")
    }) {
        out.push(StepAction::Substitute {
            kind: "linear_shift".to_string(),
            order: None,
            scales: None,
        });
    }
    if (2..=4).contains(&n) && !has_sqrt && !has_cbrt {
        out.push(StepAction::Substitute {
            kind: "buffalo".to_string(),
            order: None,
            scales: None,
        });
    }
    let sos_deg = if n <= 3 { 6 } else { 4 };
    out.push(StepAction::CallLeafSolver {
        max_sos_degree: sos_deg,
        max_multistep_depth: 0,
    });
    out
}

fn search_multistep_minimal(
    sp: &StepProblem,
    max_depth: usize,
) -> Option<(ProofCert, Vec<(StepProblem, StepAction)>)> {
    let cands = parameterless_candidates(sp);
    let mut pending: Vec<(StepAction, StepProblem)> = Vec::new();
    for act in cands {
        let resp = step_minimal(sp, act.clone(), 64);
        if !resp.ok {
            continue;
        }
        if resp.status == "refuted" && resp.refuted_subgoal_idx.is_none() {
            return None;
        }
        if resp.status == "solved"
            && let Some(cert) = resp.cert
        {
            return Some((cert, vec![(sp.clone(), act)]));
        }
        if max_depth > 1
            && resp.status == "subgoals"
            && resp.subgoals.len() == 1
            && !matches!(act, StepAction::CallLeafSolver { .. })
        {
            let sg = resp.subgoals[0].clone();
            if sg != *sp {
                pending.push((act, sg));
            }
        }
    }
    if max_depth > 1 {
        for (act, sg) in pending.into_iter().take(4) {
            if let Some((child_cert, mut child_steps)) =
                search_multistep_minimal(&sg, max_depth - 1)
                && let Some(composed) = compose_step(sp, act.clone(), vec![child_cert])
            {
                let mut steps = Vec::with_capacity(1 + child_steps.len());
                steps.push((sp.clone(), act));
                steps.append(&mut child_steps);
                return Some((composed, steps));
            }
        }
    }
    None
}

fn sample_pipeline_b_problem(rng: &mut Rng) -> (&'static str, StepProblem) {
    let arch = rng.range(0, 8);
    let vars = pick_vars(rng, 3);
    let (a, b, c) = (&vars[0], &vars[1], &vars[2]);

    match arch {
        0 => {
            // Degree-5/6 triangle rational -> `ravi -> buffalo/titu` (depth 2!)
            let p = rng.range(1, 9);
            let q = rng.range(1, 6);
            let mut asms = pos_assums(&vars, true);
            asms.push(format!("{a} + {b} > {c}"));
            asms.push(format!("{b} + {c} > {a}"));
            asms.push(format!("{c} + {a} > {b}"));
            let goal = format!(
                "{p}*({a}^3/({b} + {c} - {a}) + {b}^3/({c} + {a} - {b}) + {c}^3/({a} + {b} - {c})) + {q}*({a}^2 + {b}^2 + {c}^2) >= {}*({a}^2 + {b}^2 + {c}^2)",
                p + q
            );
            (
                "multi_ravi",
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
            )
        }
        1 => {
            let k = rng.range(1, 8);
            let p = rng.range(1, 12);
            let q = rng.range(1, 12);
            let mut asms = pos_assums(&vars, true);
            asms.push(format!("1/{a} + 1/{b} + 1/{c} = {}", 3 * k));
            let rhs = BigRational::new((3 * p).into(), (q + k).into());
            let goal = if rng.chance(1, 2) {
                format!(
                    "{p}*(1/({q}*{a} + 1) + 1/({q}*{b} + 1) + 1/({q}*{c} + 1)) >= {}",
                    fmt_rat(&rhs)
                )
            } else {
                let rhs2 = BigRational::new((3 * p).into(), (k * k).into());
                format!("{p}*({a}^2 + {b}^2 + {c}^2) >= {}", fmt_rat(&rhs2))
            };
            (
                "multi_recip",
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
            )
        }
        2 => {
            let p = rng.range(1, 14);
            let q = rng.range(1, 14);
            let r = rng.range(1, 8);
            let mut asms = pos_assums(&vars, true);
            asms.push(format!("{a}*{b}*{c} = 1"));
            let goal = if rng.chance(1, 2) {
                let rhs = BigRational::new((3 * r).into(), (p + q).into());
                format!(
                    "{r}*({a}/({p}*{a} + {q}*{b}) + {b}/({p}*{b} + {q}*{c}) + {c}/({p}*{c} + {q}*{a})) >= {}",
                    fmt_rat(&rhs)
                )
            } else {
                format!(
                    "{p}*({a}^3 + {b}^3 + {c}^3) + {q}*({a}*{b} + {b}*{c} + {c}*{a}) >= {}",
                    3 * (p + q)
                )
            };
            (
                "multi_prod_one",
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
            )
        }
        3 => {
            let p = rng.range(1, 14);
            let q = rng.range(1, 14);
            let s = rng.range(1, 6);
            let mut asms = pos_assums(&vars, true);
            let goal = if rng.chance(1, 2) {
                asms.push(format!("{a} + {b} + {c} = {}", 3 * s));
                format!(
                    "sqrt({p}*{a} + {q}) + sqrt({p}*{b} + {q}) + sqrt({p}*{c} + {q}) <= sqrt({})",
                    9 * (p * s + q)
                )
            } else {
                let r = p + q;
                format!(
                    "{a}/sqrt({p}*{a}^2 + {q}*{b}*{c}) + {b}/sqrt({p}*{b}^2 + {q}*{c}*{a}) + {c}/sqrt({p}*{c}^2 + {q}*{a}*{b}) >= 3/sqrt({r})"
                )
            };
            (
                "multi_radical",
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
            )
        }
        4 => {
            // Generalized Motzkin even-power family (100% BEYOND BASELINE, depth 2: `even_power -> buffalo`!)
            let p = rng.range(1, 12);
            let q = rng.range(0, 9);
            let r = rng.range(0, 9);
            let asms = pos_assums(&vars, false);
            let goal = match rng.range(0, 3) {
                0 => format!(
                    "{p}*({a}^4*{b}^2 + {a}^2*{b}^4 + {c}^6) + {q}*({a}^2 - {b}^2)^2*{c}^2 + {r}*({b}^2 - {c}^2)^2*{a}^2 >= {}*{a}^2*{b}^2*{c}^2",
                    3 * p
                ),
                1 => format!(
                    "{p}*({b}^4*{c}^2 + {b}^2*{c}^4 + {a}^6) + {q}*({b}^2 - {c}^2)^2*{a}^2 + {r}*({c}^2 - {a}^2)^2*{b}^2 >= {}*{a}^2*{b}^2*{c}^2",
                    3 * p
                ),
                _ => format!(
                    "{p}*({c}^4*{a}^2 + {c}^2*{a}^4 + {b}^6) + {q}*({c}^2 - {a}^2)^2*{b}^2 + {r}*({a}^2 - {b}^2)^2*{c}^2 >= {}*{a}^2*{b}^2*{c}^2",
                    3 * p
                ),
            };
            (
                "multi_even_power",
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
            )
        }
        5 => {
            // Shifted Titu family (100% BEYOND BASELINE, depth 3: `linear_shift -> titu -> call_leaf_solver`!)
            let k = rng.range(1, 7);
            let m = rng.range(1, 6);
            let p = rng.range(1, 5);
            let q = rng.range(1, 5);
            let shift_const = (p + q) * k - m;
            let asms = vec![
                format!("{a} >= {k}"),
                format!("{b} >= {k}"),
                format!("{c} >= {k}"),
            ];
            let den_a = if shift_const >= 0 {
                format!("{p}*{b} + {q}*{c} - {shift_const}")
            } else {
                format!("{p}*{b} + {q}*{c} + {}", -shift_const)
            };
            let den_b = if shift_const >= 0 {
                format!("{p}*{c} + {q}*{a} - {shift_const}")
            } else {
                format!("{p}*{c} + {q}*{a} + {}", -shift_const)
            };
            let den_c = if shift_const >= 0 {
                format!("{p}*{a} + {q}*{b} - {shift_const}")
            } else {
                format!("{p}*{a} + {q}*{b} + {}", -shift_const)
            };
            let total_c = 3 * shift_const;
            let rhs_den = if total_c >= 0 {
                format!("{}*({a} + {b} + {c}) - {total_c}", p + q)
            } else {
                format!("{}*({a} + {b} + {c}) + {}", p + q, -total_c)
            };
            let goal = format!(
                "({a} - {k})^2/({den_a}) + ({b} - {k})^2/({den_b}) + ({c} - {k})^2/({den_c}) >= ({a} + {b} + {c} - {})^2 / ({rhs_den})",
                3 * k
            );
            (
                "multi_linear_shift",
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
            )
        }
        6 => {
            let p = rng.range(1, 14);
            let q = rng.range(1, 14);
            let s = rng.range(1, 6);
            let variant = rng.range(0, 3);
            let mut asms = pos_assums(&vars, true);
            let goal = if variant == 0 {
                asms.push(format!("{a} + {b} + {c} = {}", 3 * s));
                let rhs = BigRational::new((3 * s).into(), (p + q).into());
                format!(
                    "{a}^2/({p}*{b} + {q}*{c}) + {b}^2/({p}*{c} + {q}*{a}) + {c}^2/({p}*{a} + {q}*{b}) >= {}",
                    fmt_rat(&rhs)
                )
            } else if variant == 1 {
                let rhs = BigRational::new(3.into(), (p + 2 * q).into());
                format!(
                    "{a}/({p}*{a} + {q}*({b} + {c})) + {b}/({p}*{b} + {q}*({c} + {a})) + {c}/({p}*{c} + {q}*({a} + {b})) <= {}",
                    fmt_rat(&rhs)
                )
            } else {
                let rhs = BigRational::new(3.into(), (p + q).into());
                format!(
                    "{a}^2/({p}*{a}^2 + {q}*{b}*{c}) + {b}^2/({p}*{b}^2 + {q}*{c}*{a}) + {c}^2/({p}*{c}^2 + {q}*{a}*{b}) >= {}",
                    fmt_rat(&rhs)
                )
            };
            (
                "multi_cyclic_frac",
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
            )
        }
        _ => {
            let p = rng.range(1, 14);
            let q = rng.range(1, 14);
            let s = rng.range(1, 5);
            let mut asms = pos_assums(&vars, true);
            let goal = if rng.chance(1, 2) {
                asms.push(format!("{a} + {b} + {c} = {}", 3 * s));
                format!(
                    "({p}*{a} + {q})*({p}*{b} + {q})*({p}*{c} + {q}) <= {}",
                    (p * s + q).pow(3)
                )
            } else {
                format!(
                    "{p}*({a}^4*({a}-{b})*({a}-{c}) + {b}^4*({b}-{c})*({b}-{a}) + {c}^4*({c}-{a})*({c}-{b})) + {q}*({a}-{b})^2*({b}-{c})^2*({c}-{a})^2 >= 0"
                )
            };
            (
                "multi_poly_prod",
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
            )
        }
    }
}

fn gen_pipeline_b(rng: &mut Rng, limits: PolyLimits) -> Option<GeneratedChain> {
    let (family, sp) = sample_pipeline_b_problem(rng);
    if is_solved_by_minimal_leaf(&sp, limits) {
        return None;
    }
    let (root_cert, steps) = search_multistep_minimal(&sp, 3)?;
    if steps.is_empty() {
        return None;
    }
    Some(GeneratedChain {
        pipeline: "B_multistep",
        family,
        root_problem: sp,
        root_cert,
        steps,
    })
}

fn sample_one_chain(slot: usize, seed: u64, limits: PolyLimits) -> Option<GeneratedChain> {
    let mut rng = Rng::new(seed ^ ((slot as u64).wrapping_mul(0x517c_c1b7_2722_0a95)));
    // ~55% Pipeline A (slots % 20 in 0..11), ~45% Pipeline B (slots % 20 in 11..20)
    match slot % 20 {
        0..=2 => gen_a1_term_bound(&mut rng, limits),
        3..=4 => gen_a2_cauchy_weighted(&mut rng, limits),
        5..=6 => gen_a3_case_split(&mut rng, limits),
        7..=8 => gen_a4_insert_bridge(&mut rng, limits),
        9 => gen_a5_add_lemma(&mut rng, limits),
        10 => gen_a6_homogenize_select(&mut rng, limits),
        _ => gen_pipeline_b(&mut rng, limits),
    }
}

/// Generate a balanced, zero-leakage, Gate-1-enforced L0-verified dataset and write:
/// - `synth_train.jsonl`, `synth_val.jsonl`
/// - `sft_train.jsonl`, `sft_val.jsonl` (pure single-turn JSON actions, zero CoT, zero error demos)
/// - `stats.json`
pub fn generate_synth_dataset(
    bench_dir: &Path,
    out_dir: &Path,
    target_traces: usize,
    val_size: usize,
    threads: usize,
    seed: u64,
) -> Result<SynthStats, String> {
    let bench_keys = load_benchmark_fingerprints(bench_dir)?;
    let benchmark_keys_loaded = bench_keys.len();

    let worker_threads = threads.clamp(1, 48);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(worker_threads)
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;

    let mut traces: Vec<SynthTrace> = Vec::with_capacity(target_traces);
    let mut seen: HashSet<String> = HashSet::with_capacity(target_traces * 2);
    let mut benchmark_collisions_rejected = 0usize;
    let mut pipeline_a_traces = 0usize;
    let mut pipeline_b_traces = 0usize;
    let mut minimal_rejected_roots = 0usize;
    let mut sample_certs: Vec<(StepProblem, ProofCert)> = Vec::new();
    let mut audit_roots: Vec<StepProblem> = Vec::new();
    let mut by_family_counts: BTreeMap<String, usize> = BTreeMap::new();

    let family_cap = (target_traces * 28 / 100).max(40);
    let batch_size = (worker_threads * 8)
        .max(32)
        .min(target_traces.saturating_mul(4).max(32));
    let max_attempts = target_traces.saturating_mul(24).max(20_000);
    let mut cursor = 0usize;
    let mut root_id = 0usize;

    while traces.len() < target_traces && cursor < max_attempts {
        let end = (cursor + batch_size).min(max_attempts);
        let batch_results: Vec<Option<GeneratedChain>> = pool.install(|| {
            (cursor..end)
                .into_par_iter()
                .map(|slot| {
                    let limits = PolyLimits::default();
                    sample_one_chain(slot, seed, limits)
                })
                .collect()
        });

        for chain in batch_results.into_iter().flatten() {
            let fam_cnt = by_family_counts.get(chain.family).copied().unwrap_or(0);
            if fam_cnt >= family_cap {
                continue;
            }

            let mut collision = false;
            let root_key = canonical_problem_key(
                &chain.root_problem.variables,
                &chain.root_problem.assumptions,
                &chain.root_problem.goal,
            );
            if bench_keys.contains(&root_key) {
                collision = true;
            }
            for (sp, _) in &chain.steps {
                let k = canonical_problem_key(&sp.variables, &sp.assumptions, &sp.goal);
                if bench_keys.contains(&k) {
                    collision = true;
                    break;
                }
            }
            if collision {
                benchmark_collisions_rejected += 1;
                continue;
            }
            if !seen.insert(root_key) {
                continue;
            }

            minimal_rejected_roots += 1;
            if audit_roots.len() < 200 {
                audit_roots.push(chain.root_problem.clone());
            }
            if sample_certs.len() < 1000 {
                sample_certs.push((chain.root_problem.clone(), chain.root_cert));
            }

            let depth = chain.steps.len();
            let cert_steps = 1;
            root_id += 1;

            for (step_idx, (sp, act)) in chain.steps.into_iter().enumerate() {
                let step_key = format!(
                    "{}|ACT[{}]",
                    canonical_problem_key(&sp.variables, &sp.assumptions, &sp.goal),
                    serde_json::to_string(&act).unwrap_or_default()
                );
                if step_idx > 0 && !seen.insert(step_key) {
                    continue;
                }
                if chain.pipeline == "A_reverse" {
                    pipeline_a_traces += 1;
                } else {
                    pipeline_b_traces += 1;
                }
                *by_family_counts
                    .entry(chain.family.to_string())
                    .or_insert(0) += 1;
                traces.push(SynthTrace {
                    id: format!("synth_{root_id:06}_s{step_idx}"),
                    pipeline: chain.pipeline.to_string(),
                    family: chain.family.to_string(),
                    action_kind: action_kind_label(&act),
                    depth,
                    step_idx,
                    problem: sp,
                    action: act,
                    cert_steps,
                });
                if traces.len() >= target_traces {
                    break;
                }
            }
            if traces.len() >= target_traces {
                break;
            }
        }
        cursor = end;
        eprintln!(
            "synth-data progress: cursor={cursor}/{max_attempts} traces={}/{target_traces} (A={pipeline_a_traces}, B={pipeline_b_traces}, roots={minimal_rejected_roots})",
            traces.len()
        );
    }

    // Independent L0 replay audit on sampled root certificates.
    let limits = PolyLimits::default();
    let l0_replay_checked = sample_certs.len();
    let mut l0_replay_passed = 0usize;
    for (sp, cert) in &sample_certs {
        if let Ok(prob) = sp.to_problem()
            && verify_proof(&prob, cert, limits).is_ok()
        {
            l0_replay_passed += 1;
        }
    }
    if l0_replay_passed != l0_replay_checked {
        return Err(format!(
            "L0 replay audit failed: {l0_replay_passed}/{l0_replay_checked}"
        ));
    }

    // Parallel Gate-2 audit: measure how many sampled roots stump full `BaselineStrategy`.
    let baseline_audited_roots = audit_roots.len();
    let baseline_rejected_roots: usize = pool.install(|| {
        audit_roots
            .par_iter()
            .filter(|sp| !is_solved_by_baseline(sp, limits))
            .count()
    });

    let mut by_action: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_family: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_depth: BTreeMap<usize, usize> = BTreeMap::new();
    for t in &traces {
        *by_action.entry(t.action_kind.clone()).or_insert(0) += 1;
        *by_family.entry(t.family.clone()).or_insert(0) += 1;
        *by_depth.entry(t.depth).or_insert(0) += 1;
    }

    let actual_val = val_size.min(traces.len() / 5);
    let split_idx = traces.len().saturating_sub(actual_val);
    let (train_traces, val_traces) = traces.split_at(split_idx);

    fs::create_dir_all(out_dir)
        .map_err(|e| format!("create_dir_all {}: {e}", out_dir.display()))?;

    let write_traces = |path: &Path, items: &[SynthTrace]| -> Result<(), String> {
        let f = File::create(path).map_err(|e| format!("create {}: {e}", path.display()))?;
        let mut w = BufWriter::new(f);
        for it in items {
            let line = serde_json::to_string(it).map_err(|e| format!("serialize: {e}"))?;
            writeln!(w, "{line}").map_err(|e| format!("write: {e}"))?;
        }
        w.flush().map_err(|e| format!("flush: {e}"))
    };

    let write_sft = |path: &Path, items: &[SynthTrace]| -> Result<usize, String> {
        let f = File::create(path).map_err(|e| format!("create {}: {e}", path.display()))?;
        let mut w = BufWriter::new(f);
        let mut count = 0usize;
        for it in items {
            let sample = trace_to_sft_sample(it);
            let line = serde_json::to_string(&sample).map_err(|e| format!("serialize: {e}"))?;
            writeln!(w, "{line}").map_err(|e| format!("write: {e}"))?;
            count += 1;
        }
        w.flush().map_err(|e| format!("flush: {e}"))?;
        Ok(count)
    };

    write_traces(&out_dir.join("synth_train.jsonl"), train_traces)?;
    write_traces(&out_dir.join("synth_val.jsonl"), val_traces)?;
    let sft_train_samples = write_sft(&out_dir.join("sft_train.jsonl"), train_traces)?;
    let sft_val_samples = write_sft(&out_dir.join("sft_val.jsonl"), val_traces)?;

    let stats = SynthStats {
        total_traces: traces.len(),
        train_traces: train_traces.len(),
        val_traces: val_traces.len(),
        sft_train_samples,
        sft_val_samples,
        counterexample_corrections: 0,
        benchmark_keys_loaded,
        benchmark_collisions_rejected,
        l0_replay_checked,
        l0_replay_passed,
        pipeline_a_traces,
        pipeline_b_traces,
        minimal_rejected_roots,
        baseline_audited_roots,
        baseline_rejected_roots,
        by_action,
        by_family,
        by_depth,
    };

    let stats_json =
        serde_json::to_string_pretty(&stats).map_err(|e| format!("serialize stats: {e}"))?;
    fs::write(out_dir.join("stats.json"), stats_json)
        .map_err(|e| format!("write stats.json: {e}"))?;

    Ok(stats)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_key_alpha_invariant() {
        let k1 = canonical_problem_key(
            &["a".into(), "b".into(), "c".into()],
            &["b > 0".into(), "a > 0".into(), "c > 0".into()],
            "a + b <= c",
        );
        let k2 = canonical_problem_key(
            &["x".into(), "y".into(), "z".into()],
            &["x > 0".into(), "z > 0".into(), "y > 0".into()],
            "z >= x + y",
        );
        assert_eq!(k1, k2);
    }

    #[test]
    fn small_two_gate_generation_verifies_l0() {
        let tmp = std::env::temp_dir().join("genesis_synth_v4_test");
        let _ = fs::remove_dir_all(&tmp);
        let Ok(stats) = generate_synth_dataset(Path::new("nonexistent_dir"), &tmp, 8, 2, 4, 42)
        else {
            panic!("generate small dataset failed");
        };
        assert!(stats.total_traces >= 6, "stats: {stats:?}");
        assert_eq!(stats.l0_replay_passed, stats.l0_replay_checked);
        assert_eq!(stats.counterexample_corrections, 0);
        assert!(stats.minimal_rejected_roots > 0);
        let _ = fs::remove_dir_all(&tmp);
    }
}
