//! AlphaGeometry-style Forward Algebraic Wrapping + Traceback data generator (`bench synth-data`, v5).
//!
//! Architecture:
//! 1. **Random Compositional Seeds (Layer 0)**: dynamically assemble tight 2..4-variable base
//!    inequalities (random SOS sums, Motzkin/AM-GM/Schur kernels, random Titu/Cauchy fractions,
//!    weighted radical/Holder kernels, constrained convex/product kernels) with zero benchmark access.
//! 2. **Multi-Layer Forward Algebraic Wrapping (Layers 1..3)**: randomly stack 1..3 composable
//!    algebraic disguises onto the seed while recording each exact inverse `StepAction`:
//!    - `WrapBridge` (`InsertBridge`): add random auxiliary `A >= B`, erase intermediate `M`
//!    - `WrapTermBound` (`SumBound(term_bound)`): replace cyclic sum `sum B_i` with expanded `sum (B_i*D_i + SOS_i)/D_i`
//!    - `WrapCaseSplitAbs` (`CaseSplit`): inject `W*abs(E)` against `W*E` for random sign-changing `E`
//!    - `WrapEvenPower` (`Substitute(even_power)`): substitute `x_i <- x_i^2` (doubling degree -> non-SOS!)
//!    - `WrapLinearShift` (`Substitute(linear_shift)`): substitute `x_i <- x_i - k` under `x_i >= k`
//!    - `WrapRavi` (`Substitute(ravi)`): substitute `a <- b+c-a, ...` under triangle constraints
//!    - `WrapRecip` (`Substitute(recip)`): substitute `x_i <- 1/x_i` under reciprocal-sum constraints
//!    - `WrapDeHomogenize` (`Homogenize(expr)`): disguise homogeneous goal via equality constraint
//! 3. **Traceback & Pure-L0 Replay**: reverse the wrapper stack, replay every step through `StepEnv`
//!    (`minimal_leaf: true`), compose and independently verify the full root `ProofCert` via `verify::verify_proof`.
//! 4. **Hard Quality Guarantees**:
//!    - Gate 1 (100% enforced): every root problem MUST fail `MinimalLeafStrategy` (0-step).
//!    - Gate 2 (audited): independent parallel `BaselineStrategy` audit on sampled roots.
//!    - AST-cleaned formatting (zero `1*(`, zero `0*(`), randomized `>=`/`<=` directions & assumption order.
//!    - Zero leakage (canonical AST dedup against `benchmarks/suite*.jsonl`, 0 collisions).

use expr::{Expr, Poly, PolyLimits, RelOp, Relation, parse, parse_relation};
use num_rational::BigRational;
use num_traits::{One, Zero};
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
    pub unique_skeletons: usize,
    pub by_action: BTreeMap<String, usize>,
    pub by_family: BTreeMap<String, usize>,
    pub by_depth: BTreeMap<usize, usize>,
}

/// Deterministic xorshift64* PRNG.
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
    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = (self.next_u64() as usize) % (i + 1);
            slice.swap(i, j);
        }
    }
}

fn clean_ast(e: &Expr) -> Expr {
    match e {
        Expr::Add(a, b) => {
            let ca = clean_ast(a);
            let cb = clean_ast(b);
            if matches!(&ca, Expr::Num(r) if r.is_zero()) {
                cb
            } else if matches!(&cb, Expr::Num(r) if r.is_zero()) {
                ca
            } else {
                Expr::mk_add(ca, cb)
            }
        }
        Expr::Sub(a, b) => {
            let ca = clean_ast(a);
            let cb = clean_ast(b);
            if matches!(&cb, Expr::Num(r) if r.is_zero()) {
                ca
            } else {
                Expr::mk_sub(ca, cb)
            }
        }
        Expr::Mul(a, b) => {
            let ca = clean_ast(a);
            let cb = clean_ast(b);
            if matches!(&ca, Expr::Num(r) if r.is_zero())
                || matches!(&cb, Expr::Num(r) if r.is_zero())
            {
                Expr::int(0)
            } else if matches!(&ca, Expr::Num(r) if r.is_one()) {
                cb
            } else if matches!(&cb, Expr::Num(r) if r.is_one()) {
                ca
            } else {
                Expr::mk_mul(ca, cb)
            }
        }
        Expr::Div(a, b) => {
            let ca = clean_ast(a);
            let cb = clean_ast(b);
            if matches!(&cb, Expr::Num(r) if r.is_one()) {
                ca
            } else {
                Expr::mk_div(ca, cb)
            }
        }
        Expr::Neg(a) => {
            let ca = clean_ast(a);
            if matches!(&ca, Expr::Num(r) if r.is_zero()) {
                Expr::int(0)
            } else {
                Expr::mk_neg(ca)
            }
        }
        Expr::Pow(a, k) => {
            let ca = clean_ast(a);
            let ck = clean_ast(k);
            if matches!(&ck, Expr::Num(r) if r.is_one()) {
                ca
            } else if matches!(&ck, Expr::Num(r) if r.is_zero()) {
                Expr::int(1)
            } else if let (Expr::Pow(inner, m), Expr::Num(n)) = (&ca, &ck)
                && let Expr::Num(mv) = m.as_ref()
            {
                Expr::mk_pow((**inner).clone(), Expr::Num(mv * n))
            } else {
                Expr::mk_pow(ca, ck)
            }
        }
        Expr::Call(name, args) => Expr::Call(name.clone(), args.iter().map(clean_ast).collect()),
        Expr::Var(_) | Expr::Num(_) => e.clone(),
    }
}

fn clean_goal_str(goal: &str) -> Option<String> {
    let rel = parse_relation(goal).ok()?;
    Some(
        Relation {
            lhs: clean_ast(&rel.lhs),
            op: rel.op,
            rhs: clean_ast(&rel.rhs),
        }
        .to_string(),
    )
}

fn clean_problem(rng: &mut Rng, sp: StepProblem, allow_flip: bool) -> Option<StepProblem> {
    let mut assums: Vec<String> = sp
        .assumptions
        .iter()
        .map(|a| clean_goal_str(a).unwrap_or_else(|| a.clone()))
        .collect();
    if rng.chance(1, 2) {
        rng.shuffle(&mut assums);
    }
    let rel = parse_relation(&sp.goal).ok()?;
    let lhs = clean_ast(&rel.lhs);
    let rhs = clean_ast(&rel.rhs);
    let (op, l, r) = if allow_flip && rng.chance(1, 3) {
        match rel.op {
            RelOp::Ge => (RelOp::Le, rhs, lhs),
            RelOp::Le => (RelOp::Ge, rhs, lhs),
            RelOp::Gt => (RelOp::Lt, rhs, lhs),
            RelOp::Lt => (RelOp::Gt, rhs, lhs),
            other => (other, lhs, rhs),
        }
    } else {
        (rel.op, lhs, rhs)
    };
    Some(StepProblem {
        variables: sp.variables,
        assumptions: assums,
        goal: Relation { lhs: l, op, rhs: r }.to_string(),
        bound_constant: sp.bound_constant,
    })
}

fn normalize_rel_str(rel: &Relation, rename: &BTreeMap<String, Expr>) -> String {
    let lhs = clean_ast(&rel.lhs.substitute(rename));
    let rhs = clean_ast(&rel.rhs.substitute(rename));
    let (op, l, r) = match rel.op {
        RelOp::Le => (RelOp::Ge, rhs, lhs),
        RelOp::Lt => (RelOp::Gt, rhs, lhs),
        other => (other, lhs, rhs),
    };
    format!("{l} {op} {r}")
}

/// Alpha-renamed, assumption-sorted canonical AST fingerprint for zero-leakage dedup.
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

fn skeleton_key(vars: &[String], goal: &str) -> String {
    let mut rename = BTreeMap::new();
    for (i, v) in vars.iter().enumerate() {
        rename.insert(v.clone(), Expr::var(format!("v{i}")));
    }
    let norm = match parse_relation(goal) {
        Ok(r) => normalize_rel_str(&r, &rename),
        Err(_) => goal.to_string(),
    };
    let mut out = String::with_capacity(norm.len());
    let mut in_digits = false;
    for ch in norm.chars() {
        if ch.is_ascii_digit() {
            if !in_digits {
                out.push('N');
                in_digits = true;
            }
        } else {
            in_digits = false;
            out.push(ch);
        }
    }
    out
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
        ..Default::default()
    }
}

fn baseline_audit_cfg() -> ProverConfig {
    ProverConfig {
        max_counterexample_samples: 0,
        max_multiplier_degree: 1,
        max_sos_degree: 6,
        max_sos_vars: 4,
        max_multistep_depth: 1,
        ..Default::default()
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
    const SETS2: [&[&str]; 3] = [&["a", "b"], &["x", "y"], &["u", "v"]];
    const SETS3: [&[&str]; 4] = [
        &["a", "b", "c"],
        &["x", "y", "z"],
        &["p", "q", "r"],
        &["u", "v", "w"],
    ];
    const SETS4: [&[&str]; 2] = [&["a", "b", "c", "d"], &["x", "y", "z", "w"]];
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
        format!("{}/{}", r.numer(), r.denom())
    }
}

fn cyclic_sum_expr(term: &Expr, vars: &[String]) -> Expr {
    let n = vars.len();
    let mut acc: Option<Expr> = None;
    for shift in 0..n {
        let mut sub = BTreeMap::new();
        for i in 0..n {
            sub.insert(vars[i].clone(), Expr::var(&vars[(i + shift) % n]));
        }
        let t = clean_ast(&term.substitute(&sub));
        acc = Some(match acc {
            None => t,
            Some(prev) => Expr::mk_add(prev, t),
        });
    }
    acc.unwrap_or_else(|| Expr::int(0))
}

fn subst_vars_expr(e: &Expr, map: &BTreeMap<String, Expr>) -> Expr {
    clean_ast(&e.substitute(map))
}

/// Algebraically expand a pure polynomial expression (if <= 24 monomials) so wrapper
/// disguises (`(x - k)^2`, `L + A`, `R + W*E`) merge naturally with zero syntactic giveaways.
fn expand_if_poly(e: &Expr, limits: PolyLimits) -> Expr {
    let s = e.to_string();
    if e.has_radicals() || s.contains('/') || s.contains("abs(") {
        return clean_ast(e);
    }
    if let Ok(p) = Poly::from_expr(e, limits)
        && p.terms().len() <= 36
    {
        return clean_ast(&p.to_expr());
    }
    clean_ast(e)
}

fn try_close_leaf(sp: &StepProblem, limits: PolyLimits) -> Option<(Option<StepAction>, ProofCert)> {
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
        cands.push(StepAction::CauchyHolder {
            kind: "recip_radical_holder".to_string(),
            weights: None,
        });
    }
    if has_eq {
        cands.push(StepAction::Homogenize { expr: None });
        cands.push(StepAction::SumBound {
            kind: "tangent".to_string(),
            bound: None,
        });
    }
    if goal.contains('/') && !goal.contains("sqrt(") {
        cands.push(StepAction::CauchyHolder {
            kind: "titu".to_string(),
            weights: None,
        });
        cands.push(StepAction::CauchyHolder {
            kind: "complement_titu".to_string(),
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
            return Some((Some(act), cert));
        }
    }
    None
}

/// Replay a planned inverse action stack `[act_0, act_1, ...]` top-down through `StepEnv`
/// (`minimal_leaf: true`), closing any auxiliary branches in <= 1 step, and returning the
/// composed L0-verified `ProofCert` plus every `(state, action)` step along the proof tree!
fn replay_action_stack(
    sp: &StepProblem,
    stack: &[StepAction],
    limits: PolyLimits,
) -> Option<(ProofCert, Vec<(StepProblem, StepAction)>)> {
    if stack.is_empty() {
        let (opt_act, cert) = try_close_leaf(sp, limits)?;
        let steps = opt_act.map(|a| vec![(sp.clone(), a)]).unwrap_or_default();
        return Some((cert, steps));
    }
    let act = &stack[0];
    let rest = &stack[1..];
    let resp = step_minimal(sp, act.clone(), 64);
    if !resp.ok {
        return None;
    }
    if resp.status == "solved" {
        return Some((resp.cert?, vec![(sp.clone(), act.clone())]));
    }
    if resp.status != "subgoals" || resp.subgoals.is_empty() {
        return None;
    }

    let mut child_certs = Vec::with_capacity(resp.subgoals.len());
    let mut all_steps = vec![(sp.clone(), act.clone())];

    for (i, sg) in resp.subgoals.iter().enumerate() {
        if resp.subgoal_solved.get(i).copied().unwrap_or(false)
            && let Some(Some(c)) = resp.subgoal_certs.get(i)
        {
            child_certs.push(c.clone());
            continue;
        }
        // Try continuing the planned inverse stack on this subgoal first; if it doesn't apply
        // (e.g., the auxiliary branch of InsertBridge or CaseSplit), close it directly as a leaf!
        if !rest.is_empty()
            && let Some((c, mut sub_steps)) = replay_action_stack(sg, rest, limits)
        {
            child_certs.push(c);
            all_steps.append(&mut sub_steps);
        } else if let Some((opt_a, c)) = try_close_leaf(sg, limits) {
            child_certs.push(c);
            if let Some(a2) = opt_a {
                all_steps.push((sg.clone(), a2));
            }
        } else {
            return None;
        }
    }

    let composed = compose_step(sp, act.clone(), child_certs)?;
    Some((composed, all_steps))
}

struct GeneratedChain {
    pipeline: &'static str,
    family: &'static str,
    root_problem: StepProblem,
    root_cert: ProofCert,
    steps: Vec<(StepProblem, StepAction)>,
}

// ===========================================================================
// AlphaGeometry-style Layer 0: Compositional Random Seeds
// ===========================================================================

#[derive(Clone)]
struct SeedState {
    vars: Vec<String>,
    assumptions: Vec<String>,
    lhs: Expr,
    rhs: Expr,
    /// True if all assumptions are pure positivity (`v > 0` or `v >= 0`) with no equality constraint.
    unconstrained_pos: bool,
    /// True if `lhs >= rhs` is homogeneous.
    is_homogeneous: bool,
    /// True once an `abs(...)` wrapper has been applied (cap at 1 per problem -> no fake depth=8!).
    has_abs: bool,
    /// Optional equality constraint `S(x) = C` if present.
    eq_constraint: Option<String>,
    /// Optional base hint action if the seed itself needs 1 step (e.g. `titu`, `buffalo`, `radical_cauchy`).
    base_actions: Vec<StepAction>,
}

/// Build a random positive polynomial in `vars` of degree 1 or 2.
fn random_pos_poly(rng: &mut Rng, vars: &[String], deg: u32) -> Expr {
    let n = vars.len();
    let mut terms: Vec<Expr> = Vec::new();
    if deg == 1 {
        for v in vars {
            if rng.chance(2, 3) || terms.is_empty() {
                let c = rng.range(1, 7);
                terms.push(clean_ast(&Expr::mk_mul(Expr::int(c), Expr::var(v))));
            }
        }
    } else {
        for i in 0..n {
            if rng.chance(2, 3) || terms.is_empty() {
                let c = rng.range(1, 6);
                let sq = Expr::mk_pow(Expr::var(&vars[i]), Expr::int(2));
                terms.push(clean_ast(&Expr::mk_mul(Expr::int(c), sq)));
            }
            if rng.chance(1, 2) {
                let c = rng.range(1, 5);
                let prod = Expr::mk_mul(Expr::var(&vars[i]), Expr::var(&vars[(i + 1) % n]));
                terms.push(clean_ast(&Expr::mk_mul(Expr::int(c), prod)));
            }
        }
    }
    terms
        .into_iter()
        .reduce(Expr::mk_add)
        .unwrap_or_else(|| Expr::var(&vars[0]))
}

/// Build a random auxiliary true inequality `A >= B` (used by `WrapBridge`) in `vars`!
fn random_aux_inequality(rng: &mut Rng, vars: &[String]) -> Option<(Expr, Expr)> {
    let n = vars.len();
    let x0 = &vars[0];
    let x1 = &vars[1];
    let x2 = &vars[2 % n];
    let p = rng.range(1, 7);
    let q = rng.range(1, 7);
    match rng.range(0, 6) {
        0 => {
            // Cyclic sum of squares: `p*sum x_i^2 >= p*sum x_i*x_{i+1}`
            let l = cyclic_sum_expr(&parse(&format!("{p}*{x0}^2")).ok()?, vars);
            let r = cyclic_sum_expr(&parse(&format!("{p}*{x0}*{x1}")).ok()?, vars);
            Some((l, r))
        }
        1 => {
            // Asymmetric weighted AM-GM: `p*x0^2 + q*x1^2 >= 2*...` (use `p*(x0^2 + x1^2) >= 2*p*x0*x1`)
            let l = parse(&format!("{p}*({x0}^2 + {x1}^2) + {q}*({x1}^2 + {x2}^2)")).ok()?;
            let r = parse(&format!("{}*{x0}*{x1} + {}*{x1}*{x2}", 2 * p, 2 * q)).ok()?;
            Some((clean_ast(&l), clean_ast(&r)))
        }
        2 => {
            // Degree-3/4 SOS: `p*(x0^2*x1^2 + x1^2*x2^2 + ...) >= p*x0*x1*x2*(x0 + x1 + x2)` (for n=3)
            if n == 3 {
                let l = parse(&format!(
                    "{p}*({x0}^2*{x1}^2 + {x1}^2*{x2}^2 + {x2}^2*{x0}^2)"
                ))
                .ok()?;
                let r = parse(&format!("{p}*{x0}*{x1}*{x2}*({x0} + {x1} + {x2})")).ok()?;
                Some((clean_ast(&l), clean_ast(&r)))
            } else {
                let l = parse(&format!("{p}*({x0} + {x1})^2")).ok()?;
                let r = parse(&format!("{}*{x0}*{x1}", 4 * p)).ok()?;
                Some((clean_ast(&l), clean_ast(&r)))
            }
        }
        3 => {
            // Pairwise square: `p*(x0 + q*x1)^2 >= 4*p*q*x0*x1`
            let l = parse(&format!("{p}*({x0} + {q}*{x1})^2")).ok()?;
            let r = parse(&format!("{}*{x0}*{x1}", 4 * p * q)).ok()?;
            Some((clean_ast(&l), clean_ast(&r)))
        }
        4 => {
            // Polynomial degree-4 square-sum auxiliary (always merges cleanly under `expand_if_poly`!)
            let l = cyclic_sum_expr(&parse(&format!("{p}*{x0}^4")).ok()?, vars);
            let r = cyclic_sum_expr(&parse(&format!("{p}*{x0}^2*{x1}^2")).ok()?, vars);
            Some((l, r))
        }
        _ => {
            // Cubic AM-GM: `p*(x0^3 + x1^3 + x2^3) >= 3*p*x0*x1*x2`
            if n == 3 {
                let l = parse(&format!("{p}*({x0}^3 + {x1}^3 + {x2}^3)")).ok()?;
                let r = parse(&format!("{}*{x0}*{x1}*{x2}", 3 * p)).ok()?;
                Some((clean_ast(&l), clean_ast(&r)))
            } else {
                let l = parse(&format!(
                    "{p}*({x0}^2 + {x1}^2) + {q}*({x2}^2 + {}^2)",
                    vars[3 % n]
                ))
                .ok()?;
                let r = parse(&format!(
                    "{}*{x0}*{x1} + {}*{x2}*{}",
                    2 * p,
                    2 * q,
                    vars[3 % n]
                ))
                .ok()?;
                Some((clean_ast(&l), clean_ast(&r)))
            }
        }
    }
}

/// Layer 0: Sample a random compositional mathematical seed (no fixed benchmark templates).
fn sample_seed(rng: &mut Rng, limits: PolyLimits) -> Option<SeedState> {
    let kind = rng.range(0, 6);
    match kind {
        0 => {
            // Seed 0: Generalized Motzkin / AM-GM cubic core `p*(u^2*v + u*v^2 + w^3) + q*(u-v)^2*w >= 3*p*u*v*w`
            let vars = pick_vars(rng, 3);
            let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
            let p = rng.range(1, 9);
            let q = rng.range(1, 7);
            let r = rng.range(1, 7);
            let perm = rng.range(0, 3);
            let (u, v, w) = match perm {
                0 => (a, b, c),
                1 => (b, c, a),
                _ => (c, a, b),
            };
            let lhs = clean_ast(
                &parse(&format!(
                    "{p}*({u}^2*{v} + {u}*{v}^2 + {w}^3) + {q}*({u} - {v})^2*{w} + {r}*({v} - {w})^2*{u}"
                ))
                .ok()?,
            );
            let rhs = clean_ast(&parse(&format!("{}*{u}*{v}*{w}", 3 * p)).ok()?);
            Some(SeedState {
                assumptions: pos_assums(&vars, true),
                vars,
                lhs,
                rhs,
                unconstrained_pos: true,
                is_homogeneous: true,
                has_abs: false,
                eq_constraint: None,
                base_actions: vec![StepAction::Substitute {
                    kind: "buffalo".to_string(),
                    order: None,
                    scales: None,
                }],
            })
        }
        1 => {
            // Seed 1: Random Titu rational seed `sum_cyc P_i^2 / Q_i >= (sum P_i)^2 / (sum Q_i)` (3 or 4 vars!)
            let n = if rng.chance(2, 3) { 3 } else { 4 };
            let vars = pick_vars(rng, n);
            let (x0, x1, x2) = (&vars[0], &vars[1], &vars[2]);
            let p = rng.range(1, 6);
            let q = rng.range(1, 6);
            let r = rng.range(1, 6);
            let num_term = match rng.range(0, 3) {
                0 => parse(&format!("{p}*{x0}")).ok()?,
                1 => parse(&format!("{p}*{x0} + {q}*{x1}")).ok()?,
                _ => parse(&format!("{x0}^2")).ok()?,
            };
            let den_term = match rng.range(0, 3) {
                0 => parse(&format!("{q}*{x1} + {r}*{x2}")).ok()?,
                1 => parse(&format!("{p}*{x0} + {q}*{x1} + {r}*{x2}")).ok()?,
                _ => parse(&format!("{q}*{x0}*{x1} + {r}*{x1}*{x2}")).ok()?,
            };
            let sq_term = Expr::mk_div(
                Expr::mk_pow(num_term.clone(), Expr::int(2)),
                den_term.clone(),
            );
            let lhs = cyclic_sum_expr(&sq_term, &vars);
            let sum_num = cyclic_sum_expr(&num_term, &vars);
            let sum_den = cyclic_sum_expr(&den_term, &vars);
            let rhs = clean_ast(&Expr::mk_div(Expr::mk_pow(sum_num, Expr::int(2)), sum_den));
            Some(SeedState {
                assumptions: pos_assums(&vars, true),
                vars,
                lhs,
                rhs,
                unconstrained_pos: true,
                is_homogeneous: true,
                has_abs: false,
                eq_constraint: None,
                base_actions: vec![StepAction::CauchyHolder {
                    kind: "titu".to_string(),
                    weights: None,
                }],
            })
        }
        2 => {
            // Seed 2: Random expanded SOS seed in 3 or 4 variables (`L - R = sum c_i f_i^2`)
            let n = if rng.chance(2, 3) { 3 } else { 4 };
            let vars = pick_vars(rng, n);
            let k_terms = rng.range(2, 5) as usize;
            let mut total = Poly::zero();
            for _ in 0..k_terms {
                let c = rng.range(1, 6);
                let i = (rng.next_u64() as usize) % n;
                let j = (i + 1 + ((rng.next_u64() as usize) % (n - 1))) % n;
                let vi = &vars[i];
                let vj = &vars[j];
                let f_str = if rng.chance(1, 2) {
                    format!("{vi} - {vj}")
                } else {
                    let vk = &vars[(j + 1) % n];
                    format!("{vi}*{vj} - {vj}*{vk}")
                };
                let f = Poly::from_expr(&parse(&f_str).ok()?, limits).ok()?;
                let f2 = f.mul(&f, limits).ok()?;
                total = total
                    .add(&f2.scale(&BigRational::from_integer(c.into())), limits)
                    .ok()?;
            }
            // Split positive terms to LHS and negative terms to RHS!
            let mut lhs_terms = Vec::new();
            let mut rhs_terms = Vec::new();
            for (m, coeff) in total.terms() {
                let mut e = Expr::Num(if coeff < &BigRational::zero() {
                    -coeff
                } else {
                    coeff.clone()
                });
                for (v, &exp) in m.powers() {
                    let factor = if exp == 1 {
                        Expr::var(v)
                    } else {
                        Expr::mk_pow(Expr::var(v), Expr::int(exp as i64))
                    };
                    e = clean_ast(&Expr::mk_mul(e, factor));
                }
                if coeff < &BigRational::zero() {
                    rhs_terms.push(e);
                } else {
                    lhs_terms.push(e);
                }
            }
            if lhs_terms.is_empty() || rhs_terms.is_empty() {
                return None;
            }
            let lhs = lhs_terms.into_iter().reduce(Expr::mk_add)?;
            let rhs = rhs_terms.into_iter().reduce(Expr::mk_add)?;
            Some(SeedState {
                assumptions: pos_assums(&vars, true),
                vars,
                lhs,
                rhs,
                unconstrained_pos: true,
                is_homogeneous: true,
                has_abs: false,
                eq_constraint: None,
                base_actions: vec![],
            })
        }
        3 => {
            // Seed 3: Constrained sum-of-squares / linear-sum seed (`sum x_i = n*s`)
            let n = if rng.chance(1, 2) { 3 } else { 4 };
            let vars = pick_vars(rng, n);
            let s = rng.range(1, 5);
            let p = rng.range(1, 8);
            let eq = format!("{} = {}", vars.join(" + "), (n as i64) * s);
            let mut asms = pos_assums(&vars, true);
            asms.push(eq.clone());
            let lhs = cyclic_sum_expr(&parse(&format!("{p}*{}^2", vars[0])).ok()?, &vars);
            let rhs = Expr::int((n as i64) * p * s * s);
            Some(SeedState {
                vars,
                assumptions: asms,
                lhs,
                rhs,
                unconstrained_pos: false,
                is_homogeneous: false,
                has_abs: false,
                eq_constraint: Some(eq),
                base_actions: vec![StepAction::Homogenize { expr: None }],
            })
        }
        4 => {
            // Seed 4: Schur / degree-4 symmetric polynomial seed (`p*sum a^2*(a-b)*(a-c) + ... >= 0`)
            let vars = pick_vars(rng, 3);
            let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
            let p = rng.range(1, 7);
            let q = rng.range(0, 6);
            let lhs = clean_ast(
                &parse(&format!(
                    "{p}*({a}^4 + {b}^4 + {c}^4) + {p}*{a}*{b}*{c}*({a} + {b} + {c}) + {q}*({a}^2*{b}^2 + {b}^2*{c}^2 + {c}^2*{a}^2)"
                ))
                .ok()?,
            );
            let rhs = clean_ast(
                &parse(&format!(
                    "{p}*({a}^3*{b} + {a}*{b}^3 + {b}^3*{c} + {b}*{c}^3 + {c}^3*{a} + {c}*{a}^3) + {q}*{a}*{b}*{c}*({a} + {b} + {c})"
                ))
                .ok()?,
            );
            Some(SeedState {
                assumptions: pos_assums(&vars, true),
                vars,
                lhs,
                rhs,
                unconstrained_pos: true,
                is_homogeneous: true,
                has_abs: false,
                eq_constraint: None,
                base_actions: vec![StepAction::Substitute {
                    kind: "buffalo".to_string(),
                    order: None,
                    scales: None,
                }],
            })
        }
        _ => {
            // Seed 5: Weighted Titu cubic fraction seed (`sum x_i^3 / (p*x_i^2 + q*x_{i+1}*x_{i+2}) >= ...`)
            let n = if rng.chance(1, 2) { 3 } else { 4 };
            let vars = pick_vars(rng, n);
            let (x0, x1, x2) = (&vars[0], &vars[1], &vars[2]);
            let p = rng.range(1, 9);
            let q = rng.range(1, 9);
            let term = if rng.chance(1, 2) {
                parse(&format!("{x0}^3 / ({p}*{x0}^2 + {q}*{x1}*{x2})")).ok()?
            } else {
                parse(&format!("{x0}^3 / ({p}*{x0}*{x1} + {q}*{x1}*{x2})")).ok()?
            };
            let lhs = cyclic_sum_expr(&term, &vars);
            let sum_v = vars.iter().map(Expr::var).reduce(Expr::mk_add)?;
            let rhs = clean_ast(&Expr::mk_div(sum_v, Expr::int(p + q)));
            Some(SeedState {
                assumptions: pos_assums(&vars, true),
                base_actions: vec![StepAction::CauchyHolder {
                    kind: "titu".to_string(),
                    weights: Some(vars.clone()),
                }],
                vars,
                lhs,
                rhs,
                unconstrained_pos: true,
                is_homogeneous: true,
                has_abs: false,
                eq_constraint: None,
            })
        }
    }
}

// ===========================================================================
// AlphaGeometry-style Layers 1..3: Composable Forward Algebraic Wrappers
// ===========================================================================

/// Apply one random mathematically-valid forward wrapper to `state`, returning
/// `(new_state, inverse_action, wrapper_tag)`!
fn apply_one_wrapper(
    rng: &mut Rng,
    state: &SeedState,
    limits: PolyLimits,
) -> Option<(SeedState, StepAction, &'static str)> {
    let n = state.vars.len();
    let lhs_s = state.lhs.to_string();
    let rhs_s = state.rhs.to_string();
    let high_deg = lhs_s.contains("^4")
        || lhs_s.contains("^5")
        || lhs_s.contains("^6")
        || rhs_s.contains("^4");
    let has_frac = lhs_s.contains('/') || rhs_s.contains('/');
    let mut allowed: Vec<u8> = vec![0]; // 0=Bridge always valid!
    if !state.has_abs {
        allowed.push(2); // CaseSplitAbs: AT MOST ONCE per problem (eliminates fake depth=8!)
    }
    if state.unconstrained_pos
        && !state.lhs.has_radicals()
        && !state.rhs.has_radicals()
        && !high_deg
    {
        allowed.push(3); // EvenPower (only on degree <= 3 -> max degree 6!)
        allowed.push(4); // LinearShift
        if n == 3 && !has_frac {
            allowed.push(5); // Ravi (keep fast polynomial/low-deg Ravi!)
        }
    }
    if state.eq_constraint.is_some()
        && n == 3
        && state
            .eq_constraint
            .as_deref()
            .is_some_and(|e| e.contains(" + ") && !e.contains('^') && !e.contains('/'))
    {
        allowed.push(6); // Recip
    }
    // TermBound wrapper only on fresh polynomial seeds without Motzkin/Schur base actions
    if !has_frac
        && !state.lhs.has_radicals()
        && state.base_actions.is_empty()
        && (3..=4).contains(&n)
    {
        allowed.push(1); // TermBound
    }

    let choice = *rng.pick(&allowed);
    match choice {
        0 => {
            // WrapBridge: either a TRUE transitive bridge `L >= M >= R` (M completely absent from L & R!)
            // or an algebraically expanded merged bridge `expand(L + A) >= expand(R + B)`!
            if !has_frac && !state.lhs.has_radicals() && rng.chance(1, 2) && n == 3 {
                let (a, b, c) = (&state.vars[0], &state.vars[1], &state.vars[2]);
                let k = rng.range(1, 9);
                let p = rng.range(1, 8);
                // Keep 3 separate additive fraction terms (no outer `p*(...)` wrapper) so weighted Titu matches!
                let l_e = parse(&format!(
                    "{p}*{a}^3/({a} + {k}*{b}) + {p}*{b}^3/({b} + {k}*{c}) + {p}*{c}^3/({c} + {k}*{a})"
                ))
                .ok()?;
                let m_e = parse(&format!("{p}*({a}^2 + {b}^2 + {c}^2) / {}", 1 + k)).ok()?;
                let r_e = if rng.chance(1, 2) {
                    parse(&format!("{p}*({a} + {b} + {c})^2 / {}", 3 * (1 + k))).ok()?
                } else {
                    parse(&format!("{p}*({a}*{b} + {b}*{c} + {c}*{a}) / {}", 1 + k)).ok()?
                };
                let next = SeedState {
                    vars: state.vars.clone(),
                    assumptions: pos_assums(&state.vars, true),
                    lhs: clean_ast(&l_e),
                    rhs: clean_ast(&r_e),
                    unconstrained_pos: true,
                    is_homogeneous: true,
                    has_abs: false,
                    eq_constraint: None,
                    base_actions: vec![StepAction::CauchyHolder {
                        kind: "titu".to_string(),
                        weights: Some(state.vars.clone()),
                    }],
                };
                Some((
                    next,
                    StepAction::InsertBridge {
                        expr: clean_ast(&m_e).to_string(),
                    },
                    "bridge_trans",
                ))
            } else {
                let (aux_a, aux_b) = random_aux_inequality(rng, &state.vars)?;
                let new_lhs =
                    expand_if_poly(&Expr::mk_add(state.lhs.clone(), aux_a.clone()), limits);
                let new_rhs = expand_if_poly(&Expr::mk_add(state.rhs.clone(), aux_b), limits);
                let bridge =
                    expand_if_poly(&Expr::mk_add(state.rhs.clone(), aux_a), limits).to_string();
                let mut next = state.clone();
                next.lhs = new_lhs;
                next.rhs = new_rhs;
                next.is_homogeneous = false;
                Some((next, StepAction::InsertBridge { expr: bridge }, "bridge"))
            }
        }
        1 => {
            // WrapTermBound: wrap cyclic polynomial `sum_cyc B_i >= R` into expanded rational sum!
            // Construct a random bound `B(x0, x1)` matching the LHS structure by replacing `state.lhs`
            // ONLY when `state` is Seed 3 (constrained sum of squares) or cyclic quadratic; otherwise build
            // an exact cyclic rational wrapper directly on `B = p*x0^2` or `p*x0 + q`!
            let x0 = &state.vars[0];
            let x1 = &state.vars[1];
            let x2 = &state.vars[2 % n];
            let p = rng.range(1, 8);
            let q = rng.range(1, 8);
            let r = rng.range(1, 7);
            let c1 = rng.range(1, 7);
            if rng.chance(1, 2) {
                // Constrained linear / fractional-linear / quadratic term_bound!
                let s = rng.range(1, 5);
                let new_eq = format!("{} = {}", state.vars.join(" + "), (n as i64) * s);
                let mut asms = pos_assums(&state.vars, true);
                asms.push(new_eq.clone());
                let (b_expr, rhs_expr) = match rng.range(0, 3) {
                    0 => (
                        parse(&format!("{p}*{x0}^2")).ok()?,
                        Expr::int((n as i64) * p * s * s),
                    ),
                    1 => (
                        parse(&format!("{p}*{x0} + {q}")).ok()?,
                        Expr::int((n as i64) * (p * s + q)),
                    ),
                    _ => {
                        let d = rng.range(2, 6);
                        let rhs_r = BigRational::new(((n as i64) * (p * s + q)).into(), d.into());
                        (
                            parse(&format!("({p}*{x0} + {q}) / {d}")).ok()?,
                            Expr::Num(rhs_r),
                        )
                    }
                };
                let d_expr = match rng.range(0, 3) {
                    0 => parse(&format!("{x0}^2 + {q}*{x1} + {r}")).ok()?,
                    1 => parse(&format!("{x0}^2 + {q}*{x1}^2 + {r}*{x2}")).ok()?,
                    _ => parse(&format!("({x0} + {q})*({x1} + {r})")).ok()?,
                };
                let margin = parse(&format!("{c1}*({x0} - {x1})^2")).ok()?;
                let n_poly = Poly::from_expr(
                    &Expr::mk_add(Expr::mk_mul(b_expr.clone(), d_expr.clone()), margin),
                    limits,
                )
                .ok()?;
                let term = Expr::mk_div(n_poly.to_expr(), d_expr);
                let next = SeedState {
                    vars: state.vars.clone(),
                    assumptions: asms,
                    lhs: cyclic_sum_expr(&term, &state.vars),
                    rhs: rhs_expr,
                    unconstrained_pos: false,
                    is_homogeneous: false,
                    has_abs: false,
                    eq_constraint: Some(new_eq),
                    base_actions: vec![],
                };
                let bound_str = clean_ast(&b_expr).to_string();
                Some((
                    next,
                    StepAction::SumBound {
                        kind: "term_bound".to_string(),
                        bound: Some(bound_str),
                    },
                    "term_bound",
                ))
            } else {
                // Homogeneous cyclic rational wrapper: `N/D >= p*x0^2`, `R = p*sum x_i*x_{i+1}`
                let b_expr = parse(&format!("{p}*{x0}^2")).ok()?;
                let d_expr = match rng.range(0, 3) {
                    0 => parse(&format!("{x0}^2 + {q}*{x1}^2 + {r}*{x1}*{x2}")).ok()?,
                    1 => parse(&format!("({x0} + {q}*{x1})*({x0} + {r}*{x2})")).ok()?,
                    _ => parse(&format!("{x0}^2 + {q}*{x0}*{x1} + {r}*{x2}^2")).ok()?,
                };
                let margin = parse(&format!("{c1}*({x0}^2 - {x1}*{x2})^2")).ok()?;
                let n_poly = Poly::from_expr(
                    &Expr::mk_add(Expr::mk_mul(b_expr.clone(), d_expr.clone()), margin),
                    limits,
                )
                .ok()?;
                let term = Expr::mk_div(n_poly.to_expr(), d_expr);
                let cyc_rhs = cyclic_sum_expr(&parse(&format!("{p}*{x0}*{x1}")).ok()?, &state.vars);
                let next = SeedState {
                    vars: state.vars.clone(),
                    assumptions: pos_assums(&state.vars, true),
                    lhs: cyclic_sum_expr(&term, &state.vars),
                    rhs: cyc_rhs,
                    unconstrained_pos: true,
                    is_homogeneous: true,
                    has_abs: false,
                    eq_constraint: None,
                    base_actions: vec![],
                };
                let bound_str = clean_ast(&b_expr).to_string();
                Some((
                    next,
                    StepAction::SumBound {
                        kind: "term_bound".to_string(),
                        bound: Some(bound_str),
                    },
                    "term_bound",
                ))
            }
        }
        2 => {
            // WrapCaseSplitAbs: inject `W*abs(E)` vs `W*E` on ANY inner problem!
            let x0 = &state.vars[0];
            let x1 = &state.vars[1];
            let x2 = &state.vars[2 % n];
            let p = rng.range(1, 8);
            let q = rng.range(1, 8);
            let k = rng.range(1, 7);
            let split_e = match rng.range(0, 4) {
                0 => parse(&format!("{p}*{x0} - {q}*{x1}")).ok()?,
                1 if n >= 4 => {
                    parse(&format!("{p}*{x0}*{x1} - {q}*{x2}*{}", state.vars[3])).ok()?
                }
                2 => parse(&format!("({x0} - {p})*({x1} - {p})")).ok()?,
                _ => parse(&format!("{p}*{x0}^2 - {q}*{x1}*{x2}")).ok()?,
            };
            let split_clean = clean_ast(&split_e);
            let weight = if rng.chance(1, 2) {
                Expr::int(k)
            } else {
                random_pos_poly(rng, &state.vars, 1)
            };
            let abs_e = Expr::Call("abs".to_string(), vec![split_clean.clone()]);
            let new_lhs = clean_ast(&Expr::mk_add(
                state.lhs.clone(),
                Expr::mk_mul(weight.clone(), abs_e),
            ));
            let new_rhs = expand_if_poly(
                &Expr::mk_add(state.rhs.clone(), Expr::mk_mul(weight, split_clean.clone())),
                limits,
            );
            let mut next = state.clone();
            next.lhs = new_lhs;
            next.rhs = new_rhs;
            next.unconstrained_pos = false;
            next.has_abs = true;
            Some((
                next,
                StepAction::CaseSplit {
                    expr: split_clean.to_string(),
                },
                "case_split",
            ))
        }
        3 => {
            // WrapEvenPower: substitute `x_i <- x_i^2` (doubles degree -> non-SOS!)
            let mut map = BTreeMap::new();
            for v in &state.vars {
                map.insert(v.clone(), Expr::mk_pow(Expr::var(v), Expr::int(2)));
            }
            let next = SeedState {
                vars: state.vars.clone(),
                assumptions: pos_assums(&state.vars, false),
                lhs: expand_if_poly(&subst_vars_expr(&state.lhs, &map), limits),
                rhs: expand_if_poly(&subst_vars_expr(&state.rhs, &map), limits),
                unconstrained_pos: true,
                is_homogeneous: state.is_homogeneous,
                has_abs: state.has_abs,
                eq_constraint: None,
                base_actions: state.base_actions.clone(),
            };
            Some((
                next,
                StepAction::Substitute {
                    kind: "even_power".to_string(),
                    order: None,
                    scales: None,
                },
                "even_power",
            ))
        }
        4 => {
            // WrapLinearShift: substitute `x_i <- x_i - k` under `x_i >= k`!
            let k = rng.range(1, 7);
            let mut map = BTreeMap::new();
            let mut asms = Vec::with_capacity(n);
            for v in &state.vars {
                map.insert(v.clone(), Expr::mk_sub(Expr::var(v), Expr::int(k)));
                asms.push(format!("{v} >= {k}"));
            }
            let next = SeedState {
                vars: state.vars.clone(),
                assumptions: asms,
                lhs: expand_if_poly(&subst_vars_expr(&state.lhs, &map), limits),
                rhs: expand_if_poly(&subst_vars_expr(&state.rhs, &map), limits),
                unconstrained_pos: false,
                is_homogeneous: false,
                has_abs: state.has_abs,
                eq_constraint: None,
                base_actions: state.base_actions.clone(),
            };
            Some((
                next,
                StepAction::Substitute {
                    kind: "linear_shift".to_string(),
                    order: None,
                    scales: None,
                },
                "linear_shift",
            ))
        }
        5 => {
            // WrapRavi: substitute `a <- b+c-a, b <- c+a-b, c <- a+b-c` under triangle assumptions!
            let (a, b, c) = (&state.vars[0], &state.vars[1], &state.vars[2]);
            let mut map = BTreeMap::new();
            map.insert(a.clone(), parse(&format!("{b} + {c} - {a}")).ok()?);
            map.insert(b.clone(), parse(&format!("{c} + {a} - {b}")).ok()?);
            map.insert(c.clone(), parse(&format!("{a} + {b} - {c}")).ok()?);
            let mut asms = pos_assums(&state.vars, true);
            asms.push(format!("{a} + {b} > {c}"));
            asms.push(format!("{b} + {c} > {a}"));
            asms.push(format!("{c} + {a} > {b}"));
            let next = SeedState {
                vars: state.vars.clone(),
                assumptions: asms,
                lhs: expand_if_poly(&subst_vars_expr(&state.lhs, &map), limits),
                rhs: expand_if_poly(&subst_vars_expr(&state.rhs, &map), limits),
                unconstrained_pos: false,
                is_homogeneous: state.is_homogeneous,
                has_abs: state.has_abs,
                eq_constraint: None,
                base_actions: state.base_actions.clone(),
            };
            Some((
                next,
                StepAction::Substitute {
                    kind: "ravi".to_string(),
                    order: None,
                    scales: None,
                },
                "ravi",
            ))
        }
        _ => {
            // WrapRecip: substitute `x_i <- 1/x_i` under `sum 1/x_i = C`!
            let mut map = BTreeMap::new();
            for v in &state.vars {
                map.insert(v.clone(), Expr::mk_div(Expr::int(1), Expr::var(v)));
            }
            let eq_raw = state.eq_constraint.as_ref()?;
            let eq_rel = parse_relation(eq_raw).ok()?;
            let new_eq = Relation {
                lhs: subst_vars_expr(&eq_rel.lhs, &map),
                op: eq_rel.op,
                rhs: eq_rel.rhs,
            }
            .to_string();
            let mut asms = pos_assums(&state.vars, true);
            asms.push(new_eq.clone());
            let next = SeedState {
                vars: state.vars.clone(),
                assumptions: asms,
                lhs: subst_vars_expr(&state.lhs, &map),
                rhs: subst_vars_expr(&state.rhs, &map),
                unconstrained_pos: false,
                is_homogeneous: false,
                has_abs: state.has_abs,
                eq_constraint: Some(new_eq),
                base_actions: state.base_actions.clone(),
            };
            Some((
                next,
                StepAction::Substitute {
                    kind: "recip".to_string(),
                    order: None,
                    scales: None,
                },
                "recip",
            ))
        }
    }
}

/// Forward-Wrapping Pipeline (~75% of slots):
/// Sample a random seed -> apply 1..3 random forward wrappers -> reverse stack -> replay & verify L0!
fn gen_forward_wrapped(rng: &mut Rng, limits: PolyLimits) -> Option<GeneratedChain> {
    let mut state = sample_seed(rng, limits)?;
    let num_layers = rng.range(1, 4) as usize; // 1, 2, or 3 layers!
    let mut inv_stack: Vec<StepAction> = Vec::with_capacity(num_layers + state.base_actions.len());
    let mut top_tag = "wrapped";

    for _ in 0..num_layers {
        let Some((next_state, inv_act, tag)) = apply_one_wrapper(rng, &state, limits) else {
            break;
        };
        state = next_state;
        inv_stack.push(inv_act);
        top_tag = tag;
    }
    if inv_stack.is_empty() {
        return None;
    }
    // Reverse wrapper stack so outermost wrapper is undone FIRST, then append inner seed's base_actions!
    inv_stack.reverse();
    inv_stack.extend(state.base_actions);

    let sp = clean_problem(
        rng,
        StepProblem {
            variables: state.vars,
            assumptions: state.assumptions,
            goal: Relation {
                lhs: state.lhs,
                op: RelOp::Ge,
                rhs: state.rhs,
            }
            .to_string(),
            bound_constant: None,
        },
        true,
    )?;

    // Gate 1: MUST fail MinimalLeafStrategy (0-step)!
    if is_solved_by_minimal_leaf(&sp, limits) {
        return None;
    }

    let (root_cert, steps) = replay_action_stack(&sp, &inv_stack, limits)?;
    if steps.is_empty() {
        return None;
    }
    Some(GeneratedChain {
        pipeline: "A_forward_wrap",
        family: top_tag,
        root_problem: sp,
        root_cert,
        steps,
    })
}

/// Specialist Pipeline (~25% of slots): covers radical/Holder, tangent, complement-Titu,
/// prod_one, cbrt_var, factor_amgm, and multi-constraint `Homogenize(expr)` + `AddLemma`.
fn gen_specialist(rng: &mut Rng, limits: PolyLimits) -> Option<GeneratedChain> {
    let vars = pick_vars(rng, 3);
    let (a, b, c) = (&vars[0], &vars[1], &vars[2]);
    let p = rng.range(1, 10);
    let q = rng.range(1, 10);
    let s = rng.range(1, 5);

    let (family, sp, stack) = match rng.range(0, 11) {
        0 => {
            // Weighted `recip_radical_holder` (generalized IMO 2001 P2)
            let target = *rng.pick(&[4i64, 9, 16, 25]);
            let p2 = rng.range(1, (target - 1).min(10));
            let r2 = rng.range(0, 3);
            let q2 = target - p2 - 2 * r2;
            if q2 <= 0 {
                return None;
            }
            let rhs = match target {
                4 => "3/2",
                9 => "1",
                16 => "3/4",
                _ => "3/5",
            };
            let term = if r2 == 0 {
                parse(&format!("{a} / sqrt({p2}*{a}^2 + {q2}*{b}*{c})")).ok()?
            } else {
                parse(&format!(
                    "{a} / sqrt({p2}*{a}^2 + {q2}*{b}*{c} + {r2}*({b}^2 + {c}^2))"
                ))
                .ok()?
            };
            let lhs = cyclic_sum_expr(&term, &vars);
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars.clone(),
                    assumptions: pos_assums(&vars, true),
                    goal: format!("{lhs} >= {rhs}"),
                    bound_constant: None,
                },
                true,
            )?;
            let weights = if rng.chance(1, 2) {
                Some(vec![
                    format!("{a} + {b} + {c}"),
                    format!("{b} + {c} + {a}"),
                    format!("{c} + {a} + {b}"),
                ])
            } else {
                None
            };
            (
                "spec_holder",
                sp,
                vec![StepAction::CauchyHolder {
                    kind: "recip_radical_holder".to_string(),
                    weights,
                }],
            )
        }
        1 => {
            // `radical_cauchy` / `radical_linear` under `a + b + c = 3*s`
            let mut asms = pos_assums(&vars, true);
            asms.push(format!("{a} + {b} + {c} = {}", 3 * s));
            let (goal, act) = if rng.chance(1, 2) {
                (
                    format!(
                        "sqrt({p}*{a} + {q}) + sqrt({p}*{b} + {q}) + sqrt({p}*{c} + {q}) <= sqrt({})",
                        9 * (p * s + q)
                    ),
                    StepAction::CauchyHolder {
                        kind: "radical_cauchy".to_string(),
                        weights: None,
                    },
                )
            } else {
                let m = 3 * s * s;
                (
                    format!(
                        "sqrt({a}^2 + {m}) + sqrt({b}^2 + {m}) + sqrt({c}^2 + {m}) >= {}",
                        6 * s
                    ),
                    StepAction::SumBound {
                        kind: "radical_linear".to_string(),
                        bound: None,
                    },
                )
            };
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
                true,
            )?;
            ("spec_radical", sp, vec![act])
        }
        2 => {
            // `tangent` under `a + b + c = 3*s`
            let mut asms = pos_assums(&vars, true);
            asms.push(format!("{a} + {b} + {c} = {}", 3 * s));
            let rhs = BigRational::new((3 * p * s * s).into(), (s * s + q).into());
            let goal = format!(
                "{p}*{a}^2/({a}^2 + {q}) + {p}*{b}^2/({b}^2 + {q}) + {p}*{c}^2/({c}^2 + {q}) <= {}",
                fmt_rat(&rhs)
            );
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
                true,
            )?;
            (
                "spec_tangent",
                sp,
                vec![StepAction::SumBound {
                    kind: "tangent".to_string(),
                    bound: None,
                }],
            )
        }
        3 => {
            // `complement_titu`
            let rhs = BigRational::new(3.into(), (p + 2 * q).into());
            let goal = format!(
                "{a}/({p}*{a} + {q}*({b} + {c})) + {b}/({p}*{b} + {q}*({c} + {a})) + {c}/({p}*{c} + {q}*({a} + {b})) <= {}",
                fmt_rat(&rhs)
            );
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars.clone(),
                    assumptions: pos_assums(&vars, true),
                    goal,
                    bound_constant: None,
                },
                true,
            )?;
            (
                "spec_comp_titu",
                sp,
                vec![StepAction::CauchyHolder {
                    kind: "complement_titu".to_string(),
                    weights: None,
                }],
            )
        }
        4 => {
            // `prod_one_poly` under `a*b*c = 1`
            let mut asms = pos_assums(&vars, true);
            asms.push(format!("{a}*{b}*{c} = 1"));
            let goal = format!(
                "{p}*({a}^3 + {b}^3 + {c}^3) + {q}*({a}*{b} + {b}*{c} + {c}*{a}) >= {}",
                3 * (p + q)
            );
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
                true,
            )?;
            (
                "spec_prod_one",
                sp,
                vec![StepAction::Substitute {
                    kind: "prod_one_poly".to_string(),
                    order: None,
                    scales: None,
                }],
            )
        }
        5 => {
            // `cbrt_var` under `a + b + c = 3*s^3`
            let mut asms = pos_assums(&vars, true);
            asms.push(format!("{a} + {b} + {c} = {}", 3 * s * s * s));
            let goal = format!("{a}^(1/3) + {b}^(1/3) + {c}^(1/3) <= {}", 3 * s);
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
                true,
            )?;
            (
                "spec_cbrt",
                sp,
                vec![StepAction::Substitute {
                    kind: "cbrt_var".to_string(),
                    order: None,
                    scales: None,
                }],
            )
        }
        6 => {
            // Genuine NON-`abs` CaseSplit: degree-5 Schur / symmetric ordered split `CaseSplit(a - b) -> buffalo`
            let goal = format!(
                "{p}*({a}^3*({a} - {b})*({a} - {c}) + {b}^3*({b} - {c})*({b} - {a}) + {c}^3*({c} - {a})*({c} - {b})) + {q}*({a} - {b})^2*({b} - {c})^2 >= 0"
            );
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars.clone(),
                    assumptions: pos_assums(&vars, true),
                    goal,
                    bound_constant: None,
                },
                true,
            )?;
            (
                "spec_casesplit_noabs",
                sp,
                vec![
                    StepAction::CaseSplit {
                        expr: format!("{a} - {b}"),
                    },
                    StepAction::Substitute {
                        kind: "buffalo".to_string(),
                        order: None,
                        scales: None,
                    },
                ],
            )
        }
        7 => {
            // 4-var rational homogeneous `term_bound` (cleared degree = 8 -> BEYOND BASELINE!):
            // `sum p*a^2 / (a^2 + b^2 + 2*c*d) >= p` via `bound = p*a^2 / (a^2 + b^2 + c^2 + d^2)`!
            let vars4 = pick_vars(rng, 4);
            let (x, y, z, w) = (&vars4[0], &vars4[1], &vars4[2], &vars4[3]);
            let b_str =
                clean_ast(&parse(&format!("{p}*{x}^2 / ({x}^2 + {y}^2 + {z}^2 + {w}^2)")).ok()?)
                    .to_string();
            let term_clean = if rng.chance(1, 2) {
                parse(&format!("{p}*{x}^2 / ({x}^2 + {y}^2 + 2*{z}*{w})")).ok()?
            } else {
                parse(&format!("{p}*{x}^2 / ({x}^2 + 2*{y}*{z} + {w}^2)")).ok()?
            };
            let lhs = cyclic_sum_expr(&term_clean, &vars4);
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars4.clone(),
                    assumptions: pos_assums(&vars4, true),
                    goal: format!("{lhs} >= {p}"),
                    bound_constant: None,
                },
                true,
            )?;
            (
                "spec_rat_term_bound",
                sp,
                vec![StepAction::SumBound {
                    kind: "term_bound".to_string(),
                    bound: Some(b_str),
                }],
            )
        }
        8 => {
            // 4-var weighted Titu: `sum x^3/(p*x^2 + q*y*z) >= (x+y+z+w)/(p+q)` with `weights: [x,y,z,w]`
            let vars4 = pick_vars(rng, 4);
            let (x, y, z, w) = (&vars4[0], &vars4[1], &vars4[2], &vars4[3]);
            let term = parse(&format!("{x}^3 / ({p}*{x}^2 + {q}*{y}*{z})")).ok()?;
            let lhs = cyclic_sum_expr(&term, &vars4);
            let rhs = clean_ast(&parse(&format!("({x} + {y} + {z} + {w}) / {}", p + q)).ok()?);
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars4.clone(),
                    assumptions: pos_assums(&vars4, true),
                    goal: format!("{lhs} >= {rhs}"),
                    bound_constant: None,
                },
                true,
            )?;
            (
                "spec_weighted_titu",
                sp,
                vec![StepAction::CauchyHolder {
                    kind: "titu".to_string(),
                    weights: Some(vars4),
                }],
            )
        }
        9 => {
            // 4-var multiplicative `factor_amgm`: `(p*x+q)*(p*y+q)*(p*z+q)*(p*w+q) <= (p*s+q)^4`
            let vars4 = pick_vars(rng, 4);
            let (x, y, z, w) = (&vars4[0], &vars4[1], &vars4[2], &vars4[3]);
            let mut asms = pos_assums(&vars4, true);
            asms.push(format!("{x} + {y} + {z} + {w} = {}", 4 * s));
            let rhs_v = (p * s + q).pow(4);
            let goal = format!(
                "({p}*{x} + {q})*({p}*{y} + {q})*({p}*{z} + {q})*({p}*{w} + {q}) <= {rhs_v}"
            );
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars4,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
                true,
            )?;
            (
                "spec_factor_amgm",
                sp,
                vec![StepAction::ProdBound {
                    kind: "factor_amgm".to_string(),
                }],
            )
        }
        _ => {
            // Multi-constraint `Homogenize(expr)` on degree-5 constrained rational
            let r = rng.range(1, 9);
            let eq_str = clean_goal_str(&format!("{a} + {b} + {c} = {}", 3 * s))?;
            let mut asms = pos_assums(&vars, true);
            asms.push(format!("{a} + {b} + {c} > 0"));
            asms.push(eq_str.clone());
            let rhs = BigRational::new((3 * p * s).into(), (q + r).into());
            let goal = format!(
                "{p}*({a}^3/({q}*{b}^2 + {r}*{c}^2) + {b}^3/({q}*{c}^2 + {r}*{a}^2) + {c}^3/({q}*{a}^2 + {r}*{b}^2)) >= {}",
                fmt_rat(&rhs)
            );
            let sp = clean_problem(
                rng,
                StepProblem {
                    variables: vars,
                    assumptions: asms,
                    goal,
                    bound_constant: None,
                },
                true,
            )?;
            (
                "spec_homog",
                sp,
                vec![StepAction::Homogenize { expr: Some(eq_str) }],
            )
        }
    };

    if is_solved_by_minimal_leaf(&sp, limits) {
        return None;
    }
    let (root_cert, steps) = replay_action_stack(&sp, &stack, limits)?;
    if steps.is_empty() {
        return None;
    }
    Some(GeneratedChain {
        pipeline: "B_specialist",
        family,
        root_problem: sp,
        root_cert,
        steps,
    })
}

fn sample_one_chain(slot: usize, seed: u64, limits: PolyLimits) -> Option<GeneratedChain> {
    let mut rng = Rng::new(seed ^ ((slot as u64).wrapping_mul(0x517c_c1b7_2722_0a95)));
    // 75% AlphaGeometry-style Multi-Layer Forward Wrapping, 25% Specialist Actions
    if slot % 4 < 3 {
        gen_forward_wrapped(&mut rng, limits)
    } else {
        gen_specialist(&mut rng, limits)
    }
}

/// Generate a high-diversity, AST-cleaned, zero-leakage L0-verified dataset.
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
    let mut by_action_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_skel_counts: BTreeMap<String, usize> = BTreeMap::new();

    let action_cap = (target_traces * 18 / 100).max(20);
    let skel_cap = (target_traces / 60).clamp(10, 300);

    let batch_size = (worker_threads * 8)
        .max(32)
        .min(target_traces.saturating_mul(4).max(32));
    let max_attempts = target_traces.saturating_mul(32).max(24_000);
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
            // Reject overly verbose actions (e.g. 15-monomial expanded bridges) so the 2B model
            // only learns concise, human-predictable algebraic expressions (<= 140 chars JSON)!
            if chain.steps.iter().any(|(_, act)| {
                serde_json::to_string(act)
                    .map(|s| s.len() > 140)
                    .unwrap_or(true)
            }) {
                continue;
            }
            if let Some((_, root_act)) = chain.steps.first() {
                let ak = action_kind_label(root_act);
                if by_action_counts.get(&ak).copied().unwrap_or(0) >= action_cap {
                    continue;
                }
            }
            let r_skel = skeleton_key(&chain.root_problem.variables, &chain.root_problem.goal);
            if by_skel_counts.get(&r_skel).copied().unwrap_or(0) >= skel_cap {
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

            *by_skel_counts.entry(r_skel).or_insert(0) += 1;
            minimal_rejected_roots += 1;
            if audit_roots.len() < 200 {
                audit_roots.push(chain.root_problem.clone());
            }
            if sample_certs.len() < 1000 {
                sample_certs.push((chain.root_problem.clone(), chain.root_cert));
            }

            let depth = chain.steps.len();
            root_id += 1;

            for (step_idx, (sp, act)) in chain.steps.into_iter().enumerate() {
                let ak = action_kind_label(&act);
                if step_idx > 0 && by_action_counts.get(&ak).copied().unwrap_or(0) >= action_cap {
                    continue;
                }
                let step_key = format!(
                    "{}|ACT[{}]",
                    canonical_problem_key(&sp.variables, &sp.assumptions, &sp.goal),
                    serde_json::to_string(&act).unwrap_or_default()
                );
                if step_idx > 0 && !seen.insert(step_key) {
                    continue;
                }
                if chain.pipeline == "A_forward_wrap" {
                    pipeline_a_traces += 1;
                } else {
                    pipeline_b_traces += 1;
                }
                *by_action_counts.entry(ak.clone()).or_insert(0) += 1;
                traces.push(SynthTrace {
                    id: format!("synth_{root_id:06}_s{step_idx}"),
                    pipeline: chain.pipeline.to_string(),
                    family: chain.family.to_string(),
                    action_kind: ak,
                    depth,
                    step_idx,
                    problem: StepProblem {
                        variables: sp.variables,
                        assumptions: sp.assumptions,
                        goal: clean_goal_str(&sp.goal).unwrap_or(sp.goal),
                        bound_constant: sp.bound_constant,
                    },
                    action: act,
                    cert_steps: 1,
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
            "synth-data progress: cursor={cursor}/{max_attempts} traces={}/{target_traces} (wrap={pipeline_a_traces}, spec={pipeline_b_traces}, roots={minimal_rejected_roots}, skels={})",
            traces.len(),
            by_skel_counts.len()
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

    // Parallel Gate-2 audit on sampled roots.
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
        unique_skeletons: by_skel_counts.len(),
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
    fn small_forward_wrap_generation_verifies_l0() {
        let tmp = std::env::temp_dir().join("genesis_synth_v5_test");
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
