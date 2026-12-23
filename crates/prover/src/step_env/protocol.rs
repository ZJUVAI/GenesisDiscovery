//! Wire types and conversion of input syntax. No search runs in this module.
use expr::{Expr, Relation, parse, parse_relation};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, time::Instant};
use verify::{Problem, ProofCert};

fn default_true() -> bool {
    true
}

fn default_ce_samples() -> usize {
    512
}

fn default_leaf_sos_deg() -> u32 {
    6
}

fn default_tangent_kind() -> String {
    "tangent".to_string()
}

fn default_factor_amgm_kind() -> String {
    "factor_amgm".to_string()
}

fn default_titu_kind() -> String {
    "titu".to_string()
}

fn default_power_two() -> u32 {
    2
}

/// Serializable string representation of a `verify::Problem` for LLM / Python I/O.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StepProblem {
    pub variables: Vec<String>,
    pub assumptions: Vec<String>,
    pub goal: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bound_constant: Option<String>,
}

impl StepProblem {
    pub fn to_problem(&self) -> Result<Problem, String> {
        let mut assumptions = Vec::with_capacity(self.assumptions.len());
        for a in &self.assumptions {
            assumptions.push(parse_relation(a).map_err(|e| format!("assumption `{a}`: {e}"))?);
        }
        let mut goal =
            parse_relation(&self.goal).map_err(|e| format!("goal `{}`: {e}", self.goal))?;
        if let Some(ref c_str) = self.bound_constant {
            let c_expr = parse(c_str).map_err(|e| format!("bound_constant `{c_str}`: {e}"))?;
            if !c_expr.free_vars().is_empty() {
                return Err("bound_constant must be closed".into());
            }
            let c_val = c_expr
                .eval_rational(&BTreeMap::new())
                .map(Expr::Num)
                .unwrap_or(c_expr);
            let mut sub = BTreeMap::new();
            sub.insert("C".to_string(), c_val);
            goal = Relation {
                lhs: goal.lhs.substitute(&sub),
                op: goal.op,
                rhs: goal.rhs.substitute(&sub),
            };
        }
        Ok(Problem {
            variables: self.variables.clone(),
            assumptions,
            goal,
        })
    }

    pub fn from_problem(p: &Problem) -> Self {
        Self {
            variables: p.variables.clone(),
            assumptions: p.assumptions.iter().map(|r| r.to_string()).collect(),
            goal: p.goal.to_string(),
            bound_constant: None,
        }
    }
}

/// Pure-L0 compilable high-level mathematical actions for AI search & RL.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum StepAction {
    /// Split `L >= R` into `L >= M` and `M >= R` (pure-L0 transitivity).
    InsertBridge { expr: String },
    /// Cut rule: prove auxiliary `lemma`, then prove `goal` with `lemma` added to assumptions.
    AddLemma { lemma: String },
    /// Ordered-field totality split: `expr >= 0` vs `-expr >= 0` (native `CaseSplitCert` + `abs` elimination).
    CaseSplit { expr: String },
    /// Pure-L0 algebraic substitution (`ravi`, `buffalo`, `rescale`, `sqrt_var`, `cbrt_var`,
    /// `even_power`, `prod_one_param`, `prod_one_poly`, `recip`, `linear_shift`).
    Substitute {
        kind: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        order: Option<Vec<String>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        scales: Option<BTreeMap<String, String>>,
    },
    /// Pure-L0 homogenization using equality/product constraints (`a+b+c=k`, `ab+bc+ca=k`, `a*b*c=1`).
    Homogenize {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        expr: Option<String>,
    },
    /// Pure-L0 additive termwise bounding (`tangent`, `cyclic_linear`, `reverse_amgm`,
    /// `denom_amgm`, `radical_linear`, `term_bound`).
    SumBound {
        #[serde(default = "default_tangent_kind")]
        kind: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        bound: Option<String>,
    },
    /// Pure-L0 multiplicative factorwise bounding (`factor_amgm`, `univar_factor`).
    ProdBound {
        #[serde(default = "default_factor_amgm_kind")]
        kind: String,
    },
    /// Pure-L0 Cauchy-Schwarz / Titu / Hölder reduction (`titu`, `complement_titu`,
    /// `radical_cauchy`, `recip_radical_holder`, `recip_radical_cauchy`).
    CauchyHolder {
        #[serde(default = "default_titu_kind")]
        kind: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        weights: Option<Vec<String>>,
    },
    /// Pure-L0 non-negative power lift (`degree = 2` squaring lift, `degree = 6` mixed root lift).
    PowerLift {
        #[serde(default = "default_power_two")]
        degree: u32,
    },
    /// Invoke deterministic leaf solver with configurable budget.
    CallLeafSolver {
        #[serde(default = "default_leaf_sos_deg")]
        max_sos_degree: u32,
        #[serde(default)]
        max_multistep_depth: u8,
    },
}

/// JSON-RPC request for `bench step-env`.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "cmd", rename_all = "snake_case")]
pub enum StepRequest {
    Step {
        problem: StepProblem,
        action: StepAction,
        #[serde(default = "default_true")]
        check_counterexample: bool,
        #[serde(default = "default_true")]
        try_fast_leaf: bool,
        #[serde(default = "default_ce_samples")]
        ce_samples: usize,
        #[serde(default)]
        minimal_leaf: bool,
    },
    Compose {
        problem: StepProblem,
        action: StepAction,
        child_certs: Vec<ProofCert>,
    },
    Verify {
        problem: StepProblem,
        cert: ProofCert,
    },
    BoundCandidates {
        problem: StepProblem,
    },
    CheckConstantsEqual {
        a: String,
        b: String,
    },
}

/// JSON-RPC response from `bench step-env`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StepResponse {
    pub ok: bool,
    /// Comparison can return `equal`, `unequal` or `unknown`. A refuted child
    /// has `refuted_subgoal_idx` and does not refute the parent.
    pub status: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bound_constants: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub subgoals: Vec<StepProblem>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub subgoal_solved: Vec<bool>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub subgoal_certs: Vec<Option<ProofCert>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refuted_subgoal_idx: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cert: Option<ProofCert>,
    pub elapsed_ms: u128,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

impl StepResponse {
    pub(super) fn new(status: &str, start: Instant) -> Self {
        Self {
            ok: status != "invalid",
            status: status.into(),
            bound_constants: vec![],
            subgoals: vec![],
            subgoal_solved: vec![],
            subgoal_certs: vec![],
            counterexample: None,
            refuted_subgoal_idx: None,
            cert: None,
            elapsed_ms: start.elapsed().as_millis(),
            error: None,
        }
    }

    pub(super) fn solved(cert: ProofCert, start: Instant) -> Self {
        Self {
            cert: Some(cert),
            ..Self::new("solved", start)
        }
    }

    pub(super) fn invalid(err: impl Into<String>, start: Instant) -> Self {
        Self {
            error: Some(err.into()),
            ..Self::new("invalid", start)
        }
    }
}
