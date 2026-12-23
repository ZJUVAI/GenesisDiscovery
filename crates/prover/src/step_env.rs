//! Interactive pure-L0 step environment (`StepEnv`) for Neuro-Symbolic Search & RL.
//!
//! Exposes a stateless JSON-RPC protocol (`StepRequest` -> `StepResponse`) where an external
//! AI policy proposes discrete pure-L0 mathematical actions across 8 orthogonal families:
//! 1. `Homogenize` (constraint-selected rational & polynomial homogenization)
//! 2. `Substitute` (`ravi`, `buffalo`, `rescale`, `sqrt_var`, `cbrt_var`, `even_power`,
//!    `prod_one_param`, `prod_one_poly`, `recip`, `linear_shift`)
//! 3. `SumBound` (`tangent`, `cyclic_linear`, `reverse_amgm`, `denom_amgm`, `radical_linear`, `term_bound`)
//! 4. `ProdBound` (`factor_amgm`, `univar_factor`)
//! 5. `CauchyHolder` (`titu`, `complement_titu`, `radical_cauchy`, `recip_radical_holder`, `recip_radical_cauchy`)
//! 6. `PowerLift` (`degree = 2` squaring lift, `degree = 6` mixed root lift)
//! 7. `CaseSplit` (ordered-field totality + `abs(E)` elimination + vacuous branch closure)
//! 8. `InsertBridge`, `AddLemma`, `CallLeafSolver`
//!
//! False proof red line: 0% (every returned `ProofCert` passes `verify::verify_proof`).

use crate::BaselineStrategy;
use crate::counterexample::find_counterexample;
use crate::strategy::{ProverConfig, SolveOutcome, Strategy};
use expr::{Expr, Monomial, Poly, PolyLimits, RelOp, Relation, parse, parse_relation};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proof::CertBuilder;
use proof::relocate::remap_rule;
use proof::relocate::shift_with_roots;
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::time::Instant;
use verify::{CaseSplitCert, L0Rule, Problem, ProofCert, RadicalLift, verify_proof};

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
    /// `"solved"` | `"subgoals"` | `"refuted"` | `"invalid"` | `"verified"` | `"candidates"` | `"equal"` | `"unequal"`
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
    fn invalid(err: impl Into<String>, start: Instant) -> Self {
        Self {
            ok: false,
            status: "invalid".to_string(),
            bound_constants: vec![],
            subgoals: vec![],
            subgoal_solved: vec![],
            subgoal_certs: vec![],
            counterexample: None,
            refuted_subgoal_idx: None,
            cert: None,
            elapsed_ms: start.elapsed().as_millis(),
            error: Some(err.into()),
        }
    }

    fn solved(cert: ProofCert, start: Instant) -> Self {
        Self {
            ok: true,
            status: "solved".to_string(),
            bound_constants: vec![],
            subgoals: vec![],
            subgoal_solved: vec![],
            subgoal_certs: vec![],
            counterexample: None,
            refuted_subgoal_idx: None,
            cert: Some(cert),
            elapsed_ms: start.elapsed().as_millis(),
            error: None,
        }
    }
}

fn format_assignment(m: &BTreeMap<String, BigRational>) -> BTreeMap<String, String> {
    m.iter().map(|(k, v)| (k.clone(), v.to_string())).collect()
}

/// Normalize any relation into `(lhs - rhs) op 0` (flipping `Le`/`Lt` to `Ge`/`Gt`).
fn canonical_diff(rel: &Relation) -> (Expr, RelOp) {
    match rel.op {
        RelOp::Ge => (Expr::mk_sub(rel.lhs.clone(), rel.rhs.clone()), RelOp::Ge),
        RelOp::Gt => (Expr::mk_sub(rel.lhs.clone(), rel.rhs.clone()), RelOp::Gt),
        RelOp::Le => (Expr::mk_sub(rel.rhs.clone(), rel.lhs.clone()), RelOp::Ge),
        RelOp::Lt => (Expr::mk_sub(rel.rhs.clone(), rel.lhs.clone()), RelOp::Gt),
        RelOp::Eq => (Expr::mk_sub(rel.lhs.clone(), rel.rhs.clone()), RelOp::Eq),
        RelOp::Ne => (Expr::mk_sub(rel.lhs.clone(), rel.rhs.clone()), RelOp::Ne),
    }
}

/// Apply a variable substitution map `var -> expr` recursively to an `Expr`.
fn subst_expr(e: &Expr, map: &BTreeMap<String, Expr>) -> Expr {
    match e {
        Expr::Num(c) => Expr::Num(c.clone()),
        Expr::Var(v) => map.get(v).cloned().unwrap_or_else(|| Expr::Var(v.clone())),
        Expr::Neg(a) => Expr::mk_neg(subst_expr(a, map)),
        Expr::Add(a, b) => Expr::mk_add(subst_expr(a, map), subst_expr(b, map)),
        Expr::Sub(a, b) => Expr::mk_sub(subst_expr(a, map), subst_expr(b, map)),
        Expr::Mul(a, b) => Expr::mk_mul(subst_expr(a, map), subst_expr(b, map)),
        Expr::Div(a, b) => Expr::mk_div(subst_expr(a, map), subst_expr(b, map)),
        Expr::Pow(a, b) => Expr::mk_pow(subst_expr(a, map), subst_expr(b, map)),
        Expr::Call(name, args) => Expr::Call(
            name.clone(),
            args.iter().map(|a| subst_expr(a, map)).collect(),
        ),
    }
}

fn subst_rel(r: &Relation, map: &BTreeMap<String, Expr>) -> Relation {
    Relation {
        lhs: subst_expr(&r.lhs, map),
        op: r.op,
        rhs: subst_expr(&r.rhs, map),
    }
}

fn subst_rule(rule: &L0Rule, map: &BTreeMap<String, Expr>) -> L0Rule {
    match rule {
        L0Rule::SquareNonNeg(e) => L0Rule::SquareNonNeg(subst_expr(e, map)),
        L0Rule::PolyIdentity {
            target,
            base,
            ideal_terms,
        } => L0Rule::PolyIdentity {
            target: subst_expr(target, map),
            base: *base,
            ideal_terms: ideal_terms
                .iter()
                .map(|(h, idx)| (subst_expr(h, map), *idx))
                .collect(),
        },
        L0Rule::DivPosFactor {
            product_step,
            pos_factor_step,
            quotient,
        } => L0Rule::DivPosFactor {
            product_step: *product_step,
            pos_factor_step: *pos_factor_step,
            quotient: subst_expr(quotient, map),
        },
        other => other.clone(),
    }
}

fn subst_cert_exprs(cert: &ProofCert, map: &BTreeMap<String, Expr>) -> ProofCert {
    ProofCert {
        radical_lifts: cert
            .radical_lifts
            .iter()
            .map(|rl| RadicalLift {
                var: rl.var.clone(),
                radicand: subst_expr(&rl.radicand, map),
                nonneg_step: rl.nonneg_step,
                degree: rl.degree,
            })
            .collect(),
        homogenization: cert
            .homogenization
            .as_ref()
            .map(|h| verify::Homogenization {
                scale_sum: subst_expr(&h.scale_sum, map),
                pos_sum_step: h.pos_sum_step,
                check_origin: h.check_origin,
            }),
        case_split: cert.case_split.as_ref().map(|cs| {
            Box::new(CaseSplitCert {
                split_expr: subst_expr(&cs.split_expr, map),
                nonneg_branch: Box::new(subst_cert_exprs(&cs.nonneg_branch, map)),
                nonpos_branch: Box::new(subst_cert_exprs(&cs.nonpos_branch, map)),
            })
        }),
        steps: cert.steps.iter().map(|s| subst_rule(s, map)).collect(),
        denom_guards: cert
            .denom_guards
            .iter()
            .map(|(e, idx)| (subst_expr(e, map), *idx))
            .collect(),
        conclusion: cert.conclusion,
    }
}

fn flatten_add(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(a, b) => {
            flatten_add(a, out);
            flatten_add(b, out);
        }
        Expr::Mul(a, b) if a.eval_rational(&BTreeMap::new()).is_ok_and(|c| c.is_one()) => {
            flatten_add(b, out);
        }
        Expr::Mul(a, b) if b.eval_rational(&BTreeMap::new()).is_ok_and(|c| c.is_one()) => {
            flatten_add(a, out);
        }
        _ => out.push(e.clone()),
    }
}

// ---------------------------------------------------------------------------
// Pure-L0 Algebraic Homogenization Subgoal & Certificate Composer
// ---------------------------------------------------------------------------

struct HomogPlan {
    subgoal: Problem,
    eq_orig_idx: usize,
    /// `eq_poly == eq_sign * (s_poly - c_val)` where `s_poly` is homogeneous of degree `d_s >= 1`, `c_val > 0`.
    eq_poly: Poly,
    s_poly: Poly,
    c_val: BigRational,
    /// For each non-trivial original assumption kept in `subgoal.assumptions`, its original index.
    kept_orig_indices: Vec<usize>,
    /// Pairs `(orig_denom_expr, hom_denom_poly)` for guarding original denominators modulo `eq_poly = 0`.
    denom_pairs: Vec<(Expr, Poly)>,
}

fn cmp_monom_lex(a: &Monomial, b: &Monomial, vars: &[String]) -> Ordering {
    for v in vars {
        let ea = a.powers().get(v).copied().unwrap_or(0);
        let eb = b.powers().get(v).copied().unwrap_or(0);
        match ea.cmp(&eb) {
            Ordering::Equal => continue,
            ord => return ord,
        }
    }
    a.powers().cmp(b.powers())
}

fn monom_divides(divisor: &Monomial, target: &Monomial) -> Option<Monomial> {
    let mut quot = target.powers().clone();
    for (v, &ed) in divisor.powers() {
        let et = quot.get(v).copied().unwrap_or(0);
        if et < ed {
            return None;
        }
        if et == ed {
            quot.remove(v);
        } else {
            quot.insert(v.clone(), et - ed);
        }
    }
    Some(Monomial::from_powers(quot))
}

fn monom_to_poly(m: &Monomial, coeff: BigRational, limits: PolyLimits) -> Option<Poly> {
    let mut p = Poly::constant(coeff);
    for (v, &e) in m.powers() {
        if e > 0 {
            p = p.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
        }
    }
    Some(p)
}

/// Exact principal-ideal division `delta / divisor` under lexicographic monomial order on `vars`.
/// Because any single polynomial `{divisor}` is a Gröbner basis of `<divisor>`, lex-leading-term
/// reduction terminates with remainder `0` whenever `divisor` divides `delta` in `Q[vars]`.
fn exact_div_by_poly_lex(
    delta: &Poly,
    divisor: &Poly,
    vars: &[String],
    limits: PolyLimits,
) -> Option<Poly> {
    if delta.is_zero() {
        return Some(Poly::zero());
    }
    let (lead_m, lead_c) = divisor
        .terms()
        .iter()
        .max_by(|(m1, _), (m2, _)| cmp_monom_lex(m1, m2, vars))?;
    if lead_m.degree() == 0 || lead_c.is_zero() {
        return None;
    }

    let mut rem = delta.clone();
    let mut quot = Poly::zero();
    for _ in 0..512 {
        if rem.is_zero() {
            return Some(quot);
        }
        // Pick the lex-largest monomial of `rem` divisible by `lead_m`.
        let next_hit = rem
            .terms()
            .iter()
            .filter_map(|(m, c)| monom_divides(lead_m, m).map(|qm| (m.clone(), qm, c.clone())))
            .max_by(|(m1, _, _), (m2, _, _)| cmp_monom_lex(m1, m2, vars));
        let (_, q_mon, r_coeff) = next_hit?;
        let q_term = monom_to_poly(&q_mon, r_coeff / lead_c, limits)?;
        let sub_p = q_term.mul(divisor, limits).ok()?;
        quot = quot.add(&q_term, limits).ok()?;
        rem = rem.sub(&sub_p, limits).ok()?;
    }
    if rem.is_zero() { Some(quot) } else { None }
}

/// Homogenize polynomial `p` using `u_poly = (1 / c_val) * s_poly` (homogeneous of degree `d_s`).
/// Returns `(hom_poly, hom_degree)`.
fn homogenize_poly_with_unit(
    p: &Poly,
    u_poly: &Poly,
    d_s: u32,
    limits: PolyLimits,
) -> Option<(Poly, u32)> {
    if p.is_zero() {
        return Some((Poly::zero(), 0));
    }
    let d_max = p.degree();
    let mut out = Poly::zero();
    for (m, coeff) in p.terms() {
        let deg_m = m.degree();
        if !(d_max - deg_m).is_multiple_of(d_s) {
            return None;
        }
        let q = (d_max - deg_m) / d_s;
        let term_p = monom_to_poly(m, coeff.clone(), limits)?;
        let lifted = if q == 0 {
            term_p
        } else {
            let u_pow = u_poly.pow(q, limits).ok()?;
            term_p.mul(&u_pow, limits).ok()?
        };
        out = out.add(&lifted, limits).ok()?;
    }
    if out.is_zero() {
        return None;
    }
    // `out` may have cancelled top-degree terms (e.g. `(a+b+c) - a = b + c` still has degree `d_max`);
    // verify `out` is homogeneous and read its true homogeneous degree!
    let true_deg = out.is_homogeneous()?;
    Some((out, true_deg))
}

fn build_homogenize_plan(
    problem: &Problem,
    opt_expr: Option<&str>,
    limits: PolyLimits,
) -> Option<HomogPlan> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }

    let wanted_poly = match opt_expr {
        Some(s) if !s.trim().is_empty() => {
            if let Ok(rel) = parse_relation(s) {
                let lp = Poly::from_expr(&rel.lhs, limits).ok()?;
                let rp = Poly::from_expr(&rel.rhs, limits).ok()?;
                Some(lp.sub(&rp, limits).ok()?)
            } else {
                let e = parse(s).ok()?;
                Some(Poly::from_expr(&e, limits).ok()?)
            }
        }
        _ => None,
    };

    // Find a matching equality assumption `S(x) = C` (`S` homogeneous of degree `d_s >= 1`, `C > 0`).
    let mut selected: Option<(usize, Poly, Poly, BigRational, u32)> = None;
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq
            || !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
        {
            continue;
        }
        let (Ok(lp), Ok(rp)) = (
            Poly::from_expr(&a.lhs, limits),
            Poly::from_expr(&a.rhs, limits),
        ) else {
            continue;
        };
        let Ok(eq_poly) = lp.sub(&rp, limits) else {
            continue;
        };
        // Separate constant term `c0` from non-constant part `nc`.
        let c0 = eq_poly
            .terms()
            .get(&Monomial::one())
            .cloned()
            .unwrap_or_else(BigRational::zero);
        if c0.is_zero() {
            continue;
        }
        let Ok(nc) = eq_poly.sub(&Poly::constant(c0.clone()), limits) else {
            continue;
        };
        let Some(d_s) = nc.is_homogeneous() else {
            continue;
        };
        if d_s == 0 {
            continue;
        }
        // Normalize sign so `s_poly - c_val` has `c_val > 0`.
        let (s_poly, c_val) = if c0.is_negative() {
            (nc, -c0)
        } else {
            (nc.neg(), c0)
        };
        // Require `s_poly` to have at least one positive coefficient so `S(x) = C > 0` is feasible on `R_+^n`.
        if !s_poly.terms().values().any(Signed::is_positive) {
            continue;
        }
        if let Some(ref wp) = wanted_poly
            && *wp != s_poly
            && *wp != eq_poly
            && *wp != eq_poly.neg()
        {
            continue;
        }
        selected = Some((idx, eq_poly, s_poly, c_val, d_s));
        if d_s == 1 || wanted_poly.is_some() {
            break;
        }
    }
    let (eq_orig_idx, eq_poly, s_poly, c_val, d_s) = selected?;
    let u_poly = s_poly.scale(&c_val.clone().recip());

    // Homogenize additive rational terms of LHS and RHS!
    let mut lhs_raw = Vec::new();
    let mut rhs_raw = Vec::new();
    flatten_add(&problem.goal.lhs, &mut lhs_raw);
    flatten_add(&problem.goal.rhs, &mut rhs_raw);

    let mut denom_pairs: Vec<(Expr, Poly)> = Vec::new();
    let prep_side = |terms: &[Expr],
                     dp_out: &mut Vec<(Expr, Poly)>|
     -> Option<Vec<(Poly, Poly, i32, bool)>> {
        let mut out = Vec::with_capacity(terms.len());
        for t in terms {
            let (n_p, d_p) = Poly::rational_from_expr(t, limits).ok()?;
            if n_p.is_zero() {
                out.push((Poly::zero(), Poly::one(), i32::MIN, true));
                continue;
            }
            let (nh, dn) = homogenize_poly_with_unit(&n_p, &u_poly, d_s, limits)?;
            let (dh, dd) = homogenize_poly_with_unit(&d_p, &u_poly, d_s, limits)?;
            for raw_d in t.denominators() {
                if let Ok(rd_p) = Poly::from_expr(&raw_d, limits)
                    && let Some((rd_h, _)) = homogenize_poly_with_unit(&rd_p, &u_poly, d_s, limits)
                {
                    dp_out.push((raw_d, rd_h));
                }
            }
            out.push((nh, dh, dn as i32 - dd as i32, false));
        }
        Some(out)
    };

    let lhs_h = prep_side(&lhs_raw, &mut denom_pairs)?;
    let rhs_h = prep_side(&rhs_raw, &mut denom_pairs)?;

    let mut max_net = i32::MIN;
    for &(_, _, net, is_z) in lhs_h.iter().chain(rhs_h.iter()) {
        if !is_z && net > max_net {
            max_net = net;
        }
    }
    if max_net == i32::MIN {
        return None;
    }

    let lift_side = |items: Vec<(Poly, Poly, i32, bool)>| -> Option<Expr> {
        let mut exprs = Vec::with_capacity(items.len());
        for (nh, dh, net, is_z) in items {
            if is_z {
                exprs.push(Expr::int(0));
                continue;
            }
            let diff = max_net - net;
            if diff < 0 || !(diff as u32).is_multiple_of(d_s) {
                return None;
            }
            let q = (diff as u32) / d_s;
            let nh_lifted = if q == 0 {
                nh
            } else {
                nh.mul(&u_poly.pow(q, limits).ok()?, limits).ok()?
            };
            let te = if dh == Poly::one() {
                nh_lifted.to_expr()
            } else {
                Expr::mk_div(nh_lifted.to_expr(), dh.to_expr())
            };
            exprs.push(te);
        }
        exprs.into_iter().reduce(Expr::mk_add)
    };

    let new_lhs = lift_side(lhs_h)?;
    let new_rhs = lift_side(rhs_h)?;

    // Keep only homogeneous assumptions (dropping `eq_orig_idx`; fail cleanly if another inhomogeneous assumption exists).
    let mut kept_assums = Vec::new();
    let mut kept_orig_indices = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if idx == eq_orig_idx {
            continue;
        }
        if !a.lhs.denominators().is_empty()
            || !a.rhs.denominators().is_empty()
            || a.lhs.has_radicals()
            || a.rhs.has_radicals()
        {
            return None;
        }
        let lp = Poly::from_expr(&a.lhs, limits).ok()?;
        let rp = Poly::from_expr(&a.rhs, limits).ok()?;
        let diff = lp.sub(&rp, limits).ok()?;
        diff.is_homogeneous()?;
        kept_assums.push(a.clone());
        kept_orig_indices.push(idx);
    }

    let subgoal = Problem {
        variables: problem.variables.clone(),
        assumptions: kept_assums,
        goal: Relation {
            lhs: new_lhs,
            op: problem.goal.op,
            rhs: new_rhs,
        },
    };
    // Skip if `subgoal` did not change anything at all.
    if subgoal == *problem {
        return None;
    }

    Some(HomogPlan {
        subgoal,
        eq_orig_idx,
        eq_poly,
        s_poly,
        c_val,
        kept_orig_indices,
        denom_pairs,
    })
}

fn compose_homogenize_plan_cert(
    problem: &Problem,
    plan: &HomogPlan,
    child_cert: &ProofCert,
    extra_orig: &[usize],
    limits: PolyLimits,
) -> Option<ProofCert> {
    if !child_cert.radical_lifts.is_empty() {
        return None;
    }
    if let Some(cs) = &child_cert.case_split {
        let new_orig_idx = problem.assumptions.len();
        let mut next_extra = extra_orig.to_vec();
        next_extra.push(new_orig_idx);

        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nb =
            compose_homogenize_plan_cert(&nn_prob, plan, &cs.nonneg_branch, &next_extra, limits)?;

        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let pb =
            compose_homogenize_plan_cert(&np_prob, plan, &cs.nonpos_branch, &next_extra, limits)?;

        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(nb),
                nonpos_branch: Box::new(pb),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    // Support flat child certs (or child certs whose `Homogenization` matches `s_poly = 1` when `c_val == 1`).
    let homog_scale_eq_ok = match &child_cert.homogenization {
        None => true,
        Some(h) => {
            plan.c_val.is_one()
                && Poly::from_expr(&h.scale_sum, limits)
                    .ok()
                    .is_some_and(|hp| hp == plan.s_poly)
        }
    };
    if !homog_scale_eq_ok {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let eq_step = builder.push_step(L0Rule::Assume(plan.eq_orig_idx));

    // Prove positivity of original denominators `orig_d` via `hom_d > 0` modulo `eq_poly = 0`!
    for (orig_d_expr, hom_d_poly) in &plan.denom_pairs {
        if builder.guard_all_denominators(&Expr::mk_div(Expr::int(1), orig_d_expr.clone())) {
            continue;
        }
        let orig_d_poly = Poly::from_expr(orig_d_expr, limits).ok()?;
        let hom_d_pos = builder.prove_pos(&hom_d_poly.to_expr())?;
        let diff_d = orig_d_poly.sub(hom_d_poly, limits).ok()?;
        let q_d = exact_div_by_poly_lex(&diff_d, &plan.eq_poly, &problem.variables, limits)?;
        let ideal = if q_d.is_zero() {
            vec![]
        } else {
            vec![(q_d.to_expr(), eq_step)]
        };
        let orig_pos = builder.push_step(L0Rule::PolyIdentity {
            target: orig_d_poly.to_expr(),
            base: Some(hom_d_pos),
            ideal_terms: ideal,
        });
        builder.pos_steps.insert(orig_d_poly.clone(), orig_pos);
        builder.nonneg_steps.insert(orig_d_poly.clone(), orig_pos);
        builder.nz_steps.insert(orig_d_poly, orig_pos);
        builder.denom_guards.push((orig_d_expr.clone(), orig_pos));
    }

    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }

    // Splice `child_cert.steps`, remapping `Assume(j)` and `HomogUnit`!
    let base_kept = plan.kept_orig_indices.len();
    let mut remap = Vec::with_capacity(child_cert.steps.len());
    for rule in &child_cert.steps {
        let nid = match rule {
            L0Rule::Assume(j) => {
                let orig_idx = if *j < base_kept {
                    plan.kept_orig_indices[*j]
                } else {
                    *extra_orig.get(*j - base_kept)?
                };
                builder.push_step(L0Rule::Assume(orig_idx))
            }
            L0Rule::HomogUnit => {
                let target_hu = plan.s_poly.sub(&Poly::one(), limits).ok()?;
                let q_hu =
                    exact_div_by_poly_lex(&target_hu, &plan.eq_poly, &problem.variables, limits)?;
                builder.push_step(L0Rule::PolyIdentity {
                    target: target_hu.to_expr(),
                    base: None,
                    ideal_terms: vec![(q_hu.to_expr(), eq_step)],
                })
            }
            L0Rule::ConstPos(c) => builder.push_step(L0Rule::ConstPos(c.clone())),
            L0Rule::ConstZero => builder.push_step(L0Rule::ConstZero),
            L0Rule::SquareNonNeg(e) => builder.push_step(L0Rule::SquareNonNeg(e.clone())),
            L0Rule::AddNonNeg(a, b) => builder.push_step(L0Rule::AddNonNeg(remap[*a], remap[*b])),
            L0Rule::MulNonNeg(a, b) => builder.push_step(L0Rule::MulNonNeg(remap[*a], remap[*b])),
            L0Rule::MulPos(a, b) => builder.push_step(L0Rule::MulPos(remap[*a], remap[*b])),
            L0Rule::WeakenGtToGe(a) => builder.push_step(L0Rule::WeakenGtToGe(remap[*a])),
            L0Rule::PolyIdentity {
                target,
                base,
                ideal_terms,
            } => builder.push_step(L0Rule::PolyIdentity {
                target: target.clone(),
                base: base.map(|b| remap[b]),
                ideal_terms: ideal_terms
                    .iter()
                    .map(|(h, id)| (h.clone(), remap[*id]))
                    .collect(),
            }),
            L0Rule::InvertPos(a) => builder.push_step(L0Rule::InvertPos(remap[*a])),
            L0Rule::InvertNeg(a) => builder.push_step(L0Rule::InvertNeg(remap[*a])),
            L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient,
            } => builder.push_step(L0Rule::DivPosFactor {
                product_step: remap[*product_step],
                pos_factor_step: remap[*pos_factor_step],
                quotient: quotient.clone(),
            }),
            L0Rule::NonNegSquareDiff {
                lhs_nonneg,
                rhs_nonneg,
                sq_diff,
            } => builder.push_step(L0Rule::NonNegSquareDiff {
                lhs_nonneg: remap[*lhs_nonneg],
                rhs_nonneg: remap[*rhs_nonneg],
                sq_diff: remap[*sq_diff],
            }),
            L0Rule::RadicalNonNeg(_) | L0Rule::RadicalEq(_) => return None,
        };
        remap.push(nid);
    }
    let hom_concl = remap[child_cert.conclusion];

    // Relate `plan.subgoal`'s cleared polynomial `hom_target` to `problem`'s `orig_target` modulo `eq_poly`!
    let (hnl, hdl) = Poly::rational_from_expr(&plan.subgoal.goal.lhs, limits).ok()?;
    let (hnr, hdr) = Poly::rational_from_expr(&plan.subgoal.goal.rhs, limits).ok()?;
    let h_raw = hnl
        .mul(&hdr, limits)
        .ok()?
        .sub(&hnr.mul(&hdl, limits).ok()?, limits)
        .ok()?;
    let hom_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => h_raw,
        RelOp::Le | RelOp::Lt => h_raw.neg(),
        _ => return None,
    };
    let d_hom = hdl.mul(&hdr, limits).ok()?;

    let (onl, odl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (onr, odr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let o_raw = onl
        .mul(&odr, limits)
        .ok()?
        .sub(&onr.mul(&odl, limits).ok()?, limits)
        .ok()?;
    let orig_target = match problem.goal.op {
        RelOp::Ge | RelOp::Gt => o_raw,
        RelOp::Le | RelOp::Lt => o_raw.neg(),
        _ => return None,
    };
    let d_orig = odl.mul(&odr, limits).ok()?;

    // Fast path: `orig_target - hom_target` is directly divisible by `eq_poly` (e.g. `d_hom == d_orig == 1`, or `1-a` vs `b+c`).
    let direct_diff = orig_target.sub(&hom_target, limits).ok()?;
    let concl = if let Some(q_direct) =
        exact_div_by_poly_lex(&direct_diff, &plan.eq_poly, &problem.variables, limits)
    {
        let ideal = if q_direct.is_zero() {
            vec![]
        } else {
            vec![(q_direct.to_expr(), eq_step)]
        };
        builder.push_step(L0Rule::PolyIdentity {
            target: orig_target.to_expr(),
            base: Some(hom_concl),
            ideal_terms: ideal,
        })
    } else {
        // Cross-cleared path: `d_hom * orig_target - d_orig * hom_target == Q * eq_poly`!
        let d_orig_pos = builder.prove_pos(&d_orig.to_expr())?;
        let d_hom_pos = builder.prove_pos(&d_hom.to_expr())?;
        let scaled_hom = if matches!(problem.goal.op, RelOp::Gt | RelOp::Lt) {
            builder.push_step(L0Rule::MulPos(d_orig_pos, hom_concl))
        } else {
            builder.push_step(L0Rule::MulNonNeg(d_orig_pos, hom_concl))
        };
        let wanted_prod = d_hom.mul(&orig_target, limits).ok()?;
        let have_prod = d_orig.mul(&hom_target, limits).ok()?;
        let cross_diff = wanted_prod.sub(&have_prod, limits).ok()?;
        let q_cross =
            exact_div_by_poly_lex(&cross_diff, &plan.eq_poly, &problem.variables, limits)?;
        let ideal = if q_cross.is_zero() {
            vec![]
        } else {
            vec![(q_cross.to_expr(), eq_step)]
        };
        let prod_step = builder.push_step(L0Rule::PolyIdentity {
            target: wanted_prod.to_expr(),
            base: Some(scaled_hom),
            ideal_terms: ideal,
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: prod_step,
            pos_factor_step: d_hom_pos,
            quotient: orig_target.to_expr(),
        })
    };

    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

// ---------------------------------------------------------------------------
// Cyclic Termwise Bounding (`SumBound { kind: "term_bound", bound: Some(...) }`)
// ---------------------------------------------------------------------------

/// Build cyclic term bounds `[B_0, ..., B_{n-1}]` from template `bound_str` by cyclically
/// permuting `problem.variables` (`v_j -> v_{(j + shift) % n}`).
fn build_cyclic_term_bounds(
    problem: &Problem,
    bound_str: &str,
) -> Result<(Expr, Vec<Expr>, bool), String> {
    let b0 = parse(bound_str).map_err(|e| format!("term_bound `{bound_str}`: {e}"))?;
    if b0.has_transcendental() {
        return Err("term_bound contains transcendental function".to_string());
    }
    let n = problem.variables.len();
    if !(2..=6).contains(&n) {
        return Err("term_bound requires 2..=6 variables".to_string());
    }
    let sum_on_lhs = match problem.goal.op {
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt => {
            let mut t = Vec::new();
            flatten_add(&problem.goal.lhs, &mut t);
            t.len() == n
        }
        _ => return Err("term_bound requires inequality goal".to_string()),
    };
    let sum_side = if sum_on_lhs {
        &problem.goal.lhs
    } else {
        &problem.goal.rhs
    };
    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    if terms.len() != n {
        return Err(format!(
            "term_bound requires sum side to have {n} additive terms (got {})",
            terms.len()
        ));
    }

    let mut bounds = Vec::with_capacity(n);
    for shift in 0..n {
        let mut cyc = BTreeMap::new();
        for (j, vj) in problem.variables.iter().enumerate() {
            cyc.insert(
                vj.clone(),
                Expr::Var(problem.variables[(j + shift) % n].clone()),
            );
        }
        bounds.push(subst_expr(&b0, &cyc));
    }
    let sum_b = bounds
        .clone()
        .into_iter()
        .reduce(Expr::mk_add)
        .ok_or_else(|| "empty cyclic bounds".to_string())?;
    Ok((sum_b, bounds, sum_on_lhs))
}

/// Prove `sum_i T_i op sum_i B_i` by proving each single-term `T_i op B_i` via pure-L0 leaf solver
/// and summing the `n` single-term certificates in pure L0.
fn prove_cyclic_terms_bridge_cert(
    problem: &Problem,
    bound_str: &str,
    minimal_leaf: bool,
    limits: PolyLimits,
) -> Result<(Problem, ProofCert), String> {
    let (sum_b, bounds, sum_on_lhs) = build_cyclic_term_bounds(problem, bound_str)?;
    let (sum_side, other_side) = if sum_on_lhs {
        (&problem.goal.lhs, &problem.goal.rhs)
    } else {
        (&problem.goal.rhs, &problem.goal.lhs)
    };
    // Determine direction: are we proving `sum_side >= sum_b` (`is_lower = true`) or `sum_side <= sum_b` (`is_lower = false`)?
    let is_lower = match (problem.goal.op, sum_on_lhs) {
        (RelOp::Ge | RelOp::Gt, true) | (RelOp::Le | RelOp::Lt, false) => true,
        (RelOp::Le | RelOp::Lt, true) | (RelOp::Ge | RelOp::Gt, false) => false,
        _ => return Err("term_bound requires inequality goal".to_string()),
    };

    let mut terms = Vec::new();
    flatten_add(sum_side, &mut terms);
    let n = terms.len();

    let fast_cfg = if minimal_leaf {
        ProverConfig {
            max_counterexample_samples: 0,
            max_multiplier_degree: 1,
            max_sos_degree: 4,
            max_sos_vars: 4,
            max_multistep_depth: 0,
            ..Default::default()
        }
    } else {
        ProverConfig {
            max_counterexample_samples: 0,
            max_multiplier_degree: 1,
            max_sos_degree: 6,
            max_sos_vars: 6,
            max_multistep_depth: 0,
            ..Default::default()
        }
    };

    // Prove each single-term `T_i >= B_i` (if `is_lower`) or `B_i >= T_i` (if `!is_lower`)!
    let mut term_certs: Vec<ProofCert> = Vec::with_capacity(n);
    for i in 0..n {
        let term_goal = if is_lower {
            Relation {
                lhs: terms[i].clone(),
                op: RelOp::Ge,
                rhs: bounds[i].clone(),
            }
        } else {
            Relation {
                lhs: bounds[i].clone(),
                op: RelOp::Ge,
                rhs: terms[i].clone(),
            }
        };
        let term_prob = Problem {
            variables: problem.variables.clone(),
            assumptions: problem.assumptions.clone(),
            goal: term_goal,
        };
        if let Some(_ce) = find_counterexample(&term_prob, 128) {
            return Err(format!("term {i} bound `{}` is false", term_prob.goal));
        }
        let cert_opt = crate::sos::prove_inequality_sos_no_homog(
            &term_prob,
            1,
            fast_cfg.max_sos_degree,
            fast_cfg.max_sos_vars,
            limits,
        )
        .or_else(|| {
            let out = if minimal_leaf {
                crate::MinimalLeafStrategy.solve(&term_prob, &fast_cfg)
            } else {
                BaselineStrategy.solve(&term_prob, &fast_cfg)
            };
            match out {
                SolveOutcome::Proved(c) => Some(c),
                _ => None,
            }
        });
        let Some(tc) = cert_opt else {
            return Err(format!(
                "term {i} bound `{}` not proved by leaf",
                term_prob.goal
            ));
        };
        if tc.case_split.is_some() || tc.homogenization.is_some() {
            return Err("term_bound requires flat non-homogenized single-term cert".to_string());
        }
        term_certs.push(tc);
    }

    // Sum all `n` single-term certificates in pure L0 (`(T_0 - B_0) + ... + (T_{n-1} - B_{n-1}) >= 0`),
    // clearing each term's rational expression by multiplying by the other terms' positive denominators!
    let sum_bridge_goal = if sum_on_lhs {
        Relation {
            lhs: sum_side.clone(),
            op: if matches!(problem.goal.op, RelOp::Ge | RelOp::Gt) {
                RelOp::Ge
            } else {
                RelOp::Le
            },
            rhs: sum_b.clone(),
        }
    } else {
        Relation {
            lhs: sum_b.clone(),
            op: if matches!(problem.goal.op, RelOp::Ge | RelOp::Gt) {
                RelOp::Ge
            } else {
                RelOp::Le
            },
            rhs: sum_side.clone(),
        }
    };
    let bridge_first_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: sum_bridge_goal,
    };

    let sum_terms_cert = combine_additive_term_certs(
        &bridge_first_prob,
        &terms,
        &bounds,
        is_lower,
        &term_certs,
        limits,
    )?;

    let residual_goal = if sum_on_lhs {
        Relation {
            lhs: sum_b,
            op: problem.goal.op,
            rhs: other_side.clone(),
        }
    } else {
        Relation {
            lhs: other_side.clone(),
            op: problem.goal.op,
            rhs: sum_b,
        }
    };
    let residual_prob = Problem {
        variables: problem.variables.clone(),
        assumptions: problem.assumptions.clone(),
        goal: residual_goal,
    };
    Ok((residual_prob, sum_terms_cert))
}

fn combine_additive_term_certs(
    bridge_prob: &Problem,
    terms: &[Expr],
    bounds: &[Expr],
    is_lower: bool,
    term_certs: &[ProofCert],
    limits: PolyLimits,
) -> Result<ProofCert, String> {
    let n = terms.len();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(bridge_prob);
    if !builder.guard_all_denominators(&bridge_prob.goal.lhs)
        || !builder.guard_all_denominators(&bridge_prob.goal.rhs)
    {
        return Err("term_bound failed to guard denominators".to_string());
    }

    // Splice each `term_certs[i]` (proving `nt_i * db_i - nb_i * dt_i >= 0` or reversed) and
    // record its cleared denominator `dt_i * db_i > 0`!
    let mut concl_steps = Vec::with_capacity(n);
    let mut den_pos_steps = Vec::with_capacity(n);
    for i in 0..n {
        let tc = &term_certs[i];
        let step_off = builder.steps.len();
        let rad_off = builder.radical_lifts.len();
        let mut rad_rename = BTreeMap::new();
        for (ridx, rl) in tc.radical_lifts.iter().enumerate() {
            let new_name = format!("__tb{i}_{ridx}_{}", rl.var);
            rad_rename.insert(rl.var.clone(), Expr::var(&new_name));
            builder.radical_lifts.push(RadicalLift {
                var: new_name,
                radicand: subst_expr(&rl.radicand, &rad_rename),
                nonneg_step: rl.nonneg_step + step_off,
                degree: rl.degree,
            });
        }
        for (de, gs) in &tc.denom_guards {
            let re = if rad_rename.is_empty() {
                de.clone()
            } else {
                subst_expr(de, &rad_rename)
            };
            builder.denom_guards.push((re, gs + step_off));
        }
        for s in &tc.steps {
            let rs = if rad_rename.is_empty() {
                s.clone()
            } else {
                subst_rule(s, &rad_rename)
            };
            builder.push_step(shift_with_roots(&rs, step_off, rad_off));
        }
        concl_steps.push(tc.conclusion + step_off);

        let (_, dt_i) = Poly::rational_from_expr(&terms[i], limits)
            .map_err(|e| format!("term {i} rational: {e}"))?;
        let (_, db_i) = Poly::rational_from_expr(&bounds[i], limits)
            .map_err(|e| format!("bound {i} rational: {e}"))?;
        let prod_di = dt_i
            .mul(&db_i, limits)
            .map_err(|e| format!("denom mul: {e}"))?;
        let di_pos = if prod_di == Poly::one() {
            builder.push_step(L0Rule::ConstPos(BigRational::one()))
        } else {
            builder
                .prove_pos(&prod_di.to_expr())
                .ok_or_else(|| format!("cannot prove term {i} denominator positive"))?
        };
        den_pos_steps.push((prod_di, di_pos));
    }

    // Scale each `concl_steps[i]` by `prod_{j != i} (dt_j * db_j) > 0` and sum!
    let mut total_step: Option<usize> = None;
    for (i, &cs_i) in concl_steps.iter().enumerate() {
        let mut s = cs_i;
        for (j, (dj, dj_pos)) in den_pos_steps.iter().enumerate() {
            if j != i && *dj != Poly::one() {
                s = builder.push_step(L0Rule::MulNonNeg(s, *dj_pos));
            }
        }
        total_step = Some(match total_step {
            None => s,
            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, s)),
        });
    }
    let total_s = total_step.ok_or_else(|| "empty terms".to_string())?;

    // Match `bridge_prob`'s cleared goal polynomial (cancelling any duplicate denominator factor if `dl * dr` collapsed)!
    let (bnl, bdl) = Poly::rational_from_expr(&bridge_prob.goal.lhs, limits)
        .map_err(|e| format!("bridge lhs: {e}"))?;
    let (bnr, bdr) = Poly::rational_from_expr(&bridge_prob.goal.rhs, limits)
        .map_err(|e| format!("bridge rhs: {e}"))?;
    let raw_b = bnl
        .mul(&bdr, limits)
        .and_then(|x| bnr.mul(&bdl, limits).and_then(|y| x.sub(&y, limits)))
        .map_err(|e| format!("bridge diff: {e}"))?;
    let bridge_target = match bridge_prob.goal.op {
        RelOp::Ge | RelOp::Gt => raw_b,
        RelOp::Le | RelOp::Lt => raw_b.neg(),
        _ => return Err("invalid bridge op".to_string()),
    };
    let _ = is_lower;

    let mut full_den = Poly::one();
    for (di, _) in &den_pos_steps {
        full_den = full_den.mul(di, limits).map_err(|e| e.to_string())?;
    }
    let collapsed_den = bdl.mul(&bdr, limits).map_err(|e| e.to_string())?;

    let concl = if full_den == collapsed_den {
        builder.push_step(L0Rule::PolyIdentity {
            target: bridge_target.to_expr(),
            base: Some(total_s),
            ideal_terms: vec![],
        })
    } else {
        // `total_s` proves `(full_den / collapsed_den) * bridge_target >= 0`!
        let extra_factor =
            exact_div_by_poly_lex(&full_den, &collapsed_den, &bridge_prob.variables, limits)
                .ok_or_else(|| "term_bound denominator factor mismatch".to_string())?;
        let extra_pos = builder
            .prove_pos(&extra_factor.to_expr())
            .ok_or_else(|| "term_bound extra denom factor positivity failed".to_string())?;
        let prod_target = extra_factor
            .mul(&bridge_target, limits)
            .map_err(|e| e.to_string())?;
        let pid = builder.push_step(L0Rule::PolyIdentity {
            target: prod_target.to_expr(),
            base: Some(total_s),
            ideal_terms: vec![],
        });
        builder.push_step(L0Rule::DivPosFactor {
            product_step: pid,
            pos_factor_step: extra_pos,
            quotient: bridge_target.to_expr(),
        })
    };

    let cert = builder.finish(concl);
    verify_proof(bridge_prob, &cert, limits)
        .map_err(|e| format!("term_bound bridge L0 verify failed: {e}"))?;
    Ok(cert)
}

// ---------------------------------------------------------------------------
// Ravi & Buffalo Subgoal Builders (with Clean Normalized Sign Assumptions)
// ---------------------------------------------------------------------------

enum RaviAssumpMap {
    Direct(usize),
    Halved(usize, bool), // (orig_idx, is_strict): `rx > 0` from `(b + c - a) > 0` via `* (1/2)`
}

fn build_ravi_subgoal(
    problem: &Problem,
    limits: PolyLimits,
) -> Result<(Problem, Vec<RaviAssumpMap>), String> {
    if problem.variables.len() != 3 {
        return Err("ravi substitution requires exactly 3 variables".to_string());
    }
    let (va, vb, vc) = (
        &problem.variables[0],
        &problem.variables[1],
        &problem.variables[2],
    );
    let new_vars = vec!["rx".to_string(), "ry".to_string(), "rz".to_string()];
    let mut fwd = BTreeMap::new();
    fwd.insert(va.clone(), Expr::mk_add(Expr::var("ry"), Expr::var("rz")));
    fwd.insert(vb.clone(), Expr::mk_add(Expr::var("rz"), Expr::var("rx")));
    fwd.insert(vc.clone(), Expr::mk_add(Expr::var("rx"), Expr::var("ry")));

    let two = BigRational::from_integer(2.into());
    let mut new_assums = Vec::with_capacity(problem.assumptions.len());
    let mut maps = Vec::with_capacity(problem.assumptions.len());
    for (orig_i, r) in problem.assumptions.iter().enumerate() {
        let sr = subst_rel(r, &fwd);
        // Normalize `2*rx > 0` / `2*ry > 0` / `2*rz > 0` (from `b + c > a`, etc.) to clean `rx > 0`!
        let mut normalized = None;
        if sr.lhs.denominators().is_empty()
            && sr.rhs.denominators().is_empty()
            && !sr.lhs.has_radicals()
            && !sr.rhs.has_radicals()
            && matches!(sr.op, RelOp::Gt | RelOp::Ge | RelOp::Lt | RelOp::Le)
            && let (Ok(lp), Ok(rp)) = (
                Poly::from_expr(&sr.lhs, limits),
                Poly::from_expr(&sr.rhs, limits),
            )
            && let Ok(raw_diff) = lp.sub(&rp, limits)
        {
            let (diff, is_strict) = match sr.op {
                RelOp::Gt => (raw_diff, true),
                RelOp::Ge => (raw_diff, false),
                RelOp::Lt => (raw_diff.neg(), true),
                RelOp::Le => (raw_diff.neg(), false),
                _ => unreachable!(),
            };
            for rv in &new_vars {
                if diff == Poly::var(rv).scale(&two) {
                    normalized = Some((
                        Relation {
                            lhs: Expr::var(rv),
                            op: if is_strict { RelOp::Gt } else { RelOp::Ge },
                            rhs: Expr::int(0),
                        },
                        RaviAssumpMap::Halved(orig_i, is_strict),
                    ));
                    break;
                }
            }
        }
        if let Some((clean_rel, m)) = normalized {
            new_assums.push(clean_rel);
            maps.push(m);
        } else {
            new_assums.push(sr);
            maps.push(RaviAssumpMap::Direct(orig_i));
        }
    }

    Ok((
        Problem {
            variables: new_vars,
            assumptions: new_assums,
            goal: subst_rel(&problem.goal, &fwd),
        },
        maps,
    ))
}

/// Pure-L0 Ravi substitution tactic for `BaselineStrategy`.
/// Triggers only on 3-variable problems with at least two triangle inequalities
/// (`a+b > c` or `>=`), converts the child certificate back onto original variables
/// via `replay_ravi_cert`, and independently verifies against `problem`.
pub(crate) fn prove_via_ravi_subst(
    problem: &Problem,
    strategy: &dyn Strategy,
    config: &ProverConfig,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.variables.len() != 3 || problem.variables == ["rx", "ry", "rz"] {
        return None;
    }
    let (child, maps) = build_ravi_subgoal(problem, limits).ok()?;
    let halved = maps
        .iter()
        .filter(|m| matches!(m, RaviAssumpMap::Halved(..)))
        .count();
    if halved < 2 {
        return None;
    }
    let SolveOutcome::Proved(child_cert) = strategy.solve(&child, config) else {
        return None;
    };
    let (va, vb, vc) = (
        &problem.variables[0],
        &problem.variables[1],
        &problem.variables[2],
    );
    let two = Expr::int(2);
    let mut inv = BTreeMap::new();
    inv.insert(
        "rx".to_string(),
        Expr::mk_div(
            Expr::mk_sub(Expr::mk_add(Expr::var(vb), Expr::var(vc)), Expr::var(va)),
            two.clone(),
        ),
    );
    inv.insert(
        "ry".to_string(),
        Expr::mk_div(
            Expr::mk_sub(Expr::mk_add(Expr::var(vc), Expr::var(va)), Expr::var(vb)),
            two.clone(),
        ),
    );
    inv.insert(
        "rz".to_string(),
        Expr::mk_div(
            Expr::mk_sub(Expr::mk_add(Expr::var(va), Expr::var(vb)), Expr::var(vc)),
            two,
        ),
    );
    let cert = replay_ravi_cert(problem, &child_cert, &inv, &maps);
    problem.check_proof(&cert, limits).ok()?;
    Some(cert)
}

fn replay_ravi_cert(
    problem: &Problem,
    child: &ProofCert,
    inv: &BTreeMap<String, Expr>,
    maps: &[RaviAssumpMap],
) -> ProofCert {
    if let Some(cs) = &child.case_split {
        let mut nn_maps = maps.to_vec();
        let next_orig = problem.assumptions.len()
            + maps
                .iter()
                .filter(
                    |m| matches!(m, RaviAssumpMap::Direct(i) if *i >= problem.assumptions.len()),
                )
                .count();
        nn_maps.push(RaviAssumpMap::Direct(next_orig));
        return ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: subst_expr(&cs.split_expr, inv),
                nonneg_branch: Box::new(replay_ravi_cert(
                    problem,
                    &cs.nonneg_branch,
                    inv,
                    &nn_maps,
                )),
                nonpos_branch: Box::new(replay_ravi_cert(
                    problem,
                    &cs.nonpos_branch,
                    inv,
                    &nn_maps,
                )),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
    }

    let half = BigRational::new(1.into(), 2.into());
    let mut steps: Vec<L0Rule> = Vec::with_capacity(child.steps.len() + 4);
    let mut remap: Vec<usize> = Vec::with_capacity(child.steps.len());

    for s in &child.steps {
        let new_idx = match s {
            L0Rule::Assume(j) => match maps.get(*j).copied() {
                Some(RaviAssumpMap::Halved(orig_i, is_strict)) => {
                    let s_orig = steps.len();
                    steps.push(L0Rule::Assume(orig_i));
                    let s_half = steps.len();
                    steps.push(L0Rule::ConstPos(half.clone()));
                    let s_prod = steps.len();
                    if is_strict {
                        steps.push(L0Rule::MulPos(s_half, s_orig));
                    } else {
                        steps.push(L0Rule::MulNonNeg(s_half, s_orig));
                    }
                    s_prod
                }
                Some(RaviAssumpMap::Direct(orig_i)) => {
                    let idx = steps.len();
                    steps.push(L0Rule::Assume(orig_i));
                    idx
                }
                None => {
                    let idx = steps.len();
                    steps.push(L0Rule::Assume(*j));
                    idx
                }
            },
            other => {
                let sub_s = subst_rule(other, inv);
                let mapped_s = remap_rule(&sub_s, &remap);
                let idx = steps.len();
                steps.push(mapped_s);
                idx
            }
        };
        remap.push(new_idx);
    }

    ProofCert {
        radical_lifts: child
            .radical_lifts
            .iter()
            .map(|rl| RadicalLift {
                var: rl.var.clone(),
                radicand: subst_expr(&rl.radicand, inv),
                nonneg_step: remap[rl.nonneg_step],
                degree: rl.degree,
            })
            .collect(),
        homogenization: child
            .homogenization
            .as_ref()
            .map(|h| verify::Homogenization {
                scale_sum: subst_expr(&h.scale_sum, inv),
                pos_sum_step: h.pos_sum_step.map(|ps| remap[ps]),
                check_origin: h.check_origin,
            }),
        case_split: None,
        steps,
        denom_guards: child
            .denom_guards
            .iter()
            .map(|(e, gs)| (subst_expr(e, inv), remap[*gs]))
            .collect(),
        conclusion: remap[child.conclusion],
    }
}

impl Clone for RaviAssumpMap {
    fn clone(&self) -> Self {
        *self
    }
}
impl Copy for RaviAssumpMap {}

// ---------------------------------------------------------------------------
// Subgoal Generation & Bottom-Up Pure-L0 Certificate Composition
// ---------------------------------------------------------------------------

/// Generate subgoals for a `StepAction` on `problem`.
pub fn generate_subgoals(problem: &Problem, action: &StepAction) -> Result<Vec<Problem>, String> {
    let limits = PolyLimits::default();
    match action {
        StepAction::InsertBridge { expr } => {
            let bridge = parse(expr).map_err(|e| format!("bridge `{expr}`: {e}"))?;
            if bridge.has_transcendental() {
                return Err("bridge expression contains transcendental function".to_string());
            }
            let (g1, g2) = match problem.goal.op {
                RelOp::Ge => (
                    Relation {
                        lhs: problem.goal.lhs.clone(),
                        op: RelOp::Ge,
                        rhs: bridge.clone(),
                    },
                    Relation {
                        lhs: bridge,
                        op: RelOp::Ge,
                        rhs: problem.goal.rhs.clone(),
                    },
                ),
                RelOp::Gt => (
                    Relation {
                        lhs: problem.goal.lhs.clone(),
                        op: RelOp::Gt,
                        rhs: bridge.clone(),
                    },
                    Relation {
                        lhs: bridge,
                        op: RelOp::Ge,
                        rhs: problem.goal.rhs.clone(),
                    },
                ),
                RelOp::Le => (
                    Relation {
                        lhs: problem.goal.lhs.clone(),
                        op: RelOp::Le,
                        rhs: bridge.clone(),
                    },
                    Relation {
                        lhs: bridge,
                        op: RelOp::Le,
                        rhs: problem.goal.rhs.clone(),
                    },
                ),
                RelOp::Lt => (
                    Relation {
                        lhs: problem.goal.lhs.clone(),
                        op: RelOp::Lt,
                        rhs: bridge.clone(),
                    },
                    Relation {
                        lhs: bridge,
                        op: RelOp::Le,
                        rhs: problem.goal.rhs.clone(),
                    },
                ),
                RelOp::Eq => (
                    Relation {
                        lhs: problem.goal.lhs.clone(),
                        op: RelOp::Eq,
                        rhs: bridge.clone(),
                    },
                    Relation {
                        lhs: bridge,
                        op: RelOp::Eq,
                        rhs: problem.goal.rhs.clone(),
                    },
                ),
                RelOp::Ne => {
                    return Err("InsertBridge does not support `!=` goals".to_string());
                }
            };
            Ok(vec![
                Problem {
                    variables: problem.variables.clone(),
                    assumptions: problem.assumptions.clone(),
                    goal: g1,
                },
                Problem {
                    variables: problem.variables.clone(),
                    assumptions: problem.assumptions.clone(),
                    goal: g2,
                },
            ])
        }
        StepAction::AddLemma { lemma } => {
            let lem = parse_relation(lemma).map_err(|e| format!("lemma `{lemma}`: {e}"))?;
            if lem.lhs.has_transcendental() || lem.rhs.has_transcendental() {
                return Err("lemma contains transcendental function".to_string());
            }
            let p1 = Problem {
                variables: problem.variables.clone(),
                assumptions: problem.assumptions.clone(),
                goal: lem.clone(),
            };
            let mut assums2 = problem.assumptions.clone();
            assums2.push(lem);
            let p2 = Problem {
                variables: problem.variables.clone(),
                assumptions: assums2,
                goal: problem.goal.clone(),
            };
            Ok(vec![p1, p2])
        }
        StepAction::CaseSplit { expr } => {
            let split_expr = parse(expr).map_err(|e| format!("split `{expr}`: {e}"))?;
            if split_expr.has_transcendental() {
                return Err("split expression contains transcendental function".to_string());
            }
            let (p1, p2) = crate::casesplit::make_split_branches(problem, &split_expr);
            Ok(vec![p1, p2])
        }
        StepAction::Substitute {
            kind,
            order,
            scales,
        } => match kind.as_str() {
            "ravi" => {
                let (sub, _) = build_ravi_subgoal(problem, limits)?;
                Ok(vec![sub])
            }
            "rescale" => {
                let scale_map = scales
                    .as_ref()
                    .ok_or_else(|| "rescale requires `scales` map".to_string())?;
                let mut fwd = BTreeMap::new();
                for v in &problem.variables {
                    if let Some(s_str) = scale_map.get(v) {
                        let s_expr = parse(s_str).map_err(|e| format!("scale `{s_str}`: {e}"))?;
                        match s_expr.eval_rational(&BTreeMap::new()) {
                            Ok(c) if c > BigRational::zero() => {
                                fwd.insert(v.clone(), Expr::mk_mul(Expr::Num(c), Expr::var(v)));
                            }
                            _ => {
                                return Err(format!(
                                    "rescale factor `{s_str}` must be a positive rational constant"
                                ));
                            }
                        }
                    }
                }
                if fwd.is_empty() {
                    return Err("rescale matched no problem variables".to_string());
                }
                Ok(vec![Problem {
                    variables: problem.variables.clone(),
                    assumptions: problem
                        .assumptions
                        .iter()
                        .map(|r| subst_rel(r, &fwd))
                        .collect(),
                    goal: subst_rel(&problem.goal, &fwd),
                }])
            }
            "buffalo" => {
                let ord = order.clone().unwrap_or_else(|| problem.variables.clone());
                if ord.len() != problem.variables.len() || ord.len() < 2 {
                    return Err("buffalo requires an ordering of all problem variables".to_string());
                }
                let k = ord.len();
                let mut new_vars = Vec::with_capacity(k);
                let mut fwd = BTreeMap::new();
                let mut running = Expr::var("b0");
                new_vars.push("b0".to_string());
                fwd.insert(ord[k - 1].clone(), running.clone());
                for i in 1..k {
                    let bv = format!("b{i}");
                    new_vars.push(bv.clone());
                    running = Expr::mk_add(running, Expr::var(&bv));
                    fwd.insert(ord[k - 1 - i].clone(), running.clone());
                }
                // Simplify `b0 + b1 >= b0` to `b1 >= 0` while keeping exact `canonical_diff` equivalence under `inv`!
                let new_assums: Vec<Relation> = problem
                    .assumptions
                    .iter()
                    .map(|r| {
                        let sr = subst_rel(r, &fwd);
                        if sr.lhs.denominators().is_empty()
                            && sr.rhs.denominators().is_empty()
                            && !sr.lhs.has_radicals()
                            && !sr.rhs.has_radicals()
                            && matches!(sr.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt)
                            && let (Ok(lp), Ok(rp)) = (
                                Poly::from_expr(&sr.lhs, limits),
                                Poly::from_expr(&sr.rhs, limits),
                            )
                            && let Ok(diff) = lp.sub(&rp, limits)
                        {
                            let (norm_p, norm_op) = match sr.op {
                                RelOp::Ge => (diff, RelOp::Ge),
                                RelOp::Gt => (diff, RelOp::Gt),
                                RelOp::Le => (diff.neg(), RelOp::Ge),
                                RelOp::Lt => (diff.neg(), RelOp::Gt),
                                _ => unreachable!(),
                            };
                            if norm_p.num_terms() == 1
                                && norm_p
                                    .terms()
                                    .iter()
                                    .next()
                                    .is_some_and(|(m, c)| m.degree() == 1 && c.is_one())
                            {
                                return Relation {
                                    lhs: norm_p.to_expr(),
                                    op: norm_op,
                                    rhs: Expr::int(0),
                                };
                            }
                        }
                        sr
                    })
                    .collect();
                Ok(vec![Problem {
                    variables: new_vars,
                    assumptions: new_assums,
                    goal: subst_rel(&problem.goal, &fwd),
                }])
            }
            "sqrt_var" => {
                let (sub, _, _, _) = crate::multistep::step_build_sqrt_var(problem, limits)
                    .ok_or_else(|| "sqrt_var substitution not applicable".to_string())?;
                Ok(vec![sub])
            }
            "cbrt_var" => {
                let (sub, _, _, _) = crate::multistep::step_build_cbrt_var(problem, limits)
                    .ok_or_else(|| "cbrt_var substitution not applicable".to_string())?;
                Ok(vec![sub])
            }
            "even_power" => {
                let (sub, _, _) = crate::subst::step_build_even_power(problem, limits)
                    .ok_or_else(|| "even_power substitution not applicable".to_string())?;
                Ok(vec![sub])
            }
            "prod_one_param" => {
                let (sub, _, _, _) = crate::subst::step_build_prod_one(problem, false, limits)
                    .ok_or_else(|| {
                        "prod_one_param substitution requires positive vars and prod = 1"
                            .to_string()
                    })?;
                Ok(vec![sub])
            }
            "prod_one_poly" => {
                let (sub, _, _, _) = crate::subst::step_build_prod_one(problem, true, limits)
                    .ok_or_else(|| {
                        "prod_one_poly substitution requires positive vars and prod = 1".to_string()
                    })?;
                Ok(vec![sub])
            }
            "recip" => {
                let (sub, _, _, _) = crate::multistep::step_build_recip(problem, limits)
                    .ok_or_else(|| {
                        "recip substitution requires positive variables and rational goal"
                            .to_string()
                    })?;
                Ok(vec![sub])
            }
            "linear_shift" => {
                let (sub, _, _) = crate::multistep::step_build_linear_shift(problem, limits)
                    .ok_or_else(|| {
                        "linear_shift substitution found no positive shift assumption".to_string()
                    })?;
                Ok(vec![sub])
            }
            other => Err(format!("unsupported substitute kind `{other}`")),
        },
        StepAction::Homogenize { expr } => {
            if let Some(plan) = build_homogenize_plan(problem, expr.as_deref(), limits) {
                Ok(vec![plan.subgoal])
            } else {
                Ok(vec![])
            }
        }
        StepAction::CauchyHolder { kind, weights } => match kind.as_str() {
            "titu" => {
                let (sub, _, _, _, _, _, _) =
                    crate::cauchy::step_build_titu(problem, weights.as_deref(), false, limits)
                        .ok_or_else(|| "titu Cauchy-Schwarz not applicable".to_string())?;
                Ok(vec![sub])
            }
            "complement_titu" => {
                let (sub, _, _, _, _, _, _) =
                    crate::cauchy::step_build_titu(problem, weights.as_deref(), true, limits)
                        .ok_or_else(|| "complement_titu not applicable".to_string())?;
                Ok(vec![sub])
            }
            "radical_cauchy" => {
                let (sub, _, _, _, _, _, _, _, _, _) =
                    crate::cauchy::step_build_radical_cauchy(problem, weights.as_deref(), limits)
                        .ok_or_else(|| "radical_cauchy not applicable".to_string())?;
                Ok(vec![sub])
            }
            "recip_radical_holder" => {
                let (sub, _, _, _, _, _, _) = crate::holder::step_build_recip_radical_holder(
                    problem,
                    weights.as_deref(),
                    limits,
                )
                .ok_or_else(|| "recip_radical_holder not applicable".to_string())?;
                Ok(vec![sub])
            }
            "recip_radical_cauchy" => {
                let (sub, _, _, _, _, _, _) = crate::holder::step_build_recip_radical_cauchy(
                    problem,
                    weights.as_deref(),
                    limits,
                )
                .ok_or_else(|| "recip_radical_cauchy not applicable".to_string())?;
                Ok(vec![sub])
            }
            other => Err(format!("unsupported cauchy_holder kind `{other}`")),
        },
        StepAction::PowerLift { degree } => match *degree {
            2 => {
                let sub = crate::holder::step_build_square_lift(problem)
                    .ok_or_else(|| "PowerLift(2) squaring not applicable".to_string())?;
                Ok(vec![sub])
            }
            6 => {
                let (sub, _, _, _, _) = crate::holder::step_build_sixth_power_lift(problem)
                    .ok_or_else(|| "PowerLift(6) root lift not applicable".to_string())?;
                Ok(vec![sub])
            }
            d => Err(format!(
                "unsupported PowerLift degree `{d}` (expected 2 or 6)"
            )),
        },
        StepAction::SumBound { kind, bound } => match kind.as_str() {
            "reverse_amgm" => {
                let (sub, _, _, _) = crate::cauchy::step_build_reverse_amgm(problem, limits)
                    .ok_or_else(|| "SumBound(reverse_amgm) not applicable".to_string())?;
                Ok(vec![sub])
            }
            "term_bound" => {
                let b_str = bound.as_deref().ok_or_else(|| {
                    "SumBound(term_bound) requires `bound` expression".to_string()
                })?;
                let (res_prob, _) = prove_cyclic_terms_bridge_cert(problem, b_str, true, limits)?;
                Ok(vec![res_prob])
            }
            "tangent" | "cyclic_linear" | "denom_amgm" | "radical_linear" => Ok(vec![]),
            other => Err(format!("unsupported sum_bound kind `{other}`")),
        },
        StepAction::ProdBound { .. } | StepAction::CallLeafSolver { .. } => Ok(vec![]),
    }
}

/// A reduction binds each child to its local assumptions. Check every child
/// before a reconstruction routine can read its indices or rename variables.
pub struct Reduction<'a> {
    parent: &'a Problem,
    action: &'a StepAction,
    children: Vec<Problem>,
}

impl<'a> Reduction<'a> {
    pub fn plan(parent: &'a Problem, action: &'a StepAction) -> Result<Self, String> {
        Ok(Self {
            parent,
            action,
            children: generate_subgoals(parent, action)?,
        })
    }

    pub fn subgoals(&self) -> &[Problem] {
        &self.children
    }

    pub fn compose(&self, certs: &[ProofCert], limits: PolyLimits) -> Result<ProofCert, String> {
        if self.children.is_empty() {
            // A leaf must already prove the original problem.
            let [cert] = certs else {
                return Err("expected one leaf certificate".into());
            };
            self.parent
                .check_proof(cert, limits)
                .map_err(|e| e.to_string())?;
            return Ok(cert.clone());
        }
        if self.children.len() != certs.len() {
            return Err(format!(
                "expected {} child certificates",
                self.children.len()
            ));
        }
        for (i, (child, cert)) in self.children.iter().zip(certs).enumerate() {
            child
                .check_proof(cert, limits)
                .map_err(|e| format!("child {i}: {e}"))?;
        }
        // A local normalization cannot become an assumption of the parent.
        // If bridge children use different scales, try a context-free sign
        // derivation for each normalized child. Keep the original rejection
        // when the sign rules cannot reconstruct a compatible proof.
        if matches!(self.action, StepAction::InsertBridge { .. })
            && let [left, right] = certs
            && left.homogenization != right.homogenization
        {
            let mut compatible = certs.to_vec();
            for (child, cert) in self.children.iter().zip(&mut compatible) {
                if cert.homogenization.is_some()
                    && let Some(c) = polynomial_sign_cert(child, limits)
                {
                    *cert = c;
                }
            }
            return reconstruct(self.parent, self.action, &compatible, limits);
        }
        reconstruct(self.parent, self.action, certs, limits)
    }
}

fn polynomial_sign_cert(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let (diff, op) = canonical_diff(&problem.goal);
    let normal = Poly::from_expr(&diff, limits).ok()?.to_expr();
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let step = match op {
        RelOp::Ge => builder.prove_nonneg(&normal)?,
        RelOp::Gt => builder.prove_pos(&normal)?,
        _ => return None,
    };
    let proof = builder.finish(step);
    problem.check_proof(&proof, limits).ok()?;
    Some(proof)
}

/// Compose child certificates for `action` into a single pure-L0 `ProofCert` for `problem`,
/// and verify it independently with `verify::verify_proof`.
pub fn compose_action_certs(
    problem: &Problem,
    action: &StepAction,
    child_certs: &[ProofCert],
    limits: PolyLimits,
) -> Result<ProofCert, String> {
    Reduction::plan(problem, action)?.compose(child_certs, limits)
}

fn reconstruct(
    problem: &Problem,
    action: &StepAction,
    child_certs: &[ProofCert],
    limits: PolyLimits,
) -> Result<ProofCert, String> {
    let cert = match action {
        StepAction::CaseSplit { expr } => {
            if child_certs.len() != 2 {
                return Err("CaseSplit compose requires exactly 2 child certs".to_string());
            }
            let split_expr = parse(expr).map_err(|e| format!("split `{expr}`: {e}"))?;
            ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(CaseSplitCert {
                    split_expr,
                    nonneg_branch: Box::new(child_certs[0].clone()),
                    nonpos_branch: Box::new(child_certs[1].clone()),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            }
        }
        StepAction::InsertBridge { .. } => {
            if child_certs.len() != 2 {
                return Err("InsertBridge compose requires exactly 2 child certs".to_string());
            }
            compose_bridge_certs(problem, &child_certs[0], &child_certs[1])?
        }
        StepAction::AddLemma { lemma } => {
            if child_certs.len() != 2 {
                return Err("AddLemma compose requires exactly 2 child certs".to_string());
            }
            let lem = parse_relation(lemma).map_err(|e| format!("lemma `{lemma}`: {e}"))?;
            compose_cut_certs(problem, &lem, &child_certs[0], &child_certs[1])?
        }
        StepAction::Substitute {
            kind,
            order,
            scales,
        } => {
            if child_certs.len() != 1 {
                return Err("Substitute compose requires exactly 1 child cert".to_string());
            }
            compose_subst_cert(
                problem,
                kind,
                order.as_deref(),
                scales.as_ref(),
                &child_certs[0],
                limits,
            )?
        }
        StepAction::Homogenize { expr } => {
            if child_certs.len() != 1 {
                return Err("Homogenize compose requires 1 child cert".to_string());
            }
            if let Some(plan) = build_homogenize_plan(problem, expr.as_deref(), limits)
                && let Some(c) =
                    compose_homogenize_plan_cert(problem, &plan, &child_certs[0], &[], limits)
            {
                c
            } else {
                child_certs[0].clone()
            }
        }
        StepAction::CauchyHolder { kind, weights } => {
            if child_certs.len() != 1 {
                return Err("CauchyHolder compose requires 1 child cert".to_string());
            }
            match kind.as_str() {
                "titu" => crate::cauchy::step_compose_titu(
                    problem,
                    weights.as_deref(),
                    false,
                    &child_certs[0],
                    limits,
                )
                .ok_or_else(|| "titu L0 compose failed".to_string())?,
                "complement_titu" => crate::cauchy::step_compose_titu(
                    problem,
                    weights.as_deref(),
                    true,
                    &child_certs[0],
                    limits,
                )
                .ok_or_else(|| "complement_titu L0 compose failed".to_string())?,
                "radical_cauchy" => crate::cauchy::step_compose_radical_cauchy(
                    problem,
                    weights.as_deref(),
                    &child_certs[0],
                    limits,
                )
                .ok_or_else(|| "radical_cauchy L0 compose failed".to_string())?,
                "recip_radical_holder" => crate::holder::step_compose_recip_radical_holder(
                    problem,
                    weights.as_deref(),
                    &child_certs[0],
                    limits,
                )
                .ok_or_else(|| "recip_radical_holder L0 compose failed".to_string())?,
                "recip_radical_cauchy" => crate::holder::step_compose_recip_radical_cauchy(
                    problem,
                    weights.as_deref(),
                    &child_certs[0],
                    limits,
                )
                .ok_or_else(|| "recip_radical_cauchy L0 compose failed".to_string())?,
                other => return Err(format!("unsupported cauchy_holder kind `{other}`")),
            }
        }
        StepAction::PowerLift { degree } => {
            if child_certs.len() != 1 {
                return Err("PowerLift compose requires 1 child cert".to_string());
            }
            match *degree {
                2 => crate::holder::step_compose_square_lift(problem, &child_certs[0], limits)
                    .ok_or_else(|| "PowerLift(2) L0 compose failed".to_string())?,
                6 => crate::holder::step_compose_sixth_power_lift(problem, &child_certs[0], limits)
                    .ok_or_else(|| "PowerLift(6) L0 compose failed".to_string())?,
                d => return Err(format!("unsupported PowerLift degree `{d}`")),
            }
        }
        StepAction::SumBound { kind, bound } => {
            if child_certs.len() != 1 {
                return Err("SumBound compose requires 1 child cert".to_string());
            }
            match kind.as_str() {
                "reverse_amgm" => {
                    crate::cauchy::step_compose_reverse_amgm(problem, &child_certs[0], limits)
                        .ok_or_else(|| "reverse_amgm L0 compose failed".to_string())?
                }
                "term_bound" => {
                    let b_str = bound
                        .as_deref()
                        .ok_or_else(|| "term_bound requires `bound`".to_string())?;
                    let (_, sum_terms_cert) =
                        prove_cyclic_terms_bridge_cert(problem, b_str, false, limits)?;
                    let (_, _, sum_on_lhs) = build_cyclic_term_bounds(problem, b_str)?;
                    if sum_on_lhs {
                        compose_bridge_certs(problem, &sum_terms_cert, &child_certs[0])?
                    } else {
                        compose_bridge_certs(problem, &child_certs[0], &sum_terms_cert)?
                    }
                }
                _ => child_certs[0].clone(),
            }
        }
        StepAction::ProdBound { .. } | StepAction::CallLeafSolver { .. } => {
            if child_certs.len() != 1 {
                return Err("Leaf compose requires 1 cert".to_string());
            }
            child_certs[0].clone()
        }
    };

    verify_proof(problem, &cert, limits).map_err(|e| format!("L0 replay failed: {e}"))?;
    Ok(cert)
}

/// Pure-L0 transitivity composition: `cert1` proves `L - M >= 0` (or `> 0`) and
/// `cert2` proves `M - R >= 0` (or `> 0`) => `AddNonNeg` + `PolyIdentity` proves `L - R >= 0`.
/// Recursively distributes over `case_split` in either child certificate.
fn compose_bridge_certs(
    problem: &Problem,
    c1: &ProofCert,
    c2: &ProofCert,
) -> Result<ProofCert, String> {
    if let Some(cs1) = &c1.case_split {
        let nb = compose_bridge_certs(problem, &cs1.nonneg_branch, c2)?;
        let pb = compose_bridge_certs(problem, &cs1.nonpos_branch, c2)?;
        return Ok(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs1.split_expr.clone(),
                nonneg_branch: Box::new(nb),
                nonpos_branch: Box::new(pb),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }
    if let Some(cs2) = &c2.case_split {
        let nb = compose_bridge_certs(problem, c1, &cs2.nonneg_branch)?;
        let pb = compose_bridge_certs(problem, c1, &cs2.nonpos_branch)?;
        return Ok(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs2.split_expr.clone(),
                nonneg_branch: Box::new(nb),
                nonpos_branch: Box::new(pb),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }
    if c1.homogenization != c2.homogenization {
        return Err(
            "InsertBridge compose requires matching homogenization across both branches"
                .to_string(),
        );
    }
    let step_off = c1.steps.len();
    let rad_off = c1.radical_lifts.len();

    let mut rad_rename = BTreeMap::new();
    let mut radical_lifts = c1.radical_lifts.clone();
    for (idx, rl) in c2.radical_lifts.iter().enumerate() {
        let new_name = format!("__br2_{idx}_{}", rl.var);
        rad_rename.insert(rl.var.clone(), Expr::var(&new_name));
        radical_lifts.push(RadicalLift {
            var: new_name,
            radicand: subst_expr(&rl.radicand, &rad_rename),
            nonneg_step: rl.nonneg_step + step_off,
            degree: rl.degree,
        });
    }

    let mut steps = c1.steps.clone();
    for s in &c2.steps {
        let renamed = if rad_rename.is_empty() {
            s.clone()
        } else {
            subst_rule(s, &rad_rename)
        };
        steps.push(shift_with_roots(&renamed, step_off, rad_off));
    }

    let conc1 = c1.conclusion;
    let conc2 = c2.conclusion + step_off;

    // Cross-multiply by cleared denominators if `c1` (`L - M`) or `c2` (`M - R`) has denominators!
    let limits = PolyLimits::default();
    let mut gl = problem.goal.lhs.clone();
    let mut gr = problem.goal.rhs.clone();
    for rl in &radical_lifts {
        gl = gl.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        gr = gr.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
    }
    let goal_op = problem.goal.op;

    let mut denom_guards = c1.denom_guards.clone();
    for (e, g) in &c2.denom_guards {
        let renamed_e = if rad_rename.is_empty() {
            e.clone()
        } else {
            subst_expr(e, &rad_rename)
        };
        denom_guards.push((renamed_e, g + step_off));
    }

    // Standard polynomial/rational bridge composition:
    let (goal_diff, norm_op) = canonical_diff(&Relation {
        lhs: gl.clone(),
        op: goal_op,
        rhs: gr.clone(),
    });

    // Check if `(gl - gr)` is polynomial (standard case) vs rational (`nl*dr - nr*dl`):
    let conclusion = if gl.denominators().is_empty()
        && gr.denominators().is_empty()
        && c1.denom_guards.is_empty()
        && c2.denom_guards.is_empty()
    {
        if norm_op == RelOp::Eq {
            let target_idx = steps.len();
            steps.push(L0Rule::PolyIdentity {
                target: goal_diff,
                base: None,
                ideal_terms: vec![(Expr::int(1), conc1), (Expr::int(1), conc2)],
            });
            target_idx
        } else {
            let sum_idx = steps.len();
            steps.push(L0Rule::AddNonNeg(conc1, conc2));
            let target_idx = steps.len();
            steps.push(L0Rule::PolyIdentity {
                target: goal_diff,
                base: Some(sum_idx),
                ideal_terms: vec![],
            });
            target_idx
        }
    } else {
        // Rational bridge composition (`c1` proves `nl*dm - nm*dl >= 0`, `c2` proves `nm*dr - nr*dm >= 0`):
        // `(nl*dm - nm*dl)*dr + (nm*dr - nr*dm)*dl == dm * (nl*dr - nr*dl)`!
        let (nl, dl) =
            Poly::rational_from_expr(&gl, limits).map_err(|e| format!("bridge gl: {e}"))?;
        let (nr, dr) =
            Poly::rational_from_expr(&gr, limits).map_err(|e| format!("bridge gr: {e}"))?;
        let raw_t = nl
            .mul(&dr, limits)
            .and_then(|x| nr.mul(&dl, limits).and_then(|y| x.sub(&y, limits)))
            .map_err(|e| format!("bridge target: {e}"))?;
        let target_poly = match goal_op {
            RelOp::Ge | RelOp::Gt | RelOp::Eq => raw_t,
            RelOp::Le | RelOp::Lt => raw_t.neg(),
            RelOp::Ne => return Err("bridge Ne unsupported".to_string()),
        };

        // Reconstruct the exact polynomials proved by `conc1` and `conc2` via `verify` / `CertBuilder`?
        // Easier: try direct `AddNonNeg` first (works when `dm == dl == dr == 1`); otherwise recover `dm`!
        let try_direct = {
            let mut s_try = steps.clone();
            let sum_idx = s_try.len();
            s_try.push(L0Rule::AddNonNeg(conc1, conc2));
            let tidx = s_try.len();
            s_try.push(L0Rule::PolyIdentity {
                target: target_poly.to_expr(),
                base: Some(sum_idx),
                ideal_terms: vec![],
            });
            let cand = ProofCert {
                radical_lifts: radical_lifts.clone(),
                homogenization: c1.homogenization.clone(),
                case_split: None,
                steps: s_try.clone(),
                denom_guards: denom_guards.clone(),
                conclusion: tidx,
            };
            if verify_proof(problem, &cand, limits).is_ok() {
                Some((s_try, tidx))
            } else {
                None
            }
        };
        if let Some((s_ok, tidx)) = try_direct {
            steps = s_ok;
            tidx
        } else {
            // Build `dl > 0`, `dr > 0` and infer `dm` from `denom_guards`!
            let mut cb = CertBuilder::new(limits);
            cb.seed_assumptions(problem);
            let mut all_d = Poly::one();
            for (de, _) in &denom_guards {
                if let Ok(dp) = Poly::from_expr(de, limits) {
                    let _ = cb.prove_pos(&dp.to_expr());
                    if exact_div_by_poly_lex(&all_d, &dp, &problem.variables, limits).is_none()
                        && let Ok(prod) = all_d.mul(&dp, limits)
                    {
                        all_d = prod;
                    }
                }
            }
            // Append `cb.steps` to get positivity proofs for `dl`, `dr`, and any extra bridge denominator factor `dm`!
            let dl_pos = if dl == Poly::one() {
                None
            } else {
                cb.prove_pos(&dl.to_expr())
            };
            let dr_pos = if dr == Poly::one() {
                None
            } else {
                cb.prove_pos(&dr.to_expr())
            };
            let cb_off = steps.len();
            let cb_rad_off = radical_lifts.len();
            for s in &cb.steps {
                steps.push(shift_with_roots(s, cb_off, cb_rad_off));
            }
            let s1_scaled = match dr_pos {
                Some(p) => {
                    let idx = steps.len();
                    steps.push(L0Rule::MulNonNeg(conc1, p + cb_off));
                    idx
                }
                None => conc1,
            };
            let s2_scaled = match dl_pos {
                Some(p) => {
                    let idx = steps.len();
                    steps.push(L0Rule::MulNonNeg(conc2, p + cb_off));
                    idx
                }
                None => conc2,
            };
            let sum_idx = steps.len();
            steps.push(L0Rule::AddNonNeg(s1_scaled, s2_scaled));

            // Find which divisor `dm` dividing `all_d` makes `s1_scaled + s2_scaled == dm * target_poly`!
            let mut dm_cands = vec![Poly::one()];
            for (de, _) in &denom_guards {
                if let Ok(dp) = Poly::from_expr(de, limits) {
                    let cur_len = dm_cands.len();
                    for idx in 0..cur_len {
                        if let Ok(prod) = dm_cands[idx].mul(&dp, limits)
                            && !dm_cands.contains(&prod)
                        {
                            dm_cands.push(prod);
                        }
                    }
                }
            }
            let mut found_concl = None;
            for dm in dm_cands {
                let mut cb2 = CertBuilder::new(limits);
                cb2.seed_assumptions(problem);
                let dm_pos_opt = if dm == Poly::one() {
                    None
                } else {
                    cb2.prove_pos(&dm.to_expr())
                };
                if dm != Poly::one() && dm_pos_opt.is_none() {
                    continue;
                }
                let Ok(prod_t) = dm.mul(&target_poly, limits) else {
                    continue;
                };
                let mut s_try = steps.clone();
                let pid = s_try.len();
                s_try.push(L0Rule::PolyIdentity {
                    target: prod_t.to_expr(),
                    base: Some(sum_idx),
                    ideal_terms: vec![],
                });
                let tidx = if let Some(dmp) = dm_pos_opt {
                    let off2 = s_try.len();
                    for s in &cb2.steps {
                        s_try.push(shift_with_roots(s, off2, radical_lifts.len()));
                    }
                    let d_idx = s_try.len();
                    s_try.push(L0Rule::DivPosFactor {
                        product_step: pid,
                        pos_factor_step: dmp + off2,
                        quotient: target_poly.to_expr(),
                    });
                    d_idx
                } else {
                    pid
                };
                let cand = ProofCert {
                    radical_lifts: radical_lifts.clone(),
                    homogenization: c1.homogenization.clone(),
                    case_split: None,
                    steps: s_try.clone(),
                    denom_guards: denom_guards.clone(),
                    conclusion: tidx,
                };
                if verify_proof(problem, &cand, limits).is_ok() {
                    steps = s_try;
                    found_concl = Some(tidx);
                    break;
                }
            }
            found_concl.ok_or_else(|| "rational bridge L0 composition failed".to_string())?
        }
    };

    Ok(ProofCert {
        radical_lifts,
        homogenization: c1.homogenization.clone(),
        case_split: None,
        steps,
        denom_guards,
        conclusion,
    })
}

fn cert_uses_assume(cert: &ProofCert, idx: usize) -> bool {
    if let Some(cs) = &cert.case_split {
        return cert_uses_assume(&cs.nonneg_branch, idx)
            || cert_uses_assume(&cs.nonpos_branch, idx);
    }
    cert.steps
        .iter()
        .any(|s| matches!(s, L0Rule::Assume(i) if *i == idx))
}

fn drop_unused_assume(cert: &ProofCert, removed_idx: usize) -> ProofCert {
    if let Some(cs) = &cert.case_split {
        return ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(drop_unused_assume(&cs.nonneg_branch, removed_idx)),
                nonpos_branch: Box::new(drop_unused_assume(&cs.nonpos_branch, removed_idx)),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
    }
    let steps = cert
        .steps
        .iter()
        .map(|s| match s {
            L0Rule::Assume(i) if *i > removed_idx => L0Rule::Assume(i - 1),
            other => other.clone(),
        })
        .collect();
    ProofCert {
        radical_lifts: cert.radical_lifts.clone(),
        homogenization: cert.homogenization.clone(),
        case_split: None,
        steps,
        denom_guards: cert.denom_guards.clone(),
        conclusion: cert.conclusion,
    }
}

fn shift_assumes_at_or_above(cert: &ProofCert, idx: usize) -> ProofCert {
    if let Some(cs) = &cert.case_split {
        return ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(shift_assumes_at_or_above(&cs.nonneg_branch, idx)),
                nonpos_branch: Box::new(shift_assumes_at_or_above(&cs.nonpos_branch, idx)),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        };
    }
    let steps = cert
        .steps
        .iter()
        .map(|s| match s {
            L0Rule::Assume(i) if *i >= idx => L0Rule::Assume(i + 1),
            other => other.clone(),
        })
        .collect();
    ProofCert {
        radical_lifts: cert.radical_lifts.clone(),
        homogenization: cert.homogenization.clone(),
        case_split: None,
        steps,
        denom_guards: cert.denom_guards.clone(),
        conclusion: cert.conclusion,
    }
}

/// Pure-L0 Cut rule composition: inline `c1` (proving `lemma` from `problem.assumptions`)
/// into `c2` (proving `problem.goal` from `problem.assumptions + [lemma]`).
fn compose_cut_certs(
    problem: &Problem,
    lemma: &Relation,
    c1: &ProofCert,
    c2: &ProofCert,
) -> Result<ProofCert, String> {
    let lemma_assume_idx = problem.assumptions.len();
    if !cert_uses_assume(c2, lemma_assume_idx) {
        return Ok(drop_unused_assume(c2, lemma_assume_idx));
    }
    // Distribute over `c1.case_split` cleanly!
    if let Some(cs1) = &c1.case_split {
        let c2_shifted = shift_assumes_at_or_above(c2, lemma_assume_idx);
        let mut nn_prob = problem.clone();
        nn_prob.assumptions.push(Relation {
            lhs: cs1.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nb = compose_cut_certs(&nn_prob, lemma, &cs1.nonneg_branch, &c2_shifted)?;
        let mut np_prob = problem.clone();
        np_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs1.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let pb = compose_cut_certs(&np_prob, lemma, &cs1.nonpos_branch, &c2_shifted)?;
        return Ok(ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs1.split_expr.clone(),
                nonneg_branch: Box::new(nb),
                nonpos_branch: Box::new(pb),
            })),
            steps: vec![],
            denom_guards: vec![],
            conclusion: 0,
        });
    }
    if c1.homogenization.is_some() {
        return Err("AddLemma compose requires non-homogenized lemma cert".to_string());
    }
    if c2.homogenization.is_some() {
        return Err("AddLemma compose does not inline into homogenized cert".to_string());
    }
    let (lemma_diff, _) = canonical_diff(lemma);

    fn inline_into(
        c1: &ProofCert,
        lemma_assume_idx: usize,
        lemma_diff: &Expr,
        c2: &ProofCert,
    ) -> ProofCert {
        if let Some(cs) = &c2.case_split {
            return ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(CaseSplitCert {
                    split_expr: cs.split_expr.clone(),
                    nonneg_branch: Box::new(inline_into(
                        c1,
                        lemma_assume_idx,
                        lemma_diff,
                        &cs.nonneg_branch,
                    )),
                    nonpos_branch: Box::new(inline_into(
                        c1,
                        lemma_assume_idx,
                        lemma_diff,
                        &cs.nonpos_branch,
                    )),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            };
        }

        let step_off = c1.steps.len();
        let rad_off = c1.radical_lifts.len();

        let mut rad_rename = BTreeMap::new();
        let mut radical_lifts = c1.radical_lifts.clone();
        for (idx, rl) in c2.radical_lifts.iter().enumerate() {
            let new_name = format!("__cut2_{idx}_{}", rl.var);
            rad_rename.insert(rl.var.clone(), Expr::var(&new_name));
            radical_lifts.push(RadicalLift {
                var: new_name,
                radicand: subst_expr(&rl.radicand, &rad_rename),
                nonneg_step: rl.nonneg_step + step_off,
                degree: rl.degree,
            });
        }

        let mut steps = c1.steps.clone();
        let lemma_step = c1.conclusion;
        // Note: if `lemma` has denominators (e.g. `1/a + 1/b >= 4/(a+b)`), `c1` proved the cleared
        // numerator `lemma_poly`, which matches `CertBuilder::seed_assumptions`'s rational pass or
        // direct polynomial `lemma_diff` when `lemma` is polynomial!
        let limits = PolyLimits::default();
        let cleared_lemma_target = if lemma_diff.denominators().is_empty() {
            lemma_diff.clone()
        } else if let Ok((ln, ld)) = Poly::rational_from_expr(lemma_diff, limits)
            && ld != Poly::one()
        {
            ln.to_expr()
        } else {
            lemma_diff.clone()
        };

        for s in &c2.steps {
            let mapped = match s {
                L0Rule::Assume(i) if *i == lemma_assume_idx => L0Rule::PolyIdentity {
                    target: cleared_lemma_target.clone(),
                    base: Some(lemma_step),
                    ideal_terms: vec![],
                },
                L0Rule::Assume(i) if *i > lemma_assume_idx => L0Rule::Assume(i - 1),
                other => {
                    let renamed = if rad_rename.is_empty() {
                        other.clone()
                    } else {
                        subst_rule(other, &rad_rename)
                    };
                    shift_with_roots(&renamed, step_off, rad_off)
                }
            };
            steps.push(mapped);
        }

        let mut denom_guards = c1.denom_guards.clone();
        for (e, g) in &c2.denom_guards {
            let renamed_e = if rad_rename.is_empty() {
                e.clone()
            } else {
                subst_expr(e, &rad_rename)
            };
            denom_guards.push((renamed_e, g + step_off));
        }

        ProofCert {
            radical_lifts,
            homogenization: None,
            case_split: None,
            steps,
            denom_guards,
            conclusion: c2.conclusion + step_off,
        }
    }

    Ok(inline_into(c1, lemma_assume_idx, &lemma_diff, c2))
}

/// Pure-L0 inverse-substitution certificate replay across all 10 `Substitute` kinds.
fn compose_subst_cert(
    problem: &Problem,
    kind: &str,
    order: Option<&[String]>,
    scales: Option<&BTreeMap<String, String>>,
    child: &ProofCert,
    limits: PolyLimits,
) -> Result<ProofCert, String> {
    match kind {
        "ravi" => {
            let (_, maps) = build_ravi_subgoal(problem, limits)?;
            let a = Expr::var(&problem.variables[0]);
            let b = Expr::var(&problem.variables[1]);
            let c = Expr::var(&problem.variables[2]);
            let half = Expr::Num(BigRational::new(1.into(), 2.into()));
            let mut inv = BTreeMap::new();
            inv.insert(
                "rx".to_string(),
                Expr::mk_mul(
                    half.clone(),
                    Expr::mk_sub(Expr::mk_add(b.clone(), c.clone()), a.clone()),
                ),
            );
            inv.insert(
                "ry".to_string(),
                Expr::mk_mul(
                    half.clone(),
                    Expr::mk_sub(Expr::mk_add(c.clone(), a.clone()), b.clone()),
                ),
            );
            inv.insert(
                "rz".to_string(),
                Expr::mk_mul(half, Expr::mk_sub(Expr::mk_add(a, b), c)),
            );
            Ok(replay_ravi_cert(problem, child, &inv, &maps))
        }
        "rescale" => {
            let mut inv = BTreeMap::new();
            let scale_map = scales.ok_or_else(|| "rescale requires `scales`".to_string())?;
            for v in &problem.variables {
                if let Some(s_str) = scale_map.get(v) {
                    let s_expr = parse(s_str).map_err(|e| format!("scale `{s_str}`: {e}"))?;
                    if let Ok(c) = s_expr.eval_rational(&BTreeMap::new())
                        && c > BigRational::zero()
                    {
                        inv.insert(v.clone(), Expr::mk_mul(Expr::Num(c.recip()), Expr::var(v)));
                    }
                }
            }
            Ok(subst_cert_exprs(child, &inv))
        }
        "buffalo" => {
            let mut inv = BTreeMap::new();
            let ord: Vec<String> = order
                .map(|o| o.to_vec())
                .unwrap_or_else(|| problem.variables.clone());
            let k = ord.len();
            inv.insert("b0".to_string(), Expr::var(&ord[k - 1]));
            for i in 1..k {
                inv.insert(
                    format!("b{i}"),
                    Expr::mk_sub(Expr::var(&ord[k - 1 - i]), Expr::var(&ord[k - i])),
                );
            }
            Ok(subst_cert_exprs(child, &inv))
        }
        "sqrt_var" => crate::multistep::step_compose_sqrt_var(problem, child, limits)
            .ok_or_else(|| "sqrt_var L0 compose failed".to_string()),
        "cbrt_var" => crate::multistep::step_compose_cbrt_var(problem, child, limits)
            .ok_or_else(|| "cbrt_var L0 compose failed".to_string()),
        "even_power" => crate::subst::step_compose_even_power(problem, child, limits)
            .ok_or_else(|| "even_power L0 compose failed".to_string()),
        "prod_one_param" => crate::subst::step_compose_prod_one(problem, false, child, limits)
            .ok_or_else(|| "prod_one_param L0 compose failed".to_string()),
        "prod_one_poly" => crate::subst::step_compose_prod_one(problem, true, child, limits)
            .ok_or_else(|| "prod_one_poly L0 compose failed".to_string()),
        "recip" => crate::multistep::step_compose_recip(problem, child, limits)
            .ok_or_else(|| "recip L0 compose failed".to_string()),
        "linear_shift" => crate::multistep::step_compose_linear_shift(problem, child, limits)
            .ok_or_else(|| "linear_shift L0 compose failed".to_string()),
        other => Err(format!("unsupported substitute kind `{other}`")),
    }
}

/// Try terminal 0-subgoal pure-L0 solvers for `SumBound` / `ProdBound`.
fn try_direct_bound_action(
    prob: &Problem,
    action: &StepAction,
    minimal_leaf: bool,
    limits: PolyLimits,
) -> Option<ProofCert> {
    let (max_mult, max_deg, max_vars) = if minimal_leaf { (1, 4, 4) } else { (2, 6, 5) };
    let cfg = ProverConfig {
        max_counterexample_samples: 0,
        max_multiplier_degree: max_mult,
        max_sos_degree: max_deg,
        max_sos_vars: max_vars,
        max_multistep_depth: 0,
        ..Default::default()
    };
    let strat: &dyn Strategy = if minimal_leaf {
        &crate::MinimalLeafStrategy
    } else {
        &BaselineStrategy
    };

    match action {
        StepAction::SumBound { kind, .. } => match kind.as_str() {
            "tangent" => crate::tangent::prove_via_tangent_line(prob, limits)
                .or_else(|| crate::tangent::prove_via_constrained_pairwise_tangent(prob, limits))
                .or_else(|| crate::tangent::prove_via_abcd_pairwise_collapse(prob, limits)),
            "cyclic_linear" => crate::tangent::prove_via_cyclic_telescoping(prob, limits),
            "denom_amgm" => {
                crate::cauchy::prove_via_denom_pow_amgm(prob, max_mult, max_deg, max_vars, limits)
            }
            "radical_linear" => {
                crate::l1_apply::prove_radical_sum_via_l1(prob, max_mult, max_deg, max_vars, limits)
                    .or_else(|| {
                        crate::l1_apply::prove_recip_radical_sum_via_l1(
                            prob, max_mult, max_deg, max_vars, limits,
                        )
                    })
                    .or_else(|| {
                        crate::l1_apply::prove_kth_root_sum_via_l1(
                            prob, max_mult, max_deg, max_vars, limits,
                        )
                    })
                    .or_else(|| {
                        crate::l1_apply::prove_cuberoot_sum_via_power_mean(
                            prob, max_mult, max_deg, max_vars, limits,
                        )
                    })
                    .or_else(|| {
                        crate::rad_lower::prove_sqrt_sum_via_linear_lower(prob, strat, &cfg, limits)
                    })
                    .or_else(|| {
                        crate::rad_lower::prove_radical_sum_via_amgm(prob, strat, &cfg, limits)
                    })
            }
            _ => None,
        },
        StepAction::ProdBound { kind } => match kind.as_str() {
            "factor_amgm" => crate::amgm::prove_via_factor_amgm(prob, limits),
            "univar_factor" => {
                crate::amgm::prove_via_univar_factor_bound(prob, strat, &cfg, limits)
            }
            _ => None,
        },
        _ => None,
    }
}

/// Handle a single `StepRequest` and return a `StepResponse`.
pub fn handle_step_request(req: StepRequest) -> StepResponse {
    let start = Instant::now();
    let limits = PolyLimits::default();

    match req {
        StepRequest::Verify { problem, cert } => {
            let prob = match problem.to_problem() {
                Ok(p) => p,
                Err(e) => return StepResponse::invalid(e, start),
            };
            match verify_proof(&prob, &cert, limits) {
                Ok(()) => StepResponse {
                    ok: true,
                    status: "verified".to_string(),
                    bound_constants: vec![],
                    subgoals: vec![],
                    subgoal_solved: vec![],
                    subgoal_certs: vec![],
                    counterexample: None,
                    refuted_subgoal_idx: None,
                    cert: Some(cert),
                    elapsed_ms: start.elapsed().as_millis(),
                    error: None,
                },
                Err(e) => StepResponse::invalid(format!("verify failed: {e}"), start),
            }
        }
        StepRequest::BoundCandidates { problem } => {
            let prob = match problem.to_problem() {
                Ok(p) => p,
                Err(e) => return StepResponse::invalid(e, start),
            };
            let clean_vars: Vec<String> = prob
                .variables
                .iter()
                .filter(|v| v.as_str() != "C")
                .cloned()
                .collect();
            let clean_prob = Problem {
                variables: clean_vars.clone(),
                assumptions: prob.assumptions.clone(),
                goal: prob.goal.clone(),
            };
            let cands = crate::bound_rel::propose_bound_candidates(&clean_prob);
            let mut inst_subgoals = Vec::with_capacity(cands.len());
            let mut valid_consts = Vec::with_capacity(cands.len());
            for c_str in cands {
                if parse(&c_str).is_ok() {
                    inst_subgoals.push(StepProblem {
                        variables: clean_vars.clone(),
                        assumptions: problem.assumptions.clone(),
                        goal: problem.goal.clone(),
                        bound_constant: Some(c_str.clone()),
                    });
                    valid_consts.push(c_str);
                }
            }
            StepResponse {
                ok: true,
                status: "candidates".to_string(),
                bound_constants: valid_consts,
                subgoals: inst_subgoals,
                subgoal_solved: vec![],
                subgoal_certs: vec![],
                counterexample: None,
                refuted_subgoal_idx: None,
                cert: None,
                elapsed_ms: start.elapsed().as_millis(),
                error: None,
            }
        }
        StepRequest::CheckConstantsEqual { a, b } => {
            let (Ok(ea), Ok(eb)) = (parse(&a), parse(&b)) else {
                return StepResponse::invalid("failed to parse constant", start);
            };
            let empty = BTreeMap::new();
            let empty_iv = BTreeMap::new();
            let is_eq =
                if let (Ok(ra), Ok(rb)) = (ea.eval_rational(&empty), eb.eval_rational(&empty)) {
                    ra == rb
                } else if ea == eb {
                    true
                } else if let (Ok(ia), Ok(ib)) = (
                    ea.eval_interval(&empty_iv, 128),
                    eb.eval_interval(&empty_iv, 128),
                ) {
                    let d = ia.sub(&ib);
                    !(d.is_strictly_pos() || d.is_strictly_neg())
                } else {
                    false
                };
            StepResponse {
                ok: true,
                status: if is_eq { "equal" } else { "unequal" }.to_string(),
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
        StepRequest::Compose {
            problem,
            action,
            child_certs,
        } => {
            let prob = match problem.to_problem() {
                Ok(p) => p,
                Err(e) => return StepResponse::invalid(e, start),
            };
            match compose_action_certs(&prob, &action, &child_certs, limits) {
                Ok(cert) => StepResponse::solved(cert, start),
                Err(e) => StepResponse::invalid(e, start),
            }
        }
        StepRequest::Step {
            problem,
            action,
            check_counterexample,
            try_fast_leaf,
            ce_samples,
            minimal_leaf,
        } => {
            let prob = match problem.to_problem() {
                Ok(p) => p,
                Err(e) => return StepResponse::invalid(e, start),
            };

            // Direct leaf solver call.
            if let StepAction::CallLeafSolver {
                max_sos_degree,
                max_multistep_depth,
            } = action
            {
                if prob.goal.lhs.has_transcendental() || prob.goal.rhs.has_transcendental() {
                    return StepResponse::invalid("transcendental_unsupported", start);
                }
                if check_counterexample && let Some(ce) = find_counterexample(&prob, ce_samples) {
                    return StepResponse {
                        ok: true,
                        status: "refuted".to_string(),
                        bound_constants: vec![],
                        subgoals: vec![],
                        subgoal_solved: vec![],
                        subgoal_certs: vec![],
                        counterexample: Some(format_assignment(&ce.assignment)),
                        refuted_subgoal_idx: None,
                        cert: None,
                        elapsed_ms: start.elapsed().as_millis(),
                        error: None,
                    };
                }
                if minimal_leaf {
                    // Pure-L0 equality or pure-L0 polynomial/radical SOS (no heuristics, no L1 library, no auto-homog).
                    let cert_opt =
                        crate::search::leaf(&prob, 2, max_sos_degree.clamp(2, 8), 6, limits);
                    if let Some(cert) = cert_opt
                        && verify_proof(&prob, &cert, limits).is_ok()
                    {
                        return StepResponse::solved(cert, start);
                    }
                    return StepResponse {
                        ok: true,
                        status: "subgoals".to_string(),
                        bound_constants: vec![],
                        subgoals: vec![problem],
                        subgoal_solved: vec![false],
                        subgoal_certs: vec![None],
                        counterexample: None,
                        refuted_subgoal_idx: None,
                        cert: None,
                        elapsed_ms: start.elapsed().as_millis(),
                        error: Some("minimal_leaf_sos_not_proved".to_string()),
                    };
                }
                let cfg = ProverConfig {
                    max_counterexample_samples: 0,
                    max_multiplier_degree: 2,
                    max_sos_degree,
                    max_sos_vars: 6,
                    max_multistep_depth,
                    ..Default::default()
                };
                return match BaselineStrategy.solve(&prob, &cfg) {
                    SolveOutcome::Proved(cert) => {
                        if let Err(e) = verify_proof(&prob, &cert, limits) {
                            return StepResponse::invalid(
                                format!("leaf verify failed: {e}"),
                                start,
                            );
                        }
                        StepResponse::solved(cert, start)
                    }
                    SolveOutcome::Disproved(ce) => StepResponse {
                        ok: true,
                        status: "refuted".to_string(),
                        bound_constants: vec![],
                        subgoals: vec![],
                        subgoal_solved: vec![],
                        subgoal_certs: vec![],
                        counterexample: Some(format_assignment(&ce.assignment)),
                        refuted_subgoal_idx: None,
                        cert: None,
                        elapsed_ms: start.elapsed().as_millis(),
                        error: None,
                    },
                    SolveOutcome::Unknown { reason } => StepResponse {
                        ok: true,
                        status: "subgoals".to_string(),
                        bound_constants: vec![],
                        subgoals: vec![problem],
                        subgoal_solved: vec![false],
                        subgoal_certs: vec![None],
                        counterexample: None,
                        refuted_subgoal_idx: None,
                        cert: None,
                        elapsed_ms: start.elapsed().as_millis(),
                        error: Some(reason),
                    },
                };
            }

            // Terminal 0-subgoal bound actions (`SumBound(tangent/cyclic_linear/denom_amgm/radical_linear)` and `ProdBound`).
            let is_direct_bound = match &action {
                StepAction::ProdBound { .. } => true,
                StepAction::SumBound { kind, .. } => matches!(
                    kind.as_str(),
                    "tangent" | "cyclic_linear" | "denom_amgm" | "radical_linear"
                ),
                _ => false,
            };
            if is_direct_bound {
                if check_counterexample && let Some(ce) = find_counterexample(&prob, ce_samples) {
                    return StepResponse {
                        ok: true,
                        status: "refuted".to_string(),
                        bound_constants: vec![],
                        subgoals: vec![],
                        subgoal_solved: vec![],
                        subgoal_certs: vec![],
                        counterexample: Some(format_assignment(&ce.assignment)),
                        refuted_subgoal_idx: None,
                        cert: None,
                        elapsed_ms: start.elapsed().as_millis(),
                        error: None,
                    };
                }
                if let Some(cert) = try_direct_bound_action(&prob, &action, minimal_leaf, limits)
                    && verify_proof(&prob, &cert, limits).is_ok()
                {
                    return StepResponse::solved(cert, start);
                }
                return StepResponse::invalid(
                    "bound action not applicable or did not close",
                    start,
                );
            }

            // `Homogenize`: first try explicit 1-subgoal algebraic homogenization; also fall back to direct homogeneous SOS!
            if let StepAction::Homogenize { ref expr } = action {
                if check_counterexample && let Some(ce) = find_counterexample(&prob, ce_samples) {
                    return StepResponse {
                        ok: true,
                        status: "refuted".to_string(),
                        bound_constants: vec![],
                        subgoals: vec![],
                        subgoal_solved: vec![],
                        subgoal_certs: vec![],
                        counterexample: Some(format_assignment(&ce.assignment)),
                        refuted_subgoal_idx: None,
                        cert: None,
                        elapsed_ms: start.elapsed().as_millis(),
                        error: None,
                    };
                }
                let (max_mult, max_deg, max_vars) =
                    if minimal_leaf { (1, 4, 4) } else { (2, 6, 5) };
                if let Some(cert) =
                    crate::sos::prove_inequality_sos(&prob, max_mult, max_deg, max_vars, limits)
                    && verify_proof(&prob, &cert, limits).is_ok()
                {
                    return StepResponse::solved(cert, start);
                }
                if build_homogenize_plan(&prob, expr.as_deref(), limits).is_none() {
                    return StepResponse::invalid(
                        "homogenize found no applicable constraint",
                        start,
                    );
                }
            }

            // Fast-path for `Substitute(buffalo)`: try pure-L0 WLOG ordering + positive-coefficient Buffalo Way (< 1 ms, zero SDP)!
            if matches!(
                &action,
                StepAction::Substitute { kind, .. } if kind == "buffalo"
            ) {
                if check_counterexample && let Some(ce) = find_counterexample(&prob, ce_samples) {
                    return StepResponse {
                        ok: true,
                        status: "refuted".to_string(),
                        bound_constants: vec![],
                        subgoals: vec![],
                        subgoal_solved: vec![],
                        subgoal_certs: vec![],
                        counterexample: Some(format_assignment(&ce.assignment)),
                        refuted_subgoal_idx: None,
                        cert: None,
                        elapsed_ms: start.elapsed().as_millis(),
                        error: None,
                    };
                }
                if let Some(cert) = crate::buffalo::prove_via_buffalo_way(&prob, false, limits)
                    && verify_proof(&prob, &cert, limits).is_ok()
                {
                    return StepResponse::solved(cert, start);
                }
                if let Some(cert) = crate::buffalo::prove_via_buffalo_way(&prob, true, limits)
                    && verify_proof(&prob, &cert, limits).is_ok()
                {
                    return StepResponse::solved(cert, start);
                }
            }

            // Fast-path for `Substitute(prod_one_param)`:
            // if `prod_one_poly` (cleared minimal-degree polynomial) closes immediately via fast leaf, return `solved`!
            if try_fast_leaf
                && matches!(
                    &action,
                    StepAction::Substitute { kind, .. } if kind == "prod_one_param"
                )
                && let Some((poly_sub, _, _, _)) =
                    crate::subst::step_build_prod_one(&prob, true, limits)
            {
                let fast_cfg = if minimal_leaf {
                    ProverConfig {
                        max_counterexample_samples: 0,
                        max_multiplier_degree: 1,
                        max_sos_degree: 4,
                        max_sos_vars: 4,
                        max_multistep_depth: 0,
                        ..Default::default()
                    }
                } else {
                    ProverConfig {
                        max_counterexample_samples: 0,
                        max_multiplier_degree: 1,
                        max_sos_degree: 6,
                        max_sos_vars: 5,
                        max_multistep_depth: 0,
                        ..Default::default()
                    }
                };
                let outcome = if minimal_leaf {
                    crate::MinimalLeafStrategy.solve(&poly_sub, &fast_cfg)
                } else {
                    BaselineStrategy.solve(&poly_sub, &fast_cfg)
                };
                if let SolveOutcome::Proved(c_sub) = outcome
                    && let Some(full) =
                        crate::subst::step_compose_prod_one(&prob, true, &c_sub, limits)
                    && verify_proof(&prob, &full, limits).is_ok()
                {
                    return StepResponse::solved(full, start);
                }
            }

            let reduction = match Reduction::plan(&prob, &action) {
                Ok(s) => s,
                Err(e) => return StepResponse::invalid(e, start),
            };
            let sub_probs = reduction.subgoals();
            if sub_probs.is_empty() {
                return StepResponse::invalid("action produced no subgoals", start);
            }

            // Pre-check vacuous branches on `CaseSplit` (e.g., `abs(a)` under `a > 0` makes `-a >= 0` vacuous).
            let mut subgoal_solved = vec![false; sub_probs.len()];
            let mut subgoal_certs: Vec<Option<ProofCert>> = vec![None; sub_probs.len()];
            if matches!(action, StepAction::CaseSplit { .. }) {
                for (idx, sp) in sub_probs.iter().enumerate() {
                    if let Some(vc) = crate::casesplit::prove_vacuous_branch(sp, limits)
                        && verify_proof(sp, &vc, limits).is_ok()
                    {
                        subgoal_solved[idx] = true;
                        subgoal_certs[idx] = Some(vc);
                    }
                }
            }

            // 1. Millisecond exact rational counterexample check on every non-vacuous subgoal.
            if check_counterexample {
                for (idx, sp) in sub_probs.iter().enumerate() {
                    if subgoal_solved[idx] {
                        continue;
                    }
                    if let Some(ce) = find_counterexample(sp, ce_samples) {
                        return StepResponse {
                            ok: true,
                            status: "refuted".to_string(),
                            bound_constants: vec![],
                            subgoals: sub_probs.iter().map(StepProblem::from_problem).collect(),
                            subgoal_solved: vec![false; sub_probs.len()],
                            subgoal_certs: vec![None; sub_probs.len()],
                            counterexample: Some(format_assignment(&ce.assignment)),
                            refuted_subgoal_idx: Some(idx),
                            cert: None,
                            elapsed_ms: start.elapsed().as_millis(),
                            error: None,
                        };
                    }
                }
            }

            // 2. Fast deterministic leaf solver on each unsolved subgoal.
            if try_fast_leaf {
                let fast_cfg = if minimal_leaf {
                    ProverConfig {
                        max_counterexample_samples: 0,
                        max_multiplier_degree: 1,
                        max_sos_degree: 4,
                        max_sos_vars: 4,
                        max_multistep_depth: 0,
                        ..Default::default()
                    }
                } else {
                    ProverConfig {
                        max_counterexample_samples: 0,
                        max_multiplier_degree: 1,
                        max_sos_degree: 6,
                        max_sos_vars: 5,
                        max_multistep_depth: 0,
                        ..Default::default()
                    }
                };
                for (idx, sp) in sub_probs.iter().enumerate() {
                    if subgoal_solved[idx] {
                        continue;
                    }
                    let prefer_no_homog = matches!(
                        action,
                        StepAction::AddLemma { .. }
                            | StepAction::Substitute { .. }
                            | StepAction::Homogenize { .. }
                    );
                    if prefer_no_homog
                        && let Some(cert) = crate::sos::prove_inequality_sos_no_homog(
                            sp,
                            1,
                            fast_cfg.max_sos_degree,
                            fast_cfg.max_sos_vars,
                            limits,
                        )
                        && verify_proof(sp, &cert, limits).is_ok()
                    {
                        subgoal_solved[idx] = true;
                        subgoal_certs[idx] = Some(cert);
                        continue;
                    }
                    let outcome = if minimal_leaf {
                        crate::MinimalLeafStrategy.solve(sp, &fast_cfg)
                    } else {
                        BaselineStrategy.solve(sp, &fast_cfg)
                    };
                    if let SolveOutcome::Proved(cert) = outcome
                        && verify_proof(sp, &cert, limits).is_ok()
                    {
                        subgoal_solved[idx] = true;
                        subgoal_certs[idx] = Some(cert);
                    }
                }
                if matches!(action, StepAction::InsertBridge { .. })
                    && subgoal_certs.len() == 2
                    && let (Some(c0), Some(c1)) = (&subgoal_certs[0], &subgoal_certs[1])
                    && c0.homogenization != c1.homogenization
                {
                    for idx in 0..2 {
                        if subgoal_certs[idx]
                            .as_ref()
                            .is_some_and(|c| c.homogenization.is_some())
                            && let Some(flat) = crate::sos::prove_inequality_sos_no_homog(
                                &sub_probs[idx],
                                1,
                                6,
                                5,
                                limits,
                            )
                            && verify_proof(&sub_probs[idx], &flat, limits).is_ok()
                        {
                            subgoal_certs[idx] = Some(flat);
                        }
                    }
                }
            }

            // 3. If every subgoal was closed by the fast leaf solver, compose & verify immediately!
            let mut compose_err = None;
            if !sub_probs.is_empty() && subgoal_solved.iter().all(|&b| b) {
                let certs: Vec<ProofCert> =
                    subgoal_certs.iter().filter_map(|c| c.clone()).collect();
                match reduction.compose(&certs, limits) {
                    Ok(full_cert) => {
                        return StepResponse {
                            ok: true,
                            status: "solved".to_string(),
                            bound_constants: vec![],
                            subgoals: sub_probs.iter().map(StepProblem::from_problem).collect(),
                            subgoal_solved,
                            subgoal_certs,
                            counterexample: None,
                            refuted_subgoal_idx: None,
                            cert: Some(full_cert),
                            elapsed_ms: start.elapsed().as_millis(),
                            error: None,
                        };
                    }
                    Err(e) => compose_err = Some(e),
                }
            }

            StepResponse {
                ok: true,
                status: "subgoals".to_string(),
                bound_constants: vec![],
                subgoals: sub_probs.iter().map(StepProblem::from_problem).collect(),
                subgoal_solved,
                subgoal_certs,
                counterexample: None,
                refuted_subgoal_idx: None,
                cert: None,
                elapsed_ms: start.elapsed().as_millis(),
                error: compose_err,
            }
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used)]
mod tests {
    use super::*;

    #[test]
    fn reduction_rejects_invalid_children_before_relocation() {
        let p = Problem {
            variables: vec!["x".into()],
            assumptions: vec![],
            goal: parse_relation("x^2+1 >= 0").unwrap(),
        };
        let action = StepAction::InsertBridge { expr: "1".into() };
        let plan = Reduction::plan(&p, &action).unwrap();
        let limits = PolyLimits::default();
        let mut children = Vec::new();
        for sub in plan.subgoals() {
            let SolveOutcome::Proved(cert) = BaselineStrategy.solve(sub, &ProverConfig::default())
            else {
                panic!("missing child")
            };
            children.push(cert);
        }
        plan.compose(&children, limits).unwrap();
        children.swap(0, 1);
        assert!(
            plan.compose(&children, limits)
                .unwrap_err()
                .contains("child 0")
        );
        children[0].conclusion = usize::MAX;
        assert!(plan.compose(&children, limits).is_err());
        assert!(plan.compose(&children[..1], limits).is_err());
    }

    fn assert_minimal_step_solves(prob: &StepProblem, action: StepAction) -> ProofCert {
        let resp = handle_step_request(StepRequest::Step {
            problem: prob.clone(),
            action,
            check_counterexample: true,
            try_fast_leaf: true,
            ce_samples: 256,
            minimal_leaf: true,
        });
        assert!(
            resp.ok && resp.status == "solved",
            "expected solved, got status={} ok={} subgoals={:?} err={:?}",
            resp.status,
            resp.ok,
            resp.subgoals,
            resp.error
        );
        let cert = resp.cert.expect("missing cert");
        verify_proof(&prob.to_problem().unwrap(), &cert, PolyLimits::default())
            .expect("must pass independent L0 verify");
        cert
    }

    #[test]
    fn step_env_insert_bridge_solves_and_verifies_l0() {
        let prob = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec!["a >= 0".into(), "b >= 0".into(), "c >= 0".into()],
            goal: "a^2 + b^2 + c^2 + 3 >= 2*a + 2*b + 2*c".into(),
            bound_constant: None,
        };
        assert_minimal_step_solves(
            &prob,
            StepAction::InsertBridge {
                expr: "(a^2 + 1) + (b^2 + 1) + (c^2 + 1)".into(),
            },
        );
    }

    #[test]
    fn step_env_refutes_false_bridge_with_exact_rational_counterexample() {
        let prob = StepProblem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec!["a > 0".into(), "b > 0".into()],
            goal: "a^2 + b^2 >= 2*a*b".into(),
            bound_constant: None,
        };
        let resp = handle_step_request(StepRequest::Step {
            problem: prob,
            action: StepAction::InsertBridge {
                expr: "3*a*b".into(),
            },
            check_counterexample: true,
            try_fast_leaf: true,
            ce_samples: 256,
            minimal_leaf: true,
        });
        assert!(resp.ok);
        assert_eq!(resp.status, "refuted");
        assert_eq!(resp.refuted_subgoal_idx, Some(0));
        assert!(resp.counterexample.is_some());
    }

    #[test]
    fn step_env_add_lemma_cut_composes_pure_l0() {
        let prob = StepProblem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec!["a >= 0".into(), "b >= 0".into()],
            goal: "a^2 + b^2 + 1 >= 2*a*b".into(),
            bound_constant: None,
        };
        assert_minimal_step_solves(
            &prob,
            StepAction::AddLemma {
                lemma: "a^2 + b^2 >= 2*a*b".into(),
            },
        );
    }

    #[test]
    fn step_env_case_split_and_abs_compose_pure_l0() {
        let prob = StepProblem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec!["a > 0".into()],
            goal: "abs(a - b) + b >= a".into(),
            bound_constant: None,
        };
        assert_minimal_step_solves(
            &prob,
            StepAction::CaseSplit {
                expr: "a - b".into(),
            },
        );
    }

    #[test]
    fn step_env_ravi_subst_minimal_leaf_l0() {
        // Requires positive-orthant weights rx > 0, ry > 0, rz > 0 after Ravi substitution!
        let prob = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec!["a + b > c".into(), "b + c > a".into(), "c + a > b".into()],
            goal: "a^2*(b + c - a) + b^2*(c + a - b) + c^2*(a + b - c) <= 3*a*b*c".into(),
            bound_constant: None,
        };
        assert_minimal_step_solves(
            &prob,
            StepAction::Substitute {
                kind: "ravi".into(),
                order: None,
                scales: None,
            },
        );
    }

    #[test]
    fn step_env_two_step_homogenize_then_titu_nesbitt_minimal_leaf() {
        // Exact 2-step example: a+b+c = 1 |- a/(1-a) + b/(1-b) + c/(1-c) >= 3/2
        let prob = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                "a > 0".into(),
                "b > 0".into(),
                "c > 0".into(),
                "a + b + c = 1".into(),
            ],
            goal: "a/(1 - a) + b/(1 - b) + c/(1 - c) >= 3/2".into(),
            bound_constant: None,
        };
        // Step 1: Homogenize -> produces unconstrained Nesbitt `a/(b+c) + b/(c+a) + c/(a+b) >= 3/2`
        let act1 = StepAction::Homogenize { expr: None };
        let r1 = handle_step_request(StepRequest::Step {
            problem: prob.clone(),
            action: act1.clone(),
            check_counterexample: true,
            try_fast_leaf: true,
            ce_samples: 256,
            minimal_leaf: true,
        });
        assert!(r1.ok);
        if r1.status == "solved" {
            verify_proof(
                &prob.to_problem().unwrap(),
                r1.cert.as_ref().unwrap(),
                PolyLimits::default(),
            )
            .unwrap();
        } else {
            assert_eq!(r1.status, "subgoals");
            assert_eq!(r1.subgoals.len(), 1);
            // Step 2: CauchyHolder(titu) on the homogenized subgoal!
            let c_sub = assert_minimal_step_solves(
                &r1.subgoals[0],
                StepAction::CauchyHolder {
                    kind: "titu".into(),
                    weights: Some(vec!["a".into(), "b".into(), "c".into()]),
                },
            );
            // Compose Step 1 + Step 2!
            let comp = handle_step_request(StepRequest::Compose {
                problem: prob.clone(),
                action: act1,
                child_certs: vec![c_sub],
            });
            assert!(comp.ok && comp.status == "solved", "err: {:?}", comp.error);
            verify_proof(
                &prob.to_problem().unwrap(),
                comp.cert.as_ref().unwrap(),
                PolyLimits::default(),
            )
            .unwrap();
        }
    }

    #[test]
    fn step_env_imo_2001_p2_holder_minimal_leaf() {
        let prob = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
            goal: "a/sqrt(a^2 + 8*b*c) + b/sqrt(b^2 + 8*c*a) + c/sqrt(c^2 + 8*a*b) >= 1".into(),
            bound_constant: None,
        };
        assert_minimal_step_solves(
            &prob,
            StepAction::CauchyHolder {
                kind: "recip_radical_holder".into(),
                weights: None,
            },
        );
    }

    #[test]
    fn step_env_sum_bound_tangent_and_term_bound_minimal_leaf() {
        // 1. Tangent line on 4 variables!
        let p_tan = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into(), "d".into()],
            assumptions: vec![
                "a > 0".into(),
                "b > 0".into(),
                "c > 0".into(),
                "d > 0".into(),
                "a + b + c + d = 4".into(),
            ],
            goal: "1/(1 + a^2) + 1/(1 + b^2) + 1/(1 + c^2) + 1/(1 + d^2) >= 2".into(),
            bound_constant: None,
        };
        assert_minimal_step_solves(
            &p_tan,
            StepAction::SumBound {
                kind: "tangent".into(),
                bound: None,
            },
        );

        // 2. 2-step `AddLemma` + `SumBound(term_bound)` replacing 160-line hardcoded patch!
        // Given `a*b + b*c + c*a = 3`, prove `sum 1/(1 + a^2*(b+c)) <= 1/(a*b*c)`:
        let p_patch = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                "a > 0".into(),
                "b > 0".into(),
                "c > 0".into(),
                "a*b + b*c + c*a = 3".into(),
            ],
            goal: "1/(1 + a^2*(b + c)) + 1/(1 + b^2*(c + a)) + 1/(1 + c^2*(a + b)) <= 1/(a*b*c)"
                .into(),
            bound_constant: None,
        };
        let act_lem = StepAction::AddLemma {
            lemma: "1 >= a*b*c".into(),
        };
        let r_lem = handle_step_request(StepRequest::Step {
            problem: p_patch.clone(),
            action: act_lem.clone(),
            check_counterexample: true,
            try_fast_leaf: false,
            ce_samples: 128,
            minimal_leaf: true,
        });
        assert_eq!(r_lem.subgoals.len(), 2);
        // Subgoal 0 (`1 >= a*b*c` under `ab+bc+ca=3`): degree-2 lift (`1 >= a^2*b^2*c^2` via PowerLift(2) + CallLeafSolver(6))!
        let r_sq = handle_step_request(StepRequest::Step {
            problem: r_lem.subgoals[0].clone(),
            action: StepAction::PowerLift { degree: 2 },
            check_counterexample: false,
            try_fast_leaf: false,
            ce_samples: 0,
            minimal_leaf: true,
        });
        let c_sq_leaf = assert_minimal_step_solves(
            &r_sq.subgoals[0],
            StepAction::CallLeafSolver {
                max_sos_degree: 6,
                max_multistep_depth: 0,
            },
        );
        let c_lem0 = handle_step_request(StepRequest::Compose {
            problem: r_lem.subgoals[0].clone(),
            action: StepAction::PowerLift { degree: 2 },
            child_certs: vec![c_sq_leaf],
        })
        .cert
        .unwrap();
        // Subgoal 1: `SumBound(term_bound, "1/(3*a)")` closes in 1 step on MinimalLeafStrategy!
        let c_lem1 = assert_minimal_step_solves(
            &r_lem.subgoals[1],
            StepAction::SumBound {
                kind: "term_bound".into(),
                bound: Some("1/(3*a)".into()),
            },
        );
        let full = handle_step_request(StepRequest::Compose {
            problem: p_patch.clone(),
            action: act_lem,
            child_certs: vec![c_lem0, c_lem1],
        });
        assert!(full.ok && full.status == "solved", "err: {:?}", full.error);
        verify_proof(
            &p_patch.to_problem().unwrap(),
            full.cert.as_ref().unwrap(),
            PolyLimits::default(),
        )
        .unwrap();
    }

    #[test]
    fn step_env_prod_bound_and_substitutions_minimal_leaf() {
        // 1. ProdBound(factor_amgm)
        let p_prod = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
            goal: "(a + b)*(b + c)*(c + a) >= 8*a*b*c".into(),
            bound_constant: None,
        };
        assert_minimal_step_solves(
            &p_prod,
            StepAction::ProdBound {
                kind: "factor_amgm".into(),
            },
        );

        // 2a. 1-step Substitute(even_power) on degree-6 symmetric `x^6 + y^6 + z^6 >= 3*x^2*y^2*z^2`!
        let p_deg6 = StepProblem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![],
            goal: "x^6 + y^6 + z^6 >= 3*x^2*y^2*z^2".into(),
            bound_constant: None,
        };
        assert_minimal_step_solves(
            &p_deg6,
            StepAction::Substitute {
                kind: "even_power".into(),
                order: None,
                scales: None,
            },
        );

        // 2b. 2-step Substitute(even_power) + Substitute(buffalo) on Motzkin's famous non-SOS polynomial!
        let p_motz = StepProblem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![],
            goal: "x^4*y^2 + x^2*y^4 + z^6 >= 3*x^2*y^2*z^2".into(),
            bound_constant: None,
        };
        let act_ev = StepAction::Substitute {
            kind: "even_power".into(),
            order: None,
            scales: None,
        };
        let r_ev = handle_step_request(StepRequest::Step {
            problem: p_motz.clone(),
            action: act_ev.clone(),
            check_counterexample: true,
            try_fast_leaf: false,
            ce_samples: 128,
            minimal_leaf: true,
        });
        assert_eq!(r_ev.subgoals.len(), 1);
        let c_motz_sub = assert_minimal_step_solves(
            &r_ev.subgoals[0],
            StepAction::Substitute {
                kind: "buffalo".into(),
                order: None,
                scales: None,
            },
        );
        let comp_motz = handle_step_request(StepRequest::Compose {
            problem: p_motz.clone(),
            action: act_ev,
            child_certs: vec![c_motz_sub],
        });
        assert!(
            comp_motz.ok && comp_motz.status == "solved",
            "err: {:?}",
            comp_motz.error
        );
        verify_proof(
            &p_motz.to_problem().unwrap(),
            comp_motz.cert.as_ref().unwrap(),
            PolyLimits::default(),
        )
        .unwrap();

        // 2c. 2-step Substitute(recip) + Homogenize on `1/a + 1/b + 1/c = 3 |- 1/a^2 + 1/b^2 + 1/c^2 >= 3`!
        let p_rc = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                "a > 0".into(),
                "b > 0".into(),
                "c > 0".into(),
                "1/a + 1/b + 1/c = 3".into(),
            ],
            goal: "1/a^2 + 1/b^2 + 1/c^2 >= 3".into(),
            bound_constant: None,
        };
        let act_rc = StepAction::Substitute {
            kind: "recip".into(),
            order: None,
            scales: None,
        };
        let r_rc = handle_step_request(StepRequest::Step {
            problem: p_rc.clone(),
            action: act_rc.clone(),
            check_counterexample: true,
            try_fast_leaf: false,
            ce_samples: 128,
            minimal_leaf: true,
        });
        assert_eq!(r_rc.subgoals.len(), 1);
        let c_rc_sub =
            assert_minimal_step_solves(&r_rc.subgoals[0], StepAction::Homogenize { expr: None });
        let comp_rc = handle_step_request(StepRequest::Compose {
            problem: p_rc.clone(),
            action: act_rc,
            child_certs: vec![c_rc_sub],
        });
        assert!(
            comp_rc.ok && comp_rc.status == "solved",
            "err: {:?}",
            comp_rc.error
        );
        verify_proof(
            &p_rc.to_problem().unwrap(),
            comp_rc.cert.as_ref().unwrap(),
            PolyLimits::default(),
        )
        .unwrap();

        // 3a. 1-step Substitute(prod_one_param) on `a*b*c = 1 |- a + b + c >= 3`!
        let p_p1_fast = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                "a > 0".into(),
                "b > 0".into(),
                "c > 0".into(),
                "a*b*c = 1".into(),
            ],
            goal: "a + b + c >= 3".into(),
            bound_constant: None,
        };
        assert_minimal_step_solves(
            &p_p1_fast,
            StepAction::Substitute {
                kind: "prod_one_param".into(),
                order: None,
                scales: None,
            },
        );

        // 3b. 2-step Substitute(prod_one_poly) + Substitute(buffalo) on degree-6 `a*b*c = 1 |- a^2 + b^2 + c^2 >= a + b + c`!
        let p_p1 = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                "a > 0".into(),
                "b > 0".into(),
                "c > 0".into(),
                "a*b*c = 1".into(),
            ],
            goal: "a^2 + b^2 + c^2 >= a + b + c".into(),
            bound_constant: None,
        };
        let act_p1 = StepAction::Substitute {
            kind: "prod_one_poly".into(),
            order: None,
            scales: None,
        };
        let r_p1 = handle_step_request(StepRequest::Step {
            problem: p_p1.clone(),
            action: act_p1.clone(),
            check_counterexample: true,
            try_fast_leaf: false,
            ce_samples: 128,
            minimal_leaf: true,
        });
        assert_eq!(r_p1.subgoals.len(), 1);
        let c_p1_sub = assert_minimal_step_solves(
            &r_p1.subgoals[0],
            StepAction::Substitute {
                kind: "buffalo".into(),
                order: None,
                scales: None,
            },
        );
        let comp_p1 = handle_step_request(StepRequest::Compose {
            problem: p_p1.clone(),
            action: act_p1,
            child_certs: vec![c_p1_sub],
        });
        assert!(
            comp_p1.ok && comp_p1.status == "solved",
            "err: {:?}",
            comp_p1.error
        );
        verify_proof(
            &p_p1.to_problem().unwrap(),
            comp_p1.cert.as_ref().unwrap(),
            PolyLimits::default(),
        )
        .unwrap();

        // 4. Substitute(sqrt_var) + CauchyHolder(titu) 2-step!
        let p_sq = StepProblem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec!["a > 0".into(), "b > 0".into(), "c > 0".into()],
            goal: "a/(sqrt(b) + sqrt(c)) + b/(sqrt(c) + sqrt(a)) + c/(sqrt(a) + sqrt(b)) >= (sqrt(a) + sqrt(b) + sqrt(c))/2".into(),
        bound_constant: None,
};
        let act_sq = StepAction::Substitute {
            kind: "sqrt_var".into(),
            order: None,
            scales: None,
        };
        let r_sq = handle_step_request(StepRequest::Step {
            problem: p_sq.clone(),
            action: act_sq.clone(),
            check_counterexample: true,
            try_fast_leaf: true,
            ce_samples: 128,
            minimal_leaf: true,
        });
        assert!(r_sq.ok);
        if r_sq.status != "solved" {
            let c_titu = assert_minimal_step_solves(
                &r_sq.subgoals[0],
                StepAction::CauchyHolder {
                    kind: "titu".into(),
                    weights: None,
                },
            );
            let comp = handle_step_request(StepRequest::Compose {
                problem: p_sq.clone(),
                action: act_sq,
                child_certs: vec![c_titu],
            });
            assert!(comp.ok && comp.status == "solved", "err: {:?}", comp.error);
        }
    }
}
