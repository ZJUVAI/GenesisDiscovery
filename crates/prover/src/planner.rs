//! Bounded AND-OR search. All child proofs are checked before composition.
//! No cached result crosses an ordered assumption scope.
use crate::{ProverConfig, StepAction, exact, search, sos, step_env::Reduction, subst};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation, Requirement};
use num_rational::BigRational as Q;
use proof::{CertBuilder, Sign};
use std::collections::BTreeSet;
use verify::{L0Rule, Problem, ProofCert};

#[derive(Clone, Debug)]
pub struct SearchBudget {
    pub depth: u8,
    pub width: usize,
    pub states: usize,
    pub views: usize,
    pub multipliers: usize,
    pub regions: usize,
    pub box_depth: u8,
}
impl Default for SearchBudget {
    fn default() -> Self {
        Self {
            depth: 4,
            width: 8,
            states: 128,
            views: 8,
            multipliers: 12,
            regions: 256,
            box_depth: 12,
        }
    }
}

#[derive(Default, Clone, Debug, serde::Serialize)]
pub struct Statistics {
    pub states: usize,
    pub hits: usize,
    pub generated: usize,
    pub regions: usize,
    pub leaf_calls: usize,
    pub rejected: usize,
    pub path: Vec<String>,
}

/// Per-problem options. The CLI also accepts a comma-separated V5_DISABLE list.
#[derive(Default, Clone)]
pub struct Options {
    pub budget: SearchBudget,
    pub disabled: BTreeSet<String>,
}
impl Options {
    pub fn from_env() -> Self {
        Self {
            disabled: std::env::var("V5_DISABLE")
                .unwrap_or_default()
                .split(',')
                .map(|s| s.trim().to_owned())
                .collect(),
            ..Self::default()
        }
    }
    pub(crate) fn enabled(&self, name: &str) -> bool {
        !self.disabled.contains("all") && !self.disabled.contains(name)
    }
}

pub struct MathContext<'a> {
    pub problem: &'a Problem,
    pub requirements: BTreeSet<Requirement>,
    pub facts: CertBuilder,
}
impl<'a> MathContext<'a> {
    pub fn new(p: &'a Problem) -> Self {
        let mut facts = CertBuilder::new(PolyLimits::default());
        facts.seed_assumptions(p);
        let requirements = p
            .assumptions
            .iter()
            .chain([&p.goal])
            .flat_map(|r| [&r.lhs, &r.rhs])
            .flat_map(Expr::requirements)
            .collect();
        Self {
            problem: p,
            requirements,
            facts,
        }
    }
}

pub struct ProofState<'a> {
    pub context: MathContext<'a>,
    pub delta: Expr,
    pub depth: u8,
}

pub trait Transformation {
    fn generate(&self, state: &ProofState<'_>, budget: &SearchBudget) -> Vec<StepAction>;
}
struct Split;
impl Transformation for Split {
    fn generate(&self, s: &ProofState<'_>, budget: &SearchBudget) -> Vec<StepAction> {
        let p = s.context.problem;
        let mut choices = Vec::new();
        if s.depth == 0
            && s.delta.free_vars().len() <= 3
            && p.assumptions.iter().any(|a| {
                matches!(a.op, RelOp::Le | RelOp::Ge | RelOp::Gt | RelOp::Lt)
                    && [&a.lhs, &a.rhs].iter().any(|e| {
                        Poly::from_expr(e, s.context.facts.limits).is_ok_and(|q| q.degree() > 1)
                    })
            })
        {
            choices.push(s.delta.clone())
        }
        for e in [&p.goal.lhs, &p.goal.rhs] {
            if let Expr::Mul(a, b) = e {
                choices.extend([*a.clone(), *b.clone()])
            }
            choices.extend(e.denominators());
        }
        choices.extend(
            p.variables
                .iter()
                .filter(|x| !s.context.facts.nonneg_steps.contains_key(&Poly::var(*x)))
                .map(Expr::var),
        );
        let lim = s.context.facts.limits;
        let mut seen = BTreeSet::new();
        choices
            .into_iter()
            .filter(|e| {
                Poly::from_expr(e, lim).is_ok_and(|q| {
                    q.degree() > 0
                        && q.degree() <= 3
                        && q.num_terms() <= 8
                        && !s.context.facts.nonneg_steps.contains_key(&q)
                        && !s.context.facts.nonneg_steps.contains_key(&q.neg())
                        && seen.insert(q)
                })
            })
            .take(budget.width)
            .map(|e| StepAction::CaseSplit {
                expr: e.to_string(),
            })
            .collect()
    }
}

struct Planner<'a> {
    cfg: &'a ProverConfig,
    opt: &'a Options,
    stats: Statistics,
    solved: Vec<(Problem, ProofCert)>,
    failed: Vec<(Problem, u8)>,
    active: Vec<Problem>,
    norm: expr::ExpressionPool,
}

fn delta(p: &Problem) -> Option<Expr> {
    let (a, b) = match p.goal.op {
        RelOp::Ge => (&p.goal.lhs, &p.goal.rhs),
        RelOp::Le => (&p.goal.rhs, &p.goal.lhs),
        _ => return None,
    };
    Some(if b == &Expr::int(0) {
        a.clone()
    } else {
        Expr::mk_sub(a.clone(), b.clone())
    })
}

fn scaled(
    p: &Problem,
    delta: &Expr,
    factor: Expr,
    cfg: &ProverConfig,
    even: bool,
) -> Option<ProofCert> {
    let lim = PolyLimits::default();
    let child = Problem {
        goal: Relation {
            lhs: Expr::mk_mul(factor.clone(), delta.clone()),
            rhs: Expr::int(0),
            op: RelOp::Ge,
        },
        ..p.clone()
    };
    let mut cert = if even {
        subst::prove_via_even_power_subst(&child, 0, cfg.max_sos_degree, cfg.max_sos_vars, lim)
    } else {
        sos::prove_inequality_sos_no_homog(&child, 0, cfg.max_sos_degree, cfg.max_sos_vars, lim)
    }?;
    child.check_proof(&cert, lim).ok()?;
    if cert.case_split.is_some() || cert.homogenization.is_some() {
        return None;
    }
    let mut quotient = delta.clone();
    for r in &cert.radical_lifts {
        quotient = quotient.replace_frac_power(&r.radicand, r.degree, &r.var)
    }
    let mut b = CertBuilder::new(lim);
    b.steps = std::mem::take(&mut cert.steps);
    b.seed_assumptions(p);
    let pos = b.sign(&factor, Sign::Positive)?;
    cert.conclusion = b.push_step(L0Rule::DivPosFactor {
        product_step: cert.conclusion,
        pos_factor_step: pos,
        quotient,
    });
    cert.steps = b.steps;
    p.check_proof(&cert, lim).ok()?;
    Some(cert)
}

impl Planner<'_> {
    fn visit(&mut self, p: &Problem, depth: u8) -> Option<ProofCert> {
        if search::deadline_exceeded() || self.stats.states >= self.opt.budget.states {
            return None;
        }
        if let Some((_, cert)) = self.solved.iter().find(|(q, _)| q == p) {
            self.stats.hits += 1;
            return Some(cert.clone());
        }
        if self.active.contains(p) || self.failed.iter().any(|(q, d)| q == p && *d <= depth) {
            return None;
        }
        self.stats.states += 1;
        self.active.push(p.clone());
        let result = self.expand(p, depth);
        self.active.pop();
        if let Some(c) = result {
            if p.check_proof(&c, PolyLimits::default()).is_ok() {
                self.solved.push((p.clone(), c.clone()));
                return Some(c);
            }
            self.stats.rejected += 1;
        }
        self.failed.push((p.clone(), depth));
        None
    }

    fn expand(&mut self, p: &Problem, depth: u8) -> Option<ProofCert> {
        let lim = PolyLimits::default();
        let d = delta(p)?;
        let st = ProofState {
            context: MathContext::new(p),
            delta: d.clone(),
            depth,
        };
        if depth > 0
            && let Some(c) = proof::prove_order_cert(p, lim)
                .or_else(|| crate::casesplit::prove_vacuous_branch(p, lim))
        {
            return Some(c);
        }
        if self.opt.enabled("exact")
            && let Some(c) = exact::prove(p, self.opt.enabled("boxes"), self.opt.enabled("ideal"))
        {
            self.stats.path.push("exact".into());
            return Some(c);
        }
        if self.opt.enabled("roots")
            && d.has_radicals()
            && let Some(c) = exact::radical_comparison(p)
        {
            self.stats.path.push("root_comparison".into());
            return Some(c);
        }
        let poly = self.norm.polynomial(&d, expr::Shape::Scalar).ok()?;
        if depth == 0
            && let Some(c) = self.views(&st, poly.as_deref())
        {
            return Some(c);
        }
        if depth >= self.opt.budget.depth.min(6) || p.variables.len() > 4 {
            return None;
        }
        if depth == 0 && self.opt.enabled("transform") {
            let mut moves = Vec::new();
            if d.has_radicals() {
                moves.push(StepAction::PowerLift { degree: 2 });
                moves.push(StepAction::Substitute {
                    kind: "sqrt_var".into(),
                    order: None,
                    scales: None,
                });
            }
            if !d.denominators().is_empty() {
                moves.push(StepAction::CauchyHolder {
                    kind: "titu".into(),
                    weights: None,
                });
                moves.push(StepAction::Substitute {
                    kind: "recip".into(),
                    order: None,
                    scales: None,
                });
            }
            if !st.context.facts.eq_steps.is_empty() {
                moves.push(StepAction::Homogenize { expr: None })
            }
            if let Some(c) = self.compose(p, depth, moves) {
                return Some(c);
            }
        }
        if !self.opt.enabled("split") {
            return None;
        }
        // The canceled numerator is only a search hint. Every branch keeps
        // the original rational goal and must prove all denominator guards.
        let poly = poly.or_else(|| {
            if depth != 0 || d.denominators().is_empty() {
                return None;
            }
            let view = algebra::RationalView::from_expr(&d, lim)?;
            if !view.requirements.is_subset(&st.context.requirements) {
                return None;
            }
            Some(std::sync::Arc::new(view.numerator))
        })?;
        if poly.degree() > 8 || poly.num_terms() > 32 {
            return None;
        }
        if depth > 0
            && depth <= 2
            && p.variables.len() <= 3
            && poly.degree() <= 4
            && self.stats.leaf_calls < 3
        {
            self.stats.leaf_calls += 1;
            if let Some(c) = search::leaf(p, 0, 4, 3, lim) {
                return Some(c);
            }
        }
        let mut actions = Vec::new();
        if self.opt.enabled("boxes")
            && depth < self.opt.budget.box_depth
            && self.stats.regions < self.opt.budget.regions
        {
            let ranges = d.free_vars().into_iter().filter_map(|v| {
                let (a, b) = exact::bounds(&st.context.facts, &v)?;
                if a >= b {
                    return None;
                }
                let mid = algebra::critical_split(&poly, &v, &a, &b)
                    .unwrap_or_else(|| (&a + &b) / Q::from_integer(2.into()));
                Some((&b - &a, v, mid))
            });
            if let Some((_, v, mid)) = ranges.max() {
                actions.push(StepAction::CaseSplit {
                    expr: Expr::mk_sub(Expr::var(v), Expr::Num(mid)).to_string(),
                });
                self.stats.regions += 1;
            }
        }
        if depth == 0
            && self.opt.enabled("bridge")
            && p.goal.lhs.free_vars().is_disjoint(&p.goal.rhs.free_vars())
            && !p.goal.lhs.free_vars().is_empty()
            && !p.goal.rhs.free_vars().is_empty()
        {
            actions.push(StepAction::InsertBridge { expr: "0".into() });
        }
        if depth == 0 || poly.degree() <= 2 {
            actions.extend(Split.generate(&st, &self.opt.budget))
        }
        self.compose(p, depth, actions)
    }

    fn compose(&mut self, p: &Problem, depth: u8, actions: Vec<StepAction>) -> Option<ProofCert> {
        let lim = PolyLimits::default();
        for action in actions.into_iter().take(self.opt.budget.width) {
            if search::deadline_exceeded() || self.stats.states >= self.opt.budget.states {
                break;
            }
            let Ok(plan) = Reduction::plan(p, &action) else {
                continue;
            };
            if plan.subgoals().is_empty() {
                continue;
            }
            self.stats.generated += plan.subgoals().len();
            let checkpoint = self.stats.path.len();
            if let Some(certs) = plan
                .subgoals()
                .iter()
                .map(|q| self.visit(q, depth + 1))
                .collect::<Option<Vec<_>>>()
                && let Ok(c) = plan.compose(&certs, lim)
            {
                self.stats.path.push(
                    match action {
                        StepAction::CaseSplit { .. } => "split",
                        StepAction::InsertBridge { .. } => "bridge",
                        StepAction::PowerLift { .. } => "power",
                        StepAction::Substitute { .. } => "substitute",
                        StepAction::Homogenize { .. } => "homogenize",
                        _ => "cauchy",
                    }
                    .into(),
                );
                return Some(c);
            }
            self.stats.path.truncate(checkpoint);
        }
        None
    }

    fn views(&mut self, s: &ProofState<'_>, poly: Option<&Poly>) -> Option<ProofCert> {
        let p = s.context.problem;
        let lim = PolyLimits::default();
        let n = p.variables.len();
        if n == 0 || n > self.cfg.max_sos_vars || self.opt.budget.views == 0 {
            return None;
        }
        if self.opt.enabled("scale")
            && n <= 3
            && s.delta.denominators().is_empty()
            && (poly.is_some_and(|q| q.degree() <= 4 && q.num_terms() <= 20)
                || (s.delta.has_radicals()
                    && s.delta.sqrt_radicands().len() == 1
                    && s.delta.sqrt_radicands()[0].free_vars().is_empty()))
        {
            self.stats.leaf_calls += 1;
            if let Some(c) = scaled(p, &s.delta, Expr::int(2), self.cfg, false) {
                self.stats.path.push("scale".into());
                return Some(c);
            }
        }
        let q = poly?;
        if self.opt.enabled("newton")
            && q.degree() <= self.cfg.max_sos_degree
            && let Some(c) = exact::support(p, q)
        {
            self.stats.path.push("newton".into());
            return Some(c);
        }
        if !self.opt.enabled("multiplier")
            || n > 3
            || !p.assumptions.is_empty()
            || q.degree() > 8
            || q.num_terms() > 32
        {
            return None;
        }
        let even = q
            .terms()
            .keys()
            .all(|m| m.powers().values().all(|e| e % 2 == 0));
        if !even && q.degree() > 4 {
            return None;
        }
        let square = |x: Expr| Expr::mk_pow(x, Expr::int(2));
        let norm = p
            .variables
            .iter()
            .map(|v| square(Expr::var(v)))
            .fold(Expr::int(1), Expr::mk_add);
        let sum = p.variables.iter().map(Expr::var).reduce(Expr::mk_add)?;
        let candidates = [
            norm.clone(),
            Expr::mk_add(Expr::int(1), square(sum)),
            square(norm),
        ];
        for m in candidates.into_iter().take(
            self.opt
                .budget
                .multipliers
                .min(self.opt.budget.views.saturating_sub(1)),
        ) {
            if search::deadline_exceeded() {
                break;
            }
            if !even
                && q.degree() + Poly::from_expr(&m, lim).ok()?.degree() > self.cfg.max_sos_degree
            {
                continue;
            }
            self.stats.leaf_calls += 1;
            if let Some(c) = scaled(p, &s.delta, m, self.cfg, even) {
                self.stats.path.push("positive_multiplier".into());
                return Some(c);
            }
        }
        None
    }
}

pub fn prove(
    p: &Problem,
    cfg: &ProverConfig,
    options: &Options,
) -> (Option<ProofCert>, Statistics) {
    let _deadline = search::DeadlineGuard::enter(cfg.timeout);
    let mut planner = Planner {
        cfg,
        opt: options,
        stats: Statistics::default(),
        solved: vec![],
        failed: vec![],
        active: vec![],
        norm: expr::ExpressionPool::new(PolyLimits::default()),
    };
    let cert = if options.enabled("planner") {
        planner.visit(p, 0)
    } else {
        None
    };
    (cert, planner.stats)
}

pub(crate) fn fallback(p: &Problem, cfg: &ProverConfig, _lim: PolyLimits) -> Option<ProofCert> {
    let (cert, stats) = prove(p, cfg, &Options::from_env());
    crate::diagnostics::record(|e| {
        e.leaf_calls += stats.leaf_calls as u64;
        e.rejected += stats.rejected as u64;
        e.regions += stats.regions as u64;
        e.planner_proofs += u64::from(cert.is_some());
        e.states += stats.states as u64;
        e.generated += stats.generated as u64;
        e.hits += stats.hits as u64;
    });
    cert
}
