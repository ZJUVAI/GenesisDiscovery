//! Deterministic AND-OR search. Policies propose moves and cannot certify results.
use crate::{
    ProverConfig, SolveOutcome, StepAction, Strategy, partition,
    planner::{Generator, Options, SearchBudget, Statistics},
    search,
    step_env::Reduction,
};
use crate::{session::SearchSession, strategy::Decision};
use expr::{
    PolyLimits,
    logic::{Formula as F, Statement},
};
use proof::ir::{Builder, Expansion};
use std::time::Instant;
use verify::{CounterexampleCert, Problem, ProofCert};
use verify::{
    logic::{Certificate, Goal, Rule},
    partition::Verdict,
};

mod policy;
pub use policy::{Action, Policy, Registry, Standard, Theory};

/// Each result belongs to exactly one goal. Never store a child's counterexample
/// in the parent search state.
enum Resolution {
    Proof(usize),
    Refuted(Box<CounterexampleCert>),
    Partition(verify::partition::Partition, Verdict),
}
impl Resolution {
    fn proof(self) -> Option<usize> {
        if let Self::Proof(id) = self {
            Some(id)
        } else {
            None
        }
    }
}

/// Evidence for the exact scoped statement supplied to the policy.
pub enum Outcome {
    Proved(Certificate),
    Disproved(CounterexampleCert),
    Partition(verify::partition::Partition, Verdict),
    Unknown,
}

struct Run<'a> {
    config: ProverConfig,
    options: &'a Options,
    policy: &'a dyn Policy,
    session: &'a SearchSession,
    trace: Option<&'a mut Vec<search::Attempt>>,
    stats: Statistics,
    dag: Builder,
    active: Vec<Goal>,
    failed: std::collections::HashMap<Goal, u8>,
    norm: expr::ExpressionPool,
}
#[derive(Clone, Copy)]
enum Mode {
    Decide,
    Policy,
    Arithmetic { minimal: bool, root: bool },
    Transform(u8),
}
impl<'a> Run<'a> {
    fn new(
        config: &'a ProverConfig,
        options: &'a Options,
        policy: &'a dyn Policy,
        session: &'a SearchSession,
    ) -> Self {
        Self {
            config: config.clone(),
            options,
            policy,
            session,
            trace: None,
            stats: Statistics::default(),
            dag: Builder::default(),
            active: vec![],
            failed: Default::default(),
            norm: expr::ExpressionPool::new(PolyLimits::default()),
        }
    }
    fn visit(&mut self, g: Goal, depth: u8, mode: Mode) -> Option<Resolution> {
        let problem = g.arithmetic();
        self.traverse(g, problem.as_ref(), depth, mode)
    }
    // Arithmetic callers already have the exact input. Do not clone the
    // formula back into a second Problem for every recursive search.
    fn visit_problem(&mut self, p: &Problem, depth: u8, mode: Mode) -> Option<Resolution> {
        self.traverse(Goal::from_problem(p)?, Some(p), depth, mode)
    }
    fn traverse(
        &mut self,
        g: Goal,
        p: Option<&Problem>,
        depth: u8,
        mode: Mode,
    ) -> Option<Resolution> {
        let budget = &self.options.budget;
        if let Some(id) = self.dag.lookup(&g) {
            self.stats.hits += 1;
            return Some(Resolution::Proof(id));
        }
        if depth > budget.depth.min(48)
            || self.stats.states >= budget.states
            || self.active.contains(&g)
            || search::deadline_exceeded()
        {
            return None;
        }
        if let Mode::Transform(d) = mode
            && self.failed.get(&g).is_some_and(|old| *old <= d)
        {
            return None;
        }
        self.stats.states += 1;
        self.active.push(g.clone());
        let result = match mode {
            Mode::Decide => p.and_then(|p| {
                self.schedule(&g, p, depth, false, true).or_else(|| {
                    (p.variables.len() == 1)
                        .then(|| self.attempt(&g, Some(p), depth, Action::Partition))
                        .flatten()
                })
            }),
            Mode::Arithmetic { minimal, root } => {
                p.and_then(|p| self.schedule(&g, p, depth, minimal, root))
            }
            Mode::Transform(d) => p
                .and_then(|p| self.generate(&g, p, depth, d))
                .map(Resolution::Proof),
            Mode::Policy => self
                .policy
                .actions(&g)
                .into_iter()
                .take(budget.width)
                .find_map(|a| self.attempt(&g, p, depth, a)),
        };
        self.active.pop();
        if result.is_none()
            && let Mode::Transform(d) = mode
        {
            self.failed.insert(g, d);
        }
        result
    }
    fn schedule(
        &mut self,
        g: &Goal,
        p: &Problem,
        depth: u8,
        minimal: bool,
        root: bool,
    ) -> Option<Resolution> {
        search::schedule(p, minimal, root)
            .take_while(|_| !search::deadline_exceeded())
            .find_map(|a| self.attempt(g, Some(p), depth, a))
    }

    fn generate(&mut self, g: &Goal, p: &Problem, depth: u8, local: u8) -> Option<usize> {
        if !self.options.enabled("planner") {
            return None;
        }
        let mut generator = Generator {
            cfg: &self.config,
            opt: self.options,
            stats: &mut self.stats,
            norm: &mut self.norm,
            reductions: vec![],
        };
        if let Some(c) = generator.expand(p, local) {
            return self.dag.add(g.clone(), Rule::L0(Box::new(c)), vec![]);
        }
        for action in generator
            .reductions
            .into_iter()
            .take(self.options.budget.width)
        {
            if search::deadline_exceeded() {
                break;
            }
            let checkpoint = self.stats.path.len();
            self.stats.generated += 1;
            if let Some(id) = self.reduce(g, p, depth, &action, Mode::Transform(local + 1)) {
                return Some(id);
            }
            self.stats.path.truncate(checkpoint);
        }
        None
    }
    fn reduce(
        &mut self,
        g: &Goal,
        p: &Problem,
        depth: u8,
        action: &StepAction,
        mode: Mode,
    ) -> Option<usize> {
        let plan = Reduction::plan_with_strategy(
            p,
            action,
            &Recursive {
                owner: std::sync::Mutex::new(self),
                depth: depth + 1,
                minimal: true,
            },
        )
        .ok()?;
        if plan.subgoals().is_empty() || depth >= self.options.budget.depth {
            return None;
        }
        let mut proofs = vec![];
        for q in plan.subgoals() {
            let id = self.visit_problem(q, depth + 1, mode)?.proof()?;
            proofs.push(self.dag.l0(id)?.clone());
        }
        let proof = plan.compose(&proofs, PolyLimits::default()).ok()?;
        let id = self.dag.add(g.clone(), Rule::L0(Box::new(proof)), vec![])?;
        self.stats.path.push("reduce".into());
        Some(id)
    }
    fn attempt(
        &mut self,
        g: &Goal,
        p: Option<&Problem>,
        depth: u8,
        a: Action,
    ) -> Option<Resolution> {
        if search::deadline_exceeded() {
            return None;
        }
        let checkpoint = self.stats.path.len();
        self.stats.generated += 1;
        let result = self.apply(g, p, depth, a);
        if result.is_none() {
            self.stats.rejected += 1;
            self.stats.path.truncate(checkpoint)
        }
        result
    }
    fn apply(&mut self, g: &Goal, p: Option<&Problem>, depth: u8, a: Action) -> Option<Resolution> {
        let (rule, label) = match a {
            Action::Logic(r) => (r, "logic"),
            Action::Partition => {
                self.stats.leaf_calls += 1;
                let (c, result) = partition::decide(p?)?;
                if result != Verdict::Valid {
                    return faithful(g).then_some(Resolution::Partition(c, result));
                }
                (Rule::Cells(c), "partition")
            }
            Action::Refute => {
                // A counterexample in a weaker real context can be spurious.
                if !faithful(g) {
                    return None;
                }
                let p = p?;
                let w = crate::find_counterexample(p, self.config.max_counterexample_samples)?;
                p.check_counterexample(&w).ok()?;
                self.stats.path.push("refute".into());
                return Some(Resolution::Refuted(Box::new(w)));
            }
            Action::Arithmetic => return self.schedule(g, p?, depth, false, true),
            Action::Transform => {
                let id = self.generate(g, p?, depth, 0);
                if id.is_some() {
                    crate::diagnostics::record(|e| e.planner_proofs += 1)
                }
                return id.map(Resolution::Proof);
            }
            Action::Named(name) => {
                let start = self
                    .trace
                    .as_ref()
                    .map(|_| (Instant::now(), crate::diagnostics::snapshot()));
                let cfg = self.config.clone();
                let candidate = search::named(
                    name,
                    p?,
                    &cfg,
                    &Recursive {
                        owner: std::sync::Mutex::new(self),
                        depth: depth + 1,
                        minimal: name == "fixed_power_minimal",
                    },
                );
                let proposed = candidate.is_some();
                let id =
                    candidate.and_then(|c| self.dag.add(g.clone(), Rule::L0(Box::new(c)), vec![]));
                if let (Some(trace), Some((time, events))) = (&mut self.trace, start) {
                    trace.push(search::Attempt {
                        tactic: name,
                        elapsed: time.elapsed(),
                        accepted: id.is_some(),
                        rejected_candidate: proposed && id.is_none(),
                        sos_events: events.elapsed(),
                    })
                }
                if id.is_some() {
                    self.stats.path.push(name.into())
                }
                return id.map(Resolution::Proof);
            }
            Action::Reduce(action) => {
                if let Some(rule) = action.logic_rule() {
                    if let Rule::Bridge { middle, .. } = &rule {
                        let checkpoint = self.stats.path.len();
                        if let Some(id) = self.expand(g, depth, rule.clone(), "bridge") {
                            return Some(Resolution::Proof(id));
                        }
                        self.stats.path.truncate(checkpoint);
                        if !matches!(&g.target,F::Atom(r) if matches!(r.op,expr::RelOp::Lt|expr::RelOp::Gt))
                        {
                            return None;
                        }
                        (
                            Rule::Bridge {
                                middle: middle.clone(),
                                strict_left: false,
                            },
                            "bridge",
                        )
                    } else {
                        (rule, "cut")
                    }
                } else {
                    if let Some(id) = self.reduce(g, p?, depth, &action, Mode::Policy) {
                        return Some(Resolution::Proof(id));
                    }
                    let StepAction::CaseSplit { expr } = action else {
                        return None;
                    };
                    (Rule::SplitSign(expr::parse(&expr).ok()?), "split")
                }
            }
        };
        self.expand(g, depth, rule, label).map(Resolution::Proof)
    }

    fn expand(&mut self, g: &Goal, depth: u8, rule: Rule, label: &str) -> Option<usize> {
        let plan = Expansion::new(g.clone(), rule)?;
        let children = plan
            .children()
            .iter()
            .map(|q| self.visit(q.clone(), depth + 1, Mode::Policy)?.proof())
            .collect::<Option<_>>()?;
        let id = self.dag.commit(plan, children)?;
        self.stats.path.push(label.into());
        Some(id)
    }
}

/// Only a real atom with atomic assumptions survives arithmetic projection
/// in both directions. Other views may prove a goal but cannot refute it.
fn faithful(g: &Goal) -> bool {
    matches!(g.target, F::Atom(_))
        && g.context.facts().iter().all(|f| matches!(f, F::Atom(_)))
        && g.context
            .variables()
            .iter()
            .all(|(_, s)| *s == expr::logic::Sort::Real)
}

impl Drop for Run<'_> {
    fn drop(&mut self) {
        let s = &self.stats;
        crate::diagnostics::record(|e| {
            e.leaf_calls += s.leaf_calls as u64;
            e.rejected += s.rejected as u64;
            e.regions += s.regions as u64;
            e.states += s.states as u64;
            e.generated += s.generated as u64;
            e.hits += s.hits as u64;
        });
    }
}

pub(crate) fn with_step_strategy<T>(minimal: bool, run: impl FnOnce(&dyn Strategy) -> T) -> T {
    let config = ProverConfig::default();
    let _guard = search::DeadlineGuard::enter(config.timeout);
    let session = SearchSession::default();
    let policy = Standard::default();
    let mut traversal = Run::new(&config, Options::from_env(), &policy, &session);
    run(&Recursive {
        owner: std::sync::Mutex::new(&mut traversal),
        depth: 0,
        minimal,
    })
}

/// The synchronous arithmetic interface borrows the current traversal.
/// Every recursive child spends the same state budget and sees the active path.
struct Recursive<'a, 'b> {
    owner: std::sync::Mutex<&'a mut Run<'b>>,
    depth: u8,
    minimal: bool,
}
impl Strategy for Recursive<'_, '_> {
    fn name(&self) -> &'static str {
        "v6_recursive"
    }
    fn solve(&self, p: &Problem, cfg: &ProverConfig) -> SolveOutcome {
        let unknown = || SolveOutcome::Unknown {
            reason: "unresolved_child".into(),
        };
        let Ok(mut run) = self.owner.lock() else {
            return unknown();
        };
        if self.depth > run.options.budget.depth || search::deadline_exceeded() {
            return unknown();
        }
        let Some(goal) = Goal::from_problem(p) else {
            return unknown();
        };
        if run.active.contains(&goal) {
            return unknown();
        }
        if let Some(c) = run.session.cached(p) {
            run.stats.hits += 1;
            return SolveOutcome::Proved(c);
        }
        let _guard = search::DeadlineGuard::enter(cfg.timeout);
        let saved = std::mem::replace(&mut run.config, cfg.clone());
        let trace = run.trace.take();
        let id = run.traverse(
            goal,
            Some(p),
            self.depth,
            Mode::Arithmetic {
                minimal: self.minimal,
                root: self.depth == 0 && !self.minimal,
            },
        );
        run.trace = trace;
        run.config = saved;
        if let Some(Resolution::Refuted(w)) = id {
            return SolveOutcome::Disproved(*w);
        }
        if let Some(c) = id
            .and_then(Resolution::proof)
            .and_then(|i| run.dag.l0(i))
            .cloned()
        {
            run.session.remember(p, &c);
            return SolveOutcome::Proved(c);
        }
        if self.depth == 0 {
            return SolveOutcome::Unknown {
                reason: unresolved(p, self.minimal).into(),
            };
        }
        unknown()
    }
}

pub(crate) fn solve_action(
    session: &SearchSession,
    p: &Problem,
    action: &StepAction,
    cfg: &ProverConfig,
) -> Option<ProofCert> {
    let _guard = search::DeadlineGuard::enter(cfg.timeout);
    let options = Options::from_env();
    let policy = Standard::default();
    let mut run = Run::new(cfg, options, &policy, session);
    let root = Goal::from_problem(p)?;
    run.active.push(root.clone());
    run.stats.states = 1;
    let id = run.reduce(
        &root,
        p,
        0,
        action,
        Mode::Arithmetic {
            minimal: false,
            root: false,
        },
    )?;
    std::mem::take(&mut run.dag).take_l0(id)
}

pub(crate) fn arithmetic(
    session: &SearchSession,
    p: &Problem,
    cfg: &ProverConfig,
    minimal: bool,
    root: bool,
    trace: Option<&mut Vec<search::Attempt>>,
) -> SolveOutcome {
    match run_decision(session, p, cfg, Mode::Arithmetic { minimal, root }, trace) {
        Decision::Arithmetic(outcome) => outcome,
        Decision::Cells(..) => unreachable!("only decision mode requests partitions"),
    }
}
pub(crate) fn decide(p: &Problem, cfg: &ProverConfig) -> Decision {
    run_decision(&SearchSession::default(), p, cfg, Mode::Decide, None)
}
fn run_decision(
    session: &SearchSession,
    p: &Problem,
    cfg: &ProverConfig,
    mode: Mode,
    trace: Option<&mut Vec<search::Attempt>>,
) -> Decision {
    let unknown = |s: &str| Decision::Arithmetic(SolveOutcome::Unknown { reason: s.into() });
    if p.goal.lhs.has_transcendental() || p.goal.rhs.has_transcendental() {
        return unknown("transcendental_unsupported");
    }
    let _guard = search::DeadlineGuard::enter(cfg.timeout);
    let Some(goal) = Goal::from_problem(p) else {
        return unknown("invalid_statement");
    };
    let options = Options::from_env();
    let policy = Standard::default();
    let mut run = Run::new(cfg, options, &policy, session);
    run.trace = trace;
    match run.traverse(goal, Some(p), 0, mode) {
        Some(Resolution::Proof(id)) => match std::mem::take(&mut run.dag).take_rule(id) {
            Some(Rule::L0(c)) => return Decision::Arithmetic(SolveOutcome::Proved(*c)),
            Some(Rule::Cells(c)) => return Decision::Cells(c, Verdict::Valid),
            _ => return unknown("unexpected_proof_format"),
        },
        Some(Resolution::Refuted(w)) => return Decision::Arithmetic(SolveOutcome::Disproved(*w)),
        Some(Resolution::Partition(c, v)) => return Decision::Cells(c, v),
        None => {}
    }
    unknown(unresolved(
        p,
        matches!(mode, Mode::Arithmetic { minimal: true, .. }),
    ))
}
fn unresolved(p: &Problem, minimal: bool) -> &'static str {
    if search::deadline_exceeded() {
        "time_budget_exceeded"
    } else if p.goal.op == expr::RelOp::Eq {
        "equality_not_proved"
    } else if minimal {
        "minimal_leaf_not_proved"
    } else if p.goal.lhs.has_radicals() || p.goal.rhs.has_radicals() {
        "radical_not_sos"
    } else {
        "non_sos_or_high_degree"
    }
}
pub(crate) fn transform(
    p: &Problem,
    cfg: &ProverConfig,
    opt: &Options,
) -> (Option<ProofCert>, Statistics) {
    let _guard = search::DeadlineGuard::enter(cfg.timeout);
    let policy = Standard::default();
    let session = SearchSession::default();
    let mut run = Run::new(cfg, opt, &policy, &session);
    let id = run
        .visit_problem(p, 0, Mode::Transform(0))
        .and_then(Resolution::proof);
    (
        id.and_then(|i| std::mem::take(&mut run.dag).take_l0(i)),
        run.stats.clone(),
    )
}
/// Run a scoped policy, preserving checked negative and domain evidence.
pub fn evaluate(
    s: &Statement,
    policy: &dyn Policy,
    config: &ProverConfig,
    budget: &SearchBudget,
) -> (Outcome, Statistics) {
    let _guard = search::DeadlineGuard::enter(config.timeout);
    let options = Options {
        budget: budget.clone(),
        ..Options::from_env().clone()
    };
    let session = SearchSession::default();
    let mut run = Run::new(config, &options, policy, &session);
    let result = match Goal::new(s).and_then(|g| run.visit(g, 0, Mode::Policy)) {
        Some(Resolution::Proof(_)) => run
            .dag
            .compile(s)
            .map(Outcome::Proved)
            .unwrap_or(Outcome::Unknown),
        Some(Resolution::Refuted(w)) => Outcome::Disproved(*w),
        Some(Resolution::Partition(c, v)) => Outcome::Partition(c, v),
        None => Outcome::Unknown,
    };
    (result, run.stats.clone())
}

pub fn prove(
    s: &Statement,
    policy: &dyn Policy,
    config: &ProverConfig,
    budget: &SearchBudget,
) -> (Option<Certificate>, Statistics) {
    let (result, stats) = evaluate(s, policy, config, budget);
    let proof = if let Outcome::Proved(c) = result {
        Some(c)
    } else {
        None
    };
    (proof, stats)
}
pub fn optimum(
    problem: &verify::Problem,
    witness: verify::optimum::Witness,
    config: &ProverConfig,
    budget: &SearchBudget,
) -> Option<verify::optimum::Optimum> {
    let _guard = search::DeadlineGuard::enter(config.timeout);
    let (global, local) = witness.obligations(problem)?;
    let default = Standard::default();
    let policy = Registry {
        modules: vec![&crate::theory::RealClosedField],
        fallback: &default,
    };
    let cert = verify::optimum::Optimum {
        witness,
        global: prove(&global, &policy, config, budget).0?,
        local: prove(&local, &policy, config, budget).0?,
    };
    cert.check(problem)?;
    Some(cert)
}

pub fn derive(
    source: &impl expr::logic::Lower,
    policy: &dyn Policy,
    cfg: &ProverConfig,
    budget: &SearchBudget,
) -> Option<Certificate> {
    let s = source.statement()?;
    let c = prove(&s, policy, cfg, budget).0?;
    c.check_source(source)?;
    Some(c)
}
/// Select a proof of attainment first. A strict bound requires a separate proof.
pub fn sharp(
    problem: &Problem,
    cfg: &ProverConfig,
    budget: &SearchBudget,
) -> Option<verify::optimum::Optimum> {
    use verify::optimum::{Status::*, Witness};
    let _guard = search::DeadlineGuard::enter(cfg.timeout);
    [Attained, Unattained, Sharp]
        .into_iter()
        .find_map(|s| optimum(problem, Witness::Eliminate(s), cfg, budget))
}
