//! Deterministic proof search. Each tactic returns a candidate for the original goal.
use crate::engine::{Action, arithmetic};
use crate::{
    ProverConfig, SolveOutcome, Strategy, amgm, buffalo, casesplit, cauchy, constraint_homog,
    holder, l1_apply, multistep, rad_env, rad_lower, sos, subst, tangent,
};
use expr::{Expr, PolyLimits, RelOp};
use proof::prove_equality_cert;
use std::cell::Cell;
use std::time::{Duration, Instant};
use verify::{Problem, ProofCert};

thread_local! {
    /// Cooperative per-problem deadline inherited by nested recursive tactic calls.
    static SOLVE_DEADLINE: Cell<Option<Instant>> = const { Cell::new(None) };
}

pub(crate) struct DeadlineGuard(Option<Instant>);
impl DeadlineGuard {
    pub(crate) fn enter(timeout_secs: u64) -> Self {
        if timeout_secs == 0 {
            Self(SOLVE_DEADLINE.with(Cell::get))
        } else {
            Self::enter_duration(Duration::from_secs(timeout_secs))
        }
    }

    pub(crate) fn enter_duration(timeout: Duration) -> Self {
        let prev = SOLVE_DEADLINE.with(Cell::get);
        if !timeout.is_zero()
            && let Some(proposed) = Instant::now().checked_add(timeout)
        {
            let effective = match prev {
                Some(existing) if existing < proposed => existing,
                _ => proposed,
            };
            SOLVE_DEADLINE.with(|c| c.set(Some(effective)));
        }
        Self(prev)
    }
}
impl Drop for DeadlineGuard {
    fn drop(&mut self) {
        SOLVE_DEADLINE.with(|c| c.set(self.0));
    }
}

pub(crate) fn deadline_exceeded() -> bool {
    SOLVE_DEADLINE.with(|c| c.get().is_some_and(|d| Instant::now() >= d))
}

struct Search<'a> {
    problem: &'a Problem,
    strategy: &'a dyn Strategy,
    config: &'a ProverConfig,
    limits: PolyLimits,
}

struct Tactic {
    name: &'static str,
    run: fn(&Search<'_>) -> Option<ProofCert>,
}

macro_rules! tactic {
    ($func:path, direct) => {
        Tactic {
            name: stringify!($func),
            run: |s| $func(s.problem, s.limits),
        }
    };
    ($func:path, recursive) => {
        Tactic {
            name: stringify!($func),
            run: |s| $func(s.problem, s.strategy, s.config, s.limits),
        }
    };
    ($func:path, configured) => {
        Tactic {
            name: stringify!($func),
            run: |s| $func(s.problem, s.config, s.limits),
        }
    };
    ($func:path, degree) => {
        Tactic {
            name: stringify!($func),
            run: |s| {
                $func(
                    s.problem,
                    s.config.max_multiplier_degree,
                    s.config.max_sos_degree,
                    s.config.max_sos_vars,
                    s.limits,
                )
            },
        }
    };
    ($func:path, $flag:literal) => {
        Tactic {
            name: concat!(stringify!($func), ":", stringify!($flag)),
            run: |s| $func(s.problem, $flag, s.limits),
        }
    };
}

mod theories;
pub use theories::{ArithmeticTheory, THEORIES};

/// Optional top-level trace. Recursion is charged to its parent tactic.
#[derive(Debug)]
pub struct Attempt {
    pub tactic: &'static str,
    pub elapsed: Duration,
    pub accepted: bool,
    pub rejected_candidate: bool,
    pub sos_events: crate::diagnostics::Events,
}

#[derive(Debug, Default, Clone, Copy)]
pub struct BaselineStrategy;
#[derive(Debug, Default, Clone, Copy)]
pub struct MinimalLeafStrategy;

pub(crate) fn leaf(
    problem: &Problem,
    multiplier: u32,
    degree: u32,
    vars: usize,
    limits: PolyLimits,
) -> Option<ProofCert> {
    if problem.goal.op == RelOp::Eq {
        prove_equality_cert(problem, limits)
    } else {
        sos::prove_inequality_sos_no_homog(problem, multiplier, degree, vars, limits)
    }
}

// Direct sign rules avoid sampling and SDP for sums and products of squares.
fn structural_sign(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let g = &problem.goal;
    let zero = Expr::int(0);
    let e = match g.op {
        RelOp::Ge | RelOp::Gt | RelOp::Ne if g.rhs == zero => &g.lhs,
        RelOp::Le | RelOp::Lt | RelOp::Ne if g.lhs == zero => &g.rhs,
        _ => return None,
    };
    if e.has_radicals() || e.has_abs() || !e.denominators().is_empty() {
        return None;
    }
    let mut builder = proof::CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let id = match g.op {
        RelOp::Gt | RelOp::Lt => builder.prove_pos(e)?,
        RelOp::Ne => builder.guard_denominator(e)?,
        _ => builder.prove_nonneg(e)?,
    };
    Some(builder.finish(id))
}

fn fixed_power(s: &Search<'_>) -> Option<ProofCert> {
    let reduced = s.problem.fixed_power_goal()?;
    match s.strategy.solve(&reduced, s.config) {
        SolveOutcome::Proved(cert) => Some(cert),
        _ => None,
    }
}

/// The schedule is data. The engine runs, traces and checks each action.
pub(crate) fn schedule(
    problem: &Problem,
    minimal: bool,
    root: bool,
) -> impl Iterator<Item = Action> {
    // Only the short prefix is materialized. Large groups are visited lazily.
    let mut actions = Vec::with_capacity(8);
    let equality = problem.goal.op == RelOp::Eq;
    let direct = equality
        && !problem
            .assumptions
            .iter()
            .chain([&problem.goal])
            .any(|r| r.lhs.has_abs() || r.rhs.has_abs());
    if direct {
        actions.push(Action::Named("theories::prove_algebraic_equality"));
        actions.push(Action::Named("prove_equality_cert"));
    }
    if !equality {
        if !minimal {
            actions.push(Action::Named("structural_sign"))
        }
        actions.push(Action::Named("proof::prove_order_cert"));
    }
    actions.push(Action::Named(if minimal {
        "fixed_power_minimal"
    } else {
        "fixed_power_goal"
    }));
    actions.push(Action::Refute);
    if problem.assumptions.iter().any(|r| r.op == RelOp::Eq) {
        actions.push(Action::Named("crate::reduction::substitute"))
    }
    actions.push(Action::Named("crate::reduction::prove_reduced"));
    if !direct {
        if minimal {
            actions.push(Action::Named(MINIMAL.name));
        } else {
            actions.push(Action::Named(SPLIT_ABS.name));
            if equality {
                actions.push(Action::Named("theories::prove_algebraic_equality"));
                actions.push(Action::Named("prove_equality_cert"));
            }
        }
    }
    let full = !minimal && !equality;
    actions
        .into_iter()
        .chain(full.then_some(Action::Named("crate::lemma_bank::try_prove")))
        .chain(
            THEORIES
                .iter()
                .take(if full { THEORIES.len() } else { 0 })
                .flat_map(ArithmeticTheory::names)
                .map(Action::Named),
        )
        .chain((full && root).then_some(Action::Named("crate::lemma_bank::try_prove_local")))
        .chain((full && root).then_some(Action::Transform))
}

impl BaselineStrategy {
    pub fn solve_traced(
        &self,
        problem: &Problem,
        config: &ProverConfig,
    ) -> (SolveOutcome, Vec<Attempt>) {
        let mut trace = Vec::new();
        let result = arithmetic(
            &crate::session::SearchSession::default(),
            problem,
            config,
            false,
            true,
            Some(&mut trace),
        );
        (result, trace)
    }
}

impl Strategy for BaselineStrategy {
    fn decide(&self, problem: &Problem, config: &ProverConfig) -> crate::strategy::Decision {
        crate::engine::decide(problem, config)
    }
    fn name(&self) -> &'static str {
        "v6"
    }
    fn solve(&self, problem: &Problem, config: &ProverConfig) -> SolveOutcome {
        arithmetic(
            &crate::session::SearchSession::default(),
            problem,
            config,
            false,
            true,
            None,
        )
    }
}
impl Strategy for MinimalLeafStrategy {
    fn name(&self) -> &'static str {
        "v6_minimal"
    }
    fn solve(&self, problem: &Problem, config: &ProverConfig) -> SolveOutcome {
        arithmetic(
            &crate::session::SearchSession::default(),
            problem,
            config,
            true,
            false,
            None,
        )
    }
}

const MINIMAL: Tactic = Tactic {
    name: "minimal",
    run: |s| {
        leaf(
            s.problem,
            1,
            s.config.max_sos_degree.min(4),
            s.config.max_sos_vars.min(4),
            s.limits,
        )
    },
};
const SPLIT_ABS: Tactic = Tactic {
    name: "split_abs",
    run: |s| casesplit::prove_via_abs_split(s.problem, s.strategy, s.config, s.limits, 0),
};
const AUXILIARY: &[Tactic] = &[
    tactic!(prove_equality_cert, direct),
    tactic!(theories::prove_algebraic_equality, direct),
    tactic!(structural_sign, direct),
    tactic!(proof::prove_order_cert, direct),
    tactic!(crate::lemma_bank::try_prove, direct),
    tactic!(crate::lemma_bank::try_prove_local, recursive),
    Tactic {
        name: "fixed_power_goal",
        run: fixed_power,
    },
    tactic!(crate::reduction::substitute, configured),
    tactic!(crate::reduction::prove_reduced, configured),
    MINIMAL,
    SPLIT_ABS,
    Tactic {
        name: "fixed_power_minimal",
        run: fixed_power,
    },
];
fn adapters() -> impl Iterator<Item = &'static Tactic> {
    AUXILIARY.iter().chain(theories::tactics())
}
/// Named adapters use the same implementations as the arithmetic policy.
pub fn portfolio_names() -> impl Iterator<Item = &'static str> {
    adapters().map(|t| t.name)
}
pub(crate) fn named(
    name: &str,
    problem: &Problem,
    config: &ProverConfig,
    strategy: &dyn Strategy,
) -> Option<ProofCert> {
    use std::{collections::HashMap, sync::OnceLock};
    static INDEX: OnceLock<HashMap<&'static str, &'static Tactic>> = OnceLock::new();
    let tactic = INDEX
        .get_or_init(|| adapters().map(|t| (t.name, t)).collect())
        .get(name)?;
    (tactic.run)(&Search {
        problem,
        config,
        strategy,
        limits: PolyLimits::default(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;
    #[test]
    fn trace_and_proof_match_the_original_statement() -> Result<(), Box<dyn std::error::Error>> {
        let mut problem = Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: vec![],
            goal: parse_relation("sum(square(x),square(y)) >= 0")?,
        };
        let (out, trace) = BaselineStrategy.solve_traced(&problem, &ProverConfig::default());
        let SolveOutcome::Proved(c) = out else {
            return Err("missing proof".into());
        };
        assert!(
            trace
                .last()
                .is_some_and(|t| t.accepted && t.tactic == "structural_sign")
        );
        problem.check_proof(&c, PolyLimits::default())?;
        problem.goal = parse_relation("x+y >= 0")?;
        assert!(problem.check_proof(&c, PolyLimits::default()).is_err());
        Ok(())
    }
    #[test]
    fn fixed_exponent_trace_replays_against_original_goal() -> Result<(), Box<dyn std::error::Error>>
    {
        let mut p = Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: vec![parse_relation("x=y")?, parse_relation("y=3")?],
            goal: parse_relation("2^x=8")?,
        };
        let (out, trace) = BaselineStrategy.solve_traced(&p, &ProverConfig::default());
        let SolveOutcome::Proved(cert) = out else {
            return Err("missing power proof".into());
        };
        assert!(
            trace
                .iter()
                .any(|a| a.tactic == "fixed_power_goal" && a.accepted)
        );
        p.check_proof(&cert, PolyLimits::default())?;
        p.assumptions.pop();
        assert!(p.check_proof(&cert, PolyLimits::default()).is_err());
        Ok(())
    }
    #[test]
    fn portfolio_identifiers_are_unique() {
        let names: std::collections::BTreeSet<_> = adapters().map(|t| t.name).collect();
        assert_eq!(names.len(), adapters().count());
        let groups: std::collections::BTreeSet<_> = THEORIES.iter().map(|g| g.name).collect();
        assert_eq!(groups.len(), THEORIES.len());
        assert!(THEORIES.iter().all(|g| g.names().next().is_some()));
    }
}
