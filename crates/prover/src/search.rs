//! Deterministic proof search. Each tactic returns a candidate for the original goal.
use crate::{
    ProverConfig, SolveOutcome, Strategy, amgm, buffalo, casesplit, cauchy, constraint_homog,
    find_counterexample, holder, l1_apply, multistep, rad_env, rad_lower, sos, subst, tangent,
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
        let prev = SOLVE_DEADLINE.with(Cell::get);
        if timeout_secs > 0
            && let Some(proposed) = Instant::now().checked_add(Duration::from_secs(timeout_secs))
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

// Preserve the order of the existing portfolio. The first verified candidate wins.
const PORTFOLIO: &[Tactic] = &[
    tactic!(tangent::prove_via_tangent_line, direct),
    tactic!(tangent::prove_via_cyclic_telescoping, direct),
    tactic!(tangent::prove_via_constrained_pairwise_tangent, direct),
    tactic!(tangent::prove_via_abcd_pairwise_collapse, direct),
    tactic!(l1_apply::prove_radical_sum_via_l1, degree),
    tactic!(l1_apply::prove_recip_radical_sum_via_l1, degree),
    tactic!(l1_apply::prove_kth_root_sum_via_l1, degree),
    tactic!(l1_apply::prove_cuberoot_sum_via_power_mean, degree),
    tactic!(amgm::prove_via_factor_amgm, direct),
    tactic!(cauchy::prove_via_cyclic_recip_pair, direct),
    tactic!(amgm::prove_via_univar_factor_bound, recursive),
    tactic!(subst::prove_via_even_power_subst, degree),
    tactic!(cauchy::prove_via_titu_cauchy, degree),
    tactic!(cauchy::prove_via_complement_titu, degree),
    tactic!(cauchy::prove_via_reverse_am_gm, degree),
    tactic!(cauchy::prove_via_denom_pow_amgm, degree),
    tactic!(cauchy::prove_radical_sum_via_cauchy, degree),
    tactic!(holder::prove_recip_radical_via_holder, recursive),
    tactic!(holder::prove_recip_cuberoot_via_holder, recursive),
    tactic!(holder::prove_recip_radical_upper_via_cauchy, recursive),
    tactic!(holder::prove_via_square_lift, recursive),
    tactic!(holder::prove_via_sixth_power_lift, recursive),
    tactic!(rad_lower::prove_sqrt_sum_via_linear_lower, recursive),
    tactic!(rad_lower::prove_via_assump_sqrt_amgm, recursive),
    tactic!(rad_lower::prove_mixed_denom_sqrt_cauchy, recursive),
    tactic!(rad_lower::prove_radical_sum_via_amgm, recursive),
    tactic!(rad_lower::prove_via_e2_sqrt_factor, recursive),
    tactic!(rad_lower::prove_via_sqrt3_e2_bound, direct),
    tactic!(rad_lower::prove_sqrt_ratio_strict_amgm, direct),
    tactic!(rad_lower::prove_carleman_mixed_root, direct),
    tactic!(rad_lower::prove_cbrt_avg_upper_bound, direct),
    tactic!(rad_lower::prove_strict_2var_sqrt_amgm, direct),
    tactic!(rad_lower::prove_holder_e2_ge_3_sqrt, direct),
    tactic!(casesplit::prove_sphere_cubic_bound, direct),
    tactic!(casesplit::prove_s3_cubic_sqrt3_bound, direct),
    tactic!(casesplit::prove_real_s3_quad_sqrt3, direct),
    tactic!(casesplit::prove_quad_shift_casesplit, direct),
    tactic!(cauchy::prove_denom_quad_lower_cauchy, direct),
    tactic!(amgm::prove_s_p_ge_e2_recip_bound, direct),
    tactic!(amgm::prove_e2_weighted_recip_amgm, direct),
    tactic!(cauchy::prove_recip_sum_ge_1_cauchy, direct),
    tactic!(cauchy::prove_shifted_weighted_nesbitt, direct),
    tactic!(cauchy::prove_4var_cyclic_cubic_denom, direct),
    tactic!(rad_lower::prove_unit_sum_xy_sqrt_third, direct),
    tactic!(rad_lower::prove_sqrt_sum_xy_lower, direct),
    tactic!(rad_lower::prove_sqrt_pair_sum_ge, direct),
    tactic!(rad_lower::prove_sqrt_ratio_cube_lower, direct),
    tactic!(rad_lower::prove_unit_sum_sqrt3_abc, direct),
    tactic!(amgm::prove_unit_sum_deg5_factor_sos, direct),
    tactic!(amgm::prove_abc_ge_1_cyclic_linear_shift, direct),
    tactic!(amgm::prove_4var_cyclic_cube_prod, direct),
    tactic!(amgm::prove_2var_quad_shift_prod, direct),
    tactic!(amgm::prove_abc_ge_1_recip_prod_27_8, direct),
    tactic!(cauchy::prove_5var_cyclic_unit_prod_cauchy, direct),
    tactic!(cauchy::prove_abc_ge_1_recip_pow432, direct),
    tactic!(cauchy::prove_e2_3_recip_quad_sum, direct),
    tactic!(buffalo::prove_via_buffalo_way, false),
    tactic!(sos::prove_inequality_sos, degree),
    tactic!(crate::sparse_sos::prove_via_highvar_quadratic_sos, direct),
    tactic!(crate::sparse_sos::prove_via_chordal_sos, direct),
    tactic!(crate::sparse_sos::prove_via_symmetry_sos, direct),
    tactic!(buffalo::prove_via_buffalo_way, true),
    tactic!(casesplit::prove_via_pigeonhole_one, configured),
    tactic!(subst::prove_via_prod_one_recip, degree),
    tactic!(subst::prove_via_prod_one_param, degree),
    tactic!(casesplit::prove_via_wlog_split, configured),
    tactic!(crate::sign_search::prove_sign_tree, configured),
    tactic!(multistep::prove_multistep, recursive),
    tactic!(rad_env::prove_via_rational_sqrt_envelope, recursive),
    tactic!(
        constraint_homog::prove_via_drop_unused_constraints,
        recursive
    ),
    tactic!(constraint_homog::prove_via_ineq_homog, recursive),
    tactic!(constraint_homog::prove_via_rat_eq_homog, recursive),
    tactic!(
        constraint_homog::prove_via_real_prod_one_sq_amgm,
        configured
    ),
    tactic!(crate::step_env::prove_via_ravi_subst, recursive),
    tactic!(crate::local_bound::prove_via_local_bounds, direct),
];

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

fn fixed_power<const MINIMAL: bool>(s: &Search<'_>) -> Option<ProofCert> {
    let reduced = s.problem.fixed_power_goal()?;
    match search(s.strategy, &reduced, s.config, MINIMAL, false, None) {
        SolveOutcome::Proved(cert) => Some(cert),
        _ => None,
    }
}

pub(crate) fn search(
    strategy: &dyn Strategy,
    problem: &Problem,
    config: &ProverConfig,
    minimal: bool,
    root: bool,
    mut trace: Option<&mut Vec<Attempt>>,
) -> SolveOutcome {
    let limits = PolyLimits::default();
    let _deadline_guard = DeadlineGuard::enter(config.timeout);
    let s = Search {
        problem,
        config,
        strategy,
        limits,
    };
    let unknown = |reason: &str| SolveOutcome::Unknown {
        reason: reason.to_owned(),
    };
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return unknown("transcendental_unsupported");
    }
    let mut attempt = |t: &Tactic| {
        if deadline_exceeded() {
            return None;
        }
        let start = trace
            .as_ref()
            .map(|_| (Instant::now(), crate::diagnostics::snapshot()));
        let candidate = (t.run)(&s);
        let proposed = candidate.is_some();
        let cert = candidate.filter(|c| problem.check_proof(c, limits).is_ok());
        if let (Some(log), Some((start, events))) = (&mut trace, start) {
            log.push(Attempt {
                tactic: t.name,
                elapsed: start.elapsed(),
                accepted: cert.is_some(),
                rejected_candidate: proposed && cert.is_none(),
                sos_events: events.elapsed(),
            });
        }
        cert.map(SolveOutcome::Proved)
    };
    // Equality and sign proofs use exact arithmetic. Keep abs splits ahead
    // of equality when the problem needs piecewise reasoning.
    let equality = problem.goal.op == RelOp::Eq;
    let direct_eq = equality
        && !problem.goal.lhs.has_abs()
        && !problem.goal.rhs.has_abs()
        && !problem
            .assumptions
            .iter()
            .any(|a| a.lhs.has_abs() || a.rhs.has_abs());
    if direct_eq && let Some(out) = attempt(&tactic!(prove_equality_cert, direct)) {
        return out;
    }
    if !minimal
        && !equality
        && let Some(out) = attempt(&tactic!(structural_sign, direct))
    {
        return out;
    }
    if !equality && let Some(out) = attempt(&tactic!(proof::prove_order_cert, direct)) {
        return out;
    }
    if let Some(out) = attempt(&Tactic {
        name: "fixed_power_goal",
        run: if minimal {
            fixed_power::<true>
        } else {
            fixed_power::<false>
        },
    }) {
        return out;
    }
    if let Some(ce) = find_counterexample(problem, config.max_counterexample_samples) {
        return SolveOutcome::Disproved(ce);
    }
    if problem.assumptions.iter().any(|a| a.op == RelOp::Eq)
        && let Some(out) = attempt(&tactic!(crate::reduction::substitute, configured))
    {
        return out;
    }
    if let Some(out) = attempt(&tactic!(crate::reduction::prove_reduced, configured)) {
        return out;
    }
    if direct_eq {
        return unknown("equality_not_proved");
    }
    if minimal {
        return attempt(&Tactic {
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
        })
        .unwrap_or_else(|| {
            unknown(if problem.goal.op == RelOp::Eq {
                "equality_not_proved"
            } else {
                "minimal_leaf_not_proved"
            })
        });
    }
    if let Some(out) = attempt(&Tactic {
        name: "split_abs",
        run: |s| casesplit::prove_via_abs_split(s.problem, s.strategy, s.config, s.limits, 0),
    }) {
        return out;
    }
    if problem.goal.op == RelOp::Eq {
        return attempt(&tactic!(prove_equality_cert, direct))
            .unwrap_or_else(|| unknown("equality_not_proved"));
    }
    if let Some(out) = PORTFOLIO.iter().find_map(&mut attempt) {
        return out;
    }
    if root && let Some(out) = attempt(&tactic!(crate::planner::fallback, configured)) {
        return out;
    }
    if deadline_exceeded() {
        return unknown("time_budget_exceeded");
    }
    unknown(
        if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
            "radical_not_sos"
        } else {
            "non_sos_or_high_degree"
        },
    )
}

impl BaselineStrategy {
    pub fn solve_traced(
        &self,
        problem: &Problem,
        config: &ProverConfig,
    ) -> (SolveOutcome, Vec<Attempt>) {
        let mut trace = Vec::new();
        let result = search(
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
    fn name(&self) -> &'static str {
        "baseline_l0_v0"
    }
    fn solve(&self, problem: &Problem, config: &ProverConfig) -> SolveOutcome {
        search(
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
        "minimal_l0_leaf"
    }
    fn solve(&self, problem: &Problem, config: &ProverConfig) -> SolveOutcome {
        search(self, problem, config, true, false, None)
    }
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
        let names: std::collections::BTreeSet<_> = PORTFOLIO.iter().map(|t| t.name).collect();
        assert_eq!(names.len(), PORTFOLIO.len());
    }
}
