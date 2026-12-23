//! Execute a wire request in one scoped arithmetic traversal.
use super::{Reduction, StepAction, StepProblem, StepRequest, StepResponse, fast_config};
use crate::{ProverConfig, SolveOutcome, Strategy, find_counterexample};
use expr::{PolyLimits, parse};
use std::{cmp::Ordering, time::Instant};
use verify::{Problem, ProofCert, verify_proof};

#[test]
fn direct_steps_have_registered_actions() {
    let mut names = std::collections::BTreeSet::new();
    for kind in [
        "tangent",
        "cyclic_linear",
        "denom_amgm",
        "radical_linear",
        "factor_amgm",
        "univar_factor",
    ] {
        let action = if matches!(kind, "factor_amgm" | "univar_factor") {
            StepAction::ProdBound { kind: kind.into() }
        } else {
            StepAction::SumBound {
                kind: kind.into(),
                bound: None,
            }
        };
        let actions = action.bound_actions().unwrap_or_default();
        assert!(!actions.is_empty());
        names.extend(actions.iter().copied());
    }
    let registered = crate::search::portfolio_names().collect();
    assert!(names.is_subset(&registered));
}

fn compare_constants(a: &str, b: &str) -> Result<&'static str, String> {
    let a = parse(a).map_err(|e| e.to_string())?;
    let b = parse(b).map_err(|e| e.to_string())?;
    if !a.free_vars().is_empty() || !b.free_vars().is_empty() {
        return Err("expected two closed constants".into());
    }
    Ok(match expr::compare_constants(&a, &b) {
        Some(Ordering::Equal) => "equal",
        Some(_) => "unequal",
        None => "unknown",
    })
}

fn scoped_problem(input: &StepProblem) -> Result<Problem, String> {
    let p = input.to_problem()?;
    verify::logic::Goal::from_problem(&p)
        .ok_or("invalid variable scope or unsupported expression")?;
    Ok(p)
}

pub fn handle_step_request(req: StepRequest) -> StepResponse {
    let start = Instant::now();
    dispatch(req, start).unwrap_or_else(|e| StepResponse::invalid(e, start))
}

fn dispatch(req: StepRequest, start: Instant) -> Result<StepResponse, String> {
    let limits = PolyLimits::default();
    match req {
        StepRequest::Verify { problem, cert } => {
            scoped_problem(&problem)?
                .check_proof(&cert, limits)
                .map_err(|e| format!("verify failed: {e}"))?;
            Ok(StepResponse {
                cert: Some(cert),
                ..StepResponse::new("verified", start)
            })
        }
        StepRequest::BoundCandidates { problem } => {
            let mut p = problem.to_problem()?;
            p.variables.retain(|v| v != "C");
            let constants: Vec<_> = crate::bound_rel::propose_bound_candidates(&p)
                .into_iter()
                .filter(|s| parse(s).is_ok_and(|c| c.free_vars().is_empty()))
                .collect();
            let subgoals = constants
                .iter()
                .map(|c| StepProblem {
                    variables: p.variables.clone(),
                    assumptions: problem.assumptions.clone(),
                    goal: problem.goal.clone(),
                    bound_constant: Some(c.clone()),
                })
                .collect();
            Ok(StepResponse {
                bound_constants: constants,
                subgoals,
                ..StepResponse::new("candidates", start)
            })
        }
        StepRequest::CheckConstantsEqual { a, b } => {
            Ok(StepResponse::new(compare_constants(&a, &b)?, start))
        }
        StepRequest::Compose {
            problem,
            action,
            child_certs,
        } => {
            let p = scoped_problem(&problem)?;
            let cert = super::compose_action_certs(&p, &action, &child_certs, limits)?;
            Ok(StepResponse::solved(cert, start))
        }
        StepRequest::Step {
            problem,
            action,
            check_counterexample,
            try_fast_leaf,
            ce_samples,
            minimal_leaf,
        } => {
            let p = scoped_problem(&problem)?;
            crate::engine::with_step_strategy(minimal_leaf, |strategy| {
                Execution {
                    strategy,
                    start,
                    limits,
                    fast: fast_config(minimal_leaf),
                    minimal: minimal_leaf,
                    samples: check_counterexample.then_some(ce_samples),
                    try_fast_leaf,
                }
                .execute(&p, problem, &action)
            })
        }
    }
}

struct Execution<'a> {
    strategy: &'a dyn Strategy,
    start: Instant,
    limits: PolyLimits,
    fast: ProverConfig,
    minimal: bool,
    samples: Option<usize>,
    try_fast_leaf: bool,
}

impl Execution<'_> {
    fn refutation(
        &self,
        ce: verify::CounterexampleCert,
        subs: &[Problem],
        idx: Option<usize>,
    ) -> StepResponse {
        StepResponse {
            subgoals: subs.iter().map(StepProblem::from_problem).collect(),
            subgoal_solved: vec![false; subs.len()],
            subgoal_certs: vec![None; subs.len()],
            counterexample: Some(
                ce.assignment
                    .into_iter()
                    .map(|(x, v)| (x, v.to_string()))
                    .collect(),
            ),
            refuted_subgoal_idx: idx,
            ..StepResponse::new("refuted", self.start)
        }
    }

    fn leaf(
        &self,
        p: &Problem,
        input: StepProblem,
        degree: u32,
        depth: u8,
    ) -> Result<StepResponse, String> {
        let outcome = if self.minimal {
            crate::search::leaf(p, 2, degree.clamp(2, 8), 6, self.limits)
                .map(SolveOutcome::Proved)
                .unwrap_or_else(|| SolveOutcome::Unknown {
                    reason: "minimal_leaf_sos_not_proved".into(),
                })
        } else {
            let cfg = ProverConfig {
                max_counterexample_samples: 0,
                max_sos_degree: degree,
                max_multistep_depth: depth,
                ..Default::default()
            };
            self.strategy.solve(p, &cfg)
        };
        Ok(match outcome {
            SolveOutcome::Proved(cert) => {
                p.check_proof(&cert, self.limits)
                    .map_err(|e| format!("leaf verify failed: {e}"))?;
                StepResponse::solved(cert, self.start)
            }
            SolveOutcome::Disproved(ce) => {
                p.check_counterexample(&ce)
                    .map_err(|e| format!("invalid counterexample: {e}"))?;
                self.refutation(ce, &[], None)
            }
            SolveOutcome::Unknown { reason } => StepResponse {
                subgoals: vec![input],
                subgoal_solved: vec![false],
                subgoal_certs: vec![None],
                error: Some(reason),
                ..StepResponse::new("subgoals", self.start)
            },
        })
    }

    fn execute(
        &self,
        p: &Problem,
        input: StepProblem,
        action: &StepAction,
    ) -> Result<StepResponse, String> {
        let bound = action.bound_actions();
        let buffalo = matches!(action,StepAction::Substitute{kind,..} if kind=="buffalo");
        let homogeneous = matches!(action, StepAction::Homogenize { .. });
        if (bound.is_some()
            || buffalo
            || homogeneous
            || matches!(action, StepAction::CallLeafSolver { .. }))
            && let Some(ce) = self.samples.and_then(|n| find_counterexample(p, n))
        {
            return Ok(self.refutation(ce, &[], None));
        }
        if let StepAction::CallLeafSolver {
            max_sos_degree,
            max_multistep_depth,
        } = action
        {
            return self.leaf(p, input, *max_sos_degree, *max_multistep_depth);
        }
        let valid = |c: &ProofCert| verify_proof(p, c, self.limits).is_ok();
        if let Some(actions) = bound {
            let cfg = ProverConfig {
                max_multiplier_degree: if self.minimal { 1 } else { 2 },
                ..self.fast.clone()
            };
            let cert = actions
                .iter()
                .take_while(|_| !crate::search::deadline_exceeded())
                .find_map(|name| crate::search::named(name, p, &cfg, self.strategy).filter(valid))
                .ok_or("bound action not applicable or did not close")?;
            return Ok(StepResponse::solved(cert, self.start));
        }
        if homogeneous
            && let Some(c) = crate::sos::prove_inequality_sos(
                p,
                if self.minimal { 1 } else { 2 },
                self.fast.max_sos_degree,
                self.fast.max_sos_vars,
                self.limits,
            )
            .filter(valid)
        {
            return Ok(StepResponse::solved(c, self.start));
        }
        if buffalo
            && let Some(c) = [false, true].into_iter().find_map(|reverse| {
                crate::buffalo::prove_via_buffalo_way(p, reverse, self.limits).filter(valid)
            })
        {
            return Ok(StepResponse::solved(c, self.start));
        }
        if self.try_fast_leaf
            && matches!(action,StepAction::Substitute{kind,..} if kind=="prod_one_param")
            && let Some((poly, ..)) = crate::subst::step_build_prod_one(p, true, self.limits)
            && let SolveOutcome::Proved(c) = self.strategy.solve(&poly, &self.fast)
            && let Some(full) =
                crate::subst::step_compose_prod_one(p, true, &c, self.limits).filter(valid)
        {
            return Ok(StepResponse::solved(full, self.start));
        }
        let plan = Reduction::plan_with_strategy(p, action, self.strategy)?;
        if plan.subgoals().is_empty() {
            return Err("action produced no subgoals".into());
        }
        Ok(self.children(action, &plan))
    }

    fn flat(&self, p: &Problem, degree: u32, vars: usize) -> Option<ProofCert> {
        crate::sos::prove_inequality_sos_no_homog(p, 1, degree, vars, self.limits)
            .filter(|c| verify_proof(p, c, self.limits).is_ok())
    }

    fn children(&self, action: &StepAction, plan: &Reduction<'_>) -> StepResponse {
        let subs = plan.subgoals();
        let mut certs = vec![None; subs.len()];
        for (idx, p) in subs.iter().enumerate() {
            if matches!(action, StepAction::CaseSplit { .. })
                && let Some(c) = crate::casesplit::prove_vacuous_branch(p, self.limits)
                && verify_proof(p, &c, self.limits).is_ok()
            {
                certs[idx] = Some(c);
            } else if let Some(ce) = self.samples.and_then(|n| find_counterexample(p, n)) {
                return self.refutation(ce, subs, Some(idx));
            }
        }
        if self.try_fast_leaf {
            let flat = matches!(
                action,
                StepAction::AddLemma { .. }
                    | StepAction::Substitute { .. }
                    | StepAction::Homogenize { .. }
            );
            for (p, cert) in subs.iter().zip(&mut certs) {
                if crate::search::deadline_exceeded() {
                    break;
                }
                if cert.is_some() {
                    continue;
                }
                if flat {
                    *cert = self.flat(p, self.fast.max_sos_degree, self.fast.max_sos_vars)
                }
                if cert.is_none()
                    && let SolveOutcome::Proved(c) = self.strategy.solve(p, &self.fast)
                    && verify_proof(p, &c, self.limits).is_ok()
                {
                    *cert = Some(c);
                }
            }
            if matches!(action, StepAction::InsertBridge { .. })
                && let [Some(a), Some(b)] = certs.as_slice()
                && a.homogenization != b.homogenization
            {
                for (p, cert) in subs.iter().zip(&mut certs) {
                    if cert.as_ref().is_some_and(|c| c.homogenization.is_some())
                        && let Some(c) = self.flat(p, 6, 5)
                    {
                        *cert = Some(c)
                    }
                }
            }
        }
        let mut response = StepResponse {
            subgoals: subs.iter().map(StepProblem::from_problem).collect(),
            subgoal_solved: certs.iter().map(Option::is_some).collect(),
            subgoal_certs: certs,
            ..StepResponse::new("subgoals", self.start)
        };
        if response.subgoal_solved.iter().all(|ok| *ok) {
            let children: Vec<_> = response.subgoal_certs.iter().flatten().cloned().collect();
            match plan.compose(&children, self.limits) {
                Ok(c) => {
                    response.status = "solved".into();
                    response.cert = Some(c);
                }
                Err(error) => response.error = Some(error),
            }
            response.elapsed_ms = self.start.elapsed().as_millis();
        }
        response
    }
}
