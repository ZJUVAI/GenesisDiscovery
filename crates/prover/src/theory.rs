//! Theory modules produce ordinary kernel rules and subgoals.
use crate::engine::{Action, Theory};
use verify::logic::{Goal, Rule};

pub struct RealClosedField;
impl Theory for RealClosedField {
    fn propose(&self, _: &Goal, actions: &mut Vec<Action>) {
        actions.push(Action::Logic(Rule::Real))
    }
}

pub fn limit(
    expected: &expr::analysis::Limit,
    config: &crate::ProverConfig,
    budget: &crate::planner::SearchBudget,
) -> Option<verify::analysis::LimitProof> {
    use crate::engine::{Registry, Standard, derive};
    use verify::analysis::LimitProof;
    let default = Standard::default();
    let policy = Registry {
        modules: vec![&RealClosedField],
        fallback: &default,
    };
    let proof = if let Some(tail) = expected.real_tail() {
        LimitProof::RealTail(derive(&tail, &policy, config, budget)?)
    } else {
        LimitProof::Direct(derive(expected, &policy, config, budget)?)
    };
    proof.check(expected)?;
    Some(proof)
}
