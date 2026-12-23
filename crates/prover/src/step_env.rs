//! Stateless JSON requests and typed L0 reductions.
//! Planning pairs each subgoal with its reconstruction. Compose checks each
//! child in its own context and replays the result on the parent.
mod composition;
mod dispatch;
mod homogenize;
mod protocol;
mod reduction;
mod substitution;
mod terms;
#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used)]
mod tests;

pub use dispatch::handle_step_request;
pub use protocol::{StepAction, StepProblem, StepRequest, StepResponse};
pub use reduction::{Reduction, compose_action_certs, generate_subgoals};
pub(crate) use substitution::prove_via_ravi_subst;

use crate::ProverConfig;
use crate::terms::flatten_add;
use expr::{Expr, RelOp, Relation};

fn fast_config(minimal: bool) -> ProverConfig {
    ProverConfig {
        max_counterexample_samples: 0,
        max_multiplier_degree: 1,
        max_sos_degree: if minimal { 4 } else { 6 },
        max_sos_vars: if minimal { 4 } else { 5 },
        max_multistep_depth: 0,
        ..Default::default()
    }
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
