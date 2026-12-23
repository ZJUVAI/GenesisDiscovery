//! Checked composition of cases shared by arithmetic theories.
use expr::{Expr, PolyLimits, RelOp, Relation};
use verify::{CaseSplitCert, Problem, ProofCert, verify_proof};

/// Recursively lift a `CaseSplitCert` tree from a reduced polynomial proof into the original
/// radical problem, calling `assemble_leaf` at each non-split leaf.
pub fn lift_case_split_cert<F>(
    problem: &Problem,
    reduced_cert: &ProofCert,
    limits: PolyLimits,
    assemble_leaf: &F,
) -> Option<ProofCert>
where
    F: Fn(&Problem, &ProofCert) -> Option<ProofCert>,
{
    if let Some(cs) = &reduced_cert.case_split {
        let mut nonneg_prob = problem.clone();
        nonneg_prob.assumptions.push(Relation {
            lhs: cs.split_expr.clone(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonneg_branch =
            lift_case_split_cert(&nonneg_prob, &cs.nonneg_branch, limits, assemble_leaf)?;

        let mut nonpos_prob = problem.clone();
        nonpos_prob.assumptions.push(Relation {
            lhs: Expr::mk_neg(cs.split_expr.clone()),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        let nonpos_branch =
            lift_case_split_cert(&nonpos_prob, &cs.nonpos_branch, limits, assemble_leaf)?;

        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: Some(Box::new(CaseSplitCert {
                split_expr: cs.split_expr.clone(),
                nonneg_branch: Box::new(nonneg_branch),
                nonpos_branch: Box::new(nonpos_branch),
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
    assemble_leaf(problem, reduced_cert)
}
