//! Check an order upper bound by recurrence replay. Check the lower
//! bound by evaluating a minor of the first k observation rows.
use expr::{Expr as E, RelOp, Relation};
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::Zero;
use serde::Deserialize;
use verify::{
    L0Rule, Problem, ProofCert,
    state_law::{Law, Pencil},
    verify_proof,
};

#[derive(Deserialize)]
pub struct Shortest {
    law: Law,
    columns: Vec<usize>,
    n: usize,
    x: usize,
    determinant: Z,
}

// Expand the determinant along its first row. Keep the expression
// unevaluated for the independent L0 polynomial check.
fn determinant<const SKIP: bool>(rows: &[Vec<Z>], indices: &[usize]) -> E {
    if indices.is_empty() {
        return E::int(1);
    }
    let mut sum = E::int(0);
    for (j, &i) in indices.iter().enumerate() {
        // This entry is an exact integer reconstructed from the input.
        // A zero factor makes its entire cofactor term zero.
        if SKIP && rows[0][i].is_zero() {
            continue;
        }
        let mut rest = indices.to_vec();
        rest.remove(j);
        let term = E::mk_mul(
            E::Num(Q::from_integer(rows[0][i].clone())),
            determinant::<SKIP>(&rows[1..], &rest),
        );
        sum = if j % 2 == 0 {
            E::mk_add(sum, term)
        } else {
            E::mk_sub(sum, term)
        };
    }
    sum
}

impl Shortest {
    pub fn check<const SKIP: bool>(&self, p: &Pencil) -> Option<()> {
        self.law.check(p)?;
        let k = self.law.coefficients.len() - 1;
        let d = p.constant.len();
        if self.columns.len() != k
            || self.columns.iter().any(|&i| i >= d)
            || self.columns.windows(2).any(|a| a[0] >= a[1])
            || self.n > 10
            || self.x > 10
            || self.determinant.is_zero()
            || self.determinant.bits() > 512
        {
            return None;
        }
        let m = p.specialize(self.x as i64)?;
        let mut rows = vec![vec![Z::zero(); k]; k];
        for (col, &i) in self.columns.iter().enumerate() {
            let mut v = vec![Z::zero(); d];
            v[i] = 1.into();
            for (j, row) in rows.iter_mut().enumerate() {
                row[col] = v[0].clone();
                v = m
                    .iter()
                    .map(|r| {
                        r.iter()
                            .zip(&v)
                            .map(|([a, b], z)| z * (*a + *b * (self.n + j) as i64))
                            .sum()
                    })
                    .collect();
            }
        }
        let target = E::mk_sub(
            determinant::<SKIP>(&rows, &(0..k).collect::<Vec<_>>()),
            E::Num(Q::from_integer(self.determinant.clone())),
        );
        let problem = Problem {
            variables: vec![],
            assumptions: vec![],
            goal: Relation {
                lhs: target.clone(),
                op: RelOp::Eq,
                rhs: E::int(0),
            },
        };
        let proof = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            denom_guards: vec![],
            steps: vec![L0Rule::PolyIdentity {
                target,
                base: None,
                ideal_terms: vec![],
            }],
            conclusion: 0,
        };
        verify_proof(&problem, &proof, Default::default()).ok()?;
        Some(())
    }
}
