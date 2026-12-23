//! Compile exact LDL factors to checked scalar lemmas and L0 squares.
//! The checker has no matrix axiom and never receives trusted pivots.
use crate::{
    ProverConfig,
    engine::{Action, Policy, derive},
    planner::SearchBudget,
};
use algebra::{
    extension::Extension,
    field::{Ring, ldlt},
};
use expr::{
    Expr, Poly, PolyLimits, RelOp,
    logic::{Formula as F, Lower},
    objects::Gram,
};
use proof::CertBuilder;
use std::collections::BTreeMap;
use verify::{
    L0Rule as R,
    logic::{Certificate, Goal, Rule},
};

struct Plan {
    root: Goal,
    lemmas: Vec<F>,
    sum: verify::ProofCert,
}
impl Policy for Plan {
    fn actions(&self, g: &Goal) -> Vec<Action> {
        if *g == self.root {
            return vec![Action::Logic(Rule::Have(self.lemmas.clone()))];
        }
        if g.target == self.root.target {
            return vec![Action::Logic(Rule::L0(Box::new(self.sum.clone())))];
        }
        if g.context.variables().len() != 1 {
            return vec![Action::Logic(Rule::Restrict(vec!["alpha".into()]))];
        }
        vec![Action::Partition, Action::Logic(Rule::Real)]
    }
}

pub fn prove(matrix: &Gram, cfg: &ProverConfig, budget: &SearchBudget) -> Option<Certificate> {
    let statement = matrix.statement()?;
    let root = Goal::new(&statement)?;
    let F::Atom(goal) = &statement.goal else {
        return None;
    };
    let lim = PolyLimits::default();
    let field = Extension::new(
        matrix.polynomial.clone(),
        matrix.lo.clone(),
        matrix.hi.clone(),
    )?;
    let values = matrix
        .entries
        .iter()
        .map(|row| {
            row.iter()
                .map(|c| field.element(c.clone()))
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()?;
    let factors = ldlt(&values)?;
    let mut b = CertBuilder::new(lim);
    let mut lemmas = vec![];
    let mut residual = Poly::from_expr(&goal.lhs, lim).ok()?;
    let mut sum = b.push_step(R::SquareNonNeg(Expr::int(0)));
    let offset = statement.assumptions.len();
    for (j, w) in factors.diagonal.iter().enumerate() {
        if w.zero_test()? {
            continue;
        }
        let d = Gram::coefficient(w.coefficients())?;
        let mut linear = Poly::zero();
        for (i, row) in factors.lower.iter().enumerate().skip(j) {
            let c = Gram::coefficient(row[j].coefficients())?;
            let term = Expr::mk_mul(c, Gram::axis(i));
            linear = linear.add(&Poly::from_expr(&term, lim).ok()?, lim).ok()?
        }
        let weighted = Poly::from_expr(&d, lim)
            .ok()?
            .mul(&linear.pow(2, lim).ok()?, lim)
            .ok()?;
        residual = residual.sub(&weighted, lim).ok()?;
        let weight = b.push_step(R::Assume(offset + lemmas.len()));
        lemmas.push(F::atom(d, RelOp::Ge, Expr::int(0)));
        let square = b.push_step(R::SquareNonNeg(linear.to_expr()));
        let next = b.push_step(R::MulNonNeg(weight, square));
        sum = b.push_step(R::AddNonNeg(sum, next));
    }
    // Group the residual by vector monomial. Each coefficient must vanish
    // at the selected root, including when its defining polynomial factors.
    let mut grouped = BTreeMap::new();
    for (m, q) in residual.terms() {
        let mut powers = m.powers().clone();
        let k = powers.remove("alpha").unwrap_or_default();
        let axis = expr::Monomial::from_powers(powers);
        let c = Poly::var("alpha").pow(k, lim).ok()?.scale(q);
        let v = grouped.entry(axis).or_insert_with(Poly::zero);
        *v = v.add(&c, lim).ok()?;
    }
    let mut ideal_terms = vec![];
    for (m, c) in grouped {
        let multiplier = Poly::from_terms(BTreeMap::from([(m, num_traits::One::one())])).to_expr();
        let step = b.push_step(R::Assume(offset + lemmas.len()));
        lemmas.push(F::atom(c.to_expr(), RelOp::Eq, Expr::int(0)));
        ideal_terms.push((multiplier, step));
    }
    let last = b.push_step(R::PolyIdentity {
        target: goal.lhs.clone(),
        base: Some(sum),
        ideal_terms,
    });
    let sum = b.finish(last);
    if lemmas.is_empty() {
        let c = Certificate::from(sum);
        c.check_source(matrix)?;
        return Some(c);
    }
    derive(matrix, &Plan { root, lemmas, sum }, cfg, budget)
}
