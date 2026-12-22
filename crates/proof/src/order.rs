//! Exact Fourier-Motzkin elimination. Treat each nonconstant monomial as
//! an independent coordinate. This relaxation can miss proofs but every
//! successful projection gives an identity in the original polynomials.
use crate::CertBuilder;
use expr::{Expr, Poly, PolyLimits, RelOp};
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use verify::{L0Rule, Problem, ProofCert};

#[derive(Clone, Copy)]
enum Source {
    Goal,
    Bound(usize, bool),
    Equation(usize, i64),
}

struct Row {
    poly: Poly,
    weights: Vec<Q>,
}

fn small(q: &Q) -> bool {
    q.numer().bits() <= 512 && q.denom().bits() <= 512
}

impl CertBuilder {
    /// Derive target >= 0 (or > 0). Do not change the DAG on search failure.
    pub fn derive_order(&mut self, target: &Poly, strict: bool) -> Option<usize> {
        if target.num_terms() > 16 || self.nonneg_steps.len() + 2 * self.eq_steps.len() > 32 {
            return None;
        }
        let mut inputs = vec![(target.neg(), Source::Goal)];
        for (p, &id) in &self.nonneg_steps {
            if p.as_constant().is_some() || p.num_terms() > 16 {
                continue;
            }
            let pos = self.pos_steps.get(p);
            inputs.push((
                p.clone(),
                Source::Bound(pos.copied().unwrap_or(id), pos.is_some()),
            ));
        }
        for (p, &id) in &self.eq_steps {
            if p.num_terms() > 16 {
                continue;
            }
            inputs.push((p.clone(), Source::Equation(id, 1)));
            inputs.push((p.neg(), Source::Equation(id, -1)));
        }
        let n = inputs.len();
        let mut rows = Vec::new();
        let mut sources = Vec::new();
        for (i, (poly, source)) in inputs.into_iter().enumerate() {
            if !poly.terms().values().all(small) {
                return None;
            }
            let mut weights = vec![Q::zero(); n];
            weights[i] = Q::one();
            rows.push(Row { poly, weights });
            sources.push(source);
        }
        let mut budget = 256usize;
        loop {
            // A constant row c = sum(w_i p_i) - w_0 target gives
            // target = (sum(w_i p_i) - c) / w_0.
            for row in &rows {
                if row.weights[0].is_zero() {
                    continue;
                }
                let Some(c) = row.poly.as_constant() else {
                    continue;
                };
                if c.is_positive()
                    || (strict
                        && c.is_zero()
                        && !sources
                            .iter()
                            .zip(&row.weights)
                            .any(|(s, w)| matches!(s, Source::Bound(_, true)) && w.is_positive()))
                {
                    continue;
                }
                return Some(self.emit_order(target, &sources, &row.weights, -c));
            }
            let mut counts = std::collections::BTreeMap::new();
            for r in &rows {
                for (m, c) in r.poly.terms() {
                    if m.is_one() {
                        continue;
                    }
                    let pair = counts.entry(m).or_insert([0usize; 2]);
                    pair[usize::from(c.is_positive())] += 1;
                }
            }
            if counts.len() > 16 {
                return None;
            }
            let (key, [a, b]) = counts.into_iter().min_by_key(|(_, v)| v[0] * v[1])?;
            budget = budget.checked_sub(a * b)?;
            let key = key.clone();
            let (mut pos, mut neg, mut next) = (Vec::new(), Vec::new(), Vec::new());
            for r in rows {
                match r.poly.terms().get(&key) {
                    None => next.push(r),
                    Some(c) if c.is_positive() => pos.push(r),
                    Some(_) => neg.push(r),
                }
            }
            if next.len() + a * b > 96 {
                return None;
            }
            for p in &pos {
                for q in &neg {
                    let x = -&q.poly.terms()[&key];
                    let y = &p.poly.terms()[&key];
                    let poly = p.poly.scale(&x).add(&q.poly.scale(y), self.limits).ok()?;
                    let weights: Vec<_> = p
                        .weights
                        .iter()
                        .zip(&q.weights)
                        .map(|(u, v)| u * &x + v * y)
                        .collect();
                    if !weights.iter().chain(poly.terms().values()).all(small) {
                        return None;
                    }
                    next.push(Row { poly, weights });
                }
            }
            rows = next;
        }
    }

    fn emit_order(&mut self, target: &Poly, sources: &[Source], weights: &[Q], slack: Q) -> usize {
        let scale = &weights[0];
        let mut base = slack
            .is_positive()
            .then(|| self.push_step(L0Rule::ConstPos(slack / scale)));
        let mut ideal_terms = Vec::new();
        for (&source, w) in sources.iter().zip(weights) {
            if w.is_zero() {
                continue;
            }
            let k = w / scale;
            match source {
                Source::Goal => (),
                Source::Equation(id, sign) => {
                    ideal_terms.push((Expr::Num(if sign > 0 { k } else { -k }), id))
                }
                Source::Bound(id, pos) => {
                    let term = if k.is_one() {
                        id
                    } else {
                        let factor = self.push_step(L0Rule::ConstPos(k));
                        self.push_step(if pos {
                            L0Rule::MulPos(factor, id)
                        } else {
                            L0Rule::MulNonNeg(factor, id)
                        })
                    };
                    base = Some(match base {
                        None => term,
                        Some(prev) => self.push_step(L0Rule::AddNonNeg(prev, term)),
                    });
                }
            }
        }
        let base = base.unwrap_or_else(|| self.push_step(L0Rule::SquareNonNeg(Expr::int(0))));
        self.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(base),
            ideal_terms,
        })
    }
}

pub fn prove_order_cert(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let g = &problem.goal;
    let strict = matches!(g.op, RelOp::Lt | RelOp::Gt | RelOp::Ne);
    if g.op == RelOp::Eq || problem.assumptions.is_empty() {
        return None;
    }
    let lhs = Poly::from_expr(&g.lhs, limits).ok()?;
    let rhs = Poly::from_expr(&g.rhs, limits).ok()?;
    let diff = lhs.sub(&rhs, limits).ok()?;
    if diff.num_terms() > 16 {
        return None;
    }
    let target = if matches!(g.op, RelOp::Lt | RelOp::Le) {
        diff.neg()
    } else {
        diff
    };
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    let id = builder.derive_order(&target, strict).or_else(|| {
        if g.op == RelOp::Ne {
            builder.derive_order(&target.neg(), true)
        } else {
            None
        }
    })?;
    Some(builder.finish(id))
}
