//! Bounded exact elimination. Each pivot stores its expansion in the original
//! assumptions. The checker only sees a standard PolyIdentity.
use crate::CertBuilder;
use expr::{Expr, Monomial, Poly, PolyLimits};
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::BTreeMap;
use verify::{L0Rule, ProofCert};

struct Row {
    poly: Poly,
    coordinates: Vec<BigRational>,
}

impl Row {
    fn reduce(&mut self, pivots: &BTreeMap<Monomial, Row>, limits: PolyLimits) -> Option<()> {
        while let Some((key, value)) = self.poly.terms().last_key_value() {
            let Some(pivot) = pivots.get(key) else { break };
            let factor = value / pivot.poly.terms().get(key)?;
            if factor.numer().bits() > 2048 || factor.denom().bits() > 2048 {
                return None;
            }
            for (a, b) in self.coordinates.iter_mut().zip(&pivot.coordinates) {
                if !b.is_zero() {
                    *a -= &factor * b;
                    if a.numer().bits() > 2048 || a.denom().bits() > 2048 {
                        return None;
                    }
                }
            }
            self.poly = self.poly.sub(&pivot.poly.scale(&factor), limits).ok()?;
        }
        Some(())
    }
}

pub(crate) fn combination(
    mut builder: CertBuilder,
    target: &Poly,
    variables: &[String],
) -> Option<ProofCert> {
    let limits = builder.limits;
    let eqs = &builder.eq_steps;
    if eqs.is_empty()
        || eqs.len() > 48
        || target.num_terms() > 256
        || eqs.keys().any(|p| p.num_terms() > 128)
    {
        return None;
    }
    // Try constant coefficients first. Add linear coefficients only for small systems.
    let mut generators: Vec<_> = eqs
        .iter()
        .map(|(p, &id)| (p.clone(), Expr::int(1), id))
        .collect();
    if target.degree() > 1 && (variables.len() + 1) * eqs.len() <= 64 {
        for v in variables {
            for (eq, &id) in eqs {
                if eq.degree() < target.degree() {
                    generators.push((eq.mul(&Poly::var(v), limits).ok()?, Expr::var(v), id));
                }
            }
        }
    }
    if let Some(id) = eliminate(&generators, target, limits) {
        return Some(finish(builder, target, generators, id));
    }
    let checkpoint = builder.steps.len();
    if let Some(r) = builder.reduce_ideal(target, true)
        && r.remainder.is_zero()
    {
        let id = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: None,
            ideal_terms: r.terms,
        });
        return Some(builder.finish(id));
    }
    builder.steps.truncate(checkpoint);
    // Cancellation requires a certificate for the sign of the factor.
    let factors: Vec<_> = builder
        .pos_steps
        .iter()
        .filter(|(q, _)| q.degree() > 0 && q.degree() <= 3)
        .take(8)
        .map(|(q, &id)| (q.clone(), id))
        .collect();
    for (factor, pos_factor_step) in factors {
        let Ok(product) = factor.mul(target, limits) else {
            continue;
        };
        if let Some(r) = builder.reduce_ideal(&product, false)
            && r.remainder.is_zero()
        {
            let product_step = builder.push_step(L0Rule::PolyIdentity {
                target: product.to_expr(),
                base: None,
                ideal_terms: r.terms,
            });
            let id = builder.push_step(L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient: target.to_expr(),
            });
            return Some(builder.finish(id));
        }
    }
    let eqs = &builder.eq_steps;
    // Bounded Macaulay matrix. Products can cancel above the degree of
    // the target, so also try higher degrees for linear conclusions.
    if variables.len() > 8 || eqs.len() > 12 {
        return None;
    }
    let ceiling = target
        .degree()
        .saturating_add(2)
        .clamp(3, 6)
        .min(limits.max_degree);
    let mut frontier = vec![(Poly::one(), 0)];
    'degrees: for degree in 1..=ceiling {
        let mut next = Vec::new();
        for (factor, start) in frontier {
            for (i, v) in variables.iter().enumerate().skip(start) {
                let multiplier = factor.mul(&Poly::var(v), limits).ok()?;
                for (eq, &id) in eqs {
                    if eq.degree() + degree > ceiling
                        || (degree == 1
                            && eq.degree() < target.degree()
                            && (variables.len() + 1) * eqs.len() <= 64)
                    {
                        continue;
                    }
                    if generators.len() >= 160 {
                        break 'degrees;
                    }
                    generators.push((eq.mul(&multiplier, limits).ok()?, multiplier.to_expr(), id));
                }
                if next.len() >= 160 {
                    break 'degrees;
                }
                next.push((multiplier, i));
            }
        }
        frontier = next;
    }
    let coefficients = eliminate(&generators, target, limits)?;
    Some(finish(builder, target, generators, coefficients))
}

type Generator = (Poly, Expr, usize);

fn eliminate(
    generators: &[Generator],
    target: &Poly,
    limits: PolyLimits,
) -> Option<Vec<BigRational>> {
    let n = generators.len();
    let mut pivots = BTreeMap::new();
    let mut goal = Row {
        poly: target.clone(),
        coordinates: vec![BigRational::zero(); n],
    };
    for (i, (poly, _, _)) in generators.iter().enumerate() {
        let mut row = Row {
            poly: poly.clone(),
            coordinates: vec![BigRational::zero(); n],
        };
        row.coordinates[i] = BigRational::one();
        row.reduce(&pivots, limits)?;
        if let Some((key, _)) = row.poly.terms().last_key_value() {
            pivots.insert(key.clone(), row);
            goal.reduce(&pivots, limits)?;
            if goal.poly.is_zero() {
                break;
            }
        }
    }
    if !goal.poly.is_zero() {
        return None;
    }
    Some(goal.coordinates)
}

fn finish(
    mut builder: CertBuilder,
    target: &Poly,
    generators: Vec<Generator>,
    coefficients: Vec<BigRational>,
) -> ProofCert {
    let ideal_terms = generators
        .into_iter()
        .zip(coefficients)
        .filter(|(_, c)| !c.is_zero())
        .map(|((_, x, id), c)| (Expr::mk_mul(Expr::Num(-c), x), id))
        .collect();
    let conclusion = builder.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: None,
        ideal_terms,
    });
    builder.finish(conclusion)
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;
    use verify::Problem;
    #[test]
    fn joins_independent_equations() -> Result<(), Box<dyn std::error::Error>> {
        let mut p = Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: vec![parse_relation("x+y=3")?, parse_relation("x-y=1")?],
            goal: parse_relation("x=2")?,
        };
        for goal in ["x=2", "x*y=2", "x^2+y^2=5"] {
            p.goal = parse_relation(goal)?;
            let c = crate::prove_equality_cert(&p, PolyLimits::default()).ok_or("missing proof")?;
            p.check_proof(&c, PolyLimits::default())?;
        }
        p.goal = parse_relation("x=1")?;
        assert!(crate::prove_equality_cert(&p, PolyLimits::default()).is_none());
        Ok(())
    }
}
