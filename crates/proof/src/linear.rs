//! Bounded exact elimination. Each pivot stores its expansion in the original
//! assumptions. The checker only sees a standard PolyIdentity.
use crate::CertBuilder;
use expr::{Expr, Monomial, Poly, PolyLimits};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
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
    // Positive radical equality: split `target = A - B` into positive-coefficient parts.
    // If `A > 0` and `B > 0`, factor `A^k - B^k = (A - B) * S_k(A, B)` with `S_k(A, B) > 0`,
    // prove `A^k - B^k = 0` modulo the radical ideal, and cancel `S_k(A, B)` via `DivPosFactor`.
    if !builder.radical_lifts.is_empty()
        && let Some(id) = prove_positive_radical_eq(&mut builder, target, limits)
    {
        return Some(builder.finish(id));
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

/// Prove `target = 0` when `target = A - B` with `A > 0` and `B > 0` by factoring
/// `A^k - B^k = (A - B) * S_k(A, B)` for `k in {2, 3, 4}`, proving `S_k(A, B) > 0`
/// and `A^k - B^k = 0` modulo the lifted radical ideal, and applying `DivPosFactor`.
fn prove_positive_radical_eq(
    builder: &mut CertBuilder,
    target: &Poly,
    limits: PolyLimits,
) -> Option<usize> {
    if target.is_zero() || target.num_terms() > 16 || target.degree() > 4 {
        return None;
    }
    let mut pos_terms = BTreeMap::new();
    let mut neg_terms = BTreeMap::new();
    for (m, c) in target.terms() {
        if c.is_positive() {
            pos_terms.insert(m.clone(), c.clone());
        } else if c.is_negative() {
            neg_terms.insert(m.clone(), -c);
        }
    }
    if pos_terms.is_empty() || neg_terms.is_empty() {
        return None;
    }
    let a = Poly::from_terms(pos_terms);
    let b = Poly::from_terms(neg_terms);
    if builder.prove_pos(&a.to_expr()).is_none() || builder.prove_pos(&b.to_expr()).is_none() {
        return None;
    }
    for k in [2u32, 3, 4] {
        let mut s_k = Poly::zero();
        let mut ok = true;
        for j in 0..k {
            let Some(aj) = a.pow(j, limits).ok() else {
                ok = false;
                break;
            };
            let Some(bk) = b.pow(k - 1 - j, limits).ok() else {
                ok = false;
                break;
            };
            let Some(term) = aj.mul(&bk, limits).ok() else {
                ok = false;
                break;
            };
            let Some(next) = s_k.add(&term, limits).ok() else {
                ok = false;
                break;
            };
            s_k = next;
        }
        if !ok || s_k.num_terms() > 128 || s_k.degree() > limits.max_degree {
            continue;
        }
        let Ok(product) = s_k.mul(target, limits) else {
            continue;
        };
        if product.num_terms() > 128 || product.degree() > limits.max_degree {
            continue;
        }
        let checkpoint = builder.steps.len();
        if let Some(r) = builder.reduce_ideal(&product, true)
            && r.remainder.is_zero()
            && let Some(pos_factor_step) = builder.prove_pos(&s_k.to_expr())
        {
            let product_step = builder.push_step(L0Rule::PolyIdentity {
                target: product.to_expr(),
                base: None,
                ideal_terms: r.terms,
            });
            return Some(builder.push_step(L0Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient: target.to_expr(),
            }));
        }
        builder.steps.truncate(checkpoint);
    }
    None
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
