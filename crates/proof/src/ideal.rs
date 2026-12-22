//! Bounded Buchberger completion. Every new basis element has an L0 step.
//! A partial basis is sufficient for a positive membership result.
use crate::CertBuilder;
use expr::{Expr, Monomial, Poly, PolyLimits};
use num_rational::BigRational as Q;
use num_traits::One;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use verify::L0Rule;

type Terms = Vec<(Expr, usize)>;
pub struct Reduction {
    pub remainder: Poly,
    pub terms: Terms,
}
struct Divisor {
    p: Poly,
    step: usize,
    lead: Monomial,
    coeff: Q,
}

fn quotient(a: &Monomial, b: &Monomial) -> Option<Poly> {
    let mut powers = a.powers().clone();
    for (v, k) in b.powers() {
        let e = powers.get_mut(v)?;
        *e = e.checked_sub(*k)?;
    }
    let mut p = Poly::one();
    let lim = PolyLimits::default();
    for (v, e) in powers {
        if e > 0 {
            p = p.mul(&Poly::var(v).pow(e, lim).ok()?, lim).ok()?
        }
    }
    Some(p)
}
fn check(p: &Poly) -> Option<()> {
    (p.num_terms() <= 128
        && p.degree() <= 16
        && p.terms()
            .values()
            .all(|q| q.numer().bits() <= 512 && q.denom().bits() <= 512))
    .then_some(())
}
// Lexicographic order on exponent vectors. The derived Ord of Monomial
// compares sparse map entries and is not a multiplicative term order.
fn key(m: &Monomial, vars: &[String]) -> Vec<u32> {
    vars.iter()
        .map(|v| m.powers().get(v).copied().unwrap_or(0))
        .collect()
}
fn divide(
    mut p: Poly,
    basis: &[Divisor],
    vars: &[String],
    lim: PolyLimits,
    fuel: &mut usize,
) -> Option<Reduction> {
    let mut terms = BTreeMap::new();
    loop {
        check(&p)?;
        let mut ordered: Vec<_> = p.terms().iter().collect();
        ordered.sort_by_cached_key(|(m, _)| std::cmp::Reverse(key(m, vars)));
        let Some((d, factor)) = ordered.into_iter().find_map(|(m, c)| {
            basis
                .iter()
                .find_map(|d| Some((d, quotient(m, &d.lead)?.scale(&(c / &d.coeff)))))
        }) else {
            break;
        };
        *fuel = fuel.checked_sub(1)?;
        let entry = terms.entry(d.step).or_insert_with(Poly::zero);
        *entry = entry.add(&factor, lim).ok()?;
        p = p.sub(&factor.mul(&d.p, lim).ok()?, lim).ok()?;
    }
    Some(Reduction {
        remainder: p,
        terms: terms.into_iter().map(|(id, p)| (p.to_expr(), id)).collect(),
    })
}

impl CertBuilder {
    /// Reduce a target using the current equations. Order variables that
    /// have a linear defining equation first to eliminate them by substitution.
    pub fn reduce_ideal(&mut self, target: &Poly, complete: bool) -> Option<Reduction> {
        let lim = self.limits;
        if self.eq_steps.is_empty() || self.eq_steps.len() > 12 {
            return None;
        }
        let mut vars = BTreeSet::new();
        let mut solved = BTreeSet::new();
        for p in self.eq_steps.keys().chain([target]) {
            check(p)?;
            for m in p.terms().keys() {
                vars.extend(m.powers().keys().cloned())
            }
        }
        if vars.len() > 12 {
            return None;
        }
        for p in self.eq_steps.keys() {
            for v in &vars {
                if p.terms().contains_key(&Monomial::var(v))
                    && p.terms()
                        .keys()
                        .all(|m| m.degree() == 1 || !m.powers().contains_key(v))
                {
                    solved.insert(v.clone());
                    break;
                }
            }
        }
        let mut vars: Vec<_> = vars.into_iter().collect();
        vars.sort_by_key(|v| !solved.contains(v));
        let divisor = |p: Poly, step| -> Option<Divisor> {
            let (m, c) = p.terms().iter().max_by_key(|(m, _)| key(m, &vars))?;
            Some(Divisor {
                lead: m.clone(),
                coeff: c.clone(),
                p,
                step,
            })
        };
        let mut basis: Vec<_> = self
            .eq_steps
            .iter()
            .filter_map(|(p, &id)| divisor(p.clone(), id))
            .collect();
        let mut fuel = 384usize;
        let mut result = divide(target.clone(), &basis, &vars, lim, &mut fuel)?;
        if !complete || result.remainder.is_zero() {
            return Some(result);
        }
        let mut pairs = VecDeque::new();
        for j in 0..basis.len() {
            for i in 0..j {
                pairs.push_back((i, j))
            }
        }
        for _ in 0..64 {
            let Some((i, j)) = pairs.pop_front() else {
                break;
            };
            if basis.len() >= 24 {
                break;
            }
            let (a, b) = (&basis[i], &basis[j]);
            let mut lcm = a.lead.powers().clone();
            for (v, &e) in b.lead.powers() {
                let old = lcm.entry(v.clone()).or_default();
                *old = (*old).max(e);
            }
            let lcm = Monomial::from_powers(lcm);
            if lcm.degree() == a.lead.degree() + b.lead.degree() {
                continue;
            }
            let x = quotient(&lcm, &a.lead)?.scale(&(Q::one() / &a.coeff));
            let y = quotient(&lcm, &b.lead)?.scale(&(-Q::one() / &b.coeff));
            let s = x
                .mul(&a.p, lim)
                .ok()?
                .add(&y.mul(&b.p, lim).ok()?, lim)
                .ok()?;
            let r = divide(s, &basis, &vars, lim, &mut fuel)?;
            if r.remainder.is_zero() {
                continue;
            }
            let mut terms = vec![(x.to_expr(), a.step), (y.to_expr(), b.step)];
            terms.extend(r.terms.into_iter().map(|(e, id)| (Expr::mk_neg(e), id)));
            let step = self.push_step(L0Rule::PolyIdentity {
                target: r.remainder.to_expr(),
                base: None,
                ideal_terms: terms,
            });
            let n = basis.len();
            for k in 0..n {
                pairs.push_back((k, n))
            }
            basis.push(divisor(r.remainder, step)?);
            result = divide(target.clone(), &basis, &vars, lim, &mut fuel)?;
            if result.remainder.is_zero() {
                break;
            }
        }
        Some(result)
    }
}
