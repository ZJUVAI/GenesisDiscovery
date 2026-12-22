//! Facts belong to one builder and refer only to steps in its DAG.
use crate::CertBuilder;
use expr::{Algebraic, Expr, Poly};
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use verify::L0Rule;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    Positive,
    Negative,
    Nonnegative,
    Nonpositive,
    Nonzero,
}

impl CertBuilder {
    /// Sign of the denominator after clearing both sides of a relation.
    /// An unknown sign does not permit an inequality to change direction.
    pub fn negative_product(&mut self, left: &Poly, right: &Poly) -> Option<bool> {
        let mut negative = false;
        for q in [left, right] {
            if q == &Poly::one() || self.sign(&q.to_expr(), Sign::Positive).is_some() {
                continue;
            }
            self.sign(&q.to_expr(), Sign::Negative)?;
            negative = !negative;
        }
        Some(negative)
    }

    /// Negative predicates return a proof for the negated polynomial.
    pub fn sign(&mut self, e: &Expr, kind: Sign) -> Option<usize> {
        let p = Poly::from_expr(e, self.limits).ok()?;
        match kind {
            Sign::Negative => return self.sign(&Expr::mk_neg(e.clone()), Sign::Positive),
            Sign::Nonpositive => return self.sign(&Expr::mk_neg(e.clone()), Sign::Nonnegative),
            Sign::Nonzero => {
                if let Some(&id) = self.nz_steps.get(&p) {
                    return Some(id);
                }
                let id = if let Some(i) = self.sign(e, Sign::Positive) {
                    self.push_step(L0Rule::InvertPos(i))
                } else {
                    let i = self.sign(e, Sign::Negative)?;
                    self.push_step(L0Rule::InvertNeg(i))
                };
                self.nz_steps.insert(p, id);
                return Some(id);
            }
            _ => (),
        }
        let strict = kind == Sign::Positive;
        let direct = if strict {
            self.prove_pos(e)
        } else {
            self.prove_nonneg(e)
        };
        if let Some(id) = direct {
            return Some(id);
        }
        let id = self.derive_order(&p, strict)?;
        self.nonneg_steps.insert(p.clone(), id);
        if strict {
            self.pos_steps.insert(p.clone(), id);
            self.nz_steps.insert(p, id);
        }
        Some(id)
    }

    /// The isolating interval only proposes bounds. Prove each one by
    /// cancelling the positive geometric sum in x^k - c^k.
    pub fn bound_constant_roots(&mut self) -> Option<()> {
        let lim = self.limits;
        if self.radical_lifts.len() > 6 {
            return None;
        }
        for lift in self.radical_lifts.clone() {
            let x = Poly::var(&lift.var);
            let power = x.pow(lift.degree, lim).ok()?;
            let reduction = self.reduce_ideal(&power, false)?;
            let Some(value) = reduction.remainder.as_constant() else {
                continue;
            };
            if !value.is_positive() || value.numer().bits() > 128 || value.denom().bits() > 128 {
                continue;
            }
            let k = lift.degree;
            let candidate = Q::new(value.numer().nth_root(k), value.denom().nth_root(k));
            let exact = candidate.pow(k as i32) == value;
            let bounds = if exact {
                vec![candidate]
            } else {
                let mut a = Algebraic::rational(value.clone())?.root(k as usize)?;
                for _ in 0..12 {
                    a.refine()?
                }
                vec![a.interval().lo().clone(), a.interval().hi().clone()]
            };
            for c in bounds {
                if !c.is_positive() {
                    continue;
                }
                let mut sum = Poly::zero();
                for j in 0..k {
                    sum = sum
                        .add(&x.pow(j, lim).ok()?.scale(&c.pow((k - 1 - j) as i32)), lim)
                        .ok()?;
                }
                let Some(pos) = self.prove_pos(&sum.to_expr()) else {
                    continue;
                };
                let delta = &value - c.pow(k as i32);
                let reverse = delta.is_negative();
                let mut target = power.sub(&Poly::constant(c.pow(k as i32)), lim).ok()?;
                let mut diff = x.sub(&Poly::constant(c), lim).ok()?;
                let mut terms = reduction.terms.clone();
                if reverse {
                    target = target.neg();
                    diff = diff.neg();
                    for (t, _) in &mut terms {
                        *t = Expr::mk_neg(t.clone())
                    }
                }
                let base =
                    (!delta.is_zero()).then(|| self.push_step(L0Rule::ConstPos(delta.abs())));
                let product_step = self.push_step(L0Rule::PolyIdentity {
                    target: target.to_expr(),
                    base,
                    ideal_terms: terms,
                });
                let id = self.push_step(L0Rule::DivPosFactor {
                    product_step,
                    pos_factor_step: pos,
                    quotient: diff.to_expr(),
                });
                if exact {
                    self.eq_steps.insert(diff, id);
                } else {
                    self.pos_steps.insert(diff.clone(), id);
                    self.nonneg_steps.insert(diff.clone(), id);
                    self.nz_steps.insert(diff, id);
                }
            }
        }
        Some(())
    }
}
