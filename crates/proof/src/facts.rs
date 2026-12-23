//! Facts belong to one builder and refer only to steps in its DAG.
use crate::CertBuilder;
use crate::relocate::shift_rule;
use expr::{Algebraic, Expr, Poly, RelOp, Relation};
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use verify::{L0Rule, Problem, ProofCert};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    Positive,
    Negative,
    Nonnegative,
    Nonpositive,
    Nonzero,
}

/// Explicit domain obligation passed from `proof` to an external solver (`prover`).
/// Keeps `proof` independent of `prover` while enforcing exact predicate and scope checks on import.
#[derive(Clone, Debug)]
pub struct DomainObligation {
    pub problem: Problem,
    pub required_sign: Sign,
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

    /// Validate and atomically import a domain-obligation certificate into this builder.
    /// Rejects case splits, homogenization, radical lifts, denominator guards, or any
    /// certificate that fails independent verification against `obligation.problem`.
    pub fn import_domain_cert(
        &mut self,
        obligation: &DomainObligation,
        cert: &ProofCert,
    ) -> Option<usize> {
        if cert.case_split.is_some()
            || cert.homogenization.is_some()
            || !cert.radical_lifts.is_empty()
            || !cert.denom_guards.is_empty()
            || cert.steps.is_empty()
            || cert.conclusion >= cert.steps.len()
        {
            return None;
        }
        // Reject any residual HomogUnit or out-of-range assumption/root rules.
        for step in &cert.steps {
            match step {
                L0Rule::HomogUnit | L0Rule::RadicalEq(_) | L0Rule::RadicalNonNeg(_) => {
                    return None;
                }
                L0Rule::Assume(i) if *i >= obligation.problem.assumptions.len() => {
                    return None;
                }
                _ => {}
            }
        }
        // Verify goal shape matches the required sign predicate strictly.
        let g = &obligation.problem.goal;
        if g.rhs != Expr::int(0) {
            return None;
        }
        match obligation.required_sign {
            Sign::Nonnegative | Sign::Nonpositive => {
                if g.op != RelOp::Ge {
                    return None;
                }
            }
            Sign::Positive | Sign::Negative => {
                if g.op != RelOp::Gt {
                    return None;
                }
            }
            Sign::Nonzero => {
                if !matches!(g.op, RelOp::Gt | RelOp::Ne) {
                    return None;
                }
            }
        }
        let goal_poly = Poly::from_expr(&g.lhs, self.limits).ok()?;
        // Independent kernel replay against the exact obligation problem before mutating `self`.
        obligation.problem.check_proof(cert, self.limits).ok()?;

        let offset = self.steps.len();
        self.steps
            .extend(cert.steps.iter().map(|r| shift_rule(r, offset)));
        let imported_id = offset + cert.conclusion;

        match obligation.required_sign {
            Sign::Nonnegative | Sign::Nonpositive => {
                self.nonneg_steps.insert(goal_poly, imported_id);
            }
            Sign::Positive | Sign::Negative => {
                self.pos_steps.insert(goal_poly.clone(), imported_id);
                self.nonneg_steps.insert(goal_poly.clone(), imported_id);
                self.nz_steps.insert(goal_poly, imported_id);
            }
            Sign::Nonzero => {
                if g.op == RelOp::Gt {
                    self.pos_steps.insert(goal_poly.clone(), imported_id);
                    self.nonneg_steps.insert(goal_poly.clone(), imported_id);
                }
                self.nz_steps.insert(goal_poly, imported_id);
            }
        }
        Some(imported_id)
    }

    /// Resolve a sign predicate using fast local rules first, then escalating a polynomial
    /// `DomainObligation` over the original problem's variables and assumption indices.
    pub fn resolve_sign_with<F>(
        &mut self,
        parent: &Problem,
        e: &Expr,
        kind: Sign,
        helper: &mut F,
    ) -> Option<usize>
    where
        F: FnMut(&DomainObligation) -> Option<ProofCert>,
    {
        if let Some(id) = self.sign(e, kind) {
            return Some(id);
        }
        if e.has_radicals() || e.has_abs() || !e.denominators().is_empty() {
            return None;
        }
        // Only escalate obligations over original problem variables (blocks circular radical lifts).
        if e.free_vars().iter().any(|v| !parent.variables.contains(v)) {
            return None;
        }
        let p = Poly::from_expr(e, self.limits).ok()?;
        match kind {
            Sign::Nonzero => {
                if let Some(&id) = self.nz_steps.get(&p) {
                    return Some(id);
                }
                if let Some(pos_id) = self.resolve_sign_with(parent, e, Sign::Positive, helper) {
                    let nz_id = self.push_step(L0Rule::InvertPos(pos_id));
                    self.nz_steps.insert(p, nz_id);
                    return Some(nz_id);
                }
                if let Some(neg_id) = self.resolve_sign_with(parent, e, Sign::Negative, helper) {
                    let nz_id = self.push_step(L0Rule::InvertNeg(neg_id));
                    self.nz_steps.insert(p, nz_id);
                    return Some(nz_id);
                }
                None
            }
            Sign::Positive | Sign::Negative | Sign::Nonnegative | Sign::Nonpositive => {
                let (goal_lhs, op) = match kind {
                    Sign::Positive => (e.clone(), RelOp::Gt),
                    Sign::Negative => (Expr::mk_neg(e.clone()), RelOp::Gt),
                    Sign::Nonnegative => (e.clone(), RelOp::Ge),
                    Sign::Nonpositive => (Expr::mk_neg(e.clone()), RelOp::Ge),
                    Sign::Nonzero => unreachable!(),
                };
                let obligation = DomainObligation {
                    problem: Problem {
                        variables: parent.variables.clone(),
                        assumptions: parent.assumptions.clone(),
                        goal: Relation {
                            lhs: goal_lhs,
                            op,
                            rhs: Expr::int(0),
                        },
                    },
                    required_sign: kind,
                };
                let cert = helper(&obligation)?;
                self.import_domain_cert(&obligation, &cert)
            }
        }
    }

    /// Guard every syntactic denominator of `e`, escalating polynomial denominators to `helper`
    /// when fast structural and linear rules cannot establish `d != 0`.
    /// Preserves strict sign (`Fact::Gt(d)` or `Fact::Gt(-d)`) in `denom_guards` so
    /// inequality fraction clearing knows the denominator's sign!
    pub fn guard_all_denominators_with<F>(
        &mut self,
        parent: &Problem,
        e: &Expr,
        helper: &mut F,
    ) -> bool
    where
        F: FnMut(&DomainObligation) -> Option<ProofCert>,
    {
        for d in e.denominators() {
            if self.guard_denominator(&d).is_some() {
                continue;
            }
            let step = self
                .resolve_sign_with(parent, &d, Sign::Positive, helper)
                .or_else(|| self.resolve_sign_with(parent, &d, Sign::Negative, helper))
                .or_else(|| self.resolve_sign_with(parent, &d, Sign::Nonzero, helper));
            let Some(step) = step else {
                return false;
            };
            if !self.denom_guards.iter().any(|(ex, _)| ex == &d) {
                self.denom_guards.push((d, step));
            }
        }
        true
    }

    /// The isolating interval only proposes bounds. Prove each one by
    /// cancelling the positive geometric sum in x^k - c^k.
    pub fn bound_constant_roots(&mut self) -> Option<()> {
        self.bound_constant_roots_for(None)
    }

    /// Adaptive constant-root bracketing. When `target` depends only on constant roots,
    /// refine their isolating intervals in lockstep (up to 64 iterations, 512-bit endpoints)
    /// until `target` separates from zero, then emit L0 `DivPosFactor` steps only for the
    /// final selected brackets.
    pub fn bound_constant_roots_for(&mut self, target: Option<&Poly>) -> Option<()> {
        let lim = self.limits;
        if self.radical_lifts.len() > 6 {
            return None;
        }
        struct RootEntry {
            var: String,
            k: u32,
            value: Q,
            power: Poly,
            terms: Vec<(Expr, usize)>,
            exact: Option<Q>,
            alg: Option<Algebraic>,
        }
        let mut entries = Vec::new();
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
            let is_exact = candidate.pow(k as i32) == value;
            let (exact, alg) = if is_exact {
                (Some(candidate), None)
            } else {
                let mut a = Algebraic::rational(value.clone())?.root(k as usize)?;
                for _ in 0..12 {
                    a.refine()?;
                }
                (None, Some(a))
            };
            entries.push(RootEntry {
                var: lift.var,
                k,
                value,
                power,
                terms: reduction.terms,
                exact,
                alg,
            });
        }

        // Adaptively refine irrational constant roots if `target` is purely in those roots.
        if let Some(t) = target {
            let root_vars: std::collections::BTreeSet<&str> =
                entries.iter().map(|e| e.var.as_str()).collect();
            let target_vars = t.to_expr().free_vars();
            if !target_vars.is_empty()
                && target_vars.iter().all(|v| root_vars.contains(v.as_str()))
                && entries.iter().any(|e| e.alg.is_some())
            {
                let t_expr = t.to_expr();
                for _ in 12..64 {
                    let mut env = std::collections::BTreeMap::new();
                    for e in &entries {
                        let iv = if let Some(ref c) = e.exact {
                            expr::Interval::point(c.clone())
                        } else if let Some(ref a) = e.alg {
                            a.interval().clone()
                        } else {
                            continue;
                        };
                        env.insert(e.var.clone(), iv);
                    }
                    if let Ok(iv) = t_expr.eval_interval(&env, 64)
                        && !iv.contains_zero()
                    {
                        break;
                    }
                    let mut progressed = false;
                    for e in &mut entries {
                        if let Some(ref mut a) = e.alg {
                            let iv = a.interval();
                            if iv.lo().numer().bits() > 512
                                || iv.lo().denom().bits() > 512
                                || iv.hi().numer().bits() > 512
                                || iv.hi().denom().bits() > 512
                            {
                                continue;
                            }
                            if a.refine().is_some() {
                                progressed = true;
                            }
                        }
                    }
                    if !progressed {
                        break;
                    }
                }
            }
        }

        // Emit L0 `DivPosFactor` steps only for the final selected brackets.
        for e in entries {
            let x = Poly::var(&e.var);
            let is_exact = e.exact.is_some();
            let bounds = if let Some(c) = e.exact {
                vec![c]
            } else if let Some(a) = e.alg {
                vec![a.interval().lo().clone(), a.interval().hi().clone()]
            } else {
                continue;
            };
            for c in bounds {
                if !c.is_positive() {
                    continue;
                }
                let mut sum = Poly::zero();
                for j in 0..e.k {
                    sum = sum
                        .add(
                            &x.pow(j, lim).ok()?.scale(&c.pow((e.k - 1 - j) as i32)),
                            lim,
                        )
                        .ok()?;
                }
                let Some(pos) = self.prove_pos(&sum.to_expr()) else {
                    continue;
                };
                let delta = &e.value - c.pow(e.k as i32);
                let reverse = delta.is_negative();
                let mut target = e.power.sub(&Poly::constant(c.pow(e.k as i32)), lim).ok()?;
                let mut diff = x.sub(&Poly::constant(c), lim).ok()?;
                let mut terms = e.terms.clone();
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
                if is_exact {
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
