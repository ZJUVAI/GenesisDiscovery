//! Lower to polynomial subgoals, then lift the proof back to the input DAG.
use crate::{ProverConfig, sos};
use expr::{Expr, Poly, PolyLimits, RelOp, Relation};
use proof::{CertBuilder, Sign, relocate::shift_rule};
use std::collections::BTreeSet;
use verify::{L0Rule, Problem, ProofCert};

/// Connected components of the variable co-occurrence graph. Constants
/// have no edges and can be proved once for the whole sum.
pub fn blocks(p: &Poly, lim: PolyLimits) -> Option<Vec<Poly>> {
    if p.num_terms() > 256 {
        return None;
    }
    let mut parts: Vec<(BTreeSet<String>, Poly)> = Vec::new();
    let mut constant = Poly::zero();
    for (m, c) in p.terms() {
        if m.is_one() {
            constant = Poly::constant(c.clone());
            continue;
        }
        let mut vars: BTreeSet<_> = m.powers().keys().cloned().collect();
        let mut term = Poly::constant(c.clone());
        for (v, &k) in m.powers() {
            term = term.mul(&Poly::var(v).pow(k, lim).ok()?, lim).ok()?
        }
        for i in (0..parts.len()).rev() {
            if !vars.is_disjoint(&parts[i].0) {
                let (other, q) = parts.swap_remove(i);
                vars.extend(other);
                term = term.add(&q, lim).ok()?;
            }
        }
        parts.push((vars, term));
    }
    let mut out: Vec<_> = parts.into_iter().map(|(_, q)| q).collect();
    // Allocate the exact minimum offset to independent univariate quadratics.
    for q in &mut out {
        let vars = q.to_expr().free_vars();
        if q.degree() != 2 || vars.len() != 1 {
            continue;
        }
        let v = expr::Monomial::var(vars.first()?);
        let Some(a) = q.terms().get(&v.mul(&v, lim).ok()?) else {
            continue;
        };
        let Some(b) = q.terms().get(&v) else { continue };
        if a <= &num_rational::BigRational::from_integer(0.into()) {
            continue;
        }
        let offset =
            Poly::constant(b * b / (a * num_rational::BigRational::from_integer(4.into())));
        *q = q.add(&offset, lim).ok()?;
        constant = constant.sub(&offset, lim).ok()?;
    }
    if !constant.is_zero() {
        out.push(constant)
    }
    Some(out)
}

fn block_proof(b: &mut CertBuilder, p: &Poly, config: &ProverConfig) -> Option<usize> {
    let expr = p.to_expr();
    if let Some(id) = b.sign(&expr, Sign::Nonnegative) {
        return Some(id);
    }
    let vars = expr.free_vars();
    if vars.len() > config.max_sos_vars || p.degree() > config.max_sos_degree || vars.is_empty() {
        return None;
    }
    let child = Problem {
        variables: vars.into_iter().collect(),
        assumptions: vec![],
        goal: Relation {
            lhs: expr,
            op: RelOp::Ge,
            rhs: Expr::int(0),
        },
    };
    let cert = sos::prove_inequality_sos_no_homog(
        &child,
        0,
        config.max_sos_degree,
        config.max_sos_vars,
        b.limits,
    )?;
    child.check_proof(&cert, b.limits).ok()?;
    if cert.case_split.is_some()
        || cert.homogenization.is_some()
        || !cert.radical_lifts.is_empty()
        || !cert.denom_guards.is_empty()
    {
        return None;
    }
    let offset = b.steps.len();
    b.steps
        .extend(cert.steps.iter().map(|r| shift_rule(r, offset)));
    Some(offset + cert.conclusion)
}

pub fn prove_reduced(p: &Problem, cfg: &ProverConfig, lim: PolyLimits) -> Option<ProofCert> {
    let g = &p.goal;
    let roots = g.lhs.has_radicals() || g.rhs.has_radicals();
    let equations = p.assumptions.iter().any(|r| r.op == RelOp::Eq);
    if !roots
        && !equations
        && (p.variables.len() < 2
            || !g.lhs.denominators().is_empty()
            || !g.rhs.denominators().is_empty())
    {
        return None;
    }
    if g.op == RelOp::Eq && !roots {
        return None;
    }
    let mut guard_budget = 8usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        sos::prove_domain_obligation(obligation, &mut guard_budget, lim)
    };
    let (mut b, l, r) = proof::lift_roots_with(p, lim, true, &mut guard_helper)?;
    if !b.guard_all_denominators_with(p, &l, &mut guard_helper)
        || !b.guard_all_denominators_with(p, &r, &mut guard_helper)
    {
        return None;
    }
    let (a, d) = Poly::rational_from_expr(&l, lim).ok()?;
    let (c, e) = Poly::rational_from_expr(&r, lim).ok()?;
    let mut target = a.mul(&e, lim).ok()?.sub(&c.mul(&d, lim).ok()?, lim).ok()?;
    let negative = b.negative_product(&d, &e);
    if negative.is_none() && !matches!(g.op, RelOp::Eq | RelOp::Ne) {
        return None;
    }
    if matches!(g.op, RelOp::Lt | RelOp::Le) ^ (negative == Some(true)) {
        target = target.neg()
    }
    if target.num_terms() > 256 {
        return None;
    }
    if roots {
        b.bound_constant_roots_for(Some(&target))?;
    }
    let strict = matches!(g.op, RelOp::Lt | RelOp::Gt | RelOp::Ne);
    let mut reduced = target.clone();
    let mut terms = Vec::new();
    if !b.eq_steps.is_empty()
        && let Some(red) = b.reduce_ideal(&target, false)
    {
        reduced = red.remainder;
        terms = red.terms;
    }
    let base = if g.op == RelOp::Eq {
        if !reduced.is_zero() {
            return None;
        }
        None
    } else if strict {
        Some(b.sign(&reduced.to_expr(), Sign::Positive)?)
    } else {
        let parts = blocks(&reduced, lim)?;
        if parts.len() > 24 {
            return None;
        }
        let num_components = parts.iter().filter(|q| q.degree() > 0).count();
        if num_components <= 1 && terms.is_empty() && !roots {
            return None;
        }
        if let Some(id) = b.sign(&reduced.to_expr(), Sign::Nonnegative) {
            Some(id)
        } else if num_components <= 1 {
            if terms.is_empty() || reduced.to_expr().free_vars().len() >= p.variables.len() {
                return None;
            }
            Some(block_proof(&mut b, &reduced, cfg)?)
        } else {
            let mut sum = None;
            for part in parts {
                let id = block_proof(&mut b, &part, cfg)?;
                sum = Some(match sum {
                    None => id,
                    Some(prev) => b.push_step(L0Rule::AddNonNeg(prev, id)),
                });
            }
            Some(sum?)
        }
    };
    let id = b.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base,
        ideal_terms: terms,
    });
    let cert = b.finish(id);
    p.check_proof(&cert, lim).ok()?;
    Some(cert)
}

/// Substitute explicit definitions in the AST before polynomial expansion.
/// Only polynomial right sides are eligible. Prove the difference against
/// the original equations before importing any child proof.
pub fn substitute(p: &Problem, cfg: &ProverConfig, lim: PolyLimits) -> Option<ProofCert> {
    let g = &p.goal;
    if !matches!(g.op, RelOp::Ge | RelOp::Le | RelOp::Gt | RelOp::Lt) {
        return None;
    }
    let mut original = Expr::mk_sub(g.lhs.clone(), g.rhs.clone());
    if matches!(g.op, RelOp::Le | RelOp::Lt) {
        original = Expr::mk_neg(original)
    }
    if !original.denominators().is_empty() || original.has_radicals() || original.has_abs() {
        return None;
    }
    let mut reduced = original.clone();
    let mut eliminated = BTreeSet::new();
    for a in p.assumptions.iter().filter(|a| a.op == RelOp::Eq).take(12) {
        for (l, r) in [(&a.lhs, &a.rhs), (&a.rhs, &a.lhs)] {
            let Expr::Var(v) = l else { continue };
            let vars = r.free_vars();
            if vars.contains(v)
                || !vars.is_disjoint(&eliminated)
                || !reduced.free_vars().contains(v)
                || !r.denominators().is_empty()
            {
                continue;
            }
            let mut forms = expr::Forms::default();
            forms.include(r);
            if forms.nodes > 32 || Poly::from_expr(r, lim).is_err() {
                continue;
            }
            let mut size = expr::Forms::default();
            size.include(&reduced);
            if size.nodes.saturating_mul(forms.nodes) > 2048 {
                return None;
            }
            reduced = reduced.replace_subtree(l, r);
            eliminated.insert(v.clone());
            break;
        }
    }
    if eliminated.is_empty() {
        return None;
    }
    let q = Poly::from_expr(&reduced, lim).ok()?;
    let mut b = CertBuilder::new(lim);
    b.seed_assumptions(p);
    let base = if matches!(g.op, RelOp::Gt | RelOp::Lt) {
        b.sign(&reduced, Sign::Positive)?
    } else if let Some(id) = b.sign(&reduced, Sign::Nonnegative) {
        id
    } else {
        block_proof(&mut b, &q, cfg)?
    };
    let target = Poly::from_expr(&original, lim).ok()?;
    let delta = target.sub(&q, lim).ok()?;
    let r = b.reduce_ideal(&delta, true)?;
    if !r.remainder.is_zero() {
        return None;
    }
    let id = b.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base: Some(base),
        ideal_terms: r.terms,
    });
    let cert = b.finish(id);
    p.check_proof(&cert, lim).ok()?;
    Some(cert)
}
