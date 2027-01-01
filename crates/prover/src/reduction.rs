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
    let raw_target = target.clone();
    let (target, stripped_pos) = if matches!(g.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt) {
        sos::strip_lcm_excess_factor(&mut b, &l, &r, &d, &e, &target, lim)
    } else {
        (target, None)
    };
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
    let mut id = b.push_step(L0Rule::PolyIdentity {
        target: target.to_expr(),
        base,
        ideal_terms: terms,
    });
    if let Some(pos_s) = stripped_pos {
        let mul_s = if strict {
            b.push_step(L0Rule::MulPos(id, pos_s))
        } else {
            b.push_step(L0Rule::MulNonNeg(id, pos_s))
        };
        id = b.push_step(L0Rule::PolyIdentity {
            target: raw_target.to_expr(),
            base: Some(mul_s),
            ideal_terms: vec![],
        });
    }
    let cert = b.finish(id);
    p.check_proof(&cert, lim).ok()?;
    Some(cert)
}

/// Substitute explicit definitions in the AST before polynomial expansion.
/// Supports polynomial right sides and guarded rational right sides (whose
/// denominators are proved nonzero/positive). Proves the difference against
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
    if original.has_radicals() || original.has_abs() {
        return None;
    }
    let mut reduced = original.clone();
    let mut eliminated = BTreeSet::new();
    let mut used_rational_assumps: Vec<usize> = Vec::new();
    for (a_idx, a) in p
        .assumptions
        .iter()
        .enumerate()
        .filter(|(_, a)| a.op == RelOp::Eq)
        .take(12)
    {
        for (l, r) in [(&a.lhs, &a.rhs), (&a.rhs, &a.lhs)] {
            let Expr::Var(v) = l else { continue };
            let vars = r.free_vars();
            if vars.contains(v)
                || !vars.is_disjoint(&eliminated)
                || !reduced.free_vars().contains(v)
                || r.has_radicals()
                || r.has_abs()
            {
                continue;
            }
            let mut forms = expr::Forms::default();
            forms.include(r);
            if forms.nodes > 32 || Poly::rational_from_expr(r, lim).is_err() {
                continue;
            }
            let mut size = expr::Forms::default();
            size.include(&reduced);
            if size.nodes.saturating_mul(forms.nodes) > 2048 {
                return None;
            }
            if !r.denominators().is_empty() {
                used_rational_assumps.push(a_idx);
            }
            reduced = reduced.replace_subtree(l, r);
            eliminated.insert(v.clone());
            break;
        }
    }
    if eliminated.is_empty() {
        return None;
    }
    let mut guard_budget = 8usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        sos::prove_domain_obligation(obligation, &mut guard_budget, lim)
    };
    let mut b = CertBuilder::new(lim);
    b.seed_assumptions(p);
    for &a_idx in &used_rational_assumps {
        let a = &p.assumptions[a_idx];
        if !b.guard_all_denominators_with(p, &a.lhs, &mut guard_helper)
            || !b.guard_all_denominators_with(p, &a.rhs, &mut guard_helper)
        {
            return None;
        }
        let (ln, ld) = Poly::rational_from_expr(&a.lhs, lim).ok()?;
        let (rn, rd) = Poly::rational_from_expr(&a.rhs, lim).ok()?;
        let diff = ln
            .mul(&rd, lim)
            .ok()?
            .sub(&rn.mul(&ld, lim).ok()?, lim)
            .ok()?;
        let step = b.push_step(L0Rule::Assume(a_idx));
        b.eq_steps.entry(diff).or_insert(step);
    }
    if (!original.denominators().is_empty() || !used_rational_assumps.is_empty())
        && (!b.guard_all_denominators_with(p, &g.lhs, &mut guard_helper)
            || !b.guard_all_denominators_with(p, &g.rhs, &mut guard_helper)
            || !b.guard_all_denominators_with(p, &reduced, &mut guard_helper))
    {
        return None;
    }
    let (qn, qd) = Poly::rational_from_expr(&reduced, lim).ok()?;
    let q_neg = if qd == Poly::one() {
        false
    } else {
        b.negative_product(&qd, &Poly::one())?
    };
    let q = if q_neg { qn.neg() } else { qn };
    let base = if matches!(g.op, RelOp::Gt | RelOp::Lt) {
        if qd == Poly::one() {
            b.sign(&reduced, Sign::Positive)
                .or_else(|| b.sign(&q.to_expr(), Sign::Positive))?
        } else {
            b.sign(&q.to_expr(), Sign::Positive)?
        }
    } else if let Some(id) = (qd == Poly::one())
        .then(|| b.sign(&reduced, Sign::Nonnegative))
        .flatten()
        .or_else(|| b.sign(&q.to_expr(), Sign::Nonnegative))
    {
        id
    } else if let Some(id) = block_proof(&mut b, &q, cfg) {
        id
    } else {
        let child_assumps: Vec<Relation> = p
            .assumptions
            .iter()
            .map(|a| {
                if a.lhs.denominators().is_empty()
                    && a.rhs.denominators().is_empty()
                    && !a.lhs.has_radicals()
                    && !a.rhs.has_radicals()
                    && a.lhs.free_vars().is_disjoint(&eliminated)
                    && a.rhs.free_vars().is_disjoint(&eliminated)
                {
                    a.clone()
                } else {
                    Relation {
                        lhs: Expr::int(0),
                        op: RelOp::Eq,
                        rhs: Expr::int(0),
                    }
                }
            })
            .collect();
        let ob = proof::DomainObligation {
            problem: Problem {
                variables: p.variables.clone(),
                assumptions: child_assumps,
                goal: Relation {
                    lhs: q.to_expr(),
                    op: RelOp::Ge,
                    rhs: Expr::int(0),
                },
            },
            required_sign: Sign::Nonnegative,
        };
        let cert = sos::prove_inequality_sos_no_homog(
            &ob.problem,
            cfg.max_multiplier_degree.max(2),
            cfg.max_sos_degree,
            cfg.max_sos_vars,
            lim,
        )?;
        b.import_domain_cert(&ob, &cert)?
    };
    let (tn, td) = Poly::rational_from_expr(&original, lim).ok()?;
    let t_neg = if td == Poly::one() {
        false
    } else {
        b.negative_product(&td, &Poly::one())?
    };
    let target = if t_neg { tn.neg() } else { tn };
    // Match `target * qd_pos` against `q * td_pos` modulo the polynomial equality ideal.
    let qd_pos = if q_neg { qd.neg() } else { qd };
    let td_pos = if t_neg { td.neg() } else { td };
    let (lhs_poly, rhs_poly, base_step) = if qd_pos == Poly::one() && td_pos == Poly::one() {
        (target.clone(), q, base)
    } else {
        let qd_step = b.sign(&qd_pos.to_expr(), Sign::Positive)?;
        let td_step = b.sign(&td_pos.to_expr(), Sign::Positive)?;
        let _ = qd_step;
        let scaled_base = if td_pos == Poly::one() {
            base
        } else {
            b.push_step(L0Rule::MulNonNeg(base, td_step))
        };
        (
            target.mul(&qd_pos, lim).ok()?,
            q.mul(&td_pos, lim).ok()?,
            scaled_base,
        )
    };
    let delta = lhs_poly.sub(&rhs_poly, lim).ok()?;
    let r = b.reduce_ideal(&delta, true)?;
    if !r.remainder.is_zero() {
        return None;
    }
    let id = b.push_step(L0Rule::PolyIdentity {
        target: lhs_poly.to_expr(),
        base: Some(base_step),
        ideal_terms: r.terms,
    });
    let final_id = if qd_pos == Poly::one() {
        id
    } else {
        let qd_pos_step = b.sign(&qd_pos.to_expr(), Sign::Positive)?;
        b.push_step(L0Rule::DivPosFactor {
            product_step: id,
            pos_factor_step: qd_pos_step,
            quotient: target.to_expr(),
        })
    };
    let cert = b.finish(final_id);
    p.check_proof(&cert, lim).ok()?;
    Some(cert)
}
