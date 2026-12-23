//! Shared polynomial lowering for equalities and SOS. Keep the original
//! statement for replay. Each new variable needs a domain proof.
use crate::{CertBuilder, DomainObligation, Sign};
use expr::{Expr, Poly, PolyLimits, RelOp};
use std::collections::BTreeSet;
use verify::{L0Rule, Problem, ProofCert, RadicalLift};

pub fn lift_roots(
    problem: &Problem,
    limits: PolyLimits,
    include_assumptions: bool,
) -> Option<(CertBuilder, Expr, Expr)> {
    lift_roots_with(problem, limits, include_assumptions, &mut |_| None)
}

pub fn lift_roots_with<F>(
    problem: &Problem,
    limits: PolyLimits,
    include_assumptions: bool,
    helper: &mut F,
) -> Option<(CertBuilder, Expr, Expr)>
where
    F: FnMut(&DomainObligation) -> Option<ProofCert>,
{
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();

    let mut radicands: Vec<(Expr, u32)> = lifted_lhs
        .sqrt_radicands()
        .into_iter()
        .chain(lifted_rhs.sqrt_radicands())
        .map(|r| (r, 2u32))
        .collect();
    radicands.extend(lifted_lhs.frac_power_radicands());
    radicands.extend(lifted_rhs.frac_power_radicands());
    if include_assumptions {
        for a in &problem.assumptions {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                radicands.extend(a.lhs.sqrt_radicands().into_iter().map(|r| (r, 2u32)));
                radicands.extend(a.rhs.sqrt_radicands().into_iter().map(|r| (r, 2u32)));
                radicands.extend(a.lhs.frac_power_radicands());
                radicands.extend(a.rhs.frac_power_radicands());
            }
        }
    }
    // A proper subexpression has fewer nested radicals. Keep the original
    // order among independent roots so SDP variable order stays stable.
    radicands
        .sort_by_cached_key(|(r, _)| r.sqrt_radicands().len() + r.frac_power_radicands().len());
    let mut seen_rad: BTreeSet<(Expr, u32)> = BTreeSet::new();
    let mut lift_idx = 0usize;

    for (rad, deg) in radicands {
        let mut rad = rad;
        if rad.has_radicals() {
            for lift in &builder.radical_lifts {
                rad = rad.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            }
        }
        if !seen_rad.insert((rad.clone(), deg)) {
            continue;
        }
        // Guard denominators inside `rad` (e.g., `sqrt((a^2+b^2)/2)` or `sqrt(a/b)`).
        if !builder.guard_all_denominators_with(problem, &rad, helper) {
            return None;
        }
        let (rad_n, rad_d) = Poly::rational_from_expr(&rad, limits).ok()?;
        let (rad_n, rad_d) = if builder.negative_product(&rad_d, &Poly::one()) == Some(true) {
            (rad_n.neg(), rad_d.neg())
        } else {
            (rad_n, rad_d)
        };
        let rad_n_expr = rad_n.to_expr();
        let (nonneg_step, is_strict_pos) = if let Some(ps) =
            builder.resolve_sign_with(problem, &rad_n_expr, Sign::Positive, helper)
        {
            (ps, true)
        } else {
            (
                builder.resolve_sign_with(problem, &rad_n_expr, Sign::Nonnegative, helper)?,
                false,
            )
        };
        let fresh_var = loop {
            let v = format!("__r{lift_idx}");
            lift_idx += 1;
            if !problem.variables.contains(&v) {
                break v;
            }
        };
        let lift_id = builder.radical_lifts.len();
        builder.radical_lifts.push(RadicalLift {
            var: fresh_var.clone(),
            radicand: rad.clone(),
            nonneg_step,
            degree: deg,
        });
        let r_nonneg = builder.push_step(L0Rule::RadicalNonNeg(lift_id));
        let r_eq = builder.push_step(L0Rule::RadicalEq(lift_id));
        builder.nonneg_steps.insert(Poly::var(&fresh_var), r_nonneg);
        if is_strict_pos {
            builder.pos_steps.insert(Poly::var(&fresh_var), r_nonneg);
        }
        let power = Poly::var(&fresh_var).pow(deg, limits).ok()?;
        let equation = rad_d.mul(&power, limits).ok()?.sub(&rad_n, limits).ok()?;
        builder.eq_steps.insert(equation, r_eq);
        lifted_lhs = lifted_lhs.replace_frac_power(&rad, deg, &fresh_var);
        lifted_rhs = lifted_rhs.replace_frac_power(&rad, deg, &fresh_var);
    }

    // Preserve the original assumption indices after lifting.
    if include_assumptions && !builder.radical_lifts.is_empty() {
        for (i, rel) in problem.assumptions.iter().enumerate() {
            if !rel.lhs.has_radicals() && !rel.rhs.has_radicals() {
                continue;
            }
            let mut al = rel.lhs.clone();
            let mut ar = rel.rhs.clone();
            for lift in &builder.radical_lifts {
                al = al.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
                ar = ar.replace_frac_power(&lift.radicand, lift.degree, &lift.var);
            }
            if al.has_radicals() || ar.has_radicals() {
                continue;
            }
            if !builder.guard_all_denominators(&al) || !builder.guard_all_denominators(&ar) {
                continue;
            }
            let (Ok((n1, d1)), Ok((n2, d2))) = (
                Poly::rational_from_expr(&al, limits),
                Poly::rational_from_expr(&ar, limits),
            ) else {
                continue;
            };
            if (d1 != Poly::one() && builder.prove_pos(&d1.to_expr()).is_none())
                || (d2 != Poly::one() && builder.prove_pos(&d2.to_expr()).is_none())
            {
                continue;
            }
            let Ok(diff) = n1
                .mul(&d2, limits)
                .and_then(|a| n2.mul(&d1, limits).and_then(|b| a.sub(&b, limits)))
            else {
                continue;
            };
            let step_id = builder.push_step(L0Rule::Assume(i));
            match rel.op {
                RelOp::Eq => {
                    builder.eq_steps.insert(diff, step_id);
                }
                RelOp::Ge => {
                    builder.nonneg_steps.insert(diff, step_id);
                }
                RelOp::Gt => {
                    builder.pos_steps.insert(diff.clone(), step_id);
                    builder.nonneg_steps.insert(diff, step_id);
                }
                RelOp::Le => {
                    builder.nonneg_steps.insert(diff.neg(), step_id);
                }
                RelOp::Lt => {
                    let neg = diff.neg();
                    builder.pos_steps.insert(neg.clone(), step_id);
                    builder.nonneg_steps.insert(neg, step_id);
                }
                RelOp::Ne => {}
            }
        }
    }

    Some((builder, lifted_lhs, lifted_rhs))
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;
    #[test]
    fn roots_require_domains_and_fresh_names() -> Result<(), Box<dyn std::error::Error>> {
        let limits = PolyLimits::default();
        for text in [
            "root(x,5)^5=x",
            "root(x,6)^6=x",
            "root(x,7)^7=x",
            "root(x,8)^8=x",
            "x^(1/32)=root(x,32)",
            "(x^(1/32))^8=root(x,4)",
            "(x^(1/15))^5=root(x,3)",
            "(x^(3/32))^8=root(x,4)^3",
            "square(sqrt(root(x,3)))=root(x,3)",
            "sqrt(x)=sqrt(x)",
        ] {
            let mut p = Problem {
                variables: vec!["x".into(), "__r0".into()],
                assumptions: vec![],
                goal: parse_relation(text)?,
            };
            assert!(crate::prove_equality_cert(&p, limits).is_none());
            p.assumptions.push(parse_relation("x >= 0")?);
            let proof = crate::prove_equality_cert(&p, limits)
                .ok_or_else(|| format!("missing proof for {text}"))?;
            let checked = p.check_proof(&proof, limits)?;
            assert_eq!(checked.goal(), &p);
            assert!(
                checked
                    .certificate()
                    .radical_lifts
                    .iter()
                    .all(|r| r.var != "__r0")
            );
        }
        Ok(())
    }
}
