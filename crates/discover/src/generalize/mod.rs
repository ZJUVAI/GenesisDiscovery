//! Recover candidate laws from exact observations. A fit has no proof authority.
pub mod absolute;
pub mod avoid;
pub mod axis;
pub mod axis_counts;
pub mod axis_proof;
pub mod binomial_log;
pub mod boundary;
mod compact;
pub mod correction;
pub mod correction_proof;
pub mod dilog;
pub mod dougall;
pub mod endpoint;
pub mod finite_sum;
pub mod harmonic;
pub mod inverse_pi;
pub mod modular_series;
pub mod moment_change;
pub mod moment_filter;
pub mod moments;
pub mod observations;
pub mod pivots;
pub mod polygon;
pub mod quadratic;
pub mod release;
pub mod reverse_state;
pub mod sandwich;
pub mod shifted_wz;
pub mod sphere;
pub mod state;
pub mod state_law;
pub mod weighted;
pub mod window;
pub mod witness;
pub mod wz;
pub mod wz_path;
use crate::{Result, evidence::*, knowledge::Library};
use expr::{Expr as E, Monomial, Poly, logic::Statement};
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::collections::BTreeMap;
use verify::{EvidenceLevel, logic::Certificate};

pub type Sample = (BTreeMap<String, i64>, Q);

/// Align corresponding expression nodes. A changing literal must match
/// exactly one parameter column. Shared occurrences get the same name.
pub fn align(samples: &[Sample], nodes: &[&E]) -> Option<E> {
    use E::*;
    if samples.len() != nodes.len() {
        return None;
    }
    let first = *nodes.first()?;
    if nodes.iter().all(|n| *n == first) {
        return Some(first.clone());
    }
    let child = |i: usize| {
        let xs = nodes
            .iter()
            .map(|e| match e {
                Add(x, y) | Sub(x, y) | Mul(x, y) | Div(x, y) | Pow(x, y)
                    if std::mem::discriminant(*e) == std::mem::discriminant(first) =>
                {
                    Some(if i == 0 { x.as_ref() } else { y.as_ref() })
                }
                Neg(x) if matches!(first, Neg(_)) => Some(x.as_ref()),
                Call(f, args) if matches!(first,Call(g,a) if f==g && args.len()==a.len()) => {
                    args.get(i)
                }
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        align(samples, &xs)
    };
    Some(match first {
        Num(_) => {
            let mut names = samples.first()?.0.keys().filter(|k| {
                samples
                    .iter()
                    .zip(nodes)
                    .all(|((args, _), e)| args.get(*k).is_some_and(|v| **e == E::int(*v)))
            });
            let key = names.next()?;
            if names.next().is_some() {
                return None;
            }
            E::var(key)
        }
        Add(..) => E::mk_add(child(0)?, child(1)?),
        Sub(..) => E::mk_sub(child(0)?, child(1)?),
        Mul(..) => E::mk_mul(child(0)?, child(1)?),
        Div(..) => E::mk_div(child(0)?, child(1)?),
        Pow(..) => E::mk_pow(child(0)?, child(1)?),
        Neg(_) => E::mk_neg(child(0)?),
        Call(f, args) => E::Call(
            f.clone(),
            (0..args.len()).map(child).collect::<Option<_>>()?,
        ),
        _ => return None,
    })
}

fn basis(names: &[String], degree: usize, homogeneous: bool) -> Vec<Monomial> {
    let mut out = vec![Monomial::one()];
    let mut prev = out.clone();
    for _ in 0..degree {
        let mut next = std::collections::BTreeSet::new();
        for m in &prev {
            for x in names {
                let mut powers = m.powers().clone();
                *powers.entry(x.clone()).or_default() += 1;
                next.insert(Monomial::from_powers(powers));
            }
        }
        prev = next.into_iter().collect();
        out.extend(prev.clone())
    }
    if homogeneous { prev } else { out }
}

pub fn value(f: &E, params: &BTreeMap<String, i64>) -> Option<Q> {
    f.eval_rational(
        &params
            .iter()
            .map(|(x, n)| (x.clone(), Q::from_integer((*n).into())))
            .collect(),
    )
    .ok()
}
/// A unique projective null vector gives the numerator and denominator.
/// Require a fixed bounded model class and reject poles on the fitting set.
pub fn fit(samples: &[Sample], num: usize, den: usize, homogeneous: bool) -> Result<E> {
    let keys = &samples.first().ok_or("request more samples")?.0;
    if keys.is_empty() || keys.len() > 4 || num.max(den) > 4 || samples.len() > 256 {
        return Err("model limits".into());
    }
    let names = keys.keys().cloned().collect::<Vec<_>>();
    let n = basis(&names, num, homogeneous);
    let d = basis(&names, den, homogeneous);
    let mut mat = vec![];
    for (args, y) in samples {
        if !args.keys().eq(keys.keys()) || y.numer().bits().max(y.denom().bits()) > 128 {
            return Err("sample shape or size".into());
        }
        let env = args
            .iter()
            .map(|(x, k)| (x.clone(), Q::from_integer((*k).into())))
            .collect();
        let mut row = Vec::new();
        for m in &n {
            row.push(m.eval_rational(&env).ok_or("missing parameter")?)
        }
        for m in &d {
            row.push(-y * m.eval_rational(&env).ok_or("missing parameter")?)
        }
        mat.push(row);
    }
    let space =
        algebra::rational_nullspace_basis(mat, n.len() + d.len()).ok_or("invalid system")?;
    if space.is_empty() {
        return Err("inconsistent data".into());
    }
    let [v] = space.as_slice() else {
        return Err("ambiguous fit: request more samples".into());
    };
    let (a, b) = v.split_at(n.len());
    let scale = b
        .iter()
        .zip(&d)
        .filter(|(q, _)| !q.is_zero())
        .min_by_key(|(_, m)| m.powers().len())
        .map(|(q, _)| q)
        .ok_or("zero denominator")?;
    let assemble = |ms: Vec<Monomial>, qs: &[Q]| -> Result<E> {
        let mut terms = BTreeMap::new();
        for (m, x) in ms.into_iter().zip(qs) {
            let q = x / scale;
            if q.numer().bits().max(q.denom().bits()) > 32 {
                return Err("coefficient limit".into());
            }
            if !q.is_zero() {
                terms.insert(m, q);
            }
        }
        Ok(Poly::from_terms(terms).to_expr())
    };
    let top = assemble(n, a)?;
    let bottom = assemble(d, b)?;
    let f = if bottom == E::Num(Q::one()) {
        top
    } else {
        E::mk_div(top, bottom)
    };
    if !samples
        .iter()
        .all(|(x, y)| value(&f, x).as_ref() == Some(y))
    {
        return Err("undefined or incorrect fit".into());
    }
    Ok(f)
}

pub fn publish(lib: &mut Library, s: Statement, c: Certificate, kind: &str) -> Result<()> {
    lib.insert(Record::checked(
        s.into(),
        Evidence::Proof(c),
        Attempt {
            generator: kind.into(),
            reason: "symbolic replay".into(),
            ..Default::default()
        },
    )?)
}

/// Group proved parameterized formulas by domain, relation and parameter keys,
/// then align each group's expressions without relying on source ID prefixes.
pub fn parameter_groups(lib: &Library) -> Result<Vec<(Vec<Sample>, E)>> {
    type GroupKey = (Vec<String>, Vec<String>, expr::RelOp, Vec<String>);
    let mut groups: BTreeMap<GroupKey, (Vec<Sample>, Vec<E>)> = BTreeMap::new();
    for r in &lib.records {
        if r.level != EvidenceLevel::Proved || r.source.parameters.is_empty() {
            continue;
        }
        let Claim::Formula(s) = &r.source.claim else {
            continue;
        };
        r.check(&r.source)?;
        let Some(p) = arithmetic(s) else { continue };
        let Ok(rhs) = p.goal.rhs.eval_rational(&BTreeMap::new()) else {
            continue;
        };
        let pkeys = r.source.parameters.keys().cloned().collect::<Vec<_>>();
        let ass = p.assumptions.iter().map(ToString::to_string).collect();
        let key = (p.variables, ass, p.goal.op, pkeys);
        let entry = groups.entry(key).or_default();
        entry.0.push((r.source.parameters.clone(), rhs));
        entry.1.push(p.goal.lhs);
    }
    let mut out = vec![];
    for (_, (samples, exprs)) in groups {
        if samples.len() < 2 {
            continue;
        }
        let refs = exprs.iter().collect::<Vec<_>>();
        let Some(template) = align(&samples, &refs) else {
            continue;
        };
        if samples.iter().zip(&exprs).all(|((args, _), original)| {
            let values = args.iter().map(|(k, v)| (k.clone(), E::int(*v))).collect();
            template.substitute(&values) == *original
        }) {
            out.push((samples, template));
        }
    }
    Ok(out)
}

pub fn sphere_samples(lib: &Library) -> Result<(Vec<Sample>, E)> {
    let mut samples = vec![];
    let mut expressions = vec![];
    let mut context = None;
    for r in &lib.records {
        if r.level != EvidenceLevel::Proved || !r.attempt.source_id.starts_with("param_sphere4_") {
            continue;
        }
        let Claim::Formula(s) = &r.source.claim else {
            continue;
        };
        r.check(&r.source)?;
        let p = arithmetic(s).ok_or("scope")?;
        let key = (p.variables, p.assumptions, p.goal.op);
        if context.get_or_insert(key.clone()) != &key {
            return Err("inconsistent source domains".into());
        }
        expressions.push(p.goal.lhs);
        samples.push((
            r.source.parameters.clone(),
            p.goal.rhs.eval_rational(&BTreeMap::new())?,
        ));
    }
    let template =
        align(&samples, &expressions.iter().collect::<Vec<_>>()).ok_or("unaligned objectives")?;
    for ((args, _), original) in samples.iter().zip(expressions) {
        let values = args.iter().map(|(k, v)| (k.clone(), E::int(*v))).collect();
        if template.substitute(&values) != original {
            return Err("template does not reproduce training data".into());
        }
    }
    Ok((samples, template))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn sample(x: i64, y: i64) -> Sample {
        ([("x".into(), x)].into(), Q::from_integer(y.into()))
    }
    #[test]
    fn ambiguity_poles_and_false_laws() -> Result<()> {
        assert!(fit(&[sample(1, 1)], 1, 0, false).is_err());
        let f = fit(&[sample(1, 1), sample(2, 4)], 1, 0, false)?;
        let (x, y) = sample(3, 9);
        assert_ne!(value(&f, &x), Some(y.clone()));
        let corrected = fit(
            &[sample(1, 1), sample(2, 4), (x.clone(), y.clone())],
            2,
            0,
            false,
        )?;
        assert_eq!(value(&corrected, &x), Some(y));
        let pole = fit(&[sample(1, 1), sample(-1, -1)], 0, 1, false)?;
        assert!(value(&pole, &sample(0, 0).0).is_none());
        assert!(fit(&[sample(0, 9), sample(1, 1), sample(2, 1)], 1, 1, false).is_err());
        Ok(())
    }
}

pub mod distance;
pub mod moment_decode;
pub mod ranking;
pub mod ratio_fit;
pub mod restrict;
pub mod sampling;
pub mod series;
pub mod series_product;
pub mod sharp;
