//! Turn a learned rational change into a bound and an equality condition.
use super::correction::Ratio;
use crate::Result;
use expr::{Monomial, Poly, PolyLimits, parse, parse_relation};
use num_rational::BigRational as Q;
use num_traits::Signed;
use std::collections::BTreeMap;
use verify::{L0Rule as R, Problem, ProofCert};

/// Try a square with one or two monomials. The cross term can itself
/// have all even powers, so test every possible pair.
fn root(p: &Poly) -> Option<Poly> {
    if p.num_terms() > 3 {
        return None;
    }
    let mut terms = vec![];
    for (m, c) in p.terms() {
        if !c.is_positive() || m.powers().values().any(|k| k % 2 == 1) {
            continue;
        }
        let q = Q::new(c.numer().sqrt(), c.denom().sqrt());
        if &q * &q != *c {
            continue;
        }
        let t = Monomial::from_powers(m.powers().iter().map(|(s, k)| (s.clone(), k / 2)).collect());
        terms.push(Poly::from_terms(BTreeMap::from([(t, q)])));
    }
    let cap = PolyLimits::default();
    for (i, u) in terms.iter().enumerate() {
        if u.pow(2, cap).ok()? == *p {
            return Some(u.clone());
        }
        for v in &terms[..i] {
            for r in [u.add(v, cap).ok()?, u.sub(v, cap).ok()?] {
                if r.pow(2, cap).ok()? == *p {
                    return Some(r);
                }
            }
        }
    }
    None
}

pub fn lift(
    num: &Poly,
    den: &Poly,
    change: &Poly,
    vars: &[&str],
) -> Result<Vec<(Problem, ProofCert)>> {
    let cap = PolyLimits::default();
    let gap = num.sub(&den.mul(change, cap)?, cap)?;
    let (n, d, r) = if let Some(r) = root(&gap) {
        (num.clone(), den.clone(), r)
    } else {
        (num.neg(), den.neg(), root(&gap.neg()).ok_or("no square")?)
    };
    if d.is_zero() || vars.iter().any(|s| ["old", "bound", "gain"].contains(s)) {
        return Err("bad domain".into());
    }
    let mut out = vec![];
    for equal in [false, true] {
        let op = if equal { "=" } else { ">=" };
        let mut assumptions = vec![
            parse_relation(&format!("({d}) > 0"))?,
            parse_relation(&format!("({d})*gain-({n}) = 0"))?,
            parse_relation(&format!("bound-old {op} 0"))?,
        ];
        let target = parse(&format!("bound-old+gain-({change})"))?;
        let mut steps = vec![R::Assume(0), R::Assume(1), R::Assume(2)];
        let (base, ideal_terms) = if equal {
            assumptions.push(parse_relation(&format!("({r}) = 0"))?);
            steps.push(R::Assume(3));
            (
                None,
                vec![(parse("1")?, 1), (d.to_expr(), 2), (r.to_expr(), 3)],
            )
        } else {
            steps.extend([
                R::MulNonNeg(0, 2),
                R::SquareNonNeg(r.to_expr()),
                R::AddNonNeg(3, 4),
            ]);
            (Some(5), vec![(parse("1")?, 1)])
        };
        steps.push(R::PolyIdentity {
            target: parse(&format!("({d})*({target})"))?,
            base,
            ideal_terms,
        });
        steps.push(R::DivPosFactor {
            product_step: steps.len() - 1,
            pos_factor_step: 0,
            quotient: target.clone(),
        });
        let cert = ProofCert {
            conclusion: steps.len() - 1,
            steps,
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            denom_guards: vec![],
        };
        let task = Problem {
            variables: vars
                .iter()
                .copied()
                .chain(["old", "bound", "gain"])
                .map(str::to_owned)
                .collect(),
            assumptions,
            goal: parse_relation(&format!("({target}) {op} 0"))?,
        };
        out.push((task, cert));
    }
    Ok(out)
}

pub fn quadratic(law: &Ratio) -> Result<Vec<(Problem, ProofCert)>> {
    let var = |i: usize| -> Result<Poly> {
        Ok(match i {
            0 => Poly::one(),
            8 => Poly::var("a"),
            11 => Poly::var("b"),
            12 => Poly::var("c"),
            _ => return Err("unsupported input".into()),
        })
    };
    let cap = PolyLimits::default();
    let mut n = Poly::zero();
    for &(i, j, k) in &law.numerator.terms {
        n = n.add(
            &var(i)?
                .mul(&var(j)?, cap)?
                .scale(&Q::from_integer(k.into())),
            cap,
        )?;
    }
    let d = var(law.column)?.scale(&Q::from_integer(law.factor.into()));
    lift(
        &n,
        &d,
        &Poly::from_expr(&parse("a+b*t+c*t^2")?, cap)?,
        &["a", "b", "c", "t"],
    )
}
