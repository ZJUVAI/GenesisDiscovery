//! Sufficient conditions for either endpoint of a polynomial on [0,1].
//! Coefficients can depend on other variables. All proofs use L0 rules.
use crate::Result;
use expr::{Expr, Poly, PolyLimits, RelOp, Relation, parse, parse_relation};
use num_rational::BigRational as Q;
use verify::{L0Rule as R, Problem, ProofCert};

fn choose(n: usize, k: usize) -> i64 {
    (0..k).fold(1, |v, j| v * (n - j) as i64 / (j + 1) as i64)
}

/// The input list is in order of increasing degree in t. Replace
/// t^j by t^j (t + (1-t))^(d-j). The signs of the resulting
/// coefficients suffice. Increasing d can remove a negative coefficient.
pub fn upper(coeff: &[Poly], right: bool, d: usize) -> Result<(Problem, ProofCert)> {
    if !(1..=16).contains(&d)
        || coeff.is_empty()
        || coeff.len() > d + 1
        || coeff.iter().any(|v| v.to_expr().free_vars().contains("t"))
    {
        return Err("invalid polynomial degree or variable".into());
    }
    let cap = PolyLimits::default();
    let mut gap: Vec<_> = coeff.iter().map(Poly::neg).collect();
    gap[0] = Poly::zero();
    if right {
        for v in &coeff[1..] {
            gap[0] = gap[0].add(v, cap)?;
        }
    }
    let mut target = Poly::zero();
    for (j, v) in gap.iter().enumerate() {
        target = target.add(&v.mul(&Poly::var("t").pow(j as u32, cap)?, cap)?, cap)?;
    }
    let mut assumptions = vec![parse_relation("t>=0")?, parse_relation("1-t>=0")?];
    let mut steps = vec![R::Assume(0), R::Assume(1)];
    let mut sum = None;
    for i in 0..=d {
        let mut c = Poly::zero();
        for (j, v) in gap.iter().enumerate().take(i + 1) {
            c = c.add(&v.scale(&Q::from_integer(choose(d - j, i - j).into())), cap)?;
        }
        if c.is_zero() {
            continue;
        }
        steps.push(R::Assume(assumptions.len()));
        assumptions.push(Relation {
            lhs: c.to_expr(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        });
        for k in 0..d {
            steps.push(R::MulNonNeg(steps.len() - 1, usize::from(k >= i)));
        }
        if let Some(prev) = sum {
            steps.push(R::AddNonNeg(prev, steps.len() - 1));
        }
        sum = Some(steps.len() - 1);
    }
    if sum.is_none() {
        steps.push(R::SquareNonNeg(parse("0")?));
    }
    let mut vars = target.to_expr().free_vars();
    vars.insert("t".into());
    let p = Problem {
        variables: vars.into_iter().collect(),
        assumptions,
        goal: Relation {
            lhs: target.to_expr(),
            op: RelOp::Ge,
            rhs: Expr::int(0),
        },
    };
    let c = ProofCert {
        conclusion: steps.len() - 1,
        steps,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    Ok((p, c))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    fn q(n: i64) -> Q {
        Q::from_integer(n.into())
    }
    #[test]
    fn classify() -> Result<()> {
        let cap = PolyLimits::default();
        let f = [
            Poly::var("u").neg(),
            Poly::var("s").scale(&q(2)),
            Poly::var("w").neg(),
        ];
        let checks = [upper(&f, false, 2)?, upper(&f, true, 2)?];
        for (p, c) in &checks {
            verify::verify_proof(p, c, cap)?;
            println!(
                "endpoint conditions {:?}",
                p.assumptions[2..]
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
            );
            let mut bad = c.clone();
            bad.steps[2] = R::SquareNonNeg(parse("0")?);
            assert!(verify::verify_proof(p, &bad, cap).is_err());
        }
        let mut counts = [0; 4];
        for w in -12..=12 {
            for s in -12..=12 {
                let mut flags = 0;
                for (i, (p, _)) in checks.iter().enumerate() {
                    let at = BTreeMap::from([
                        ("s".into(), q(s)),
                        ("w".into(), q(w)),
                        ("t".into(), q(i as i64)),
                    ]);
                    if verify::verify_attainment(p, &at) {
                        flags |= 1 << i;
                    }
                }
                assert_eq!(flags == 0, w > 0 && s > 0 && s < w);
                counts[flags] += 1;
            }
        }
        println!("interior left right both {counts:?}");
        Ok(())
    }
}
