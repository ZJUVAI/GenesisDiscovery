//! Proof obligations for the repeated half gap. Each claim has an L0 proof.
use crate::Result;
use expr::{Poly, PolyLimits, parse, parse_relation};
use num_traits::Signed;
use verify::{L0Rule as R, Problem, ProofCert};

/// Expand the target minus a multiple of an assumed equation. For a
/// strict inequality, try to build the remainder from positive monomials.
pub fn certificate(
    vars: &[&str],
    target: &str,
    ideal: Option<(&str, &str)>,
    positive: bool,
) -> Result<(Problem, ProofCert)> {
    let limits = PolyLimits::default();
    let mut steps = vec![];
    let mut assumptions = vec![];
    let mut ideal_terms = vec![];
    let mut rest = Poly::from_expr(&parse(target)?, limits)?;
    if let Some((eq, mult)) = ideal {
        assumptions.push(parse_relation(&format!("({eq}) = 0"))?);
        steps.push(R::Assume(0));
        ideal_terms.push((parse(mult)?, 0));
        rest = rest.sub(
            &Poly::from_expr(&parse(&format!("({eq})*({mult})"))?, limits)?,
            limits,
        )?;
    }
    let mut base = None;
    if positive {
        let start = steps.len();
        for v in vars {
            steps.push(R::Assume(assumptions.len()));
            assumptions.push(parse_relation(&format!("{v} > 0"))?);
        }
        for (term, c) in rest.terms() {
            if !c.is_positive() {
                return Err("negative coefficient".into());
            }
            steps.push(R::ConstPos(c.clone()));
            for (v, k) in term.powers() {
                let pos = start
                    + vars
                        .iter()
                        .position(|&s| s == v)
                        .ok_or("unknown variable")?;
                for _ in 0..*k {
                    steps.push(R::MulPos(steps.len() - 1, pos));
                }
            }
            if let Some(b) = base {
                steps.push(R::AddNonNeg(b, steps.len() - 1));
            }
            base = Some(steps.len() - 1);
        }
        if base.is_none() {
            return Err("zero remainder".into());
        }
    }
    steps.push(R::PolyIdentity {
        target: parse(target)?,
        base,
        ideal_terms,
    });
    let problem = Problem {
        variables: vars.iter().map(|s| s.to_string()).collect(),
        assumptions,
        goal: parse_relation(&format!(
            "({target}) {} 0",
            if positive { ">" } else { "=" }
        ))?,
    };
    let cert = ProofCert {
        conclusion: steps.len() - 1,
        steps,
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        denom_guards: vec![],
    };
    Ok((problem, cert))
}

pub fn obligations() -> Result<Vec<(Problem, ProofCert)>> {
    let mut proofs = vec![];
    let e = "((a+y)^2-2*(a^2-x^2))";
    // Twice the third half gap, after clearing the two denominators.
    proofs.push(certificate(
        &["a", "x", "y"],
        "(y+x)^2*(a+x)-(y-x)^2*(a-x)-2*x*(a^2-x^2)",
        Some((e, "2*x")),
        false,
    )?);
    // The next gap strictly increases. Put u=a-x and v=y-x.
    proofs.push(certificate(
        &["x", "u", "v"],
        "(v+2*x)^3*(u+2*x)^2-v^3*u^2",
        None,
        true,
    )?);
    let (d, b, c) = ("(q^2+2*p^2)", "(q^2-2*p^2)", "(4*p*q-q^2-2*p^2)");
    for target in [
        format!("({d}+{c})^2-2*({d}^2-{b}^2)"),
        format!("{c}-{b}-2*q*(2*p-q)"),
        format!("{d}-{b}-4*p^2"),
    ] {
        proofs.push(certificate(&["p", "q"], &target, None, false)?);
    }
    let sub = |s: &str| s.replace('p', "(a+y)").replace('q', "(2*(a+x))");
    for (target, mult) in [
        (format!("a*{b}-x*{d}"), "-2*(a+x)"),
        (format!("a*{c}-y*{d}"), "-2*(a+y)"),
    ] {
        proofs.push(certificate(
            &["a", "x", "y"],
            &sub(&target),
            Some((e, mult)),
            false,
        )?);
    }
    Ok(proofs)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn replay_and_damage() -> Result<()> {
        let mut size = 0;
        for (p, mut c) in obligations()? {
            verify::verify_proof(&p, &c, PolyLimits::default())?;
            size += c.steps.len();
            c.steps[c.conclusion] = R::ConstPos(num_rational::BigRational::from_integer(1.into()));
            assert!(verify::verify_proof(&p, &c, PolyLimits::default()).is_err());
        }
        println!("axis proof steps={size}");
        Ok(())
    }
}

/// Primitive integer triples with a bounded common anchor.
pub fn exceptional(bound: u32) -> impl Iterator<Item = [u64; 3]> {
    let n = u64::from(bound);
    (1..=n.isqrt()).flat_map(move |p| {
        (1..2 * p).filter_map(move |q| {
            if q * q <= 2 * p * p || num_integer::gcd(p, q) != 1 {
                return None;
            }
            let g = if q % 2 == 0 { 2 } else { 1 };
            let a = q * q + 2 * p * p;
            (a <= g * n).then_some([a / g, (q * q - 2 * p * p) / g, (4 * p * q - a) / g])
        })
    })
}

#[cfg(test)]
mod enumeration {
    use super::*;
    use std::collections::BTreeSet;
    #[test]
    fn compare_with_direct_search() -> Result<()> {
        let n = 4096_u64;
        let mut expected = BTreeSet::new();
        for a in 1..=n {
            for x in 1..a {
                let square = 2 * (a * a - x * x);
                let s = square.isqrt();
                if s * s == square
                    && s > a + x
                    && num_integer::gcd(a, num_integer::gcd(x, s - a)) == 1
                {
                    expected.insert([a, x, s - a]);
                }
            }
        }
        let mut actual = BTreeSet::new();
        for row in exceptional(n as u32) {
            assert!(actual.insert(row));
            let [a, x, y] = row;
            let r = verify::axis::Readings {
                anchor: a,
                lines: vec![vec![x, y]; 2],
            };
            let joint = super::super::axis::pair(&r).ok_or("missing")?;
            assert_eq!(joint.point, [1, 4]);
        }
        assert_eq!(actual, expected);
        println!(
            "primitive count={} first={:?}",
            actual.len(),
            actual.iter().take(5).collect::<Vec<_>>()
        );
        Ok(())
    }
}
