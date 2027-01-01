//! Infer a polynomial shift from the two highest powers of one variable.
use super::{CertBuilder, Q, R, nonnegative};
use expr::{Monomial, Poly};

fn degree(p: &Poly, x: &str) -> u32 {
    p.terms()
        .keys()
        .filter_map(|m| m.powers().get(x).copied())
        .max()
        .unwrap_or_default()
}

fn coefficient(p: &Poly, x: &str, d: u32) -> Poly {
    Poly::from_terms(
        p.terms()
            .iter()
            .filter_map(|(m, c)| {
                let mut key = m.powers().clone();
                if key.remove(x).unwrap_or_default() != d {
                    return None;
                }
                Some((Monomial::from_powers(key), c.clone()))
            })
            .collect(),
    )
}

// Each subtraction removes the highest power of x. Residual
// coefficients must be proved separately without x.
fn decompose(p: &Poly, x: &str, cap: expr::PolyLimits) -> Option<Vec<(Poly, Poly)>> {
    let d = degree(p, x);
    if !(4..=16).contains(&d) || !d.is_multiple_of(2) {
        return None;
    }
    let top = coefficient(p, x, d).scale(&Q::from_integer(d.into()));
    let next = coefficient(p, x, d - 1);
    if next.is_zero() {
        return None;
    }
    let (shift, r) = algebra::divide(&next, &top, cap)?;
    if !r.is_zero() || shift.num_terms() > 4 || shift.degree() * d > 16 {
        return None;
    }
    let linear = Poly::var(x).add(&shift, cap).ok()?;
    let mut rem = p.clone();
    let mut out = vec![];
    for k in (0..=d).rev() {
        if degree(&rem, x) != k {
            continue;
        }
        if k % 2 == 1 {
            return None;
        }
        let coeff = coefficient(&rem, x, k);
        if coeff.is_zero() {
            break;
        }
        let factor = linear.pow(k / 2, cap).ok()?;
        let term = coeff.mul(&factor.pow(2, cap).ok()?, cap).ok()?;
        rem = rem.sub(&term, cap).ok()?;
        if rem.num_terms() > 128 {
            return None;
        }
        out.push((coeff, factor));
    }
    rem.is_zero().then_some(out)
}

pub(super) fn prove_shift(b: &mut CertBuilder, p: &Poly, x: &str, boxes: bool) -> Option<usize> {
    let mut sum = None;
    for (coeff, factor) in decompose(p, x, b.limits)? {
        let vars = coeff.to_expr().free_vars().into_iter().collect::<Vec<_>>();
        let id = nonnegative(b, &coeff, &vars, boxes)?;
        let term = if factor == Poly::one() {
            id
        } else {
            let square = b.push_step(R::SquareNonNeg(factor.to_expr()));
            b.push_step(R::MulNonNeg(id, square))
        };
        sum = Some(match sum {
            None => term,
            Some(prev) => b.push_step(R::AddNonNeg(prev, term)),
        });
    }
    sum
}
#[cfg(test)]
mod tests {
    use super::super::{prove, sparse_sos};
    use expr::{PolyLimits, parse_relation};
    use std::time::{Duration, Instant};
    use verify::Problem;

    #[test]
    fn transfer() -> Result<(), Box<dyn std::error::Error>> {
        let cap = PolyLimits::default();
        let mut counts = [[0; 3]; 3];
        let mut times = [Duration::ZERO; 3];
        for k in 2..=5 {
            for j in 1..=6 {
                for (group, z) in [
                    format!("{}*x-{j}", j + 1),
                    format!("{}*x-{j}*y-1", j + 1),
                    format!("{}*x-{j}*y^2-1", j + 1),
                ]
                .into_iter()
                .enumerate()
                {
                    let d = 2 * k;
                    let input = format!("({z})^{d}+{j}*({z})^2+1");
                    let variables = if group == 0 {
                        vec!["x".into()]
                    } else {
                        vec!["x".into(), "y".into()]
                    };
                    let mut p = Problem {
                        variables,
                        assumptions: vec![],
                        goal: parse_relation(&format!("{input}>=0"))?,
                    };
                    let (_, f, _, _) = sparse_sos::lower_poly_target(&p, cap).ok_or("lower")?;
                    p.goal.lhs = f.to_expr();
                    let now = Instant::now();
                    if let Some(c) = prove(&p, true, false, true) {
                        verify::verify_proof(&p, &c, cap)?;
                        counts[group][0] += 1;
                    }
                    times[group] += now.elapsed();
                    let mut bad = p.clone();
                    bad.goal = parse_relation(&format!("{input}-2>=0"))?;
                    let mut assignment = std::collections::BTreeMap::new();
                    assignment.insert(
                        "x".into(),
                        num_rational::BigRational::new(
                            if group == 0 { j.into() } else { 1.into() },
                            (j + 1).into(),
                        ),
                    );
                    if group > 0 {
                        assignment.insert("y".into(), num_rational::BigRational::default());
                    }
                    verify::verify_counterexample(
                        &bad,
                        &verify::CounterexampleCert {
                            assignment,
                            precision_bits: 128,
                        },
                    )?;
                    counts[group][1] += 1;
                    if prove(&bad, true, false, true).is_some() {
                        counts[group][2] += 1;
                    }
                }
            }
        }
        println!("proofs, counterexamples, false proofs {counts:?}, times {times:?}");
        assert_eq!(counts.map(|row| row[0]), [24, 24, 18]);
        for group in counts {
            assert_eq!(&group[1..], &[24, 0]);
        }
        Ok(())
    }
}
