//! Fit a correction or find a linear combination that rules it out.
use super::Q;
use algebra::rational_nullspace_basis;
use num_traits::Zero;
use verify::series_product::{
    comparison::{Proof, Space, Witness},
    grouping::Pair,
};

pub fn compare(g: &Pair) -> Option<Proof> {
    let rates = g.each_ref().map(|p| p.rate.clone());
    if rates
        .iter()
        .any(|q| q.denom().bits() > 512 || q.numer().bits() > 512)
    {
        return None;
    }
    let [u, v] = super::trace::common_denominator(&rates)?;
    let signed =
        |i: usize, d: u16| rates[i].numer().sign() == num_bigint::Sign::Minus && d % 2 == 1;
    let k = if signed(0, u) == signed(1, v) { 1 } else { 2 };
    let strides = [(u * k).try_into().ok()?, (v * k).try_into().ok()?];
    let s = Space::new(g, strides)?;
    for count in [s.width() + 2, s.samples().max(s.width() + 2)] {
        let rows = (1..=count).map(|j| s.row(j)).collect::<Option<Vec<_>>>()?;
        let solutions = rational_nullspace_basis(rows.clone(), s.width())?;
        let a = solutions.iter().find(|c| !c[0].is_zero());
        let b = solutions.iter().find(|c| !c[1].is_zero());
        let witness = if let (Some(x), Some(y)) = (a, b) {
            let coeffs = if x[1].is_zero() {
                x.iter().zip(y).map(|(a, b)| a + b).collect()
            } else {
                x.clone()
            };
            Witness::Link(coeffs)
        } else {
            let side = usize::from(a.is_some());
            let transpose = (0..s.width())
                .filter(|&i| i != side)
                .map(|i| rows.iter().map(|r| r[i].clone()).collect())
                .collect();
            let c = rational_nullspace_basis(transpose, count)?
                .into_iter()
                .find(|v| {
                    !v.iter()
                        .zip(&rows)
                        .map(|(x, r)| x * &r[side])
                        .sum::<Q>()
                        .is_zero()
                })?;
            Witness::Exclude(c)
        };
        let proof = Proof { strides, witness };
        if proof.check(g).is_some() {
            return Some(proof);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::series_product::P;
    use verify::series_product::Decomposition;

    #[test]
    fn distinguish_orders() -> crate::Result<()> {
        let term = |v: &[i64]| Decomposition {
            powers: [-1, 0, 0, 0],
            rate: Q::new(1.into(), 4.into()),
            weight: [P::from_i64(&[1]), P::from_i64(v)],
        };
        let mut plain = [term(&[0, 1]), term(&[0, 0, 1])];
        plain[0].powers = [0; 4];
        plain[1].powers = [0; 4];
        plain[0].rate = Q::new(1.into(), 2.into());
        plain[1].rate = Q::new((-1).into(), 8.into());
        assert_eq!(
            compare(&plain).ok_or("missing signed alignment")?.strides,
            [6, 2]
        );
        let mut pair = [term(&[0, 1]), term(&[0, 0, 1])];
        let w = compare(&pair).ok_or("no exclusion")?;
        assert!(matches!(w.witness, Witness::Exclude(_)));
        pair[1] = pair[0].clone();
        assert!(w.check(&pair).is_none());
        let w = compare(&pair).ok_or("missing link")?;
        assert!(matches!(w.witness, Witness::Link(_)));
        pair[0].weight[1] = P::from_i64(&[-1, 1]);
        assert!(compare(&pair).is_none());
        assert!(w.check(&pair).is_none());
        Ok(())
    }
}
