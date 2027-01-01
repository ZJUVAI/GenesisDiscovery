//! Compare signed factor multiplicities after grouping consecutive terms.
use super::{Q, multiplicity};
use num_traits::Signed;
use std::collections::BTreeMap;
use verify::series_product::{
    Decomposition,
    grouping::{Exclusion, Pair},
};

fn profile(p: &Decomposition) -> BTreeMap<Q, i32> {
    let mut map = BTreeMap::new();
    for (d, m) in [2, 3, 4, 6].into_iter().zip(p.powers) {
        for j in [1, d - 1].into_iter().take(if d == 2 { 1 } else { 2 }) {
            *map.entry(Q::new(j.into(), d.into())).or_default() += i32::from(m);
            *map.entry(Q::from_integer(0.into())).or_default() -= i32::from(m);
        }
    }
    map.retain(|_, v| *v != 0);
    map
}
fn expand(p: &BTreeMap<Q, i32>, d: i32) -> BTreeMap<Q, i32> {
    let mut out = BTreeMap::new();
    for (r, &m) in p {
        for j in 0..d {
            out.insert(
                (r + Q::from_integer(j.into())) / Q::from_integer(d.into()),
                m,
            );
        }
    }
    out
}

pub fn exclude_with_rates(pair: &Pair) -> Option<Exclusion> {
    if pair.iter().any(|p| p.powers != [0; 4]) {
        return exclude(pair);
    }
    let rates = pair.each_ref().map(|p| p.rate.clone());
    if rates
        .iter()
        .any(|q| q.denom().bits() > 512 || q.numer().bits() > 512)
    {
        return None;
    }
    let w = super::trace::common_denominator(&rates)
        .map_or(Exclusion::UnrelatedRates, Exclusion::ForcedRates);
    w.check(pair)?;
    Some(w)
}

pub fn exclude(pair: &Pair) -> Option<Exclusion> {
    let [p, q] = pair;
    let a = profile(p);
    let b = profile(q);
    let found = if a.is_empty() || b.is_empty() {
        Exclusion::Orders
    } else {
        let i = (1..=b.len()).find(|i| (i * a.len()).is_multiple_of(b.len()))?;
        let j = (i * a.len() / b.len()) as i32;
        if expand(&a, i as i32) != expand(&b, j) {
            Exclusion::Orders
        } else if p.rate.abs().pow(i as i32) != q.rate.abs().pow(j) {
            Exclusion::Rate
        } else {
            let r = (0u8..12).find(|&r| {
                let x = Q::new(r.into(), 12.into());
                let k = Q::new(((12 - r) % 12).into(), 12.into());
                let e = a.get(&k).copied().unwrap_or(0).max(0);
                multiplicity(&p.weight[1], &x) > multiplicity(&p.weight[0], &x) + e
            })?;
            Exclusion::Opposite(r)
        }
    };
    found.check(pair)?;
    Some(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::series_product::P;
    fn law(sign: i64, powers: [i8; 4], u: &[i64], v: &[i64]) -> Decomposition {
        Decomposition {
            powers,
            rate: Q::new(sign.into(), 4.into()),
            weight: [P::from_i64(u), P::from_i64(v)],
        }
    }

    #[test]
    fn rates_without_factors() {
        let p = law(1, [0; 4], &[1], &[0, 1]);
        let mut q = p.clone();
        q.rate = Q::new((-1).into(), 2.into());
        let pair = [p.clone(), q.clone()];
        assert!(exclude_with_rates(&pair).is_none());
        assert!(Exclusion::ForcedRates([1, 2]).check(&pair).is_none());
        assert!(Exclusion::UnrelatedRates.check(&pair).is_none());
        q.rate = Q::new(3.into(), 16.into());
        let pair = [p.clone(), q.clone()];
        assert!(matches!(
            exclude_with_rates(&pair),
            Some(Exclusion::ForcedRates([2, 1]))
        ));
        assert!(Exclusion::ForcedRates([1, 2]).check(&pair).is_none());
        q.rate = Q::new(1.into(), 6.into());
        assert!(matches!(
            exclude_with_rates(&[p, q]),
            Some(Exclusion::UnrelatedRates)
        ));
    }

    #[test]
    fn opposite_signs_can_still_telescope() {
        // Both terms are differences with B(j)=j/(j-1/2).
        let p = law(-1, [1, 0, 0, 0], &[1, -10], &[-4, 8]);
        let q = law(1, [1, 0, 0, 0], &[1, -6], &[-4, 8]);
        let pair = [p, q];
        assert!(exclude(&pair).is_none());
        for r in 0..=12 {
            assert!(Exclusion::Opposite(r).check(&pair).is_none());
        }
        let mut bad = pair.clone();
        bad[0].weight[1] = P::from_i64(&[1, -4, 4]);
        assert!(matches!(exclude(&bad), Some(Exclusion::Opposite(6))));
        bad[0].weight[0] = P::from_i64(&[-1, 2]);
        assert!(exclude(&bad).is_none());
        bad[0].weight[1] = P::from_i64(&[0, 1, 1]);
        assert!(exclude(&bad).is_none());
        assert!(exclude(&[pair[0].clone(), pair[0].clone()]).is_none());
    }

    #[test]
    fn common_power_needs_every_offset() {
        let p = law(1, [1, 0, -1, 0], &[1], &[1]);
        let mut q = law(2, [-1, 0, 0, 0], &[1], &[1]);
        assert!(exclude(&[p.clone(), q.clone()]).is_none());
        q.rate = Q::new(1.into(), 3.into());
        assert!(matches!(
            exclude(&[p.clone(), q.clone()]),
            Some(Exclusion::Rate)
        ));
        q.powers = [1, 0, 0, 0];
        assert!(matches!(exclude(&[p, q]), Some(Exclusion::Orders)));
    }
}
