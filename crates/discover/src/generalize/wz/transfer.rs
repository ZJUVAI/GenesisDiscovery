//! Expand mixed coefficients of a checked pair without fitting the boundary.
use super::{Goal, Kernel, Pair, Proof, Q, q};
use num_traits::Zero;
use std::collections::BTreeMap;
use verify::wz::transfer::{Column, Expansion, LIMIT};

type Poly = BTreeMap<(u8, u8, Vec<u8>), Q>;

fn choose(n: u8, k: u8) -> Q {
    (1..=k).fold(q(1), |c, i| c * q((n + 1 - i).into()) / q(i.into()))
}

fn multiply(a: &Poly, b: &Poly, d: u8) -> Poly {
    let mut out = Poly::new();
    for ((i, r, h), c) in a {
        for ((j, s, g), v) in b {
            if 2 * (i + j) + r + s > d {
                continue;
            }
            let mut tags = h.clone();
            tags.extend(g);
            tags.sort_unstable();
            *out.entry((i + j, r + s, tags)).or_default() += c * v;
        }
    }
    out.retain(|_, c| !c.is_zero());
    out
}

fn unit() -> Poly {
    Poly::from([((0, 0, vec![]), q(1))])
}

// Multiply separately by exp(c t^i h^r H_tag) for each log monomial.
fn factor(out: &mut Poly, d: u8, i: u8, r: u8, tag: u8, c: Q) {
    if c.is_zero() {
        return;
    }
    let mut series = unit();
    let mut value = q(1);
    let mut tags = vec![];
    for l in 1..=d / (2 * i + r) {
        if tag > 0 {
            tags.push(tag);
        }
        value *= &c / q(l.into());
        series.insert((i * l, r * l, tags.clone()), value.clone());
    }
    *out = multiply(out, &series, d);
}

fn expand(pair: &Pair, d: u8) -> Option<Expansion> {
    let mut poly = unit();
    let (scale, base, alternating, eta) = match pair.kernel {
        Kernel::Factorial { linear, n, k } => {
            let [a, b, c, e] = pair.coefficients.as_slice() else {
                return None;
            };
            let m = q(n.into()) / q(2);
            let numerator = Poly::from([
                ((0, 0, vec![]), a * &m),
                ((0, 1, vec![]), -b * &m),
                ((0, 2, vec![]), c * &m),
                ((1, 0, vec![]), e * m),
            ]);
            for r in 1..=d {
                factor(&mut poly, d, 0, r, 2 * r, q(1) / q(r.into()));
            }
            let mut quadratic = Poly::new();
            for i in 0..=d / 2 {
                for r in 0..=d - 2 * i {
                    quadratic.insert((i, r, vec![]), choose(2 * i + 1 + r, r));
                }
            }
            poly = multiply(&multiply(&poly, &quadratic, d), &numerator, d);
            (1, 3 - u8::from(linear), n < 0, k < 0)
        }
        Kernel::Product { scale } => {
            let [a, b] = pair.coefficients.as_slice() else {
                return None;
            };
            let numerator = Poly::from([((0, 0, vec![]), a.clone()), ((0, 1, vec![]), -b)]);
            for r in 1..=d {
                factor(&mut poly, d, 0, r, 2 * r - 1, q(2) / q(r.into()));
            }
            for i in 1..=d / 2 {
                for r in 0..=d - 2 * i {
                    factor(
                        &mut poly,
                        d,
                        i,
                        r,
                        2 * (2 * i + r) - 1,
                        choose(2 * i + r - 1, r) / q(i.into()),
                    );
                }
            }
            poly = multiply(&poly, &numerator, d);
            (i64::from(scale), 2, false, false)
        }
    };
    for i in 1..=d / 2 {
        let c = q(scale).pow(i.into()) / q(i.into());
        factor(&mut poly, d, i, 0, 4 * i - 1, -&c);
        factor(&mut poly, d, i, 0, 0, c);
    }
    let order = d + base;
    let mut columns = (0..=d / 2)
        .map(|i| {
            let mut multiple = choose(order - 1, d - 2 * i);
            if eta {
                multiple *= q(1) - q(1) / q(2).pow(i32::from(order) - 1);
            }
            Column {
                terms: vec![],
                multiple,
            }
        })
        .collect::<Vec<_>>();
    for ((i, r, h), c) in poly {
        if 2 * i + r == d && !c.is_zero() {
            columns[i as usize].terms.push((h, c));
        }
    }
    Some(Expansion {
        degree: d,
        order,
        alternating,
        columns,
    })
}

pub fn generate(parent: &(Goal, Proof), index: usize, limit: u8) -> Option<(Pair, Vec<Expansion>)> {
    if limit > LIMIT {
        return None;
    }
    parent.1.check(&parent.0)?;
    let mut pair = parent.1.pairs.get(index)?.clone();
    pair.multiplier = q(1);
    let mut out = vec![];
    for d in 0..=limit {
        let g = expand(&pair, d)?;
        pair.check_expansion(&g)?;
        out.push(g);
    }
    Some((pair, out))
}

use super::super::harmonic::cubic::generator::{Parent, learn};
use verify::{harmonic::generator::Family, wz::transfer::Specialization};

pub fn specialize(pair: Pair, parents: &[Parent; 2]) -> Option<(Family, Specialization)> {
    let (goal, _) = learn(parents)?;
    // Match x and x² on the zeta side. The boundary check then covers every order.
    let a = &parents[0].0.multiple / q(2);
    let b = &parents[1].0.multiple - q(3) * &a * &a;
    let proof = Specialization { pair, a, b };
    proof.check(&goal)?;
    Some((goal, proof))
}

use verify::wz::transfer::{Combination, Target};

pub fn combine(pairs: &[Pair], target: &Target) -> Option<Combination> {
    fit_columns(pairs, target, &mut BTreeMap::new())
}

/// Share only within a batch with the same immutable list of pairs.
pub fn batch(pairs: &[Pair], targets: &[Target]) -> Vec<Option<Combination>> {
    let mut cache = BTreeMap::new();
    targets
        .iter()
        .map(|g| {
            if blocked(pairs, g) {
                None
            } else {
                fit_columns(pairs, g, &mut cache)
            }
        })
        .collect()
}

fn fit_columns(
    pairs: &[Pair],
    target: &Target,
    cache: &mut BTreeMap<(usize, u8), Expansion>,
) -> Option<Combination> {
    let mut cols = vec![];
    for (index, pair) in pairs.iter().enumerate() {
        let (base, negative) = match pair.kernel {
            Kernel::Product { .. } => (2, false),
            Kernel::Factorial { n, linear, .. } => (3 - u8::from(linear), n < 0),
        };
        if negative != target.alternating || !(base..=base + LIMIT).contains(&target.order) {
            continue;
        }
        let degree = target.order - base;
        let g = match cache.entry((index, degree)) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                let g = expand(pair, degree)?;
                pair.check_expansion(&g)?;
                entry.insert(g)
            }
        };
        for (i, col) in g.columns.iter().enumerate() {
            cols.push((pair, col.clone(), g.clone(), i as u8));
            let mut rows = BTreeMap::new();
            for (j, terms) in cols
                .iter()
                .map(|c| &c.1.terms)
                .chain([&target.terms])
                .enumerate()
            {
                for (key, v) in terms {
                    rows.entry(key)
                        .or_insert_with(|| vec![q(0); cols.len() + 1])[j] =
                        if j == cols.len() { -v } else { v.clone() };
                }
            }
            let last = cols
                .iter()
                .map(|c| c.1.multiple.clone())
                .chain([q(-1)])
                .collect();
            let matrix = rows.into_values().chain([last]).collect();
            if let Some(solution) = super::relation(matrix, cols.len()) {
                let proof = Combination {
                    parts: cols
                        .iter()
                        .zip(solution)
                        .filter(|(_, c)| !c.is_zero())
                        .map(|((p, _, e, j), c)| ((*p).clone(), e.clone(), *j, c))
                        .collect(),
                };
                proof.check(target)?;
                return Some(proof);
            }
        }
    }
    None
}
/// Skip a fit only when the supplied kernel types imply a zero functional.
/// A miss routes the target to another search. It never refutes a sum.
pub fn blocked(pairs: &[Pair], target: &Target) -> bool {
    let coeff = |tags: &[u8]| -> Q {
        target
            .terms
            .iter()
            .filter(|(k, _)| k == tags)
            .map(|(_, v)| v)
            .sum()
    };
    if target.alternating {
        return !coeff(&[1]).is_zero();
    }
    if !(5..=10).contains(&target.order)
        || pairs.iter().any(|p| {
            matches!(p.kernel, Kernel::Product { .. })
                && (p.kernel != Kernel::Product { scale: 4 } || p.coefficients != [q(3), q(2)])
        })
    {
        return false;
    }
    let r = target.order - 4;
    let mut key = vec![1; usize::from(r)];
    let mut test = q(3) * coeff(&key);
    key.push(1);
    test += q(3 * i64::from(r + 1)) * coeff(&key);
    key[usize::from(r)] = 3;
    test += q(4) * coeff(&key);
    !test.is_zero()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::wz::fit;

    #[test]
    fn reject_mixed_column_and_parent_changes() -> Result<(), &'static str> {
        for kernel in [
            Kernel::Product { scale: 4 },
            Kernel::Factorial {
                n: -1,
                k: 1,
                linear: false,
            },
            Kernel::Factorial {
                n: 1,
                k: -1,
                linear: true,
            },
        ] {
            let mut pair = fit(kernel).ok_or("missing test value")?;
            let g = expand(&pair, LIMIT).ok_or("missing test value")?;
            pair.check_expansion(&g).ok_or("missing test value")?;
            let mut bad = g.clone();
            bad.columns[4].terms[0].1 += q(1);
            assert!(pair.check_expansion(&bad).is_none());
            bad = g.clone();
            bad.columns[2].multiple += q(1);
            assert!(pair.check_expansion(&bad).is_none());
            bad = g.clone();
            bad.columns.pop();
            assert!(pair.check_expansion(&bad).is_none());
            bad = g.clone();
            bad.alternating = !bad.alternating;
            assert!(pair.check_expansion(&bad).is_none());
            bad = g.clone();
            bad.order += 1;
            assert!(pair.check_expansion(&bad).is_none());
            bad = g.clone();
            bad.columns[0].terms[0].1 = q(0);
            assert!(pair.check_expansion(&bad).is_none());
            pair.multiplier = q(2);
            assert!(pair.check_expansion(&g).is_none());
            pair.multiplier = q(1);
            *pair.coefficients.last_mut().ok_or("missing test value")? += q(1);
            assert!(pair.check_expansion(&g).is_none());
        }
        Ok(())
    }

    #[test]
    fn cancellation_requires_both_factors() -> Result<(), &'static str> {
        let goal = Family {
            slope: 1,
            constant: 3,
            linear: -1,
        };
        let mut proof = Specialization {
            pair: fit(Kernel::Product { scale: 4 }).ok_or("missing test value")?,
            a: q(1) / q(2),
            b: q(1) / q(4),
        };
        proof.check(&goal).ok_or("missing test value")?;
        proof.b = q(0);
        assert!(proof.check(&goal).is_none());
        proof.b = q(1) / q(4);
        proof.a = -proof.a;
        assert!(proof.check(&goal).is_none());
        Ok(())
    }
}
