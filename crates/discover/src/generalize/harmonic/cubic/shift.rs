//! Expand the checked positive factorial pair in its parameter and a shift of k.
use super::{Q, Term, Witness, q};
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};
use std::collections::BTreeMap;
use verify::{
    harmonic::cubic::Identity,
    wz::{Goal, Kernel, Proof},
};

type Poly = BTreeMap<Vec<u8>, Q>;
type PairTerms = BTreeMap<(u8, Vec<u8>), Q>;
pub type Output = (u8, u8, Identity, Witness);

fn choose(n: u8, k: u8) -> Q {
    (1..=k).fold(q(1), |a, i| a * q((n - k + i).into()) / q(i.into()))
}

// Multiply the two products by exponentiating their formal logarithms.
// A power of t uses even sums at n. A power of h uses sums at u-1 and k.
fn product(order: u8, t: u8, h: u8) -> Poly {
    let mut rows = vec![vec![Poly::new(); usize::from(h) + 1]; usize::from(t) + 1];
    rows[0][0].insert(vec![], q(1));
    for r in 1..=t + h {
        let (i, j) = (r.min(t), r.saturating_sub(t));
        let (axis, limit) = if j == 0 { (0, i) } else { (1, j) };
        let mut out = Poly::new();
        for p in 1..=limit {
            let (a, b) = if axis == 0 { (i - p, j) } else { (i, j - p) };
            for (atoms, c) in &rows[a as usize][b as usize] {
                let mut add = |index: u8, sign: i64| {
                    let mut key = atoms.clone();
                    key.push(index);
                    key.sort_unstable();
                    *out.entry(key).or_default() += c * q(sign) / q(limit.into());
                };
                if axis == 0 {
                    add(2 * p - 1, -1);
                } else {
                    add(2 * order + p - 1, 1);
                    add(order + p - 1, -1);
                }
            }
        }
        rows[i as usize][j as usize] = out;
    }
    std::mem::take(&mut rows[t as usize][h as usize])
}

// Extract t^j h^r from the first member divided by its unshifted value.
fn first(order: u8, j: u8, r: u8) -> Poly {
    let mut y = Poly::new();
    for i in 0..=j {
        for l in 0..=r {
            let scale = choose(2 * i + l, l);
            for (atoms, c) in product(order, j - i, r - l) {
                *y.entry(atoms).or_default() += &scale * c;
            }
        }
    }
    y
}

fn expand(j: u8, r: u8, t_coefficient: &Q) -> Option<Witness> {
    let order = 2 * j + r;
    let mut terms = PairTerms::new();
    let mut add = |pole: u8, atoms: Vec<u8>, v: Q| *terms.entry((pole, atoms)).or_default() += v;
    for (atoms, c) in first(order, j, r) {
        add(0, atoms, c);
    }
    // R(k-h)-R(k) = (1-v/u) sum_{p>=1} (h/u)^p / 2.
    for p in 1..=r {
        for (atoms, c) in first(order, j, r - p) {
            add(p, atoms.clone(), &c / q(2));
            add(p + 1, atoms, -c / q(2));
        }
    }
    // The parameter contributes t/[2(u-h)(v-h)].
    if j > 0 {
        for p in 0..=r {
            for s in 0..=r - p {
                for (atoms, c) in first(order, j - 1, r - p - s) {
                    add(p + 1, atoms, t_coefficient * c / q(2));
                }
            }
        }
    }
    let scale = choose(2 * j + 1 + r, r);
    for c in terms.values_mut() {
        *c /= &scale;
    }
    let den = terms.values().try_fold(1i64, |den, c| {
        let d = c.denom().to_i64()?;
        (den / den.gcd(&d)).checked_mul(d)
    })?;
    let terms = terms
        .into_iter()
        .filter(|(_, v)| !v.is_zero())
        .map(|((pole, atoms), c)| {
            let coefficient = (c * q(den)).to_integer().to_i32()?;
            Some(Term {
                atoms,
                pole,
                coefficient,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Witness {
        terms,
        denominator: den.try_into().ok()?,
        split: 0,
    })
}

pub fn generate(parent: &(Goal, Proof), orders: &[u8]) -> Option<Vec<Output>> {
    select(parent, orders, false)
}

pub fn select(parent: &(Goal, Proof), orders: &[u8], minimal_shift: bool) -> Option<Vec<Output>> {
    let (g, p) = parent;
    p.check(g)?;
    let [pair] = p.pairs.as_slice() else {
        return None;
    };
    if pair.kernel
        != (Kernel::Factorial {
            n: 1,
            k: -1,
            linear: true,
        })
        || orders.len() > 5
    {
        return None;
    }
    let [a, b, c, e] = pair.coefficients.as_slice() else {
        return None;
    };
    // Divide P(m,k,0) by v. This expansion needs R=(u+m)/(2u).
    if *a != q(3) || *b != q(4) || *c != q(1) {
        return None;
    }
    let mut out = vec![];
    for (i, &order) in orders.iter().enumerate() {
        if !(1..=5).contains(&order) || orders[..i].contains(&order) {
            return None;
        }
        for j in (if minimal_shift { order / 2 } else { 0 })..=order / 2 {
            let r = order - 2 * j;
            let w = expand(j, r, e)?;
            let goal = w.identity(order)?;
            out.push((j, r, goal, w));
        }
    }
    Some(out)
}
