//! Infer the product slopes and the rational remainder from two checked orders.
use super::{Q, Term, Witness, q};
use num_traits::{ToPrimitive, Zero};
use std::collections::BTreeMap;
use verify::harmonic::{
    cubic::Identity,
    generator::{Family, Generator},
};

pub type Parent = (Identity, Witness);
type Terms = BTreeMap<(u8, Vec<u8>), Q>;
fn normalized(w: &Witness) -> Terms {
    let mut out = Terms::new();
    for term in &w.terms {
        let mut atoms = term.atoms.clone();
        atoms.sort_unstable();
        *out.entry((term.pole, atoms)).or_default() +=
            q(term.coefficient.into()) / q(w.denominator.into());
    }
    out.retain(|_, c| !c.is_zero());
    out
}

fn int(x: Q) -> Option<i32> {
    if x.is_integer() {
        x.to_integer().to_i32()
    } else {
        None
    }
}

pub fn learn(parents: &[Parent; 2]) -> Option<(Family, Generator)> {
    for (i, (g, w)) in parents.iter().enumerate() {
        if usize::from(g.order) != i + 1 || w.split != w.denominator {
            return None;
        }
        w.replay(g)?;
    }
    let one = normalized(&parents[0].1);
    let two = normalized(&parents[1].1);
    let get = |map: &Terms, k, atoms: Vec<u8>| map.get(&(k, atoms)).cloned().unwrap_or_default();
    let n = get(&one, 0, vec![0]);
    let k = get(&one, 0, vec![1]);
    let cross = get(&two, 0, vec![0, 2]);
    let first = get(&one, 0, vec![]);
    if cross.is_zero() || n.is_zero() || k.is_zero() || first.is_zero() {
        return None;
    }
    let x = &n * &k / cross;
    let c = get(&two, 0, vec![]) / &first;
    let y = first - &x * &c;
    let d = q(2) * get(&one, 1, vec![]);
    let a = int(n / &x)?;
    let law = Generator {
        slopes: [a, int(k / &x)?, int(c)?],
        numerator: [int(x.clone())?, int(y.clone())?],
        correction: int(d.clone())?,
    };
    let goal = Family {
        slope: a,
        constant: int(q(3) * x / q(2))?,
        linear: int((q(3) * y + d) / q(2))?,
    };
    law.check(&goal)?;
    for (g, w) in parents {
        if expand(&law, g.order)? != normalized(w) {
            return None;
        }
    }
    Some((goal, law))
}

// Expand the elementary products using the logarithm of the product.
// A partition with r copies of p contributes ((-1)^(p-1)/p)^r / r!.
fn expand(law: &Generator, order: u8) -> Option<Terms> {
    if !(1..=5).contains(&order) {
        return None;
    }
    let [a, b, c] = law.slopes.map(|v| q(v.into()));
    let [x, y] = law.numerator.map(|v| q(v.into()));
    let mut out = Terms::new();
    for term in super::basis_for(order) {
        if term.pole > 1 || term.atoms.iter().any(|&t| t >= 2 * order) {
            continue;
        }
        let mut product = q(1);
        let mut degree = order;
        let mut count = 0;
        let mut prev = None;
        for &atom in &term.atoms {
            let p = atom % order + 1;
            count = if prev == Some(atom) { count + 1 } else { 1 };
            prev = Some(atom);
            let slope = if atom < order { &a } else { &b };
            product *= slope.pow(p.into()) * q(if p.is_multiple_of(2) { -1 } else { 1 })
                / q(i64::from(p) * count);
            degree -= p;
        }
        let factor = if degree == 0 {
            x.clone()
        } else {
            let tail = c.pow(i32::from(degree - 1));
            if term.pole == 0 {
                (&x * &c + &y) * tail
            } else {
                q(law.correction.into()) * tail / q(2)
            }
        };
        let value = product * factor;
        if !value.is_zero() {
            out.insert((term.pole, term.atoms), value);
        }
    }
    Some(out)
}

pub fn predict(law: &Generator, order: u8) -> Option<Parent> {
    let rows = expand(law, order)?;
    let den = 2 * (1..=i64::from(order)).product::<i64>();
    let terms = rows
        .into_iter()
        .map(|((pole, atoms), v)| {
            Some(Term {
                pole,
                atoms,
                coefficient: int(v * q(den))?,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    let w = Witness {
        denominator: den as i32,
        split: den as i32,
        terms,
    };
    Some((w.identity(order)?, w))
}
