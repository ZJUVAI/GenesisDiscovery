//! Compile row coefficients before the batch. Save one proof per distinct choice.
use super::{Pattern, Rule};
use std::collections::BTreeMap;
type Key = ([i8; 6], Option<usize>);
type Pair = (usize, usize);
fn coef(t: [i8; 6], (a, b): Pair) -> i8 {
    (t[a] + t[b]) * if (a + b) % 2 == 0 { 1 } else { -1 }
}
fn proof((t, q): Key, edges: &[Pair], products: &[[(usize, usize); 3]]) -> Rule {
    let mut out = vec![];
    for (i, &e) in edges.iter().enumerate() {
        let k = coef(t, e);
        let mut v = vec![i, 29 - i];
        if let Some(id) = q {
            v.push(14 - id);
        }
        for _ in 0..k.unsigned_abs() {
            out.push((k.signum(), v.clone()));
        }
    }
    if let Some(id) = q {
        let total = t.iter().sum::<i8>();
        for (j, &(a, b)) in products[id].iter().enumerate() {
            for _ in 0..total.unsigned_abs() {
                out.push((
                    total.signum() * if j == 1 { -1 } else { 1 },
                    vec![29 - a, 29 - b],
                ));
            }
        }
    }
    out
}
pub(super) fn run(cases: Vec<Pattern>) -> (Vec<Rule>, Vec<Option<usize>>) {
    let edges: Vec<_> = (0..6)
        .flat_map(|a| (a + 1..6).map(move |b| (a, b)))
        .collect();
    let idx = |a: usize, b: usize| a * (11 - a) / 2 + b - a - 1;
    let products: Vec<_> = edges
        .iter()
        .rev()
        .map(|&(i, j)| {
            let v: Vec<_> = (0..6).filter(|&a| a != i && a != j).collect();
            let [a, b, c, d] = [v[0], v[1], v[2], v[3]];
            [
                (idx(a, b), idx(c, d)),
                (idx(a, c), idx(b, d)),
                (idx(a, d), idx(b, c)),
            ]
        })
        .collect();
    let mut table = vec![];
    for mut code in 0i16..729 {
        let t: [i8; 6] = std::array::from_fn(|_| {
            let x = code % 3 - 1;
            code /= 3;
            x as i8
        });
        let (mut pos, mut neg) = (0u16, 0u16);
        for (i, &e) in edges.iter().enumerate() {
            let k = coef(t, e);
            if k > 0 {
                pos |= 1 << (14 - i);
            } else if k < 0 {
                neg |= 1 << (14 - i);
            }
        }
        let sum = t.iter().sum::<i8>();
        if pos | neg != 0 {
            table.push((
                sum != 0,
                (pos | neg).count_ones(),
                sum.signum(),
                pos,
                neg,
                t,
            ));
        }
    }
    table.sort_unstable();
    let mut cache = BTreeMap::new();
    let mut rules = vec![];
    let hits = cases
        .iter()
        .map(|p| {
            if p.iter().any(|x| !(-1..=1).contains(x)) {
                return None;
            }
            let (mut pos, mut neg) = (0u16, 0u16);
            for (i, &x) in p.iter().enumerate() {
                if x > 0 {
                    pos |= 1 << i;
                } else if x < 0 {
                    neg |= 1 << i;
                }
            }
            let mut force = [None; 2];
            let mut weak = None;
            for (j, row) in products.iter().enumerate() {
                let [(a, b), (c, d), (e, f)] = *row;
                let z = [
                    p[14 - a] * p[14 - b],
                    -p[14 - c] * p[14 - d],
                    p[14 - e] * p[14 - f],
                ];
                if z == [0; 3] {
                    weak.get_or_insert(j);
                } else if !z.contains(&-1) {
                    force[1].get_or_insert(j);
                } else if !z.contains(&1) {
                    force[0].get_or_insert(j);
                }
            }
            let key = table.iter().find_map(|&(_, _, s, u, v, t)| {
                if pos & v != 0 || neg & u != 0 {
                    return None;
                }
                let strict = (pos & u) | (neg & v) != 0;
                if s == 0 {
                    return strict.then_some((t, None));
                }
                let id = force[usize::from(s > 0)].or(if strict { weak } else { None })?;
                Some((t, Some(id)))
            })?;
            Some(*cache.entry(key).or_insert_with(|| {
                let id = rules.len();
                rules.push(proof(key, &edges, &products));
                id
            }))
        })
        .collect();
    (rules, hits)
}
