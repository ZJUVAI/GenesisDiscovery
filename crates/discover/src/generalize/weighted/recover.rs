//! Identify an added weighted sum from the transition matrix alone.
//! A permutation fixes the observed entry and moves its source to slot one.
use super::{Law, Pencil, fit, mixing, transport};
use serde::Serialize;
use std::collections::HashMap;
use verify::recurrence::Matrix;

#[derive(Serialize)]
pub struct Node {
    system: Pencil,
    law: Law,
    parent: Option<usize>,
    source: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    basis: Option<mixing::Basis>,
}

#[derive(Default, Serialize)]
pub struct Graph {
    nodes: Vec<Node>,
    roots: Vec<Option<usize>>,
    #[serde(skip)]
    cache: HashMap<(Matrix, Matrix), usize>,
}

pub(super) fn peel(p: &Pencil) -> Option<(usize, Pencil, Pencil)> {
    let d = p.constant.len();
    let active = |i: usize, j: usize| p.constant[i][j] != [0, 0] || p.linear[i][j] != [0, 0];
    if d <= 2 || (1..d).any(|i| active(i, 0)) {
        return None;
    }
    let mut sources = (1..d).filter(|&j| active(0, j));
    let src = sources.next()?;
    if sources.next().is_some() {
        return None;
    }
    let mut order: Vec<_> = (0..d).collect();
    order.swap(1, src);
    let permute = |m: &Matrix, start: usize| -> Matrix {
        let ids = &order[start..];
        ids.iter()
            .map(|&i| ids.iter().map(|&j| m[i][j]).collect())
            .collect()
    };
    let system = |start| Pencil {
        constant: permute(&p.constant, start),
        linear: permute(&p.linear, start),
    };
    Some((src, system(0), system(1)))
}

impl Graph {
    fn solve(&mut self, p: &Pencil, share: bool) -> Option<usize> {
        if !p.valid() {
            return None;
        }
        let key = (p.constant.clone(), p.linear.clone());
        if share && let Some(&id) = self.cache.get(&key) {
            return Some(id);
        }
        let reduced = mixing::reduce(p);
        let input = reduced.as_ref().map_or(p, |(_, q)| q);
        let (law, parent, source) = if let Some((src, ordered, base)) = peel(input) {
            let id = self.solve(&base, share)?;
            let mut w = transport(&ordered, &self.nodes[id].law)?;
            // Swapping two state columns changes the sign of every minor.
            if src != 1 {
                for v in w.coefficients.iter_mut().flatten().flatten() {
                    *v = -&*v;
                }
            }
            (w, Some(id), Some(src))
        } else {
            let d = p.constant.len();
            let size = 1 + d * (d + 1) / 2;
            (fit(p, &vec![size; size])?, None, None)
        };
        law.check(p)?;
        let id = self.nodes.len();
        self.nodes.push(Node {
            system: p.clone(),
            law,
            parent,
            source,
            basis: reduced.map(|(t, _)| t),
        });
        if share {
            self.cache.insert(key, id);
        }
        Some(id)
    }

    pub fn build(tasks: &[Pencil], share: bool) -> Self {
        let mut g = Self::default();
        for p in tasks {
            let root = g.solve(p, share);
            g.roots.push(root);
        }
        g
    }
}
