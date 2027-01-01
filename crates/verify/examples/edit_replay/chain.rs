//! Each edit references two earlier checked results. Reconstruct both
//! changes from the actual objects. Only roots use full evaluation.
use super::{Q, Term, determinant, operators};
use serde::Deserialize;
use verify::families::Goal;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Node {
    goal: Goal,
    answer: Vec<Q>,
    edit: Option<(usize, usize, Vec<Term>)>,
}

fn exact(v: &[i32]) -> Option<Vec<Q>> {
    if v.len() > 21 {
        return None;
    }
    Some(
        v.iter()
            .map(|&a| Q::from_integer(a.into()))
            .chain(std::iter::repeat(Q::default()))
            .take(21)
            .collect(),
    )
}

fn edited(parent: &Goal, child: &Goal, small: &Goal, terms: &[Term]) -> Option<Vec<Q>> {
    match (parent, child, small) {
        (Goal::Determinant(a), Goal::Determinant(b), Goal::Determinant(c)) => {
            determinant(terms)?;
            let n = a.len();
            if n < 2 || b.len() != n || b.iter().any(|row| row.len() != n) {
                return None;
            }
            let mut changed = None;
            for i in 0..n {
                for j in 0..n {
                    if a[i][j] != b[i][j] && changed.replace((i, j)).is_some() {
                        return None;
                    }
                }
            }
            let (i, j) = changed?;
            let mut minor = a.clone();
            minor.remove(i);
            for r in &mut minor {
                r.remove(j);
            }
            if &minor != c {
                return None;
            }
            let mut delta = exact(&b[i][j])?;
            for (v, t) in delta.iter_mut().zip(exact(&a[i][j])?) {
                *v -= t;
                if (i + j) % 2 == 1 {
                    *v = -v.clone();
                }
            }
            Some(delta)
        }
        (Goal::Operators(s, t, a), Goal::Operators(u, v, b), Goal::Operators(k, h, c)) => {
            operators(terms)?;
            if (s, t) != (u, v) || (s, t) != (k, h) || a.len() != b.len() {
                return None;
            }
            let i = a.iter().zip(b).position(|(x, y)| x != y)?;
            if a[i].0 == a.get(i + 1)?.0 {
                return None;
            }
            let mut expected = a.clone();
            expected.swap(i, i + 1);
            if &expected != b {
                return None;
            }
            expected.drain(i..i + 2);
            if &expected != c {
                return None;
            }
            exact(&[if a[i].0 { 1 } else { -1 }])
        }
        _ => None,
    }
}

fn sum_product(base: &[Q], a: &[Q], b: &[Q]) -> Option<Vec<Q>> {
    let degrees = (0..=5)
        .flat_map(|d| (0..=d).map(move |k| (d, k)))
        .collect::<Vec<_>>();
    let mut result = base.to_vec();
    for (i, v) in a.iter().enumerate() {
        for (j, w) in b.iter().enumerate() {
            if v == &Q::default() || w == &Q::default() {
                continue;
            }
            let d = degrees[i].0 + degrees[j].0;
            let index = d * (d + 1) / 2 + degrees[i].1 + degrees[j].1;
            *result.get_mut(index)? += v * w;
        }
    }
    Some(result)
}

pub(super) fn check(nodes: &[Node], points: bool) -> Option<usize> {
    if !(1..=128).contains(&nodes.len()) {
        return None;
    }
    let mut count = 0;
    for (i, node) in nodes.iter().enumerate() {
        if node.answer.len() != 21
            || node
                .answer
                .iter()
                .any(|q| q.numer().bits().max(q.denom().bits()) > 512)
        {
            return None;
        }
        if let Some((parent, small, terms)) = &node.edit {
            let base = nodes[..i].get(*parent)?;
            let deleted = nodes[..i].get(*small)?;
            let delta = edited(&base.goal, &node.goal, &deleted.goal, terms)?;
            if sum_product(&base.answer, &deleted.answer, &delta)? != node.answer {
                return None;
            }
            count += 1;
        } else if points {
            if !super::points::check(&node.goal, &node.answer)? {
                return None;
            }
        } else if !node.goal.prepare()?.accepts(&node.answer) {
            return None;
        }
    }
    Some(count)
}
