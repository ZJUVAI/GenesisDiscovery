//! Recover values along a tree. Change to a polynomial basis at the first zero parent.
use super::{Design, Goal, Point, Q};
use num_traits::{One, Zero};
use std::collections::BTreeMap;

type Node = (u8, u8);

/// Product of three binomial polynomials in the triangle coordinates.
/// Each factor has the form (constant + a*q + b*p - r)/(r+1).
fn column(d: u8, (x, y): Node) -> Vec<Q> {
    let mut v = vec![Q::one()];
    let mut level = 0;
    for (count, c, a, b) in [
        (x - y, 0, -1, 1),
        (y - 1, -1, 1, 0),
        (d + 1 - x, i32::from(d) + 1, 0, -1),
    ] {
        for r in 0..count {
            let mut next = vec![Q::zero(); v.len() + level + 2];
            let mut i = 0;
            for k in 0..=level {
                for _ in 0..=k {
                    for (j, m) in [(i, c - i32::from(r)), (i + k + 1, a), (i + k + 2, b)] {
                        if m != 0 {
                            next[j] += &v[i] * Q::new(m.into(), (r + 1).into());
                        }
                    }
                    i += 1;
                }
            }
            v = next;
            level += 1;
        }
    }
    v
}

#[derive(Clone)]
pub struct Table(BTreeMap<Node, Vec<Q>>);
impl Table {
    pub fn new(d: u8) -> Option<Self> {
        if !(1..=5).contains(&d) {
            return None;
        }
        Some(Self(
            (1..=d + 1)
                .flat_map(|x| (1..=x).map(move |y| ((x, y), column(d, (x, y)))))
                .collect(),
        ))
    }
}

pub struct Recovery<'a> {
    table: &'a Table,
    values: BTreeMap<Node, Q>,
    goal: Goal,
    fallback: Option<Design>,
}

impl<'a> Recovery<'a> {
    pub fn new(d: u8, anchor: Q, table: &'a Table) -> Option<Self> {
        if !(1..=5).contains(&d)
            || table.0.len() != usize::from((d + 1) * (d + 2) / 2)
            || anchor.is_zero()
        {
            return None;
        }
        Some(Self {
            table,
            values: BTreeMap::from([((1, 1), anchor.clone())]),
            goal: Goal {
                degree: d,
                anchor,
                samples: vec![],
            },
            fallback: None,
        })
    }

    fn expand(&self) -> Design {
        let mut known = vec![Q::zero(); self.table.0.len()];
        let mut space = vec![];
        for (p, column) in &self.table.0 {
            if let Some(value) = self.values.get(p) {
                for (a, b) in known.iter_mut().zip(column) {
                    *a += value * b;
                }
            } else {
                space.push(column.clone());
            }
        }
        space.push(known);
        Design {
            space,
            goal: Goal {
                degree: self.goal.degree,
                anchor: self.goal.anchor.clone(),
                samples: self.goal.samples.clone(),
            },
        }
    }

    pub fn choose(&mut self, points: &mut std::vec::IntoIter<Point>) -> Option<Point> {
        if self.fallback.is_none() {
            if self.values.len() == self.table.0.len() {
                return None;
            }
            let &[x, y, s] = points.as_slice().first()?;
            if s <= 1
                && self.values.get(&(x, y)).is_some_and(|v| !v.is_zero())
                && self.table.0.contains_key(&(x + 1, y + s))
                && !self.values.contains_key(&(x + 1, y + s))
            {
                return points.next();
            }
            self.fallback = Some(self.expand());
        }
        self.fallback.as_ref()?.choose_in(points)
    }

    pub fn update(&mut self, pt: Point, pair: [Q; 2]) -> Option<()> {
        if let Some(f) = &mut self.fallback {
            return f.update(pt, pair);
        }
        let [x, y, s] = pt;
        let [u, v] = &pair;
        let parent = self.values.get(&(x, y))?;
        if u.is_zero()
            || parent.is_zero()
            || s > 1
            || !self.table.0.contains_key(&(x + 1, y + s))
            || self.values.contains_key(&(x + 1, y + s))
        {
            return None;
        }
        self.values.insert((x + 1, y + s), parent * v / u);
        self.goal.samples.push((pt, pair));
        Some(())
    }

    pub fn answer(&self) -> Option<Vec<Q>> {
        match &self.fallback {
            Some(d) => d.answer(),
            None => self.expand().answer(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cardinal_values() {
        for d in 1..=5 {
            let Some(t) = Table::new(d) else {
                panic!("missing table")
            };
            for (node, col) in &t.0 {
                for &(x, y) in t.0.keys() {
                    let val: Q = col
                        .iter()
                        .zip(super::super::basis(x, y))
                        .map(|(a, b)| a * b)
                        .sum();
                    assert_eq!(val, Q::from_integer(u8::from(*node == (x, y)).into()));
                }
            }
        }
    }
}
