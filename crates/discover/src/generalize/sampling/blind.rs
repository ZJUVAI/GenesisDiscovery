//! Fit a polynomial from one exact answer at a time. No operation names
//! or source objects enter this module.
use super::{Point, Q, System, q};

pub struct Fit(Vec<Option<System>>);
impl Default for Fit {
    fn default() -> Self {
        Self(
            (0..=5)
                .map(|d| {
                    Some(System {
                        pivots: vec![None; (d + 1) * (d + 2) / 2],
                        rank: 0,
                    })
                })
                .collect(),
        )
    }
}
impl Fit {
    pub fn observe(&mut self, [x, y]: Point, value: &Q) -> Vec<Vec<Q>> {
        let p = q(i64::from(x) + 1);
        let r = q(i64::from(y) + 1);
        let mut basis = Vec::new();
        let mut out = Vec::new();
        for (d, slot) in self.0.iter_mut().enumerate() {
            basis.extend((0..=d).map(|i| p.pow(i as i32) * r.pow((d - i) as i32)));
            let Some(model) = slot else {
                continue;
            };
            let mut row = basis.clone();
            row.push(-value);
            if model.insert(row).is_none() {
                *slot = None;
            } else if model.rank == model.pivots.len() {
                if let Some(v) = model.values(0) {
                    out.push(v);
                }
                *slot = None;
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generalize::sampling::Order;
    #[test]
    fn first_consistent_degree() {
        for o in [
            Order::Prefix,
            Order::Total,
            Order::Axes,
            Order::Lines,
            Order::Shuffle(5),
        ] {
            let mut fit = Fit::default();
            let mut ok = false;
            for [x, y] in o.points() {
                let v = q((x as i64 + 1) * (y as i64 + 1));
                for c in fit.observe([x, y], &v) {
                    if c.len() == 6 {
                        assert_eq!(c, [0, 0, 0, 0, 1, 0].map(q));
                        ok = true;
                    }
                }
                if ok {
                    break;
                }
            }
            assert!(ok);
        }
    }
}
