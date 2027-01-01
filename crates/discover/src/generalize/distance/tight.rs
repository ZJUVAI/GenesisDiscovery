//! Bound the high moment at fixed mass and first moment.
use super::{Pair, complete};

struct Layer {
    mass: i64,
    first: i64,
    bounds: Vec<(i128, i128)>,
}
impl Layer {
    fn slot(&self, x: i64, y: i64) -> Option<usize> {
        if x.abs() > self.mass || y.abs() > self.first {
            return None;
        }
        Some(((x + self.mass) * (2 * self.first + 1) + y + self.first) as usize)
    }
    fn contains(&self, x: i64, y: i64, z: i128) -> bool {
        self.slot(x, y).is_some_and(|k| {
            let (a, b) = self.bounds[k];
            (a..=b).contains(&z)
        })
    }
    fn extend(&self, i: i64, p: i128) -> Self {
        let mass = self.mass + 3;
        let first = self.first + 3 * i;
        let mut out = Self {
            mass,
            first,
            bounds: vec![(i128::MAX, i128::MIN); ((2 * mass + 1) * (2 * first + 1)) as usize],
        };
        for (k, &(a, b)) in self.bounds.iter().enumerate() {
            if a > b {
                continue;
            }
            let x = k as i64 / (2 * self.first + 1) - self.mass;
            let y = k as i64 % (2 * self.first + 1) - self.first;
            for t in -3..=3 {
                if let Some(idx) = out.slot(x + t, y + i * t) {
                    let r = &mut out.bounds[idx];
                    let delta = i128::from(t) * p;
                    r.0 = r.0.min(a + delta);
                    r.1 = r.1.max(b + delta);
                }
            }
        }
        out
    }
}
struct Search {
    layers: Vec<Layer>,
    powers: Vec<i128>,
    q: i64,
    count: u64,
}
#[derive(Clone, Copy)]
struct Need {
    x: i64,
    y: i64,
    z: i128,
    plus: i64,
    minus: i64,
}
impl Search {
    fn visit(&mut self, d: &mut [i64], k: usize, r: Need) -> Option<Pair> {
        if self.count >= 50_000_000 {
            return None;
        }
        self.count += 1;
        if r.plus < 0 || r.minus < 0 || !self.layers[k].contains(r.x, r.y, r.z) {
            return None;
        }
        if k == 0 {
            return complete(d);
        }
        let i = k - 1;
        let w = self.q - i as i64;
        for t in [0, 1, -1, 2, -2, 3, -3] {
            let loss = (-w * t).max(0);
            d[i] = t;
            let next = Need {
                x: r.x - t,
                y: r.y - t * i as i64,
                z: r.z - i128::from(t) * self.powers[i],
                plus: r.plus - loss,
                minus: r.minus - loss,
            };
            if let Some(pair) = self.visit(d, i, next) {
                return Some(pair);
            }
        }
        None
    }
}
pub fn run(n: usize, e: u32) -> (u64, Option<Pair>) {
    if !(2..=24).contains(&n) || !(2..=16).contains(&e) {
        return (0, None);
    }
    let powers: Vec<_> = (0..n).map(|i| (i as i128).pow(e)).collect();
    let mut layers = vec![Layer {
        mass: 0,
        first: 0,
        bounds: vec![(0, 0)],
    }];
    for (i, &p) in powers.iter().enumerate() {
        layers.push(layers[i].extend(i as i64, p));
    }
    let mut search = Search {
        powers,
        layers,
        q: 1,
        count: 0,
    };
    let mut d = vec![0; n];
    for q in 1..n as i64 {
        search.q = q;
        let plus = 3 * q * (q + 1) / 2 - q * q - 1;
        let m = n as i64 - q - 1;
        let minus = 3 * m * (m + 1) / 2 - q * q - 1;
        let result = search.visit(
            &mut d,
            n,
            Need {
                x: 2 * q,
                y: -2,
                z: 0,
                plus,
                minus,
            },
        );
        if result.is_some() {
            return (search.count, result);
        }
    }
    (search.count, None)
}
