//! Seek two width-three inputs with equal high moments and squared norms.
use discover::generalize::distance::{Pair, bounded_collision, complete};
use std::io::{self, BufRead};
struct Search {
    weights: Vec<i128>,
    limits: Vec<Vec<(i128, i128)>>,
    nodes: u64,
}
impl Search {
    fn new(n: usize, e: u32) -> Self {
        let weights: Vec<_> = (0..n).map(|i| (i as i128).pow(e)).collect();
        let mut limits = vec![vec![(0, 0)]];
        for (i, &w) in weights.iter().enumerate().skip(1) {
            let mut row = vec![(i128::MAX, i128::MIN); 3 * i * (i + 1) + 1];
            for (k, &(low, high)) in limits[i - 1].iter().enumerate() {
                for u in 0..=6 {
                    let v = &mut row[k + u * i];
                    let t = (u as i128 - 3) * w;
                    v.0 = v.0.min(low + t);
                    v.1 = v.1.max(high + t);
                }
            }
            limits.push(row);
        }
        Self {
            weights,
            limits,
            nodes: 0,
        }
    }
    fn visit(&mut self, i: usize, y: i64, z: i128, d: &mut [i64]) -> Option<Pair> {
        if self.nodes >= 50_000_000 {
            return None;
        }
        self.nodes += 1;
        let row = &self.limits[i];
        let &(lo, hi) = row.get((y + (row.len() / 2) as i64) as usize)?;
        if z < lo || z > hi {
            return None;
        }
        for t in [0, 1, -1, 2, -2, 3, -3] {
            d[i] = t;
            let answer = if i == 0 {
                complete(d)
            } else {
                self.visit(
                    i - 1,
                    y - i as i64 * t,
                    z - self.weights[i] * i128::from(t),
                    d,
                )
            };
            if answer.is_some() {
                return answer;
            }
        }
        None
    }
}
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let (n, e): (usize, u32) = serde_json::from_str(&line?)?;
        if !(2..=24).contains(&n) || !(2..=16).contains(&e) {
            return Err("invalid size".into());
        }
        if std::env::args().nth(1).as_deref() == Some("--tight") {
            println!("{}", serde_json::to_string(&bounded_collision(n, e))?);
            continue;
        }
        let mut search = Search::new(n, e);
        let result = search.visit(n - 1, -2, 0, &mut vec![0; n]);
        println!("{}", serde_json::to_string(&(search.nodes, result))?);
    }
    Ok(())
}
