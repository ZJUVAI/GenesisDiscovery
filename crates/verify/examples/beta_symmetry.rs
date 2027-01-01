//! Check the projective potential and completeness by cross ratios.
use std::{
    collections::BTreeSet,
    io::{self, BufRead},
};
type Point = [i64; 2];
fn wedge([a, b]: Point, [c, d]: Point) -> i64 {
    a * d - b * c
}
fn ratio([a, b, c, d]: [Point; 4]) -> Point {
    [wedge(a, c) * wedge(b, d), wedge(a, d) * wedge(b, c)]
}
fn check(maps: Vec<[i64; 4]>) -> Option<Vec<Point>> {
    if maps.len() > 24 {
        return None;
    }
    let s = [[0, 1], [1, 1], [-1, 1], [1, 0]];
    let mut need = BTreeSet::new();
    for a in s {
        for b in s {
            for c in s {
                for d in s {
                    let seq = [a, b, c, d];
                    if seq.into_iter().collect::<BTreeSet<_>>().len() == 4
                        && wedge(ratio(s), ratio(seq)) == 0
                    {
                        need.insert(seq);
                    }
                }
            }
        }
    }
    let mut values = vec![];
    for m in maps {
        if m.iter().any(|x| x.unsigned_abs() > 8) {
            return None;
        }
        let [a, b, c, d] = m;
        let det = a * d - b * c;
        if det == 0 {
            return None;
        }
        let act = |[x, y]: Point| [a * x + b * y, c * x + d * y];
        let mut seq = s;
        for i in 0..4 {
            seq[i] = *s.iter().find(|&&p| wedge(act(s[i]), p) == 0)?
        }
        if !need.remove(&seq) {
            return None;
        }
        // Clear denominators. Each side has degree at most twelve.
        for x in -6..=6 {
            let [u, v] = act([x, 1]).map(i128::from);
            let t = i128::from(x);
            let f = |x: i128, y: i128| (x * x + y * y).pow(2);
            let g = |x: i128, y: i128| (x * y * (x * x - y * y)).pow(2);
            if i128::from(det).pow(2) * f(u, v) * g(t, 1) != f(t, 1) * g(u, v) {
                return None;
            }
        }
        values.push(act([1, 2]));
    }
    need.is_empty().then_some(values)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(check))?
        );
    }
    Ok(())
}
