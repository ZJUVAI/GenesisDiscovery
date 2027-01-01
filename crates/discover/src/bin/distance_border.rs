//! Grow integer boxes until no point can resolve all images by itself.
use std::collections::{BTreeMap, HashMap};
use std::io::{self, BufRead};
type Row = Vec<i64>;
type Point = [i64; 3];
type Collision = (Row, Row, Row);

fn extend(p: Point, i: i64, x: i64, e: u32) -> Point {
    [p[0] + x, p[1] + i * x, p[2] + i.pow(e) * x]
}
fn frontier(b: i64, e: u32, partial: bool) -> Option<(Row, Vec<Collision>)> {
    let mut candidates = vec![([0; 3], vec![])];
    let mut images = BTreeMap::from([([0; 3], vec![])]);
    let mut lost = vec![];
    for i in 0..=18 {
        if (b + 1).pow(i as u32 + 1) > 262144 {
            return if partial {
                Some((candidates.first()?.1.clone(), vec![]))
            } else {
                None
            };
        }
        let mut next = BTreeMap::new();
        for (p, row) in images {
            for x in 0..=b {
                let mut r = row.clone();
                r.push(x);
                next.entry(extend(p, i, x, e)).or_insert(r);
            }
        }
        images = next;
        let best = candidates.first()?.1.clone();
        let mut keep = vec![];
        for (p, row) in candidates {
            'child: for x in 0..=b {
                let mut r = row.clone();
                r.push(x);
                let center = extend(p, i, x, e);
                let mut seen = HashMap::<i64, &Row>::new();
                for (y, v) in &images {
                    let key = (0..3).map(|j| y[j] * (y[j] - 2 * center[j])).sum();
                    if let Some(w) = seen.insert(key, v) {
                        lost.push((r, w.clone(), v.clone()));
                        continue 'child;
                    }
                }
                keep.push((center, r));
            }
        }
        if keep.is_empty() {
            return Some((best, lost));
        }
        candidates = keep;
    }
    None
}
fn search(e: u32, partial: bool) -> Option<Vec<(Row, Vec<Collision>)>> {
    if !(1..=4).contains(&e) {
        return None;
    }
    let mut output = vec![];
    for b in 1..=8 {
        let row = frontier(b, e, partial)?;
        let done = row.0.len() == 1;
        output.push(row);
        if done {
            return Some(output);
        }
    }
    None
}
fn main() -> discover::Result<()> {
    let partial = std::env::args().nth(1).as_deref() == Some("--partial");
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&search(serde_json::from_str(&line?)?, partial))?
        );
    }
    Ok(())
}
