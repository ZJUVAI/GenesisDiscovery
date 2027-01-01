//! Choose probes that separate grid points under a recovered quadratic distance.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};
type Row = Vec<i64>;
fn solve((d, b, q): (usize, i64, Row)) -> Option<Vec<Row>> {
    if !(1..=8).contains(&d)
        || !(1..=32).contains(&b)
        || (b + 1).checked_pow(d as u32)? > 500000
        || q.len() != d * (d + 1) / 2
        || q.iter().any(|x| !(-1000000..=1000000).contains(x))
    {
        return None;
    }
    let mut form = vec![vec![0; d]; d];
    let mut k = 0;
    for i in 0..d {
        for j in i..d {
            let v = if i == j { 2 * q[k] } else { q[k] };
            form[i][j] = v;
            form[j][i] = v;
            k += 1;
        }
    }
    let dot = |x: &[i64], y: &[i64]| x.iter().zip(y).map(|(a, b)| a * b).sum::<i64>();
    let mut points = BTreeMap::new();
    for mut m in 0..(b + 1).pow(d as u32) {
        let x: Row = (0..d)
            .map(|_| {
                let v = m % (b + 1);
                m /= b + 1;
                v
            })
            .collect();
        let y: Row = form.iter().map(|r| dot(r, &x)).collect();
        points.entry(y).or_insert(x);
    }
    let mut buckets = BTreeMap::<i64, Vec<&Row>>::new();
    for (y, x) in &points {
        buckets.entry(dot(y, x)).or_default().push(y);
    }
    let ties: Vec<_> = buckets.into_values().filter(|v| v.len() > 1).collect();
    let mut probes = vec![vec![0; d]];
    if !ties.is_empty() {
        let select = points.values().take(4096).find(|x| {
            ties.iter().all(|bucket| {
                let mut seen = BTreeSet::new();
                bucket.iter().all(|y| seen.insert(dot(x, y)))
            })
        })?;
        probes.push(select.clone());
    }
    Some(probes)
}
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&solve(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
