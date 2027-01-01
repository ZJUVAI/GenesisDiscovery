//! Recover twice a quadratic score from unit probes and reuse its quadratic part.
use std::io::{self, BufRead, Write};
type Row = Vec<i64>;
fn probes(n: usize, known: bool) -> Vec<Row> {
    let mut rows = vec![vec![0; n]];
    for i in 0..n {
        let mut x = vec![0; n];
        x[i] = 1;
        rows.push(x);
    }
    if !known {
        for i in 0..n {
            for j in i..n {
                let mut x = vec![0; n];
                if i == j {
                    x[i] = -1;
                } else {
                    x[i] = 1;
                    x[j] = 1;
                }
                rows.push(x);
            }
        }
    }
    rows
}
fn features(x: &[i64]) -> Row {
    let mut v = vec![1];
    v.extend(x);
    for (i, a) in x.iter().enumerate() {
        v.extend(x[i..].iter().map(|b| a * b));
    }
    v
}
fn fit(n: usize, known: Option<Row>, v: Row) -> Option<Row> {
    if v.len() != probes(n, known.is_some()).len()
        || v.iter().any(|x| !(0..=1_000_000_000).contains(x))
    {
        return None;
    }
    let mut q = vec![2 * v[0]];
    let mut k = n + 1;
    for i in 0..n {
        let diag = if let Some(parent) = &known {
            parent[k - n - 1]
        } else {
            v[k] + v[i + 1] - 2 * v[0]
        };
        q.push(2 * (v[i + 1] - v[0]) - diag);
        k += n - i;
    }
    if let Some(parent) = known {
        q.extend(parent);
    } else {
        k = n + 1;
        for i in 0..n {
            for j in i..n {
                q.push(if i == j {
                    v[k] + v[i + 1] - 2 * v[0]
                } else {
                    2 * (v[k] - v[i + 1] - v[j + 1] + v[0])
                });
                k += 1;
            }
        }
    }
    Some(q)
}
fn main() -> discover::Result<()> {
    let mut lines = io::stdin().lock().lines();
    let mut out = io::stdout().lock();
    while let Some(line) = lines.next() {
        let (pool, parent): (Vec<Row>, Option<Row>) = serde_json::from_str(&line?)?;
        let n = pool.first().ok_or("empty")?.len();
        if !(1..=12).contains(&n)
            || pool.len() > 8192
            || pool
                .iter()
                .any(|x| x.len() != n || x.iter().any(|t| !(-32..=32).contains(t)))
            || parent.as_ref().is_some_and(|v| {
                v.len() != n * (n + 1) / 2
                    || v.iter()
                        .any(|t| !(-4_000_000_000..=4_000_000_000).contains(t))
            })
        {
            return Err("invalid pool".into());
        }
        let queries = probes(n, parent.is_some());
        if !queries.iter().all(|v| pool.contains(v)) {
            return Err("missing probe".into());
        }
        writeln!(out, "{}", serde_json::to_string(&queries)?)?;
        out.flush()?;
        let scores = serde_json::from_str(&lines.next().ok_or("scores")??)?;
        let q = fit(n, parent, scores).ok_or("fit")?;
        let idx = pool
            .iter()
            .position(|x| features(x).iter().zip(&q).map(|(a, b)| a * b).sum::<i64>() == 0);
        writeln!(out, "{}", serde_json::to_string(&(q, idx))?)?;
        out.flush()?;
    }
    Ok(())
}
