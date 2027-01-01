//! Learn local implications between homogeneous equations on four-element sets.
use std::{
    collections::BTreeSet,
    io::{self, BufRead},
};
type Quad = [usize; 4];
fn face(v: [usize; 5], i: usize) -> Quad {
    std::array::from_fn(|j| v[j + usize::from(j >= i)])
}
fn pair(a: usize, b: usize) -> usize {
    a.min(b) * 5 + a.max(b)
}
type Rule = [i32; 5];
fn learn(law: [i32; 3]) -> Vec<Rule> {
    let mut out = vec![];
    for target in 0..5 {
        for skip in 0..5 {
            if target == skip {
                continue;
            }
            let mut found = None;
            for mut code in 0..2048 {
                let mut terms = Vec::new();
                let mut rule = [0; 5];
                for (i, c) in rule.iter_mut().enumerate() {
                    if i == skip {
                        continue;
                    }
                    let nodes = face([0, 1, 2, 3, 4], i);
                    let e = pair(i, nodes[code % 4]);
                    code /= 4;
                    let s = if i == target {
                        1
                    } else {
                        let sign = 1 - 2 * (code % 2) as i32;
                        code /= 2;
                        sign
                    };
                    *c = s * (e as i32 + 1);
                    let [a, b, c, d] = nodes;
                    for ((x, y), q) in [
                        (pair(a, b), pair(c, d)),
                        (pair(a, c), pair(b, d)),
                        (pair(a, d), pair(b, c)),
                    ]
                    .into_iter()
                    .zip(law)
                    {
                        let mut mon = [x, y, e];
                        mon.sort_unstable();
                        terms.push((mon, q * s));
                    }
                }
                terms.sort_unstable();
                if terms
                    .chunk_by(|a, b| a.0 == b.0)
                    .all(|t| t.iter().map(|p| p.1).sum::<i32>() == 0)
                {
                    found = Some(rule);
                    break;
                }
            }
            if let Some(rule) = found {
                out.push(rule)
            }
        }
    }
    out
}
fn solve((n, law, adjacent): (usize, [i32; 3], bool)) -> Option<Vec<([usize; 5], usize, Rule)>> {
    if !(5..=16).contains(&n) || law.iter().any(|x| !matches!(x, -1 | 1)) {
        return None;
    }
    let rules = learn(law);
    if rules.len() != 20 {
        return None;
    }
    let mut known = BTreeSet::new();
    let mut blocks = vec![];
    for a in 0..n {
        for b in a + 1..n {
            for c in b + 1..n {
                for d in c + 1..n {
                    if b == a + 1 && d == c + 1 && (!adjacent || c == b + 1) {
                        known.insert([a, b, c, d]);
                    }
                    for e in d + 1..n {
                        blocks.push([a, b, c, d, e]);
                    }
                }
            }
        }
    }
    let mut trace = vec![];
    loop {
        let old = known.len();
        for &v in &blocks {
            let missing: Vec<_> = (0..5).filter(|&i| !known.contains(&face(v, i))).collect();
            if missing.len() > 2 {
                continue;
            }
            for &t in &missing {
                let skip = missing
                    .iter()
                    .copied()
                    .find(|&i| i != t)
                    .unwrap_or((t + 1) % 5);
                let rule = rules[t * 4 + skip - usize::from(skip > t)];
                known.insert(face(v, t));
                trace.push((v, t, rule));
            }
        }
        if known.len() == old {
            break;
        }
    }
    Some(trace)
}
// Solve for each long edge from shorter ones after one forced change.
fn remove((n, i, j): (usize, usize, usize)) -> Option<Vec<num_rational::BigRational>> {
    use num_rational::BigRational as Q;
    use num_traits::{One, Zero};
    if !(4..=16).contains(&n) || i >= n - 3 || j < i + 2 || j >= n - 1 {
        return None;
    }
    let mut v = vec![vec![Q::zero(); n]; n];
    for span in 1..n {
        for a in 0..n - span {
            let d = a + span;
            let mut value = if span < 3 {
                Q::from_integer(span.into())
            } else {
                (&v[a][d - 1] * &v[a + 1][d] - &v[a][a + 1] * &v[d - 1][d]) / &v[a + 1][d - 1]
            };
            if (a, d) == (i, j + 1) {
                value += Q::one();
            }
            if value <= Q::zero() {
                return None;
            }
            v[a][d] = value;
        }
    }
    Some(
        v.into_iter()
            .enumerate()
            .flat_map(|(a, row)| row.into_iter().skip(a + 1))
            .collect(),
    )
}
fn octagon() -> Option<[i64; 3]> {
    for t in 3..=12 {
        for s in t + 2..=54 {
            for u in s + 1..=3 * s + 7 {
                let weight = |a: usize, b: usize| {
                    [
                        0,
                        3,
                        if a.is_multiple_of(2) { 3 } else { 3 * s },
                        3 * t,
                        if a.is_multiple_of(2) { 4 } else { 3 * u },
                    ][(b - a).min(8 - b + a)]
                };
                let mut good = true;
                for a in 0..5 {
                    for b in a + 1..6 {
                        for c in b + 1..7 {
                            for d in c + 1..8 {
                                let q = weight(a, b) * weight(c, d) + weight(a, d) * weight(b, c)
                                    - weight(a, c) * weight(b, d);
                                if if [a, b, c, d] == [0, 2, 4, 6] {
                                    q <= 0
                                } else {
                                    q >= 0
                                } {
                                    good = false;
                                }
                            }
                        }
                    }
                }
                if good {
                    return Some([t, s, u]);
                }
            }
        }
    }
    None
}
fn isolate((n, quad, positive): (usize, Quad, bool), [t, s, u]: [i64; 3]) -> Option<Vec<i64>> {
    if !(4..=32).contains(&n) || quad[3] >= n || quad.windows(2).any(|x| x[0] >= x[1]) {
        return None;
    }
    let mut points = vec![(0, 0); n];
    for (i, &a) in quad.iter().enumerate() {
        points[a] = (2 * i, 0);
        let gap = (quad[(i + 1) % 4] + n - a) % n;
        for j in 1..gap {
            points[(a + j) % n] = (2 * i + 1, j as i64);
        }
    }
    let m = 10000 * n as i64;
    let mut out = vec![];
    for (i, &(a, x)) in points.iter().enumerate() {
        for (j, &(b, y)) in points.iter().enumerate().skip(i + 1) {
            if positive {
                out.push(
                    if [i, j] == [quad[0], quad[2]] || [i, j] == [quad[1], quad[3]] {
                        3
                    } else {
                        2
                    },
                );
                continue;
            }
            let d = (b + 8 - a) % 8;
            let base = [
                0,
                3,
                if a.is_multiple_of(2) { 3 } else { 3 * s },
                3 * t,
                if a.is_multiple_of(2) { 4 } else { 3 * u },
            ][d.min(8 - d)];
            let d = d as i64;
            out.push(if d == 0 {
                (x - y) * (x - y)
            } else {
                base * (m * m + m * (d * x + (8 - d) * y) + 64 * x * y)
            });
        }
    }
    Some(out)
}
// Rounded circle chords propose candidates. Integer checks select the first fit.
fn metric((n, q, s): (usize, Quad, bool), shape: [i64; 3]) -> Option<(usize, Vec<i64>)> {
    let w = isolate((n, q, s), shape)?;
    if s {
        return Some((0, w));
    }
    let mut angle = vec![0.; n];
    for (i, &a) in q.iter().enumerate() {
        let count = (n + q[(i + 1) % 4] - a) % n;
        for j in 0..count {
            angle[(a + j) % n] = std::f64::consts::FRAC_PI_4 * (i as f64 + j as f64 / count as f64);
        }
    }
    let pairs: Vec<_> = (0..n)
        .flat_map(|i| (i + 1..n).map(move |j| (i, j)))
        .collect();
    let chord: Vec<_> = pairs
        .iter()
        .map(|&(i, j)| (angle[i] - angle[j]).sin().abs())
        .collect();
    let mut v: Vec<_> = w.iter().map(|&u| u as f64 / 1e10).collect();
    'round: for count in 1..=40 {
        for (x, y) in v.iter_mut().zip(&chord) {
            *x = (*x * y).sqrt();
        }
        let mut k = vec![vec![0i128; n]; n];
        let mut out = vec![];
        for (&x, &(i, j)) in v.iter().zip(&pairs) {
            let value = (x * 1e14).round() as i64;
            if !(1..=1_000_000_000_000_000_000).contains(&value) {
                continue 'round;
            }
            k[i][j] = value.into();
            k[j][i] = value.into();
            out.push(value);
        }
        for a in 0..n {
            for b in a + 1..n {
                for c in b + 1..n {
                    let tri = [k[a][b], k[b][c], k[a][c]];
                    if tri.iter().any(|&x| 2 * x >= tri.iter().sum::<i128>()) {
                        continue 'round;
                    }
                    for d in c + 1..n {
                        let lhs = k[a][b] * k[c][d] + k[a][d] * k[b][c] - k[a][c] * k[b][d];
                        if lhs.signum() != if q == [a, b, c, d] { 1 } else { -1 } {
                            continue 'round;
                        }
                    }
                }
            }
        }
        return Some((count, out));
    }
    None
}
type Signs = [i32; 5];
#[derive(serde::Serialize)]
enum Decision {
    Metric(Vec<i64>),
    Impossible(Rule),
}
fn patterns(law: [i32; 3]) -> Option<Vec<(Signs, Decision)>> {
    use std::collections::BTreeMap;
    if law.iter().any(|x| !matches!(x, -1 | 1)) {
        return None;
    }
    let rules = learn(law);
    let mut table = BTreeMap::new();
    let scales = [4, 6, 6, 4, 7];
    for mut code in 0..729 {
        let mut k = [[0i64; 5]; 5];
        for i in 0..5 {
            for j in i + 1..5 {
                let gap = if j == 4 {
                    100
                } else {
                    let v = 100 * (j - i) as i64 + code % 3 - 1;
                    code /= 3;
                    v
                };
                k[i][j] = gap * scales[i] * scales[j];
                k[j][i] = k[i][j];
            }
        }
        for shift in 0..5 {
            let w = |a: usize, b: usize| k[(a + shift) % 5][(b + shift) % 5];
            let signs = std::array::from_fn(|i| {
                let [a, b, c, d] = face([0, 1, 2, 3, 4], i);
                [w(a, b) * w(c, d), w(a, c) * w(b, d), w(a, d) * w(b, c)]
                    .into_iter()
                    .zip(law)
                    .map(|(x, y)| x * i64::from(y))
                    .sum::<i64>()
                    .signum() as i32
            });
            table.entry(signs).or_insert_with(|| {
                Decision::Metric(
                    (0..5)
                        .flat_map(|a| (a + 1..5).map(move |b| w(a, b)))
                        .collect(),
                )
            });
        }
    }
    for mut code in 0..243 {
        let p: Signs = std::array::from_fn(|_| {
            let x = code % 3 - 1;
            code /= 3;
            x
        });
        if table.contains_key(&p) {
            continue;
        }
        let r = rules.iter().find(|r| {
            r.iter().zip(p).all(|(&x, y)| x * y >= 0) && r.iter().zip(p).any(|(&x, y)| x * y > 0)
        })?;
        table.insert(p, Decision::Impossible(*r));
    }
    Some(table.into_iter().collect())
}
fn main() -> discover::Result<()> {
    let shape = std::sync::OnceLock::new();
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--patterns") {
            println!(
                "{}",
                serde_json::to_string(&patterns(serde_json::from_str(&line?)?))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--metric") {
            let task = serde_json::from_str(&line?)?;
            println!(
                "{}",
                serde_json::to_string(&shape.get_or_init(octagon).and_then(|v| metric(task, v)))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--sign") {
            let task = serde_json::from_str(&line?)?;
            println!(
                "{}",
                serde_json::to_string(&shape.get_or_init(octagon).and_then(|v| isolate(task, v)))?
            );
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("--remove") {
            println!(
                "{}",
                serde_json::to_string(&remove(serde_json::from_str(&line?)?))?
            );
            continue;
        }
        println!(
            "{}",
            serde_json::to_string(&solve(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
