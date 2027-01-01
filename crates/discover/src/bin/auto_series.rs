//! Generate factorial series expressions. Output proposals only, never evidence.
//! Standalone build: rustc --edition 2024 -O auto_series.rs -o auto_series
use std::f64::consts::{LN_2, PI};
use std::io::{self, Write};
use std::sync::atomic::{AtomicUsize, Ordering};

const TERMS: usize = 420;
const BITS: u32 = 22;
const SIZE: usize = 1 << BITS;
const MASK: usize = SIZE - 1;
const DIM: usize = 43;
const SHIFTS: [(i32, i32); 12] = [
    (1, 1),
    (2, -1),
    (2, 1),
    (3, -2),
    (3, -1),
    (3, 1),
    (3, 2),
    (4, -3),
    (4, -1),
    (4, 1),
    (6, -5),
    (6, -1),
];

fn gcd(mut a: i32, mut b: i32) -> i32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

fn kernels(budget: i32) -> Vec<[i32; 4]> {
    fn visit(out: &mut Vec<[i32; 4]>, e: &mut [i32; 4], j: usize, left: i32) {
        if j == 4 {
            out.push(*e);
            return;
        }
        let cost = if j == 0 { 1 } else { 2 };
        let m = left / cost;
        for i in -m..=m {
            e[j] = i;
            visit(out, e, j + 1, left - cost * i.abs());
        }
    }
    let mut out = Vec::new();
    visit(&mut out, &mut [0; 4], 0, budget);
    out
}

fn arguments(limit: i32) -> Vec<(i32, i32)> {
    let mut xs = Vec::new();
    for b in (2..=limit)
        .chain((2..=12i32).flat_map(|i| (2..=6).map(move |p| i.pow(p))))
        .chain((7..=22).map(|i| 1 << i))
    {
        let top = if b <= limit { 3 * b / 4 } else { 1 };
        for a in 1..=top {
            if gcd(a, b) == 1 {
                xs.extend([(a, b), (-a, b)]);
            }
        }
    }
    xs.sort_unstable();
    xs.dedup();
    xs
}

fn targets() -> Vec<(&'static str, f64)> {
    let r = 3f64.sqrt();
    vec![
        ("pi", PI),
        ("pi/r3", PI / r),
        ("pi/r2", PI / 2f64.sqrt()),
        ("pi2", PI * PI),
        ("pi3", PI.powi(3)),
        ("pi3/r3", PI.powi(3) / r),
        ("pi4", PI.powi(4)),
        ("ln2", LN_2),
        ("ln3", 3f64.ln()),
        ("ln2sq", LN_2 * LN_2),
        ("pi_ln2", PI * LN_2),
        ("zeta3", 1.2020569031595942),
        ("zeta5", 1.03692775514337),
        ("G", 0.915965594177219),
        ("invpi", 1. / PI),
        ("r2/pi", 2f64.sqrt() / PI),
        ("r3/pi", r / PI),
        ("invpi2", 1. / (PI * PI)),
    ]
}

// Index odd rational multiples by mantissa. Restore the power of two on a hit.
fn bin(x: f64) -> usize {
    ((x.to_bits() >> (52 - BITS)) as usize) & MASK
}
struct Entry {
    value: f64,
    name: &'static str,
    p: i32,
    q: i32,
    next: u32,
}
struct Table {
    head: Vec<u32>,
    data: Vec<Entry>,
}
impl Table {
    fn new() -> Self {
        let mut head = vec![u32::MAX; SIZE];
        let mut data = vec![];
        for (name, t) in targets() {
            for p in (1..=127).step_by(2) {
                for q in (1..=127).step_by(2) {
                    if gcd(p, q) != 1 {
                        continue;
                    }
                    let value = t * f64::from(p) / f64::from(q);
                    let h = bin(value);
                    // Include bins that can cross a rounding boundary.
                    let mut slots = vec![h, bin(value * (1. - 2e-11)), bin(value * (1. + 2e-11))];
                    slots.sort_unstable();
                    slots.dedup();
                    for i in slots {
                        let next = head[i];
                        head[i] = data.len() as u32;
                        data.push(Entry {
                            value,
                            name,
                            p,
                            q,
                            next,
                        });
                    }
                }
            }
        }
        Self { head, data }
    }

    fn probe(&self, v: f64, mut hit: impl FnMut(&str, i32, i32)) {
        if v.abs() < 1e-9 {
            return;
        }
        let mut i = self.head[bin(v)];
        while i != u32::MAX {
            let e = &self.data[i as usize];
            i = e.next;
            let shift = (v.abs() / e.value).log2().round() as i32;
            if !(-10..=13).contains(&shift) {
                continue;
            }
            let p = e.p << shift.max(0);
            let q = e.q << (-shift).max(0);
            if p <= 8192
                && q <= 1024
                && (e.value * 2f64.powi(shift) - v.abs()).abs() < v.abs() * 1e-11
            {
                hit(e.name, if v < 0. { -p } else { p }, q);
            }
        }
    }
}

fn factors(e: [i32; 4]) -> Vec<[f64; DIM]> {
    let mut k = 1.;
    let mut h = [[0.; 4]; 3];
    (1..=TERMS)
        .map(|n| {
            let x = n as f64;
            for (d, p) in [2., 3., 4., 6.].into_iter().zip(e) {
                let a = 1. - 1. / (d * x);
                let b = if d == 2. { 1. } else { 1. - (d - 1.) / (d * x) };
                k *= (a * b).powi(p);
            }
            let mut row = [0.; DIM];
            row[0] = k * x;
            for j in 0..=5 {
                row[j + 1] = k / x.powi(j as i32);
            }
            for (j, m) in [1, 2, 3, 6].into_iter().enumerate() {
                for z in (n - 1) * m + 1..=n * m {
                    for (r, hs) in h.iter_mut().enumerate() {
                        hs[j] += 1. / (z as f64).powi(r as i32 + 1);
                    }
                }
                for r in 0..3 {
                    row[7 + 4 * r + j] = k * h[r][j];
                }
            }
            for (j, (a, b)) in SHIFTS.iter().enumerate() {
                let t = 1. / (f64::from(*a) * x + f64::from(*b));
                row[19 + j] = k * t;
                row[31 + j] = k * t * t;
            }
            row
        })
        .collect()
}

#[derive(Clone, Copy)]
struct Form {
    s: usize,
    a: usize,
    b: usize,
    u: i32,
    v: i32,
}

fn grammar(bound: i32, shifted: bool) -> Vec<Form> {
    let mut out = Vec::new();
    for s in 0..=4 {
        let mut group = |ids: &[usize]| {
            for (i, &a) in ids.iter().enumerate() {
                for &b in &ids[i + 1..] {
                    for u in 1..=bound {
                        for v in -bound..=bound {
                            if v != 0 && gcd(u, v) == 1 {
                                out.push(Form { s, a, b, u, v });
                            }
                        }
                    }
                }
            }
        };
        if shifted {
            for offset in [19, 31] {
                let power = if offset == 19 { 1 } else { 2 };
                for (j, left) in SHIFTS.iter().enumerate() {
                    let shift = offset + j;
                    for a in [1, power + 1, 7 + (power - 1) * 4, 8 + (power - 1) * 4] {
                        group(&[a, shift]);
                    }
                    if power == 1 {
                        group(&[shift, shift + 12]);
                    }
                    for (k, right) in SHIFTS.iter().enumerate().skip(j + 1) {
                        if left.0 == right.0 {
                            group(&[shift, offset + k]);
                        }
                    }
                }
            }
            continue;
        }
        if s == 0 {
            group(&[0, 1]);
        }
        for r in 1..=3 {
            if s + r > 5 {
                continue;
            }
            let j = 7 + 4 * (r - 1);
            group(&[r + 1, j, j + 1, j + 2, j + 3]);
        }
    }
    for a in if shifted { 19..DIM } else { 0..19 } {
        for s in 0..=if a < 7 {
            0
        } else if a >= 19 {
            4
        } else {
            4 - (a - 7) / 4
        } {
            out.push(Form {
                s,
                a,
                b: a,
                u: 1,
                v: 0,
            });
        }
    }
    out
}

// Combine three atoms only at product/argument pairs retained by the independent check.
fn grow(bound: i32, table: &Table) -> io::Result<()> {
    let mut triples = Vec::new();
    for power in 1..=3 {
        let j = 7 + 4 * (power - 1);
        let mut indices = Vec::from([power + 1, j, j + 1, j + 2, j + 3]);
        if power < 3 {
            let start = 19 + 12 * (power - 1);
            indices.extend(start..start + 12);
        }
        for s in 0..=5 - power {
            for (i, &b) in indices.iter().enumerate().skip(1) {
                for &c in &indices[i + 1..] {
                    triples.push((s, power + 1, b, c));
                }
            }
        }
    }
    let mut weights = Vec::new();
    for u in 1..=bound {
        for v in -bound..=bound {
            for w in -bound..=bound {
                if v != 0 && w != 0 && gcd(gcd(u, v), w) == 1 {
                    weights.push((u, v, w));
                }
            }
        }
    }
    let mut seeds = 0;
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lines() {
        let line = line?;
        let values = line
            .split_whitespace()
            .map(str::parse::<i32>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| io::Error::other("bad seed"))?;
        let &[h, t, g, d, a, b] = values.as_slice() else {
            return Err(io::Error::other("need four exponents and a fraction"));
        };
        let e = [h, t, g, d];
        if e.iter().any(|x| x.unsigned_abs() > 9)
            || b <= 0
            || a == 0
            || i64::from(a).abs() * 4 > 3 * i64::from(b)
        {
            return Err(io::Error::other("seed out of range"));
        }
        seeds += 1;
        let sums = moments(&factors(e), a, b);
        for &(s, i, j, k) in &triples {
            for &(u, v, w) in &weights {
                let val = f64::from(u) * sums[s][i]
                    + f64::from(v) * sums[s][j]
                    + f64::from(w) * sums[s][k];
                let mut status = Ok(());
                table.probe(val, |name, p, q| {
                    if status.is_ok() {
                        status = writeln!(
                            out,
                            "[{e:?},{a},{b},{s},{i},{j},{u},{v},false,\"{name}\",{p},{q},{k},{w}]"
                        );
                    }
                });
                status?;
            }
        }
    }
    eprintln!(
        "seeds={seeds} triples={} weights={} expressions={}",
        triples.len(),
        weights.len(),
        seeds * triples.len() * weights.len()
    );
    out.flush()
}

fn moments(f: &[[f64; DIM]], a: i32, b: i32) -> [[f64; DIM]; 5] {
    let x = f64::from(a) / f64::from(b);
    let mut t = x;
    let mut sums = [[0.; DIM]; 5];
    for (i, row) in f.iter().enumerate() {
        let inv = 1. / (i + 1) as f64;
        let mut w = t;
        for z in &mut sums {
            for j in 0..DIM {
                z[j] += row[j] * w;
            }
            w *= inv;
        }
        t *= x;
        if t.abs() * row[0].abs() < 1e-23 && i > 12 {
            break;
        }
    }
    sums
}

fn scan(table: &Table, e: [i32; 4], xs: &[(i32, i32)], forms: &[Form]) -> String {
    use std::fmt::Write;
    let mut result = String::new();
    let f = factors(e);
    for &(a, b) in xs {
        let sums = moments(&f, a, b);
        for &Form {
            s,
            a: l,
            b: r,
            u,
            v,
        } in forms
        {
            let first = f64::from(u) * sums[s][l];
            let second = f64::from(v) * sums[s][r];
            let mut val = first + second;
            // Include n=0 only for polynomials with a constant term.
            let zero = s == 0 && ((l == 0 && r == 1) || (l == 1 && v == 0));
            if zero {
                val += f64::from(if l == 1 { u } else { v });
            }
            if val.abs() < 1e-4 * (first.abs() + second.abs()) {
                continue;
            }
            table.probe(val, |name, p, q| {
                let _ = writeln!(
                    result,
                    "[{e:?},{a},{b},{s},{l},{r},{u},{v},{zero},\"{name}\",{p},{q}]"
                );
            });
        }
    }
    result
}

fn main() -> io::Result<()> {
    let mut args = std::env::args()
        .skip(1)
        .map(|s| s.parse::<i32>().unwrap_or(0));
    let (budget, limit, bound, workers) = (
        args.next().unwrap_or(5),
        args.next().unwrap_or(24),
        args.next().unwrap_or(4),
        args.next().unwrap_or(12),
    );
    assert!(
        (1..=9).contains(&budget)
            && (2..=256).contains(&limit)
            && (1..=32).contains(&bound)
            && (1..=40).contains(&workers)
    );
    let mode = args.next().unwrap_or(0);
    assert!((0..=2).contains(&mode));
    if mode == 2 {
        return grow(bound, &Table::new());
    }
    let ks = kernels(budget);
    let xs = arguments(limit);
    let forms = grammar(bound, mode == 1);
    let table = Table::new();
    eprintln!(
        "kernels={} arguments={} forms={} expressions={} targets={}",
        ks.len(),
        xs.len(),
        forms.len(),
        ks.len() * xs.len() * forms.len(),
        targets().len()
    );
    let pos = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for _ in 0..workers {
            handles.push(scope.spawn(|| {
                let mut parts = vec![];
                loop {
                    let i = pos.fetch_add(1, Ordering::Relaxed);
                    if i >= ks.len() {
                        break;
                    }
                    parts.push((i, scan(&table, ks[i], &xs, &forms)));
                }
                parts
            }));
        }
        let mut results = vec![];
        for h in handles {
            results.extend(h.join().map_err(|_| io::Error::other("worker failed"))?);
        }
        results.sort_unstable_by_key(|p| p.0);
        let mut out = io::stdout().lock();
        for (_, part) in results {
            out.write_all(part.as_bytes())?;
        }
        out.flush()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn grammar_counts_and_uniqueness() {
        let ks = kernels(7);
        assert_eq!(ks.len(), 321);
        assert_eq!(ks.iter().collect::<HashSet<_>>().len(), ks.len());
        assert_eq!(arguments(80).len(), 3048);
        for (bound, shifted, size) in [(12, false, 22077), (14, true, 165220)] {
            let forms = grammar(bound, shifted);
            assert_eq!(forms.len(), size);
            assert_eq!(
                forms
                    .iter()
                    .map(|f| (f.s, f.a, f.b, f.u, f.v))
                    .collect::<HashSet<_>>()
                    .len(),
                size
            );
        }
    }

    #[test]
    fn kernel_and_atoms() {
        let f = factors([-1, 0, 0, 0]);
        for (i, k) in [2., 16. / 6., 64. / 20.].into_iter().enumerate() {
            assert!((f[i][1] - k).abs() < 1e-14);
        }
        assert!((f[1][7] - 4.).abs() < 1e-14);
        assert!((f[1][20] - 8. / 9.).abs() < 1e-14);
        assert!((f[1][32] - 8. / 27.).abs() < 1e-14);
    }

    #[test]
    fn screen_keeps_sign_and_index() {
        let table = Table::new();
        let mut found = false;
        table.probe(-PI * 4. / 3., |name, p, q| {
            found |= (name, p, q) == ("pi", -4, 3)
        });
        assert!(found);
        let rows = scan(&table, [0; 4], &[(1, 2)], &grammar(1, false));
        assert!(rows.contains("1,2,0,2,2,1,0,false,\"ln2\",1,1]"));
        let rows = scan(&table, [3, 0, 0, 0], &[(1, 4)], &grammar(6, false));
        assert!(rows.contains("1,4,0,0,1,6,1,true,\"invpi\",4,1]"));
    }
}
