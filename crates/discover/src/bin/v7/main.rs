//! Blind polynomial continued fraction search. Coefficients run from highest to lowest.
mod binomial;
mod gd;
mod opaque;
mod precision;
mod prefix;
mod strict;
mod window;
use num_bigint::BigInt as I;
use num_traits::{ToPrimitive, Zero};
use precision::Target;
use rayon::prelude::*;
use std::{io::Write, time::Instant};

type Mat = [i64; 4];
type Hit = (String, Vec<i64>, Vec<i64>, Mat);
const KEY: i64 = 10_000_000_000;
const NAMES: [&str; 6] = ["e", "pi", "ln2", "zeta2", "zeta3", "catalan"];
fn gcd(mut x: i64, mut y: i64) -> i64 {
    while y != 0 {
        (x, y) = (y, x % y)
    }
    x.abs()
}
fn poly(a: &[i64], n: i64) -> i64 {
    a.iter().fold(0, |x, t| x * n + t)
}
fn exact(a: &[i64], b: &[i64], terms: i64) -> (I, I) {
    let (mut p0, mut p, mut q0, mut q) = (I::from(1), I::from(poly(a, 0)), I::zero(), I::from(1));
    for n in 1..terms {
        let wide = |v: &[i64]| {
            v.iter()
                .fold(0i128, |s, t| s * i128::from(n) + i128::from(*t))
        };
        let (x, y) = (wide(a), wide(b));
        p0 *= y;
        q0 *= y;
        p0 += &p * x;
        q0 += &q * x;
        std::mem::swap(&mut p0, &mut p);
        std::mem::swap(&mut q0, &mut q);
    }
    (p, q)
}
fn domain(level: &str, name: &str) -> (Vec<Vec<i64>>, Vec<Vec<i64>>, i64) {
    let (aa, bb, l, quad) = match (level, name) {
        ("d1", "zeta3") => {
            return (
                (-50..=50)
                    .flat_map(|u| (-50..=50).map(move |v| vec![2 * u, 3 * u, u + 2 * v, v]))
                    .collect(),
                (-10..=-1).map(|w| vec![w, 0, 0, 0, 0, 0, 0]).collect(),
                20,
            );
        }
        ("d1", "pi") => (13, 11, 20, true),
        ("d1", "e") => (5, 5, 5, false),
        ("d0", _) => (2, 2, 2, false),
        ("d2", _) => (6, 6, 6, true),
        ("factor", _) => {
            let mut factors = std::collections::BTreeSet::new();
            for i in 0..=4 {
                for j in i..=4 {
                    for k in j..=4 {
                        for h in -3..=6 {
                            let mut p = vec![-2, -h];
                            for z in [i, j, k] {
                                p.push(0);
                                for r in (1..p.len()).rev() {
                                    p[r] += z * p[r - 1]
                                }
                            }
                            factors.insert(p);
                        }
                    }
                }
            }
            return (
                (1..=16)
                    .flat_map(|x| (1..=16).map(move |y| vec![3, x, y]))
                    .collect(),
                factors.into_iter().collect(),
                20,
            );
        }
        ("d3", _) => {
            return (
                (1..=12)
                    .flat_map(|x| {
                        (-4..=16).flat_map(move |y| (-2..=12).map(move |z| vec![x, y, z]))
                    })
                    .collect(),
                (-8..=8)
                    .flat_map(|x| (-8..=8).map(move |y| vec![x, y, 0, 0, 0]))
                    .collect(),
                20,
            );
        }
        ("slope", _) => {
            return (
                (14..=52)
                    .flat_map(|t| (0..=16).map(move |d| vec![t, d]))
                    .collect(),
                (-32..=32)
                    .flat_map(|c| (-24..=24).map(move |k| vec![c, k, 0]))
                    .collect(),
                20,
            );
        }
        ("sextic", _) => {
            return (
                (1..=40)
                    .flat_map(|u| (-12..=12).map(move |v| vec![2 * u, 3 * u, u + 2 * v, v]))
                    .collect(),
                (-32..=32)
                    .flat_map(|c| (-8..=8).map(move |d| vec![c, 0, d, 0, 0, 0, 0]))
                    .collect(),
                20,
            );
        }
        ("cubic", _) => {
            return (
                (1..=24)
                    .flat_map(|u| (-12..=12).map(move |v| vec![2 * u, 3 * u, u + 2 * v, v]))
                    .collect(),
                (-24..=24).map(|w| vec![w, 0, 0, 0, 0, 0, 0]).collect(),
                20,
            );
        }
        ("wide", _) => (12, 10, 20, true),
        _ => panic!("unsupported domain"),
    };
    let mut a = Vec::new();
    let mut b = Vec::new();
    for i in (if level == "d1" { 1 } else { -aa })..=aa {
        for j in -aa..=aa {
            a.push(vec![i, j])
        }
    }
    for i in -bb..=bb {
        for j in -bb..=bb {
            if quad {
                for k in -bb..=bb {
                    b.push(vec![i, j, k])
                }
            } else {
                b.push(vec![i, j])
            }
        }
    }
    // The pinned NumPy chunk iterator consumes an extra element before breaking.
    if level == "d1" && name == "pi" {
        b.remove(8113);
        b.remove(4056);
    }
    (a, b, l)
}

struct Entry {
    key: i64,
    m: [i8; 4],
    next: u32,
}
struct Lookup {
    head: Vec<u32>,
    entries: Vec<Entry>,
}
impl Lookup {
    fn slot(&self, key: i64) -> usize {
        ((key as u64).wrapping_mul(0x9e3779b97f4a7c15) >> (64 - self.head.len().trailing_zeros()))
            as usize
    }
    fn build(t: &Target, l: i64) -> Self {
        let size = (2 * l + 1).pow(4) as usize / 2;
        let mut table = Self {
            head: vec![0; size.next_power_of_two()],
            entries: Vec::with_capacity(size),
        };
        let unit = 10i128.pow(24);
        let x = (&t.value * unit / &t.scale).to_i128().unwrap_or_default();
        let mut pairs = Vec::new();
        for a in -l..=l {
            for b in -l..=l {
                let v = x * a as i128 + unit * b as i128;
                if v != 0 {
                    pairs.push((a, b, v, gcd(a, b)))
                }
            }
        }
        for &(a, b, v, g) in &pairs {
            if v < 0 {
                continue;
            }
            let num = v * KEY as i128;
            for &(c, d, w, h) in &pairs {
                if a * d == b * c || gcd(g, h) != 1 {
                    continue;
                }
                let mut key = (num / w) as i64;
                let rem = (num % w).abs();
                // Bound the effect of truncating the constant on both sides of a bucket.
                if rem.min(w.abs() - rem) <= (a.abs() * KEY + c.abs() * (key.abs() + 1)) as i128 * 2
                {
                    key = (((&t.value * a + &t.scale * b) * KEY) / (&t.value * c + &t.scale * d))
                        .to_i64()
                        .unwrap_or_default();
                }
                let ix = table.slot(key);
                table.entries.push(Entry {
                    key,
                    m: [a as i8, b as i8, c as i8, d as i8],
                    next: table.head[ix],
                });
                table.head[ix] = table.entries.len() as u32;
            }
        }
        table
    }
    fn visit(&self, key: i64, mut f: impl FnMut(Mat)) {
        if self.head.is_empty() {
            let start = self.entries.partition_point(|e| e.key < key);
            for entry in self.entries[start..].iter().take_while(|e| e.key == key) {
                f(entry.m.map(i64::from))
            }
            return;
        }
        let mut id = self.head[self.slot(key)];
        while id != 0 {
            let e = &self.entries[id as usize - 1];
            if key == e.key {
                f(e.m.map(i64::from))
            }
            id = e.next;
        }
    }
}

fn differences(p: &[i64]) -> [f64; 32] {
    let mut terms = [0i64; 7];
    let mut delta = [0i64; 7];
    for (i, x) in terms[..p.len()].iter_mut().enumerate() {
        *x = poly(p, i as i64)
    }
    for (j, d) in delta[..p.len()].iter_mut().enumerate() {
        *d = terms[0];
        for i in 0..p.len() - 1 - j {
            terms[i] = terms[i + 1] - terms[i]
        }
    }
    std::array::from_fn(|_| {
        let x = delta[0];
        for i in 0..p.len() - 1 {
            delta[i] += delta[i + 1]
        }
        x as f64
    })
}

fn keys<const LANES: usize>(a: &[f64; 32], b: &[[f64; 32]], out: &mut [i64]) {
    for (bs, ys) in b.chunks(LANES).zip(out.chunks_mut(LANES)) {
        let (mut pp, mut p, mut qq, mut q) = ([1.; LANES], [a[0]; LANES], [0.; LANES], [1.; LANES]);
        for (n, &x) in a.iter().enumerate().skip(1) {
            for (i, row) in bs.iter().enumerate() {
                pp[i] = p[i] * x + pp[i] * row[n];
                qq[i] = q[i] * x + qq[i] * row[n];
            }
            std::mem::swap(&mut pp, &mut p);
            std::mem::swap(&mut qq, &mut q);
        }
        for (i, y) in ys.iter_mut().enumerate() {
            *y = if q[i] == 0. {
                0
            } else {
                (p[i] * KEY as f64 / q[i]) as i64
            }
        }
    }
}
// 31 recurrence steps, two rounded operations per path per step.
// Absolute-coefficient recurrences majorize all paths, including cancellation.
// 1e-13 exceeds gamma(64) for the recurrence and the rounded majorant.
fn guarded_key(a: &[i64], b: &[i64], xs: &[f64; 32], ys: &[f64; 32]) -> i64 {
    let (mut pp, mut p, mut qq, mut q) = (1., xs[0], 0., 1.);
    let (mut up, mut u, mut vp, mut v) = (1., p.abs(), 0., 1.);
    for n in 1..32 {
        let (x, y) = (xs[n], ys[n]);
        (pp, p) = (p, x * p + y * pp);
        (qq, q) = (q, x * q + y * qq);
        (up, u) = (u, x.abs() * u + y.abs() * up);
        (vp, v) = (v, x.abs() * v + y.abs() * vp);
    }
    let k = p * KEY as f64 / q;
    let err = 1e-13 * (KEY as f64 * u + k.abs() * v) / q.abs();
    let m = k.trunc();
    if err < 0.25 && (k - m).abs() > err && (k - m).abs() < 1. - err {
        m as i64
    } else {
        exact_key(a, b)
    }
}
fn exact_key(a: &[i64], b: &[i64]) -> i64 {
    key_at(a, b, 32)
}
fn key_at(a: &[i64], b: &[i64], terms: i64) -> i64 {
    let (p, q) = exact(a, b, terms);
    if q.is_zero() {
        0
    } else {
        (p * KEY / q).to_i64().unwrap_or_default()
    }
}
fn axes(level: &str, name: &str, matched: bool) -> (Vec<Vec<i64>>, Vec<Vec<i64>>, i64) {
    let (aa, mut bb, l) = domain(level, name);
    if matched && name == "pi" {
        for j in [4056, 8113] {
            bb.insert(
                j,
                vec![
                    (j / 529) as i64 - 11,
                    (j / 23 % 23) as i64 - 11,
                    (j % 23) as i64 - 11,
                ],
            );
        }
    }
    (aa, bb, l)
}
fn search(level: &str, name: &str, brute: bool) -> Vec<Hit> {
    let start = Instant::now();
    let matched = level == "matched";
    let level = if matched { "d1" } else { level };
    let (mut aa, mut bb, l) = axes(level, name, matched);
    if let Ok(value) = std::env::var("V7_SHARD") {
        let (idx, count) = value
            .split_once('/')
            .and_then(|(a, b)| Some((a.parse::<usize>().ok()?, b.parse::<usize>().ok()?)))
            .unwrap_or((0, 0));
        assert!(idx < count && count <= aa.len(), "invalid shard");
        aa = aa.into_iter().skip(idx).step_by(count).collect();
    }
    let record = std::env::var_os("V7_RECORD_DOMAIN").is_some();
    if record {
        std::fs::write(
            "raw.json",
            serde_json::to_vec(&(&aa, &bb)).unwrap_or_else(|e| panic!("{e}")),
        )
        .unwrap_or_else(|e| panic!("{e}"));
    }
    let raw = aa.len() * bb.len();
    let keep = |v: &Vec<i64>| (1..32).all(|n| poly(v, n) != 0);
    if level == "d1" {
        aa.retain(keep)
    }
    bb.retain(keep);
    let enumerated = start.elapsed();
    let t = Target::new(name, if level == "d1" { 4000 } else { 550 });
    let mut table = if matched {
        strict::memory(&t, l)
    } else {
        Lookup::build(&t, l)
    };
    if std::env::var_os("V7_SORTED").is_some() {
        table.entries.sort_unstable_by_key(|e| e.key);
        table.head = Vec::new();
    }
    if brute {
        // No key filter. Independently enumerate every primitive transform.
        let mut transforms = Vec::new();
        for a in -l..=l {
            for b in -l..=l {
                for c in -l..=l {
                    for d in -l..=l {
                        if a * d != b * c
                            && gcd(gcd(a, b), gcd(c, d)) == 1
                            && (&t.value * a + &t.scale * b) > I::zero()
                        {
                            transforms.push([a, b, c, d]);
                        }
                    }
                }
            }
        }
        let mut matches = Vec::new();
        for a in &aa {
            for b in &bb {
                let (p, q) = exact(a, b, 1000);
                for &m in &transforms {
                    if t.matches(m, &p, &q, 100) {
                        matches.push((name.to_owned(), a.clone(), b.clone(), m))
                    }
                }
            }
        }
        matches.sort();
        eprintln!(
            "brute pairs={} hits={}",
            aa.len() * bb.len() * transforms.len(),
            matches.len()
        );
        return matches;
    }
    let build = start.elapsed();
    let scalar = std::env::var_os("V7_SCALAR").is_some();
    let full = std::env::var_os("V7_EXACT").is_some();
    let fast = std::env::var_os("V7_FAST").is_some();
    let use_delta = std::env::var_os("V7_DIFF").is_some();
    let lanes = std::env::var("V7_LANES").unwrap_or_default();
    let series = |c: &Vec<i64>| {
        if use_delta {
            differences(c)
        } else {
            std::array::from_fn(|n| poly(c, n as i64) as f64)
        }
    };
    let bseries: Vec<_> = bb.iter().map(series).collect();
    let blocks = if matched {
        strict::transpose(&bseries)
    } else {
        vec![]
    };
    let audit = std::env::var_os("V7_AUDIT").is_some();
    let no_cache = std::env::var_os("V7_NOCACHE").is_some();
    let use_sieve = matched && std::env::var_os("V7_NOSIEVE").is_none();
    if record {
        strict::record(&table, &aa, &bb, matched).unwrap_or_else(|e| panic!("{e}"));
    }
    if matched && audit {
        strict::audit(&table, &aa, &bb).unwrap_or_else(|e| panic!("{e}"));
    }
    let mut sieve = vec![0u64; if use_sieve { 1 << 16 } else { 0 }];
    if use_sieve {
        for e in &table.entries {
            let k = (e.key as u64).wrapping_mul(0x9e3779b97f4a7c15);
            sieve[(k >> 48) as usize] |= 1 << ((k >> 42) & 63);
        }
    }
    let eager = std::env::var_os("V7_EAGER").is_some();
    let profile = std::env::var_os("V7_PROFILE").is_some();
    use std::sync::atomic::{AtomicU64, Ordering};
    let recurrence = AtomicU64::new(0);
    let lookup = AtomicU64::new(0);
    let setup = start.elapsed();
    let cand: Vec<_> = aa
        .par_iter()
        .flat_map_iter(|a| {
            let timer = profile.then(Instant::now);
            let mut out = vec![];
            let mut first = vec![0; bb.len()];
            if level == "factor" {
                for (k, b) in first.iter_mut().zip(&bb) {
                    *k = key_at(a, b, 128)
                }
            } else if matched && !full && !scalar {
                let xs = series(a);
                if name == "zeta3" {
                    strict::scan::<1>(a, &bb, &xs, &bseries, &blocks, &mut first)
                } else {
                    strict::scan::<5>(a, &bb, &xs, &bseries, &blocks, &mut first)
                }
            } else if !matched && level == "d1" && name == "pi" && !full {
                let xs = series(a);
                if scalar {
                    for (v, k) in bseries.iter().zip(&mut first) {
                        let (mut pp, mut p, mut qq, mut q) = (1., xs[0], 0., 1.);
                        for n in 1..32 {
                            (pp, p) = (p, xs[n] * p + v[n] * pp);
                            (qq, q) = (q, xs[n] * q + v[n] * qq)
                        }
                        *k = if q == 0. {
                            0
                        } else {
                            (p * KEY as f64 / q) as i64
                        };
                    }
                } else {
                    match lanes.as_str() {
                        "8" => keys::<8>(&xs, &bseries, &mut first),
                        "32" => keys::<32>(&xs, &bseries, &mut first),
                        "128" => keys::<128>(&xs, &bseries, &mut first),
                        _ => keys::<64>(&xs, &bseries, &mut first),
                    }
                }
            } else if level == "d0" || full {
                for (k, b) in first.iter_mut().zip(&bb) {
                    *k = exact_key(a, b)
                }
            } else {
                let xs = series(a);
                for ((k, b), ys) in first.iter_mut().zip(&bb).zip(&bseries) {
                    *k = guarded_key(a, b, &xs, ys)
                }
            }
            if let Some(t0) = timer {
                recurrence.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
            }
            let timer = profile.then(Instant::now);
            for (&k, b) in first.iter().zip(&bb) {
                // Untiered control: advance every RHS to full precision before lookup.
                let deep = eager.then(|| exact(a, b, 1000));
                if matched {
                    let hash = (k.saturating_abs() as u64).wrapping_mul(0x9e3779b97f4a7c15);
                    if audit {
                        assert_eq!(k, exact_key(a, b), "incorrect bucket {a:?} {b:?}");
                    }
                    if use_sieve && sieve[(hash >> 48) as usize] & (1 << ((hash >> 42) & 63)) == 0 {
                        continue;
                    }
                    table.visit(k.saturating_abs(), |mut m| {
                        if k < 0 {
                            m[2] = -m[2];
                            m[3] = -m[3]
                        }
                        out.push((a, b, m, deep.clone()))
                    });
                } else {
                    table.visit(k, |m| out.push((a, b, m, deep.clone())));
                }
            }
            if let Some(t0) = timer {
                lookup.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
            }
            out
        })
        .collect();
    let scan = start.elapsed();
    if matched || profile {
        let mut sorted: Vec<_> = cand.iter().map(|(a, b, m, _)| (*a, *b, *m)).collect();
        sorted.sort();
        let mut f = std::io::BufWriter::new(
            std::fs::File::create_new("pairs.jsonl").unwrap_or_else(|e| panic!("{e}")),
        );
        for (a, b, m) in sorted {
            if serde_json::to_writer(&mut f, &(name, a, b, m)).is_err() || writeln!(f).is_err() {
                panic!("cannot write candidates")
            }
        }
        if f.flush().is_err() {
            panic!("cannot flush candidates")
        }
    }
    if std::env::var_os("V7_TRACE").is_some() {
        for (a, b, m, _) in &cand {
            eprintln!("candidate {}", serde_json::json!([a, b, m]));
        }
    }
    let paired = start.elapsed();
    let mut hits: Vec<_> = cand
        .par_iter()
        .filter_map(|&(a, b, m, ref deep)| {
            if level != "d1" && level != "d0" && fast {
                // Exploratory cascade only. A mismatch here is not a disproof.
                let (p, q) = exact(a, b, 128);
                if !t.matches(m, &p, &q, 15) {
                    return None;
                }
            }
            let (p, q) = deep.clone().unwrap_or_else(|| exact(a, b, 1000));
            let fresh;
            let target = if no_cache {
                fresh = Target::new(name, 4000);
                &fresh
            } else {
                &t
            };
            target
                .matches(m, &p, &q, 100)
                .then(|| (name.to_owned(), a.clone(), b.clone(), m))
        })
        .collect();
    let refined = start.elapsed();
    hits.sort();
    if profile {
        std::fs::write("profile.json",serde_json::to_vec(&serde_json::json!({
        "enum_ns":enumerated.as_nanos(),"table_ns":(build-enumerated).as_nanos(),"setup_ns":(setup-build).as_nanos(),
        "scan_ns":(scan-setup).as_nanos(),"recurrence_ns":recurrence.load(Ordering::Relaxed),"lookup_ns":lookup.load(Ordering::Relaxed),
        "pairs_write_ns":(paired-scan).as_nanos(),"refine_ns":(refined-paired).as_nanos(),
        "sort_ns":(start.elapsed()-refined).as_nanos(),"full_rhs":if eager {aa.len()*bb.len()}else{cand.len()},
        "entry_size":std::mem::size_of::<Entry>(),"sieve_bytes":sieve.capacity()*8,"lane_bytes":std::mem::size_of::<[f64;32]>(),
        "series_bytes":bseries.capacity()*std::mem::size_of::<[f64;32]>() + blocks.capacity()*blocks.first().map_or(0,std::mem::size_of_val)
        })).unwrap_or_else(|e| panic!("{e}"))).unwrap_or_else(|e| panic!("{e}"));
    }
    eprintln!(
        "{}",
        serde_json::json!({"name":name,"level":level,"fallback":strict::FALLBACK.load(std::sync::atomic::Ordering::Relaxed),"raw":raw,"tested":aa.len()*bb.len(),
        "lhs":table.entries.len()*if matched{2}else{1},"pairs":cand.len(),"hits":hits.len(),"build_us":build.as_micros(),"enumerate_us":enumerated.as_micros(),"entries_bytes":table.entries.capacity()*std::mem::size_of::<Entry>()+table.head.capacity()*std::mem::size_of::<u32>(),
        "scan_us":(scan-build).as_micros(),"refine_us":(start.elapsed()-scan).as_micros()})
    );
    hits
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().collect();
    let [_, level, name] = args.as_slice() else {
        return Err(
            "usage: v7 matched|resume|expanded|binomial|opaque|d0|brute|d1|d2|d3|cubic|sextic|slope|wide|factor|prefix|gd|plain TARGET"
                .into(),
        );
    };
    let permitted = match level.as_str() {
        "opaque" => name == "stdin",
        "gd" | "plain" => matches!(name.as_str(), "pi" | "e" | "zeta3" | "table1"),
        "binomial" | "d1" | "matched" | "resume" => matches!(name.as_str(), "pi" | "e" | "zeta3"),
        "expanded" | "d0" | "brute" | "d2" | "d3" | "cubic" | "sextic" | "slope" | "wide"
        | "factor" | "prefix" => NAMES.contains(&name.as_str()),
        _ => false,
    };
    if !permitted {
        return Err("unsupported search domain or target".into());
    }
    let workers = std::env::var("RAYON_NUM_THREADS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1usize)
        .clamp(1, 48);
    rayon::ThreadPoolBuilder::new()
        .num_threads(workers)
        .build_global()?;
    let hits = if matches!(level.as_str(), "expanded" | "resume") {
        window::run(name, level == "expanded")?
    } else if level == "binomial" {
        binomial::run(name)
    } else if level == "opaque" {
        opaque::run()?
    } else if level == "gd" || level == "plain" {
        gd::run(name, level == "gd")
    } else if level == "prefix" {
        prefix::run(name)
    } else if level == "brute" {
        search("d0", name, true)
    } else {
        search(level, name, false)
    };
    let write = Instant::now();
    let mut f = std::io::BufWriter::new(std::fs::File::create_new("hits.jsonl")?);
    for hit in hits {
        serde_json::to_writer(&mut f, &hit)?;
        writeln!(f)?
    }
    f.flush()?;
    if std::env::var_os("V7_PROFILE").is_some() {
        std::fs::write("write.ns", write.elapsed().as_nanos().to_string())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_rational::BigRational;
    use verify::{Pcf, UniPoly};

    fn mapped(a: &[i64], b: &[i64]) -> Pcf {
        let convert = |c: &[i64]| UniPoly::from_i64(&c.iter().rev().copied().collect::<Vec<_>>());
        Pcf {
            b0: BigRational::from_integer(poly(a, 0).into()),
            a1: None,
            b1: None,
            a: convert(b),
            b: convert(a),
        }
    }

    #[test]
    fn convention_and_reverse() {
        for name in ["e", "pi", "zeta3"] {
            let (a, b, _) = domain("d1", name);
            for (x, y) in [
                (0, 0),
                (a.len() / 3, b.len() / 3),
                (a.len() - 1, b.len() - 1),
            ] {
                let (a, b) = (&a[x], &b[y]);
                let pcf = mapped(a, b);
                for n in 1..=12 {
                    let (p, q) = exact(a, b, n + 1);
                    let (mut u, mut v) = (I::from(poly(a, n)), I::from(1));
                    for k in (1..=n).rev() {
                        (u, v) = (&u * poly(a, k - 1) + v * poly(b, k), u)
                    }
                    assert_eq!((&p, &q), (&u, &v));
                    if let Some((_, x)) = pcf.adjacent_convergents(n as usize) {
                        assert_eq!(x, BigRational::new(p, q));
                    }
                }
            }
        }
        let mut p = mapped(&[2, 1], &[1, 0, 0]);
        p.a1 = Some(BigRational::from_integer((-1).into()));
        p.b1 = Some(BigRational::from_integer(9.into()));
        assert_eq!(p.eval_a(1), BigRational::from_integer((-1).into()));
        assert_eq!(p.eval_b(1), BigRational::from_integer(9.into()));
        assert_eq!(p.eval_b(2), BigRational::from_integer(5.into()));
    }
    #[test]
    fn reject_wrong_log_label_and_poles() {
        let (p, q) = exact(&[2, 1], &[1, 0, 0], 1000);
        let log = Target::new("ln2", 550);
        assert!(!log.matches([0, 1, 1, 0], &p, &q, 100));
        assert!(Target::new("pi", 550).matches([0, 4, 1, 0], &p, &q, 500));
        let (p, q) = exact(&[6, 3], &[-1, 0, 0], 1000);
        assert!(log.matches([0, 2, 1, 0], &p, &q, 500));
        assert!(!log.matches([1, 1, 1, 1], &p, &q, 100));
        assert!(!log.matches([0, 2, 1, 0], &p, &I::zero(), 100));
        let (p, q) = exact(&[6, 3], &[1, 0, 0], 1000);
        assert!(!log.matches([0, 2, 1, 0], &p, &q, 100));
    }
    #[test]
    fn series_and_partial_blocks() {
        for name in ["e", "pi", "zeta3"] {
            let (aa, bb, _) = domain("d1", name);
            for p in aa.iter().chain(&bb).step_by(41) {
                assert_eq!(
                    differences(p),
                    std::array::from_fn(|n| poly(p, n as i64) as f64)
                )
            }
            let x = differences(&aa[0]);
            let rows: Vec<_> = bb.iter().take(143).map(|b| differences(b)).collect();
            let mut s = vec![0; rows.len()];
            let mut t = s.clone();
            keys::<8>(&x, &rows, &mut s);
            keys::<128>(&x, &rows, &mut t);
            assert_eq!(s, t);
        }
    }
    #[test]
    fn guarded_matches_integer() {
        for (domain_name, name) in [("d0", "e"), ("d1", "zeta3"), ("d2", "ln2")] {
            let (aa, bb, _) = domain(domain_name, name);
            let series = |p: &[i64]| std::array::from_fn(|n| poly(p, n as i64) as f64);
            for a in aa.iter().step_by(if domain_name == "d1" { 17 } else { 1 }) {
                for b in bb.iter().step_by(if domain_name == "d2" { 53 } else { 1 }) {
                    assert_eq!(guarded_key(a, b, &series(a), &series(b)), exact_key(a, b));
                }
            }
        }
    }
    #[test]
    fn high_degree_and_slow_cases() {
        let (p, q) = exact(&[10, 15, 9, 2], &[-16, 0, 0, 0, 0, 0, 0], 1000);
        assert!(Target::new("zeta3", 600).matches([0, 12, 7, 0], &p, &q, 500));
        let (p, q) = exact(&[2], &[4, -4, 1], 1000);
        // Brouncker has b0=1 and all later denominators 2.
        assert!(!Target::new("pi", 150).matches([0, 4, 1, 0], &(p - &q), &q, 100));
    }
}
