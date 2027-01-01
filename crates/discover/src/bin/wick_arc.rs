//! Search for skew matrices whose principal Pfaffians have prescribed orders.
use std::io::{self, BufRead};
fn pf(m: usize, x: &[i64; 64]) -> i64 {
    if m == 0 {
        return 1;
    }
    let first = 1 << m.trailing_zeros();
    let mut sign = 1;
    let mut sum = 0;
    let mut rest = m ^ first;
    while rest != 0 {
        let bit = 1 << rest.trailing_zeros();
        rest ^= bit;
        sum += sign * x[first | bit] * pf(m ^ first ^ bit, x);
        sign = -sign;
    }
    sum
}
fn solve(high: Vec<usize>) -> Option<(usize, Vec<(i64, i64)>)> {
    if high.iter().any(|&i| i >= 64 || i.count_ones() % 2 != 0) {
        return None;
    }
    let even: Vec<_> = (0usize..64).filter(|i| i.count_ones() % 2 == 0).collect();
    let pairs: Vec<_> = even
        .iter()
        .copied()
        .filter(|i| i.count_ones() == 2)
        .collect();
    let mut charts: Vec<_> = even.iter().copied().filter(|i| !high.contains(i)).collect();
    charts.sort_by_key(|&t| high.iter().filter(|&&i| (i ^ t).count_ones() != 2).count());
    let mut seed = 123u64;
    for t in charts.into_iter().take(6) {
        let mut random = |n: i64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (1 + ((seed >> 32) % n as u64) as i64) * if seed >> 63 == 0 { 1 } else { -1 }
        };
        let mut order = even.clone();
        order.sort_by_key(|&i| (!high.contains(&(i ^ t)), i.count_ones()));
        let raised: [bool; 64] = std::array::from_fn(|i| high.contains(&(i ^ t)));
        let mut x = [0; 64];
        for attempt in 0..30000 {
            for &m in &pairs {
                x[m] = if raised[m] {
                    0
                } else {
                    random(2 + attempt % 4)
                }
            }
            if !order.iter().all(|&i| raised[i] == (pf(i, &x) == 0)) {
                continue;
            }
            for _ in 0..8 {
                let mut d = [0; 64];
                for &m in &pairs {
                    d[m] = random(17);
                }
                if high.iter().all(|&k| {
                    let i = k ^ t;
                    let mut sum = 0;
                    for &m in &pairs {
                        if i & m != m {
                            continue;
                        }
                        let saved = x[m];
                        x[m] += d[m];
                        sum += pf(i, &x);
                        x[m] = saved;
                    }
                    sum != 0
                }) {
                    return Some((t, pairs.iter().map(|&m| (x[m], d[m])).collect()));
                }
            }
        }
    }
    None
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
