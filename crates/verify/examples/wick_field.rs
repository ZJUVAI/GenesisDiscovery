//! Check reduction at all primes and replacement supports in small fields.
use std::{
    collections::BTreeSet,
    io::{self, BufRead},
};
type Poly = [i64; 7];
type Entry = (usize, usize, Vec<usize>);
type Arc = (usize, Vec<(i64, i64)>);
#[derive(serde::Deserialize)]
enum Case {
    Primes(Vec<usize>, Arc),
    Replace(Vec<usize>, usize, Entry),
}
fn pf(nodes: &[usize], k: &[Poly; 64]) -> Poly {
    let Some((&b, rest)) = nodes.split_last() else {
        return [1, 0, 0, 0, 0, 0, 0];
    };
    let mut out = [0; 7];
    for (pos, &a) in rest.iter().enumerate() {
        let mut next = rest.to_vec();
        next.remove(pos);
        let p = pf(&next, k);
        for i in 0..=2 {
            for j in 0..=4 {
                out[i + j] += if pos % 2 == 0 { 1 } else { -1 } * k[a | b][i] * p[j];
            }
        }
    }
    out
}
fn prime_factors(mut n: i64) -> BTreeSet<i64> {
    let mut factors = BTreeSet::new();
    let mut j = 2;
    while j * j <= n {
        while n % j == 0 {
            factors.insert(j);
            n /= j;
        }
        j += 1;
    }
    if n > 1 {
        factors.insert(n);
    }
    factors
}
fn check(case: Case) -> Option<BTreeSet<i64>> {
    let mut k = [[0; 7]; 64];
    let pairs: Vec<_> = (0usize..64).filter(|x| x.count_ones() == 2).collect();
    let (high, t, p, q) = match case {
        Case::Primes(v, (t, w)) => {
            if w.len() != 15 {
                return None;
            }
            for (&e, (a, _)) in pairs.iter().zip(w) {
                if a.unsigned_abs() > 1000 {
                    return None;
                }
                k[e][0] = a;
            }
            (v, t, 0, 0)
        }
        Case::Replace(v, p, (q, t, w)) => {
            if !(2..=97).contains(&p)
                || prime_factors(p as i64) != BTreeSet::from([p as i64])
                || w.len() != 15
            {
                return None;
            }
            if q != p && !matches!((p, q), (2, 8) | (3, 9) | (5, 25)) {
                return None;
            }
            if q != p
                && (0..p).any(|x| {
                    if p == 2 {
                        (x * x * x + x + 1) % p == 0
                    } else {
                        x * x % p == 2
                    }
                })
            {
                return None;
            }
            for (&e, a) in pairs.iter().zip(w) {
                if a >= q {
                    return None;
                }
                for (i, c) in k[e].iter_mut().take(3).enumerate() {
                    *c = (a / p.pow(i as u32) % p) as i64;
                }
            }
            (v, t, p as i64, q)
        }
    };
    if t >= 64
        || t.count_ones() % 2 != 0
        || high.iter().any(|&i| i >= 64 || i.count_ones() % 2 != 0)
    {
        return None;
    }
    let mut bad = BTreeSet::new();
    for m in (0usize..64).filter(|i| i.count_ones() % 2 == 0) {
        let nodes: Vec<_> = [1, 2, 4, 8, 16, 32]
            .into_iter()
            .filter(|&x| m & x != 0)
            .collect();
        let mut a = pf(&nodes, &k);
        if p != 0 {
            if q == 8 {
                for j in (3..=6).rev() {
                    a[j - 2] += a[j];
                    a[j - 3] += a[j];
                    a[j] = 0;
                }
            } else if q != p as usize {
                for j in (2..=6).rev() {
                    a[j - 2] += 2 * a[j];
                    a[j] = 0;
                }
            }
            for v in &mut a {
                *v %= p;
            }
        } else if a[0] != 0 {
            bad.extend(prime_factors(a[0].abs()));
        }
        if high.contains(&(t ^ m)) {
            if a != [0; 7]
                || !pairs
                    .iter()
                    .any(|&e| e & m == e && !high.contains(&(t ^ m ^ e)))
            {
                return None;
            }
        } else if a == [0; 7] {
            return None;
        }
    }
    Some(bad)
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&check(serde_json::from_str(&line?)?))?
        );
    }
    Ok(())
}
