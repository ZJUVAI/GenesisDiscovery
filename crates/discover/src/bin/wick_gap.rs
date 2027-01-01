//! Find binary weights that distinguish an ideal consequence from its generators.
use std::{
    collections::BTreeSet,
    io::{self, BufRead},
};
type Rule = Vec<(u32, u32)>;
fn generators() -> Vec<Rule> {
    let mut rows = BTreeSet::new();
    for a in (1u32..64).filter(|x| x.count_ones() % 2 == 1) {
        for b in (0..a).filter(|x| x.count_ones() % 2 == 1 && (x ^ a).count_ones() >= 4) {
            let mut row: Rule = (0..6)
                .map(|i| 1 << i)
                .filter(|m| m & (a ^ b) != 0)
                .map(|m| ((a ^ m).min(b ^ m), (a ^ m).max(b ^ m)))
                .collect();
            row.sort_unstable();
            rows.insert(row);
        }
    }
    rows.into_iter().collect()
}
fn passes(set: u64, rules: &[Rule]) -> bool {
    rules.iter().all(|r| {
        let mut best = 3;
        let mut count = 0;
        for &(a, b) in r {
            let v = ((set >> a) & 1) + ((set >> b) & 1);
            if v < best {
                best = v;
                count = 1;
            } else if v == best {
                count += 1;
            }
        }
        count >= 2
    })
}
fn add(row: &mut [i32; 32], a: u32, s: i32) {
    for i in 0..6 {
        let x = a ^ (1 << i);
        row[x.min(63 ^ x) as usize] += s * if i % 2 == 0 { 1 } else { -1 };
    }
}
fn solve(target: Option<Vec<u32>>) -> Option<(Vec<u32>, u32, u32, i32)> {
    let rules = generators();
    let target = if let Some(v) = target {
        if v.iter().any(|&a| a >= 64 || a.count_ones() % 2 != 0) {
            return None;
        }
        Some(v.iter().fold(0u64, |s, a| s | (1 << a)))
    } else {
        None
    };
    for a in (0u32..32).filter(|x| x.count_ones() % 2 == 1) {
        for b in (0..a).filter(|x| x.count_ones() % 2 == 1) {
            for s in [1, -1] {
                let mut row = [0; 32];
                add(&mut row, a, 1);
                add(&mut row, b, s);
                let support: Vec<_> = (0..32).filter(|&i| row[i] != 0).collect();
                for &low in &support {
                    let rest: Vec<_> = support.iter().copied().filter(|&x| x != low).collect();
                    for code in 0..1usize << rest.len() {
                        let mut set = 0u64;
                        for (i, &k) in rest.iter().enumerate() {
                            set |= 1 << if code >> i & 1 == 0 { k } else { 63 ^ k };
                        }
                        if target.is_some_and(|t| t != set) {
                            continue;
                        }
                        if passes(set, &rules) {
                            return Some((
                                (0..64).filter(|i| set >> i & 1 != 0).collect(),
                                a,
                                b,
                                s,
                            ));
                        }
                    }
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
