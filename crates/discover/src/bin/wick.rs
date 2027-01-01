//! Check the sign condition in each alternating relation on even subsets.
use serde::Serialize;
use std::io::{self, BufRead};
type Term = (usize, usize);
type Rule = Vec<Term>;
fn relations() -> Vec<Rule> {
    let mut rules = vec![];
    for a in 1usize..64 {
        if a.count_ones() % 2 == 0 {
            continue;
        }
        for b in a + 1..64 {
            let d = a ^ b;
            if d.count_ones() < 4 || d.count_ones() % 2 != 0 {
                continue;
            }
            rules.push(
                (0..6)
                    .map(|i| 1 << i)
                    .filter(|m| m & d != 0)
                    .map(|m| (a ^ m, b ^ m))
                    .collect(),
            );
        }
    }
    rules
}
fn conflict(v: &[i8; 64], r: &Rule) -> bool {
    let mut sign = 0;
    for (i, &(a, b)) in r.iter().enumerate() {
        let p = v[a] * v[b] * if i % 2 == 0 { 1 } else { -1 };
        if p == 0 {
            continue;
        }
        if p == -sign {
            return false;
        }
        sign = p;
    }
    sign != 0
}
#[derive(Default, Serialize)]
struct Counts {
    local: usize,
    short: usize,
    full: usize,
    strict: usize,
    none: usize,
    both: usize,
}
struct Scan {
    rules: Vec<Rule>,
    allowed: Vec<Vec<i8>>,
    counts: [Counts; 16],
}
impl Scan {
    fn extend(&mut self, v: &mut [i8; 64], i: usize) {
        if i < 6 {
            for t in 0..self.allowed.len() {
                let mut ok = true;
                for j in 0..6 {
                    if i == j {
                        continue;
                    }
                    let k = 63 ^ (1 << i) ^ (1 << j);
                    let x = self.allowed[t][j - usize::from(j > i)];
                    if j < i && v[k] != x {
                        ok = false;
                        break;
                    }
                    v[k] = x;
                }
                if ok {
                    self.extend(v, i + 1);
                }
            }
            return;
        }
        let zeros = (0usize..64)
            .filter(|k| k.count_ones() == 4 && v[*k] == 0)
            .count();
        let c = &mut self.counts[zeros];
        c.local += 1;
        let mut short = false;
        let mut pass = vec![];
        for s in [-1, 0, 1] {
            v[63] = s;
            if self.rules.iter().any(|r| r.len() == 4 && conflict(v, r)) {
                continue;
            }
            short = true;
            if !self.rules.iter().any(|r| r.len() == 6 && conflict(v, r)) {
                pass.push(s)
            }
        }
        c.short += usize::from(short);
        c.full += usize::from(!pass.is_empty());
        c.strict += usize::from(pass.iter().any(|&s| s != 0));
        c.none += usize::from(pass == [0]);
        c.both += usize::from(pass.len() == 3);
    }
}
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let allowed: Vec<Vec<i8>> = serde_json::from_str(&line?)?;
        if allowed.len() > 100
            || allowed
                .iter()
                .any(|v| v.len() != 5 || v.iter().any(|&s| !(-1..=1).contains(&s)))
        {
            println!("null");
            continue;
        }
        let mut scan = Scan {
            rules: relations(),
            allowed,
            counts: Default::default(),
        };
        scan.extend(&mut [1; 64], 0);
        println!("{}", serde_json::to_string(&scan.counts)?);
    }
    Ok(())
}
