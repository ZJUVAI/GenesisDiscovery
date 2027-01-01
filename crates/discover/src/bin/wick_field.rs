//! Find the prescribed support of a Pfaffian vector in small characteristic.
use std::{
    collections::BTreeMap,
    io::{self, BufRead},
};
struct Field {
    q: usize,
    plus: Vec<usize>,
    mul: Vec<usize>,
    minus: Vec<usize>,
}
impl Field {
    fn new(p: usize, q: usize) -> Self {
        let mut plus = vec![0; q * q];
        let mut mul = plus.clone();
        let mut minus = vec![0; q];
        for a in 0..q {
            for b in 0..q {
                let mut c = [0; 5];
                for i in 0..3 {
                    let x = a / p.pow(i) % p;
                    plus[a * q + b] += (x + b / p.pow(i) % p) % p * p.pow(i);
                    for j in 0..3 {
                        c[(i + j) as usize] += x * (b / p.pow(j) % p);
                    }
                }
                if q == 8 {
                    for i in (3..=4).rev() {
                        c[i - 2] += c[i];
                        c[i - 3] += c[i];
                        c[i] = 0;
                    }
                } else if q > p {
                    c[0] += c[2] * 2;
                    c[2] = 0;
                }
                mul[a * q + b] = c[0] % p + c[1] % p * p + c[2] % p * p * p;
                if plus[a * q + b] == 0 {
                    minus[a] = b;
                }
            }
        }
        Self {
            q,
            plus,
            mul,
            minus,
        }
    }
    fn pf(&self, m: usize, x: &[usize; 64]) -> usize {
        if m.count_ones() == 2 {
            return x[m];
        }
        let bit = 1 << m.trailing_zeros();
        let mut rest = m ^ bit;
        let mut neg = false;
        let mut sum = 0;
        while rest != 0 {
            let e = 1 << rest.trailing_zeros();
            rest ^= e;
            let a = x[bit | e];
            if a != 0 {
                let mut y = self.mul[a * self.q + self.pf(m ^ bit ^ e, x)];
                if neg {
                    y = self.minus[y];
                }
                sum = self.plus[sum * self.q + y];
            }
            neg = !neg;
        }
        sum
    }
    fn find(&self, high: &[usize]) -> Option<(usize, usize, Vec<usize>)> {
        let mut charts: Vec<_> = (0usize..64)
            .filter(|t| t.count_ones() % 2 == 0 && !high.contains(t))
            .collect();
        charts.sort_by_key(|t| high.iter().filter(|i| (*t ^ **i).count_ones() > 2).count());
        let mut seed = 2027u64;
        for t in charts.into_iter().take(4) {
            let mut x = [0; 64];
            let mut test: Vec<_> = (0usize..64)
                .filter(|m| matches!(m.count_ones(), 4 | 6))
                .collect();
            test.sort_by_key(|m| (!high.contains(&(m ^ t)), m.count_ones()));
            let pairs: Vec<_> = (0usize..64).filter(|i| i.count_ones() == 2).collect();
            let free: Vec<_> = pairs
                .iter()
                .copied()
                .filter(|i| !high.contains(&(i ^ t)))
                .collect();
            let raised: [bool; 64] = std::array::from_fn(|i| high.contains(&(i ^ t)));
            for _ in 0..20000 {
                for &i in &free {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                    x[i] = 1 + (seed >> 32) as usize % (self.q - 1);
                }
                if test.iter().all(|&i| (self.pf(i, &x) == 0) == raised[i]) {
                    return Some((self.q, t, pairs.iter().map(|&i| x[i]).collect()));
                }
            }
        }
        None
    }
}
fn main() -> discover::Result<()> {
    let mut cache = BTreeMap::new();
    for line in io::stdin().lock().lines() {
        let (p, high): (usize, Vec<usize>) = serde_json::from_str(&line?)?;
        if !(2..=97).contains(&p) || high.iter().any(|i| *i >= 64 || i.count_ones() % 2 != 0) {
            println!("null");
            continue;
        }
        let options = match p {
            2 => vec![8],
            3 => vec![9],
            5 => vec![5, 25],
            _ => vec![p],
        };
        let result = options.into_iter().find_map(|q| {
            cache
                .entry((p, q))
                .or_insert_with(|| Field::new(p, q))
                .find(&high)
        });
        println!("{}", serde_json::to_string(&result)?);
    }
    Ok(())
}
