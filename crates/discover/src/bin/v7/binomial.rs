//! A search over central binomial series. The output uses ordinary PCF indexing.
use super::*;

fn multiply(a: &[i64], b: &[i64]) -> Vec<i64> {
    let mut v = vec![0; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            v[i + j] += x * y;
        }
    }
    v
}
pub(super) fn run(name: &str) -> Vec<Hit> {
    let target = Target::new(name, 300);
    let mut rows = vec![];
    // Sum C(2n,n)^3 (p n + q) / (sign * 2^k)^n and search for j / C.
    for k in 7..=20 {
        for sign in [-1_i64, 1] {
            let nmax = 1 + 480 / (k - 6);
            let mut sum = I::zero();
            let mut moment = I::zero();
            let mut choose = I::from(1);
            for n in 0..=nmax {
                let term = choose.pow(3) << (k * (nmax - n)) as usize;
                let v = if n % 2 == 1 && sign < 0 { -term } else { term };
                sum += &v;
                moment += v * n;
                choose *= 4 * n + 2;
                choose /= n + 1;
            }
            let den = &target.scale << (k * nmax) as usize;
            let x = &target.value * &moment;
            let y = &target.value * &sum;
            for p in 1i64..=64 {
                for q in 1i64..=16 {
                    if gcd(p, q) != 1 {
                        continue;
                    }
                    let v = &x * p + &y * q;
                    let j = ((&v + (&den >> 1usize)) / &den)
                        .to_i64()
                        .unwrap_or_default();
                    if !(1..=64).contains(&j)
                        || !target.matches(
                            [0, j, 1, 0],
                            &(&moment * p + &sum * q),
                            &(I::from(1) << (k * nmax) as usize),
                            100,
                        )
                    {
                        continue;
                    }
                    let d = sign * (1i64 << (k - 3));
                    let u = multiply(&[8, 12, 6, 1], &[p, p + q]);
                    let v = multiply(&[d, 3 * d, 3 * d, d], &[p, q]);
                    let a = u.iter().zip(v).map(|(x, y)| x + y).collect();
                    let b = multiply(&u, &[-d * p, -d * (q - p), 0, 0, 0]);
                    let mut m = [0, (p + q) * j, -q, j];
                    let g = m.iter().fold(0, |g, &z| gcd(g, z));
                    for z in &mut m {
                        *z /= g
                    }
                    eprintln!(
                        "{}",
                        serde_json::json!({"k":k,"sign":sign,"p":p,"q":q,"j":j})
                    );
                    rows.push((name.to_owned(), a, b, m));
                }
            }
        }
    }
    rows.sort();
    rows
}
