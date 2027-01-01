//! Propose a bounded odd polynomial and interpolation nodes.
//! Only exact replay can accept the degree.
use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::f64::consts::FRAC_PI_2;
use verify::sandwich::Certificate;

fn chebyshev(d: usize) -> Vec<Z> {
    let mut a = vec![Z::one()];
    let mut b = vec![Z::zero(), Z::one()];
    for _ in 2..=d {
        let mut next = vec![Z::zero()];
        next.extend(b.iter().cloned());
        for x in &mut next {
            *x *= 2;
        }
        for (x, y) in next.iter_mut().zip(a) {
            *x -= y;
        }
        a = b;
        b = next;
    }
    if b[1].is_negative() {
        for x in &mut b {
            *x = -x.clone();
        }
    }
    b.into_iter().skip(1).step_by(2).collect()
}

// Locate the first positive stationary point of T_d, scaled by N.
fn scale(t: &[Z], n: u32, b: &Z) -> Z {
    if n == 2 {
        return b.clone();
    }
    let q = (b * n).pow(2);
    let mut lo = Z::zero();
    let mut hi = b.clone();
    while &hi - &lo > Z::one() {
        let mid: Z = (&hi + &lo) >> 1;
        let x = mid.pow(2);
        let mut v = Z::zero();
        let mut power = Z::one();
        for (i, a) in t.iter().enumerate().rev() {
            v = v * &x + a * (2 * i + 1) * &power;
            power *= &q;
        }
        if v.is_positive() {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

fn multiply(v: &mut Vec<Z>, a: Z, b: Z) {
    v.push(Z::zero());
    for i in (1..v.len()).rev() {
        v[i] = &a * &v[i] + &b * &v[i - 1];
    }
    v[0] *= a;
}

fn candidate(n: u32, d: usize, bits: usize, damp: usize) -> Certificate {
    let m = d / 2;
    let t = chebyshev(d);
    let b = Z::one() << bits;
    let c = scale(&t, n, &b);
    let nn = Z::from(n).pow(2);
    let theta = FRAC_PI_2 / d as f64;
    let grid = 100_000_000u64;
    // Push the other peaks inward. Put one zero between adjacent peaks.
    let mut h = vec![Z::one()];
    let mut hd = nn.pow(2) << damp;
    for _ in 0..2 {
        multiply(&mut h, -Z::one(), nn.clone());
    }
    for j in 2..m {
        let z = (2.0 * j as f64 * theta).sin() / (n as f64 * theta.sin());
        multiply(
            &mut h,
            Z::from((z * z * grid as f64).round() as u64),
            -Z::from(grid),
        );
        hd *= grid;
    }
    let mut odd = vec![];
    for (i, a) in t.iter().enumerate() {
        let k = 2 * i + 1;
        let mut v = (a * c.pow(k as u32)) >> (bits * (k - 1));
        if m >= 2 {
            v += (&h[i] * &b) / &hd;
        }
        odd.push(v);
    }
    // Correct the x and x^3 coefficients to impose p(1/N)=1 and p'(1/N)=0.
    let mut value = &b * Z::from(n).pow(d as u32);
    let mut slope = Z::zero();
    let mut power = Z::one();
    for (i, a) in odd.iter().enumerate().rev() {
        value -= a * &power;
        slope -= a * (2 * i + 1) * &power;
        power *= &nn;
    }
    let factor = Z::from(n).pow((d - 1) as u32) * 2u32;
    let mut denominator = b * &factor;
    for a in &mut odd {
        *a *= &factor;
    }
    odd[0] += &value * 3 - &slope;
    odd[1] += nn * (slope - value);
    let gcd = odd.iter().fold(denominator.clone(), |g, a| g.gcd(a));
    denominator /= &gcd;
    for a in &mut odd {
        *a /= &gcd;
    }
    let nodes = (0..m)
        .map(|i| {
            (((2 * i + 1) as f64 * FRAC_PI_2 / (d - 2) as f64).sin() * grid as f64).round() as u64
        })
        .collect();
    Certificate {
        denominator,
        odd,
        grid,
        nodes,
    }
}

pub fn search(n: u32) -> Option<(usize, Certificate)> {
    if n < 2 {
        return None;
    }
    let d = (3..=65)
        .step_by(2)
        .find(|&d| d as f64 * (1.0 / n as f64).asin() >= FRAC_PI_2 - 1e-12)?;
    for bits in [96, 192, 384] {
        let cert = candidate(n, d, bits, 12);
        if cert.check(n, d).is_some() {
            return Some((d, cert));
        }
    }
    None
}

#[test]
fn replay() -> Result<(), &'static str> {
    for (n, d) in [(2, 3), (3, 5), (4, 7), (7, 11), (12, 19)] {
        let (degree, mut cert) = search(n).ok_or("missing minimum degree witness")?;
        assert_eq!(degree, d);
        assert!(cert.check(n + 1, d).is_none());
        assert!(cert.check(n, d - 1).is_none());
        let original = cert.nodes[0];
        cert.nodes[0] = 0;
        assert!(cert.check(n, d).is_none());
        cert.nodes[0] = original;
        cert.odd[0] += 1;
        assert!(cert.check(n, d).is_none());
    }
    Ok(())
}
