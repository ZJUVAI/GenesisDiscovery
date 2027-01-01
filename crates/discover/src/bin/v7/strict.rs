//! Exact bucket semantics for the independent in-memory comparison.
use super::*;
pub(super) static FALLBACK: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

// A block of five steps has exactly representable integer entries in D1 e and pi.
// For zeta3 the block length is one. The absolute matrix product bounds the
// error in each path, including subtraction. A doubtful bucket uses integers.
const W: usize = 32;
pub(super) type Transposed = [[f64; W]; 32];
pub(super) fn transpose(ys: &[[f64; 32]]) -> Vec<Transposed> {
    ys.chunks(W)
        .map(|chunk| {
            let mut y = [[0.; W]; 32];
            for (i, row) in chunk.iter().enumerate() {
                for n in 1..32 {
                    y[n][i] = row[n]
                }
            }
            y
        })
        .collect()
}
pub(super) fn scan<const BLOCK: usize>(
    a: &[i64],
    bs: &[Vec<i64>],
    x: &[f64; 32],
    ys: &[[f64; 32]],
    blocks: &[Transposed],
    out: &mut [i64],
) {
    for (group, y) in blocks.iter().enumerate() {
        let mut pp = [x[0]; W];
        let mut p = [0.; W];
        let mut qq = [1.; W];
        let mut q = [x[1]; W];
        for i in 0..W {
            p[i] = x[1] * x[0] + y[1][i]
        }
        let (mut up, mut u, mut vp, mut v) =
            (pp.map(f64::abs), p.map(f64::abs), qq, q.map(f64::abs));
        for n in (2..32).step_by(BLOCK) {
            let mut h = [x[n]; W];
            let mut k = y[n];
            let mut h0 = [1.; W];
            let mut k0 = [0.; W];
            for r in 1..BLOCK {
                for i in 0..W {
                    (h0[i], h[i]) = (h[i], x[n + r] * h[i] + y[n + r][i] * h0[i]);
                    (k0[i], k[i]) = (k[i], x[n + r] * k[i] + y[n + r][i] * k0[i]);
                }
            }
            for i in 0..W {
                (pp[i], p[i]) = (h0[i] * p[i] + k0[i] * pp[i], h[i] * p[i] + k[i] * pp[i]);
                (qq[i], q[i]) = (h0[i] * q[i] + k0[i] * qq[i], h[i] * q[i] + k[i] * qq[i]);
                (up[i], u[i]) = (
                    h0[i].abs() * u[i] + k0[i].abs() * up[i],
                    h[i].abs() * u[i] + k[i].abs() * up[i],
                );
                (vp[i], v[i]) = (
                    h0[i].abs() * v[i] + k0[i].abs() * vp[i],
                    h[i].abs() * v[i] + k[i].abs() * vp[i],
                );
            }
        }
        for i in 0..W.min(ys.len() - group * W) {
            let j = group * W + i;
            let z = p[i] * KEY as f64 / q[i];
            let m = z.trunc();
            let err = if BLOCK == 5 { 2e-15 } else { 1e-14 };
            let gap = (z - m).abs();
            out[j] = if gap.min(1. - gap) * q[i].abs() > err * (KEY as f64 * u[i] + z.abs() * v[i])
                && z.abs() < 9e18
            {
                m as i64
            } else {
                FALLBACK.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if BLOCK == 5 {
                    block_key(x, &ys[j])
                } else {
                    large_key(x, &ys[j], a, &bs[j])
                }
            };
        }
    }
}

// Assemble an exact product of three short continuant matrices. A pi step
// has |a|<=416 and |b|<=10923. Each block has at most eleven steps.
fn block_key(a: &[f64; 32], b: &[f64; 32]) -> i64 {
    let block = |lo: usize, hi: usize| {
        let (mut x, mut y, mut z, mut w) = (1i128, 0i128, 0i128, 1i128);
        for j in lo..hi {
            let (u, v) = (a[j] as i64 as i128, b[j] as i64 as i128);
            (x, y, z, w) = (x * u + z * v, y * u + w * v, x, y);
        }
        [x, y, z, w]
    };
    let [a1, b1, c1, d1] = block(1, 12);
    let [a2, b2, c2, d2] = block(12, 22);
    let [a3, b3, _, _] = block(22, 32);
    let (p, q) = (a1 * (a[0] as i128) + b1, c1 * (a[0] as i128) + d1);
    let u = a3 as f64 * a2 as f64;
    let v = b3 as f64 * c2 as f64;
    let w = a3 as f64 * b2 as f64;
    let t = b3 as f64 * d2 as f64;
    let num = (u + v) * p as f64 + (w + t) * q as f64;
    let den = (u + v) * a1 as f64 + (w + t) * c1 as f64;
    let z = num * KEY as f64 / den;
    let distance = (z - z.round()).abs();
    let err = 2e-15
        * ((u.abs() + v.abs()) * (KEY as f64 * (p as f64).abs() + z.abs() * (a1 as f64).abs())
            + (w.abs() + t.abs()) * (KEY as f64 * (q as f64).abs() + z.abs() * (c1 as f64).abs()));
    if distance * den.abs() > err && z.abs() < 9e18 {
        return z as i64;
    }
    let m = I::from(a3) * a2 + I::from(b3) * c2;
    let n = I::from(a3) * b2 + I::from(b3) * d2;
    let den = &m * a1 + &n * c1;
    if den.is_zero() {
        0
    } else {
        ((m * p + n * q) * KEY / den).to_i64().unwrap_or_default()
    }
}

fn large_key(a: &[f64; 32], b: &[f64; 32], ca: &[i64], cb: &[i64]) -> i64 {
    let (mut pp, mut p, mut qq, mut q) = (1., a[0], 0., 1.);
    let (mut up, mut u, mut vp, mut v) = (1., p.abs(), 0., 1.);
    for lo in (1..32).step_by(5) {
        let (mut x, mut y, mut z, mut w) = (1i128, 0i128, 0i128, 1i128);
        for j in lo..(lo + 5).min(32) {
            let (h, k) = (a[j] as i64 as i128, b[j] as i64 as i128);
            (x, y, z, w) = (x * h + z * k, y * h + w * k, x, y);
        }
        let [x, y, z, w] = [x, y, z, w].map(|n| n as f64);
        (p, pp) = (x * p + y * pp, z * p + w * pp);
        (q, qq) = (x * q + y * qq, z * q + w * qq);
        (u, up) = (x.abs() * u + y.abs() * up, z.abs() * u + w.abs() * up);
        (v, vp) = (x.abs() * v + y.abs() * vp, z.abs() * v + w.abs() * vp);
    }
    let k = p * KEY as f64 / q;
    if (k - k.round()).abs() * q.abs() > 4e-15 * (KEY as f64 * u + k.abs() * v) && k.abs() < 9e18 {
        k as i64
    } else {
        exact_key(ca, cb)
    }
}

// Positive denominator pairs cover both signs. Mirror the bottom row at lookup.
pub(super) fn memory(t: &Target, l: i64) -> Lookup {
    let size = (2 * l + 1).pow(4) as usize / 4;
    let mut table = Lookup {
        head: vec![0; size.next_power_of_two()],
        entries: Vec::with_capacity(size),
    };
    let mut forbidden = Vec::new();
    let mut filter = [false; 65536];
    for i in 1..=l {
        for j in 1..=l {
            for k in -1..=1 {
                let v = i * KEY / j + k;
                filter[v as u16 as usize] = true;
                forbidden.push(v);
            }
        }
    }
    forbidden.sort_unstable();
    let unit = 10i128.pow(24);
    let x = (&t.value * unit / &t.scale).to_i128().unwrap_or_default();
    let mut pairs = Vec::new();
    for a in -l..=l {
        for b in -l..=l {
            let v = x * a as i128 + unit * b as i128;
            if v > 0 {
                pairs.push((a, b, v, gcd(a, b)))
            }
        }
    }
    for &(a, b, v, g) in &pairs {
        let num = v * KEY as i128;
        for &(c, d, w, h) in &pairs {
            if a * d == b * c || gcd(g, h) != 1 {
                continue;
            }
            let mut key = (num as f64 / w as f64) as i64;
            let mut rem = num - key as i128 * w;
            if rem < 0 || rem >= w {
                key = (num / w) as i64;
                rem = num - key as i128 * w;
            }
            if rem.min(w - rem) <= (a.abs() * KEY + c.abs() * (key + 1)) as i128 * 2 {
                key = (((&t.value * a + &t.scale * b) * KEY) / (&t.value * c + &t.scale * d))
                    .to_i64()
                    .unwrap_or_default();
            }
            if filter[key as u16 as usize] && forbidden.binary_search(&key).is_ok() {
                continue;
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

// Capture the live table before scanning. The independent auditor sorts the records.
pub(super) fn record(
    table: &Lookup,
    aa: &[Vec<i64>],
    bb: &[Vec<i64>],
    mirror: bool,
) -> std::io::Result<()> {
    let mut f = std::io::BufWriter::with_capacity(65536, std::fs::File::create_new("live.bin")?);
    for e in &table.entries {
        let [a, b, c, d] = e.m;
        f.write_all(&e.key.to_le_bytes())?;
        f.write_all(&e.m.map(|v| v as u8))?;
        if mirror {
            f.write_all(&(-e.key).to_le_bytes())?;
            f.write_all(&[a, b, -c, -d].map(|v| v as u8))?;
        }
    }
    f.flush()?;
    std::fs::write("domain.json", serde_json::to_vec(&(aa, bb))?)
}

pub(super) fn audit(table: &Lookup, aa: &[Vec<i64>], bb: &[Vec<i64>]) -> std::io::Result<()> {
    let mut entries = Vec::with_capacity(2 * table.entries.len());
    for e in &table.entries {
        let [a, b, c, d] = e.m;
        entries.push((e.key, [a, b, c, d]));
        entries.push((-e.key, [a, b, -c, -d]));
    }
    entries.sort_unstable();
    let mut f = std::io::BufWriter::new(std::fs::File::create_new("table.bin")?);
    for (key, m) in entries {
        f.write_all(&key.to_le_bytes())?;
        f.write_all(&m.map(|v| v as u8))?;
    }
    f.flush()?;
    std::fs::write("domain.json", serde_json::to_vec(&(aa, bb))?)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fixed_domain_integer_limits() {
        // Max absolute continuant entries for either input column. Allow
        // one extra step for the initial value in the first 11-step block.
        for (a, b, length, bits) in [
            (416i128, 10923i128, 5, 53),
            (416, 10923, 12, 127),
            (3_128_000, 8_875_036_810, 5, 127),
        ] {
            let (mut x, mut y, mut u, mut v) = (1i128, 0i128, 0i128, 1i128);
            for _ in 0..length {
                (x, y, u, v) = (
                    a.checked_mul(x)
                        .unwrap_or_else(|| panic!("block overflow"))
                        .checked_add(b.checked_mul(y).unwrap_or_else(|| panic!("block overflow")))
                        .unwrap_or_else(|| panic!("block overflow")),
                    x,
                    a.checked_mul(u)
                        .unwrap_or_else(|| panic!("block overflow"))
                        .checked_add(b.checked_mul(v).unwrap_or_else(|| panic!("block overflow")))
                        .unwrap_or_else(|| panic!("block overflow")),
                    u,
                );
                assert!([x, y, u, v].iter().all(|z| 128 - z.leading_zeros() <= bits));
            }
        }
        // Beyond machine range, the exact path uses unbounded integers.
        let (p, q) = exact(&[34, 51, 27, 5], &[-1, 0, 0, 0, 0, 0, 0], 1000);
        assert!(p.bits() > 128 && q.bits() > 128);
        assert_eq!(key_at(&[1, 0], &[1, 0], 2), 10_000_000_000);
        assert_eq!(key_at(&[1, -1], &[1, 0], 2), 0);
    }

    #[test]
    fn guarded_blocks_agree_with_exact_buckets() {
        for name in ["e", "pi", "zeta3"] {
            let (aa, bb, _) = domain("d1", name);
            let selected: Vec<_> = bb.into_iter().step_by(17).take(69).collect();
            let series = |a: &Vec<i64>| std::array::from_fn(|i| poly(a, i as i64) as f64);
            let ys: Vec<_> = selected.iter().map(series).collect();
            let blocks = transpose(&ys);
            for a in aa.iter().step_by((aa.len() / 15).max(1)) {
                let mut keys = vec![0; selected.len()];
                if name == "zeta3" {
                    scan::<1>(a, &selected, &series(a), &ys, &blocks, &mut keys)
                } else {
                    scan::<5>(a, &selected, &series(a), &ys, &blocks, &mut keys)
                }
                for (b, key) in selected.iter().zip(keys) {
                    assert_eq!(key, exact_key(a, b))
                }
            }
        }
    }
}
