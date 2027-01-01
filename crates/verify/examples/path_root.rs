//! Check a polynomial root box, the inactive inequalities and the dual signs.
//! The implication from these checks to global optimality is in PLANAR.md.
#[path = "path_root/contract.rs"]
mod contract;
use expr::{Interval as I, Poly, PolyLimits};
use num_rational::BigRational as Q;
use serde::Deserialize;
use std::io::{self, BufRead};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    length: usize,
    active: Vec<usize>,
    center: Vec<i64>,
}

fn equations(active: &[usize]) -> Option<Vec<Poly>> {
    let lim = PolyLimits::default();
    let sq = |p: &Poly| p.pow(2, lim).ok();
    let var = |i: usize| Poly::var(i.to_string());
    let r = var(0);
    let mut old = (r.clone(), Poly::zero(), 0);
    let mut out = vec![];
    for (k, &j) in active.iter().enumerate() {
        let (x, y) = (var(2 * k + 1), var(2 * k + 2));
        let dx = x.sub(&old.0, lim).ok()?;
        let dy = y.sub(&old.1, lim).ok()?;
        let step = Poly::from_i64(2 * (j - old.2) as i64);
        out.push(
            sq(&dx)?
                .add(&sq(&dy)?, lim)
                .ok()?
                .sub(&sq(&step)?, lim)
                .ok()?,
        );
        let h = sq(&r)?.sub(&sq(&x)?, lim).ok()?.sub(&sq(&y)?, lim).ok()?;
        let d = if j % 2 == 0 {
            x.sub(&r, lim)
        } else {
            x.add(&r, lim)
        }
        .ok()?;
        let poles = sq(&d)?
            .add(&sq(&y)?, lim)
            .ok()?
            .scale(&Q::from_integer(2.into()));
        out.push(sq(&h)?.sub(&poles, lim).ok()?);
        old = (x, y, j);
    }
    out.push(old.0.sub(&Poly::one(), lim).ok()?);
    Some(out)
}
type Point = [I; 2];
fn int(n: usize) -> I {
    I::point(Q::from_integer(n.into()))
}
fn det(a: &Point, b: &Point) -> I {
    a[0].mul(&b[1]).sub(&b[0].mul(&a[1]))
}
fn norm(a: &Point) -> I {
    a[0].mul(&a[0]).add(&a[1].mul(&a[1]))
}
fn check(t: Input) -> Option<[String; 2]> {
    let l = t.length;
    let m = l / 2;
    if !(3..=21).contains(&l)
        || l.is_multiple_of(2)
        || t.active.last() != Some(&m)
        || t.active[0] == 0
        || t.active.windows(2).any(|w| w[0] >= w[1])
        || t.center.len() != 2 * t.active.len() + 1
    {
        return None;
    }
    let center: Vec<_> = t
        .center
        .iter()
        .map(|n| Q::new((*n).into(), 10_000_000_000_000_i64.into()))
        .collect();
    let z = contract::check(
        &equations(&t.active)?,
        &center,
        &Q::new(1.into(), 100_000_000_000_i64.into()),
    )?;
    let r = &z[0];
    if !r.is_strictly_pos() {
        return None;
    }
    let mut p = vec![[r.clone(), int(0)]];
    let mut prev = 0;
    for (k, &i) in t.active.iter().enumerate() {
        let v = [z[2 * k + 1].clone(), z[2 * k + 2].clone()];
        for j in prev + 1..=i {
            let q = I::point(Q::new((j - prev).into(), (i - prev).into()));
            p.push(std::array::from_fn(|h| {
                p[prev][h].mul(&int(1).sub(&q)).add(&v[h].mul(&q))
            }));
        }
        prev = i;
    }
    p.push([p[m][0].neg(), p[m][1].clone()]);
    for i in 1..=m {
        let v = &p[i];
        let pole = if i % 2 == 0 { r.clone() } else { r.neg() };
        let h = r.mul(r).sub(&norm(v));
        if !v[1].is_strictly_pos() || !h.is_strictly_pos() {
            return None;
        }
        let d = [pole.sub(&v[0]), v[1].neg()];
        if !t.active.contains(&i) {
            if !int(2).mul(&norm(&d)).sub(&h.mul(&h)).is_strictly_pos() {
                return None;
            }
            continue;
        }
        // Divide the stationarity equation by the incoming positive edge weight.
        let c = int(1).add(&h);
        let left = std::array::from_fn(|k| p[i - 1][k].sub(&v[k]));
        let right = std::array::from_fn(|k| v[k].sub(&p[i + 1][k]));
        let radial = [pole.sub(&c.mul(&v[0])), c.mul(&v[1]).neg()];
        let den = det(&right, &radial);
        let b = det(&left, &radial).div(&den).ok()?;
        let twice_g = det(&right, &left).div(&den).ok()?;
        if !b.is_strictly_pos()
            || !twice_g.is_strictly_pos()
            || !int(1).add(&b).sub(&twice_g.mul(&c)).is_strictly_pos()
        {
            return None;
        }
    }
    let weight = int(2).mul(&r.mul(r));
    Some([weight.lo().to_string(), weight.hi().to_string()])
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let out = if line.len() <= 4096 {
            serde_json::from_str(&line).ok().and_then(check)
        } else {
            None
        };
        println!("{}", serde_json::to_string(&out)?);
    }
    Ok(())
}
