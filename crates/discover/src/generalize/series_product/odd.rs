//! Extract a shared parameter from checked endpoint matches. Fit a power law.
use super::{P, Q, trace::step};
use crate::generalize::series::unique;
use num_traits::{One, Signed, Zero};
use verify::series_product::{
    odd::{Goal, Law, Proof},
    trace::{Decision, Goal as Pair},
};

type Input = (Pair, Decision);

fn real_root(x: Q) -> Option<Q> {
    if !x.is_positive() {
        return None;
    }
    let s = Q::new(x.numer().sqrt(), x.denom().sqrt());
    (s.pow(2) == x).then_some(s)
}

fn unwrap_pair((g, w): &Input) -> Option<([Q; 2], [u8; 2], Q)> {
    w.check(g)?;
    let Decision::Match([m, n]) = w else {
        return None;
    };
    if *m > 63 || *n > 63 || m.is_multiple_of(2) || n.is_multiple_of(2) {
        return None;
    }
    let (d, bases) = g;
    let norm_one = |[a, b]: &[Q; 2]| -> Option<[Q; 2]> {
        if !a.is_positive() || !b.is_positive() {
            return None;
        }
        let k = real_root(b * b * d - a * a)?;
        Some([a / &k, b / k])
    };
    let x = norm_one(&bases[0])?;
    let y = norm_one(&bases[1])?;
    // If X^m=Y^n, recover Z with X=Z^n and Y=Z^m.
    let (m, n) = (i32::from(*m), i32::from(*n));
    let (a, b) = (-m..=m).find_map(|a| ((1 - a * n) % m == 0).then_some((a, (1 - a * n) / m)))?;
    let mut z = [Q::one(), Q::zero()];
    for (v, k) in [(&x, a), (&y, b)] {
        let base = if k < 0 {
            [-&v[0], v[1].clone()]
        } else {
            v.clone()
        };
        for _ in 0..k.abs() {
            z = step(&z, &base, d);
        }
    }
    Some((
        [x[0].clone(), y[0].clone()],
        [m as u8, n as u8],
        z[0].clone(),
    ))
}

pub fn learn(inputs: &[Input]) -> Option<Law> {
    let mut first = Vec::new();
    let mut third = Vec::new();
    let mut recurrence = Vec::new();
    for input in inputs {
        let (_, _, x) = unwrap_pair(input)?;
        let d = Q::one() + x.pow(2);
        let z = [x.clone(), Q::one()];
        let square = step(&z, &z, &d);
        let mut t = z;
        let mut values = vec![];
        for _ in 0..4 {
            values.push(t[0].clone());
            t = step(&t, &square, &d);
        }
        first.push(vec![Q::one(), x.clone(), -&values[0]]);
        third.push(vec![Q::one(), x.clone(), x.pow(2), x.pow(3), -&values[1]]);
        for w in values.windows(3) {
            recurrence.push(vec![
                w[1].clone(),
                &w[1] * &x,
                &w[1] * x.pow(2),
                w[0].clone(),
                -&w[2],
            ]);
        }
    }
    let poly =
        |rows, n| -> Option<P> { Some(P::from_coeffs(unique(rows, n + 1, n)?[..n].to_vec())) };
    let c = unique(recurrence, 5, 4)?;
    let law = Law {
        first: poly(first, 2)?,
        third: poly(third, 4)?,
        multiplier: P::from_coeffs(c[..3].to_vec()),
        back: c[3].clone(),
    };
    law.check()?;
    Some(law)
}

fn build(law: &Law, root: Q, args: [Q; 2], powers: [u8; 2]) -> Option<(Goal, Proof)> {
    let mut target = Q::one();
    for i in 0..2 {
        if args[i] > Q::one() {
            let p = i32::from(powers[i]);
            target *= (&args[i] + &args[i]).pow(if i == 0 { -p } else { p });
        }
    }
    let g = Goal {
        args,
        powers,
        target,
    };
    let w = Proof {
        law: law.clone(),
        root,
    };
    w.check(&g)?;
    Some((g, w))
}

pub fn recover(input: &Input, law: &Law) -> Option<(Goal, Proof)> {
    let (args, powers, root) = unwrap_pair(input)?;
    build(law, root, args, powers)
}

pub fn generate(law: &Law, root: Q, [m, n]: [u8; 2]) -> Option<(Goal, Proof)> {
    law.check()?;
    let args = [law.value(&root, n)?, law.value(&root, m)?];
    build(law, root, args, [m, n])
}

/// Enumerate distinct inputs t with reduced denominator at most limit.
/// Write 2r = u/v in lowest terms. For odd j, 2P_j is a monic
/// integer polynomial in 2r with positive nonzero coefficients.
/// Thus its reduced denominator is v^j and numerator at least u^j.
/// At least one exponent is >= 3. Both heights must be <= 2*limit.
pub fn enumerate(law: &Law, limit: u32) -> Option<Vec<(Goal, Proof)>> {
    use num_integer::Integer;
    law.check()?;
    if !(2..=1_000_000).contains(&limit) {
        return None;
    }
    let bound = num_bigint::BigInt::from(limit);
    let twice = &bound + &bound;
    let cap = (1..).take_while(|i: &u32| i.pow(3) <= 2 * limit).last()?;
    let mut out = Vec::new();
    for u in 1..=cap {
        for v in 1..=cap {
            if u.gcd(&v) != 1 || (u * u + 4 * v * v).isqrt().pow(2) == u * u + 4 * v * v {
                continue;
            }
            let r = Q::new(u.into(), (2 * v).into());
            let mut prior = Vec::<(u8, Q)>::new();
            for j in (1u8..).step_by(2) {
                let x = law.value(&r, j)?;
                let t = &x + &x;
                if t.numer() > &twice || t.denom() > &twice {
                    break;
                }
                if x.is_one() || x.numer() > &bound || x.denom() > &bound {
                    continue;
                }
                for (k, y) in &prior {
                    if j.gcd(k) == 1 && !(&x * y).is_one() {
                        out.push(build(law, r.clone(), [y.clone(), x.clone()], [j, *k])?);
                    }
                }
                prior.push((j, x));
            }
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(a: i64) -> Q {
        Q::from_integer(a.into())
    }
    fn cubic(n: i64) -> Input {
        // (1+sqrt(1+n²))/n cubed, after removal of rational scales.
        let d = q(1 + n * n);
        let x = [q(1), q(1)];
        let y = step(&x, &step(&x, &x, &d), &d);
        ((d, [x, y]), Decision::Match([3, 1]))
    }
    #[test]
    fn inductive_replay() -> crate::Result<()> {
        let mut data: Vec<_> = (2..=6).map(cubic).collect();
        let law = learn(&data).ok_or("missing law")?;
        assert_eq!(enumerate(&law, 64).ok_or("missing enumeration")?.len(), 14);
        assert!(enumerate(&law, 1).is_none());
        for h in [2, 3, 5, 8, 17, 32, 63, 64, 128] {
            let mut list =
                verify::series_product::odd::Cover(enumerate(&law, h).ok_or("missing list")?);
            list.check(&h).ok_or("incomplete list")?;
            if let Some(last) = list.0.pop() {
                assert!(list.check(&h).is_none());
                list.0.extend([last.clone(), last]);
                assert!(list.check(&h).is_none());
            }
        }
        for input in &data {
            recover(input, &law).ok_or("missing training relation")?;
        }
        let (g, w) = generate(&law, q(1) / q(5), [11, 3]).ok_or("missing higher relation")?;
        assert!(w.check(&g).is_some());
        let mut bad = w.clone();
        bad.law.third = bad.law.third.add(&P::from_i64(&[0, 1]));
        assert!(bad.check(&g).is_none());
        let mut bad = g.clone();
        bad.target += q(1);
        assert!(w.check(&bad).is_none());
        bad = g.clone();
        bad.powers[0] = 10;
        assert!(w.check(&bad).is_none());
        assert!(generate(&law, q(1), [3, 1]).is_none());
        assert!(generate(&law, q(0), [3, 1]).is_none());
        assert!(generate(&law, q(1) / q(3), [3, 3]).is_none());
        data[0].1 = Decision::Match([1, 3]);
        assert!(learn(&data).is_none());
        Ok(())
    }
}
