//! Fit a shared denominator for a block contribution and the next term.
use super::{Q, q};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed};
use verify::{pcf::UniPoly as P, shifted_wz::periodic::Recurrence};

fn interpolate(mut column: Vec<Q>) -> Option<P> {
    let mut result = P::zero();
    let mut basis = P::one();
    for j in 0..column.len() {
        result = result.add(&basis.scale(&column[0]));
        if column.len() == 1 {
            break;
        }
        column = column.windows(2).map(|w| &w[1] - &w[0]).collect();
        basis = basis
            .mul(&P::from_i64(&[-(j as i64), 1]))
            .ok()?
            .scale(&q((j + 1) as i64).recip());
    }
    Some(result)
}

pub fn fit(rise: u8, shift: u8, points: &[[Q; 2]]) -> Option<Recurrence> {
    search(rise, shift, points, lower(points).unwrap_or(0))
}

pub fn search(rise: u8, shift: u8, points: &[[Q; 2]], first: usize) -> Option<Recurrence> {
    solve(rise, shift, points, first, false)
}

pub fn fast(rise: u8, shift: u8, points: &[[Q; 2]]) -> Option<Recurrence> {
    solve(rise, shift, points, lower(points).unwrap_or(0), true)
}

fn solve(
    rise: u8,
    shift: u8,
    points: &[[Q; 2]],
    first: usize,
    integer: bool,
) -> Option<Recurrence> {
    for d in first..=16 {
        let sample = points.get(..2 * d + 3)?;
        let Some(den) = (if integer {
            integral(sample, d)
        } else {
            rational(sample, d)
        }) else {
            continue;
        };
        let recover = |k: usize| {
            interpolate(
                (0..=d)
                    .map(|j| den.eval_i64(j as i64) * &sample[j][k])
                    .collect(),
            )
        };
        let (a, b) = (recover(0)?, recover(1)?);
        let scale = [&a, &b, &den]
            .into_iter()
            .flat_map(|p| &p.coeffs)
            .fold(BigInt::one(), |z, c| z.lcm(c.denom()));
        let scale = Q::from_integer(if den.eval_i64(0).is_negative() {
            -scale
        } else {
            scale
        });
        return Some(Recurrence {
            rise,
            shift,
            sum: a.scale(&scale),
            term: b.scale(&scale),
            denominator: den.scale(&scale),
        });
    }
    None
}

/// A degree-d denominator gives at least 17-d independent multiples at degree 16.
/// A rank over a finite field is a lower bound for rank over the rationals.
pub fn lower(points: &[[Q; 2]]) -> Option<usize> {
    use num_traits::ToPrimitive;
    const M: i64 = 1_000_003;
    let reduce = |x: &BigInt| (x % M).to_i64().map(|a| a.rem_euclid(M));
    let mut basis: Vec<Option<Vec<i64>>> = vec![None; 17];
    for k in 0..2 {
        let mut rows = vec![];
        for (i, pt) in points.get(..35)?.iter().enumerate() {
            let d = reduce(pt[k].denom())?;
            if d == 0 {
                return None;
            }
            let mut z = reduce(pt[k].numer())?
                * BigInt::from(d)
                    .modpow(&BigInt::from(M - 2), &BigInt::from(M))
                    .to_i64()?
                % M;
            let mut row = vec![];
            for _ in 0..17 {
                row.push(z);
                z = z * i as i64 % M;
            }
            rows.push(row);
        }
        for _ in 0..17 {
            rows = rows
                .windows(2)
                .map(|w| w[1].iter().zip(&w[0]).map(|(a, b)| (a - b) % M).collect())
                .collect();
        }
        for mut row in rows {
            for i in 0..17 {
                let a = row[i];
                if a == 0 {
                    continue;
                }
                if let Some(pivot) = &basis[i] {
                    for j in i..17 {
                        row[j] = (pivot[i] * row[j] - a * pivot[j]) % M;
                    }
                } else {
                    basis[i] = Some(row);
                    break;
                }
            }
        }
    }
    Some(basis.iter().flatten().count())
}

fn rational(sample: &[[Q; 2]], d: usize) -> Option<P> {
    let mut rows = vec![];
    for k in 0..2 {
        let mut mat: Vec<Vec<Q>> = sample
            .iter()
            .enumerate()
            .map(|(j, p)| (0..=d).map(|i| &p[k] * q(j as i64).pow(i as i32)).collect())
            .collect();
        for _ in 0..=d {
            mat = mat
                .windows(2)
                .map(|w| w[1].iter().zip(&w[0]).map(|(a, b)| a - b).collect())
                .collect();
        }
        rows.extend(mat);
    }
    let space = algebra::rational_nullspace_basis(rows, d + 1)?;
    let [v] = space.as_slice() else { return None };
    Some(P::from_coeffs(v.clone()))
}

/// Clear the input denominators before taking differences. Use fraction-free
/// elimination on the rectangular matrix and solve the last system over Q.
fn integral(sample: &[[Q; 2]], d: usize) -> Option<P> {
    use num_traits::Zero;
    let mut rows = vec![];
    for k in 0..2 {
        let lcm = sample
            .iter()
            .fold(BigInt::one(), |a, v| a.lcm(v[k].denom()));
        let mut mat: Vec<Vec<BigInt>> = sample
            .iter()
            .enumerate()
            .map(|(j, v)| {
                let mut c = (&lcm / v[k].denom()) * v[k].numer();
                (0..=d)
                    .map(|_| {
                        let a = c.clone();
                        c *= j;
                        a
                    })
                    .collect()
            })
            .collect();
        for _ in 0..=d {
            mat = mat
                .windows(2)
                .map(|w| w[1].iter().zip(&w[0]).map(|(a, b)| a - b).collect())
                .collect();
        }
        rows.extend(mat);
    }
    let mut pivots = vec![];
    let mut prev = BigInt::one();
    for i in 0..=d {
        let k = pivots.len();
        let Some(pos) = (k..rows.len()).find(|&r| !rows[r][i].is_zero()) else {
            continue;
        };
        if k == d {
            return None;
        }
        rows.swap(k, pos);
        let (head, tail) = rows.split_at_mut(k + 1);
        let pivot = &head[k];
        for row in tail {
            for j in i + 1..=d {
                let (val, rem) = (&row[j] * &pivot[i] - &row[i] * &pivot[j]).div_rem(&prev);
                if !rem.is_zero() {
                    return rational(sample, d);
                }
                row[j] = val;
            }
            row[i] = BigInt::zero();
        }
        prev = pivot[i].clone();
        pivots.push(i);
    }
    if pivots.len() != d {
        return None;
    }
    let mut v = vec![q(0); d + 1];
    v[(0..=d).find(|j| !pivots.contains(j))?] = q(1);
    for (row, &i) in rows.iter().zip(&pivots).rev() {
        let rhs: Q = (i + 1..=d).map(|j| &v[j] * &row[j]).sum();
        v[i] = -rhs / &row[i];
    }
    Some(P::from_coeffs(v))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn common_denominator_and_bad_prime() -> Result<(), &'static str> {
        // Two different linear poles require the product of the denominators.
        for p in [3, 1_000_003] {
            let samples: Vec<_> = (0..35)
                .map(|n| [q(1) / q(n + 1), q(1) / q(n + p)])
                .collect();
            assert_eq!(lower(&samples), if p == 3 { Some(2) } else { None });
            let a = fast(1, 1, &samples).ok_or("no integer fit")?;
            let b = fit(1, 1, &samples).ok_or("no rational fit")?;
            assert_eq!(a.denominator, P::from_i64(&[p, p + 1, 1]));
            assert_eq!(a.denominator, b.denominator);
            assert_eq!(a.sum, P::from_i64(&[p, 1]));
            assert_eq!(a.term, P::from_i64(&[1, 1]));
        }
        Ok(())
    }

    #[test]
    fn zero_and_constant_outputs() -> Result<(), &'static str> {
        let v = vec![[q(0), q(3)]; 35];
        assert_eq!(lower(&v), Some(0));
        let law = fast(1, 1, &v).ok_or("constant")?;
        assert!(law.sum.is_zero());
        assert_eq!(law.denominator, P::one());
        assert_eq!(law.term, P::from_i64(&[3]));
        Ok(())
    }
}
