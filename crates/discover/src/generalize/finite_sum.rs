//! Guess from exact sums. Recover a boundary from partial sums and differences.
use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use verify::finite_sum::{Goal, Law, Proof};

fn samples(g: Goal, count: usize) -> Vec<Z> {
    (0..count)
        .map(|n| {
            let mut term = Z::one();
            let mut total = term.clone();
            for k in 0..n {
                term = term
                    * g.z
                    * Z::from(n - k).pow(g.a)
                    * Z::from(n + k + 1).pow(g.b)
                    * Z::from(4 * k + 2).pow(g.c)
                    / Z::from(k + 1).pow(g.a + g.b + g.c);
                total += &term;
            }
            total
        })
        .collect()
}

fn newton(x: usize, len: usize) -> Vec<Z> {
    let mut v = vec![Z::one()];
    for i in 1..len {
        v.push(&v[i - 1] * (x + 1).saturating_sub(i) / i);
    }
    v
}

// A nonsingular reduction proves full rank over the rationals.
// An inconclusive reduction always goes to the exact solver.
fn full_rank(rows: &[Vec<Z>], cols: usize) -> bool {
    use num_traits::ToPrimitive;
    const P: i64 = 1_000_003;
    let mut basis: Vec<Option<Vec<i64>>> = vec![None; cols];
    let mut rank = 0;
    for row in rows {
        let Some(mut v) = row
            .iter()
            .map(|x| (x % P).to_i64())
            .collect::<Option<Vec<_>>>()
        else {
            return false;
        };
        for i in 0..cols {
            let a = v[i];
            if a == 0 {
                continue;
            }
            if let Some(w) = &basis[i] {
                for j in i + 1..cols {
                    v[j] = (w[i] * v[j] - a * w[j]) % P;
                }
            } else {
                basis[i] = Some(v);
                rank += 1;
                break;
            }
        }
        if rank == cols {
            return true;
        }
    }
    false
}

// Fix the first coordinate to one. Uniqueness requires independent
// remaining columns. Eliminate those columns without rational pivots.
fn unique(mut rows: Vec<Vec<Z>>, cols: usize) -> Option<Vec<Q>> {
    if full_rank(&rows, cols) {
        return None;
    }
    let mut previous = Z::one();
    for j in 1..cols {
        let pivot = (j - 1..rows.len()).find(|&i| !rows[i][j].is_zero())?;
        rows.swap(j - 1, pivot);
        let (top, below) = rows.split_at_mut(j);
        let p = top.last()?;
        for row in below {
            for k in (j + 1..cols).chain(std::iter::once(0)) {
                let (value, remainder) = (&row[k] * &p[j] - &row[j] * &p[k]).div_rem(&previous);
                if !remainder.is_zero() {
                    return None;
                }
                row[k] = value;
            }
        }
        previous = p[j].clone();
    }
    if rows[cols - 1..].iter().any(|v| !v[0].is_zero()) {
        return None;
    }
    let mut sol = vec![Q::one(); cols];
    for j in (1..cols).rev() {
        let row = &rows[j - 1];
        let mut rhs = Q::from_integer(-&row[0]);
        for k in j + 1..cols {
            rhs -= &sol[k] * &row[k];
        }
        sol[j] = rhs / &row[j];
    }
    Some(sol)
}

fn fit(seq: &[Z], r: usize, d: usize) -> Option<Law> {
    let cols = (r + 1) * (d + 1);
    let matrix = (r..r + cols + 2)
        .map(|n| {
            let basis = newton(n - r, d + 1);
            (0..=r)
                .flat_map(|s| basis.iter().map(move |x| x * &seq[n - s]))
                .collect()
        })
        .collect();
    let row = unique(matrix, cols)?;
    let mut den = row.iter().fold(Z::one(), |a, v| a.lcm(v.denom()));
    if row[0].is_negative() {
        den = -den;
    }
    let coefficients: Vec<Vec<Z>> = row
        .chunks(d + 1)
        .map(|v| v.iter().map(|x| (x * &den).to_integer()).collect())
        .collect();
    if coefficients[0].iter().any(Signed::is_negative) || coefficients[r].iter().all(Zero::is_zero)
    {
        return None;
    }
    Some(Law {
        coefficients,
        initial: seq[..r].to_vec(),
    })
}

fn differences(mut v: Vec<Q>) -> Vec<Q> {
    for j in 1..v.len() {
        for i in (j..v.len()).rev() {
            v[i] = &v[i] - &v[i - 1];
        }
    }
    v
}

fn boundary(g: Goal, law: &mut Law) -> Option<Proof> {
    let r = law.initial.len();
    let d = law.coefficients[0].len() - 1;
    let power = g.a + g.b + g.c;
    let width = (g.a as usize * r + 1).saturating_sub(power as usize) + 1;
    // The top two powers of k can both cancel. At equal exponents
    // the second cancellation occurs at degree b(r-1).
    let width = if g.a == g.b && g.c == 0 && g.z == (-1i32).pow(g.a) {
        width.max(g.b as usize * (r - 1) + 1)
    } else {
        width
    };
    let height = g.a as usize * r + d + 2;
    let offset = width.saturating_sub(r);
    let mut columns = vec![vec![]; width];
    for t in offset..offset + height {
        let n = t + r;
        let basis = newton(t, d + 1);
        let c: Vec<Z> = law
            .coefficients
            .iter()
            .map(|row| row.iter().zip(&basis).map(|(a, b)| a * b).sum())
            .collect();
        let mut row = vec![];
        let mut prev = Q::zero();
        for k in 0..width {
            let mut v = Z::zero();
            for (s, f) in c.iter().enumerate() {
                let mut u = f.clone();
                for j in 0..r {
                    if j < s {
                        u *= (Z::from(n - k) - j).pow(g.a);
                    } else {
                        u *= Z::from(n - j).pow(g.a - g.b) * Z::from(n + k - j).pow(g.b);
                    }
                }
                v += u;
            }
            let ratio = Z::from(g.z)
                * Z::from(n - k).pow(g.a)
                * Z::from(n + k + 1 - r).pow(g.b)
                * Z::from(4 * k + 2).pow(g.c);
            prev = (prev * Z::from(k).pow(power) + Q::from_integer(v)) / ratio;
            row.push(prev.clone());
        }
        for (column, x) in columns.iter_mut().zip(differences(row)) {
            column.push(x);
        }
    }
    let mut coefficients = vec![];
    for col in columns {
        let mut v = differences(col);
        for _ in 0..offset {
            for i in (0..v.len() - 1).rev() {
                v[i] = &v[i] - &v[i + 1];
            }
        }
        while v.len() > 1 && v.last()?.is_zero() {
            v.pop();
        }
        coefficients.push(v);
    }
    let den = coefficients
        .iter()
        .flatten()
        .fold(Z::one(), |a, v| a.lcm(v.denom()));
    for x in law.coefficients.iter_mut().flatten() {
        *x *= &den;
    }
    let boundary = coefficients
        .into_iter()
        .map(|row| row.into_iter().map(|x| (x * &den).to_integer()).collect())
        .collect();
    Some(Proof { boundary })
}

pub fn search(g: Goal, max_order: usize, max_degree: usize) -> Option<(Law, Proof)> {
    if !g.valid() || max_order > 4 || max_degree > 8 {
        return None;
    }
    let seq = samples(g, max_order + (max_order + 1) * (max_degree + 1) + 2);
    for r in 1..=max_order {
        for d in 0..=max_degree {
            let Some(mut law) = fit(&seq, r, d) else {
                continue;
            };
            for _ in 0..=2 {
                let mut candidate = law.clone();
                if let Some(proof) = boundary(g, &mut candidate)
                    && g.check(&candidate, &proof).is_some()
                {
                    return Some((candidate, proof));
                }
                // Multiplication by n preserves the recurrence on n >= r.
                for row in &mut law.coefficients {
                    row.push(Z::zero());
                    for j in (1..row.len()).rev() {
                        row[j] = &row[j] * (r + j) + &row[j - 1] * j;
                    }
                    row[0] *= r;
                }
            }
        }
    }
    None
}

/// Infer a common polynomial identity from independently proved instances.
pub fn lift([a, b, c]: [u32; 3], limit: usize) -> Option<verify::finite_sum::Family> {
    use verify::finite_sum::Family;
    let mut samples = Vec::new();
    for z in 2..2 + limit.min(12) as i32 {
        let pair = search(Goal { a, b, c, z }, 3, 4)?;
        samples.push(pair);
        if samples.len() < 2 {
            continue;
        }
        let scale = samples
            .iter()
            .fold(Z::one(), |v, (l, _)| v.lcm(&l.coefficients[0][0]));
        let width = samples
            .iter()
            .flat_map(|(_, p)| p.boundary.iter())
            .map(Vec::len)
            .max()?;
        let mut nodes = samples.clone();
        for (l, p) in &mut nodes {
            let factor = &scale / &l.coefficients[0][0];
            for row in &mut p.boundary {
                row.resize(width, Z::zero());
            }
            for x in l.coefficients.iter_mut().chain(&mut p.boundary).flatten() {
                *x *= &factor;
            }
        }
        let family = Family { nodes };
        if family.check([a, b, c]).is_some() {
            return Some(family);
        }
    }
    None
}

use verify::finite_sum::transform::{Map, Source};
fn small_terms([a, b, c]: [u32; 3], n: usize, x: i128, y: i128) -> i128 {
    let binom =
        |u: usize, v: usize| (0..v).fold(1i128, |t, i| t * (u - i) as i128 / (i + 1) as i128);
    (0..=n)
        .map(|k| {
            binom(n, k).pow(a)
                * binom(n + k, k).pow(b)
                * binom(2 * k, k).pow(c)
                * x.pow(k as u32)
                * y.pow((n - k) as u32)
        })
        .sum()
}

pub fn transforms(left: &Source, right: &Source) -> Vec<Map> {
    if left.1.check(left.0).is_none() || right.1.check(right.0).is_none() {
        return vec![];
    }
    let first = |[_, b, c]: [u32; 3]| 1i32 << (b + c);
    let mut out = vec![];
    for scale in 1..=4 {
        for c in -6..=6 {
            for d in -6..=6 {
                let u = scale * first(left.0) - c;
                let v = scale - d;
                let factor = first(right.0);
                if u % factor != 0 || v % factor != 0 {
                    continue;
                }
                let (a, b) = (u / factor, v / factor);
                let m = [a, b, c, d, scale];
                if a * d == b * c
                    || m.iter().any(|v| v.unsigned_abs() > 64)
                    || m.iter().fold(0i32, |g, v| g.gcd(v)) != 1
                {
                    continue;
                }
                let [aa, bb, cc, dd, q] = m.map(i128::from);
                // At n <= 4 the largest binomial is 70. The source caps
                // and |z| <= 2 keep all products below 2^110.
                if (2..=4).all(|n| {
                    (0..=2).all(|z| {
                        small_terms(left.0, n, z, 1) * q.pow(n as u32)
                            == small_terms(right.0, n, aa * z + bb, cc * z + dd)
                    })
                }) && verify::finite_sum::transform::check(left, right, m).is_some()
                {
                    out.push(m);
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_coordinate_matches_rational_elimination() -> crate::Result<()> {
        let mut seed = 7u64;
        for cols in 2..=7 {
            for trial in 0..32 {
                let mut rows: Vec<Vec<Z>> = (0..cols + 2)
                    .map(|_| {
                        (0..cols)
                            .map(|_| {
                                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                                Z::from((seed >> 60) as i64 - 8)
                            })
                            .collect()
                    })
                    .collect();
                for row in &mut rows {
                    match trial % 4 {
                        0 => row[0] = row[1..].iter().sum(),
                        1 => row[1] = Z::zero(),
                        2 => row[0] = Z::zero(),
                        _ => {}
                    }
                    if trial % 3 == 0 {
                        row[1] *= 1_000_003;
                    }
                }
                let exact: Vec<_> = rows
                    .iter()
                    .map(|r| r.iter().cloned().map(Q::from_integer).collect())
                    .collect();
                let basis =
                    algebra::rational_nullspace_basis(exact, cols).ok_or("rectangular input")?;
                let expected = match basis.as_slice() {
                    [v] if !v[0].is_zero() => Some(v.iter().map(|x| x / &v[0]).collect::<Vec<_>>()),
                    _ => None,
                };
                assert_eq!(unique(rows, cols), expected);
            }
        }
        Ok(())
    }
}
