//! Phase one of the simplex method for exact nonnegative combinations.
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub fn search(
    mut rows: Vec<Vec<i64>>,
    goal: Vec<i64>,
    prior: Vec<i64>,
) -> Option<(Vec<i64>, usize)> {
    let m = goal.len();
    if !(2..=24).contains(&m)
        || rows.len() > 64
        || rows.iter().any(|r| r.len() != m)
        || (!prior.is_empty() && prior.len() != rows.len() + 2)
    {
        return None;
    }
    let mut unit = vec![0; m];
    unit[0] = 1;
    rows.push(unit);
    let n = rows.len();
    let mut order: Vec<_> = (0..n).collect();
    if !prior.is_empty() {
        order.sort_by_key(|&i| prior[i] <= 0);
    }
    let rhs = n + m;
    let mut tab = vec![vec![Q::zero(); rhs + 1]; m];
    let mut basis: Vec<_> = (n..rhs).collect();
    for (i, row) in tab.iter_mut().enumerate() {
        let sign: i128 = if goal[i] < 0 { -1 } else { 1 };
        let scalar = |a: i64| Q::from_integer((i128::from(a) * sign).into());
        for (j, &k) in order.iter().enumerate() {
            row[j] = scalar(rows[k][i]);
        }
        row[n + i] = Q::one();
        row[rhs] = scalar(goal[i]);
    }
    for turn in 0..4096 {
        if basis
            .iter()
            .enumerate()
            .all(|(i, &v)| v < n || tab[i][rhs].is_zero())
        {
            let mut weights = vec![Q::zero(); n];
            for (i, &v) in basis.iter().enumerate() {
                if v < n {
                    weights[order[v]] = tab[i][rhs].clone();
                }
            }
            let den = weights
                .iter()
                .fold(1.into(), |acc: num_bigint::BigInt, x| acc.lcm(x.denom()));
            weights.push(Q::one());
            return Some((
                weights
                    .iter()
                    .map(|x| (x.numer() * (&den / x.denom())).to_i64())
                    .collect::<Option<_>>()?,
                turn,
            ));
        }
        // Bland's rule uses the same fixed order throughout this solve.
        let enter = (0..rhs).find(|&j| {
            let cost = if j < n { Q::zero() } else { Q::one() };
            basis
                .iter()
                .enumerate()
                .filter(|&(_, &v)| v >= n)
                .map(|(i, _)| &tab[i][j])
                .sum::<Q>()
                > cost
        })?;
        let leave = (0..m)
            .filter(|&i| tab[i][enter].is_positive())
            .min_by_key(|&i| (&tab[i][rhs] / &tab[i][enter], basis[i]))?;
        let pivot = tab[leave][enter].clone();
        for t in &mut tab[leave] {
            *t /= &pivot;
        }
        let normalized = tab[leave].clone();
        for (i, row) in tab.iter_mut().enumerate() {
            if i == leave || row[enter].is_zero() {
                continue;
            }
            let factor = row[enter].clone();
            for (a, b) in row.iter_mut().zip(&normalized) {
                if !b.is_zero() {
                    *a -= &factor * b;
                }
            }
        }
        basis[leave] = enter;
    }
    None
}
