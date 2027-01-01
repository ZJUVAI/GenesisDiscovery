//! Verify a probe basis on integer simplices with coordinate steps.
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

pub type Probe = (usize, Vec<u8>);

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Basis {
    pub probes: Vec<Probe>,
}

fn nodes(r: usize, d: u8) -> Vec<Vec<u8>> {
    if r == 0 {
        return vec![vec![]];
    }
    (0..=d)
        .flat_map(|x| {
            nodes(r - 1, d - x).into_iter().map(move |mut v| {
                v.push(x);
                v
            })
        })
        .collect()
}

fn eval(x: &[u8], powers: &[Vec<u8>]) -> Vec<i128> {
    powers
        .iter()
        .map(|a| {
            x.iter()
                .zip(a)
                .map(|(&n, &k)| {
                    if k > n {
                        return 0;
                    }
                    (0..k).fold(1i128, |v, r| v * i128::from(n - r) / i128::from(r + 1))
                })
                .product()
        })
        .collect()
}

fn domain(&[r, d]: &[u8; 2]) -> Option<BTreeSet<Probe>> {
    if !matches!(
        (r, d),
        (1..=2, 1..=5) | (3, 1..=4) | (4, 1..=3) | (5..=6, 1..=2)
    ) {
        return None;
    }
    let r = usize::from(r);

    let mut all = BTreeSet::new();
    for x in nodes(r, 2 * d - 1) {
        for i in 0..r {
            all.insert((i, x.clone()));
        }
    }
    Some(all)
}
fn matrix(g: &[u8; 2], probes: &[Probe]) -> Option<Vec<Vec<i128>>> {
    let mut all = domain(g)?;
    let powers = nodes(g[0].into(), g[1]);
    let n = powers.len();
    let rows = all.len();
    if probes.is_empty() || probes.len() > rows || !probes.iter().all(|p| all.remove(p)) {
        return None;
    }
    let mut cols = vec![vec![0i128; rows]; n * (n - 1) / 2];
    for (k, (axis, x)) in probes.iter().chain(&all).enumerate() {
        let mut y = x.clone();
        y[*axis] += 1;
        let a = eval(x, &powers);
        let b = eval(&y, &powers);
        // Each product of binomial coefficients is at most 2^10.
        for i in 1..n {
            for j in 0..i {
                cols[i * (i - 1) / 2 + j][k] = a[i] * b[j] - a[j] * b[i];
            }
        }
    }
    Some(cols)
}
impl Basis {
    pub fn check(&self, g: &[u8; 2]) -> Option<()> {
        super::grid::independent(matrix(g, &self.probes)?, self.probes.len())?.then_some(())
    }
}

/// Each group supplies one independent relation after all interior rows
/// are cleared. All weights must be nonzero. Omit any one row per group.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Partition {
    pub groups: Vec<Vec<(Probe, u8)>>,
    pub count: String,
}

impl Partition {
    pub fn check(&self, g: &[u8; 2]) -> Option<()> {
        let (mut outer, inside): (BTreeSet<_>, BTreeSet<_>) = domain(g)?
            .into_iter()
            .partition(|(_, x)| x.iter().sum::<u8>() == 2 * g[1] - 1);
        let mut order: Vec<_> = inside.into_iter().collect();
        let offset = order.len();
        let mut count = num_bigint::BigUint::from(1u8);
        for group in &self.groups {
            if group.is_empty() || group.len() > outer.len() {
                return None;
            }
            count *= group.len();
            for (p, w) in group {
                if *w == 0 || !outer.remove(p) {
                    return None;
                }
                order.push(p.clone());
            }
        }
        if !outer.is_empty() || self.count != count.to_string() {
            return None;
        }
        let mut cols = matrix(g, &order)?;
        if !super::grid::reduce(&mut cols, offset)? {
            return None;
        }
        let mut k = offset;
        let mut keep = order[..offset].to_vec();
        for group in &self.groups {
            for v in &cols {
                let mut sum = 0i128;
                for (j, (_, w)) in group.iter().enumerate() {
                    sum = sum.checked_add(v[k + j].checked_mul(i128::from(*w))?)?;
                }
                if sum != 0 {
                    return None;
                }
            }
            keep.extend_from_slice(&order[k + 1..k + group.len()]);
            k += group.len();
        }
        // One full basis excludes extra relations between groups.
        Basis { probes: keep }.check(g)
    }
}

/// A full set of linear relations on probe values in lexicographic order.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Dual {
    pub basis: Basis,
    pub rows: Vec<Vec<(usize, i32)>>,
}

impl Dual {
    pub fn check(&self, g: &[u8; 2]) -> Option<()> {
        let points: Vec<_> = domain(g)?.into_iter().collect();
        let n = points.len();
        let h = self.rows.len();
        if h == 0 || h > n || self.basis.probes.len() != n - h {
            return None;
        }
        self.basis.check(g)?;
        let cols = matrix(g, &points)?;
        let mut dual = vec![vec![0i128; h]; n];
        for (k, row) in self.rows.iter().enumerate() {
            if row.is_empty() || row.len() > n {
                return None;
            }
            for &(index, w) in row {
                if index >= n || w == 0 || dual[index][k] != 0 {
                    return None;
                }
                dual[index][k] = w.into();
            }
            // At most 504 terms, each bounded by 2^31 * 2^21.
            for col in &cols {
                let sum: i128 = row.iter().map(|&(j, w)| i128::from(w) * col[j]).sum();
                if sum != 0 {
                    return None;
                }
            }
        }
        super::grid::independent(dual, h)?.then_some(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn outer_deletions() -> Result<(), String> {
        for (g, rank, expected) in [([2, 2], 15, 8), ([2, 3], 35, 32), ([3, 1], 6, 8)] {
            let (outer, inside): (Vec<_>, Vec<_>) = domain(&g)
                .ok_or("invalid shape")?
                .into_iter()
                .partition(|(_, x)| x.iter().sum::<u8>() == 2 * g[1] - 1);
            let mut count = 0;
            for mask in 0..1usize << outer.len() {
                if inside.len() + mask.count_ones() as usize != rank {
                    continue;
                }
                let mut probes = inside.clone();
                let mut ends = BTreeSet::new();
                let mut valid = true;
                for (j, (axis, x)) in outer.iter().enumerate() {
                    if mask & (1 << j) != 0 {
                        probes.push((*axis, x.clone()));
                    } else {
                        let mut end = x.clone();
                        end[*axis] += 1;
                        valid &= ends.insert(end);
                    }
                }
                let ok = Basis { probes }.check(&g).is_some();
                assert_eq!(ok, valid);
                count += usize::from(ok);
            }
            assert_eq!(count, expected);
        }
        Ok(())
    }
}
