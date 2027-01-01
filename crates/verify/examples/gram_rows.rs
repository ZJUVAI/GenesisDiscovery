//! Extract necessary coefficient inequalities for a cubic sum of Gram forms.
//! The multiplier is t at vertex zero and one at all other vertices.
use expr::{Poly, PolyLimits, parse};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead},
};

type Triple = [usize; 3];
type Minor = (usize, Vec<usize>, Vec<usize>, u8, String);
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    n: usize,
    edges: Vec<[usize; 2]>,
    symmetry: Vec<usize>,
    names: BTreeMap<String, Triple>,
    coefficients: Vec<(Triple, u8, String)>,
    minors: Vec<Minor>,
}
struct Rows {
    n: usize,
    reflect: Vec<usize>,
    // Each determined entry is plus or minus the diagonal vector.
    fixed: Vec<Vec<i64>>,
    names: BTreeMap<Triple, String>,
}
fn edge(i: usize, j: usize) -> [usize; 2] {
    [i.min(j), i.max(j)]
}
fn weight(i: usize) -> Poly {
    if i == 0 { Poly::var("t") } else { Poly::one() }
}
impl Rows {
    fn new(r: &Request) -> Option<Self> {
        let n = r.n;
        if !(3..=20).contains(&n)
            || r.symmetry.len() != n
            || r.symmetry[0] != 0
            || r.edges.len() > 190
        {
            return None;
        }
        let perm = &r.symmetry;
        let edges: BTreeSet<_> = r.edges.iter().copied().collect();
        if (0..n).any(|i| perm[i] >= n || perm[perm[i]] != i)
            || edges
                .iter()
                .any(|&[i, j]| i >= j || j >= n || !edges.contains(&edge(perm[i], perm[j])))
        {
            return None;
        }
        let mut fixed = vec![vec![0; n]; n];
        let zero = |x: &[usize]| {
            x.iter().sum::<usize>().pow(2)
                == 4 * edges.iter().map(|&[i, j]| x[i] * x[j]).sum::<usize>()
        };
        for i in 0..n {
            fixed[i][i] = 1;
            for j in 0..n {
                if !edges.contains(&edge(i, j)) {
                    continue;
                }
                let mut x = vec![0; n];
                x[i] = 1;
                x[j] = 1;
                if !zero(&x) {
                    return None;
                }
                // Each nonnegative summand vanishes at this edge zero.
                fixed[i][j] = -1;
                for k in 0..n {
                    if k == i || !edges.contains(&edge(j, k)) {
                        continue;
                    }
                    let mut y = x.clone();
                    y[j] += 1;
                    y[k] = 1;
                    if !zero(&y) {
                        return None;
                    }
                    fixed[i][k] = 1;
                }
            }
            if !fixed[i].contains(&-1) {
                return None;
            }
        }
        let mut rows = Self {
            n,
            reflect: perm.clone(),
            fixed,
            names: BTreeMap::new(),
        };
        for (name, &indices) in &r.names {
            if name.len() != 1
                || !name.as_bytes()[0].is_ascii_lowercase()
                || matches!(name.as_str(), "t" | "y" | "r")
            {
                return None;
            }
            let (key, s) = rows.key(indices)?;
            if s != 1
                || key[0] == key[1] && key[0] == key[2]
                || rows.names.insert(key, name.clone()).is_some()
            {
                return None;
            }
        }
        Some(rows)
    }
    fn key(&self, [i, j, k]: Triple) -> Option<(Triple, i64)> {
        if i >= self.n || j >= self.n || k >= self.n {
            return None;
        }
        let reduce = |v| match self.fixed[i][v] {
            0 => (v, 1),
            s => (i, s),
        };
        let (x, s) = reduce(j);
        let (y, t) = reduce(k);
        let [a, b] = edge(x, y);
        let [c, d] = edge(self.reflect[x], self.reflect[y]);
        Some(([i, a, b].min([self.reflect[i], c, d]), s * t))
    }
    fn gram(&self, i: usize, j: usize, k: usize) -> Option<Poly> {
        let (key, s) = self.key([i, j, k])?;
        let p = if key[0] == key[1] && key[0] == key[2] {
            weight(i)
        } else {
            Poly::var(self.names.get(&key)?)
        };
        Some(if s == 1 { p } else { p.neg() })
    }
    fn inner(&self, i: usize, left: &[usize], right: &[usize]) -> Option<Poly> {
        let mut p = Poly::zero();
        if left.len() > self.n || right.len() > self.n {
            return None;
        }
        for &j in left {
            for &k in right {
                p = p.add(&self.gram(i, j, k)?, PolyLimits::default()).ok()?
            }
        }
        Some(p)
    }
}
fn check(r: Request) -> Option<usize> {
    let l = PolyLimits::default();
    let rows = Rows::new(&r)?;
    let same = |p: Poly, d: u8, goal: &str| -> Option<()> {
        if d == 0 {
            return None;
        }
        let q = Poly::from_expr(&parse(goal).ok()?, l).ok()?;
        (p == q.mul(&Poly::from_i64(d.into()), l).ok()?).then_some(())
    };
    for &(mut idx, d, ref goal) in &r.coefficients {
        idx.sort();
        let mut p = Poly::zero();
        for i in 0..r.n {
            for j in 0..r.n {
                for k in 0..r.n {
                    let mut m = [i, j, k];
                    m.sort();
                    if m != idx {
                        continue;
                    }
                    let w = weight(i);
                    let target = if r.edges.contains(&edge(j, k)) {
                        w.neg()
                    } else {
                        w
                    };
                    p = p.add(&target, l).ok()?.sub(&rows.gram(i, j, k)?, l).ok()?;
                }
            }
        }
        if idx[2] >= r.n {
            return None;
        }
        same(p, d, goal)?;
    }
    for (i, a, b, d, goal) in &r.minors {
        let aa = rows.inner(*i, a, a)?;
        let bb = rows.inner(*i, b, b)?;
        let ab = rows.inner(*i, a, b)?;
        same(
            aa.mul(&bb, l).ok()?.sub(&ab.pow(2, l).ok()?, l).ok()?,
            *d,
            goal,
        )?;
    }
    Some(r.coefficients.len() + r.minors.len())
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(check))?
        )
    }
    Ok(())
}
