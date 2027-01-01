//! Match an earlier proof by injecting its active variables into a new system.
use std::collections::BTreeSet;
type Row = Vec<i64>;
type Template = (Vec<Row>, Row, Vec<i64>);
type Problem = (Vec<Row>, Row);
type Match = (Vec<i64>, Vec<usize>, usize);

struct Search<'a> {
    src: Vec<(&'a Row, i64, Vec<usize>)>,
    dst: &'a [Row],
    goal: &'a Row,
    target: &'a Row,
    cols: BTreeSet<usize>,
    weights: &'a [i64],
    left: usize,
    fit: Option<(&'a [Row], &'a Row)>,
}
fn signature(r: &Row) -> Row {
    let mut v: Vec<_> = r[1..].iter().copied().filter(|&x| x != 0).collect();
    v.sort_unstable();
    v.push(r[0]);
    v
}
impl Search<'_> {
    fn visit(&mut self, map: &mut [usize], used: u32) -> Option<Vec<i64>> {
        self.left = self.left.checked_sub(1)?;
        let mut domain = vec![0u32; map.len()];
        for &i in &self.cols {
            if map[i] != 0 {
                continue;
            }
            for (j, &v) in self.target.iter().enumerate().skip(1) {
                if used & (1 << j) == 0 && self.goal[i] == v {
                    domain[i] |= 1 << j;
                }
            }
        }
        let mut proof = vec![0i64; self.dst.len() + 2];
        for (row, weight, candidates) in &self.src {
            let mut possible = vec![0u32; map.len()];
            let mut found = None;
            for &j in candidates {
                let target = &self.dst[j];
                if self
                    .cols
                    .iter()
                    .any(|&i| map[i] != 0 && row[i] != target[map[i]])
                {
                    continue;
                }
                found = Some(j);
                for &i in &self.cols {
                    if map[i] != 0 || row[i] == 0 {
                        continue;
                    }
                    for (k, &v) in target.iter().enumerate().skip(1) {
                        if row[i] == v {
                            possible[i] |= 1 << k;
                        }
                    }
                }
            }
            let j = found?;
            proof[j] = proof[j].checked_add(*weight)?;
            for &i in &self.cols {
                if map[i] == 0 && row[i] != 0 {
                    domain[i] &= possible[i];
                }
            }
        }
        let next = self
            .cols
            .iter()
            .copied()
            .filter(|&i| map[i] == 0)
            .min_by_key(|&i| domain[i].count_ones());
        let Some(i) = next else {
            if let Some((original, expected)) = self.fit {
                // Include every row with the matched signs. Values may differ.
                let mut active = BTreeSet::new();
                for (row, _, candidates) in &self.src {
                    for &j in candidates {
                        if self.cols.iter().all(|&i| row[i] == self.dst[j][map[i]]) {
                            active.insert(j);
                        }
                    }
                }
                let small = active.iter().map(|&i| original[i].clone()).collect();
                let (w, _) = super::simplex::search(small, expected.clone(), vec![])?;
                proof.fill(0);
                for (i, &x) in active.into_iter().zip(&w) {
                    proof[i] = x;
                }
                proof[self.dst.len()..].copy_from_slice(&w[w.len() - 2..]);
                return Some(proof);
            }
            let n = self.weights.len();
            proof[self.dst.len()..].copy_from_slice(&self.weights[n - 2..]);
            return Some(proof);
        };
        let mut bits = domain[i];
        while bits != 0 && self.left > 0 {
            let j = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            map[i] = j;
            if let Some(p) = self.visit(map, used | 1 << j) {
                return Some(p);
            }
            map[i] = 0;
        }
        None
    }
}
pub fn solve(
    (mut rows, mut goal, weights): Template,
    (mut dst, mut target): Problem,
    refit: bool,
) -> Option<Match> {
    if rows.len() > 64
        || dst.len() > 64
        || weights.len() != rows.len() + 2
        || weights.iter().any(|&x| x < 0)
        || *weights.last()? == 0
    {
        return None;
    }
    for (a, b) in [(&rows, &goal), (&dst, &target)] {
        if !(2..=24).contains(&b.len()) || a.iter().any(|r| r.len() != b.len()) {
            return None;
        }
    }
    let original = refit.then(|| (dst.clone(), target.clone()));
    if refit {
        for row in rows
            .iter_mut()
            .chain(&mut dst)
            .chain([&mut goal, &mut target])
        {
            for v in row {
                *v = v.signum();
            }
        }
    }
    if signature(&goal) != signature(&target) {
        return None;
    }
    let mut cols = BTreeSet::new();
    let mut src = vec![];
    let keys: Vec<_> = dst.iter().map(signature).collect();
    for (row, &w) in rows.iter().zip(&weights) {
        if w == 0 {
            continue;
        }
        let key = signature(row);
        let candidates: Vec<_> = keys
            .iter()
            .enumerate()
            .filter_map(|(j, t)| (t == &key).then_some(j))
            .collect();
        if candidates.is_empty() {
            return None;
        }
        src.push((row, w, candidates));
        for i in 1..row.len() {
            if row[i] != 0 || goal[i] != 0 {
                cols.insert(i);
            }
        }
    }
    if cols.len() >= target.len() || src.is_empty() {
        return None;
    }
    let mut search = Search {
        src,
        dst: &dst,
        goal: &goal,
        target: &target,
        cols,
        weights: &weights,
        left: 10000,
        fit: original.as_ref().map(|(a, b)| (a.as_slice(), b)),
    };
    let mut map = vec![0; goal.len()];
    let w = search.visit(&mut map, 0)?;
    Some((w, map, 10000 - search.left))
}
