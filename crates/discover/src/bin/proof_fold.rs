//! Reuse the vertices touched by a dual proof. Try to map every other
//! vertex to one of them and return the densest compatible extensions.
use serde::Deserialize;
use serde_json::{Value, json};
use std::io::{self, BufRead};

#[derive(Deserialize)]
struct Task {
    n: usize,
    edges: Vec<(usize, usize)>,
    support: Vec<(usize, usize)>,
}
struct Search {
    orig: Vec<Vec<bool>>,
    core: Vec<usize>,
    nodes: usize,
    complete: usize,
    best: Option<(usize, Vec<usize>)>,
}
impl Search {
    fn visit(&mut self, map: &mut [usize]) {
        if self.nodes >= 1_000_000 {
            return;
        }
        self.nodes += 1;
        let n = map.len();
        let next = (0..n)
            .filter(|&i| map[i] == n)
            .max_by_key(|&i| (0..n).filter(|&j| map[j] != n && self.orig[i][j]).count());
        if let Some(i) = next {
            for k in 0..self.core.len() {
                let v = self.core[k];
                if (0..n).all(|j| map[j] == n || !self.orig[i][j] || self.orig[v][map[j]]) {
                    map[i] = v;
                    self.visit(map);
                    map[i] = n;
                }
            }
        } else {
            self.complete += 1;
            let count = map
                .iter()
                .enumerate()
                .map(|(i, &u)| map[..i].iter().filter(|&&v| self.orig[u][v]).count())
                .sum();
            if self.best.as_ref().is_none_or(|(old, _)| count > *old) {
                self.best = Some((count, map.to_vec()))
            }
        }
    }
}
fn solve(t: Task) -> Option<Value> {
    let n = t.n;
    if !(2..=24).contains(&n)
        || t.support.is_empty()
        || t.edges.len() > n * n
        || t.support.len() > t.edges.len()
    {
        return None;
    }
    let mut orig = vec![vec![false; n]; n];
    for (i, j) in t.edges {
        if i >= j || j >= n || orig[i][j] {
            return None;
        }
        orig[i][j] = true;
        orig[j][i] = true;
    }
    let mut map = vec![n; n];
    for (i, j) in t.support {
        if i >= j || j >= n || !orig[i][j] {
            return None;
        }
        map[i] = i;
        map[j] = j;
    }
    let core = (0..n).filter(|&i| map[i] == i).collect();
    let mut s = Search {
        orig,
        core,
        nodes: 0,
        complete: 0,
        best: None,
    };
    s.visit(&mut map);
    let (count, map) = s.best?;
    let mut extra = vec![];
    for i in 0..n {
        for j in i + 1..n {
            if !s.orig[i][j] && s.orig[map[i]][map[j]] {
                extra.push((i, j))
            }
        }
    }
    Some(json!({"map":map,"count":count,"extra":extra,"nodes":s.nodes,"complete":s.complete}))
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(solve))?
        );
    }
    Ok(())
}
