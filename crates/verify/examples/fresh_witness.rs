//! Check feasibility on bounded public domains. No discovery code is linked.
use serde::Deserialize;
use std::io::{self, BufRead};
#[derive(Deserialize)]
enum Task {
    Stable(Box<[[usize; 6]; 12]>),
    Cut(Vec<(usize, usize, i64)>, i64),
    Ball(Vec<[i64; 2]>, i64),
    Action([[usize; 6]; 3], [usize; 6]),
    Bracket([i64; 10]),
    Schedule([[i64; 3]; 6], i64),
    Moments([i64; 3]),
    Volume([[i64; 3]; 14], i64),
    Subsequence(Vec<Vec<i64>>),
    Factor([i64; 4]),
    Antichain([[i64; 3]; 14]),
    Domino([usize; 6], [usize; 6]),
}
fn valid(t: &Task, v: &[i64]) -> bool {
    if v.is_empty() || v.len() > 12 || v.iter().any(|x| !(-30..=30).contains(x)) {
        return false;
    }
    let domain = |n, r| v.len() == n && v.iter().all(|&x| (0..r).contains(&x));
    let increasing = || v.windows(2).all(|w| w[0] < w[1]);
    let u: Vec<_> = v.iter().map(|&x| x as usize).collect();
    let small = |x: &i64| (-10000..=10000).contains(x);
    match t {
        Task::Stable(p) => {
            if !domain(6, 6)
                || (0..6).any(|j| !u.contains(&j))
                || p.iter().any(|r| (0..6).any(|i| !r.contains(&i)))
            {
                return false;
            }
            for i in 0..6 {
                for &j in p[i].iter().take_while(|&&j| j != u[i]) {
                    if p[6 + j].iter().take_while(|&&k| u[k] != j).any(|&k| k == i) {
                        return false;
                    }
                }
            }
            true
        }
        Task::Cut(edges, b) => {
            if !domain(9, 2) || edges.len() > 121 {
                return false;
            }
            let side = |i: usize| i == 10 || i > 0 && v[i - 1] == 1;
            let mut sum = 0;
            for &(i, j, w) in edges {
                if i >= 11 || j >= 11 || !(1..=100).contains(&w) {
                    return false;
                }
                if !side(i) && side(j) {
                    sum += w;
                }
            }
            sum <= *b
        }
        Task::Ball(points, r) => {
            domain(2, 31)
                && points.iter().flatten().all(small)
                && points
                    .iter()
                    .all(|[x, y]| (x - v[0]).pow(2) + (y - v[1]).pow(2) <= *r)
        }
        Task::Action(perms, target) => {
            domain(7, 3)
                && perms.iter().all(|p| (0..6).all(|j| p.contains(&j)))
                && (0..6).all(|i| u.iter().fold(i, |j, &k| perms[k][j]) == target[i])
        }
        Task::Bracket(types) => {
            if !domain(10, 2) {
                return false;
            }
            let mut stack = vec![];
            for (&bit, &kind) in v.iter().zip(types) {
                if bit == 0 {
                    stack.push(kind)
                } else if stack.pop() != Some(kind) {
                    return false;
                }
            }
            stack.is_empty()
        }
        Task::Schedule(cost, b) => {
            domain(6, 3)
                && cost.iter().flatten().all(small)
                && (0..3).all(|j| {
                    (0..6)
                        .filter(|&i| u[i] == j)
                        .map(|i| cost[i][j])
                        .sum::<i64>()
                        <= *b
                })
        }
        Task::Moments(w) => {
            v.len() == 4
                && v.iter().all(|x| (-2..=2).contains(x))
                && [
                    v.iter().sum(),
                    v[1] + 2 * v[2] + 3 * v[3],
                    v[1] + 4 * v[2] + 9 * v[3],
                ] == *w
        }
        Task::Volume(points, b) => {
            if !domain(4, 14) || !increasing() || !points.iter().flatten().all(small) {
                return false;
            }
            let delta = |i: usize, j: usize| points[u[i]][j] - points[u[0]][j];
            let det = (0..3)
                .map(|i| {
                    delta(1, i)
                        * (delta(2, (i + 1) % 3) * delta(3, (i + 2) % 3)
                            - delta(2, (i + 2) % 3) * delta(3, (i + 1) % 3))
                })
                .sum::<i64>();
            det.abs() == *b && *b > 0
        }
        Task::Subsequence(words) => {
            domain(11, 2)
                && words.iter().all(|word| {
                    let mut it = v.iter();
                    word.iter().all(|b| it.any(|x| x == b))
                })
        }
        Task::Factor([d, c, b, a]) => {
            if v.len() != 2
                || !v.iter().all(|x| (-15..=15).contains(x))
                || ![a, b, c, d].into_iter().all(small)
            {
                return false;
            }
            let p = a - v[1];
            let q = b - v[0] - p * v[1];
            p * v[0] + q * v[1] == *c && q * v[0] == *d
        }
        Task::Antichain(points) => {
            domain(5, 14)
                && increasing()
                && (0..5).all(|i| {
                    (0..5).all(|j| i == j || (0..3).any(|k| points[u[i]][k] > points[u[j]][k]))
                })
        }
        Task::Domino(black, white) => {
            if !domain(6, 4)
                || black.iter().chain(white).any(|&i| i >= 36)
                || !black.windows(2).all(|w| w[0] < w[1])
                || !white.windows(2).all(|w| w[0] < w[1])
            {
                return false;
            }
            let mut used = vec![];
            for (&i, &j) in black.iter().zip(&u) {
                let (x, y) = (i as i64 % 6, i as i64 / 6);
                let (dx, dy) = [(1, 0), (0, 1), (-1, 0), (0, -1)][j];
                if !(0..6).contains(&(x + dx)) || !(0..6).contains(&(y + dy)) {
                    return false;
                }
                used.push((x + dx + 6 * (y + dy)) as usize);
            }
            used.sort_unstable();
            used == white && black.iter().all(|i| !white.contains(i))
        }
    }
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let (t, pool): (Task, Vec<Vec<i64>>) = serde_json::from_str(&line?)?;
        println!(
            "{}",
            serde_json::to_string(&pool.iter().map(|x| valid(&t, x)).collect::<Vec<_>>())?
        );
    }
    Ok(())
}
