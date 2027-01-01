//! Search anonymous finite pools with several policies for tied scores.
use std::io::{self, BufRead, Write};
#[derive(Clone, Copy)]
enum Mode {
    Keep,
    Move,
    Jump,
    Restart,
}
const MODES: [Mode; 4] = [Mode::Keep, Mode::Move, Mode::Jump, Mode::Restart];
#[derive(Default)]
struct State {
    best: Option<(u32, usize)>,
    ties: usize,
    tried: Vec<usize>,
}
impl State {
    fn next(&self, pool: &[Vec<i16>], mode: Mode) -> Option<usize> {
        if matches!(self.best, Some((0, _))) {
            return None;
        }
        let first = || (0..pool.len()).find(|i| !self.tried.contains(i));
        let Some((_, parent)) = self.best else {
            return first();
        };
        if matches!(mode, Mode::Restart) && self.ties >= 4 {
            return first();
        }
        let mut used = vec![false; pool.len()];
        for &i in &self.tried {
            used[i] = true;
        }
        pool.iter()
            .enumerate()
            .filter(|(i, _)| !used[*i])
            .min_by_key(|(_, v)| {
                let mut changes = 0u32;
                let mut dist = 0u32;
                for (x, y) in v.iter().zip(&pool[parent]) {
                    changes += u32::from(x != y);
                    dist += u32::from(x.abs_diff(*y));
                }
                let skip = matches!(mode, Mode::Jump) && self.ties >= 4 && changes == 1;
                (skip, changes, dist)
            })
            .map(|(i, _)| i)
    }
    fn record(&mut self, i: usize, loss: u32, mode: Mode) {
        self.tried.push(i);
        if self.best.is_none_or(|(s, _)| loss < s) {
            self.best = Some((loss, i));
            self.ties = 0;
        } else if self.best.is_some_and(|(s, _)| loss == s) {
            self.ties += 1;
            if matches!(mode, Mode::Move) {
                self.best = Some((loss, i));
            }
        }
    }
}
fn main() -> discover::Result<()> {
    let mut lines = io::stdin().lock().lines();
    let pools: Vec<Vec<Vec<i16>>> = serde_json::from_str(&lines.next().ok_or("pools")??)?;
    if !(1..=64).contains(&pools.len())
        || pools.iter().any(|p| {
            !(96..=8192).contains(&p.len())
                || !(1..=32).contains(&p[0].len())
                || p.iter().any(|v| v.len() != p[0].len())
        })
    {
        return Err("invalid pool".into());
    }
    let mut states: Vec<_> = pools
        .iter()
        .flat_map(|p| MODES.map(|m| (p, m, State::default())))
        .collect();
    let mut out = io::stdout().lock();
    for _ in 0..96 {
        let ids: Vec<_> = states.iter().map(|(p, m, s)| s.next(p, *m)).collect();
        writeln!(out, "{}", serde_json::to_string(&ids)?)?;
        out.flush()?;
        if ids.iter().all(Option::is_none) {
            break;
        }
        let scores: Vec<Option<u32>> = serde_json::from_str(&lines.next().ok_or("scores")??)?;
        if scores.len() != ids.len() {
            return Err("packet size".into());
        }
        for ((_, m, s), (id, score)) in states.iter_mut().zip(ids.into_iter().zip(scores)) {
            match (id, score) {
                (Some(i), Some(v)) => s.record(i, v, *m),
                (None, None) => (),
                _ => return Err("invalid score".into()),
            }
        }
    }
    Ok(())
}
