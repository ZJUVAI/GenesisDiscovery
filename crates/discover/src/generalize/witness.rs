//! Order anonymous witness vectors using feedback on failed conditions.
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum Policy {
    Shuffled,
    Small,
    Sparse,
    Hamming,
    Total,
    Maximum,
    Edit,
}

pub const POLICIES: [Policy; 7] = [
    Policy::Shuffled,
    Policy::Small,
    Policy::Sparse,
    Policy::Hamming,
    Policy::Total,
    Policy::Maximum,
    Policy::Edit,
];

pub struct Search<'a> {
    candidates: &'a [Vec<i16>],
    used: Vec<bool>,
    policy: Policy,
    best: Option<(u32, usize)>,
    pending: Option<usize>,
    done: bool,
}

impl<'a> Search<'a> {
    pub fn new(candidates: &'a [Vec<i16>], policy: Policy) -> Option<Self> {
        let n = candidates.first()?.len();
        if !(1..=32).contains(&n)
            || candidates.len() > 8192
            || candidates.iter().any(|v| v.len() != n)
        {
            return None;
        }
        Some(Self {
            candidates,
            used: vec![false; candidates.len()],
            policy,
            best: None,
            pending: None,
            done: false,
        })
    }
    fn key(&self, v: &[i16]) -> (u32, u32) {
        match self.policy {
            Policy::Shuffled => return (0, 0),
            Policy::Small => return (v.iter().map(|x| u32::from(x.unsigned_abs())).sum(), 0),
            Policy::Sparse => return (v.iter().filter(|&&x| x != 0).count() as u32, 0),
            _ => {}
        }
        let Some((_, b)) = self.best else {
            return (0, 0);
        };
        let mut total = 0;
        let mut maximum = 0;
        let mut changed = 0;
        for (x, &y) in v.iter().zip(&self.candidates[b]) {
            let delta = u32::from(x.abs_diff(y));
            total += delta;
            maximum = maximum.max(delta);
            changed += u32::from(delta != 0);
        }
        match self.policy {
            Policy::Hamming => (changed, 0),
            Policy::Total => (total, 0),
            Policy::Maximum => (maximum, 0),
            Policy::Edit => (changed, total),
            _ => unreachable!(),
        }
    }
    pub fn choose(&mut self) -> Option<usize> {
        if self.done || self.pending.is_some() {
            return None;
        }
        let i = self
            .candidates
            .iter()
            .enumerate()
            .filter(|(i, _)| !self.used[*i])
            .min_by_key(|(_, v)| self.key(v))?
            .0;
        self.used[i] = true;
        self.pending = Some(i);
        Some(i)
    }
    /// A zero score stops search. Only a separate checker can accept the witness.
    pub fn feedback(&mut self, score: u32) -> Option<()> {
        let i = self.pending.take()?;
        if self.best.is_none_or(|(s, _)| score < s) {
            self.best = Some((score, i));
        }
        self.done = score == 0;
        Some(())
    }
}

pub fn select(costs: &[[u16; 7]]) -> Option<Policy> {
    if costs.is_empty()
        || costs.len() > 10000
        || costs.iter().flatten().any(|&x| !(1..=97).contains(&x))
    {
        return None;
    }
    let best = (0..7).min_by_key(|&i| costs.iter().map(|c| u32::from(c[i])).sum::<u32>())?;
    Some(POLICIES[best])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ties_and_extremes() -> crate::Result<()> {
        let pool = [vec![i16::MIN, 0], vec![i16::MAX, 1], vec![0, 0], vec![1, 0]];
        let mut s = Search::new(&pool, Policy::Edit).ok_or("pool")?;
        assert_eq!(s.choose(), Some(0));
        assert!(s.choose().is_none());
        s.feedback(2).ok_or("score")?;
        assert_eq!(s.choose(), Some(2));
        s.feedback(1).ok_or("score")?;
        assert_eq!(s.choose(), Some(3));
        s.feedback(0).ok_or("score")?;
        assert!(s.choose().is_none());
        assert_eq!(select(&[[42; 7]]), Some(Policy::Shuffled));
        assert!(select(&[[0; 7]]).is_none());
        Ok(())
    }
}
