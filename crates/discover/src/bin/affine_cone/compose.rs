//! Search for an exact sum of two known rows before running simplex.
use super::simplex;
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet};
type Row = Vec<i64>;
type Proof = Vec<i64>;

pub struct Memory {
    rows: Vec<Row>,
    known: BTreeMap<Row, Proof>,
    pending: BTreeSet<Row>,
}
fn sum(a: &Proof, b: &Proof) -> Option<Proof> {
    let x = i128::from(*a.last()?);
    let y = i128::from(*b.last()?);
    if x <= 0 || y <= 0 || a.len() != b.len() {
        return None;
    }
    let mut z: Vec<_> = a
        .iter()
        .zip(b)
        .map(|(&u, &v)| i128::from(u) * y + i128::from(v) * x)
        .collect();
    *z.last_mut()? = x * y;
    let g = z.iter().fold(0i128, |g, t| g.gcd(t));
    z.into_iter().map(|t| i64::try_from(t / g).ok()).collect()
}
impl Memory {
    pub fn new(rows: Vec<Row>) -> Option<Self> {
        let width = rows.first()?.len();
        if !(2..=24).contains(&width) || rows.len() > 64 || rows.iter().any(|r| r.len() != width) {
            return None;
        }
        let mut known = BTreeMap::new();
        for (i, r) in rows.iter().enumerate() {
            let mut w = vec![0; rows.len() + 2];
            w[i] = 1;
            w[rows.len() + 1] = 1;
            known.insert(r.clone(), w);
        }
        Some(Self {
            rows,
            known,
            pending: BTreeSet::new(),
        })
    }
    pub fn query(
        &mut self,
        goal: Row,
        previous: Option<(Row, Proof)>,
        pairs: bool,
    ) -> Option<(Proof, usize, bool)> {
        if goal.len() != self.rows[0].len() {
            return None;
        }
        if let Some((r, w)) = previous {
            if r.len() != goal.len()
                || w.len() != self.rows.len() + 2
                || w.iter().any(|&x| x < 0)
                || self.known.len() >= 4096
            {
                return None;
            }
            self.known.insert(r, w);
        }
        if pairs {
            for (r, a) in &self.known {
                let Some(diff) = goal
                    .iter()
                    .zip(r)
                    .map(|(x, y)| x.checked_sub(*y))
                    .collect::<Option<Vec<_>>>()
                else {
                    continue;
                };
                if let Some(b) = self.known.get(&diff)
                    && let Some(w) = sum(a, b)
                {
                    return Some((w, 0, true));
                }
            }
        }
        let mut order: Vec<_> = self
            .rows
            .iter()
            .map(|r| {
                let dot = r.iter().zip(&goal).try_fold(0i128, |s, (&a, &b)| {
                    s.checked_add(i128::from(a) * i128::from(b))
                });
                i64::from(dot.is_some_and(|d| d > 0))
            })
            .collect();
        order.extend([0, 0]);
        let (w, c) = simplex::search(self.rows.clone(), goal, order)?;
        Some((w, c, false))
    }
}

type Lemma = (Row, Proof);
type Answer = (Proof, usize, bool, Vec<Lemma>);

impl Memory {
    // In the quotient by the goal, two rows must point in opposite directions.
    fn pair(&self, goal: &Row, verified_only: bool) -> Option<(Proof, Vec<Row>)> {
        let h = goal.iter().position(|&x| x != 0)?;
        let g = i128::from(goal[h]);
        let mut seen = BTreeMap::<Vec<i128>, (i128, i128, &Row)>::new();
        for (row, w) in &self.known {
            if verified_only && self.pending.contains(row) {
                continue;
            }
            let r = i128::from(row[h]);
            let mut v: Vec<_> = row
                .iter()
                .zip(goal)
                .map(|(&a, &b)| i128::from(a) * g - i128::from(b) * r)
                .collect();
            let d = v.iter().fold(0i128, |u, x| u.gcd(x));
            if d == 0 {
                if r.signum() == g.signum() {
                    return Some((weighted(w, w, g.abs(), 0, r.abs())?, vec![row.clone()]));
                }
                continue;
            }
            for t in &mut v {
                *t /= d;
            }
            let opposite: Vec<_> = v.iter().map(|x| -x).collect();
            if let Some(&(e, s, b)) = seen.get(&opposite) {
                let x = e.gcd(&d);
                let u = e / x;
                let t = d / x;
                let den = u.checked_mul(r)?.checked_add(t.checked_mul(s)?)?;
                if den.signum() == g.signum() {
                    return Some((
                        weighted(
                            w,
                            self.known.get(b)?,
                            u.checked_mul(g.abs())?,
                            t.checked_mul(g.abs())?,
                            den.checked_abs()?,
                        )?,
                        vec![row.clone(), b.clone()],
                    ));
                }
            }
            // Keep the greatest signed projection along the goal.
            let replace = match seen.get(&v) {
                None => true,
                Some(&(e, s, _)) => r.checked_mul(e)?.cmp(&s.checked_mul(d)?) == g.cmp(&0),
            };
            if replace {
                seen.insert(v, (d, r, row));
            }
        }
        None
    }

    fn fragments(&self, w: &Proof, limit: usize) -> Option<Vec<Lemma>> {
        let ids: Vec<_> = (0..self.rows.len()).filter(|&i| w[i] > 0).collect();
        let mut parts = BTreeMap::new();
        for reverse in [false, true] {
            let mut partial = vec![0i128; self.rows[0].len()];
            let mut proof = vec![0; w.len()];
            for pos in 0..ids.len().saturating_sub(1) {
                let i = ids[if reverse { ids.len() - 1 - pos } else { pos }];
                proof[i] = w[i];
                for (x, &a) in partial.iter_mut().zip(&self.rows[i]) {
                    *x = x.checked_add(i128::from(a) * i128::from(w[i]))?;
                }
                if pos == 0 || partial.iter().filter(|&&x| x != 0).count() > limit {
                    continue;
                }
                if partial.contains(&i128::MIN) {
                    return None;
                }
                let scale = partial.iter().fold(0i128, |g, x| g.gcd(x));
                if scale == 0 {
                    continue;
                }
                let key: Row = partial
                    .iter()
                    .map(|x| i64::try_from(x / scale).ok())
                    .collect::<Option<_>>()?;
                if !self.known.contains_key(&key) {
                    *proof.last_mut()? = i64::try_from(scale).ok()?;
                    parts.insert(key, proof.clone());
                }
            }
        }
        Some(parts.into_iter().collect())
    }

    pub fn learn(
        &mut self,
        goal: Row,
        prior: Vec<Lemma>,
        extract: bool,
        defer: bool,
        prefer: bool,
    ) -> Option<Answer> {
        if goal.len() != self.rows[0].len() || self.known.len() + prior.len() > 4096 {
            return None;
        }
        for (index, (r, w)) in prior.into_iter().enumerate() {
            if r.len() != goal.len()
                || w.len() != self.rows.len() + 2
                || w.iter().any(|&x| x < 0)
                || *w.last()? == 0
            {
                return None;
            }
            self.pending.remove(&r);
            if defer && index == 0 {
                for (part, proof) in self.fragments(&w, r.iter().filter(|&&x| x != 0).count())? {
                    if self.known.len() >= 4096 {
                        return None;
                    }
                    self.pending.insert(part.clone());
                    self.known.insert(part, proof);
                }
            }
            self.known.insert(r, w);
        }
        let limit = goal.iter().filter(|&&x| x != 0).count();
        let mut requested = vec![];
        let (w, c, hit) = if let Some((w, parents)) = self.pair(&goal, prefer).or_else(|| {
            if prefer && !self.pending.is_empty() {
                self.pair(&goal, false)
            } else {
                None
            }
        }) {
            for row in parents {
                if self.pending.contains(&row) {
                    requested.push((row.clone(), self.known.get(&row)?.clone()));
                }
            }
            (w, 0, true)
        } else {
            self.query(goal, None, false)?
        };
        let parts = if defer {
            requested
        } else if extract {
            self.fragments(&w, limit)?
        } else {
            vec![]
        };
        Some((w, c, hit, parts))
    }
}

fn weighted(a: &Proof, b: &Proof, u: i128, v: i128, d: i128) -> Option<Proof> {
    let x = i128::from(*a.last()?);
    let y = i128::from(*b.last()?);
    let mut z: Vec<_> = a
        .iter()
        .zip(b)
        .map(|(&i, &j)| {
            i128::from(i)
                .checked_mul(y)?
                .checked_mul(u)?
                .checked_add(i128::from(j).checked_mul(x)?.checked_mul(v)?)
        })
        .collect::<Option<_>>()?;
    *z.last_mut()? = d.checked_mul(x)?.checked_mul(y)?;
    let gcd = z.iter().fold(0i128, |g, t| g.gcd(t));
    z.into_iter().map(|t| i64::try_from(t / gcd).ok()).collect()
}
