//! Exact interval probes and resumable verification. Independent of the timed SIMD path.
use super::*;
use std::io::{BufWriter, Write};
struct Columns {
    terms: i64,
    p: I,
    pp: I,
    q: I,
    qq: I,
}
impl Columns {
    fn new(a: &[i64]) -> Self {
        Self {
            terms: 1,
            p: I::from(poly(a, 0)),
            pp: I::from(1),
            q: I::from(1),
            qq: I::zero(),
        }
    }
    fn advance(&mut self, a: &[i64], b: &[i64], stop: i64) {
        assert!(stop >= self.terms);
        for n in self.terms..stop {
            let at = |c: &[i64]| {
                c.iter()
                    .fold(0i128, |v, d| v * i128::from(n) + i128::from(*d))
            };
            let (h, k) = (at(a), at(b));
            self.pp *= k;
            self.qq *= k;
            self.pp += &self.p * h;
            self.qq += &self.q * h;
            std::mem::swap(&mut self.pp, &mut self.p);
            std::mem::swap(&mut self.qq, &mut self.q);
        }
        self.terms = stop;
    }
    fn bounds(&self, width: i64) -> Option<(i64, i64)> {
        if self.q.is_zero() {
            return None;
        }
        let y = &self.p * KEY;
        let w = &self.q * width;
        Some((
            ((&y - &w) / &self.q).to_i64()?,
            ((&y + &w) / &self.q).to_i64()?,
        ))
    }
}
pub(super) fn run(name: &str, expanded: bool) -> Result<Vec<Hit>, Box<dyn std::error::Error>> {
    let (mut aa, mut bb, l) = super::axes(if expanded { "d0" } else { "d1" }, name, !expanded);
    let keep = |v: &Vec<i64>| (1..32).all(|n| poly(v, n) != 0);
    if !expanded {
        aa.retain(keep)
    }
    bb.retain(keep);
    let target = Target::new(name, if expanded { 550 } else { 4000 });
    let mut table = if expanded {
        Lookup::build(&target, l)
    } else {
        strict::memory(&target, l)
    };
    if expanded {
        table.entries.sort_unstable_by_key(|e| e.key);
    }
    let width = if expanded { KEY / 1000 } else { 0 };
    let largest = table
        .entries
        .iter()
        .map(|e| e.key.unsigned_abs())
        .max()
        .ok_or("empty key table")?;
    let mut hits = vec![];
    let mut pairs = vec![];
    let mut trace = BufWriter::new(std::fs::File::create_new("stages.jsonl")?);
    let mut poles = 0;
    let mut promoted = 0;
    let mut intervals = 0;
    let mut multi = 0;
    let mut overflow = 0;
    for a in &aa {
        for b in &bb {
            let mut state = Columns::new(a);
            state.advance(a, b, 32);
            if state.q.is_zero() {
                poles += 1;
                continue;
            }
            let Some((lo, hi)) = state.bounds(width) else {
                // A wide integer outside the table is safe only if the complete
                // interval excludes every table key, including truncation slack.
                use num_traits::Signed;
                if (&state.p * KEY).abs() <= state.q.abs() * (I::from(largest) + width + 1) {
                    return Err("cannot resolve wide key".into());
                }
                overflow += 1;
                continue;
            };
            let mut matrices = Vec::new();
            if expanded {
                let left = table.entries.partition_point(|e| e.key < lo);
                let right = table.entries.partition_point(|e| e.key <= hi);
                matrices.extend(
                    table.entries[left..right]
                        .iter()
                        .map(|e| e.m.map(i64::from)),
                );
                intervals += usize::from(lo != hi);
            } else {
                table.visit(lo.saturating_abs(), |mut m| {
                    if lo < 0 {
                        m[2] *= -1;
                        m[3] *= -1;
                    }
                    matrices.push(m)
                });
            }
            if matrices.is_empty() {
                continue;
            }
            multi += usize::from(matrices.len() > 1);
            promoted += 1;
            let mut bits = vec![];
            for n in [32, 64, 128, 256, 512, 1000] {
                state.advance(a, b, n);
                bits.push([n as u64, state.p.bits(), state.q.bits()]);
            }
            writeln!(
                trace,
                "{}",
                serde_json::json!({"a":a,"b":b,"keys":[lo,hi],"bits":bits,"matrices":matrices})
            )?;
            for m in matrices {
                let row = (name.to_string(), a.clone(), b.clone(), m);
                if target.matches(m, &state.p, &state.q, 100) {
                    hits.push(row.clone())
                }
                pairs.push(row);
            }
        }
    }
    trace.flush()?;
    pairs.sort();
    hits.sort();
    let mut f = BufWriter::new(std::fs::File::create_new("pairs.jsonl")?);
    for row in &pairs {
        serde_json::to_writer(&mut f, row)?;
        writeln!(f)?;
    }
    f.flush()?;
    eprintln!(
        "{}",
        serde_json::json!({"width":width,"tested":aa.len()*bb.len(),"poles":poles,"overflow":overflow,
      "promoted":promoted,"multi":multi,"intervals":intervals,"pairs":pairs.len(),"hits":hits.len()})
    );

    Ok(hits)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn resume_and_signed_boundaries() {
        for (a, b) in [
            (vec![1, 0], vec![1, 0]),
            (vec![34, 51, 27, 5], vec![-1, 0, 0, 0, 0, 0, 0]),
        ] {
            let mut st = Columns::new(&a);
            for n in [32, 64, 128, 256, 512, 1000] {
                st.advance(&a, &b, n);
                assert_eq!((st.p.clone(), st.q.clone()), exact(&a, &b, n));
            }
        }
        let mut st = Columns::new(&[1]);
        st.q = I::from(-KEY);
        assert_eq!(st.bounds(2), Some((-3, 1)));
        st.q = I::zero();
        assert_eq!(st.bounds(1), None);
    }
}
