//! Locate a full window and synthesize examples that delay it.
use expr::Poly;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::{
    observation_tree::{System, limits},
    window::Window,
};

type Matrix = Vec<Vec<Q>>;
fn forward(m: &[Matrix], r: usize) -> Option<Matrix> {
    let mut t: Matrix = (0..r)
        .map(|i| {
            (0..r)
                .map(|j| if i == j { Q::one() } else { Q::zero() })
                .collect()
        })
        .collect();
    let mut rows = vec![t[0].clone()];
    for a in m {
        t = a
            .iter()
            .map(|row| {
                (0..r)
                    .map(|j| row.iter().zip(&t).map(|(u, b)| u * &b[j]).sum())
                    .collect()
            })
            .collect();
        rows.push(t[0].clone());
    }
    Some(rows)
}

pub fn search(s: &System) -> Option<Window> {
    let r = s.transition.len();
    if !s.parameters.is_empty() {
        return None;
    }
    s.matrices(r)?;
    let a = s
        .transition
        .iter()
        .map(|row| {
            row.iter()
                .map(|x| Poly::from_expr(&expr::parse(x).ok()?, limits()).ok())
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()?;
    let d = a.iter().flatten().map(|p| p.degree() as usize).max()?;
    let bound = |k: usize| d * k * (k - 1) / 2;
    let m = (0..bound(r) + r - 1)
        .map(|n| {
            let env = [("n".to_string(), Q::from_integer(n.into()))].into();
            a.iter()
                .map(|row| {
                    row.iter()
                        .map(|p| p.eval_rational(&env))
                        .collect::<Option<Vec<_>>>()
                })
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()?;
    for k in (1..=r).rev() {
        for j in 0..=bound(k) {
            if algebra::rank(forward(&m[j..j + k - 1], r)?)? != k {
                continue;
            }
            let rows = forward(&m[..j + k - 1], r)?;
            let rank = algebra::rank(rows.clone())?;
            let mut count = rows.len();
            while count > 1 && algebra::rank(rows[..count - 1].to_vec())? == rank {
                count -= 1;
            }
            let w = Window {
                width: k,
                start: j,
                rank,
                count,
            };
            return w.check(s).map(|()| w);
        }
    }
    None
}

pub fn synthesize(d: u32) -> Option<System> {
    if !(1..=4).contains(&d) {
        return None;
    }
    let n = Poly::var("n");
    let p = n.pow(d, limits()).ok()?;
    let next = n.add(&Poly::one(), limits()).ok()?.pow(d, limits()).ok()?;
    let f = (0..3 * d).try_fold(Poly::one(), |q, i| {
        q.mul(&n.sub(&Poly::from_i64(i.into()), limits()).ok()?, limits())
            .ok()
    })?;
    let (l, r) = algebra::divide(&f, &next, limits())?;
    for t in 0..=3 * d {
        let shift = Poly::from_i64(t.into());
        let q = l.add(&shift, limits()).ok()?;
        if (0..3 * d).any(|i| {
            q.eval_rational(&[("n".into(), Q::from_integer(i.into()))].into())
                .is_none_or(|v| v.is_zero())
        }) {
            continue;
        }
        let (b, a) = algebra::divide(&q, &p, limits())?;
        let c = r.sub(&shift.mul(&next, limits()).ok()?, limits()).ok()?;
        let text = |v: Poly| v.to_expr().to_string();
        return Some(System {
            parameters: vec![],
            nonzero: vec![],
            transition: vec![
                vec!["1".into(), text(p), "1".into()],
                vec!["0".into(), text(a), text(b.neg())],
                vec!["0".into(), text(c), "0".into()],
            ],
        });
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn three_state_examples_reach_the_degree_bound() -> crate::Result<()> {
        for d in 1..=4 {
            let s = synthesize(d).ok_or("construction failed")?;
            let mut w = search(&s).ok_or("search failed")?;
            assert_eq!(
                (w.count, w.rank, w.start),
                (3 * d as usize + 3, 3, 3 * d as usize)
            );
            w.count -= 1;
            assert!(w.check(&s).is_none());
        }
        Ok(())
    }

    #[test]
    fn a_full_later_window_does_not_restore_an_erased_state() -> crate::Result<()> {
        let s = System {
            parameters: vec![],
            nonzero: vec![],
            transition: vec![vec!["1".into(), "n".into()], vec!["0".into(), "0".into()]],
        };
        let mut w = search(&s).ok_or("search failed")?;
        assert_eq!((w.count, w.rank, w.start, w.width), (1, 1, 1, 2));
        w.rank = 2;
        assert!(w.check(&s).is_none());
        Ok(())
    }

    #[test]
    fn dependence_must_hold_as_a_polynomial() -> crate::Result<()> {
        let mut s = System {
            parameters: vec![],
            nonzero: vec![],
            transition: vec![vec!["1".into(), "0".into()], vec!["0".into(), "1".into()]],
        };
        let w = search(&s).ok_or("search failed")?;
        assert_eq!(w.width, 1);
        s.transition[0][1] = "n*(n-1)*(n-2)*(n-3)".into();
        assert!(w.check(&s).is_none());
        assert_eq!(search(&s).ok_or("search failed")?.count, 6);
        Ok(())
    }
}
