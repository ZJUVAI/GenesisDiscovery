//! A hidden direction until a known input first becomes nonzero.
//! All parameters except h are fixed. The output is coordinate zero.
use crate::observation_tree::{System, determinant, limits};
use expr::{Expr, Poly};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Delay {
    pub direction: Vec<String>,
    pub multiplier: String,
    pub omitted: usize,
    pub lag: usize,
}

fn unit(p: &Poly, allowed: &[String]) -> bool {
    p.num_terms() == 1
        && p.terms()
            .keys()
            .all(|m| m.powers().keys().all(|x| allowed.contains(x)))
}

fn apply(m: &[Vec<Poly>], v: &[Poly]) -> Option<Vec<Poly>> {
    m.iter()
        .map(|row| {
            row.iter().zip(v).try_fold(Poly::zero(), |s, (a, b)| {
                s.add(&a.mul(b, limits()).ok()?, limits()).ok()
            })
        })
        .collect()
}

fn at(p: &Poly, key: &str, value: Expr) -> Option<Poly> {
    Poly::from_expr(
        &p.to_expr().substitute(&[(key.into(), value)].into()),
        limits(),
    )
    .ok()
}

impl Delay {
    /// For first nonzero input at N >= r-2 the minimum is N + lag + 1.
    /// With zero input the initial column remains ambiguous forever.
    pub fn check(&self, s: &System) -> Option<()> {
        if !(1..=2).contains(&self.lag) {
            return None;
        }
        let (m, mut image) = self.initial(s)?;
        if self.lag == 2 {
            if !image[0].is_zero() {
                return None;
            }
            // A fresh symbol leaves the next input unconstrained.
            let next = m[0]
                .iter()
                .map(|p| {
                    let q = at(p, "h", Expr::var("next_input"))?;
                    at(&q, "n", expr::parse("n+1").ok()?)
                })
                .collect::<Option<Vec<_>>>()?;
            image = apply(&[next], &image)?;
        }
        let mut released = s.nonzero.clone();
        released.push("h".into());
        unit(&image[0], &released).then_some(())
    }

    fn initial(&self, s: &System) -> Option<(Vec<Vec<Poly>>, Vec<Poly>)> {
        let r = s.transition.len();
        let matrices = s.matrices(r)?;
        let h = String::from("h");
        if !s.parameters.contains(&h)
            || s.nonzero.contains(&h)
            || self.direction.len() != r
            || self.omitted >= r
        {
            return None;
        }
        let mut fixed = s.clone();
        fixed.parameters.retain(|x| x != &h);
        let v = self
            .direction
            .iter()
            .map(|x| fixed.poly(x, false))
            .collect::<Option<Vec<_>>>()?;
        let lambda = fixed.poly(&self.multiplier, false)?;
        if !v[0].is_zero() || !unit(&v[self.omitted], &s.nonzero) || !unit(&lambda, &s.nonzero) {
            return None;
        }
        // Images of all coordinate columns except the hidden pivot.
        let cols: Vec<_> = (0..r).filter(|j| *j != self.omitted).collect();
        let mut rows = vec![vec![]; r - 1];
        for j in cols {
            let mut x = vec![Poly::zero(); r];
            x[j] = Poly::one();
            rows[0].push(x[0].clone());
            for (row, m) in rows[1..].iter_mut().zip(&matrices) {
                x = apply(m, &x)?
                    .iter()
                    .map(|p| at(p, "h", Expr::int(0)))
                    .collect::<Option<_>>()?;
                row.push(x[0].clone());
            }
        }
        if !unit(
            &determinant(&rows, &(0..r - 1).collect::<Vec<_>>())?,
            &s.nonzero,
        ) {
            return None;
        }
        let m = s
            .transition
            .iter()
            .map(|row| {
                row.iter()
                    .map(|x| s.poly(x, true))
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Vec<_>>>()?;
        let image = apply(&m, &v)?;
        for (a, b) in image.iter().zip(&v) {
            if at(a, "h", Expr::int(0))? != lambda.mul(b, limits()).ok()? {
                return None;
            }
        }
        Some((m, image))
    }
}

/// Each step tests whether the output first separates the hidden line.
/// A zero test permits substitution in all later transitions.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub unit: String,
    pub test: String,
    pub eliminate: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Trace {
    pub direction: Vec<String>,
    pub omitted: usize,
    pub multiplier: String,
    pub steps: Vec<Step>,
    pub terminal: Vec<String>,
}

impl Trace {
    /// h, u, v, w, z are successive inputs. Only h must be nonzero.
    /// At the final zero branch every state difference must vanish.
    pub fn check(&self, s: &System) -> Option<()> {
        let names = ["h", "u", "v", "w", "z"];
        if !(1..=names.len()).contains(&self.steps.len())
            || s.parameters
                .iter()
                .any(|p| names[1..].contains(&p.as_str()))
            || self.terminal.len() != s.transition.len()
        {
            return None;
        }
        let line = Delay {
            direction: self.direction.clone(),
            omitted: self.omitted,
            multiplier: self.multiplier.clone(),
            lag: 1,
        };
        let (mut m, mut x) = line.initial(s)?;
        if m.iter()
            .flatten()
            .any(|p| p.to_expr().free_vars().contains("n"))
        {
            return None;
        }
        // Keep the transition input distinct from the first input h.
        for p in m.iter_mut().flatten() {
            *p = at(p, "h", Expr::var("fresh"))?;
        }
        let mut scope = s.clone();
        scope.nonzero.push("h".into());
        for (i, step) in self.steps.iter().enumerate() {
            if i > 0 {
                scope.parameters.push(names[i].into());
                let a = m
                    .iter()
                    .map(|row| {
                        row.iter()
                            .map(|p| at(p, "fresh", Expr::var(names[i])))
                            .collect::<Option<Vec<_>>>()
                    })
                    .collect::<Option<Vec<_>>>()?;
                x = apply(&a, &x)?;
            }
            let scale = scope.poly(&step.unit, false)?;
            let test = scope.poly(&step.test, false)?;
            if !unit(&scale, &scope.nonzero) || test.mul(&scale, limits()).ok()? != x[0] {
                return None;
            }
            if i + 1 == self.steps.len() {
                if step.eliminate.is_some() {
                    return None;
                }
                for (component, q) in x.iter().zip(&self.terminal) {
                    if &test.mul(&scope.poly(q, false)?, limits()).ok()? != component {
                        return None;
                    }
                }
            } else if let Some(key) = &step.eliminate {
                if key == "h" || !scope.parameters.contains(key) {
                    return None;
                }
                let rhs = Poly::var(key).sub(&test, limits()).ok()?.to_expr();
                if rhs.free_vars().contains(key) {
                    return None;
                }
                for p in x.iter_mut().chain(m.iter_mut().flatten()) {
                    *p = at(p, key, rhs.clone())?;
                }
                scope.parameters.retain(|p| p != key);
            } else if !test.is_zero() {
                return None;
            }
        }
        Some(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn delay_checks_the_entire_time_domain() {
        let mut s = System {
            parameters: vec!["h".into()],
            nonzero: vec![],
            transition: vec![vec!["1".into(), "h".into()], vec!["0".into(), "1".into()]],
        };
        let p = Delay {
            direction: vec!["0".into(), "1".into()],
            omitted: 1,
            multiplier: "1".into(),
            lag: 1,
        };
        assert_eq!(p.check(&s), Some(()));
        for bad in ["n*h", "h*(h-1)", "0", "n", "1"] {
            s.transition[0][1] = bad.into();
            assert_eq!(p.check(&s), None);
        }
        s.transition[0][1] = "h".into();
        s.transition[1][1] = "1+n*(n-1)*(n-2)".into();
        assert_eq!(p.check(&s), None);
    }

    #[test]
    fn delay_requires_independent_initial_observations() {
        let mut s = System {
            parameters: vec!["h".into()],
            nonzero: vec![],
            transition: [["1", "0", "h"], ["0", "1", "0"], ["0", "0", "1"]]
                .map(|r| r.map(String::from).to_vec())
                .to_vec(),
        };
        let p = Delay {
            direction: vec!["0".into(), "0".into(), "1".into()],
            omitted: 2,
            multiplier: "1".into(),
            lag: 1,
        };
        assert_eq!(p.check(&s), None);
        s.transition[0][1] = "1".into();
        assert_eq!(p.check(&s), Some(()));
    }
}
