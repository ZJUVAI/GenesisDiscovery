//! A finite partition for the minimum length of an observed prefix.
//! The first nonzero reduced determinant fixes the answer on each branch.
use expr::{Expr, Poly, PolyLimits, parse};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct System {
    pub parameters: Vec<String>,
    pub nonzero: Vec<String>,
    pub transition: Vec<Vec<String>>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Branch {
    pub quotients: Vec<String>,
    pub unit: String,
    pub test: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Tree {
    pub branches: Vec<Branch>,
}

pub fn limits() -> PolyLimits {
    PolyLimits {
        max_degree: 24,
        max_monomials: 1024,
    }
}
impl System {
    pub(crate) fn poly(&self, text: &str, index: bool) -> Option<Poly> {
        if text.len() > 2048 {
            return None;
        }
        let f = parse(text).ok()?;
        if f.free_vars()
            .iter()
            .any(|x| !(self.parameters.contains(x) || index && x == "n"))
        {
            return None;
        }
        let p = Poly::from_expr(&f, limits()).ok()?;
        p.terms()
            .values()
            .all(|v| v.numer().bits() <= 256 && v.denom().bits() <= 256)
            .then_some(p)
    }
    pub fn matrices(&self, length: usize) -> Option<Vec<Vec<Vec<Poly>>>> {
        let r = self.transition.len();
        if !(2..=4).contains(&r)
            || !(r..=7).contains(&length)
            || self.transition.iter().any(|row| row.len() != r)
            || self.parameters.len() > 5
            || self.nonzero.len() > 5
            || self
                .parameters
                .iter()
                .any(|x| x == "n" || x.len() != 1 || !x.as_bytes()[0].is_ascii_lowercase())
            || self.nonzero.iter().any(|x| !self.parameters.contains(x))
        {
            return None;
        }
        let mut out = vec![];
        for n in 0..length - 1 {
            let mut matrix = vec![];
            for row in &self.transition {
                let mut v = vec![];
                for text in row {
                    let p = self.poly(text, true)?;
                    if p.degree() > 4 {
                        return None;
                    }
                    let f = p
                        .to_expr()
                        .substitute(&[("n".into(), Expr::int(n as i64))].into());
                    v.push(Poly::from_expr(&f, limits()).ok()?);
                }
                matrix.push(v);
            }
            out.push(matrix);
        }
        Some(out)
    }
}

pub(crate) fn determinant(rows: &[Vec<Poly>], cols: &[usize]) -> Option<Poly> {
    let Some((first, rest)) = rows.split_first() else {
        return Some(Poly::one());
    };
    let mut value = Poly::zero();
    for (j, &col) in cols.iter().enumerate() {
        let mut smaller = cols.to_vec();
        smaller.remove(j);
        let product = first[col]
            .mul(&determinant(rest, &smaller)?, limits())
            .ok()?;
        value = if j % 2 == 0 {
            value.add(&product, limits())
        } else {
            value.sub(&product, limits())
        }
        .ok()?;
    }
    Some(value)
}

impl Tree {
    pub fn check(&self, s: &System) -> Option<()> {
        let r = s.transition.len();
        if !(1..=6).contains(&self.branches.len()) || !(2..=4).contains(&r) {
            return None;
        }
        let matrices = s.matrices(r - 1 + self.branches.len())?;
        let mut rows = vec![];
        let mut previous: Vec<Poly> = vec![];
        for i in 0..=matrices.len() {
            let mut v = vec![Poly::zero(); r];
            v[0] = Poly::one();
            for m in matrices[..i].iter().rev() {
                let mut next = vec![Poly::zero(); r];
                for (a, row) in v.iter().zip(m) {
                    for (dst, b) in next.iter_mut().zip(row) {
                        *dst = dst.add(&a.mul(b, limits()).ok()?, limits()).ok()?;
                    }
                }
                v = next;
            }
            rows.push(v);
            if i + 1 < r {
                continue;
            }
            let branch = &self.branches[i + 1 - r];
            let mut residual = determinant(&rows, &(0..r).collect::<Vec<_>>())?;
            rows.pop();
            if branch.quotients.len() != previous.len() {
                return None;
            }
            for (q, p) in branch.quotients.iter().zip(&previous) {
                residual = residual
                    .sub(&s.poly(q, false)?.mul(p, limits()).ok()?, limits())
                    .ok()?;
            }
            let unit = s.poly(&branch.unit, false)?;
            if unit.num_terms() != 1
                || unit
                    .terms()
                    .keys()
                    .any(|m| m.powers().keys().any(|x| !s.nonzero.contains(x)))
            {
                return None;
            }
            let test = s.poly(&branch.test, false)?;
            if unit.mul(&test, limits()).ok()? != residual {
                return None;
            }
            previous.push(test);
        }
        // Earlier determinants vanish when their tests vanish. The final
        // nonzero constant guarantees an independent last observation.
        let last = previous.last()?;
        (!last.is_zero() && last.degree() == 0).then_some(())
    }
}
