//! Cylindrical sign decomposition over the reals.
//!
//! Over each base cell, insert one polynomial into the sign table of the
//! remaining polynomials, its derivative and signed pseudo-remainders.
//! The derivative fixes monotonicity on every open sector. The remainders
//! determine values at sections. Refine the base whenever a coefficient
//! sign is missing. No generic-position or square-free assumption is needed.
use crate::{Monomial, Poly, PolyLimits};
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

const LIMITS: PolyLimits = PolyLimits {
    max_degree: 32,
    max_monomials: 512,
};
type Univariate = Vec<Poly>;
type Row = Vec<i8>;
type Table = Vec<Row>;
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Cells {
    Point(Vec<i8>),
    Stack(Vec<Cells>),
}
impl Cells {
    pub fn count(&self) -> usize {
        match self {
            Self::Point(_) => 1,
            Self::Stack(v) => v.iter().map(Self::count).sum(),
        }
    }
    fn lift(&self, op: &mut impl FnMut(&[i8]) -> Option<Table>) -> Option<Self> {
        Some(Self::Stack(match self {
            Self::Point(signs) => op(signs)?.into_iter().map(Self::Point).collect(),
            Self::Stack(v) => v.iter().map(|c| c.lift(op)).collect::<Option<_>>()?,
        }))
    }
}
fn sign(q: &Q) -> i8 {
    if q.is_zero() {
        0
    } else if q.is_negative() {
        -1
    } else {
        1
    }
}
fn coefficients(p: &Poly, x: &str) -> Option<Univariate> {
    if p.degree() > LIMITS.max_degree || p.num_terms() > LIMITS.max_monomials {
        return None;
    }
    let mut c = vec![BTreeMap::new(); p.degree() as usize + 1];
    for (m, q) in p.terms() {
        if q.numer().bits() > 4096 || q.denom().bits() > 4096 {
            return None;
        }
        let mut powers = m.powers().clone();
        let k = powers.remove(x).unwrap_or_default() as usize;
        c[k].insert(Monomial::from_powers(powers), q.clone());
    }
    Some(c.into_iter().map(Poly::from_terms).collect())
}
struct Fiber<'a> {
    base: &'a [Poly],
    signs: &'a [i8],
    missing: Option<Poly>,
    fuel: &'a mut usize,
}
impl Fiber<'_> {
    fn coefficient(&mut self, p: &Poly) -> Option<i8> {
        if let Some(c) = p.as_constant() {
            return Some(sign(&c));
        }
        if let Some(i) = self.base.iter().position(|q| q == p) {
            return self.signs.get(i).copied();
        }
        self.missing = Some(p.clone());
        None
    }
    fn specialize(&mut self, p: &mut Univariate) -> Option<i8> {
        while let Some(c) = p.last() {
            let s = self.coefficient(c)?;
            if s != 0 {
                return Some(s);
            }
            p.pop();
        }
        Some(0)
    }
    // The multiplier is positive on the entire base cell.
    fn remainder(&mut self, p: &Univariate, q: &Univariate, s: i8) -> Option<Univariate> {
        let mut r = p.clone();
        let lead = if s < 0 {
            q.last()?.neg()
        } else {
            q.last()?.clone()
        };
        while r.len() >= q.len() {
            *self.fuel = self.fuel.checked_sub(r.len())?;
            let offset = r.len() - q.len();
            let a = if s < 0 {
                r.last()?.neg()
            } else {
                r.last()?.clone()
            };
            r.pop();
            for (j, c) in r.iter_mut().enumerate() {
                let mut value = c.mul(&lead, LIMITS).ok()?;
                if j >= offset {
                    value = value
                        .sub(&a.mul(&q[j - offset], LIMITS).ok()?, LIMITS)
                        .ok()?
                }
                if value
                    .terms()
                    .values()
                    .any(|q| q.numer().bits() > 4096 || q.denom().bits() > 4096)
                {
                    return None;
                }
                *c = value;
            }
            self.specialize(&mut r)?;
        }
        Some(r)
    }
    fn line(&mut self, list: Vec<Univariate>, depth: usize) -> Option<Table> {
        if depth > 64 || list.len() > 256 {
            return None;
        }
        *self.fuel = self.fuel.checked_sub(list.len() + 1)?;
        // A constant on the fiber has no sections. Scalar multiples share
        // one column. Restore their signs and the requested order on return.
        let mut columns = Vec::new();
        let mut indices = Vec::new();
        let mut signs = Vec::new();
        for mut p in list {
            let s = self.specialize(&mut p)?;
            if p.len() < 2 {
                indices.push((None, s));
                continue;
            }
            let mut factor = 1;
            let mut leading = s;
            if let Some(c) = p.last()?.as_constant() {
                let scale = c.recip();
                for v in &mut p {
                    *v = v.scale(&scale)
                }
                factor = s;
                leading = 1;
            }
            let index = intern(&mut columns, p);
            if index == signs.len() {
                signs.push(leading)
            }
            indices.push((Some(index), factor));
        }
        let rows = if columns.is_empty() {
            vec![vec![]]
        } else {
            self.insert(columns, signs, depth)?
        };
        *self.fuel = self
            .fuel
            .checked_sub(rows.len().checked_mul(indices.len())?)?;
        Some(
            rows.into_iter()
                .map(|row| {
                    indices
                        .iter()
                        .map(|(i, k)| i.map_or(*k, |j| row[j] * k))
                        .collect()
                })
                .collect(),
        )
    }
    fn insert(&mut self, mut list: Vec<Univariate>, signs: Row, depth: usize) -> Option<Table> {
        if list.len() > 96 {
            return None;
        }
        let i = (0..list.len()).max_by_key(|i| list[*i].len())?;
        let p = list.remove(i);
        let mut leads = signs;
        let right = leads.remove(i);
        let left = if p.len().is_multiple_of(2) {
            -right
        } else {
            right
        };
        let keep = list.len();
        let derivative: Univariate = p
            .iter()
            .enumerate()
            .skip(1)
            .map(|(k, c)| c.scale(&Q::from_integer(k.into())))
            .collect();
        let mut helper = list.clone();
        let di = intern(&mut helper, derivative);
        let mut roots = Vec::new();
        for (j, q) in list.iter().enumerate() {
            if q.len() > 1 {
                roots.push((j, leads[j]))
            }
        }
        if helper[di].len() > 1 && !roots.iter().any(|(j, _)| *j == di) {
            roots.push((di, right))
        }
        let mut residues = vec![];
        for &(j, s) in &roots {
            let rem = self.remainder(&p, &helper[j], s)?;
            residues.push((j, intern(&mut helper, rem)));
        }
        let rows = self.line(helper, depth + 1)?;
        // Drop sections belonging only to auxiliary remainders. They do
        // not separate sectors of the derivative and retained polynomials.
        let mut sections = vec![];
        for j in (1..rows.len()).step_by(2) {
            if let Some((_, r)) = residues.iter().find(|(k, _)| rows[j][*k] == 0) {
                sections.push((j, rows[j][*r]));
            }
        }
        let mut out = vec![];
        let mut prev = left;
        let mut sector = 0;
        for &(j, next) in sections.iter().chain([(rows.len(), right)].iter()) {
            let row = &rows[sector];
            if row[di] == 0 || prev == 0 && next == 0 {
                return None;
            }
            let mut put = |row: &Row, s: i8| {
                let mut v = row[..keep].to_vec();
                v.insert(i, s);
                out.push(v)
            };
            let start = if prev == 0 { next } else { prev };
            if sector == 0
                || rows[sector - 1][..keep]
                    .iter()
                    .enumerate()
                    .any(|(k, s)| *s == 0 && list[k].len() > 1)
                || prev == 0
            {
                put(row, start)
            }
            if prev * next < 0 {
                put(row, 0);
                put(row, next)
            }
            if j < rows.len() {
                let retained = (0..keep).any(|k| list[k].len() > 1 && rows[j][k] == 0);
                if retained || next == 0 {
                    put(&rows[j], next)
                }
            }
            prev = next;
            sector = j + 1;
        }
        *self.fuel = self.fuel.checked_sub(out.len())?;
        Some(out)
    }
}
fn intern(v: &mut Vec<Univariate>, p: Univariate) -> usize {
    if let Some(i) = v.iter().position(|q| *q == p) {
        return i;
    }
    v.push(p);
    v.len() - 1
}

struct Capture {
    dimension: usize,
    base: Option<(Vec<Poly>, Cells)>,
}
fn build(vars: &[String], ps: &[Poly], fuel: &mut usize, capture: &mut Capture) -> Option<Cells> {
    let cells = stack(vars, ps, fuel, capture)?;
    if capture.dimension == vars.len() {
        capture.base = Some((ps.to_vec(), cells.clone()))
    }
    Some(cells)
}
fn stack(vars: &[String], ps: &[Poly], fuel: &mut usize, capture: &mut Capture) -> Option<Cells> {
    let Some((x, rest)) = vars.split_last() else {
        return Some(Cells::Point(
            ps.iter()
                .map(|p| Some(sign(&p.as_constant()?)))
                .collect::<Option<_>>()?,
        ));
    };
    let family = ps
        .iter()
        .map(|p| coefficients(p, x))
        .collect::<Option<Vec<_>>>()?;
    let mut base = vec![];
    for _ in 0..96 {
        *fuel = fuel.checked_sub(1)?;
        let cells = build(rest, &base, fuel, capture)?;
        let mut missing = None;
        let result = cells.lift(&mut |signs| {
            let mut fiber = Fiber {
                base: &base,
                signs,
                missing: None,
                fuel,
            };
            let rows = fiber.line(family.clone(), 0);
            missing = fiber.missing;
            rows
        });
        if let Some(p) = missing {
            base.push(p)
        } else {
            return result;
        }
    }
    None
}
/// A stack starts and ends with an open sector. Odd children are sections.
pub fn decompose(vars: &[String], ps: &[Poly]) -> Option<Cells> {
    if vars.len() > 12
        || ps.len() > 64
        || vars.iter().collect::<std::collections::BTreeSet<_>>().len() != vars.len()
    {
        return None;
    }
    build(
        vars,
        ps,
        &mut 250_000,
        &mut Capture {
            dimension: usize::MAX,
            base: None,
        },
    )
}

/// A projection retains the signs at the prefix of free variables.
pub struct Projection {
    pub polynomials: Vec<Poly>,
    pub base: Cells,
    pub lifted: Cells,
}
pub fn project(vars: &[String], ps: &[Poly], dimension: usize) -> Option<Projection> {
    if dimension > vars.len()
        || vars.len() > 12
        || ps.len() > 64
        || vars.iter().collect::<std::collections::BTreeSet<_>>().len() != vars.len()
    {
        return None;
    }
    let mut capture = Capture {
        dimension,
        base: None,
    };
    let lifted = build(vars, ps, &mut 250_000, &mut capture)?;
    let (polynomials, base) = capture.base?;
    Some(Projection {
        polynomials,
        base,
        lifted,
    })
}
