//! Coordinate semantics for complex numbers, finite real vectors and matrices.
use crate::{
    Expr, RelOp,
    analysis::Map,
    logic::{Context, Formula as F, Lower, Sort, Statement},
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Object {
    Scalar(Expr),
    Symbol(String),
    Complex(Expr, Expr),
    Vector(Vec<Expr>),
    Matrix(Vec<Vec<Expr>>),
    Add(Box<Self>, Box<Self>),
    Mul(Box<Self>, Box<Self>),
    Scale(Expr, Box<Self>),
    Transpose(Box<Self>),
    Conjugate(Box<Self>),
    Dot(Box<Self>, Box<Self>),
    Apply(Map, Expr),
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Identity {
    pub variables: Vec<(String, Sort)>,
    pub assumptions: Vec<F>,
    pub lhs: Object,
    pub rhs: Object,
}
#[derive(Clone)]
struct Value {
    sort: Sort,
    data: Vec<Expr>,
}
fn width(sort: Sort) -> Option<usize> {
    let n = match sort {
        Sort::Complex => 2,
        Sort::Vector(n) => n,
        Sort::Matrix(r, c) => r.checked_mul(c)?,
        Sort::Function => return None,
        _ => 1,
    };
    (1..=256).contains(&n).then_some(n)
}
fn sum(xs: impl Iterator<Item = Expr>) -> Option<Expr> {
    xs.reduce(Expr::mk_add)
}
fn dot(a: &[Expr], b: &[Expr]) -> Option<Expr> {
    if a.len() != b.len() {
        return None;
    }
    sum(a
        .iter()
        .zip(b)
        .map(|(x, y)| Expr::mk_mul(x.clone(), y.clone())))
}
impl Value {
    fn mul(self, b: Self) -> Option<Self> {
        use Sort::*;
        let (sort, data) = match (self.sort, b.sort) {
            (Real, Real) => (
                Real,
                vec![Expr::mk_mul(self.data[0].clone(), b.data[0].clone())],
            ),
            (Complex, Complex) => {
                let m = |i: usize, j: usize| Expr::mk_mul(self.data[i].clone(), b.data[j].clone());
                (
                    Complex,
                    vec![
                        Expr::mk_sub(m(0, 0), m(1, 1)),
                        Expr::mk_add(m(0, 1), m(1, 0)),
                    ],
                )
            }
            (Matrix(r, k), Vector(n)) if k == n => (
                Vector(r),
                self.data
                    .chunks_exact(k)
                    .map(|a| dot(a, &b.data))
                    .collect::<Option<_>>()?,
            ),
            (Matrix(r, k), Matrix(n, c)) if k == n => {
                width(Matrix(r, c))?;
                let mut out = vec![];
                for row in self.data.chunks_exact(k) {
                    for j in 0..c {
                        out.push(sum(row.iter().enumerate().map(|(i, x)| {
                            Expr::mk_mul(x.clone(), b.data[i * c + j].clone())
                        }))?)
                    }
                }
                (Matrix(r, c), out)
            }
            _ => return None,
        };
        Some(Self { sort, data })
    }
}
struct Env {
    scalars: Context,
    variables: Vec<(String, Sort)>,
    symbols: BTreeMap<String, Value>,
    guards: Vec<F>,
    fuel: usize,
}
impl Env {
    fn value(&mut self, obj: &Object, depth: usize) -> Option<Value> {
        use Object::*;
        if depth > 48 {
            return None;
        }
        let literal = |sort, data| Value { sort, data };
        let result = match obj {
            Symbol(name) => self.symbols.get(name)?.clone(),
            Scalar(x) => literal(Sort::Real, vec![x.clone()]),
            Complex(a, b) => literal(Sort::Complex, vec![a.clone(), b.clone()]),
            Vector(v) => literal(Sort::Vector(v.len()), v.clone()),
            Matrix(v) => {
                let c = v.first()?.len();
                if v.iter().any(|row| row.len() != c) {
                    return None;
                }
                literal(
                    Sort::Matrix(v.len(), c),
                    v.iter().flatten().cloned().collect(),
                )
            }
            Apply(f, x) => {
                let applied = f.apply(&self.scalars, x)?;
                self.guards.extend(applied.obligations);
                literal(Sort::Real, vec![applied.value])
            }
            Scale(x, a) => {
                self.scalars.infer(x)?;
                let a = self.value(a, depth + 1)?;
                literal(
                    a.sort,
                    a.data
                        .into_iter()
                        .map(|e| Expr::mk_mul(x.clone(), e))
                        .collect(),
                )
            }
            Add(a, b) => {
                let a = self.value(a, depth + 1)?;
                let b = self.value(b, depth + 1)?;
                if a.sort != b.sort {
                    return None;
                }
                literal(
                    a.sort,
                    a.data
                        .into_iter()
                        .zip(b.data)
                        .map(|(x, y)| Expr::mk_add(x, y))
                        .collect(),
                )
            }
            Mul(a, b) => self.value(a, depth + 1)?.mul(self.value(b, depth + 1)?)?,
            Dot(a, b) => {
                let a = self.value(a, depth + 1)?;
                let b = self.value(b, depth + 1)?;
                if !matches!(a.sort, Sort::Vector(_)) || a.sort != b.sort {
                    return None;
                }
                literal(Sort::Real, vec![dot(&a.data, &b.data)?])
            }
            Conjugate(a) => {
                let mut a = self.value(a, depth + 1)?;
                if a.sort != Sort::Complex {
                    return None;
                }
                a.data[1] = Expr::mk_neg(a.data[1].clone());
                a
            }
            Transpose(a) => {
                let a = self.value(a, depth + 1)?;
                let Sort::Matrix(r, c) = a.sort else {
                    return None;
                };
                literal(
                    Sort::Matrix(c, r),
                    (0..r * c)
                        .map(|i| a.data[i % r * c + i / r].clone())
                        .collect(),
                )
            }
        };
        if width(result.sort)? != result.data.len() {
            return None;
        }
        let mut size = crate::Forms::default();
        for x in &result.data {
            self.scalars.infer(x)?;
            size.include(x);
        }
        self.fuel = self.fuel.checked_sub(size.nodes)?;
        Some(result)
    }
}
impl Lower for Identity {
    fn statement(&self) -> Option<Statement> {
        let mut env = Env {
            scalars: Context::default(),
            variables: vec![],
            symbols: BTreeMap::new(),
            guards: vec![],
            fuel: 65536,
        };
        for (i, (name, sort)) in self.variables.iter().enumerate() {
            if name.is_empty() || name.starts_with(['#', '@']) || env.symbols.contains_key(name) {
                return None;
            }
            let scalar = Sort::Real.accepts(*sort);
            let mut data = vec![];
            for j in 0..width(*sort)? {
                let x = if scalar {
                    name.clone()
                } else {
                    format!("@{i}_{j}")
                };
                let ty = if scalar { *sort } else { Sort::Real };
                env.scalars = env.scalars.declare(&x, ty)?;
                data.push(Expr::var(&x));
                env.variables.push((x, ty));
            }
            env.symbols.insert(
                name.clone(),
                Value {
                    sort: if scalar { Sort::Real } else { *sort },
                    data,
                },
            );
        }
        let a = env.value(&self.lhs, 0)?;
        let b = env.value(&self.rhs, 0)?;
        if a.sort != b.sort {
            return None;
        }
        env.guards.extend(
            a.data
                .into_iter()
                .zip(b.data)
                .map(|(x, y)| F::atom(x, RelOp::Eq, y)),
        );
        let s = Statement {
            variables: env.variables,
            assumptions: self.assumptions.clone(),
            goal: F::conjunction(env.guards),
        };
        s.context()?;
        Some(s)
    }
}

/// A symmetric polynomial matrix evaluated at an isolated real root.
/// The statement is nonnegativity of the quadratic form for every vector.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Gram {
    pub polynomial: Vec<num_rational::BigRational>,
    pub lo: num_rational::BigRational,
    pub hi: num_rational::BigRational,
    pub entries: Vec<Vec<Vec<num_rational::BigRational>>>,
}
impl Gram {
    pub fn coefficient(c: &[num_rational::BigRational]) -> Option<Expr> {
        if c.len() > 25
            || c.iter()
                .any(|q| q.numer().bits() > 4096 || q.denom().bits() > 4096)
        {
            return None;
        }
        let mut p = crate::Poly::zero();
        let lim = crate::PolyLimits::default();
        for q in c.iter().rev() {
            p = p
                .mul(&crate::Poly::var("alpha"), lim)
                .ok()?
                .add(&crate::Poly::constant(q.clone()), lim)
                .ok()?
        }
        Some(p.to_expr())
    }
    pub fn axis(i: usize) -> Expr {
        Expr::var(format!("u{i}"))
    }
}
impl Lower for Gram {
    fn statement(&self) -> Option<Statement> {
        let n = self.entries.len();
        if n == 0 || n > 16 || self.entries.iter().any(|row| row.len() != n) {
            return None;
        }
        crate::Algebraic::isolate(self.polynomial.clone(), self.lo.clone(), self.hi.clone())?;
        let mut terms = vec![];
        let mut assumptions = vec![
            F::atom(
                Self::coefficient(&self.polynomial)?,
                RelOp::Eq,
                Expr::int(0),
            ),
            F::atom(Expr::var("alpha"), RelOp::Gt, Expr::Num(self.lo.clone())),
            F::atom(Expr::var("alpha"), RelOp::Lt, Expr::Num(self.hi.clone())),
        ];
        let mut variables = vec![("alpha".into(), Sort::Real)];
        for (i, row) in self.entries.iter().enumerate() {
            variables.push((format!("u{i}"), Sort::Real));
            for (j, c) in row.iter().enumerate() {
                if i > j && *c != self.entries[j][i] {
                    return None;
                }
                terms.push(Expr::mk_mul(
                    Self::coefficient(c)?,
                    Expr::mk_mul(Self::axis(i), Self::axis(j)),
                ));
            }
        }
        while terms.len() > 1 {
            terms = terms
                .chunks(2)
                .map(|v| match v {
                    [a, b] => Expr::mk_add(a.clone(), b.clone()),
                    _ => v[0].clone(),
                })
                .collect()
        }
        let s = Statement {
            variables,
            assumptions: std::mem::take(&mut assumptions),
            goal: F::atom(terms.pop()?, RelOp::Ge, Expr::int(0)),
        };
        s.context()?;
        Some(s)
    }
}
