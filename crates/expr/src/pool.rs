//! Search-local sharing. Keep the original AST for replay and diagnostics.
use crate::{Expr, Poly, PolyLimits};
use num_rational::BigRational;
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    Scalar,
    Vector(usize),
    Matrix(usize, usize),
    Binder,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Node {
    Number(BigRational),
    Variable(String),
    Neg(usize),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Div(usize, usize),
    Pow(usize, usize),
    Call(String, Vec<usize>),
}

/// Intern syntax only. A polynomial cache cannot supply a denominator guard.
/// Each pool has one immutable resource budget and no assumption-dependent facts.
pub struct ExpressionPool {
    limits: PolyLimits,
    ids: HashMap<Node, usize>,
    normalized: HashMap<usize, Option<Arc<Poly>>>,
}

impl ExpressionPool {
    pub fn new(limits: PolyLimits) -> Self {
        Self {
            limits,
            ids: HashMap::new(),
            normalized: HashMap::new(),
        }
    }

    fn intern(&mut self, e: &Expr) -> usize {
        let key = match e {
            Expr::Num(n) => Node::Number(n.clone()),
            Expr::Var(x) => Node::Variable(x.clone()),
            Expr::Neg(x) => Node::Neg(self.intern(x)),
            Expr::Add(a, b) => Node::Add(self.intern(a), self.intern(b)),
            Expr::Sub(a, b) => Node::Sub(self.intern(a), self.intern(b)),
            Expr::Mul(a, b) => Node::Mul(self.intern(a), self.intern(b)),
            Expr::Div(a, b) => Node::Div(self.intern(a), self.intern(b)),
            Expr::Pow(a, b) => Node::Pow(self.intern(a), self.intern(b)),
            Expr::Call(f, args) => {
                Node::Call(f.clone(), args.iter().map(|a| self.intern(a)).collect())
            }
        };
        let next = self.ids.len();
        *self.ids.entry(key).or_insert(next)
    }

    pub fn unique_nodes(&self) -> usize {
        self.ids.len()
    }

    /// Reject unsupported shapes before polynomial lowering.
    pub fn polynomial(&mut self, e: &Expr, shape: Shape) -> Result<Option<Arc<Poly>>, Shape> {
        if shape != Shape::Scalar {
            return Err(shape);
        }
        let id = self.intern(e);
        Ok(self
            .normalized
            .entry(id)
            .or_insert_with(|| Poly::from_expr(e, self.limits).ok().map(Arc::new))
            .clone())
    }
}
