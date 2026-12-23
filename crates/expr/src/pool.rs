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

#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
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

    pub(crate) fn intern(&mut self, e: &Expr) -> usize {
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

/// Flat wire format for scoped atoms. Use deterministic postorder indices.
/// Validate the expansion budget before allocating either expression tree.
pub(crate) mod wire {
    use super::*;
    use crate::{RelOp, Relation};
    use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error};
    #[derive(Serialize, Deserialize)]
    struct Atom {
        nodes: Vec<Node>,
        lhs: usize,
        op: RelOp,
        rhs: usize,
    }
    pub fn serialize<S: Serializer>(r: &Relation, s: S) -> Result<S::Ok, S::Error> {
        let mut pool = ExpressionPool::new(PolyLimits::default());
        let lhs = pool.intern(&r.lhs);
        let rhs = pool.intern(&r.rhs);
        let mut pairs: Vec<_> = pool.ids.into_iter().collect();
        pairs.sort_unstable_by_key(|(_, id)| *id);
        Atom {
            nodes: pairs.into_iter().map(|(n, _)| n).collect(),
            lhs,
            op: r.op,
            rhs,
        }
        .serialize(s)
    }
    impl Atom {
        fn tree(&self, i: usize, parent: usize, depth: usize, budget: &mut usize) -> Option<Expr> {
            if i >= parent || depth > 128 {
                return None;
            }
            *budget = budget.checked_sub(1)?;
            let mut child = |j| self.tree(j, i, depth + 1, budget);
            use Node::*;
            Some(match self.nodes.get(i)? {
                Number(q) => Expr::Num(q.clone()),
                Variable(x) => Expr::var(x),
                Neg(a) => Expr::mk_neg(child(*a)?),
                Add(a, b) => Expr::mk_add(child(*a)?, child(*b)?),
                Sub(a, b) => Expr::mk_sub(child(*a)?, child(*b)?),
                Mul(a, b) => Expr::mk_mul(child(*a)?, child(*b)?),
                Div(a, b) => Expr::mk_div(child(*a)?, child(*b)?),
                Pow(a, b) => Expr::mk_pow(child(*a)?, child(*b)?),
                Call(f, args) => Expr::Call(
                    f.clone(),
                    args.iter().copied().map(child).collect::<Option<_>>()?,
                ),
            })
        }
        fn decode(&self) -> Option<Relation> {
            let n = self.nodes.len();
            if n > 65536 {
                return None;
            }
            let mut budget = 65536;
            let lhs = self.tree(self.lhs, n, 0, &mut budget)?;
            let rhs = self.tree(self.rhs, n, 0, &mut budget)?;
            let mut pool = ExpressionPool::new(PolyLimits::default());
            if pool.intern(&lhs) != self.lhs
                || pool.intern(&rhs) != self.rhs
                || pool.ids.len() != n
                || pool.ids.iter().any(|(node, i)| self.nodes[*i] != *node)
            {
                return None;
            }
            Some(Relation {
                lhs,
                op: self.op,
                rhs,
            })
        }
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Relation, D::Error> {
        Atom::deserialize(d)?
            .decode()
            .ok_or_else(|| D::Error::custom("invalid expression DAG"))
    }
}
