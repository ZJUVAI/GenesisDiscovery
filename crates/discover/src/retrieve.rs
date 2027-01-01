//! Conservative instantiation of checked arithmetic leaves. Unsupported rules
//! stay in the archive. Every proposed leaf is replayed in the target context.
use crate::{Result, evidence::*, knowledge::Library};
use expr::{
    Expr, RelOp, Relation,
    logic::{Formula, Sort, Statement},
};
use prover::engine::{Action, Theory};
use std::collections::{BTreeMap, BTreeSet};
use verify::{
    CounterexampleCert, EvidenceLevel, L0Rule, Problem, ProofCert,
    logic::{Certificate, Goal, Rule},
};

type Bindings = BTreeMap<String, Expr>;
fn matches_term(a: &Expr, b: &Expr, m: &mut Bindings) -> bool {
    use Expr::*;
    match (a, b) {
        (Var(x), _) => m.entry(x.clone()).or_insert_with(|| b.clone()) == b,
        (Num(x), Num(y)) => x == y,
        (Neg(x), Neg(y)) => matches_term(x, y, m),
        (Add(x, y), Add(u, v))
        | (Sub(x, y), Sub(u, v))
        | (Mul(x, y), Mul(u, v))
        | (Div(x, y), Div(u, v))
        | (Pow(x, y), Pow(u, v)) => matches_term(x, u, m) && matches_term(y, v, m),
        (Call(f, x), Call(g, y)) => {
            f == g && x.len() == y.len() && x.iter().zip(y).all(|(a, b)| matches_term(a, b, m))
        }
        _ => false,
    }
}
pub(crate) fn instantiate(c: &ProofCert, m: &Bindings, indices: &[usize]) -> Option<ProofCert> {
    instantiate_with_len(c, m, indices, indices.len())
}

fn instantiate_with_len(
    c: &ProofCert,
    m: &Bindings,
    indices: &[usize],
    target_assumptions: usize,
) -> Option<ProofCert> {
    if c.homogenization.is_some() || !c.radical_lifts.is_empty() {
        return None;
    }
    let mut c = c.clone();
    let replace = |e: &mut Expr| *e = e.substitute(m);
    if let Some(cs) = &mut c.case_split {
        replace(&mut cs.split_expr);
        let mut child_indices = indices.to_vec();
        child_indices.push(target_assumptions);
        *cs.nonneg_branch =
            instantiate_with_len(&cs.nonneg_branch, m, &child_indices, target_assumptions + 1)?;
        *cs.nonpos_branch =
            instantiate_with_len(&cs.nonpos_branch, m, &child_indices, target_assumptions + 1)?;
        return Some(c);
    }
    for (expr, _) in &mut c.denom_guards {
        replace(expr)
    }
    for rule in &mut c.steps {
        use L0Rule::*;
        match rule {
            Assume(i) => *i = *indices.get(*i)?,
            SquareNonNeg(x) | DivPosFactor { quotient: x, .. } => replace(x),
            PolyIdentity {
                target,
                ideal_terms,
                ..
            } => {
                replace(target);
                for (expr, _) in ideal_terms {
                    replace(expr)
                }
            }
            RadicalNonNeg(_) | RadicalEq(_) | HomogUnit => return None,
            ConstPos(_)
            | ConstZero
            | AddNonNeg(..)
            | MulNonNeg(..)
            | MulPos(..)
            | WeakenGtToGe(_)
            | InvertPos(_)
            | InvertNeg(_)
            | NonNegSquareDiff { .. } => {}
        }
    }
    Some(c)
}
struct Entry {
    id: String,
    p: Problem,
    leaf: ProofCert,
}
impl Entry {
    fn apply(&self, p: &Problem) -> Option<(Expr, ProofCert)> {
        let mut m = Bindings::new();
        if !matches_term(&self.p.goal.lhs, &p.goal.lhs, &mut m) {
            return None;
        }
        if m.len() != self.p.variables.len() && !matches_term(&self.p.goal.rhs, &p.goal.rhs, &mut m)
        {
            return None;
        }
        if self.p.variables.iter().any(|v| !m.contains_key(v)) {
            return None;
        }
        let indices = self
            .p
            .assumptions
            .iter()
            .map(|r| {
                let fact = Relation {
                    lhs: r.lhs.substitute(&m),
                    rhs: r.rhs.substitute(&m),
                    op: r.op,
                };
                p.assumptions.iter().position(|a| *a == fact)
            })
            .collect::<Option<Vec<_>>>()?;
        let mid = self.p.goal.rhs.substitute(&m);
        let c = instantiate_with_len(&self.leaf, &m, &indices, p.assumptions.len())?;
        let mut child = p.clone();
        child.goal.rhs = mid.clone();
        child.check_proof(&c, Default::default()).ok()?;
        Some((mid, c))
    }
}

#[derive(Default)]
pub struct LibraryTheory {
    pub(crate) moments: crate::generalize::moments::Cache,
    index: std::collections::HashMap<(RelOp, std::mem::Discriminant<Expr>), Vec<Entry>>,
    points: Vec<CounterexampleCert>,
}
impl LibraryTheory {
    pub fn build(lib: &Library) -> Result<Self> {
        let mut t = Self::default();
        for row in &lib.records {
            row.check(&row.source)?;
            t.moments.add(row);
            let Claim::Formula(s) = &row.source.claim else {
                continue;
            };
            let Some(p) = arithmetic(s) else { continue };
            match &row.evidence {
                Evidence::Counterexample(c) => t.points.push(*c.clone()),
                Evidence::Proof(c) if row.level == EvidenceLevel::Proved && c.nodes.len() == 1 => {
                    if let Rule::L0(leaf) = &c.nodes[0].rule {
                        t.index
                            .entry((p.goal.op, std::mem::discriminant(&p.goal.lhs)))
                            .or_default()
                            .push(Entry {
                                id: row.id.clone(),
                                p,
                                leaf: *leaf.clone(),
                            })
                    }
                }
                _ => {}
            }
        }
        Ok(t)
    }
    pub fn refute(&self, s: &Statement) -> Option<CounterexampleCert> {
        let p = arithmetic(s)?;
        self.points
            .iter()
            .find(|x| p.check_counterexample(x).is_ok())
            .cloned()
    }
    fn applicable(&self, g: &Goal) -> Vec<(String, Expr, ProofCert)> {
        if g.context.variables().iter().any(|(_, t)| *t != Sort::Real)
            || !matches!(g.target, Formula::Atom(_))
        {
            return vec![];
        }
        let Some(p) = g.arithmetic() else {
            return vec![];
        };
        let head = std::mem::discriminant(&p.goal.lhs);
        let wildcard = std::mem::discriminant(&Expr::var("x"));
        let mut buckets = vec![head];
        if head != wildcard {
            buckets.push(wildcard);
        }
        buckets
            .into_iter()
            .filter_map(|h| self.index.get(&(p.goal.op, h)))
            .flatten()
            .filter(|e| e.p.assumptions.len() <= p.assumptions.len())
            .filter_map(|e| e.apply(&p).map(|(mid, c)| (e.id.clone(), mid, c)))
            .collect()
    }
    /// Attribute only leaves that occur in the final, independently checked proof.
    pub fn used(&self, s: &Statement, c: &Certificate) -> Option<Vec<String>> {
        c.check(s)?;
        let mut used = BTreeSet::new();
        let mut goals = vec![None; c.nodes.len()];
        *goals.last_mut()? = Some(Goal::new(s)?);
        for (i, n) in c.nodes.iter().enumerate().rev() {
            let g = goals[i].take()?;
            if let (Formula::Atom(r), Rule::L0(leaf)) = (&g.target, &n.rule)
                && let Some((id, _, _)) = self
                    .applicable(&g)
                    .into_iter()
                    .find(|(_, mid, x)| *mid == r.rhs && x == leaf.as_ref())
            {
                used.insert(id);
            }
            for (&j, child) in n.children.iter().zip(g.expand(&n.rule)?) {
                goals[j] = Some(child)
            }
        }
        Some(used.into_iter().collect())
    }
}
impl Theory for LibraryTheory {
    fn propose(&self, g: &Goal, out: &mut Vec<Action>) {
        let Formula::Atom(r) = &g.target else { return };
        let mut bridges = BTreeSet::new();
        for (_, mid, c) in self.applicable(g) {
            if mid == r.rhs {
                out.push(Action::Logic(Rule::L0(Box::new(c))))
            } else if mid != r.lhs && r.op != RelOp::Ne {
                bridges.insert(mid);
            }
        }
        for middle in bridges {
            out.push(Action::Logic(Rule::Bridge {
                middle,
                strict_left: true,
            }))
        }
    }
}

/// Store logical relations as ordinary scoped statements with proof obligations.
pub fn implication(a: &Statement, b: &Statement, both: bool) -> Option<Statement> {
    if a.variables != b.variables || a.assumptions != b.assumptions {
        return None;
    }
    let f = a.goal.clone().implies(b.goal.clone());
    let goal = if both {
        Formula::And(
            Box::new(f),
            Box::new(b.goal.clone().implies(a.goal.clone())),
        )
    } else {
        f
    };
    Some(Statement { goal, ..a.clone() })
}
