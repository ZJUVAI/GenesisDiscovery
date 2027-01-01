//! Bounded expression grammar and proposal-only adapters.
use crate::{Result, engine::Job, evidence::*, knowledge::Library};
use expr::{
    Expr as E, Poly, RelOp,
    logic::{Formula as F, Sort, Statement},
};
use proof::CertBuilder;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use verify::{L0Rule, Problem, logic::Certificate};

#[derive(Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Square,
    Root,
}
#[derive(Clone, Serialize, Deserialize)]
pub struct Spec {
    pub variables: Vec<(String, Sort)>,
    pub ops: Vec<Op>,
    pub depth: usize,
    pub degree: u32,
    pub coefficient: u8,
    pub homogeneous: bool,
    pub cyclic: bool,
    pub per_generator: usize,
    pub seed: u64,
}
pub trait Generator {
    fn generate(&self, s: &Spec, lib: &Library) -> Result<Vec<Job>>;
}
#[derive(Clone, Copy)]
pub enum Method {
    Enumerate,
    Squares,
    Identities,
    Mutate,
}

pub fn size(e: &E) -> usize {
    use E::*;
    1 + match e {
        Num(_) | Var(_) => 0,
        Neg(a) => size(a),
        Add(a, b) | Sub(a, b) | Div(a, b) | Mul(a, b) | Pow(a, b) => size(a) + size(b),
        Call(_, xs) => xs.iter().map(size).sum(),
    }
}

impl Spec {
    fn admissible(&self, e: &E, allow_zero: bool) -> bool {
        let base = match e {
            E::Call(name, args) if name == "sqrt" && args.len() == 1 => &args[0],
            _ => e,
        };
        let Ok((u, v)) = Poly::rational_from_expr(base, Default::default()) else {
            return false;
        };
        (allow_zero || !u.is_zero())
            && !v.is_zero()
            && u.degree().max(v.degree()) <= self.degree
            && (!self.homogeneous
                || u.is_zero()
                || (u.is_homogeneous().is_some() && v.is_homogeneous().is_some()))
    }

    fn terms(&self) -> Result<Vec<E>> {
        if self.variables.is_empty()
            || self.per_generator == 0
            || self.per_generator > 4096
            || self.depth > 8
            || self.variables.len() > 16
        {
            return Err("invalid grammar limits".into());
        }
        let cap = (self.per_generator * 4).max(32);
        let names = self
            .variables
            .iter()
            .map(|(x, _)| x.clone())
            .collect::<Vec<_>>();
        let rotate = names
            .iter()
            .cloned()
            .zip(names.iter().cycle().skip(1).map(E::var))
            .collect::<BTreeMap<_, _>>();
        let mut terms = names.iter().map(E::var).collect::<Vec<_>>();
        terms.extend((1..=self.coefficient).map(|x| E::int(x.into())));
        let mut seen = terms.iter().cloned().collect::<BTreeSet<_>>();
        let mut start = 0;
        for _ in 0..self.depth {
            let n = terms.len();
            let mut next = vec![];
            'outer: for i in start..n {
                let x = &terms[i];
                for (j, y) in terms.iter().enumerate().take(n) {
                    for op in &self.ops {
                        let e = match op {
                            Op::Add => E::mk_add(x.clone(), y.clone()),
                            Op::Sub => E::mk_sub(x.clone(), y.clone()),
                            Op::Mul => E::mk_mul(x.clone(), y.clone()),
                            Op::Div => E::mk_div(x.clone(), y.clone()),
                            Op::Square if j == 0 => E::mk_pow(x.clone(), E::int(2)),
                            Op::Root if j == 0 => E::Call("sqrt".into(), vec![x.clone()]),
                            _ => continue,
                        };
                        if e.free_vars().is_empty() || !seen.insert(e.clone()) {
                            continue;
                        }
                        if !self.admissible(&e, false) {
                            continue;
                        }
                        next.push(e);
                        if next.len() >= cap {
                            break 'outer;
                        }
                    }
                }
            }
            start = n;
            next.sort_by_key(size);
            terms.extend(next.into_iter().take(cap.saturating_sub(n)));
            if terms.len() == start || terms.len() >= cap {
                break;
            }
        }
        terms.retain(|t| !t.free_vars().is_empty());
        if self.cyclic {
            for t in &mut terms {
                let mut e = t.clone();
                for _ in 1..names.len() {
                    e = e.substitute(&rotate);
                    *t = E::mk_add(t.clone(), e.clone());
                }
            }
        }
        terms.retain(|t| self.admissible(t, false));
        terms.sort_by_key(size);
        Ok(terms)
    }
}
fn job(name: &str, s: Statement, parents: Vec<String>) -> Result<Job> {
    s.context().ok_or("invalid generated scope")?;
    Ok(Job {
        source: s.into(),
        generator: name.into(),
        parents,
    })
}
fn atom(spec: &Spec, e: E, op: RelOp, b: E) -> Result<Statement> {
    let mut guards = F::requirements(&e).ok_or("unsupported domain")?;
    guards.extend(F::requirements(&b).ok_or("unsupported domain")?);
    Ok(Statement {
        variables: spec.variables.clone(),
        assumptions: guards,
        goal: F::atom(e, op, b),
    })
}

impl Generator for Method {
    fn generate(&self, s: &Spec, lib: &Library) -> Result<Vec<Job>> {
        use Method::*;
        let n = s.per_generator;
        if n == 0 || n > 4096 {
            return Err("invalid proposal quota".into());
        }
        let mut jobs = vec![];
        match self {
            Enumerate | Squares | Identities => {
                if matches!(self, Squares) && !s.ops.contains(&Op::Square) {
                    return Ok(jobs);
                }
                for t in s.terms()? {
                    let (name, claim) = match self {
                        Enumerate => ("grammar", atom(s, t, RelOp::Ge, E::int(0))?),
                        Squares => {
                            let mut sq = E::mk_pow(t, E::int(2));
                            if jobs.len() % 4 == 3
                                && s.ops.contains(&Op::Add)
                                && !s.cyclic
                                && let Some((name, _)) = s.variables.first()
                            {
                                sq = E::mk_add(sq, E::mk_pow(E::var(name), E::int(2)));
                            }
                            if !s.admissible(&sq, false)
                                || Poly::from_expr(&sq, Default::default()).is_err()
                            {
                                continue;
                            }
                            ("square", atom(s, sq, RelOp::Ge, E::int(0))?)
                        }
                        _ => {
                            let Ok(poly) = Poly::from_expr(&t, Default::default()) else {
                                continue;
                            };
                            let rhs = poly.to_expr();
                            if rhs == t {
                                continue;
                            }
                            ("identity", atom(s, t, RelOp::Eq, rhs)?)
                        }
                    };
                    jobs.push(job(name, claim, vec![])?);
                    if jobs.len() >= n {
                        break;
                    }
                }
            }
            Mutate => {
                let mut ranked = crate::evaluate::rank(lib);
                ranked.sort_by_key(|x| {
                    (
                        x.selection == "deferred",
                        x.selection != "family representative",
                    )
                });
                for q in ranked {
                    let Some(r) = lib
                        .records
                        .iter()
                        .find(|r| r.id == q.id && r.level == verify::EvidenceLevel::Proved)
                    else {
                        continue;
                    };
                    let Claim::Formula(st) = &r.source.claim else {
                        continue;
                    };
                    if r.level != verify::EvidenceLevel::Proved || st.variables != s.variables {
                        continue;
                    }
                    if st.assumptions.iter().any(|a| !matches!(a, F::Atom(_))) {
                        continue;
                    }
                    let F::Atom(rel) = &st.goal else { continue };
                    let Some((x, _)) = st.variables.first() else {
                        continue;
                    };
                    let y = &st.variables[st.variables.len() - 1].0;
                    for (label, v) in [
                        ("substitute", E::mk_add(E::var(x), E::var(y))),
                        ("symmetry", E::var(y)),
                        (
                            "coefficient",
                            E::mk_mul(E::int(i64::from(s.coefficient)), E::var(x)),
                        ),
                        ("restrict", E::var(x)),
                    ] {
                        if (label == "substitute" && !s.ops.contains(&Op::Add))
                            || (label == "coefficient" && !s.ops.contains(&Op::Mul))
                            || (s.cyclic && label != "symmetry")
                        {
                            continue;
                        }
                        let mut sub = BTreeMap::from([(x.clone(), v)]);
                        if label == "symmetry" {
                            sub.insert(y.clone(), E::var(x));
                        }
                        let lhs = rel.lhs.substitute(&sub);
                        let rhs = rel.rhs.substitute(&sub);
                        if !s.admissible(&lhs, true) || !s.admissible(&rhs, true) {
                            continue;
                        }
                        let mut new = atom(s, lhs, rel.op, rhs)?;
                        for a in &st.assumptions {
                            if let F::Atom(f) = a {
                                let a = f.lhs.substitute(&sub);
                                let b = f.rhs.substitute(&sub);
                                for term in [&a, &b] {
                                    new.assumptions.extend(
                                        F::requirements(term).ok_or("unsupported premise")?,
                                    );
                                }
                                new.assumptions.push(F::atom(a, f.op, b))
                            }
                        }
                        if label == "restrict" {
                            new.assumptions
                                .push(F::atom(E::var(x), RelOp::Gt, E::int(0)))
                        }
                        jobs.push(job(label, new, vec![r.id.clone()])?);
                        if jobs.len() >= n {
                            return Ok(jobs);
                        }
                    }
                }
            }
        }
        Ok(jobs)
    }
}

/// Construct the square certificate before invoking any search.
pub fn square(p: &Problem) -> Option<Certificate> {
    fn build(e: &E, b: &mut CertBuilder) -> Option<usize> {
        match e {
            E::Pow(x, n) if **n == E::int(2) => Some(b.push_step(L0Rule::SquareNonNeg(*x.clone()))),
            E::Add(a, d) => {
                let i = build(a, b)?;
                let j = build(d, b)?;
                Some(b.push_step(L0Rule::AddNonNeg(i, j)))
            }
            _ => None,
        }
    }
    let mut b = CertBuilder::new(Default::default());
    let id = build(&p.goal.lhs, &mut b)?;
    let c = b.finish(id);
    p.check_proof(&c, Default::default()).ok()?;
    Some(c.into())
}
