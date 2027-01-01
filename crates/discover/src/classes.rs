//! Exact arithmetic classes. A key proposes a transport, never a verdict.
use crate::{Result, evidence::*, knowledge::Library};
use expr::{Expr as E, Poly, RelOp as R, Relation, logic::Statement};
use num_rational::BigRational as Q;
use num_traits::{One, Signed};
use std::collections::BTreeMap;
use verify::{EvidenceLevel, L0Rule as L, Problem, logic::Rule};

type Map = BTreeMap<String, E>;
#[derive(Clone)]
struct Form {
    key: Vec<u8>,
    map: Map,
    scale: Q,
}
fn gap(r: &Relation) -> Option<(R, Poly)> {
    let (op, a, b) = match r.op {
        R::Ge | R::Gt | R::Eq => (r.op, &r.lhs, &r.rhs),
        R::Le => (R::Ge, &r.rhs, &r.lhs),
        R::Lt => (R::Gt, &r.rhs, &r.lhs),
        _ => return None,
    };
    Some((
        op,
        Poly::from_expr(&E::mk_sub(a.clone(), b.clone()), Default::default()).ok()?,
    ))
}
fn reduced(mut g: Poly, p: &Problem) -> Option<Poly> {
    for a in &p.assumptions {
        if a.op == R::Eq {
            let d = gap(a)?.1;
            if !d.is_zero() {
                g = algebra::divide(&g, &d, Default::default())?.1;
            }
        }
    }
    Some(g)
}
// Clear only syntactic denominators with replayed positive signs. The
// original expressions remain in the key and in the target certificate.
fn oriented(p: &Problem) -> Option<(R, Poly)> {
    if let Some(g) = gap(&p.goal) {
        return Some(g);
    }
    let mut r = p.goal.clone();
    let mut builder = proof::CertBuilder::new(Default::default());
    builder.seed_assumptions(p);
    for d in r.lhs.denominators().into_iter().chain(r.rhs.denominators()) {
        let i = builder.prove_pos(&d)?;
        let sign = Problem {
            goal: Relation {
                lhs: d,
                rhs: E::int(0),
                op: R::Gt,
            },
            ..p.clone()
        };
        sign.check_proof(&builder.finish(i), Default::default())
            .ok()?;
    }
    let (a, b) = Poly::rational_from_expr(&r.lhs, Default::default()).ok()?;
    let (c, d) = Poly::rational_from_expr(&r.rhs, Default::default()).ok()?;
    r.lhs = a.mul(&d, Default::default()).ok()?.to_expr();
    r.rhs = c.mul(&b, Default::default()).ok()?.to_expr();
    gap(&r)
}
fn form(s: &Source) -> Option<Form> {
    let Claim::Formula(st) = &s.claim else {
        return None;
    };
    let p = arithmetic(st)?;
    if p.variables.len() > 5 || p.variables.iter().any(|v| s.parameters.contains_key(v)) {
        return None;
    }
    let (op, g) = oriented(&p)?;
    let guards = p
        .goal
        .lhs
        .denominators()
        .into_iter()
        .chain(p.goal.rhs.denominators())
        .collect::<Vec<_>>();
    let mut best: Option<(Poly, Map, Q)> = None;
    for m in crate::relations::permutations(&p.variables) {
        if guards.iter().any(|d| d.substitute(&m) != *d) {
            continue;
        }
        let mut original = p.assumptions.iter().map(gap).collect::<Option<Vec<_>>>()?;
        let mut renamed = p
            .assumptions
            .iter()
            .map(|a| {
                gap(&Relation {
                    op: a.op,
                    lhs: a.lhs.substitute(&m),
                    rhs: a.rhs.substitute(&m),
                })
            })
            .collect::<Option<Vec<_>>>()?;
        original.sort();
        renamed.sort();
        if original != renamed {
            continue;
        }
        let h = reduced(
            Poly::from_expr(&g.to_expr().substitute(&m), Default::default()).ok()?,
            &p,
        )?;
        let scale = h
            .terms()
            .values()
            .next()
            .map_or_else(Q::one, |c| c.abs().recip());
        let h = h.scale(&scale);
        if best.as_ref().is_none_or(|b| h < b.0) {
            best = Some((h, m, scale))
        }
    }
    let (h, map, scale) = best?;
    let key = serde_json::to_vec(&(
        1u8,
        &st.variables,
        &st.assumptions,
        &s.parameters,
        &guards,
        op,
        h.to_expr(),
    ))
    .ok()?;
    Some(Form { key, map, scale })
}
fn move_leaf(
    leaf: &verify::ProofCert,
    m: &Map,
    indices: &[usize],
    prev: &Problem,
    p: &Problem,
    factor: &Q,
) -> Option<verify::ProofCert> {
    if let Some(split) = &leaf.case_split {
        let mut extended = indices.to_vec();
        extended.push(indices.len());
        let mut result = leaf.clone();
        result.case_split = Some(Box::new(verify::CaseSplitCert {
            split_expr: split.split_expr.substitute(m),
            nonneg_branch: Box::new(move_leaf(
                &split.nonneg_branch,
                m,
                &extended,
                prev,
                p,
                factor,
            )?),
            nonpos_branch: Box::new(move_leaf(
                &split.nonpos_branch,
                m,
                &extended,
                prev,
                p,
                factor,
            )?),
        }));
        return Some(result);
    }
    let mut c = crate::retrieve::instantiate(leaf, m, indices)?;
    let (op, target) = oriented(p)?;
    if op == R::Eq {
        return None;
    }

    let g = oriented(prev)?.1.to_expr().substitute(m);
    let mut rem = target
        .sub(
            &Poly::from_expr(&g, Default::default()).ok()?.scale(factor),
            Default::default(),
        )
        .ok()?;
    if !factor.is_one() {
        let i = c.steps.len();
        c.steps.push(L::ConstPos(factor.clone()));
        c.steps.push(if op == R::Gt {
            L::MulPos(c.conclusion, i)
        } else {
            L::MulNonNeg(c.conclusion, i)
        });
        c.conclusion = i + 1;
    }
    let mut ideal_terms = vec![];
    for (i, r) in p.assumptions.iter().enumerate() {
        if r.op != R::Eq || rem.is_zero() {
            continue;
        }
        let (q, v) = algebra::divide(&rem, &gap(r)?.1, Default::default())?;
        ideal_terms.push((q.to_expr(), c.steps.len()));
        c.steps.push(L::Assume(i));
        rem = v;
    }
    if !rem.is_zero() {
        return None;
    }
    c.steps.push(L::PolyIdentity {
        target: target.to_expr(),
        base: Some(c.conclusion),
        ideal_terms,
    });
    c.conclusion = c.steps.len() - 1;
    Some(c)
}
fn transport(old: &Record, src: &Source, a: &Form, b: &Form) -> Option<(Evidence, String)> {
    if a.key != b.key {
        return None;
    }
    let Claim::Formula(st) = &src.claim else {
        return None;
    };
    let p = arithmetic(st)?;
    let m: Map = a
        .map
        .iter()
        .map(|(x, y)| Some((x.clone(), E::var(b.map.iter().find(|(_, z)| *z == y)?.0))))
        .collect::<Option<_>>()?;
    let factor = &a.scale / &b.scale;
    // A sign partition or a scoped certificate can already cover the
    // new presentation. The target verifier reconstructs every obligation.
    let e = match &old.evidence {
        Evidence::Cells(_) | Evidence::Proof(_)
            if old.evidence.replay(src).ok() == Some(EvidenceLevel::Proved) =>
        {
            old.evidence.clone()
        }
        Evidence::Counterexample(c) => {
            let mut c = c.clone();
            c.assignment = c
                .assignment
                .iter()
                .map(|(x, q)| {
                    let E::Var(v) = m.get(x)? else { return None };
                    Some((v.clone(), q.clone()))
                })
                .collect::<Option<_>>()?;
            Evidence::Counterexample(c)
        }
        Evidence::Proof(cert) if cert.nodes.len() == 1 => {
            let Rule::L0(leaf) = &cert.nodes[0].rule else {
                return None;
            };
            let indices = p
                .assumptions
                .iter()
                .map(|a| {
                    let r = Relation {
                        op: a.op,
                        lhs: a.lhs.substitute(&m),
                        rhs: a.rhs.substitute(&m),
                    };
                    p.assumptions.iter().position(|x| gap(x) == gap(&r))
                })
                .collect::<Option<Vec<_>>>()?;
            let Claim::Formula(prev) = &old.source.claim else {
                return None;
            };
            let c = move_leaf(leaf, &m, &indices, &arithmetic(prev)?, &p, &factor)?;
            Evidence::Proof(c.into())
        }
        _ => return None,
    };
    e.replay(src).ok()?;
    Some((
        e,
        serde_json::to_string(&(1, old.id.clone(), m, factor)).ok()?,
    ))
}

/// Reconstruct an implication application with both original certificates.
/// Have checks both subproofs in the source context before adding the facts.
fn apply_implication(a: &Record, edge: &Record, goal: &Source) -> Option<Evidence> {
    use verify::logic::{Certificate, Node};
    let Claim::Formula(s) = &goal.claim else {
        return None;
    };
    let Claim::Formula(p) = &a.source.claim else {
        return None;
    };
    let Claim::Formula(r) = &edge.source.claim else {
        return None;
    };
    let Evidence::Proof(first) = &a.evidence else {
        return None;
    };
    let Evidence::Proof(second) = &edge.evidence else {
        return None;
    };
    if first.nodes.len() + second.nodes.len() > 4092 {
        return None;
    }
    let mut nodes = first.nodes.clone();
    let offset = nodes.len();
    for mut n in second.nodes.clone() {
        for i in &mut n.children {
            *i += offset;
        }
        nodes.push(n);
    }
    let end = nodes.len();
    let count = s.assumptions.len();
    nodes.push(Node {
        rule: Rule::Assume(count),
        children: vec![],
    });
    nodes.push(Node {
        rule: Rule::Assume(count + 2),
        children: vec![],
    });
    nodes.push(Node {
        rule: Rule::Apply(count + 1),
        children: vec![end, end + 1],
    });
    nodes.push(Node {
        rule: Rule::Have(vec![p.goal.clone(), r.goal.clone()]),
        children: vec![offset - 1, end - 1, end + 2],
    });
    let evidence = Evidence::Proof(Certificate {
        version: Certificate::VERSION,
        nodes,
    });
    evidence.replay(goal).ok()?;
    Some(evidence)
}

/// A journal defines a fixed policy, budget and snapshot. Only checked
/// conclusions are reusable across journals. Failed forms are local to a run.
#[derive(Default)]
pub struct Index {
    proved: BTreeMap<String, usize>,
    edges: BTreeMap<String, Vec<(String, usize)>>,
    buckets: BTreeMap<Vec<u8>, Vec<(usize, Form)>>,
    attempts: BTreeMap<(String, String), usize>,
}
impl Index {
    pub fn add(&mut self, lib: &Library, i: usize, local: bool) {
        let r = &lib.records[i];
        if r.level == EvidenceLevel::Proved && r.source.parameters.is_empty() {
            self.proved.insert(r.id.clone(), i);
            if let Claim::Formula(s) = &r.source.claim
                && let expr::logic::Formula::Implies(a, b) = &s.goal
            {
                let id = |f: &expr::logic::Formula| {
                    Source::from(Statement {
                        goal: f.clone(),
                        ..s.clone()
                    })
                    .id()
                };
                if let (Ok(x), Ok(y)) = (id(a), id(b)) {
                    self.edges.entry(y).or_default().push((x, i));
                }
            }
        }
        if local {
            self.attempts
                .insert((r.id.clone(), r.attempt.generator.clone()), i);
        }
        if matches!(r.level, EvidenceLevel::Proved | EvidenceLevel::Disproved)
            && let Some(f) = form(&r.source)
        {
            self.buckets.entry(f.key.clone()).or_default().push((i, f));
        }
    }
    pub fn lookup(&self, lib: &Library, s: &Source, generator: &str) -> Option<(Evidence, String)> {
        if let Some(&i) = self.attempts.get(&(s.id().ok()?, generator.to_string())) {
            let r = &lib.records[i];
            if &r.source == s && r.level != EvidenceLevel::Unknown {
                return Some((r.evidence.clone(), format!("same form {i}")));
            }
        }
        if s.parameters.is_empty()
            && let Some(edges) = self.edges.get(&s.id().ok()?)
        {
            for (parent, i) in edges {
                let edge = &lib.records[*i];
                if let Some(j) = self.proved.get(parent)
                    && let Some(proof) = apply_implication(&lib.records[*j], edge, s)
                {
                    return Some((proof, format!("implication {parent} {}", edge.id)));
                }
            }
        }
        if let Some(b) = form(s)
            && let Some(found) = self.buckets.get(&b.key).and_then(|v| {
                v.iter()
                    .find_map(|(i, a)| transport(&lib.records[*i], s, a, &b))
            })
        {
            return Some(found);
        }
        let i = *self.attempts.get(&(s.id().ok()?, generator.to_string()))?;
        let r = &lib.records[i];
        (&r.source == s).then(|| (r.evidence.clone(), format!("same attempt {i}")))
    }
}

/// Only replayed implications create edges. Mutual reachability is logical
/// equivalence and gives no authority to copy witnesses or optimal constants.
#[derive(Default)]
pub struct Implications(BTreeMap<String, Vec<(String, Record)>>);
impl Implications {
    pub fn link(&mut self, a: &Statement, b: &Statement, e: Evidence) -> Result<()> {
        let s = crate::retrieve::implication(a, b, false).ok_or("different scopes")?;
        let r = Record::checked(s.into(), e, Attempt::default())?;
        if r.level != EvidenceLevel::Proved {
            return Err("unproved implication".into());
        }
        self.0
            .entry(Source::from(a.clone()).id()?)
            .or_default()
            .push((Source::from(b.clone()).id()?, r));
        Ok(())
    }
    pub fn reaches(&self, a: &str, b: &str) -> bool {
        let mut todo = vec![a];
        let mut seen = std::collections::BTreeSet::new();
        while let Some(x) = todo.pop() {
            if x == b {
                return true;
            }
            if seen.insert(x)
                && let Some(edges) = self.0.get(x)
            {
                todo.extend(edges.iter().map(|(y, _)| y.as_str()));
            }
        }
        false
    }
    pub fn equivalent(&self, a: &str, b: &str) -> bool {
        self.reaches(a, b) && self.reaches(b, a)
    }
}

pub fn exact_key(s: &Source) -> Option<Vec<u8>> {
    form(s).map(|f| f.key)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::{DefaultPolicy, solve};
    fn source(g: &str, facts: &[&str]) -> Result<Source> {
        Ok(Statement::from(&Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: facts
                .iter()
                .map(|e| expr::parse_relation(e))
                .collect::<std::result::Result<_, _>>()?,
            goal: expr::parse_relation(g)?,
        })
        .into())
    }
    #[test]
    fn directed_reuse_is_checked() -> Result<()> {
        let a = source("x^2>=0", &[])?;
        let b = source("x^2>=-1", &[])?;
        let (Claim::Formula(x), Claim::Formula(y)) = (&a.claim, &b.claim) else {
            return Err("scope".into());
        };
        let implication = crate::retrieve::implication(x, y, false).ok_or("scope")?;
        let mut graph = Implications::default();
        let mut lib = Library::default();
        let mut index = Index::default();
        for s in [x, &implication] {
            let (e, _) = solve(s, &DefaultPolicy, &Default::default(), 128);
            if s == &implication {
                graph.link(x, y, e.clone())?;
            }
            lib.insert(Record::checked(s.clone().into(), e, Attempt::default())?)?;
            index.add(&lib, lib.records.len() - 1, false);
        }
        assert!(graph.reaches(&a.id()?, &b.id()?));
        assert!(!graph.equivalent(&a.id()?, &b.id()?));
        let (e, _) = index
            .lookup(&lib, &b, "test")
            .ok_or("missing implication")?;
        assert_eq!(e.replay(&b)?, EvidenceLevel::Proved);
        assert!(e.replay(&source("x>=1", &[])?).is_err());
        Ok(())
    }

    #[test]
    fn domain_and_orientation() -> Result<()> {
        let key = |g, f| -> Result<_> { Ok(exact_key(&source(g, f)?)) };
        assert_eq!(key("x^2+y^2>=2*x*y", &[])?, key("0<=3*(x-y)^2", &[])?);
        for goal in ["x^2>0", "x^2<=0", "x^2*y^2>=0"] {
            assert_ne!(key("x^2>=0", &[])?, key(goal, &[])?);
        }
        assert_ne!(key("x>=0", &["x>=0"])?, key("y>=0", &["x>=0"])?);
        assert!(key("x/x>=1", &[])?.is_none());
        assert!(key("x/y>=1", &["y>0"])?.is_some());
        assert_ne!(key("x/y>=1", &["y>0"])?, key("x>=y", &["y>0"])?);
        assert_ne!(key("x>=0", &[])?, key("x>=0", &["x>0"])?);
        Ok(())
    }
    #[test]
    fn retry_equivalent_forms_and_transport() -> Result<()> {
        for (g, h, facts) in [
            ("x^2>=0", "0<=4*y*y", vec![]),
            ("x^2>=0", "x^2+x+y>=1", vec!["x+y=1"]),
            ("x>=1", "2*y>=2", vec![]),
        ] {
            let a = source(g, &facts)?;
            let b = source(h, &facts)?;
            let mut index = Index::default();
            let mut lib = Library::default();
            lib.insert(Record::checked(
                b.clone(),
                Evidence::Unknown("form budget exhausted".into()),
                Attempt::default(),
            )?)?;
            index.add(&lib, 0, true);
            assert!(index.lookup(&lib, &a, "").is_none());
            let Claim::Formula(st) = &a.claim else {
                return Err("scope".into());
            };
            let (e, _) = solve(st, &DefaultPolicy, &Default::default(), 64);
            lib.insert(Record::checked(a, e, Attempt::default())?)?;
            index.add(&lib, 1, true);
            let (e, _) = index.lookup(&lib, &b, "retry").ok_or("no transport")?;
            assert_eq!(e.replay(&b)?, lib.records[1].level);
        }
        Ok(())
    }
}
