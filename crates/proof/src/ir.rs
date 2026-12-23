//! Compile reachable, scoped derivations to a topologically ordered certificate.
use expr::logic::Statement;
use std::collections::HashMap;
use verify::logic::{Certificate, Goal, Node, Rule};

#[derive(Default)]
pub struct Builder {
    nodes: Vec<Node>,
    ids: HashMap<Goal, usize>,
}
impl Builder {
    pub fn take_rule(mut self, id: usize) -> Option<Rule> {
        if id >= self.nodes.len() {
            return None;
        }
        Some(self.nodes.swap_remove(id).rule)
    }
    pub fn take_l0(self, id: usize) -> Option<verify::ProofCert> {
        match self.take_rule(id)? {
            Rule::L0(c) => Some(*c),
            _ => None,
        }
    }
    pub fn l0(&self, id: usize) -> Option<&verify::ProofCert> {
        match &self.nodes.get(id)?.rule {
            Rule::L0(c) => Some(c),
            _ => None,
        }
    }
    pub fn lookup(&self, g: &Goal) -> Option<usize> {
        self.ids.get(g).copied()
    }
    pub fn add(&mut self, g: Goal, rule: Rule, children: Vec<usize>) -> Option<usize> {
        if let Some(id) = self.lookup(&g) {
            return Some(id);
        }
        self.commit(Expansion::new(g, rule)?, children)
    }
    pub fn commit(&mut self, plan: Expansion, children: Vec<usize>) -> Option<usize> {
        let Expansion {
            parent: g,
            rule,
            sub,
        } = plan;
        if let Some(id) = self.lookup(&g) {
            return Some(id);
        }
        if self.nodes.len() >= 4096 {
            return None;
        }
        if sub.len() != children.len()
            || sub
                .iter()
                .zip(&children)
                .any(|(s, i)| self.lookup(s) != Some(*i))
        {
            return None;
        }
        let id = self.nodes.len();
        self.nodes.push(Node { rule, children });
        self.ids.insert(g, id);
        Some(id)
    }
    pub fn compile(&self, s: &Statement) -> Option<Certificate> {
        let root = self.lookup(&Goal::new(s)?)?;
        let mut used = vec![false; root + 1];
        used[root] = true;
        for i in (0..=root).rev() {
            if used[i] {
                for &j in &self.nodes[i].children {
                    used[j] = true
                }
            }
        }
        let mut new_ids = vec![0; root + 1];
        let mut nodes = Vec::new();
        for (i, n) in self.nodes.iter().take(root + 1).enumerate() {
            if used[i] {
                new_ids[i] = nodes.len();
                nodes.push(Node {
                    rule: n.rule.clone(),
                    children: n.children.iter().map(|j| new_ids[*j]).collect(),
                })
            }
        }
        let certificate = Certificate {
            version: Certificate::VERSION,
            nodes,
        };
        certificate.checked(s)?;
        Some(certificate)
    }
}

/// Immutable rule expansion. The generated goals and parent cannot be swapped.
pub struct Expansion {
    parent: Goal,
    rule: Rule,
    sub: Vec<Goal>,
}
impl Expansion {
    pub fn new(parent: Goal, rule: Rule) -> Option<Self> {
        let sub = parent.expand(&rule)?;
        Some(Self { parent, rule, sub })
    }
    pub fn children(&self) -> &[Goal] {
        &self.sub
    }
}
