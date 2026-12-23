//! Policies propose actions. Only the engine can commit a checked derivation.
use crate::StepAction;
use expr::{Expr, logic::Formula as F};
use verify::logic::{Goal, Rule};

pub enum Action {
    Logic(Rule),
    Partition,
    Named(&'static str),
    Arithmetic,
    Transform,
    Refute,
    Reduce(StepAction),
}
pub trait Policy: Sync {
    fn actions(&self, g: &Goal) -> Vec<Action>;
}
#[derive(Default)]
pub struct Standard {
    pub witnesses: Vec<Expr>,
}

fn fresh(g: &Goal) -> String {
    (0usize..)
        .map(|i| format!("v{i}"))
        .find(|x| g.context.lookup(x).is_none())
        .unwrap_or_default()
}
impl Policy for Standard {
    fn actions(&self, g: &Goal) -> Vec<Action> {
        let mut moves = Vec::new();
        let facts = g.context.facts();
        for (i, f) in facts.iter().enumerate() {
            if **f == g.target {
                return vec![Action::Logic(Rule::Assume(i))];
            }
            if **f == F::False {
                return vec![Action::Logic(Rule::Abort(i))];
            }
        }
        match &g.target {
            F::True => moves.push(Action::Logic(Rule::Truth)),
            F::And(..) => moves.push(Action::Logic(Rule::Pair)),
            F::Or(..) => {
                for left in [true, false] {
                    moves.push(Action::Logic(Rule::Choose(left)))
                }
            }
            F::Implies(..) | F::Not(_) => moves.push(Action::Logic(Rule::Intro)),
            F::Forall(..) => moves.push(Action::Logic(Rule::Fresh(fresh(g)))),
            F::Exists(..) => {
                for w in self
                    .witnesses
                    .iter()
                    .cloned()
                    .chain(g.context.variables().into_iter().map(|(x, _)| Expr::var(x)))
                    .chain([Expr::int(0), Expr::int(1)])
                {
                    moves.push(Action::Logic(Rule::Witness(w)))
                }
            }
            F::Atom(_) | F::False => {
                if g.context.variables().len() == 1 {
                    moves.push(Action::Partition)
                }
            }
        }
        for (i, f) in facts.iter().enumerate() {
            match f {
                F::And(a, b) if !facts.contains(&a.as_ref()) || !facts.contains(&b.as_ref()) => {
                    moves.push(Action::Logic(Rule::Split(i)))
                }
                F::Or(a, b) if !facts.contains(&a.as_ref()) && !facts.contains(&b.as_ref()) => {
                    moves.push(Action::Logic(Rule::Cases(i)))
                }
                F::Implies(a, b) if facts.contains(&a.as_ref()) && !facts.contains(&b.as_ref()) => {
                    moves.push(Action::Logic(Rule::Apply(i)))
                }
                F::Not(a) if facts.contains(&a.as_ref()) => {
                    moves.push(Action::Logic(Rule::Apply(i)))
                }
                F::Forall(..) => {
                    for (x, _) in g.context.variables() {
                        let w = Expr::var(x);
                        if f.open(&g.context, &w).is_some_and(|q| !facts.contains(&&q)) {
                            moves.push(Action::Logic(Rule::Specialize(i, w)))
                        }
                    }
                }
                F::Exists(_, body)
                    if !facts.iter().skip(i + 1).any(|a| {
                        g.context
                            .variables()
                            .iter()
                            .any(|(x, _)| f.open(&g.context, &Expr::var(x)).as_ref() == Some(*a))
                    }) && **body != F::True =>
                {
                    moves.push(Action::Logic(Rule::Unpack(i, fresh(g))))
                }
                _ => (),
            }
        }
        if matches!(g.target, F::Atom(_) | F::False) {
            moves.push(Action::Arithmetic)
        }
        moves
    }
}

/// A policy can register new actions without access to the proof builder.
pub trait Theory: Sync {
    fn propose(&self, goal: &Goal, actions: &mut Vec<Action>);
}
pub struct Registry<'a> {
    pub modules: Vec<&'a dyn Theory>,
    pub fallback: &'a dyn Policy,
}
impl Policy for Registry<'_> {
    fn actions(&self, g: &Goal) -> Vec<Action> {
        let mut actions = vec![];
        for module in &self.modules {
            module.propose(g, &mut actions)
        }
        actions.extend(self.fallback.actions(g));
        actions
    }
}
