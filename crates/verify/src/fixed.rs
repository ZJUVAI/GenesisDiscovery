//! Eliminate power parameters fixed by explicit equality assumptions.
//! No proposed assignment from the search engine enters this computation.
use crate::Problem;
use expr::{Expr, RelOp};
use std::collections::BTreeMap;

impl Problem {
    /// Keep assumption indices stable. A binding must
    /// follow from an equality and previously established rational bindings.
    pub fn fixed_power_goal(&self) -> Option<Self> {
        if !self
            .assumptions
            .iter()
            .chain([&self.goal])
            .any(|r| has_symbolic_power(&r.lhs) || has_symbolic_power(&r.rhs))
        {
            return None;
        }
        let mut bindings = BTreeMap::new();
        for _ in 0..self.variables.len().min(64) {
            let before = bindings.len();
            for a in self.assumptions.iter().filter(|a| a.op == RelOp::Eq) {
                for (lhs, rhs) in [(&a.lhs, &a.rhs), (&a.rhs, &a.lhs)] {
                    let Expr::Var(v) = lhs else { continue };
                    if bindings.contains_key(v) {
                        continue;
                    }
                    // Restrict new bindings to literals, aliases, simple
                    // fractions and reciprocals. Do not expand power towers.
                    let value = match rhs {
                        Expr::Num(n) => n.clone(),
                        Expr::Var(w) => match bindings.get(w) {
                            Some(Expr::Num(n)) => n.clone(),
                            _ => continue,
                        },
                        Expr::Div(l, r) if matches!((&**l, &**r), (Expr::Num(_), Expr::Num(_))) => {
                            let Ok(n) = rhs.eval_rational(&BTreeMap::new()) else {
                                continue;
                            };
                            n
                        }
                        Expr::Pow(l, r)
                            if matches!(&**l, Expr::Num(_))
                                && **r == Expr::mk_neg(Expr::int(1)) =>
                        {
                            let Ok(n) = rhs.eval_rational(&BTreeMap::new()) else {
                                continue;
                            };
                            n
                        }
                        _ => continue,
                    };
                    if value.numer().bits() <= 32 && value.denom().bits() <= 32 {
                        bindings.insert(v.clone(), Expr::Num(value));
                    }
                }
            }
            if bindings.len() == before {
                break;
            }
        }
        if bindings.is_empty() {
            return None;
        }
        let mut p = self.clone();
        for relation in p.assumptions.iter_mut().chain([&mut p.goal]) {
            if !has_symbolic_power(&relation.lhs) && !has_symbolic_power(&relation.rhs) {
                continue;
            }
            for side in [&mut relation.lhs, &mut relation.rhs] {
                *side = side.substitute(&bindings);
                // A singleton enclosure is an exact equality. A failed evaluation
                // leaves all domain conditions in the expression.
                if small_closed_term(side, 1, &mut 64)
                    && let Ok(iv) = side.eval_interval(&BTreeMap::new(), 64)
                    && iv.lo() == iv.hi()
                {
                    *side = Expr::Num(iv.lo().clone());
                }
                if has_symbolic_power(side) {
                    return None;
                }
            }
        }
        Some(p)
    }
}

fn has_symbolic_power(e: &Expr) -> bool {
    match e {
        Expr::Num(_) | Expr::Var(_) => false,
        Expr::Neg(x) => has_symbolic_power(x),
        Expr::Call(_, xs) => xs.iter().any(has_symbolic_power),
        Expr::Pow(x, y) => !y.free_vars().is_empty() || has_symbolic_power(x),
        Expr::Add(x, y) | Expr::Sub(x, y) | Expr::Mul(x, y) | Expr::Div(x, y) => {
            has_symbolic_power(x) || has_symbolic_power(y)
        }
    }
}

// Bound the optional interval fold. In particular, skip nested powers.
fn small_closed_term(e: &Expr, powers: u8, budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match e {
        Expr::Num(n) => n.numer().bits() <= 64 && n.denom().bits() <= 64,
        Expr::Var(_) => false,
        Expr::Neg(a) => small_closed_term(a, powers, budget),
        Expr::Call(_, args) => args.iter().all(|x| small_closed_term(x, powers, budget)),
        Expr::Pow(a, b) => {
            powers > 0
                && small_closed_term(a, powers - 1, budget)
                && small_closed_term(b, powers - 1, budget)
        }
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
            small_closed_term(a, powers, budget) && small_closed_term(b, powers, budget)
        }
    }
}
