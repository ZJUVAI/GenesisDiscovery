//! Exercise every real expression independently of the reference answer.
//! Probe points test evaluation only. They need not satisfy the assumptions.
use crate::schema::TaskKind;
use expr::Interval;
use num_rational::BigRational;
use std::collections::{BTreeMap, BTreeSet};
use verify::Problem;

pub fn probe(p: &Problem, task: TaskKind) -> Result<(), String> {
    let mut vars: BTreeSet<_> = p.variables.iter().cloned().collect();
    if vars.len() != p.variables.len() {
        return Err("duplicate variable".into());
    }
    for a in &p.assumptions {
        for e in [&a.lhs, &a.rhs] {
            if !e.free_vars().is_subset(&vars) {
                return Err(format!("unbound assumption variable in {e}"));
            }
        }
    }
    let mut goal_vars = p.goal.lhs.free_vars();
    goal_vars.extend(p.goal.rhs.free_vars());
    if task == TaskKind::Bound && (!goal_vars.contains("C") || !vars.insert("C".into())) {
        return Err("expected a free bound parameter C".into());
    }
    if !goal_vars.is_subset(&vars) {
        return Err(format!("unbound goal variable in {}", p.goal));
    }
    let mut last = String::new();
    for trial in 0..64_i64 {
        let env: BTreeMap<_, _> = vars
            .iter()
            .enumerate()
            .map(|(i, v)| {
                let i = i as i64;
                let (n, d) = match trial {
                    0 => (i + 2, 7),
                    1 => (1, 1),
                    2 => (i + 1, 1),
                    _ => (
                        1 + (17 * trial + 11 * i + trial * i * i + trial * trial * i) % 31,
                        1 + trial % 13,
                    ),
                };
                (
                    v.clone(),
                    Interval::point(BigRational::new(n.into(), d.into())),
                )
            })
            .collect();
        let result = p
            .assumptions
            .iter()
            .chain([&p.goal])
            .flat_map(|r| [&r.lhs, &r.rhs])
            .try_for_each(|e| {
                e.eval_interval(&env, 64)
                    .map(|_| ())
                    .map_err(|err| format!("{e}: {err}"))
            });
        match result {
            Ok(()) => return Ok(()),
            Err(err) => last = err,
        }
    }
    Err(format!("no joint evaluation point found: {last}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;
    #[test]
    fn check_scope_and_evaluation() -> Result<(), expr::ParseError> {
        let mut p = Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: vec![parse_relation("x>0")?],
            goal: parse_relation("root(x,32)+x^y>=C")?,
        };
        assert!(probe(&p, TaskKind::Bound).is_ok());
        assert!(probe(&p, TaskKind::Prove).is_err());
        p.goal = parse_relation("1/(x-x)>0")?;
        assert!(probe(&p, TaskKind::Prove).is_err());
        p.goal = parse_relation("foo(x)>0")?;
        assert!(probe(&p, TaskKind::Prove).is_err());
        Ok(())
    }
}
