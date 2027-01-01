//! Transfer a set of polynomial terms. The parent checks and the target
//! checks are independent. A wrong guess cannot change the full system.
pub mod reuse;
pub mod reverse;
use super::{Evidence, Law, Order, Pencil, Report, System, Task, q};
use num_traits::Zero;
use serde::Serialize;

#[derive(Serialize)]
pub struct Transfer {
    pub terms: Vec<usize>,
    pub reports: Vec<Report>,
}

pub fn transfer(
    parents: &[(Pencil, Law)],
    tasks: &[Task],
    limit: usize,
    prefix: bool,
) -> Option<Transfer> {
    if !(1..=16).contains(&parents.len()) {
        return None;
    }
    let mut keep = [false; 16];
    for (p, w) in parents {
        if p.constant.len() != 2 || w.coefficients.len() != 3 {
            return None;
        }
        w.check(p)?;
        for a in &w.coefficients {
            for (i, row) in a.iter().enumerate() {
                for (j, c) in row.iter().enumerate() {
                    if i >= 4 || j >= 4 {
                        return None;
                    }
                    if !c.is_zero() {
                        for k in 0..=i {
                            keep[4 * k..=4 * k + j].fill(true);
                        }
                    }
                }
            }
        }
    }
    if prefix {
        keep.sort_by(|a, b| b.cmp(a));
    }
    let terms = (0..16).filter(|&j| keep[j]).collect();
    let reports = tasks
        .iter()
        .map(|task| fit(task, limit, &keep))
        .collect::<Option<_>>()?;
    Some(Transfer { terms, reports })
}

fn fit(task: &Task, limit: usize, keep: &[bool; 16]) -> Option<Report> {
    let required = task.width()?;
    if !matches!(task, Task::State(_)) {
        return None;
    }
    let mut full = System {
        pivots: vec![None; required],
        rank: 0,
    };
    let mut guess = System {
        pivots: vec![None; required],
        rank: 0,
    };
    for (j, &active) in keep.iter().enumerate() {
        if !active {
            let mut row = vec![q(0); required + 3];
            row[j] = q(1);
            guess.insert(row)?;
        }
    }
    let mut testing = guess.rank > 0;
    let mut report = Report {
        required,
        trace: vec![],
        attempts: vec![],
        outcome: "ambiguous",
        evidence: None,
    };
    for point in Order::Lines.points().into_iter().take(limit) {
        let row = task.sample(point)?;
        full.insert(row.clone())?;
        report.trace.push((point, full.rank));
        let system = if full.rank == required {
            &full
        } else if testing {
            if guess.insert(row).is_none() {
                testing = false;
                continue;
            }
            if guess.rank < required {
                continue;
            }
            testing = false;
            &guess
        } else {
            continue;
        };
        report.attempts.push(report.trace.len());
        report.evidence = task.certify(system);
        if matches!(report.evidence, Some(Evidence::State(_))) {
            report.outcome = "candidate";
            break;
        }
        if full.rank == required {
            report.outcome = "rejected";
            break;
        }
    }
    Some(report)
}
