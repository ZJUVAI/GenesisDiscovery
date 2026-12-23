//! Inspect one direct algebraic reduction of each unknown real statement.
//! This diagnostic does not run search or read expected answers.
use expr::{Forms, Poly, PolyLimits, RelOp, parse_relation};
use prover::ProverConfig;
use serde::Deserialize;
use std::{collections::BTreeMap, fs, path::PathBuf};
use verify::Problem;

#[derive(Deserialize)]
struct Statement {
    id: String,
    variables: Vec<String>,
    assumptions: Vec<String>,
    goal: String,
}
#[derive(Deserialize)]
struct Row {
    id: String,
    evidence: String,
    task: String,
    reason: Option<String>,
    domain_violation: Option<verify::DomainViolationCert>,
}

fn stage(p: &Problem, task: &str, forms: &Forms) -> &'static str {
    if task == "bound" {
        return "free bound parameter";
    }
    if task == "relation" {
        return "relation selection";
    }
    if forms.functions.contains("abs") {
        return "absolute value";
    }
    let fixed = p.fixed_power_goal();
    if forms.variable_power && fixed.is_none() {
        return "symbolic exponent";
    }
    let p = fixed.as_ref().unwrap_or(p);
    let limits = PolyLimits::default();
    let Some((mut b, l, r)) = proof::lift_roots(p, limits, true) else {
        return "root lifting failed";
    };
    if !b.guard_all_denominators(&l) || !b.guard_all_denominators(&r) {
        return "missing denominator guard";
    }
    let diff = || {
        let (n, d) = Poly::rational_from_expr(&l, limits).ok()?;
        let (m, e) = Poly::rational_from_expr(&r, limits).ok()?;
        n.mul(&e, limits)
            .ok()?
            .sub(&m.mul(&d, limits).ok()?, limits)
            .ok()
    };
    let Some(poly) = diff() else {
        return "polynomial conversion failed";
    };
    if p.goal.op == RelOp::Eq {
        return "polynomial equality";
    }
    let config = ProverConfig::default();
    if p.variables.len() + b.radical_lifts.len() > config.max_sos_vars {
        return "above SOS variable budget";
    }
    if poly.degree() > config.max_sos_degree {
        return "above SOS degree budget";
    }
    "within goal size budgets"
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let inputs = PathBuf::from(args.next().ok_or("missing input directory")?);
    let results = PathBuf::from(args.next().ok_or("missing results directory")?);
    let mut real_rows = 0usize;
    let mut domain_replayed = 0usize;
    let mut counts = BTreeMap::new();
    let mut features = BTreeMap::new();
    let mut cases = BTreeMap::new();
    for entry in fs::read_dir(results)? {
        let path = entry?.path();
        let Some(stem) = path
            .file_name()
            .and_then(|s| s.to_str())
            .and_then(|s| s.strip_suffix("_rows.jsonl"))
        else {
            continue;
        };
        let mut rows = BTreeMap::new();
        for line in fs::read_to_string(&path)?.lines() {
            let row: Row = serde_json::from_str(line)?;
            if row.task == "pcf" {
                continue;
            }
            if rows.insert(row.id.clone(), row).is_some() {
                return Err("duplicate result".into());
            }
        }
        if rows.is_empty() {
            continue;
        }
        for line in fs::read_to_string(inputs.join(format!("{stem}.jsonl")))?.lines() {
            let s: Statement = serde_json::from_str(line)?;
            let row = rows.remove(&s.id).ok_or("missing result")?;
            real_rows += 1;
            if (row.reason.as_deref() == Some("undefined_at_witness"))
                != row.domain_violation.is_some()
                || (row.domain_violation.is_some() && row.evidence != "unknown")
            {
                return Err(format!("{}: inconsistent domain evidence", s.id).into());
            }
            if row.evidence != "unknown" {
                continue;
            }
            let p = Problem {
                variables: s.variables,
                assumptions: s
                    .assumptions
                    .iter()
                    .map(|a| parse_relation(a))
                    .collect::<Result<_, _>>()?,
                goal: parse_relation(&s.goal)?,
            };
            if let Some(c) = row.domain_violation {
                if !verify::verify_domain_violation(&p, &c) {
                    return Err(format!("{}: invalid domain evidence", s.id).into());
                }
                domain_replayed += 1;
            }
            let mut forms = Forms::default();
            let mut denominator = false;
            for r in p.assumptions.iter().chain([&p.goal]) {
                for e in [&r.lhs, &r.rhs] {
                    forms.include(e);
                    denominator |= e.denominators().iter().any(|d| !d.free_vars().is_empty());
                }
            }
            for (has, name) in [
                (denominator, "variable denominator"),
                (
                    forms.fractional_power || forms.functions.contains("sqrt"),
                    "roots or fractional powers",
                ),
                (forms.variable_power, "nonconstant exponent"),
                (forms.functions.contains("abs"), "absolute value"),
                (
                    p.assumptions.iter().any(|r| r.op == RelOp::Eq),
                    "equality assumption",
                ),
                (
                    p.assumptions
                        .iter()
                        .any(|r| matches!(r.op, RelOp::Gt | RelOp::Lt)),
                    "strict assumption",
                ),
            ] {
                if has {
                    *features.entry(name).or_insert(0usize) += 1;
                }
            }
            let label = stage(&p, &row.task, &forms);
            *counts.entry(label).or_insert(0usize) += 1;
            cases.insert(format!("{stem}/{}", s.id), label);
        }
        if !rows.is_empty() {
            return Err("unmatched results".into());
        }
    }
    if real_rows == 0 {
        return Err("no real results".into());
    }
    println!(
        "{}",
        serde_json::to_string_pretty(
            &serde_json::json!({"total":cases.len(),"domain_replayed":domain_replayed,"features":features,"stages":counts,"cases":cases})
        )?
    );
    Ok(())
}
