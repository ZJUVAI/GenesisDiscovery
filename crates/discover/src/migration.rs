//! Import untrusted legacy rows. A failed annotation does not erase a valid theorem.
use crate::{Result, evidence::*, knowledge::Library};
use expr::{Expr, PolyLimits, logic::Statement, parse, parse_relation};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs::{File, create_dir},
    io::{BufRead, BufReader, Write},
    path::Path,
};
use verify::{
    PcfGoal, Problem, ProofCert,
    logic::{Certificate, Node, Rule},
    optimum::{Optimum, Status, Witness},
};

#[derive(Deserialize)]
struct LegacyL1 {
    id: String,
    variables: Vec<String>,
    assumptions: Vec<String>,
    statement: String,
    constant: Option<String>,
    cert: ProofCert,
}

impl LegacyL1 {
    fn replay(&self) -> Result<Problem> {
        let mut goal = parse_relation(&self.statement)?;
        if let Some(c) = &self.constant {
            let rhs = parse(c)?;
            if rhs != goal.rhs || !rhs.free_vars().is_empty() {
                return Err("constant does not match the closed right side".into());
            }
            if let Ok(q) = rhs.eval_rational(&BTreeMap::new()) {
                goal.rhs = Expr::Num(q);
            }
        }
        let assumptions = self
            .assumptions
            .iter()
            .map(|a| parse_relation(a))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let problem = Problem {
            variables: self.variables.clone(),
            assumptions,
            goal,
        };
        problem.check_proof(&self.cert, PolyLimits::default())?;
        Ok(problem)
    }
}

#[derive(Deserialize)]
struct LegacyParametric {
    id: String,
    params: BTreeMap<String, i64>,
    variables: Vec<String>,
    assumptions: Vec<String>,
    template_goal: String,
    sharp_constant: String,
    #[serde(default)]
    witness: Option<BTreeMap<String, String>>,
    #[serde(default)]
    cert: Option<ProofCert>,
}

#[derive(Deserialize)]
struct LegacyEvo {
    id: String,
    variables: Vec<String>,
    assumptions: Vec<String>,
    goal: String,
    sharp_constant: String,
    equality_points: Vec<String>,
    cert: ProofCert,
}

#[derive(Serialize)]
struct Audit {
    file: String,
    line: usize,
    source_id: String,
    disposition: String,
    records: Vec<String>,
    issues: Vec<String>,
}
pub(crate) fn point(vars: &[String], s: &str) -> Result<Point> {
    let coords = s
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .ok_or("no explicit coordinates")?
        .split(',')
        .collect::<Vec<_>>();
    if coords.len() != vars.len() {
        return Err("wrong dimension".into());
    }
    vars.iter()
        .zip(coords)
        .map(|(x, v)| Ok((x.clone(), parse(v)?.eval_rational(&BTreeMap::new())?)))
        .collect()
}
pub(crate) fn problem(vars: Vec<String>, assumptions: Vec<String>, goal: &str) -> Result<Problem> {
    Ok(Problem {
        variables: vars,
        assumptions: assumptions
            .iter()
            .map(|s| parse_relation(s))
            .collect::<std::result::Result<_, _>>()?,
        goal: parse_relation(goal)?,
    })
}

fn convert(kind: &str, line: &str, a: &mut Audit) -> Result<Vec<Record>> {
    let mut params = BTreeMap::new();
    let mut points = vec![];
    let (p, cert) = match kind {
        "l1_lemmas" => {
            let l: LegacyL1 = serde_json::from_str(line)?;
            a.source_id = l.id.clone();
            (l.replay()?, l.cert)
        }
        "parametric_candidates" => {
            let t: LegacyParametric = serde_json::from_str(line)?;
            a.source_id = t.id;
            params = t.params;
            let mut p = problem(t.variables, t.assumptions, &t.template_goal)?;
            let x = parse(&t.sharp_constant)?;
            if !x.free_vars().is_empty()
                || p.goal.rhs != Expr::var("C")
                || p.variables.iter().any(|v| v == "C")
            {
                return Err("invalid bound template".into());
            }
            p.goal.rhs = x
                .eval_rational(&BTreeMap::new())
                .map(Expr::Num)
                .unwrap_or(x);
            if let Some(w) = t.witness {
                points.push((
                    "point".into(),
                    w.into_iter()
                        .map(|(x, v)| Ok((x, parse(&v)?.eval_rational(&BTreeMap::new())?)))
                        .collect::<Result<Point>>(),
                ));
            }
            (p, t.cert.ok_or("missing proof")?)
        }
        "evo_inequalities" => {
            let t: LegacyEvo = serde_json::from_str(line)?;
            a.source_id = t.id;
            let p = problem(t.variables, t.assumptions, &t.goal)?;
            for label in t.equality_points {
                let x = point(&p.variables, &label);
                points.push((label, x));
            }
            if parse(&t.sharp_constant).ok().as_ref() != Some(&p.goal.rhs) {
                a.issues
                    .push("constant label differs from source expression".into());
            }
            (p, t.cert)
        }
        "discovered_pcfs" => {
            let t: prover::DiscoveredPcf = serde_json::from_str(line)?;
            let r = parse_relation(&t.relation)?;
            if r.lhs != Expr::var("x") || r.op != expr::RelOp::Eq || !r.rhs.free_vars().is_empty() {
                return Err(
                    "missing closed target or reference PCF for the saved transform".into(),
                );
            }
            let goal = PcfGoal::EqualsExpr {
                pcf: t.pcf,
                target: r.rhs,
            };
            return Ok(vec![Record::checked(
                Source {
                    claim: Claim::Pcf(Box::new(goal)),
                    parameters: params,
                },
                Evidence::Pcf(Box::new(t.proof.ok_or("missing PCF proof")?)),
                a.attempt(),
            )?]);
        }
        _ => return Err("unsupported source".into()),
    };
    let record = |claim, e| {
        Record::checked(
            Source {
                claim,
                parameters: params.clone(),
            },
            e,
            a.attempt(),
        )
    };
    let global = Certificate::from(cert);
    let mut out = vec![record(
        Claim::Formula(Statement::from(&p)),
        Evidence::Proof(global.clone()),
    )?];
    let mut issues = vec![];
    let mut attained = false;
    for (label, x) in points {
        let Ok(x) = x else {
            issues.push(format!("unresolved coordinates {label}"));
            continue;
        };
        let Ok(eq) = record(
            Claim::Equality(Box::new(p.clone()), x.clone()),
            Evidence::Equality,
        ) else {
            issues.push(format!("unverified equality {label}"));
            continue;
        };
        out.push(eq);
        if !attained && p.goal.rhs.free_vars().is_empty() {
            let witness = Witness::Point(x.into_iter().map(|(k, v)| (k, Expr::Num(v))).collect());
            let local = Certificate {
                version: Certificate::VERSION,
                nodes: vec![Node {
                    rule: Rule::Real,
                    children: vec![],
                }],
            };
            let opt = Optimum {
                global: global.clone(),
                local,
                witness,
            };
            if let Ok(r) = record(
                Claim::Optimum(Box::new(p.clone()), Status::Attained),
                Evidence::Optimum(Box::new(opt)),
            ) {
                out.push(r);
                attained = true
            }
        }
    }
    if !attained && kind != "l1_lemmas" {
        issues.push("optimality open".into())
    }
    a.issues.extend(issues);
    Ok(out)
}
impl Audit {
    fn attempt(&self) -> Attempt {
        Attempt {
            source_id: self.source_id.clone(),
            generator: self.file.clone(),
            reason: "source replay".into(),
            ..Default::default()
        }
    }
}

pub fn import(path: &Path, out: &Path) -> Result<()> {
    let mut lib = Library::default();
    create_dir(out)?;
    let mut report = File::create(out.join("audit.jsonl"))?;
    for kind in [
        "l1_lemmas",
        "parametric_candidates",
        "evo_inequalities",
        "discovered_pcfs",
    ] {
        let file = format!("{kind}.jsonl");
        let input = File::open(path.join(&file))?;
        for (i, line) in BufReader::new(input).lines().enumerate() {
            let mut a = Audit {
                file: file.clone(),
                line: i + 1,
                source_id: format!("{kind}-{}", i + 1),
                disposition: "accepted".into(),
                records: vec![],
                issues: vec![],
            };
            match convert(kind, &line?, &mut a) {
                Ok(rows) => {
                    for row in rows {
                        a.records.push(row.id.clone());
                        lib.insert(row)?
                    }
                }
                Err(e) => {
                    a.disposition = "quarantined".into();
                    a.issues.push(e.to_string());
                }
            }
            serde_json::to_writer(&mut report, &a)?;
            writeln!(report)?;
        }
    }
    lib.export(&out.join("records.jsonl"))
}
