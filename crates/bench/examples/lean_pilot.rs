//! Export benchmark statements through expr and time the unchanged Rust solvers.
use expr::{Expr, PolyLimits, RelOp, Relation, parse_relation};
use prover::{BaselineStrategy, ProverConfig, SolveOutcome, Strategy, sos::prove_inequality_sos};
use serde::Deserialize;
use serde_json::json;
use std::{
    hint::black_box,
    io::{self, BufRead},
    time::Instant,
};
use verify::{Problem, verify_counterexample, verify_proof};

#[derive(Deserialize)]
struct Row {
    variables: Vec<String>,
    assumptions: Vec<String>,
    goal: String,
}
struct Render<'a> {
    vars: &'a [String],
    guards: Vec<String>,
    poly: bool,
    extended: bool,
}
impl Render<'_> {
    fn term(&mut self, e: &Expr) -> Option<String> {
        use Expr::*;
        Some(match e {
            Num(n) if n.is_integer() => format!("({} : ℝ)", n.numer()),
            Num(n) => format!("(({} : ℝ) / {})", n.numer(), n.denom()),
            Var(x) => format!("v{}", self.vars.iter().position(|v| v == x)?),
            Neg(x) => format!("(-{})", self.term(x)?),
            Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) => {
                let x = self.term(a)?;
                let y = self.term(b)?;
                let op = match e {
                    Add(..) => "+",
                    Sub(..) => "-",
                    Mul(..) => "*",
                    _ => {
                        if !matches!(b.as_ref(),Num(n) if n.numer()!=&0.into()) {
                            self.poly = false;
                            self.guards.push(format!("{y} ≠ 0"));
                        }
                        "/"
                    }
                };
                format!("({x} {op} {y})")
            }
            Pow(a, b) => {
                let n = b.eval_rational(&Default::default()).ok()?;
                if self.extended
                    && !n.is_integer()
                    && n.numer() > &0.into()
                    && n.denom() <= &6.into()
                    && n.numer() <= &64.into()
                {
                    let x = self.term(a)?;
                    self.guards.push(format!("0 ≤ {x}"));
                    self.poly = false;
                    let root = if *n.denom() == 2.into() {
                        format!("(Real.sqrt {x})")
                    } else {
                        format!("({x} ^ ((1 : ℝ) / {}))", n.denom())
                    };
                    return Some(if *n.numer() == 1.into() {
                        root
                    } else {
                        format!("({root} ^ ({} : ℕ))", n.numer())
                    });
                }
                if !n.is_integer() || n.to_integer() < 0.into() || n.to_integer() > 64.into() {
                    return None;
                }
                format!("({} ^ ({} : ℕ))", self.term(a)?, n.to_integer())
            }
            Call(f, args) if self.extended && f == "abs" && args.len() == 1 => {
                self.poly = false;
                format!("(abs {})", self.term(&args[0])?)
            }
            Call(f, args) if f == "sqrt" && args.len() == 1 => {
                self.poly = false;
                let x = self.term(&args[0])?;
                self.guards.push(format!("0 ≤ {x}"));
                format!("(Real.sqrt {x})")
            }
            _ => return None,
        })
    }
    fn rel(&mut self, r: &Relation) -> Option<String> {
        let op = match r.op {
            RelOp::Eq => "=",
            RelOp::Ge => "≥",
            RelOp::Le => "≤",
            RelOp::Ne => "≠",
            RelOp::Gt => ">",
            RelOp::Lt => "<",
        };
        Some(format!(
            "({} {op} {})",
            self.term(&r.lhs)?,
            self.term(&r.rhs)?
        ))
    }
}
fn export(p: &Problem, extended: bool) -> Option<(String, bool)> {
    let mut r = Render {
        vars: &p.variables,
        guards: vec![],
        poly: true,
        extended,
    };
    let mut s = String::new();
    for i in 0..p.variables.len() {
        s.push_str(&format!("∀ (v{i} : ℝ), "));
    }
    for a in &p.assumptions {
        let rel = r.rel(a)?;
        for g in r.guards.drain(..) {
            s.push_str(&format!("({g}) → "));
        }
        s.push_str(&format!("{rel} → "));
    }
    let goal = r.rel(&p.goal)?;
    r.guards.sort();
    r.guards.dedup();
    for g in &r.guards {
        s.push_str(&format!("({g}) ∧ "));
    }
    s.push_str(&goal);
    Some((
        s,
        r.poly && matches!(p.goal.op, RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt),
    ))
}
fn discover(n: u64) -> Vec<u64> {
    let mut result = vec![];
    for a in 1..=n {
        for b in a..=n {
            let mut c = u64::MAX;
            for x in 1..=32 {
                for y in 1..=32 {
                    c = c.min((a * x * x + b * y * y) / (x * y));
                }
            }
            result.push(c);
        }
    }
    result
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mode = std::env::args().nth(1).ok_or("mode")?;
    if mode == "discover" {
        for _ in 0..8 {
            let t = Instant::now();
            let v = discover(black_box(16));
            let ns = t.elapsed().as_nanos();
            println!("{}", json!({"ns":ns,"values":v}));
        }
        return Ok(());
    }
    for line in io::stdin().lock().lines() {
        let line = line?;
        let row: Row = serde_json::from_str(&line)?;
        let p = Problem {
            variables: row.variables,
            assumptions: row
                .assumptions
                .iter()
                .map(|s| parse_relation(s))
                .collect::<Result<_, _>>()?,
            goal: parse_relation(&row.goal)?,
        };
        if matches!(mode.as_str(), "export" | "extended") {
            println!(
                "{}",
                serde_json::to_string(&export(&p, mode == "extended"))?
            );
            continue;
        }
        let cfg = ProverConfig::default();
        let limits = PolyLimits::default();
        let start = Instant::now();
        let result = match mode.as_str() {
            "sos" => prove_inequality_sos(
                &p,
                cfg.max_multiplier_degree,
                cfg.max_sos_degree,
                cfg.max_sos_vars,
                limits,
            )
            .map(SolveOutcome::Proved)
            .unwrap_or(SolveOutcome::Unknown {
                reason: "no certificate".into(),
            }),
            "full" => BaselineStrategy.solve(&p, &cfg),
            _ => return Err("unknown mode".into()),
        };
        let ns = start.elapsed().as_nanos();
        let t = Instant::now();
        let status = match result {
            SolveOutcome::Proved(ref c) => {
                verify_proof(&p, c, limits)?;
                "proved"
            }
            SolveOutcome::Disproved(ref c) => {
                verify_counterexample(&p, c)?;
                "disproved"
            }
            _ => "unknown",
        };
        let replay = t.elapsed().as_nanos();
        println!(
            "{}",
            json!({"status":status,"ns":ns,"replay_ns":if status=="unknown"{None}else{Some(replay)}})
        );
    }
    Ok(())
}
