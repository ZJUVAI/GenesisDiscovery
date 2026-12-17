//! Bidirectional AST <-> egglog 3.0.0 bridge and saturation budget settings.

use expr::Expr;
use num_traits::ToPrimitive;
use serde::{Deserialize, Serialize};

/// Resource limits for egglog saturation to prevent e-graph / Datalog blowup.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct EGraphBudget {
    pub max_iterations: usize,
}

impl Default for EGraphBudget {
    fn default() -> Self {
        Self { max_iterations: 6 }
    }
}

fn escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c => out.push(c),
        }
    }
    out
}

/// Encode an `expr::Expr` into an `egglog` `Math` s-expression.
pub fn expr_to_egglog(e: &Expr) -> String {
    match e {
        Expr::Num(r) => {
            if let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64()) {
                format!("(Rat {n} {d})")
            } else {
                format!("(HugeRat \"{}\")", escape_str(&r.to_string()))
            }
        }
        Expr::Var(v) => format!("(Var \"{}\")", escape_str(v)),
        Expr::Neg(a) => format!("(Neg {})", expr_to_egglog(a)),
        Expr::Add(a, b) => format!("(Add {} {})", expr_to_egglog(a), expr_to_egglog(b)),
        Expr::Sub(a, b) => format!("(Sub {} {})", expr_to_egglog(a), expr_to_egglog(b)),
        Expr::Mul(a, b) => format!("(Mul {} {})", expr_to_egglog(a), expr_to_egglog(b)),
        Expr::Div(a, b) => format!("(Div {} {})", expr_to_egglog(a), expr_to_egglog(b)),
        Expr::Pow(base, exp) => {
            format!("(Pow {} {})", expr_to_egglog(base), expr_to_egglog(exp))
        }
        Expr::Call(name, args) => {
            if name == "sqrt" && args.len() == 1 {
                format!("(Sqrt {})", expr_to_egglog(&args[0]))
            } else if args.len() == 1 {
                format!(
                    "(Call1 \"{}\" {})",
                    escape_str(name),
                    expr_to_egglog(&args[0])
                )
            } else {
                format!("(Opaque \"{}\")", escape_str(&e.to_string()))
            }
        }
    }
}
