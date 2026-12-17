//! Demand-gated L0 egglog 3.0.0 program for equality saturation and partial-order
//! (`pos`, `nonneg`, `nz`, `le`, `lt`) reasoning without polynomial expansion blowup.

use crate::bridge::{EGraphBudget, expr_to_egglog};
use expr::{Expr, RelOp, Relation};
use num_traits::Signed;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum EGraphError {
    #[error("egglog error: {0}")]
    Egglog(#[from] egglog::Error),
}

/// Demand-gated L0 rules in egglog 3.0.0:
/// - No unconstrained AC/distributive polynomial expansion (handled by `expr::Poly`).
/// - All monotonicity / sign propagation rules fire ONLY on existing e-graph terms.
const EGGLOG_PRELUDE: &str = r#"
(datatype Math
  (Rat i64 i64)
  (HugeRat String)
  (Var String)
  (Neg Math)
  (Add Math Math)
  (Sub Math Math)
  (Mul Math Math)
  (Div Math Math)
  (Pow Math Math)
  (Sqrt Math)
  (Call1 String Math)
  (Opaque String))

(relation pos (Math))
(relation nonneg (Math))
(relation nz (Math))
(relation le (Math Math))
(relation lt (Math Math))

; Constant sign axioms
(rule ((= x (Rat n d)) (> n 0) (> d 0)) ((pos x)))
(rule ((= x (Rat 0 d)) (> d 0)) ((nonneg x)))
(rule ((= x (Rat n d)) (!= n 0) (> d 0)) ((nz x)))

; Order hierarchy
(rule ((pos x)) ((nonneg x) (nz x)))
(rule ((lt a b)) ((le a b)))

; Safe non-expanding algebraic identities
(rewrite (Add x (Rat 0 1)) x)
(rewrite (Add (Rat 0 1) x) x)
(rewrite (Sub x (Rat 0 1)) x)
(rewrite (Sub x x) (Rat 0 1))
(rewrite (Mul x (Rat 1 1)) x)
(rewrite (Mul (Rat 1 1) x) x)
(rewrite (Mul x (Rat 0 1)) (Rat 0 1))
(rewrite (Mul (Rat 0 1) x) (Rat 0 1))
(rewrite (Div x (Rat 1 1)) x)
(rewrite (Neg (Neg x)) x)
(rewrite (Pow x (Rat 1 1)) x)

; Guarded rational cancellations (ONLY when denominator is proven non-zero)
(rule ((= t (Div (Rat 0 1) x)) (nz x)) ((union t (Rat 0 1))))
(rule ((= t (Div x x)) (nz x)) ((union t (Rat 1 1))))
(rule ((= t (Mul (Div a b) b)) (nz b)) ((union t a)))
(rule ((= t (Mul b (Div a b))) (nz b)) ((union t a)))
(rule ((= t (Div (Mul a b) b)) (nz b)) ((union t a)))
(rule ((= t (Div (Mul b a) b)) (nz b)) ((union t a)))

; Guarded radical identity: (sqrt(x))^2 = x when x >= 0
(rule ((= t (Pow (Sqrt x) (Rat 2 1))) (nonneg x)) ((union t x)))
(rule ((= t (Mul (Sqrt x) (Sqrt x))) (nonneg x)) ((union t x)))
(rule ((= t (Sqrt x)) (nonneg x)) ((nonneg t)))
(rule ((= t (Sqrt x)) (pos x)) ((pos t)))

; Demand-gated sign propagation (never constructs new Math terms)
(rule ((= s (Add a b)) (pos a) (pos b)) ((pos s)))
(rule ((= s (Add a b)) (pos a) (nonneg b)) ((pos s)))
(rule ((= s (Add a b)) (nonneg a) (pos b)) ((pos s)))
(rule ((= s (Add a b)) (nonneg a) (nonneg b)) ((nonneg s)))

(rule ((= p (Mul a b)) (pos a) (pos b)) ((pos p)))
(rule ((= p (Mul a b)) (nonneg a) (nonneg b)) ((nonneg p)))
(rule ((= p (Mul a b)) (nz a) (nz b)) ((nz p)))

(rule ((= q (Div a b)) (pos a) (pos b)) ((pos q)))
(rule ((= q (Div a b)) (nonneg a) (pos b)) ((nonneg q)))
(rule ((= q (Div a b)) (nz a) (nz b)) ((nz q)))

; Demand-gated square non-negativity (ONLY for squares already in the e-graph)
(rule ((= s (Pow a (Rat 2 1)))) ((nonneg s)))
(rule ((= s (Pow a (Rat 2 1))) (nz a)) ((pos s)))
(rule ((= s (Mul a a))) ((nonneg s)))
(rule ((= s (Mul a a)) (nz a)) ((pos s)))

; Demand-gated partial-order transitivity and monotonicity
(rule ((le a b) (le b c)) ((le a c)))
(rule ((lt a b) (le b c)) ((lt a c)))
(rule ((le a b) (lt b c)) ((lt a c)))
(rule ((= s1 (Add a c)) (= s2 (Add b d)) (le a b) (le c d)) ((le s1 s2)))
(rule ((= s1 (Add a c)) (= s2 (Add b d)) (lt a b) (le c d)) ((lt s1 s2)))
(rule ((= s1 (Add a c)) (= s2 (Add b d)) (le a b) (lt c d)) ((lt s1 s2)))
(rule ((= p1 (Mul a c)) (= p2 (Mul b c)) (le a b) (nonneg c)) ((le p1 p2)))
(rule ((= p1 (Mul a c)) (= p2 (Mul b c)) (lt a b) (pos c)) ((lt p1 p2)))
"#;

/// Stateful native `egglog 3.0.0` session with bounded saturation.
pub struct EGraphSession {
    egraph: egglog::EGraph,
    budget: EGraphBudget,
    next_id: usize,
}

impl EGraphSession {
    pub fn new(budget: EGraphBudget) -> Result<Self, EGraphError> {
        let mut egraph = egglog::EGraph::default();
        egraph.parse_and_run_program(None, EGGLOG_PRELUDE)?;
        Ok(Self {
            egraph,
            budget,
            next_id: 0,
        })
    }

    /// Intern an expression into the e-graph so demand-gated rules can observe it.
    pub fn add_expr(&mut self, e: &Expr) -> Result<String, EGraphError> {
        let name = format!("__e{}", self.next_id);
        self.next_id += 1;
        let enc = expr_to_egglog(e);
        self.egraph
            .parse_and_run_program(None, &format!("(let {name} {enc})"))?;
        Ok(name)
    }

    /// Assert a problem relation as an e-graph union or Datalog fact.
    pub fn assert_relation(&mut self, rel: &Relation) -> Result<(), EGraphError> {
        let l = expr_to_egglog(&rel.lhs);
        let r = expr_to_egglog(&rel.rhs);
        let cmd = match rel.op {
            RelOp::Eq => format!("(union {l} {r})"),
            RelOp::Ge => {
                if is_zero_expr(&rel.rhs) {
                    format!("(nonneg {l}) (le (Rat 0 1) {l})")
                } else {
                    format!("(le {r} {l})")
                }
            }
            RelOp::Gt => {
                if is_zero_expr(&rel.rhs) {
                    format!("(pos {l}) (lt (Rat 0 1) {l})")
                } else {
                    format!("(lt {r} {l})")
                }
            }
            RelOp::Le => {
                if is_zero_expr(&rel.lhs) {
                    format!("(nonneg {r}) (le (Rat 0 1) {r})")
                } else {
                    format!("(le {l} {r})")
                }
            }
            RelOp::Lt => {
                if is_zero_expr(&rel.lhs) {
                    format!("(pos {r}) (lt (Rat 0 1) {r})")
                } else {
                    format!("(lt {l} {r})")
                }
            }
            RelOp::Ne => {
                if is_zero_expr(&rel.rhs) {
                    format!("(nz {l})")
                } else {
                    format!("(nz (Sub {l} {r}))")
                }
            }
        };
        self.egraph.parse_and_run_program(None, &cmd)?;
        Ok(())
    }

    /// Run bounded equality saturation + Datalog fixed point.
    pub fn saturate(&mut self) -> Result<(), EGraphError> {
        let iters = self.budget.max_iterations;
        self.egraph
            .parse_and_run_program(None, &format!("(run {iters})"))?;
        Ok(())
    }

    pub fn check_equal(&mut self, a: &Expr, b: &Expr) -> bool {
        let cmd = format!("(check (= {} {}))", expr_to_egglog(a), expr_to_egglog(b));
        self.egraph.parse_and_run_program(None, &cmd).is_ok()
    }

    pub fn check_pos(&mut self, a: &Expr) -> bool {
        let cmd = format!("(check (pos {}))", expr_to_egglog(a));
        self.egraph.parse_and_run_program(None, &cmd).is_ok()
    }

    pub fn check_nonneg(&mut self, a: &Expr) -> bool {
        let cmd = format!("(check (nonneg {}))", expr_to_egglog(a));
        self.egraph.parse_and_run_program(None, &cmd).is_ok()
    }

    pub fn check_nz(&mut self, a: &Expr) -> bool {
        let cmd = format!("(check (nz {}))", expr_to_egglog(a));
        self.egraph.parse_and_run_program(None, &cmd).is_ok()
    }

    pub fn check_le(&mut self, a: &Expr, b: &Expr) -> bool {
        let cmd = format!("(check (le {} {}))", expr_to_egglog(a), expr_to_egglog(b));
        self.egraph.parse_and_run_program(None, &cmd).is_ok()
    }

    pub fn check_lt(&mut self, a: &Expr, b: &Expr) -> bool {
        let cmd = format!("(check (lt {} {}))", expr_to_egglog(a), expr_to_egglog(b));
        self.egraph.parse_and_run_program(None, &cmd).is_ok()
    }
}

fn is_zero_expr(e: &Expr) -> bool {
    matches!(e, Expr::Num(r) if !r.is_positive() && !r.is_negative())
}
