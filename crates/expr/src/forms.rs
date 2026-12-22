//! Lower finite, scalar notation to the existing exact AST. No cancellation
//! or domain-dependent simplification is permitted here.
use crate::{Expr, ParseError};
use num_traits::{Signed, ToPrimitive};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn call(name: String, mut args: Vec<Expr>) -> Result<Expr, ParseError> {
    let invalid = || ParseError::UnexpectedToken(format!("invalid arguments to {name}"));
    match (name.as_str(), args.len()) {
        ("sum" | "prod" | "mean", n) if n > 0 => {
            // Pair adjacent terms to keep recursion depth logarithmic.
            while args.len() > 1 {
                let mut next = Vec::with_capacity(args.len().div_ceil(2));
                let mut terms = args.into_iter();
                while let Some(a) = terms.next() {
                    next.push(match terms.next() {
                        None => a,
                        Some(b) if name == "prod" => Expr::mk_mul(a, b),
                        Some(b) => Expr::mk_add(a, b),
                    });
                }
                args = next;
            }
            let aggregate = args.pop().ok_or_else(invalid)?;
            Ok(if name == "mean" {
                Expr::mk_div(aggregate, Expr::int(n as i64))
            } else {
                aggregate
            })
        }
        ("square", 1) => Ok(Expr::mk_pow(args.remove(0), Expr::int(2))),
        ("root", 2) => {
            let Expr::Num(n) = &args[1] else {
                return Err(invalid());
            };
            let Some(k) = n
                .to_u32()
                .filter(|k| n.is_integer() && crate::ast::root_degrees(*k).is_some())
            else {
                return Err(invalid());
            };
            let x = args.remove(0);
            Ok(if k == 2 {
                Expr::Call("sqrt".into(), vec![x])
            } else {
                Expr::mk_pow(x, Expr::mk_div(Expr::int(1), Expr::int(i64::from(k))))
            })
        }
        ("abs" | "sqrt", 1) => Ok(Expr::Call(name, args)),
        ("abs" | "sqrt" | "root" | "square" | "sum" | "prod" | "mean", _) => Err(invalid()),
        _ => Ok(Expr::Call(name, args)),
    }
}

/// Features can overlap. They describe syntax, without claiming a proof exists.
#[derive(Debug, Default)]
pub struct Forms {
    pub nodes: usize,
    pub division: bool,
    pub integer_power: bool,
    pub negative_power: bool,
    pub fractional_power: bool,
    pub variable_power: bool,
    pub functions: BTreeSet<String>,
}

impl Forms {
    pub fn include(&mut self, expr: &Expr) {
        let mut todo = vec![expr];
        while let Some(e) = todo.pop() {
            self.nodes += 1;
            match e {
                Expr::Num(_) | Expr::Var(_) => (),
                Expr::Neg(a) => todo.push(a),
                Expr::Call(name, args) => {
                    self.functions.insert(name.clone());
                    todo.extend(args);
                }
                Expr::Add(a, b)
                | Expr::Sub(a, b)
                | Expr::Mul(a, b)
                | Expr::Div(a, b)
                | Expr::Pow(a, b) => {
                    if matches!(e, Expr::Div(..)) {
                        self.division = true;
                    }
                    if matches!(e, Expr::Pow(..)) {
                        if let Ok(r) = b.eval_rational(&BTreeMap::new()) {
                            self.integer_power |= r.is_integer();
                            self.negative_power |= r.is_negative();
                            self.fractional_power |= !r.is_integer();
                        } else {
                            self.variable_power = true;
                        }
                    }
                    todo.push(a);
                    todo.push(b);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse;
    #[test]
    fn finite_forms_preserve_domains() -> Result<(), ParseError> {
        let e = parse("mean(square(x),prod(x,1/y),root(z,5))")?;
        assert_eq!(e, parse("(x^2+x*(1/y)+z^(1/5))/3")?);
        assert_eq!(
            e.denominators(),
            vec![Expr::var("y"), Expr::int(5), Expr::int(3)]
        );
        assert_eq!(e.frac_power_radicands(), vec![(Expr::var("z"), 5)]);
        assert_eq!(parse("root(x,2)")?, parse("sqrt(x)")?);
        assert_eq!(parse("sum(x,y,z)")?, parse("x+y+z")?);
        for bad in [
            "mean()",
            "prod()",
            "root(x,0)",
            "root(x,2.1)",
            "sqrt(x,y)",
            "abs()",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
        Ok(())
    }
}
