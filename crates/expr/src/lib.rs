//! Safe mathematical AST, parser (no eval), canonical printing, exact rationals,
//! rational intervals, and sparse multivariate polynomials.

mod algebraic;
pub use algebraic::{Algebraic, Sturm, compare_constants};
pub mod ast;
mod domain;
pub use domain::Requirement;
mod forms;
pub use forms::Forms;
pub mod analysis;
pub mod cad;
pub mod interval;
pub mod logic;
pub mod objects;
pub mod parser;
pub mod poly;
mod pool;
pub use pool::{ExpressionPool, Shape};

pub use ast::{EvalError, Expr};
pub use interval::{Interval, IntervalError};
pub use parser::{ParseError, RelOp, Relation, parse, parse_relation};
pub use poly::{Monomial, Poly, PolyError, PolyLimits};

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational;
    use proptest::prelude::*;
    use std::collections::BTreeMap;

    #[test]
    fn minimum_integer_exponent_returns_an_error() {
        let e = Expr::mk_pow(Expr::int(2), Expr::int(i64::from(i32::MIN)));
        assert!(e.eval_rational(&Default::default()).is_err());
        assert!(e.eval_interval(&Default::default(), 64).is_err());
        let frac = Expr::mk_div(Expr::int(i64::from(i32::MIN)), Expr::int(3));
        assert!(
            Expr::mk_pow(Expr::int(2), frac)
                .eval_interval(&Default::default(), 64)
                .is_err()
        );
        assert!(
            Interval::point(BigRational::from_integer(2.into()))
                .pow_i32(i32::MIN)
                .is_err()
        );
    }

    #[test]
    fn parse_print_roundtrip_examples() -> Result<(), ParseError> {
        let cases = [
            "a + b*c",
            "(a + b)*(c - d)",
            "a/(b + c) + b/(c + a) + c/(a + b)",
            "sqrt(a*b) + 1/2",
            "x^2 - 2*x*y + y^2",
            "-a^2 + b^(2*3)",
        ];
        for src in cases {
            let e1 = parse(src)?;
            let printed = e1.to_string();
            let e2 = parse(&printed)?;
            assert_eq!(e1, e2, "failed roundtrip for {src} -> {printed}");
        }
        Ok(())
    }

    #[test]
    fn poly_dos_caps_reject_bomb() -> Result<(), ParseError> {
        let e = parse("(a + b + c)^500")?;
        let res = Poly::from_expr(&e, PolyLimits::default());
        assert!(matches!(res, Err(PolyError::DegreeLimitExceeded(_, _))));
        Ok(())
    }

    #[test]
    fn denominator_extraction_finds_all() -> Result<(), ParseError> {
        let e = parse("a/(b + c) + (x + y)^(-2)")?;
        let denoms = e.denominators();
        assert_eq!(denoms.len(), 2);
        Ok(())
    }

    #[test]
    fn interval_eval_handles_sqrt_counterexample() -> Result<(), Box<dyn std::error::Error>> {
        // Test sqrt(2) - 3/2 < 0 exactly via rational intervals.
        let e = parse("sqrt(a) - 3/2")?;
        let mut env = BTreeMap::new();
        env.insert(
            "a".to_string(),
            Interval::point(BigRational::from_integer(BigInt::from(2))),
        );
        let iv = e.eval_interval(&env, 64)?;
        assert!(iv.is_strictly_neg());
        Ok(())
    }

    fn arb_expr(depth: u32) -> impl Strategy<Value = Expr> {
        let leaf = prop_oneof![
            (1i64..=9).prop_map(Expr::int),
            prop_oneof![Just("a"), Just("b"), Just("c")].prop_map(Expr::var),
        ];
        leaf.prop_recursive(depth, 32, 2, |inner| {
            prop_oneof![
                (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::mk_add(a, b)),
                (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::mk_sub(a, b)),
                (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::mk_mul(a, b)),
                (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::mk_div(a, b)),
                inner.clone().prop_map(Expr::mk_neg),
                (inner, 1i64..=3).prop_map(|(a, k)| Expr::mk_pow(a, Expr::int(k))),
            ]
        })
    }

    proptest! {
        #[test]
        fn prop_parse_display_roundtrip(e in arb_expr(4)) {
            let s = e.to_string();
            let parsed = parse(&s);
            prop_assert!(parsed.is_ok(), "failed to parse {s}: {parsed:?}");
            if let Ok(e2) = parsed {
                // Evaluate both on a safe rational point to verify semantic equivalence
                // (modulo associativity differences on printing).
                let mut env = BTreeMap::new();
                env.insert("a".to_string(), BigRational::new(BigInt::from(3), BigInt::from(2)));
                env.insert("b".to_string(), BigRational::new(BigInt::from(5), BigInt::from(3)));
                env.insert("c".to_string(), BigRational::new(BigInt::from(7), BigInt::from(5)));
                let v1 = e.eval_rational(&env);
                let v2 = e2.eval_rational(&env);
                prop_assert_eq!(v1, v2);
            }
        }
    }
}
