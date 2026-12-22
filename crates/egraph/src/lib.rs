//! Native egglog 3.0.0 integration: AST <-> e-graph bridge, demand-gated L0
//! equality and partial-order rules, and explicit L0 DAG certificate export.

pub mod bridge;
pub use proof::builder as cert_builder;
pub mod rules;

pub use bridge::{EGraphBudget, expr_to_egglog};
pub use cert_builder::{CertBuilder, prove_equality_cert};
pub use rules::{EGraphError, EGraphSession};

#[cfg(test)]
mod tests {
    use super::*;
    use expr::{PolyLimits, parse, parse_relation};
    use verify::{Problem, verify_proof};

    #[test]
    fn egglog_demand_gated_sign_and_cancel() -> Result<(), Box<dyn std::error::Error>> {
        let mut session = EGraphSession::new(EGraphBudget::default())?;
        session.assert_relation(&parse_relation("a > 0")?)?;
        session.assert_relation(&parse_relation("b > 0")?)?;
        let sum = parse("a + b")?;
        let ratio = parse("(a + b)/(a + b)")?;
        session.add_expr(&sum)?;
        session.add_expr(&ratio)?;
        session.saturate()?;
        assert!(session.check_pos(&sum));
        assert!(session.check_equal(&ratio, &parse("1")?));
        Ok(())
    }

    #[test]
    fn egglog_does_not_cancel_unguarded_zero_denom() -> Result<(), Box<dyn std::error::Error>> {
        let mut session = EGraphSession::new(EGraphBudget::default())?;
        let ratio = parse("0/a")?;
        session.add_expr(&ratio)?;
        session.saturate()?;
        // Without `a != 0`, `0/a = 0` MUST NOT be proved!
        assert!(!session.check_equal(&ratio, &parse("0")?));
        Ok(())
    }

    #[test]
    fn prove_conditional_identities_with_l0_certs() -> Result<(), Box<dyn std::error::Error>> {
        // a + b + c = 0 |- a^3 + b^3 + c^3 = 3*a*b*c
        let p1 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![parse_relation("a + b + c = 0")?],
            goal: parse_relation("a^3 + b^3 + c^3 = 3*a*b*c")?,
        };
        let cert1 = prove_equality_cert(&p1, PolyLimits::default());
        assert!(cert1.is_some());
        if let Some(c) = cert1 {
            verify_proof(&p1, &c, PolyLimits::default())?;
        }

        // a > 0, b > 0, c > 0, a*b*c = 1 |- 1/(1+a+a*b) + 1/(1+b+b*c) + 1/(1+c+c*a) = 1
        let p2 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a*b*c = 1")?,
            ],
            goal: parse_relation("1/(1 + a + a*b) + 1/(1 + b + b*c) + 1/(1 + c + c*a) = 1")?,
        };
        let cert2 = prove_equality_cert(&p2, PolyLimits::default());
        assert!(cert2.is_some());
        if let Some(c) = cert2 {
            verify_proof(&p2, &c, PolyLimits::default())?;
        }
        Ok(())
    }
}
