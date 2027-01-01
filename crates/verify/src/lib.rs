//! Minimal 100% pure-Rust trusted L0 DAG certificate verifier (zero C deps).

mod checked;
mod fixed;
pub use checked::{Checked, VerifiedCounterexample, VerifiedProof};
pub mod analysis;
pub mod axis;
pub mod axis_counts;
pub mod binomial_log;
pub mod checker;
pub mod creative_telescoping;
pub mod deform_series;
pub mod delay;
pub mod dilog;
pub mod distance;
pub mod dougall;
pub mod families;
pub mod finite_sum;
pub mod finite_witness;
pub mod fuss_catalan;
pub mod harmonic;
pub mod inverse_pi;
pub mod logic;
pub mod model;
pub mod modular_series;
pub mod observation_tree;
pub mod observations;
pub mod optimum;
pub mod parametric_wz;
pub mod partition;
pub mod pcf;
pub mod real;
pub mod recurrence;
pub mod relative;
pub mod sandwich;
pub mod series;
pub mod series_lift;
pub mod series_links;
pub mod series_product;
pub mod sharp_param;
pub mod shifted_wz;
pub mod state_law;
pub mod window;
pub mod wz;
pub mod wz_path;

pub use checker::{DomainViolationCert, verify_attainment, verify_domain_violation};
pub use checker::{VerifyError, verify_counterexample, verify_proof};
pub use model::{
    CaseSplitCert, CounterexampleCert, EvidenceLevel, Homogenization, L0Rule, Problem, ProofCert,
    RadicalLift,
};
pub use pcf::{
    Pcf, PcfDisproofCert, PcfGoal, PcfProofCert, PcfVerifyError, UniPoly, verify_pcf_disproof,
    verify_pcf_proof,
};

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::{PolyLimits, parse, parse_relation};
    use num_bigint::BigInt;
    use num_rational::BigRational;
    use std::collections::BTreeMap;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    #[test]
    fn prove_am_gm_via_square_and_radical_lift() -> Result<(), Box<dyn std::error::Error>> {
        // Problem: a >= 0, b >= 0 |- (a + b)/2 >= sqrt(a*b)
        // Proof:
        //   0: Assume(0) -> a >= 0
        //   1: Assume(1) -> b >= 0
        //   2: MulNonNeg(0, 1) -> a*b >= 0
        //   3: RadicalNonNeg(0) -> r >= 0
        //   4: RadicalEq(0) -> r^2 - a*b = 0
        //   5: SquareNonNeg(a - b) -> (a - b)^2 >= 0
        //   6: SquareNonNeg(a + b - 2*r) -> wait: better yet (a + b)/2 - r >= 0
        //      Notice: (a + b + 2*r) * ((a + b) - 2*r) = (a + b)^2 - 4*r^2 = (a - b)^2 - 4*(r^2 - a*b)
        //      Even simpler: directly prove a + b >= 2*sqrt(a*b) using sqrt(a), sqrt(b)!
        let problem = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![parse_relation("a >= 0")?, parse_relation("b >= 0")?],
            goal: parse_relation("a + b >= 2*sqrt(a)*sqrt(b)")?,
        };
        let cert = ProofCert {
            radical_lifts: vec![
                RadicalLift {
                    var: "ra".into(),
                    radicand: parse("a")?,
                    nonneg_step: 0,
                    degree: 2,
                },
                RadicalLift {
                    var: "rb".into(),
                    radicand: parse("b")?,
                    nonneg_step: 1,
                    degree: 2,
                },
            ],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),                       // 0: a >= 0
                L0Rule::Assume(1),                       // 1: b >= 0
                L0Rule::RadicalEq(0),                    // 2: ra^2 - a = 0
                L0Rule::RadicalEq(1),                    // 3: rb^2 - b = 0
                L0Rule::SquareNonNeg(parse("ra - rb")?), // 4: (ra - rb)^2 >= 0
                L0Rule::PolyIdentity {
                    // 5: a + b - 2*ra*rb = (ra - rb)^2 - (ra^2 - a) - (rb^2 - b)
                    target: parse("a + b - 2*ra*rb")?,
                    base: Some(4),
                    ideal_terms: vec![(parse("-1")?, 2), (parse("-1")?, 3)],
                },
            ],
            denom_guards: vec![],
            conclusion: 5,
        };
        verify_proof(&problem, &cert, PolyLimits::default())?;
        Ok(())
    }

    #[test]
    fn reject_division_by_zero_trap() -> Result<(), Box<dyn std::error::Error>> {
        // Trap: 0/a = 5*0/a without proving a != 0.
        let problem = Problem {
            variables: vec!["a".into()],
            assumptions: vec![],
            goal: parse_relation("0/a = 0")?,
        };
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::ConstZero],
            denom_guards: vec![],
            conclusion: 0,
        };
        assert!(matches!(
            verify_proof(&problem, &cert, PolyLimits::default()),
            Err(VerifyError::MissingDenomGuard(_))
        ));
        Ok(())
    }

    #[test]
    fn reject_strict_gt_from_square_nonneg() -> Result<(), Box<dyn std::error::Error>> {
        // Trap: x^2 > 0 is false at x = 0; SquareNonNeg only proves >= 0.
        let problem = Problem {
            variables: vec!["x".into()],
            assumptions: vec![],
            goal: parse_relation("x^2 > 0")?,
        };
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::SquareNonNeg(parse("x")?)],
            denom_guards: vec![],
            conclusion: 0,
        };
        assert!(matches!(
            verify_proof(&problem, &cert, PolyLimits::default()),
            Err(VerifyError::ConclusionMismatch(0))
        ));
        Ok(())
    }

    #[test]
    fn reject_nonstrict_homogenization_origin_trap() -> Result<(), Box<dyn std::error::Error>> {
        // Trap: a >= 0, b >= 0 |- a + b > 0. False at origin (0, 0)!
        // If someone tries HomogUnit with a + b = 1, origin check MUST reject!
        let problem = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![parse_relation("a >= 0")?, parse_relation("b >= 0")?],
            goal: parse_relation("a + b > 0")?,
        };
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: Some(Homogenization {
                scale_sum: parse("a + b")?,
                pos_sum_step: None,
                check_origin: true,
            }),
            case_split: None,
            steps: vec![
                L0Rule::HomogUnit,
                L0Rule::ConstPos(rat(1, 1)),
                L0Rule::PolyIdentity {
                    target: parse("a + b")?,
                    base: Some(1),
                    ideal_terms: vec![(parse("1")?, 0)],
                },
            ],
            denom_guards: vec![],
            conclusion: 2,
        };
        assert!(matches!(
            verify_proof(&problem, &cert, PolyLimits::default()),
            Err(VerifyError::InvalidHomogenization(_))
        ));
        Ok(())
    }

    #[test]
    fn reject_dos_polynomial_bomb_in_cert() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![],
            goal: parse_relation("(a + b + c)^500 >= 0")?,
        };
        let cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![L0Rule::SquareNonNeg(parse("(a + b + c)^250")?)],
            denom_guards: vec![],
            conclusion: 0,
        };
        assert!(matches!(
            verify_proof(&problem, &cert, PolyLimits::default()),
            Err(VerifyError::Poly(_))
        ));
        Ok(())
    }

    #[test]
    fn verify_irrational_radical_counterexample_exactly() -> Result<(), Box<dyn std::error::Error>>
    {
        // False inequality: a > 0 |- sqrt(a) >= 3/2 (false at a = 2 since sqrt(2) < 1.5).
        let problem = Problem {
            variables: vec!["a".into()],
            assumptions: vec![parse_relation("a > 0")?],
            goal: parse_relation("sqrt(a) >= 3/2")?,
        };
        let mut assignment = BTreeMap::new();
        assignment.insert("a".to_string(), rat(2, 1));
        let cert = CounterexampleCert {
            assignment,
            precision_bits: 64,
        };
        verify_counterexample(&problem, &cert)?;
        Ok(())
    }

    #[test]
    fn reject_bogus_counterexample_violating_assumption() -> Result<(), Box<dyn std::error::Error>>
    {
        // True inequality: a > 0 |- a > 0. Trying a = -1 violates assumption!
        let problem = Problem {
            variables: vec!["a".into()],
            assumptions: vec![parse_relation("a > 0")?],
            goal: parse_relation("a > 0")?,
        };
        let mut assignment = BTreeMap::new();
        assignment.insert("a".to_string(), rat(-1, 1));
        let cert = CounterexampleCert {
            assignment,
            precision_bits: 64,
        };
        assert!(matches!(
            verify_counterexample(&problem, &cert),
            Err(VerifyError::CounterexampleViolatesAssumption(0))
        ));
        Ok(())
    }

    #[test]
    fn verify_nonneg_square_diff_soundness() -> Result<(), Box<dyn std::error::Error>> {
        // Sound use: a >= 0, b >= 0 |- sqrt(a) + sqrt(b) <= sqrt(2*(a + b)).
        // Even at a = b = 0 where conjugate = 0, NonNegSquareDiff closes it cleanly!
        let problem = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![parse_relation("a >= 0")?, parse_relation("b >= 0")?],
            goal: parse_relation("sqrt(a) + sqrt(b) <= sqrt(2*(a + b))")?,
        };
        let cert = ProofCert {
            radical_lifts: vec![
                RadicalLift {
                    var: "ra".into(),
                    radicand: parse("a")?,
                    nonneg_step: 0,
                    degree: 2,
                },
                RadicalLift {
                    var: "rb".into(),
                    radicand: parse("b")?,
                    nonneg_step: 1,
                    degree: 2,
                },
                RadicalLift {
                    var: "rs".into(),
                    radicand: parse("2*(a + b)")?,
                    nonneg_step: 3,
                    degree: 2,
                },
            ],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),                       // 0: a >= 0
                L0Rule::Assume(1),                       // 1: b >= 0
                L0Rule::AddNonNeg(0, 1),                 // 2: a + b >= 0
                L0Rule::AddNonNeg(2, 2),                 // 3: 2*(a + b) >= 0
                L0Rule::RadicalNonNeg(0),                // 4: ra >= 0
                L0Rule::RadicalNonNeg(1),                // 5: rb >= 0
                L0Rule::AddNonNeg(4, 5),                 // 6: ra + rb >= 0
                L0Rule::RadicalNonNeg(2),                // 7: rs >= 0
                L0Rule::RadicalEq(0),                    // 8: ra^2 - a = 0
                L0Rule::RadicalEq(1),                    // 9: rb^2 - b = 0
                L0Rule::RadicalEq(2),                    // 10: rs^2 - 2*(a+b) = 0
                L0Rule::SquareNonNeg(parse("ra - rb")?), // 11: (ra - rb)^2 >= 0
                L0Rule::PolyIdentity {
                    // 12: rs^2 - (ra + rb)^2 = (ra - rb)^2 + (rs^2 - 2(a+b)) - 2(ra^2 - a) - 2(rb^2 - b)
                    target: parse("rs^2 - (ra + rb)^2")?,
                    base: Some(11),
                    ideal_terms: vec![(parse("1")?, 10), (parse("-2")?, 8), (parse("-2")?, 9)],
                },
                L0Rule::NonNegSquareDiff {
                    lhs_nonneg: 7,
                    rhs_nonneg: 6,
                    sq_diff: 12,
                },
            ],
            denom_guards: vec![],
            conclusion: 13,
        };
        verify_proof(&problem, &cert, PolyLimits::default())?;

        // Unsound use MUST be rejected: x^2 - 1 >= 0 does NOT imply x >= 1 without x >= 0!
        let bad_prob = Problem {
            variables: vec!["x".into()],
            assumptions: vec![parse_relation("x^2 - 1 >= 0")?],
            goal: parse_relation("x >= 1")?,
        };
        let bad_cert = ProofCert {
            radical_lifts: vec![],
            homogenization: None,
            case_split: None,
            steps: vec![
                L0Rule::Assume(0),
                L0Rule::ConstPos(rat(1, 1)),
                L0Rule::NonNegSquareDiff {
                    lhs_nonneg: 0, // x^2 - 1, NOT x!
                    rhs_nonneg: 1,
                    sq_diff: 0,
                },
            ],
            denom_guards: vec![],
            conclusion: 2,
        };
        assert!(verify_proof(&bad_prob, &bad_cert, PolyLimits::default()).is_err());
        Ok(())
    }
}
