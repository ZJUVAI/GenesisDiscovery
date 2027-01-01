//! Integration tests for `LemmaBank` `LocalIndex` compositional 1-variable local-lemma rewriting.

use expr::{PolyLimits, logic::Statement, parse, parse_relation};
use num_bigint::BigInt;
use num_rational::BigRational;
use prover::{
    BaselineStrategy, ProverConfig, SolveOutcome, Strategy,
    lemma_bank::{self, LemmaBank},
};
use serde::Serialize;
use std::{
    fs::File,
    io::Write,
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};
use verify::{
    EvidenceLevel, L0Rule, Problem, ProofCert, RadicalLift,
    logic::{Certificate, Node, Rule},
    verify_proof,
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

#[derive(Serialize)]
struct ArchiveRow {
    source: ArchiveSource,
    evidence: ArchiveEvidence,
    level: EvidenceLevel,
}

#[derive(Serialize)]
struct ArchiveSource {
    claim: ArchiveClaim,
}

#[derive(Serialize)]
enum ArchiveClaim {
    Formula(Statement),
}

#[derive(Serialize)]
enum ArchiveEvidence {
    Proof(Certificate),
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

struct TempArchive(PathBuf);

impl TempArchive {
    fn from_lemmas(lemmas: &[(Problem, ProofCert)]) -> Result<Self, Box<dyn std::error::Error>> {
        static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "genesis_lemma_bank_local_{}_{}.jsonl",
            std::process::id(),
            id
        ));
        let mut file = File::create(&path)?;
        for (problem, cert) in lemmas {
            verify_proof(problem, cert, PolyLimits::default())?;
            let stmt = Statement::from(problem);
            let logic_cert = Certificate {
                version: Certificate::VERSION,
                nodes: vec![Node {
                    rule: Rule::L0(Box::new(cert.clone())),
                    children: vec![],
                }],
            };
            if logic_cert.check(&stmt).is_none() {
                return Err("logic certificate failed self-check".into());
            }
            let row = ArchiveRow {
                source: ArchiveSource {
                    claim: ArchiveClaim::Formula(stmt),
                },
                evidence: ArchiveEvidence::Proof(logic_cert),
                level: EvidenceLevel::Proved,
            };
            serde_json::to_writer(&mut file, &row)?;
            writeln!(file)?;
        }
        Ok(Self(path))
    }

    fn load_bank(&self) -> LemmaBank {
        LemmaBank::load_files(&[&self.0])
    }
}

impl Drop for TempArchive {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Verified 1-variable rational lemma: `x > 0 |- x / (x^2 + 1) <= 1/2`.
fn lemma_x_over_x2_plus_1_le_half() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
    let problem = Problem {
        variables: vec!["x".into()],
        assumptions: vec![parse_relation("x > 0")?],
        goal: parse_relation("x / (x^2 + 1) <= 1/2")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::SquareNonNeg(parse("x")?),     // 0: x^2 >= 0
            L0Rule::ConstPos(rat(1, 1)),           // 1: 1 > 0
            L0Rule::AddNonNeg(0, 1),               // 2: x^2 + 1 > 0
            L0Rule::SquareNonNeg(parse("x - 1")?), // 3: (x - 1)^2 >= 0
            L0Rule::PolyIdentity {
                // 4: (x^2 + 1) - 2*x = (x - 1)^2 >= 0
                target: parse("x^2 + 1 - 2*x")?,
                base: Some(3),
                ideal_terms: vec![],
            },
        ],
        denom_guards: vec![(parse("x^2 + 1")?, 2)],
        conclusion: 4,
    };
    Ok((problem, cert))
}

/// Verified 1-variable rational tangent lower bound: `x > 0 |- x^2 / (x + 1) >= (3*x - 1) / 4`.
fn lemma_x2_over_x_plus_1_ge_tangent() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
    let problem = Problem {
        variables: vec!["x".into()],
        assumptions: vec![parse_relation("x > 0")?],
        goal: parse_relation("x^2 / (x + 1) >= (3*x - 1) / 4")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::Assume(0),                     // 0: x > 0
            L0Rule::ConstPos(rat(1, 1)),           // 1: 1 > 0
            L0Rule::AddNonNeg(0, 1),               // 2: x + 1 > 0
            L0Rule::SquareNonNeg(parse("x - 1")?), // 3: (x - 1)^2 >= 0
            L0Rule::PolyIdentity {
                // 4: 4*x^2 - (3*x - 1)*(x + 1) = (x - 1)^2 >= 0
                target: parse("4*x^2 - (3*x - 1)*(x + 1)")?,
                base: Some(3),
                ideal_terms: vec![],
            },
        ],
        denom_guards: vec![(parse("x + 1")?, 2)],
        conclusion: 4,
    };
    Ok((problem, cert))
}

/// Verified 1-variable `RadicalLift` lemma: `x >= 0 |- sqrt(x) <= (x + 1) / 2`.
/// Uses lift variable name `"r"` deliberately to test alpha-renaming across terms and against
/// a problem variable named `"r"`.
fn lemma_sqrt_le_linear() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
    let problem = Problem {
        variables: vec!["x".into()],
        assumptions: vec![parse_relation("x >= 0")?],
        goal: parse_relation("sqrt(x) <= (x + 1) / 2")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![RadicalLift {
            var: "r".into(),
            radicand: parse("x")?,
            nonneg_step: 0,
            degree: 2,
        }],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::Assume(0),                     // 0: x >= 0
            L0Rule::RadicalEq(0),                  // 1: r^2 - x = 0
            L0Rule::SquareNonNeg(parse("r - 1")?), // 2: (r - 1)^2 >= 0
            L0Rule::PolyIdentity {
                // 3: (x + 1) - 2*r = (r - 1)^2 - (r^2 - x) >= 0
                target: parse("x + 1 - 2*r")?,
                base: Some(2),
                ideal_terms: vec![(parse("-1")?, 1)],
            },
        ],
        denom_guards: vec![],
        conclusion: 3,
    };
    Ok((problem, cert))
}

#[test]
fn positive_3var_rational_sum_le_and_ge() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    // 1. Upper-bound sum: `a/(a^2+1) + b/(b^2+1) + c/(c^2+1) <= 3/2` (also testing commuted `1 + c^2`).
    let archive_le = TempArchive::from_lemmas(&[lemma_x_over_x2_plus_1_le_half()?])?;
    let bank_le = archive_le.load_bank();
    assert_eq!(bank_le.local_len(), 1);

    let prob_le = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("c > 0")?,
        ],
        goal: parse_relation("a / (a^2 + 1) + b / (b^2 + 1) + c / (1 + c^2) <= 3/2")?,
    };
    let cert_le = bank_le
        .solve_local(&prob_le, &BaselineStrategy, &cfg, limits)
        .ok_or("expected local lemma composition for 3-var rational <= sum")?;
    verify_proof(&prob_le, &cert_le, limits)?;

    // 2. Lower-bound sum with equality constraint:
    //    `a > 0, b > 0, c > 0, a + b + c = 3 |- a^2/(a+1) + b^2/(b+1) + c^2/(c+1) >= 3/2`.
    let archive_ge = TempArchive::from_lemmas(&[lemma_x2_over_x_plus_1_ge_tangent()?])?;
    let bank_ge = archive_ge.load_bank();
    assert_eq!(bank_ge.local_len(), 1);

    let prob_ge = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("c > 0")?,
            parse_relation("a + b + c = 3")?,
        ],
        goal: parse_relation("a^2 / (a + 1) + b^2 / (b + 1) + c^2 / (c + 1) >= 3/2")?,
    };
    let cert_ge = bank_ge
        .solve_local(&prob_ge, &BaselineStrategy, &cfg, limits)
        .ok_or("expected local lemma composition for 3-var rational >= sum")?;
    verify_proof(&prob_ge, &cert_ge, limits)?;

    Ok(())
}

#[test]
fn positive_2term_radical_lift_alpha_renaming() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    let archive = TempArchive::from_lemmas(&[lemma_sqrt_le_linear()?])?;
    let bank = archive.load_bank();
    assert_eq!(bank.local_len(), 1);

    // Deliberately name one problem variable `"r"` (same as the lemma's internal `RadicalLift::var`)
    // and combine two distinct `sqrt(...)` terms to verify collision-free alpha-renaming.
    let problem = Problem {
        variables: vec!["r".into(), "s".into()],
        assumptions: vec![parse_relation("r >= 0")?, parse_relation("s >= 0")?],
        goal: parse_relation("sqrt(r) + sqrt(s) <= (r + s + 2) / 2")?,
    };

    let cert = bank
        .solve_local(&problem, &BaselineStrategy, &cfg, limits)
        .ok_or("expected local lemma composition for 2-term RadicalLift sum")?;
    verify_proof(&problem, &cert, limits)?;

    // Verify two distinct, fresh alpha-renamed radical lift variables were generated.
    assert_eq!(cert.radical_lifts.len(), 2);
    assert_ne!(cert.radical_lifts[0].var, cert.radical_lifts[1].var);
    assert_ne!(cert.radical_lifts[0].var, "r");
    assert_ne!(cert.radical_lifts[1].var, "r");
    assert!(cert.radical_lifts[0].var.starts_with("_lb_r"));
    assert!(cert.radical_lifts[1].var.starts_with("_lb_r"));

    Ok(())
}

#[test]
fn negative_flipped_coefficient_sign_must_not_apply() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    // Bank ONLY contains a `Ge` lower bound `x^2/(x+1) >= (3*x - 1)/4`.
    let archive = TempArchive::from_lemmas(&[lemma_x2_over_x_plus_1_ge_tangent()?])?;
    let bank = archive.load_bank();
    assert_eq!(bank.local_len(), 1);

    // Flipped sign: `-a^2/(a+1) - b^2/(b+1) >= -1` needs `Le` bounds on `a^2/(a+1)`, NOT `Ge`!
    let flipped_problem = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
        goal: parse_relation("-a^2 / (a + 1) - b^2 / (b + 1) >= -1")?,
    };
    assert!(
        bank.solve_local(&flipped_problem, &BaselineStrategy, &cfg, limits)
            .is_none()
    );

    // Also test a true inequality with flipped sign against an upper-bound-only bank:
    // bank ONLY has `x / (x^2 + 1) <= 1/2`, goal asks `a/(a^2+1) + b/(b^2+1) >= 0` (needs `Ge`).
    let archive_ub = TempArchive::from_lemmas(&[lemma_x_over_x2_plus_1_le_half()?])?;
    let bank_ub = archive_ub.load_bank();
    let wrong_dir = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
        goal: parse_relation("a / (a^2 + 1) + b / (b^2 + 1) >= 0")?,
    };
    assert!(
        bank_ub
            .solve_local(&wrong_dir, &BaselineStrategy, &cfg, limits)
            .is_none()
    );

    Ok(())
}

#[test]
fn negative_missing_positivity_guard_must_not_apply() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    // Bank lemma requires strict positivity `x > 0`: `x^2 / (x + 1) >= (3*x - 1) / 4`.
    let archive = TempArchive::from_lemmas(&[lemma_x2_over_x_plus_1_ge_tangent()?])?;
    let bank = archive.load_bank();
    assert_eq!(bank.local_len(), 1);

    // Positive control: with `a > 0, b > 0`, the lemma applies and verifies.
    let positive_control = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("a + b = 2")?,
        ],
        goal: parse_relation("a^2 / (a + 1) + b^2 / (b + 1) >= 1")?,
    };
    let cert = bank
        .solve_local(&positive_control, &BaselineStrategy, &cfg, limits)
        .ok_or("expected positive control to succeed with a > 0, b > 0")?;
    verify_proof(&positive_control, &cert, limits)?;

    // Negative case 1: `a, b` unconstrained (only `a + b = 2`, false at `a = -2, b = 4`).
    let unconstrained = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![parse_relation("a + b = 2")?],
        goal: parse_relation("a^2 / (a + 1) + b^2 / (b + 1) >= 1")?,
    };
    assert!(
        bank.solve_local(&unconstrained, &BaselineStrategy, &cfg, limits)
            .is_none()
    );

    // Negative case 2: only `a >= 0, b >= 0` (missing strict `> 0` required by `x > 0` lemma).
    let nonstrict = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![
            parse_relation("a >= 0")?,
            parse_relation("b >= 0")?,
            parse_relation("a + b = 2")?,
        ],
        goal: parse_relation("a^2 / (a + 1) + b^2 / (b + 1) >= 1")?,
    };
    assert!(
        bank.solve_local(&nonstrict, &BaselineStrategy, &cfg, limits)
            .is_none()
    );

    Ok(())
}

#[test]
fn zero_overhead_when_genesis_lemmas_unset() -> TestResult {
    if std::env::var_os("GENESIS_LEMMAS").is_some() {
        return Ok(());
    }
    let problem = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
        goal: parse_relation("a / (a^2 + 1) + b / (b^2 + 1) <= 1")?,
    };
    let cfg = ProverConfig::default();
    let limits = PolyLimits::default();

    assert!(lemma_bank::try_prove_local(&problem, &BaselineStrategy, &cfg, limits).is_none());
    let outcome = BaselineStrategy.solve(&problem, &cfg);
    assert!(matches!(outcome, SolveOutcome::Proved(_)));
    assert_eq!(lemma_bank::local_hits(), 0);
    assert_eq!(lemma_bank::local_attempts(), 0);
    assert_eq!(lemma_bank::local_term_hits(), 0);
    Ok(())
}

#[test]
fn positive_compound_bindings_and_weighted_partial_rewrite() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    let archive =
        TempArchive::from_lemmas(&[lemma_x_over_x2_plus_1_le_half()?, lemma_sqrt_le_linear()?])?;
    let bank = archive.load_bank();
    assert_eq!(bank.local_len(), 2);

    // Weighted sum with non-unit rational coefficients and a compound positive sum binding `a + b`.
    let weighted = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
        goal: parse_relation("2 * (a / (a^2 + 1)) + 3 * ((a + b) / ((a + b)^2 + 1)) <= 5/2")?,
    };
    let cert_w = bank
        .solve_local(&weighted, &BaselineStrategy, &cfg, limits)
        .ok_or("expected weighted + compound-binding local rewrite proof")?;
    verify_proof(&weighted, &cert_w, limits)?;

    // Square binding `a^2 >= 0` on unconstrained real variables with an unmatched polynomial term.
    let sq_partial = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![],
        goal: parse_relation("sqrt(a^2) + b^2 <= (a^2 + 1) / 2 + b^2")?,
    };
    let cert_sq = bank
        .solve_local(&sq_partial, &BaselineStrategy, &cfg, limits)
        .ok_or("expected square-binding + partial-rewrite proof")?;
    verify_proof(&sq_partial, &cert_sq, limits)?;

    Ok(())
}

/// Verified 2-variable asymmetric rational lemma: `x > 0, y > 0 |- x^2 / (x + y) >= (3*x - y) / 4`.
fn lemma_2var_x2_over_x_plus_y_ge_lin() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>>
{
    let problem = Problem {
        variables: vec!["x".into(), "y".into()],
        assumptions: vec![parse_relation("x > 0")?, parse_relation("y > 0")?],
        goal: parse_relation("x^2 / (x + y) >= (3*x - y) / 4")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::Assume(0),                     // 0: x > 0
            L0Rule::Assume(1),                     // 1: y > 0
            L0Rule::AddNonNeg(0, 1),               // 2: x + y > 0
            L0Rule::SquareNonNeg(parse("x - y")?), // 3: (x - y)^2 >= 0
            L0Rule::PolyIdentity {
                // 4: 4*x^2 - (3*x - y)*(x + y) = (x - y)^2 >= 0
                target: parse("4*x^2 - (3*x - y)*(x + y)")?,
                base: Some(3),
                ideal_terms: vec![],
            },
        ],
        denom_guards: vec![(parse("x + y")?, 2)],
        conclusion: 4,
    };
    Ok((problem, cert))
}

/// Verified 2-variable asymmetric rational decoupling lemma:
/// `x > 0, y > 0 |- 1 / (x + 2*y) <= (1/x + 1/(2*y)) / 4`.
fn lemma_2var_recip_x_plus_2y_le_sep() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
    let problem = Problem {
        variables: vec!["x".into(), "y".into()],
        assumptions: vec![parse_relation("x > 0")?, parse_relation("y > 0")?],
        goal: parse_relation("1 / (x + 2*y) <= (1/x + 1/(2*y)) / 4")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::Assume(0),                       // 0: x > 0
            L0Rule::Assume(1),                       // 1: y > 0
            L0Rule::ConstPos(rat(2, 1)),             // 2: 2 > 0
            L0Rule::MulPos(2, 1),                    // 3: 2*y > 0
            L0Rule::AddNonNeg(0, 3),                 // 4: x + 2*y > 0
            L0Rule::SquareNonNeg(parse("x - 2*y")?), // 5: (x - 2*y)^2 >= 0
            L0Rule::PolyIdentity {
                // 6: (2*y + x)*(x + 2*y) - 8*x*y = (x - 2*y)^2 >= 0
                target: parse("(2*y + x)*(x + 2*y) - 8*x*y")?,
                base: Some(5),
                ideal_terms: vec![],
            },
        ],
        denom_guards: vec![(parse("x")?, 0), (parse("2*y")?, 3), (parse("x + 2*y")?, 4)],
        conclusion: 6,
    };
    Ok((problem, cert))
}

/// Verified 2-variable radical lemma: `x > 0, y > 0 |- sqrt(x^2 - x*y + y^2) >= (x + y) / 2`.
/// Uses lift variable `"r"` deliberately to test alpha-renaming against a problem variable `"r"`.
fn lemma_2var_sqrt_quad_ge_lin() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
    let problem = Problem {
        variables: vec!["x".into(), "y".into()],
        assumptions: vec![parse_relation("x > 0")?, parse_relation("y > 0")?],
        goal: parse_relation("sqrt(x^2 - x*y + y^2) >= (x + y) / 2")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![RadicalLift {
            var: "r".into(),
            radicand: parse("x^2 - x*y + y^2")?,
            nonneg_step: 4,
            degree: 2,
        }],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::Assume(0),                     // 0: x > 0
            L0Rule::Assume(1),                     // 1: y > 0
            L0Rule::MulPos(0, 1),                  // 2: x*y > 0
            L0Rule::SquareNonNeg(parse("x - y")?), // 3: (x - y)^2 >= 0
            L0Rule::AddNonNeg(3, 2),               // 4: (x - y)^2 + x*y = x^2 - x*y + y^2 > 0
            L0Rule::RadicalNonNeg(0),              // 5: r >= 0
            L0Rule::RadicalEq(0),                  // 6: r^2 - (x^2 - x*y + y^2) = 0
            L0Rule::ConstPos(rat(2, 1)),           // 7: 2 > 0
            L0Rule::MulNonNeg(7, 5),               // 8: 2*r >= 0
            L0Rule::AddNonNeg(0, 1),               // 9: x + y > 0
            L0Rule::ConstPos(rat(3, 1)),           // 10: 3 > 0
            L0Rule::MulNonNeg(10, 3),              // 11: 3*(x - y)^2 >= 0
            L0Rule::PolyIdentity {
                // 12: (2*r)^2 - (x + y)^2 = 3*(x - y)^2 + 4*(r^2 - (x^2 - x*y + y^2)) >= 0
                target: parse("(2*r)^2 - (x + y)^2")?,
                base: Some(11),
                ideal_terms: vec![(parse("4")?, 6)],
            },
            L0Rule::NonNegSquareDiff {
                // 13: 2*r - (x + y) >= 0
                lhs_nonneg: 8,
                rhs_nonneg: 9,
                sq_diff: 12,
            },
        ],
        denom_guards: vec![],
        conclusion: 13,
    };
    Ok((problem, cert))
}

#[test]
fn positive_2var_cyclic_3var_rational_and_radical_composition() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    // 1. Asymmetric 2-var rational cyclic composition:
    //    `a^2/(a+b) + b^2/(b+c) + c^2/(c+a) >= (a + b + c) / 2`.
    let archive_rat = TempArchive::from_lemmas(&[lemma_2var_x2_over_x_plus_y_ge_lin()?])?;
    let bank_rat = archive_rat.load_bank();
    assert_eq!(bank_rat.local_len(), 1);
    assert_eq!(bank_rat.local_arity2_len(), 1);

    let prob_cyc_rat = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("c > 0")?,
        ],
        goal: parse_relation("a^2 / (a + b) + b^2 / (b + c) + c^2 / (c + a) >= (a + b + c) / 2")?,
    };
    let cert_rat = bank_rat
        .solve_local(&prob_cyc_rat, &BaselineStrategy, &cfg, limits)
        .ok_or("expected 2-var cyclic rational LocalIndex proof")?;
    verify_proof(&prob_cyc_rat, &cert_rat, limits)?;

    // 2. Asymmetric 2-var denominator-decoupling cyclic composition (with commuted `2*c + b`):
    //    `1/(a+2*b) + 1/(2*c+b) + 1/(c+2*a) <= 3/8 * (1/a + 1/b + 1/c)`.
    let archive_dec = TempArchive::from_lemmas(&[lemma_2var_recip_x_plus_2y_le_sep()?])?;
    let bank_dec = archive_dec.load_bank();
    assert_eq!(bank_dec.local_arity2_len(), 1);

    let prob_cyc_dec = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("c > 0")?,
        ],
        goal: parse_relation(
            "1 / (a + 2*b) + 1 / (2*c + b) + 1 / (c + 2*a) <= (3 / 8) * (1/a + 1/b + 1/c)",
        )?,
    };
    let cert_dec = bank_dec
        .solve_local(&prob_cyc_dec, &BaselineStrategy, &cfg, limits)
        .ok_or("expected 2-var cyclic denominator-decoupling LocalIndex proof")?;
    verify_proof(&prob_cyc_dec, &cert_dec, limits)?;

    // 3. 2-var RadicalLift cyclic composition with AC-reordered radicands and colliding var `"r"`:
    //    `sqrt(r^2 + b^2 - r*b) + sqrt(b^2 - b*c + c^2) + sqrt(c^2 + r^2 - r*c) >= r + b + c`.
    let archive_rad = TempArchive::from_lemmas(&[lemma_2var_sqrt_quad_ge_lin()?])?;
    let bank_rad = archive_rad.load_bank();
    assert_eq!(bank_rad.local_arity2_len(), 1);

    let prob_cyc_rad = Problem {
        variables: vec!["r".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("r > 0")?,
            parse_relation("b > 0")?,
            parse_relation("c > 0")?,
        ],
        goal: parse_relation(
            "sqrt(r^2 + b^2 - r*b) + sqrt(b^2 - b*c + c^2) + sqrt(c^2 + r^2 - r*c) >= r + b + c",
        )?,
    };
    let cert_rad = bank_rad
        .solve_local(&prob_cyc_rad, &BaselineStrategy, &cfg, limits)
        .ok_or("expected 2-var cyclic RadicalLift LocalIndex proof")?;
    verify_proof(&prob_cyc_rad, &cert_rad, limits)?;
    assert_eq!(cert_rad.radical_lifts.len(), 3);
    assert!(cert_rad.radical_lifts.iter().all(|l| l.var != "r"));

    Ok(())
}

#[test]
fn negative_2var_missing_positivity_guard_on_one_var_must_reject() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    // Bank lemma requires strict positivity on BOTH variables: `x > 0, y > 0`.
    let archive = TempArchive::from_lemmas(&[lemma_2var_x2_over_x_plus_y_ge_lin()?])?;
    let bank = archive.load_bank();
    assert_eq!(bank.local_arity2_len(), 1);

    // Negative case 1: `a > 0`, `b` unconstrained, `c > 0` — missing guard on `b`.
    let missing_b = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![parse_relation("a > 0")?, parse_relation("c > 0")?],
        goal: parse_relation("a^2 / (a + b) + b^2 / (b + c) + c^2 / (c + a) >= (a + b + c) / 2")?,
    };
    assert!(
        bank.solve_local(&missing_b, &BaselineStrategy, &cfg, limits)
            .is_none()
    );

    // Negative case 2: `a > 0, b >= 0` — only non-strict `b >= 0` when lemma requires `x > 0, y > 0`.
    let nonstrict_b_pair = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![parse_relation("a > 0")?, parse_relation("b >= 0")?],
        goal: parse_relation("a^2 / (a + b) + b^2 / (b + a) >= (a + b) / 2")?,
    };
    assert!(
        bank.solve_local(&nonstrict_b_pair, &BaselineStrategy, &cfg, limits)
            .is_none()
    );

    // Negative case 3: `a > 0, b >= 0, c > 0` on decoupling lemma requiring `x > 0, y > 0`
    // (undefined at `b = 0`, must reject even with partial matching on `(c, a)`).
    let archive_dec = TempArchive::from_lemmas(&[lemma_2var_recip_x_plus_2y_le_sep()?])?;
    let bank_dec = archive_dec.load_bank();
    let nonstrict_b_dec = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b >= 0")?,
            parse_relation("c > 0")?,
        ],
        goal: parse_relation(
            "1 / (a + 2*b) + 1 / (b + 2*c) + 1 / (c + 2*a) <= (3 / 8) * (1/a + 1/b + 1/c)",
        )?,
    };
    assert!(
        bank_dec
            .solve_local(&nonstrict_b_dec, &BaselineStrategy, &cfg, limits)
            .is_none()
    );

    // Negative case 4: 2-var single-pair goal with `a > 0` only (`b` missing positivity).
    let single_pair_missing = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![parse_relation("a > 0")?],
        goal: parse_relation("a^2 / (a + b) + b^2 / (b + a) >= (a + b) / 2")?,
    };
    assert!(
        bank.solve_local(&single_pair_missing, &BaselineStrategy, &cfg, limits)
            .is_none()
    );

    Ok(())
}

/// Verified flat L0 gauge lemma: `x > 0, y > 0 |- 1 / sqrt(x) >= 2*y / (x + y^2)`.
fn lemma_gauge_inv_sqrt_ge_amgm() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
    let problem = Problem {
        variables: vec!["x".into(), "y".into()],
        assumptions: vec![parse_relation("x > 0")?, parse_relation("y > 0")?],
        goal: parse_relation("1 / sqrt(x) >= 2*y / (x + y^2)")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![RadicalLift {
            var: "r".into(),
            radicand: parse("x")?,
            nonneg_step: 0,
            degree: 2,
        }],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::Assume(0),                     // 0: x > 0
            L0Rule::Assume(1),                     // 1: y > 0
            L0Rule::RadicalNonNeg(0),              // 2: r > 0
            L0Rule::RadicalEq(0),                  // 3: r^2 - x = 0
            L0Rule::MulPos(1, 1),                  // 4: y^2 > 0
            L0Rule::AddNonNeg(0, 4),               // 5: x + y^2 > 0
            L0Rule::SquareNonNeg(parse("r - y")?), // 6: (r - y)^2 >= 0
            L0Rule::PolyIdentity {
                target: parse("x + y^2 - 2*y*r")?,
                base: Some(6),
                ideal_terms: vec![(parse("-1")?, 3)],
            },
        ],
        denom_guards: vec![(parse("r")?, 2), (parse("x + y^2")?, 5)],
        conclusion: 7,
    };
    Ok((problem, cert))
}

/// Verified flat L0 constant-radical lemma:
/// `x > 0, y > 0 |- sqrt(x^2 + x*y + y^2) >= sqrt(3)/2 * (x + y)`.
fn lemma_const_rad_sqrt_x2_xy_y2() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
    let problem = Problem {
        variables: vec!["x".into(), "y".into()],
        assumptions: vec![parse_relation("x > 0")?, parse_relation("y > 0")?],
        goal: parse_relation("sqrt(x^2 + x*y + y^2) >= sqrt(3) / 2 * (x + y)")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![
            RadicalLift {
                var: "r1".into(),
                radicand: parse("x^2 + x*y + y^2")?,
                nonneg_step: 6,
                degree: 2,
            },
            RadicalLift {
                var: "r3".into(),
                radicand: parse("3")?,
                nonneg_step: 7,
                degree: 2,
            },
        ],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::Assume(0),                     // 0: x > 0
            L0Rule::Assume(1),                     // 1: y > 0
            L0Rule::MulPos(0, 0),                  // 2: x^2 > 0
            L0Rule::MulPos(0, 1),                  // 3: x*y > 0
            L0Rule::MulPos(1, 1),                  // 4: y^2 > 0
            L0Rule::AddNonNeg(2, 3),               // 5: x^2 + x*y > 0
            L0Rule::AddNonNeg(5, 4),               // 6: x^2 + x*y + y^2 > 0
            L0Rule::ConstPos(rat(3, 1)),           // 7: 3 > 0
            L0Rule::RadicalNonNeg(0),              // 8: r1 > 0
            L0Rule::RadicalEq(0),                  // 9: r1^2 - (x^2 + x*y + y^2) = 0
            L0Rule::RadicalNonNeg(1),              // 10: r3 > 0
            L0Rule::RadicalEq(1),                  // 11: r3^2 - 3 = 0
            L0Rule::AddNonNeg(8, 8),               // 12: 2*r1 > 0
            L0Rule::AddNonNeg(0, 1),               // 13: x + y > 0
            L0Rule::MulNonNeg(10, 13),             // 14: r3*(x + y) >= 0
            L0Rule::SquareNonNeg(parse("x - y")?), // 15: (x - y)^2 >= 0
            L0Rule::PolyIdentity {
                target: parse("(2*r1)^2 - (r3*(x + y))^2")?,
                base: Some(15),
                ideal_terms: vec![(parse("4")?, 9), (parse("-(x + y)^2")?, 11)],
            },
            L0Rule::NonNegSquareDiff {
                lhs_nonneg: 12,
                rhs_nonneg: 14,
                sq_diff: 16,
            },
        ],
        denom_guards: vec![],
        conclusion: 17,
    };
    Ok((problem, cert))
}

/// Verified flat L0 2-var AM-GM lemma: `x > 0, y > 0 |- sqrt(x*y) <= (x + y) / 2`.
fn lemma_sqrt_xy_le_am() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
    let problem = Problem {
        variables: vec!["x".into(), "y".into()],
        assumptions: vec![parse_relation("x > 0")?, parse_relation("y > 0")?],
        goal: parse_relation("sqrt(x * y) <= (x + y) / 2")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![RadicalLift {
            var: "r".into(),
            radicand: parse("x * y")?,
            nonneg_step: 2,
            degree: 2,
        }],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::Assume(0),                     // 0: x > 0
            L0Rule::Assume(1),                     // 1: y > 0
            L0Rule::MulPos(0, 1),                  // 2: x*y > 0
            L0Rule::AddNonNeg(0, 1),               // 3: x + y > 0
            L0Rule::RadicalNonNeg(0),              // 4: r > 0
            L0Rule::RadicalEq(0),                  // 5: r^2 - x*y = 0
            L0Rule::AddNonNeg(4, 4),               // 6: 2*r > 0
            L0Rule::SquareNonNeg(parse("x - y")?), // 7: (x - y)^2 >= 0
            L0Rule::PolyIdentity {
                target: parse("(x + y)^2 - (2*r)^2")?,
                base: Some(7),
                ideal_terms: vec![(parse("-4")?, 5)],
            },
            L0Rule::NonNegSquareDiff {
                lhs_nonneg: 3,
                rhs_nonneg: 6,
                sq_diff: 8,
            },
        ],
        denom_guards: vec![],
        conclusion: 9,
    };
    Ok((problem, cert))
}

/// Verified flat L0 2-var rational tangent bound: `x > 0, y > 0 |- x / (x + y) <= (x + y) / (4*y)`.
fn lemma_x_over_x_plus_y_le_tangent() -> Result<(Problem, ProofCert), Box<dyn std::error::Error>> {
    let problem = Problem {
        variables: vec!["x".into(), "y".into()],
        assumptions: vec![parse_relation("x > 0")?, parse_relation("y > 0")?],
        goal: parse_relation("x / (x + y) <= (x + y) / (4*y)")?,
    };
    let cert = ProofCert {
        radical_lifts: vec![],
        homogenization: None,
        case_split: None,
        steps: vec![
            L0Rule::Assume(0),                     // 0: x > 0
            L0Rule::Assume(1),                     // 1: y > 0
            L0Rule::AddNonNeg(0, 1),               // 2: x + y > 0
            L0Rule::ConstPos(rat(4, 1)),           // 3: 4 > 0
            L0Rule::MulPos(3, 1),                  // 4: 4*y > 0
            L0Rule::SquareNonNeg(parse("x - y")?), // 5: (x - y)^2 >= 0
            L0Rule::PolyIdentity {
                target: parse("(x + y)^2 - 4*x*y")?,
                base: Some(5),
                ideal_terms: vec![],
            },
        ],
        denom_guards: vec![(parse("x + y")?, 2), (parse("4*y")?, 4)],
        conclusion: 6,
    };
    Ok((problem, cert))
}

#[test]
fn positive_gauge_imo_2001_p2() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    let archive = TempArchive::from_lemmas(&[lemma_gauge_inv_sqrt_ge_amgm()?])?;
    let bank = archive.load_bank();
    assert_eq!(bank.local_len(), 1);

    let imo = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("c > 0")?,
        ],
        goal: parse_relation(
            "a / sqrt(a^2 + 8*b*c) + b / sqrt(b^2 + 8*c*a) + c / sqrt(c^2 + 8*a*b) >= 1",
        )?,
    };
    let cert = bank
        .solve_local(&imo, &BaselineStrategy, &cfg, limits)
        .ok_or("expected local gauge proof of IMO 2001 P2")?;
    verify_proof(&imo, &cert, limits)?;
    Ok(())
}

#[test]
fn positive_const_radical_cyclic_bound() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    let archive = TempArchive::from_lemmas(&[lemma_const_rad_sqrt_x2_xy_y2()?])?;
    let bank = archive.load_bank();
    assert!(bank.local_len() >= 1);

    let prob = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("c > 0")?,
        ],
        goal: parse_relation(
            "sqrt(a^2 + a*b + b^2) + sqrt(b^2 + b*c + c^2) + sqrt(c^2 + c*a + a^2) >= sqrt(3) * (a + b + c)",
        )?,
    };
    let cert = bank
        .solve_local(&prob, &BaselineStrategy, &cfg, limits)
        .ok_or("expected constant-radical local proof")?;
    verify_proof(&prob, &cert, limits)?;
    Ok(())
}

#[test]
fn positive_case_split_composition() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    let archive = TempArchive::from_lemmas(&[lemma_sqrt_xy_le_am()?])?;
    let bank = archive.load_bank();
    assert!(bank.local_len() >= 1);

    let target = Problem {
        variables: vec!["a".into(), "b".into()],
        assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
        goal: parse_relation("a + b - 2 * sqrt(a * b) >= 0")?,
    };

    struct CaseSplitMock;
    impl Strategy for CaseSplitMock {
        fn name(&self) -> &'static str {
            "cs-mock"
        }
        fn solve(&self, problem: &Problem, _config: &ProverConfig) -> SolveOutcome {
            let Ok(split_expr) = parse("a - b") else {
                return SolveOutcome::Unknown {
                    reason: "parse".into(),
                };
            };
            let leaf = ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: None,
                steps: vec![L0Rule::Assume(2), L0Rule::ConstZero],
                denom_guards: vec![],
                conclusion: 1,
            };
            let cert = ProofCert {
                radical_lifts: vec![],
                homogenization: None,
                case_split: Some(Box::new(verify::CaseSplitCert {
                    split_expr,
                    nonneg_branch: Box::new(leaf.clone()),
                    nonpos_branch: Box::new(leaf),
                })),
                steps: vec![],
                denom_guards: vec![],
                conclusion: 0,
            };
            if verify_proof(problem, &cert, PolyLimits::default()).is_ok() {
                SolveOutcome::Proved(cert)
            } else {
                SolveOutcome::Unknown {
                    reason: "mock failed".into(),
                }
            }
        }
    }

    let cert = bank
        .solve_local(&target, &CaseSplitMock, &cfg, limits)
        .ok_or("expected case_split composition proof")?;
    assert!(cert.case_split.is_some());
    verify_proof(&target, &cert, limits)?;
    Ok(())
}

#[test]
fn positive_ac_additive_complement_matching() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    let archive = TempArchive::from_lemmas(&[lemma_x_over_x_plus_y_le_tangent()?])?;
    let bank = archive.load_bank();
    assert!(bank.local_arity2_len() >= 1);

    // Matches `x / (x + y)` on `a / ((a + b) + c)` via AC additive complement `(a, b + c)`.
    let prob = Problem {
        variables: vec!["a".into(), "b".into(), "c".into()],
        assumptions: vec![
            parse_relation("a > 0")?,
            parse_relation("b > 0")?,
            parse_relation("c > 0")?,
        ],
        goal: parse_relation("a / ((a + b) + c) <= (a + b + c) / (4 * (b + c))")?,
    };
    let cert = bank
        .solve_local(&prob, &BaselineStrategy, &cfg, limits)
        .ok_or("expected AC additive complement (a, b+c) local proof")?;
    verify_proof(&prob, &cert, limits)?;
    Ok(())
}

#[test]
fn negative_sharp_boundary_counterexamples_zero_false_proofs() -> TestResult {
    let limits = PolyLimits::default();
    let cfg = ProverConfig::default();

    let archive = TempArchive::from_lemmas(&[
        lemma_gauge_inv_sqrt_ge_amgm()?,
        lemma_const_rad_sqrt_x2_xy_y2()?,
        lemma_x_over_x_plus_y_le_tangent()?,
    ])?;
    let bank = archive.load_bank();

    let false_problems = [
        // Sharp boundary violation on IMO 2001 P2 (equality at a = b = c = 1 gives 1 < 1001/1000).
        Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation(
                "a / sqrt(a^2 + 8*b*c) + b / sqrt(b^2 + 8*c*a) + c / sqrt(c^2 + 8*a*b) >= 1001/1000",
            )?,
        },
        // Sharp boundary violation on constant-radical cyclic bound (equality at a = b = c = 1).
        Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation(
                "sqrt(a^2 + a*b + b^2) + sqrt(b^2 + b*c + c^2) + sqrt(c^2 + c*a + a^2) >= 1001/1000 * sqrt(3) * (a + b + c)",
            )?,
        },
        // Sharp boundary violation on AC complement bound (equality at a = b + c = 2).
        Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("a / ((a + b) + c) + 1/1000 <= (a + b + c) / (4 * (b + c))")?,
        },
    ];

    for prob in &false_problems {
        assert!(
            bank.solve_local(prob, &BaselineStrategy, &cfg, limits)
                .is_none(),
            "local bank must reject false sharp-boundary goal: {:?}",
            prob.goal
        );
        assert!(
            !matches!(BaselineStrategy.solve(prob, &cfg), SolveOutcome::Proved(_)),
            "baseline prover must not prove false sharp-boundary goal: {:?}",
            prob.goal
        );
    }

    Ok(())
}
