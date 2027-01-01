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
