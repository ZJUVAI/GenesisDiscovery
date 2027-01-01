//! Read short polynomial derivations and replay them as standard L0 certificates.
use expr::{PolyLimits, parse, parse_relation};
use serde::Deserialize;
use std::io::{self, BufRead};
use verify::{L0Rule as Rule, Problem, ProofCert, verify_proof};

#[derive(Deserialize)]
enum Step {
    Unit,
    Divide(usize, usize, String),
    Weight(u64, u64),
    Rational(String),
    Square(String),
    Add(usize, usize),
    Mul(usize, usize),
    Positive(usize, usize),
    Rewrite(String, Option<usize>, Vec<(String, usize)>),
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    variables: Vec<String>,
    assumptions: Vec<String>,
    goal: String,
    steps: Vec<Step>,
    scale: Option<String>,
}
fn check(input: Input) -> Option<usize> {
    if input.steps.len() > 128 || input.assumptions.len() > 64 {
        return None;
    }
    let problem = Problem {
        variables: input.variables,
        assumptions: input
            .assumptions
            .iter()
            .map(|s| parse_relation(s))
            .collect::<Result<_, _>>()
            .ok()?,
        goal: parse_relation(&input.goal).ok()?,
    };
    let mut steps: Vec<_> = (0..problem.assumptions.len()).map(Rule::Assume).collect();
    for step in input.steps {
        steps.push(match step {
            Step::Unit => Rule::HomogUnit,
            Step::Divide(product_step, pos_factor_step, s) => Rule::DivPosFactor {
                product_step,
                pos_factor_step,
                quotient: parse(&s).ok()?,
            },
            Step::Rational(s) => {
                if s.len() > 1024 {
                    return None;
                }
                Rule::ConstPos(s.parse().ok()?)
            }
            Step::Weight(n, d) => {
                if n == 0 || d == 0 {
                    return None;
                }
                Rule::ConstPos(num_rational::BigRational::new(n.into(), d.into()))
            }
            Step::Square(s) => Rule::SquareNonNeg(parse(&s).ok()?),
            Step::Add(i, j) => Rule::AddNonNeg(i, j),
            Step::Mul(i, j) => Rule::MulNonNeg(i, j),
            Step::Positive(i, j) => Rule::MulPos(i, j),
            Step::Rewrite(target, base, terms) => Rule::PolyIdentity {
                target: parse(&target).ok()?,
                base,
                ideal_terms: terms
                    .into_iter()
                    .map(|(p, i)| Some((parse(&p).ok()?, i)))
                    .collect::<Option<_>>()?,
            },
        });
    }
    let cert = ProofCert {
        conclusion: steps.len().checked_sub(1)?,
        steps,
        radical_lifts: vec![],
        homogenization: match input.scale {
            Some(s) => Some(verify::Homogenization {
                scale_sum: parse(&s).ok()?,
                pos_sum_step: None,
                check_origin: true,
            }),
            None => None,
        },
        case_split: None,
        denom_guards: vec![],
    };
    verify_proof(&problem, &cert, PolyLimits::default()).ok()?;
    Some(cert.step_count())
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!(
            "{}",
            serde_json::to_string(&serde_json::from_str(&line?).ok().and_then(check))?
        );
    }
    Ok(())
}
