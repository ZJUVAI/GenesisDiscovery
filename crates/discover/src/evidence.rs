//! Only exact replay can give a record mathematical authority.
use crate::Result;
use expr::logic::{Formula, Sort, Statement};
use num_rational::BigRational;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use verify::{
    CounterexampleCert, EvidenceLevel as Level, PcfDisproofCert, PcfGoal, PcfProofCert, Problem,
    logic::{Certificate, Goal},
    optimum::{Optimum, Status},
    partition::{Partition, Verdict},
};

pub type Point = BTreeMap<String, BigRational>;
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum Claim {
    Formula(Statement),
    Equality(Box<Problem>, Point),
    Optimum(Box<Problem>, Status),
    Pcf(Box<PcfGoal>),
    Moments(usize),
    Distance(verify::distance::Goal),
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Source {
    pub claim: Claim,
    pub parameters: BTreeMap<String, i64>,
}
impl From<Statement> for Source {
    fn from(s: Statement) -> Self {
        Self {
            claim: Claim::Formula(s),
            parameters: Default::default(),
        }
    }
}
impl Source {
    // The index also compares the full source on every ID match.
    pub fn id(&self) -> Result<String> {
        let bytes = serde_json::to_vec(self)?;
        let hash = bytes.iter().fold(0xcbf29ce484222325u64, |n, b| {
            (n ^ u64::from(*b)).wrapping_mul(0x100000001b3)
        });
        Ok(format!("{hash:016x}"))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Evidence {
    Proof(Certificate),
    Counterexample(Box<CounterexampleCert>),
    Cells(Partition),
    Equality,
    Optimum(Box<Optimum>),
    Pcf(Box<PcfProofCert>),
    NegativePcf(Box<PcfDisproofCert>),
    Moments(verify::finite_sum::moments::Transition),
    Distance(verify::distance::Proof),
    Numeric(String),
    Known(String),
    Checked(String),
    Unknown(String),
}

/// Only a real atomic sequent has a faithful arithmetic projection in both directions.
pub fn arithmetic(s: &Statement) -> Option<Problem> {
    if !s.variables.iter().all(|(_, t)| *t == Sort::Real)
        || !s.assumptions.iter().all(|a| matches!(a, Formula::Atom(_)))
        || !matches!(s.goal, Formula::Atom(_))
    {
        return None;
    }
    Goal::new(s)?.arithmetic()
}

impl Evidence {
    pub fn replay(&self, source: &Source) -> Result<Level> {
        use Claim as C;
        use Evidence as E;
        match (&source.claim, self) {
            (C::Formula(s), E::Proof(c)) => {
                c.check(s).ok_or("proof rejected")?;
            }
            (C::Formula(s), E::Counterexample(c)) => {
                arithmetic(s)
                    .ok_or("invalid refutation scope")?
                    .check_counterexample(c)?;
                return Ok(Level::Disproved);
            }
            (C::Formula(s), E::Cells(c)) => {
                return Ok(
                    match c
                        .check(&arithmetic(s).ok_or("invalid partition scope")?)
                        .ok_or("partition rejected")?
                    {
                        Verdict::Refuted(_) => Level::Disproved,
                        Verdict::Undefined(_) => Level::Unknown,
                        Verdict::Valid => Level::Proved,
                    },
                );
            }
            (C::Equality(p, x), E::Equality) if verify::verify_attainment(p, x) => {}
            (C::Optimum(p, status), E::Optimum(c)) if c.check(p) == Some(*status) => {}
            (C::Distance(g), E::Distance(p)) => {
                return g.replay(p).ok_or_else(|| "invalid distance proof".into());
            }
            (C::Moments(a), E::Moments(t)) => t.check(*a).ok_or("invalid moment transition")?,
            (C::Pcf(g), E::Pcf(c)) => {
                g.check_proof(c)?;
            }
            (C::Pcf(g), E::NegativePcf(c)) => {
                g.check_disproof(c)?;
                return Ok(Level::Disproved);
            }
            (_, E::Numeric(_)) => return Ok(Level::Numeric),
            (_, E::Known(_)) => return Ok(Level::Known),
            (_, E::Checked(_)) => return Ok(Level::Checked),
            (_, E::Unknown(_)) => return Ok(Level::Unknown),
            _ => return Err("invalid witness or evidence type".into()),
        }
        Ok(Level::Proved)
    }
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Attempt {
    pub generator: String,
    pub source_id: String,
    pub parents: Vec<String>,
    pub seed: u64,
    pub budget: usize,
    pub elapsed_us: u64,
    pub states: usize,
    pub reason: String,
    pub observations: Vec<String>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Record {
    pub id: String,
    pub source: Source,
    pub attempt: Attempt,
    pub dependencies: Vec<String>,
    pub level: Level,
    pub evidence: Evidence,
}
impl Record {
    pub fn checked(source: Source, evidence: Evidence, attempt: Attempt) -> Result<Self> {
        let level = evidence.replay(&source)?;
        Ok(Self {
            id: source.id()?,
            source,
            evidence,
            attempt,
            level,
            dependencies: vec![],
        })
    }
    pub fn check(&self, expected: &Source) -> Result<()> {
        if self.source != *expected
            || expected.id()? != self.id
            || self.evidence.replay(expected)? != self.level
        {
            return Err("source, identity or evidence mismatch".into());
        }
        Ok(())
    }
}
