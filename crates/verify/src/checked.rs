//! A checked certificate borrows the exact statement it proves.
//! Only this module constructs the pair. Serialized data must be checked again.
use crate::*;
use expr::PolyLimits;

#[derive(Debug)]
pub struct Checked<'a, G, C> {
    goal: &'a G,
    certificate: &'a C,
}

impl<'a, G, C> Checked<'a, G, C> {
    pub fn goal(&self) -> &'a G {
        self.goal
    }
    pub fn certificate(&self) -> &'a C {
        self.certificate
    }
}

pub type VerifiedProof<'a> = Checked<'a, Problem, ProofCert>;
pub type VerifiedCounterexample<'a> = Checked<'a, Problem, CounterexampleCert>;

impl Problem {
    pub fn check_proof<'a>(
        &'a self,
        certificate: &'a ProofCert,
        limits: PolyLimits,
    ) -> Result<VerifiedProof<'a>, VerifyError> {
        verify_proof(self, certificate, limits)?;
        Ok(Checked {
            goal: self,
            certificate,
        })
    }
    pub fn check_counterexample<'a>(
        &'a self,
        certificate: &'a CounterexampleCert,
    ) -> Result<VerifiedCounterexample<'a>, VerifyError> {
        verify_counterexample(self, certificate)?;
        Ok(Checked {
            goal: self,
            certificate,
        })
    }
}

impl PcfGoal {
    pub fn check_proof<'a>(
        &'a self,
        certificate: &'a PcfProofCert,
    ) -> Result<Checked<'a, Self, PcfProofCert>, PcfVerifyError> {
        verify_pcf_proof(self, certificate)?;
        Ok(Checked {
            goal: self,
            certificate,
        })
    }
    pub fn check_disproof<'a>(
        &'a self,
        certificate: &'a PcfDisproofCert,
    ) -> Result<Checked<'a, Self, PcfDisproofCert>, PcfVerifyError> {
        verify_pcf_disproof(self, certificate)?;
        Ok(Checked {
            goal: self,
            certificate,
        })
    }
}

impl logic::Certificate {
    /// Bind the verified proof to the expected statement for scoped reuse.
    pub fn checked<'a>(
        &'a self,
        statement: &'a expr::logic::Statement,
    ) -> Option<Checked<'a, expr::logic::Statement, Self>> {
        self.check(statement)?;
        Some(Checked {
            goal: statement,
            certificate: self,
        })
    }
}
