//! Replay a limit directly or restrict a verified real tail to natural indices.
use crate::logic::{Certificate, KernelProfile};
use expr::{analysis::Limit, logic::Lower};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum LimitProof {
    Direct(Certificate),
    RealTail(Certificate),
}
impl LimitProof {
    pub fn check(&self, expected: &Limit) -> Option<()> {
        self.check_profile(expected).map(|_| ())
    }

    pub fn check_profile(&self, expected: &Limit) -> Option<KernelProfile> {
        match self {
            Self::Direct(c) => c.check_profile(&expected.statement()?),
            Self::RealTail(c) => c.check_profile(&expected.real_tail()?.statement()?),
        }
    }
}
