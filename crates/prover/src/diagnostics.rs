//! Per-thread event counters. A traced tactic takes a difference of two
//! snapshots, so nested calls contribute to their parent without a global lock.
use std::cell::Cell;
#[derive(Default, serde::Serialize, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Events {
    pub leaf_calls: u64,
    pub rejected: u64,
    pub regions: u64,
    pub planner_proofs: u64,
    pub states: u64,
    pub generated: u64,
    pub hits: u64,
    pub numerical_success: u64,
    pub size_limit: u64,
    pub missing_guard: u64,
    pub numerical_failure: u64,
    pub exact_reconstruction_failure: u64,
}
thread_local! {static TOTAL:Cell<Events>=Cell::default();}
pub(crate) fn record(f: impl FnOnce(&mut Events)) {
    let mut t = TOTAL.get();
    f(&mut t);
    TOTAL.set(t);
}
pub fn snapshot() -> Events {
    TOTAL.get()
}
impl Events {
    pub fn elapsed(self) -> Self {
        let t = snapshot();
        Self {
            leaf_calls: t.leaf_calls - self.leaf_calls,
            rejected: t.rejected - self.rejected,
            regions: t.regions - self.regions,
            planner_proofs: t.planner_proofs - self.planner_proofs,
            states: t.states - self.states,
            generated: t.generated - self.generated,
            hits: t.hits - self.hits,
            numerical_success: t.numerical_success - self.numerical_success,
            size_limit: t.size_limit - self.size_limit,
            missing_guard: t.missing_guard - self.missing_guard,
            numerical_failure: t.numerical_failure - self.numerical_failure,
            exact_reconstruction_failure: t.exact_reconstruction_failure
                - self.exact_reconstruction_failure,
        }
    }
}
