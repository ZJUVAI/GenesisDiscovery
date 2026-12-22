//! Per-thread event counters. A traced tactic takes a difference of two
//! snapshots, so nested calls contribute to their parent without a global lock.
use std::cell::Cell;
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Events {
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
pub(crate) fn snapshot() -> Events {
    TOTAL.get()
}
impl Events {
    pub(crate) fn elapsed(self) -> Self {
        let t = snapshot();
        Self {
            size_limit: t.size_limit - self.size_limit,
            missing_guard: t.missing_guard - self.missing_guard,
            numerical_failure: t.numerical_failure - self.numerical_failure,
            exact_reconstruction_failure: t.exact_reconstruction_failure
                - self.exact_reconstruction_failure,
        }
    }
}
