//! Shared numerical solver for dense, facial and symmetry-reduced SOS.
use clarabel::algebra::CscMatrix;
use clarabel::solver::{DefaultSettings, DefaultSolver, IPSolver, SolverStatus, SupportedConeT};

// Clarabel allocates a dense Hessian on the triangular entries of each
// positive semidefinite cone. Orbit reduction decreases the number of
// variables but leaves this storage intact. The KKT factors cost extra.
const MAX_PSD_HESSIAN_BYTES: usize = 32 * 1024 * 1024;

fn fits_psd_budget(cones: &[SupportedConeT<f64>]) -> bool {
    cones
        .iter()
        .try_fold(MAX_PSD_HESSIAN_BYTES, |remaining, cone| {
            let SupportedConeT::PSDTriangleConeT(n) = cone else {
                return Some(remaining);
            };
            let entries = n.checked_mul(n.checked_add(1)?)? / 2;
            let bytes = entries
                .checked_mul(entries)?
                .checked_mul(size_of::<f64>())?;
            remaining.checked_sub(bytes)
        })
        .is_some()
}

/// A backend returns untrusted primal coordinates. All exact repair is shared.
pub trait SdpBackend {
    fn solve(
        &self,
        p: &CscMatrix<f64>,
        q: &[f64],
        a: &CscMatrix<f64>,
        b: &[f64],
        cones: &[SupportedConeT<f64>],
        settings: DefaultSettings<f64>,
    ) -> Option<Vec<f64>>;
}
pub struct Clarabel;
impl SdpBackend for Clarabel {
    fn solve(
        &self,
        p: &CscMatrix<f64>,
        q: &[f64],
        a: &CscMatrix<f64>,
        b: &[f64],
        cones: &[SupportedConeT<f64>],
        settings: DefaultSettings<f64>,
    ) -> Option<Vec<f64>> {
        if crate::search::deadline_exceeded() {
            return None;
        }
        if !fits_psd_budget(cones) {
            crate::diagnostics::record(|e| e.size_limit += 1);
            return None;
        }
        let Ok(mut solver) = DefaultSolver::new(p, q, a, b, cones, settings) else {
            crate::diagnostics::record(|e| e.numerical_failure += 1);
            return None;
        };
        if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| solver.solve())).is_err() {
            crate::diagnostics::record(|e| e.numerical_failure += 1);
            return None;
        }
        if !matches!(
            solver.solution.status,
            SolverStatus::Solved | SolverStatus::AlmostSolved
        ) {
            crate::diagnostics::record(|e| e.numerical_failure += 1);
            return None;
        }
        crate::diagnostics::record(|e| e.numerical_success += 1);
        Some(solver.solution.x)
    }
}

/// Merge repeated row indices in each column before applying the caller's
/// numerical drop threshold. Exact reconstruction checks every coefficient.
fn assemble(rows: usize, columns: Vec<Vec<(usize, f64)>>, drop: f64) -> Option<CscMatrix<f64>> {
    let n = columns.len();
    let mut colptr = Vec::with_capacity(n + 1);
    let mut rowval = Vec::new();
    let mut nzval = Vec::new();
    colptr.push(0);
    for mut entries in columns {
        entries.sort_by_key(|entry| entry.0);
        for group in entries.chunk_by(|a, b| a.0 == b.0) {
            let row = group[0].0;
            let value: f64 = group.iter().map(|entry| entry.1).sum();
            if row >= rows || !value.is_finite() {
                return None;
            }
            if value.abs() > drop {
                rowval.push(row);
                nzval.push(value);
            }
        }
        colptr.push(rowval.len());
    }
    Some(CscMatrix::new(rows, n, colptr, rowval, nzval))
}

pub(crate) fn solve_sdp(
    columns: Vec<Vec<(usize, f64)>>,
    b: &[f64],
    cones: &[SupportedConeT<f64>],
    q: &[f64],
    max_iter: u32,
    drop: f64,
) -> Option<Vec<f64>> {
    if crate::search::deadline_exceeded() || columns.len() != q.len() {
        return None;
    }
    let a = assemble(b.len(), columns, drop)?;
    let p = CscMatrix::zeros((q.len(), q.len()));
    let settings = DefaultSettings {
        verbose: false,
        max_iter,
        time_limit: 1.5,
        tol_gap_abs: 1e-9,
        tol_gap_rel: 1e-9,
        tol_feas: 1e-9,
        ..Default::default()
    };
    Clarabel.solve(&p, q, &a, b, cones, settings)
}

#[cfg(test)]
mod tests {
    use super::{assemble, fits_psd_budget};
    use clarabel::solver::SupportedConeT::{PSDTriangleConeT as Psd, ZeroConeT as Zero};

    #[test]
    fn budget_uses_cone_dimensions_and_sums_all_blocks() {
        assert!(fits_psd_budget(&[Zero(8000), Psd(63)]));
        assert!(!fits_psd_budget(&[Psd(64)]));
        assert!(fits_psd_budget(&[Psd(48), Psd(48)]));
        assert!(!fits_psd_budget(&[Psd(48), Psd(48), Psd(48), Psd(48)]));
        assert!(!fits_psd_budget(&[Psd(usize::MAX)]));
    }

    #[test]
    fn merge_before_threshold_and_keep_empty_columns() -> Result<(), &'static str> {
        let cols = vec![
            vec![(2, 0.5), (0, 1.0), (2, 1.0), (0, -1.0)],
            vec![],
            vec![(1, 1.0)],
        ];
        let a = assemble(3, cols, 1.0).ok_or("assembly")?;
        assert_eq!(a.colptr, vec![0, 1, 1, 1]);
        assert_eq!(a.rowval, vec![2]);
        assert_eq!(a.nzval, vec![1.5]);
        assert!(assemble(1, vec![vec![(0, f64::NAN)]], 0.0).is_none());
        assert!(assemble(1, vec![vec![(1, 1.0)]], 0.0).is_none());
        Ok(())
    }
}
