//! Untrusted baseline prover and Strategy trait (future AI hook).

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[cfg(test)]
mod tests {
    use super::*;
    use clarabel::algebra::CscMatrix;
    use clarabel::solver::{
        DefaultSettings, DefaultSolver, IPSolver, SolverStatus, SupportedConeT,
    };

    #[test]
    fn smoke() {
        assert!(!version().is_empty());
    }

    #[test]
    fn clarabel_sdp_smoke() -> Result<(), Box<dyn std::error::Error>> {
        // Minimize x0 subject to [[x0, 1], [1, x0]] >= 0 (PSD) => optimal x0 = 1.
        // Clarabel PSDTriangleConeT(2) uses upper-triangular svec: [X_00, sqrt(2)*X_01, X_11].
        // A*x + s = b => s = b - A*x = [x0, sqrt(2), x0]
        // => A = [[-1], [0], [-1]], b = [0, sqrt(2), 0].
        let p = CscMatrix::zeros((1, 1));
        let q = vec![1.0];
        let a = CscMatrix::new(3, 1, vec![0, 2], vec![0, 2], vec![-1.0, -1.0]);
        let b = vec![0.0, std::f64::consts::SQRT_2, 0.0];
        let cones = [SupportedConeT::PSDTriangleConeT(2)];
        let settings = DefaultSettings {
            verbose: false,
            ..Default::default()
        };
        let mut solver = DefaultSolver::new(&p, &q, &a, &b, &cones, settings)?;
        solver.solve();
        assert_eq!(solver.solution.status, SolverStatus::Solved);
        assert!((solver.solution.x[0] - 1.0).abs() < 1e-6);
        Ok(())
    }
}
