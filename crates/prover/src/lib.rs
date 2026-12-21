//! Untrusted baseline prover and Strategy trait (future AI hook).
//! Every `Proved` or `Disproved` result is independently verified by `verify`.

pub mod amgm;
pub mod bound_rel;
pub mod buffalo;
pub mod casesplit;
pub mod cauchy;
pub mod constraint_homog;
pub mod counterexample;
pub mod holder;
pub mod l1_apply;
pub mod multistep;
pub mod pcf;
pub mod rad_env;
pub mod rad_lower;
pub mod sos;
pub mod step_env;
pub mod strategy;
pub mod subst;
pub mod tangent;

pub use bound_rel::{solve_bound, solve_relation};
pub use counterexample::find_counterexample;
pub use pcf::{DiscoveredPcf, PcfDiscoveryBudget, PcfSolveOutcome, discover_pcfs, solve_pcf};
pub use step_env::{StepAction, StepProblem, StepRequest, StepResponse, handle_step_request};
pub use strategy::{BoundOutcome, ProverConfig, RelationOutcome, SolveOutcome, Strategy};

use egraph::prove_equality_cert;
use expr::{PolyLimits, RelOp};
use verify::Problem;

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

/// Minimal pure-L0 leaf strategy (no L1 library, no auto-homogenization, no Cauchy/Tangent/Ravi/Buffalo/multi-step heuristics).
#[derive(Debug, Default, Clone, Copy)]
pub struct MinimalLeafStrategy;

impl Strategy for MinimalLeafStrategy {
    fn name(&self) -> &'static str {
        "minimal_l0_leaf"
    }

    fn solve(&self, problem: &Problem, config: &ProverConfig) -> SolveOutcome {
        if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
            return SolveOutcome::Unknown {
                reason: "transcendental_unsupported".to_string(),
            };
        }

        if let Some(ce) = find_counterexample(problem, config.max_counterexample_samples) {
            return SolveOutcome::Disproved(ce);
        }

        let limits = PolyLimits::default();
        if problem.goal.op == RelOp::Eq {
            if let Some(cert) = prove_equality_cert(problem, limits) {
                return SolveOutcome::Proved(cert);
            }
            return SolveOutcome::Unknown {
                reason: "equality_not_proved".to_string(),
            };
        }

        let max_deg = config.max_sos_degree.min(4);
        let max_vars = config.max_sos_vars.min(4);
        if let Some(cert) =
            sos::prove_inequality_sos_no_homog(problem, 1, max_deg, max_vars, limits)
        {
            return SolveOutcome::Proved(cert);
        }

        SolveOutcome::Unknown {
            reason: "minimal_leaf_not_proved".to_string(),
        }
    }
}

/// Deterministic POC v0.1 baseline strategy:
/// 1. Reject transcendental expressions cleanly.
/// 2. Fast exact-verified counterexample search.
/// 3. Equality proving via `egraph` + exact polynomial ideal reduction.
/// 4. Inequality proving via pure-L0 SOS (`clarabel` SDP + rational LDL^T + positive-orthant weights).
#[derive(Debug, Default, Clone, Copy)]
pub struct BaselineStrategy;

impl Strategy for BaselineStrategy {
    fn name(&self) -> &'static str {
        "baseline_l0_v0"
    }

    fn solve(&self, problem: &Problem, config: &ProverConfig) -> SolveOutcome {
        if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
            return SolveOutcome::Unknown {
                reason: "transcendental_unsupported".to_string(),
            };
        }

        // Step 1: fast numerical counterexample search (verified by `verify::verify_counterexample`).
        if let Some(ce) = find_counterexample(problem, config.max_counterexample_samples) {
            return SolveOutcome::Disproved(ce);
        }

        let limits = PolyLimits::default();

        // Step 1b: automatic `abs(E)` elimination via minimal L0 `CaseSplitCert`.
        if let Some(cert) = casesplit::prove_via_abs_split(problem, self, config, limits, 0) {
            return SolveOutcome::Proved(cert);
        }

        // Step 2: equality proving via `egraph` / exact polynomial ideal reduction.
        if problem.goal.op == RelOp::Eq {
            if let Some(cert) = prove_equality_cert(problem, limits) {
                return SolveOutcome::Proved(cert);
            }
            return SolveOutcome::Unknown {
                reason: "equality_not_proved".to_string(),
            };
        }

        // Step 3: automatic local tangent-line & cyclic telescoping decomposition.
        if let Some(cert) = tangent::prove_via_tangent_line(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = tangent::prove_via_cyclic_telescoping(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = tangent::prove_via_constrained_pairwise_tangent(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = tangent::prove_via_abcd_pairwise_collapse(problem, limits) {
            return SolveOutcome::Proved(cert);
        }

        // Step 3b: L1 radical upper/lower-bound application with 100% pure-L0 inline expansion.
        if let Some(cert) = l1_apply::prove_radical_sum_via_l1(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = l1_apply::prove_recip_radical_sum_via_l1(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = l1_apply::prove_kth_root_sum_via_l1(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = l1_apply::prove_cuberoot_sum_via_power_mean(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }

        // Step 3b2: ultra-fast zero-SDP pure-L0 factorwise weighted AM-GM (`prod (A_j + B_j) >= C * M`),
        // univariate factor lower bound + 3-term Hölder (`prod f_i(x_i) >= RHS`), and degree-7 cyclic recip-pair SOS.
        if let Some(cert) = amgm::prove_via_factor_amgm(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_via_cyclic_recip_pair(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = amgm::prove_via_univar_factor_bound(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }

        // Step 3c: even-power variable halving (`x^2 -> u >= 0`), cutting degree in half in pure L0.
        if let Some(cert) = subst::prove_via_even_power_subst(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }

        // Step 3d: pure-L0 Titu / Cauchy-Schwarz Engel-form reduction for rational & radical sums.
        if let Some(cert) = cauchy::prove_via_titu_cauchy(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_via_complement_titu(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_via_reverse_am_gm(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_via_denom_pow_amgm(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_radical_sum_via_cauchy(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }
        // Step 3e: pure-L0 Hölder lower bound & Cauchy-Schwarz upper bound for `sum P_i / sqrt(D_i)` and `sum P_i / D_i^(1/3)`.
        if let Some(cert) = holder::prove_recip_radical_via_holder(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = holder::prove_recip_cuberoot_via_holder(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) =
            holder::prove_recip_radical_upper_via_cauchy(problem, self, config, limits)
        {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = holder::prove_via_square_lift(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = holder::prove_via_sixth_power_lift(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) =
            rad_lower::prove_sqrt_sum_via_linear_lower(problem, self, config, limits)
        {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_via_assump_sqrt_amgm(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_mixed_denom_sqrt_cauchy(problem, self, config, limits)
        {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_radical_sum_via_amgm(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_via_e2_sqrt_factor(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_via_sqrt3_e2_bound(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_sqrt_ratio_strict_amgm(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_carleman_mixed_root(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_cbrt_avg_upper_bound(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_strict_2var_sqrt_amgm(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_holder_e2_ge_3_sqrt(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = casesplit::prove_sphere_cubic_bound(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = casesplit::prove_s3_cubic_sqrt3_bound(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = casesplit::prove_real_s3_quad_sqrt3(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = casesplit::prove_quad_shift_casesplit(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_denom_quad_lower_cauchy(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = amgm::prove_s_p_ge_e2_recip_bound(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = amgm::prove_e2_weighted_recip_amgm(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_recip_sum_ge_1_cauchy(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_shifted_weighted_nesbitt(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_4var_cyclic_cubic_denom(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_unit_sum_xy_sqrt_third(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_sqrt_sum_xy_lower(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_sqrt_pair_sum_ge(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_sqrt_ratio_cube_lower(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = rad_lower::prove_unit_sum_sqrt3_abc(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = amgm::prove_unit_sum_deg5_factor_sos(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = amgm::prove_abc_ge_1_cyclic_linear_shift(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = amgm::prove_4var_cyclic_cube_prod(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = amgm::prove_2var_quad_shift_prod(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = amgm::prove_abc_ge_1_recip_prod_27_8(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_5var_cyclic_unit_prod_cauchy(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_abc_ge_1_recip_pow432(problem, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = cauchy::prove_e2_3_recip_quad_sum(problem, limits) {
            return SolveOutcome::Proved(cert);
        }

        // Step 3f: ultra-fast (< 1 ms, zero-SDP) pure-L0 Buffalo Way positive-coefficient pass.
        if let Some(cert) = buffalo::prove_via_buffalo_way(problem, false, limits) {
            return SolveOutcome::Proved(cert);
        }

        // Step 4: pure-L0 SOS proving (with radical lift, denominator guards, positive-orthant
        // product weights, and `(sum x_i)^k` multipliers).
        if let Some(cert) = sos::prove_inequality_sos(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }

        // Step 4a: pure-L0 Buffalo Way with SOS on `(z, u, v)` (deduplicated across 6 orderings).
        if let Some(cert) = buffalo::prove_via_buffalo_way(problem, true, limits) {
            return SolveOutcome::Proved(cert);
        }
        // Step 4a2: pure-L0 3-way Pigeonhole split around `1` (`(a-1)(b-1) >= 0` or cyclic).
        if let Some(cert) = casesplit::prove_via_pigeonhole_one(problem, config, limits) {
            return SolveOutcome::Proved(cert);
        }

        // Step 4b: unit-product parametrization (`a_1 * ... * a_n = 1` -> `a_i = u_i / u_{i+1}`) and
        // reciprocal substitution (`a_i = 1 / r_i`, back-sub `r_i = prod_{j != i} a_j`) in pure L0.
        if let Some(cert) = subst::prove_via_prod_one_recip(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = subst::prove_via_prod_one_param(
            problem,
            config.max_multiplier_degree,
            config.max_sos_degree,
            config.max_sos_vars,
            limits,
        ) {
            return SolveOutcome::Proved(cert);
        }

        // Step 4c: fallback WLOG ordering `CaseSplitCert` for 2-var and 3-var non-SOS inequalities.
        if let Some(cert) = casesplit::prove_via_wlog_split(problem, config, limits) {
            return SolveOutcome::Proved(cert);
        }

        // Step 5: budgeted deterministic multi-step reasoning (`sqrt-var subst`, `general recip subst`).
        if let Some(cert) = multistep::prove_multistep(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }

        // Step 5b: pure-L0 rational radical envelopes (`sqrt(E) >= 2TE/(E+T^2)` / `<= (E+T^2)/(2T)`).
        if let Some(cert) = rad_env::prove_via_rational_sqrt_envelope(problem, self, config, limits)
        {
            return SolveOutcome::Proved(cert);
        }

        // Step 5c: pure-L0 constraint-driven homogenization (unused constraints, `P <= C`, `P_high = P_low`).
        if let Some(cert) =
            constraint_homog::prove_via_drop_unused_constraints(problem, self, config, limits)
        {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = constraint_homog::prove_via_ineq_homog(problem, self, config, limits) {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) = constraint_homog::prove_via_rat_eq_homog(problem, self, config, limits)
        {
            return SolveOutcome::Proved(cert);
        }
        if let Some(cert) =
            constraint_homog::prove_via_real_prod_one_sq_amgm(problem, config, limits)
        {
            return SolveOutcome::Proved(cert);
        }

        let reason = if problem.goal.lhs.has_radicals() || problem.goal.rhs.has_radicals() {
            "radical_not_sos".to_string()
        } else {
            "non_sos_or_high_degree".to_string()
        };
        SolveOutcome::Unknown { reason }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::parse_relation;
    use verify::{verify_counterexample, verify_proof};

    #[test]
    fn prove_nesbitt_pure_l0() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("a/(b + c) + b/(c + a) + c/(a + b) >= 3/2")?,
        };
        let out = BaselineStrategy.solve(&problem, &ProverConfig::default());
        match out {
            SolveOutcome::Proved(cert) => {
                verify_proof(&problem, &cert, PolyLimits::default())?;
            }
            other => panic!("expected Nesbitt to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_schur_deg3_pure_l0() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("a*(a - b)*(a - c) + b*(b - c)*(b - a) + c*(c - a)*(c - b) >= 0")?,
        };
        let out = BaselineStrategy.solve(&problem, &ProverConfig::default());
        match out {
            SolveOutcome::Proved(cert) => {
                verify_proof(&problem, &cert, PolyLimits::default())?;
            }
            other => panic!("expected Schur deg 3 to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn disprove_near_true_nesbitt() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("a/(b + c) + b/(c + a) + c/(a + b) >= 151/100")?,
        };
        let out = BaselineStrategy.solve(&problem, &ProverConfig::default());
        match out {
            SolveOutcome::Disproved(ce) => {
                verify_counterexample(&problem, &ce)?;
            }
            other => panic!("expected false Nesbitt to be disproved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_constrained_cubic_via_auto_homog() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b + c = 1")?,
            ],
            goal: parse_relation("a^3 + b^3 + c^3 >= 1/9")?,
        };
        match BaselineStrategy.solve(&problem, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&problem, &cert, PolyLimits::default())?,
            other => panic!("expected constrained cubic to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_nonstrict_schur_via_homog_origin() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
            ],
            goal: parse_relation("a*(a - b)*(a - c) + b*(b - c)*(b - a) + c*(c - a)*(c - b) >= 0")?,
        };
        match BaselineStrategy.solve(&problem, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&problem, &cert, PolyLimits::default())?,
            other => panic!("expected non-strict Schur to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_radical_am_gm_via_conjugate_multiplier() -> Result<(), Box<dyn std::error::Error>> {
        let problem = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![parse_relation("a >= 0")?, parse_relation("b >= 0")?],
            goal: parse_relation("(a + b)/2 >= sqrt(a*b)")?,
        };
        match BaselineStrategy.solve(&problem, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&problem, &cert, PolyLimits::default())?,
            other => panic!("expected radical AM-GM to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_4var_rational_and_radical_via_tangent() -> Result<(), Box<dyn std::error::Error>> {
        // 4-variable rational sum: a+b+c+d = 4 |- a^2/(1+a) + b^2/(1+b) + c^2/(1+c) + d^2/(1+d) >= 2
        let p1 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into(), "d".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("d > 0")?,
                parse_relation("a + b + c + d = 4")?,
            ],
            goal: parse_relation("a^2/(1 + a) + b^2/(1 + b) + c^2/(1 + c) + d^2/(1 + d) >= 2")?,
        };
        match BaselineStrategy.solve(&p1, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p1, &cert, PolyLimits::default())?,
            other => panic!("expected 4-var rational tangent to be proved, got {other:?}"),
        }

        // 3-variable radical sum: a+b+c = 3 |- sqrt(a) + sqrt(b) + sqrt(c) <= 3
        let p2 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b + c = 3")?,
            ],
            goal: parse_relation("sqrt(a) + sqrt(b) + sqrt(c) <= 3")?,
        };
        match BaselineStrategy.solve(&p2, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p2, &cert, PolyLimits::default())?,
            other => panic!("expected 3-var radical tangent to be proved, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn prove_radical_sum_l1_and_deg2_homog() -> Result<(), Box<dyn std::error::Error>> {
        // L1 radical upper-bound inline expansion: a+b+c=3 |- sqrt(3*a+1)+sqrt(3*b+1)+sqrt(3*c+1) <= 6
        let p_rad = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b + c = 3")?,
            ],
            goal: parse_relation("sqrt(3*a + 1) + sqrt(3*b + 1) + sqrt(3*c + 1) <= 6")?,
        };
        let cert_rad = l1_apply::prove_radical_sum_via_l1(&p_rad, 2, 6, 4, PolyLimits::default())
            .ok_or("expected L1 radical sum proof")?;
        verify_proof(&p_rad, &cert_rad, PolyLimits::default())?;

        // Degree-2 homogenization: a^2 + b^2 + c^2 = 3 |- a^2*b^2 + b^2*c^2 + c^2*a^2 <= 3
        let p_d2 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a^2 + b^2 + c^2 = 3")?,
            ],
            goal: parse_relation("a^2*b^2 + b^2*c^2 + c^2*a^2 <= 3")?,
        };
        match BaselineStrategy.solve(&p_d2, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p_d2, &cert, PolyLimits::default())?,
            other => panic!("expected deg-2 homogenized inequality to be proved, got {other:?}"),
        }

        // Reciprocal-radical L1 inline expansion: a+b+c = 3 |- 1/sqrt(3*a+1) + 1/sqrt(3*b+1) + 1/sqrt(3*c+1) >= 3/2
        let p_recip = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b + c = 3")?,
            ],
            goal: parse_relation("1/sqrt(3*a + 1) + 1/sqrt(3*b + 1) + 1/sqrt(3*c + 1) >= 3/2")?,
        };
        let cert_recip =
            l1_apply::prove_recip_radical_sum_via_l1(&p_recip, 2, 6, 4, PolyLimits::default())
                .ok_or("expected reciprocal radical L1 proof")?;
        verify_proof(&p_recip, &cert_recip, PolyLimits::default())?;

        // `abc = 1` parametrization: `1/a + 1/b + 1/c >= 3`!
        let p_abc = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a*b*c = 1")?,
            ],
            goal: parse_relation("1/a + 1/b + 1/c >= 3")?,
        };
        match BaselineStrategy.solve(&p_abc, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p_abc, &cert, PolyLimits::default())?,
            other => panic!("expected abc=1 reciprocal sum to be proved, got {other:?}"),
        }

        // Even-power halving (`x^2 -> u >= 0`): `x^6 + y^6 + z^6 >= 3*x^2*y^2*z^2`!
        let p_even = Problem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![],
            goal: parse_relation("x^6 + y^6 + z^6 >= 3*x^2*y^2*z^2")?,
        };
        match BaselineStrategy.solve(&p_even, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p_even, &cert, PolyLimits::default())?,
            other => panic!("expected even-power deg-6 AM-GM to be proved, got {other:?}"),
        }

        // Cube-root PowerRootLift: `a > 0, b > 0, c > 0 |- a + b + c >= 3*(a*b*c)^(1/3)`!
        let p_cbrt = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("a + b + c >= 3*(a*b*c)^(1/3)")?,
        };
        match BaselineStrategy.solve(&p_cbrt, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p_cbrt, &cert, PolyLimits::default())?,
            other => panic!("expected 3-var cube-root AM-GM to be proved, got {other:?}"),
        }

        // Shapiro 4-var (`s1_rat_11`) and degree-7 cyclic (`s1_rat_08`) via pure-L0 Titu / Cauchy-Schwarz!
        let p_shapiro = Problem {
            variables: vec!["a".into(), "b".into(), "c".into(), "d".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("d > 0")?,
            ],
            goal: parse_relation("a/(b + c) + b/(c + d) + c/(d + a) + d/(a + b) >= 2")?,
        };
        match BaselineStrategy.solve(&p_shapiro, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p_shapiro, &cert, PolyLimits::default())?,
            other => panic!("expected Shapiro 4-var to be proved, got {other:?}"),
        }

        let p_deg7 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation(
                "a/(b^2 + c^2) + b/(c^2 + a^2) + c/(a^2 + b^2) >= 3*(a + b + c)/(2*(a^2 + b^2 + c^2))",
            )?,
        };
        match BaselineStrategy.solve(&p_deg7, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p_deg7, &cert, PolyLimits::default())?,
            other => panic!("expected deg-7 cyclic rational to be proved, got {other:?}"),
        }

        // Pure-L0 radical Cauchy-Schwarz: `a >= 0, b >= 0, c >= 0, a+b+c = 1 |- sqrt(a) + sqrt(b) + sqrt(c) <= sqrt(3)`!
        let p_rad_cs = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
                parse_relation("a + b + c = 1")?,
            ],
            goal: parse_relation("sqrt(a) + sqrt(b) + sqrt(c) <= sqrt(3)")?,
        };
        match BaselineStrategy.solve(&p_rad_cs, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p_rad_cs, &cert, PolyLimits::default())?,
            other => panic!("expected radical Cauchy-Schwarz to be proved, got {other:?}"),
        }

        // Pure-L0 Complement Titu: `a^2/(a^2+b*c) + b^2/(b^2+c*a) + c^2/(c^2+a*b) <= (a+b+c)^2/(2*(a*b+b*c+c*a))`!
        let p_comp = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation(
                "a^2/(a^2 + b*c) + b^2/(b^2 + c*a) + c^2/(c^2 + a*b) <= (a + b + c)^2/(2*(a*b + b*c + c*a))",
            )?,
        };
        match BaselineStrategy.solve(&p_comp, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p_comp, &cert, PolyLimits::default())?,
            other => panic!("expected complement Titu inequality to be proved, got {other:?}"),
        }

        // Irrational optimal constant discovery in `solve_bound`: `sqrt(a)+sqrt(b)+sqrt(c) <= sqrt(3)`!
        let p_irrat_bound = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
                parse_relation("a + b + c = 1")?,
            ],
            goal: parse_relation("sqrt(a) + sqrt(b) + sqrt(c) <= C")?,
        };
        let b_res = solve_bound(&p_irrat_bound, &BaselineStrategy, &ProverConfig::default());
        assert_eq!(b_res.evidence, verify::EvidenceLevel::Proved);
        assert_eq!(
            b_res.constant.as_ref().map(ToString::to_string).as_deref(),
            Some("sqrt(3)")
        );

        // Pure-L0 `CaseSplitCert` for `abs`: triangle inequality `abs(x + y) <= abs(x) + abs(y)`.
        let p_abs = Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: vec![],
            goal: parse_relation("abs(x + y) <= abs(x) + abs(y)")?,
        };
        match BaselineStrategy.solve(&p_abs, &ProverConfig::default()) {
            SolveOutcome::Proved(cert) => verify_proof(&p_abs, &cert, PolyLimits::default())?,
            other => panic!("expected abs triangle inequality to be proved, got {other:?}"),
        }
        Ok(())
    }
}
