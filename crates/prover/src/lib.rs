//! Untrusted baseline prover and Strategy trait (future AI hook).
//! Every `Proved` or `Disproved` result is independently verified by `verify`.

pub mod amgm;
pub mod bound_rel;
pub mod buffalo;
pub mod casesplit;
pub mod cauchy;
pub mod constraint_homog;
pub mod counterexample;
pub mod diagnostics;
pub mod holder;
pub mod l1_apply;
pub mod local_bound;
pub mod multistep;
pub mod pcf;
pub mod rad_env;
pub mod rad_lower;
pub mod sos;
pub mod sparse_sos;
pub mod step_env;
pub mod strategy;
pub mod subst;
pub mod tangent;
mod terms;

pub use bound_rel::{solve_bound, solve_relation};
pub use counterexample::find_counterexample;
pub use pcf::{DiscoveredPcf, PcfDiscoveryBudget, PcfSolveOutcome, discover_pcfs, solve_pcf};
pub use step_env::{StepAction, StepProblem, StepRequest, StepResponse, handle_step_request};
pub use strategy::{BoundOutcome, ProverConfig, RelationOutcome, SolveOutcome, Strategy};

pub mod engine;
mod exact;
pub use exact::SectionHistory;
pub mod gram;
pub mod lemma_bank;
pub mod partition;
pub mod planner;
pub mod reduction;
pub mod search;
pub mod session;
pub mod sign_search;
pub mod theory;
pub use search::{BaselineStrategy, MinimalLeafStrategy};

pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[cfg(test)]
mod tests {
    use super::*;
    use expr::PolyLimits;
    use expr::parse_relation;
    use verify::Problem;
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

    #[test]
    fn stage10_wave1_core_upgrades_pure_l0() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();

        // 1. Factor-multiset LCM clearing on shared cyclic denominators `(a+b)*(a+c)`.
        let p_lcm = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation(
                "a*(b + c)/((a + b)*(a + c)) + b*(c + a)/((b + c)*(b + a)) + c*(a + b)/((c + a)*(c + b)) <= 3/2",
            )?,
        };
        let cert_lcm = sos::prove_inequality_sos(&p_lcm, 1, 6, 4, lim)
            .ok_or("expected LCM-cleared SOS proof")?;
        verify_proof(&p_lcm, &cert_lcm, lim)?;

        // 2. Constant-radical center (`sqrt(2)`) + nonnegative numerator in `rad_env.rs`.
        let p_rad_k = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b + c = 3")?,
            ],
            goal: parse_relation("1/sqrt(1 + a) + 1/sqrt(1 + b) + 1/sqrt(1 + c) >= 3/sqrt(2)")?,
        };
        let cert_rad_k =
            rad_env::prove_via_rational_sqrt_envelope(&p_rad_k, &BaselineStrategy, &cfg, lim)
                .ok_or("expected constant-radical sqrt(2) rad_env proof")?;
        verify_proof(&p_rad_k, &cert_rad_k, lim)?;

        // 3. Expression-level homogenization under `a*b + b*c + c*a = 1` with factored denoms.
        let p_eq_hom = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a*b + b*c + c*a = 1")?,
            ],
            goal: parse_relation("a/(a^2 + 1) + b/(b^2 + 1) + c/(c^2 + 1) <= 3*(a + b + c)/4")?,
        };
        let cert_eq_hom =
            constraint_homog::prove_via_expr_eq_homog(&p_eq_hom, &BaselineStrategy, &cfg, lim)
                .ok_or("expected expr_eq_homog proof for ab+bc+ca = 1")?;
        verify_proof(&p_eq_hom, &cert_eq_hom, lim)?;

        // 4. Box-affine face reduction + upgraded `solve_bound` discovering `4/27` on `[0, 1]^3`.
        let p_box = Problem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![
                parse_relation("x >= 0")?,
                parse_relation("x <= 1")?,
                parse_relation("y >= 0")?,
                parse_relation("y <= 1")?,
                parse_relation("z >= 0")?,
                parse_relation("z <= 1")?,
            ],
            goal: parse_relation("x*(x - y)*(z - x) <= C")?,
        };
        let b_box = solve_bound(&p_box, &BaselineStrategy, &cfg);
        assert_eq!(b_box.evidence, verify::EvidenceLevel::Proved);
        assert_eq!(
            b_box.constant.as_ref().map(ToString::to_string).as_deref(),
            Some("4/27")
        );

        // 5. Pólya–Szegő with fractional constant `25/16` (constant denominator clearing).
        let p_ps = Problem {
            variables: vec!["a1".into(), "a2".into(), "b1".into(), "b2".into()],
            assumptions: vec![
                parse_relation("a1 >= 1")?,
                parse_relation("a1 <= 2")?,
                parse_relation("a2 >= 1")?,
                parse_relation("a2 <= 2")?,
                parse_relation("b1 >= 1")?,
                parse_relation("b1 <= 2")?,
                parse_relation("b2 >= 1")?,
                parse_relation("b2 <= 2")?,
            ],
            goal: parse_relation("(a1^2 + a2^2)*(b1^2 + b2^2) <= (25/16)*(a1*b1 + a2*b2)^2")?,
        };
        let cert_ps = bound_rel::prove_via_box_separable_l0(&p_ps, lim)
            .ok_or("expected Polya-Szego fractional-constant proof")?;
        verify_proof(&p_ps, &cert_ps, lim)?;

        // 6. Unconstrained real even-degree Schur (`r = 4`, degree 6).
        let p_schur4 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![],
            goal: parse_relation(
                "a^4*(a - b)*(a - c) + b^4*(b - a)*(b - c) + c^4*(c - a)*(c - b) >= 0",
            )?,
        };
        let cert_schur4 = bound_rel::prove_via_schur_even_l0(&p_schur4, lim)
            .ok_or("expected pure-L0 Schur r=4 proof")?;
        verify_proof(&p_schur4, &cert_schur4, lim)?;

        // 7. High even-power Motzkin (`x^8*y^4 + x^4*y^8 - 3*x^4*y^4*z^4 + z^12 >= 0`).
        let p_rez = Problem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![],
            goal: parse_relation("x^8*y^4 + x^4*y^8 - 3*x^4*y^4*z^4 + z^12 >= 0")?,
        };
        let cert_rez = subst::prove_via_even_power_subst(&p_rez, 2, 6, 4, lim)
            .ok_or("expected multi-halving even-power proof for Reznick pow2")?;
        verify_proof(&p_rez, &cert_rez, lim)?;

        Ok(())
    }
}
