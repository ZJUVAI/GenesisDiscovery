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

    #[test]
    fn stage11_wave2_u1_prod_one_symmetry_sos() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        // 3-var cyclic `abc = 1` degree-12 symmetry SOS (`ext_334`):
        let p_prod3 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a*b*c = 1")?,
            ],
            goal: parse_relation(
                "a^3*c/((b + c)*(c + a)) + b^3*a/((c + a)*(a + b)) + c^3*b/((a + b)*(b + c)) >= 3/4",
            )?,
        };
        let cert_prod3 = subst::prove_via_prod_one_param(&p_prod3, 2, 8, 4, lim)
            .ok_or("expected prod-one deg-12 symmetry SOS proof for 3-var abc = 1")?;
        verify_proof(&p_prod3, &cert_prod3, lim)?;

        // 3-var reciprocal `abc = 1` routed through `prove_via_prod_one_recip`:
        let p_rec = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a*b*c = 1")?,
            ],
            goal: parse_relation("1/(a^3*(b + c)) + 1/(b^3*(c + a)) + 1/(c^3*(a + b)) >= 3/2")?,
        };
        let cert_rec = subst::prove_via_prod_one_recip(&p_rec, 2, 8, 4, lim)
            .ok_or("expected prod-one recip proof for IMO 1995 P2")?;
        verify_proof(&p_rec, &cert_rec, lim)?;
        Ok(())
    }

    #[test]
    fn stage11_wave2_u2a_weighted_rad_holder() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        // IMO 2001 P2 via weighted (3/2, 3) radical Holder:
        let p_wh = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation(
                "a/sqrt(a^2 + 8*b*c) + b/sqrt(b^2 + 8*c*a) + c/sqrt(c^2 + 8*a*b) >= 1",
            )?,
        };
        let cert_wh = bound_rel::prove_via_weighted_radical_holder_l0(&p_wh, lim)
            .ok_or("expected weighted (3/2, 3) radical Holder proof")?;
        verify_proof(&p_wh, &cert_wh, lim)?;
        Ok(())
    }

    #[test]
    fn stage11_wave2_u2b_radical_squaring() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        // 1-atom unconstrained radical squaring with CaseSplit (`x + y + z` can be negative!):
        let p_sq1 = Problem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![],
            goal: parse_relation("x + y + z <= sqrt(3*(x^2 + y^2 + z^2))")?,
        };
        let cert_sq1 = rad_env::prove_via_radical_squaring(&p_sq1, lim)
            .ok_or("expected 1-atom unconstrained radical squaring proof")?;
        verify_proof(&p_sq1, &cert_sq1, lim)?;

        // 2-atom unconstrained double radical squaring:
        let p_sq2 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![],
            goal: parse_relation("sqrt(a^2 + b^2) + sqrt(b^2 + c^2) >= a + c")?,
        };
        let cert_sq2 = rad_env::prove_via_radical_squaring(&p_sq2, lim)
            .ok_or("expected 2-atom unconstrained radical squaring proof")?;
        verify_proof(&p_sq2, &cert_sq2, lim)?;

        // 3-atom unconstrained double radical squaring (triangle radical inequality):
        let p_sq3 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![],
            goal: parse_relation(
                "sqrt(a^2 + b^2 - a*b) + sqrt(b^2 + c^2 - b*c) >= sqrt(a^2 + c^2 + a*c)",
            )?,
        };
        let cert_sq3 = rad_env::prove_via_radical_squaring(&p_sq3, lim)
            .ok_or("expected 3-atom triangle radical squaring proof")?;
        verify_proof(&p_sq3, &cert_sq3, lim)?;
        Ok(())
    }

    #[test]
    fn stage11_wave2_u2c_ravi_triangle() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();
        // IMO 1983 P6 triangle inequality + radical triangle Cauchy-Schwarz under Ravi substitution:
        let p_ravi_poly = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b > c")?,
                parse_relation("b + c > a")?,
                parse_relation("c + a > b")?,
            ],
            goal: parse_relation("a^2*b*(a - b) + b^2*c*(b - c) + c^2*a*(c - a) >= 0")?,
        };
        let cert_ravi_poly =
            subst::prove_via_ravi_triangle_subst(&p_ravi_poly, &BaselineStrategy, &cfg, lim)
                .ok_or("expected Ravi triangle substitution proof (IMO 1983 P6)")?;
        verify_proof(&p_ravi_poly, &cert_ravi_poly, lim)?;

        let p_ravi_rad = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b > c")?,
                parse_relation("b + c > a")?,
                parse_relation("c + a > b")?,
            ],
            goal: parse_relation(
                "sqrt(a + b - c) + sqrt(b + c - a) + sqrt(c + a - b) <= sqrt(3*(a + b + c))",
            )?,
        };
        let cert_ravi_rad =
            subst::prove_via_ravi_triangle_subst(&p_ravi_rad, &BaselineStrategy, &cfg, lim)
                .ok_or("expected Ravi radical triangle proof")?;
        verify_proof(&p_ravi_rad, &cert_ravi_rad, lim)?;
        Ok(())
    }

    #[test]
    fn stage11_wave2_u2d_cuberoot_lift() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();
        let p_cbrt = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation("a + b + c >= 3*(a*b*c)^(1/3)")?,
        };
        let cert_cbrt = subst::prove_via_cuberoot_subst(&p_cbrt, &BaselineStrategy, &cfg, lim)
            .ok_or("expected cube-root variable lifting proof")?;
        verify_proof(&p_cbrt, &cert_cbrt, lim)?;
        Ok(())
    }

    #[test]
    fn stage11_wave2_u3a_artin_and_u3c_aczel() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let p_cl = Problem {
            variables: vec!["x".into(), "y".into(), "z".into(), "w".into()],
            assumptions: vec![],
            goal: parse_relation("x^2*y^2 + x^2*z^2 + y^2*z^2 + w^4 - 4*x*y*z*w >= 0")?,
        };
        let cert_cl = sos::prove_inequality_sos(&p_cl, 2, 8, 4, lim)
            .ok_or("expected Artin SOS proof for Choi-Lam quaternary")?;
        verify_proof(&p_cl, &cert_cl, lim)?;

        let p_acz = Problem {
            variables: vec![
                "a0".into(),
                "a1".into(),
                "a2".into(),
                "a3".into(),
                "b0".into(),
                "b1".into(),
                "b2".into(),
                "b3".into(),
            ],
            assumptions: vec![
                parse_relation("a0^2 >= a1^2 + a2^2 + a3^2")?,
                parse_relation("b0^2 >= b1^2 + b2^2 + b3^2")?,
                parse_relation("a0 >= 0")?,
                parse_relation("b0 >= 0")?,
            ],
            goal: parse_relation(
                "(a0^2 - (a1^2 + a2^2 + a3^2))*(b0^2 - (b1^2 + b2^2 + b3^2)) <= (a0*b0 - (a1*b1 + a2*b2 + a3*b3))^2",
            )?,
        };
        let cert_acz =
            bound_rel::prove_via_aczel_l0(&p_acz, lim).ok_or("expected pure-L0 Aczel proof")?;
        verify_proof(&p_acz, &cert_acz, lim)?;
        Ok(())
    }

    #[test]
    fn stage11_wave2_u3b_odd_orthant_split() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let p_har = Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: vec![],
            goal: parse_relation("4*x^4*y^6 + x^2 - x*y^2 + y^2 >= 0")?,
        };
        let cert_har = subst::prove_via_odd_orthant_split(&p_har, 2, 8, 4, lim)
            .ok_or("expected odd-orthant CaseSplit proof for Harrison Ex 4.4")?;
        verify_proof(&p_har, &cert_har, lim)?;
        Ok(())
    }

    #[test]
    fn stage11_wave2_u4_u5_equality_and_bound() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();

        // 4. Upgraded Algebraic Equality Prover (DivPosFactor + nested roots + ideal membership).
        let p_eq1 = Problem {
            variables: vec!["x".into(), "y".into(), "C".into()],
            assumptions: vec![
                parse_relation("x < y")?,
                parse_relation("(x^2 - C)^2 = x + 5/4")?,
                parse_relation("(y^2 - C)^2 = y + 5/4")?,
            ],
            goal: parse_relation("(y + x)*((y^2 - C) + (x^2 - C)) = 1")?,
        };
        match BaselineStrategy.solve(&p_eq1, &cfg) {
            SolveOutcome::Proved(c) => verify_proof(&p_eq1, &c, lim)?,
            other => {
                return Err(format!("expected USA 1985 P2 equality proof, got {other:?}").into());
            }
        }

        let p_eq2 = Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: vec![parse_relation("x + y = 13")?, parse_relation("x*y = 24")?],
            goal: parse_relation("sqrt(x^2 + y^2) = 11")?,
        };
        match BaselineStrategy.solve(&p_eq2, &cfg) {
            SolveOutcome::Proved(c) => verify_proof(&p_eq2, &c, lim)?,
            other => return Err(format!("expected radical equality proof, got {other:?}").into()),
        }

        let p_eq3 = Problem {
            variables: vec!["a".into()],
            assumptions: vec![parse_relation("a = 8")?],
            goal: parse_relation("(16*(a^2)^(1/3))^(1/3) = 4")?,
        };
        match BaselineStrategy.solve(&p_eq3, &cfg) {
            SolveOutcome::Proved(c) => verify_proof(&p_eq3, &c, lim)?,
            other => {
                return Err(
                    format!("expected nested cube-root equality proof, got {other:?}").into(),
                );
            }
        }

        // 5. Upgraded Suite 2 `solve_bound` with Nelder-Mead simplex polish (`4/27` on asymmetric edge `(2/3, 1/3, 0)`).
        let p_nm = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b + c = 1")?,
            ],
            goal: parse_relation("a^2*b + b^2*c + c^2*a + a*b*c <= C")?,
        };
        let b_nm = solve_bound(&p_nm, &BaselineStrategy, &cfg);
        assert_eq!(b_nm.evidence, verify::EvidenceLevel::Proved);
        assert_eq!(
            b_nm.constant.as_ref().map(ToString::to_string).as_deref(),
            Some("4/27")
        );

        // 5b. High-denominator rational (`256/3125`) + quadratic irrational (`(9-3*sqrt(3))/2`) bounds:
        let p_b381 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
                parse_relation("a*b + b*c + c*a = 1")?,
            ],
            goal: parse_relation("1/(1 + a) + 1/(1 + b) + 1/(1 + c) >= C")?,
        };
        let b_381 = solve_bound(&p_b381, &BaselineStrategy, &cfg);
        assert_eq!(b_381.evidence, verify::EvidenceLevel::Proved);

        // 5c. Orthant domain positivity (`a^2+b*c > 0` from `ab+bc+ca > 0`), deg-2 odd-parity
        // squaring homogenization (`1/(a+b)+... >= 5/2`, `a+b+c-abc <= 8*sqrt(3)/9`), and
        // zero-denominator weighted `sqrt(p_i/q_i)` Holder (`567_pdf_P115`):
        let p_ext3497 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
                parse_relation("a*b + b*c + c*a = 1")?,
            ],
            goal: parse_relation("1/(a + b) + 1/(b + c) + 1/(c + a) >= 5/2")?,
        };
        let c_3497 =
            constraint_homog::prove_via_rat_eq_homog(&p_ext3497, &BaselineStrategy, &cfg, lim)
                .ok_or("expected deg-2 odd-parity square homog proof for 1/(a+b)+... >= 5/2")?;
        verify_proof(&p_ext3497, &c_3497, lim)?;

        let p_567_p30 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
                parse_relation("a^2 + b^2 + c^2 = 1")?,
            ],
            goal: parse_relation("a + b + c - a*b*c <= 8*sqrt(3)/9")?,
        };
        let c_p30 =
            constraint_homog::prove_via_rat_eq_homog(&p_567_p30, &BaselineStrategy, &cfg, lim)
                .ok_or(
                    "expected deg-2 mixed-odd square homog proof for a+b+c-abc <= 8*sqrt(3)/9",
                )?;
        verify_proof(&p_567_p30, &c_p30, lim)?;

        let p_567_p115 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into(), "d".into()],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
                parse_relation("d >= 0")?,
                parse_relation("a + b + c > 0")?,
                parse_relation("b + c + d > 0")?,
                parse_relation("c + d + a > 0")?,
                parse_relation("d + a + b > 0")?,
            ],
            goal: parse_relation(
                "sqrt(a/(b + 2*c + d)) + sqrt(b/(c + 2*d + a)) + sqrt(c/(d + 2*a + b)) + sqrt(d/(a + 2*b + c)) >= sqrt(2)",
            )?,
        };
        let c_p115 = bound_rel::prove_via_weighted_radical_holder_l0(&p_567_p115, lim)
            .ok_or("expected zero-denom weighted sqrt(p/q) Holder proof for 567_pdf_P115")?;
        verify_proof(&p_567_p115, &c_p115, lim)?;
        Ok(())
    }

    #[test]
    fn stage11_wave2_u6_young_odd_shifted_strictbox() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();

        // 1. Power Mean (`p=5, q=4`) via pure-L0 Young identity:
        let p_pm = Problem {
            variables: vec!["x1".into(), "x2".into(), "x3".into(), "x4".into()],
            assumptions: vec![
                parse_relation("x1 >= 0")?,
                parse_relation("x2 >= 0")?,
                parse_relation("x3 >= 0")?,
                parse_relation("x4 >= 0")?,
            ],
            goal: parse_relation(
                "((x1^5 + x2^5 + x3^5 + x4^5)/4)^4 >= ((x1^4 + x2^4 + x3^4 + x4^4)/4)^5",
            )?,
        };
        let c_pm = bound_rel::prove_via_young_power_popoviciu_stengle_l0(&p_pm, lim)
            .ok_or("expected Power Mean Young L0 proof")?;
        verify_proof(&p_pm, &c_pm, lim)?;

        // 2. Popoviciu hyperbolic (`p=3`, `k=2`):
        let p_pop = Problem {
            variables: vec![
                "a".into(),
                "b".into(),
                "c".into(),
                "d".into(),
                "e".into(),
                "f".into(),
            ],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
                parse_relation("d >= 0")?,
                parse_relation("e >= 0")?,
                parse_relation("f >= 0")?,
                parse_relation("a^3 - b^3 - c^3 >= 0")?,
                parse_relation("d^3 - e^3 - f^3 >= 0")?,
            ],
            goal: parse_relation(
                "(a^3 - b^3 - c^3)*(d^3 - e^3 - f^3)^2 <= (a*d^2 - b*e^2 - c*f^2)^3",
            )?,
        };
        let c_pop = bound_rel::prove_via_young_power_popoviciu_stengle_l0(&p_pop, lim)
            .ok_or("expected Popoviciu hyperbolic L0 proof")?;
        verify_proof(&p_pop, &c_pop, lim)?;

        // 3. Stengle (`deg=10`, `k=2`):
        let p_stengle = Problem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![],
            goal: parse_relation("x^5*z^5 + (y^2*z^3 - x^5 - x*z^4)^2 >= 0")?,
        };
        let c_stengle = bound_rel::prove_via_young_power_popoviciu_stengle_l0(&p_stengle, lim)
            .ok_or("expected Stengle CaseSplit+Young L0 proof")?;
        verify_proof(&p_stengle, &c_stengle, lim)?;

        // 4. Odd-power Choi-Lam (`g=3`):
        let p_cl3 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into(), "d".into()],
            assumptions: vec![],
            goal: parse_relation("a^6*b^6 + b^6*c^6 + c^6*a^6 + d^12 - 4*a^3*b^3*c^3*d^3 >= 0")?,
        };
        let c_cl3 = subst::prove_via_even_power_subst(
            &p_cl3,
            cfg.max_multiplier_degree,
            cfg.max_sos_degree,
            cfg.max_sos_vars,
            lim,
        )
        .ok_or("expected odd-power Choi-Lam L0 proof")?;
        verify_proof(&p_cl3, &c_cl3, lim)?;

        // 5. Shifted lower bound (`a > 1, b > 1, c > 1`):
        let p_shift = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 1")?,
                parse_relation("b > 1")?,
                parse_relation("c > 1")?,
            ],
            goal: parse_relation("a^2 + b^2 + c^2 + 3 > 2*(a + b + c)")?,
        };
        let c_shift = subst::prove_via_shifted_lower_bound(&p_shift, lim)
            .ok_or("expected shifted lower-bound L0 proof")?;
        verify_proof(&p_shift, &c_shift, lim)?;

        // 6. Strict open-box affine reduction (`0 < x,y,z < 1`):
        let p_box = Problem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![
                parse_relation("x > 0")?,
                parse_relation("x < 1")?,
                parse_relation("y > 0")?,
                parse_relation("y < 1")?,
                parse_relation("z > 0")?,
                parse_relation("z < 1")?,
            ],
            goal: parse_relation("x*y + y*z + z*x - 2*x*y*z < 1")?,
        };
        let c_box = bound_rel::prove_via_box_affine_reduction(&p_box, &cfg, lim)
            .ok_or("expected strict open-box affine reduction L0 proof")?;
        verify_proof(&p_box, &c_box, lim)?;

        // 7. Generalized `abc = 8`:
        let p_abc8 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a*b*c = 8")?,
            ],
            goal: parse_relation("1/(2 + a + b) + 1/(2 + b + c) + 1/(2 + c + a) <= 1/2")?,
        };
        let c_abc8 = subst::prove_via_prod_one_param(
            &p_abc8,
            cfg.max_multiplier_degree,
            cfg.max_sos_degree,
            cfg.max_sos_vars,
            lim,
        )
        .ok_or("expected generalized abc=8 parameterization L0 proof")?;
        verify_proof(&p_abc8, &c_abc8, lim)?;

        // 8. Non-strict `ab+bc+ca=1` with `567_neq_P22` (`P_high > 0` preserved + pair-equal rays):
        let p_p22 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a >= 0")?,
                parse_relation("b >= 0")?,
                parse_relation("c >= 0")?,
                parse_relation("a*b + b*c + c*a = 1")?,
            ],
            goal: parse_relation("1/(a + b) + 1/(b + c) + 1/(c + a) - 1/(a + b + c) >= 2")?,
        };
        let c_p22 = constraint_homog::prove_via_rat_eq_homog(&p_p22, &BaselineStrategy, &cfg, lim)
            .ok_or("expected 567_neq_P22 proof")?;
        verify_proof(&p_p22, &c_p22, lim)?;

        // 9. Compact weighted radical-fraction Holder (`oly_v4_rad_frac_k3/4/19`):
        for k in [3, 4, 19] {
            let p_radk = Problem {
                variables: vec!["a".into(), "b".into(), "c".into()],
                assumptions: vec![
                    parse_relation("a > 0")?,
                    parse_relation("b > 0")?,
                    parse_relation("c > 0")?,
                ],
                goal: parse_relation(&format!(
                    "a/sqrt(b^2 + {k}*c^2) + b/sqrt(c^2 + {k}*a^2) + c/sqrt(a^2 + {k}*b^2) >= 3/sqrt({})",
                    k + 1
                ))?,
            };
            let c_radk = bound_rel::prove_via_weighted_radical_holder_l0(&p_radk, lim)
                .ok_or("expected compact weighted radical-fraction Holder proof")?;
            verify_proof(&p_radk, &c_radk, lim)?;
        }

        // 10. Pure-L0 Maclaurin (`n=4, k=3` and `n=5, k=4`):
        let p_mac43 = Problem {
            variables: vec!["x1".into(), "x2".into(), "x3".into(), "x4".into()],
            assumptions: vec![
                parse_relation("x1 >= 0")?,
                parse_relation("x2 >= 0")?,
                parse_relation("x3 >= 0")?,
                parse_relation("x4 >= 0")?,
            ],
            goal: parse_relation(
                "((x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x2*x3*x4)/4)^4 >= (x1*x2*x3*x4)^3",
            )?,
        };
        let c_mac43 = bound_rel::prove_via_young_power_popoviciu_stengle_l0(&p_mac43, lim)
            .ok_or("expected pure-L0 Maclaurin (n=4, k=3) proof")?;
        verify_proof(&p_mac43, &c_mac43, lim)?;

        let p_mac54 = Problem {
            variables: vec![
                "x1".into(),
                "x2".into(),
                "x3".into(),
                "x4".into(),
                "x5".into(),
            ],
            assumptions: vec![
                parse_relation("x1 >= 0")?,
                parse_relation("x2 >= 0")?,
                parse_relation("x3 >= 0")?,
                parse_relation("x4 >= 0")?,
                parse_relation("x5 >= 0")?,
            ],
            goal: parse_relation(
                "((x1*x2*x3*x4 + x1*x2*x3*x5 + x1*x2*x4*x5 + x1*x3*x4*x5 + x2*x3*x4*x5)/5)^5 >= (x1*x2*x3*x4*x5)^4",
            )?,
        };
        let c_mac54 = bound_rel::prove_via_young_power_popoviciu_stengle_l0(&p_mac54, lim)
            .ok_or("expected pure-L0 Maclaurin (n=5, k=4) proof")?;
        verify_proof(&p_mac54, &c_mac54, lim)?;
        Ok(())
    }

    #[test]
    fn stage12_wave3_u1_irrational_gcd_facial_and_unconstrained_sos()
    -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();

        // 1a. Exact `Q[t]` GCD irrational-root facial reduction (`t^2 - 4*t + 1 = 0` on `z = 0`):
        let p_454 = Problem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![
                parse_relation("x > 0")?,
                parse_relation("y > 0")?,
                parse_relation("z > 0")?,
            ],
            goal: parse_relation(
                "x^4*(y + z) + y^4*(z + x) + z^4*(x + y) <= (1/12)*(x + y + z)^5",
            )?,
        };
        let c_454 = sos::prove_inequality_sos(&p_454, 2, 6, 4, lim)
            .ok_or("expected Q[t] GCD irrational-root facial SOS proof for ineqmath_train_454")?;
        verify_proof(&p_454, &c_454, lim)?;

        // 1b. Unconstrained 3-var inhomogeneous deg-8 SOS:
        let p_u3 = Problem {
            variables: vec!["x".into(), "y".into(), "z".into()],
            assumptions: vec![],
            goal: parse_relation("x^8 + y^8 + z^8 - 2*x^4*y^2 + y^4 + 1 >= 0")?,
        };
        let c_u3 = sos::prove_inequality_sos(&p_u3, 0, 6, 4, lim)
            .ok_or("expected unconstrained 3-var deg-8 SOS proof")?;
        verify_proof(&p_u3, &c_u3, lim)?;

        // 1c. Unconstrained 4-var homogeneous deg-8 SOS:
        let p_u4 = Problem {
            variables: vec!["x".into(), "y".into(), "z".into(), "w".into()],
            assumptions: vec![],
            goal: parse_relation(
                "(x^2 + y^2 + z^2 + w^2)^4 - 4*(x^4*y^4 + y^4*z^4 + z^4*w^4 + w^4*x^4) >= 0",
            )?,
        };
        let c_u4 = sos::prove_inequality_sos(&p_u4, 0, 6, 4, lim)
            .ok_or("expected unconstrained 4-var homogeneous deg-8 SOS proof")?;
        verify_proof(&p_u4, &c_u4, lim)?;
        let _ = cfg;
        Ok(())
    }

    #[test]
    fn stage12_wave3_u2_farkas_rad_squaring_sqrt_lift_cyclic_env()
    -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();

        // 2a. Linear Farkas cone positivity (`0 <= p, p + 1 <= q |- q + 1 > 0` and `a + b < 6 |- 6 - a - b > 0`):
        let p_farkas1 = Problem {
            variables: vec!["p".into(), "q".into()],
            assumptions: vec![parse_relation("0 <= p")?, parse_relation("p + 1 <= q")?],
            goal: parse_relation("q + 1 > 0")?,
        };
        let c_f1 = sos::prove_inequality_sos(&p_farkas1, 1, 4, 4, lim)
            .ok_or("expected Linear Farkas cone proof for q + 1 > 0")?;
        verify_proof(&p_farkas1, &c_f1, lim)?;

        let p_farkas2 = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("a + b < 6")?,
            ],
            goal: parse_relation("6 - a - b > 0")?,
        };
        let c_f2 = sos::prove_inequality_sos(&p_farkas2, 1, 4, 4, lim)
            .ok_or("expected Linear Farkas cone proof for 6 - a - b > 0")?;
        verify_proof(&p_farkas2, &c_f2, lim)?;

        // 2b. Constant-radical conjugate squaring (`ineqmath_dev_29` with nested `sqrt(2)`):
        let p_dev29 = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![],
            goal: parse_relation(
                "sqrt(a^2 + b^2 + sqrt(2)*a + sqrt(2)*b + 1) + sqrt(a^2 + b^2 - sqrt(2)*a - sqrt(2)*b + 1) >= 2",
            )?,
        };
        let c_dev29 = rad_env::prove_via_radical_squaring(&p_dev29, lim)
            .ok_or("expected constant-radical conjugate squaring proof for ineqmath_dev_29")?;
        verify_proof(&p_dev29, &c_dev29, lim)?;

        // 2c. Rational-radicand 2-sqrt squaring (`sqrt(a/b) + sqrt(b/a) >= 2`):
        let p_rat2 = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![parse_relation("a > 0")?, parse_relation("b > 0")?],
            goal: parse_relation("sqrt(a/b) + sqrt(b/a) >= 2")?,
        };
        let c_rat2 = rad_env::prove_via_radical_squaring(&p_rat2, lim)
            .ok_or("expected rational-radicand 2-sqrt squaring proof")?;
        verify_proof(&p_rat2, &c_rat2, lim)?;

        // 2d. Ravi + square-root variable lifting (`chen_neq_P17`):
        let p_p17 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b > c")?,
                parse_relation("b + c > a")?,
                parse_relation("c + a > b")?,
            ],
            goal: parse_relation(
                "sqrt(a + b - c) + sqrt(b + c - a) + sqrt(c + a - b) <= sqrt(a) + sqrt(b) + sqrt(c)",
            )?,
        };
        let c_p17 = subst::prove_via_ravi_triangle_subst(&p_p17, &BaselineStrategy, &cfg, lim)
            .ok_or("expected Ravi + sqrt-var lifting proof for chen_neq_P17")?;
        verify_proof(&p_p17, &c_p17, lim)?;

        // 2e. Cyclic per-term radical envelope (`chen_neq_P23`):
        let p_p23 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation(
                "a/sqrt(a^2 + 8*b*c) + b/sqrt(b^2 + 8*c*a) + c/sqrt(c^2 + 8*a*b) <= 2",
            )?,
        };
        let c_p23 = rad_env::prove_via_cyclic_radical_term_envelope(&p_p23, lim)
            .ok_or("expected cyclic per-term radical envelope proof for chen_neq_P23")?;
        verify_proof(&p_p23, &c_p23, lim)?;
        Ok(())
    }

    #[test]
    fn stage12_wave3_u3_geom_mean_ratio_and_cuberoot_k3() -> Result<(), Box<dyn std::error::Error>>
    {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();

        // 3a. Geometric-mean cyclic ratio parametrization (`ineqmath_train_268` with `(a*b*c)^(1/3)`):
        let p_gm = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
            ],
            goal: parse_relation(
                "1/(a*(1 + b)) + 1/(b*(1 + c)) + 1/(c*(1 + a)) >= 3/((a*b*c)^(1/3)*(1 + (a*b*c)^(1/3)))",
            )?,
        };
        let c_gm = subst::prove_via_geom_mean_ratio_param(&p_gm, &BaselineStrategy, &cfg, lim)
            .ok_or("expected geometric-mean ratio parametrization proof for ineqmath_train_268")?;
        verify_proof(&p_gm, &c_gm, lim)?;

        // 3b. Single cube-root `NonNegSquareDiff` (`k = 3`):
        let p_cb = Problem {
            variables: vec!["x".into(), "y".into()],
            assumptions: vec![parse_relation("x >= 0")?, parse_relation("y >= 0")?],
            goal: parse_relation("(4*(x^3 + y^3))^(1/3) >= x + y")?,
        };
        let c_cb = rad_env::prove_via_radical_squaring(&p_cb, lim)
            .ok_or("expected single cube-root NonNegSquareDiff (k=3) proof")?;
        verify_proof(&p_cb, &c_cb, lim)?;
        Ok(())
    }

    #[test]
    fn stage12_wave3_u4_prod_one_arity6_and_term_homog() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();

        // 4a. Product-one arity `n = 5` and `prod(v_i) >= 1` scaling:
        let p_p5 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into(), "d".into(), "e".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("d > 0")?,
                parse_relation("e > 0")?,
                parse_relation("a*b*c*d*e = 1")?,
            ],
            goal: parse_relation(
                "1/(1 + a + a*b + a*b*c + a*b*c*d) + 1/(1 + b + b*c + b*c*d + b*c*d*e) + 1/(1 + c + c*d + c*d*e + c*d*e*a) + 1/(1 + d + d*e + d*e*a + d*e*a*b) + 1/(1 + e + e*a + e*a*b + e*a*b*c) >= 1",
            )?,
        };
        let c_p5 = subst::prove_via_prod_one_param(&p_p5, 2, 6, 4, lim)
            .ok_or("expected 5-var product-one parametrization proof")?;
        verify_proof(&p_p5, &c_p5, lim)?;

        let p_ge1 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a*b*c >= 1")?,
            ],
            goal: parse_relation("a + b + c >= 3")?,
        };
        let c_ge1 = subst::prove_via_prod_one_param(&p_ge1, 2, 6, 4, lim)
            .ok_or("expected prod(v_i) >= 1 scaling parametrization proof")?;
        verify_proof(&p_ge1, &c_ge1, lim)?;

        // 4b. Rational term-level constraint homogenization preserving triangle assumptions (`567_pdf_P79`):
        let p_p79 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into()],
            assumptions: vec![
                parse_relation("a > 0")?,
                parse_relation("b > 0")?,
                parse_relation("c > 0")?,
                parse_relation("a + b > c")?,
                parse_relation("b + c > a")?,
                parse_relation("c + a > b")?,
                parse_relation("a^2 + b^2 + c^2 = 3")?,
            ],
            goal: parse_relation("b*c/(1 + a^2) + c*a/(1 + b^2) + a*b/(1 + c^2) >= 3/2")?,
        };
        let c_p79 = constraint_homog::prove_via_expr_eq_homog(&p_p79, &BaselineStrategy, &cfg, lim)
            .ok_or("expected term-level constraint homogenization proof for 567_pdf_P79")?;
        verify_proof(&p_p79, &c_p79, lim)?;
        Ok(())
    }

    #[test]
    fn stage12_wave3_u5_u6_equality_deg36_and_strict_bound()
    -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();

        // 5a. Algebraic equality with variable-subset elimination (`minif2f_mathd_algebra_421`):
        let p_421 = Problem {
            variables: vec!["a".into(), "b".into(), "c".into(), "d".into()],
            assumptions: vec![
                parse_relation("b = a^2 + 4*a + 6")?,
                parse_relation("b = 1/2*a^2 + a + 6")?,
                parse_relation("d = c^2 + 4*c + 6")?,
                parse_relation("d = 1/2*c^2 + c + 6")?,
                parse_relation("a < c")?,
            ],
            goal: parse_relation("c - a = 6")?,
        };
        match BaselineStrategy.solve(&p_421, &cfg) {
            SolveOutcome::Proved(c) => verify_proof(&p_421, &c, lim)?,
            other => {
                return Err(
                    format!("expected minif2f_mathd_algebra_421 proof, got {other:?}").into(),
                );
            }
        }

        // 5b. Rational cubic factor cancellation (`a^2 * b^3 = 32/27, a = (27/4)*b^3 |- a + b = 8/3`):
        let p_362 = Problem {
            variables: vec!["a".into(), "b".into()],
            assumptions: vec![
                parse_relation("a^2 * b^3 = 32/27")?,
                parse_relation("4 * a = 27 * b^3")?,
            ],
            goal: parse_relation("a + b = 8/3")?,
        };
        match BaselineStrategy.solve(&p_362, &cfg) {
            SolveOutcome::Proved(c) => verify_proof(&p_362, &c, lim)?,
            other => {
                return Err(
                    format!("expected rational cubic cancellation proof, got {other:?}").into(),
                );
            }
        }

        // 5c. Prime-base exponential equality (`p = 2^m, q = 3^n, m = 2, n = 3 |- p^(2*n)*q^m = 12^(m*n)`):
        let p_exp = Problem {
            variables: vec!["p".into(), "q".into(), "m".into(), "n".into()],
            assumptions: vec![
                parse_relation("p = 2^m")?,
                parse_relation("q = 3^n")?,
                parse_relation("m = 2")?,
                parse_relation("n = 3")?,
            ],
            goal: parse_relation("p^(2*n) * q^m = 12^(m*n)")?,
        };
        match BaselineStrategy.solve(&p_exp, &cfg) {
            SolveOutcome::Proved(c) => verify_proof(&p_exp, &c, lim)?,
            other => {
                return Err(format!("expected prime-base exponential proof, got {other:?}").into());
            }
        }

        // 5c. Univariate Euclidean reduction up to deg 36 (`deg 18`):
        let p_deg18 = Problem {
            variables: vec!["u".into()],
            assumptions: vec![parse_relation("u^2 - 3*u + 1 = 0")?],
            goal: parse_relation("u^18 - 5778*u^9 + 1 = 0")?,
        };
        match BaselineStrategy.solve(&p_deg18, &cfg) {
            SolveOutcome::Proved(c) => verify_proof(&p_deg18, &c, lim)?,
            other => return Err(format!("expected deg-18 equality proof, got {other:?}").into()),
        }

        // 6. Strict deg-12 relation (`x^12 - x^9 + x^4 - x + 1 > 0`):
        let p_strict12 = Problem {
            variables: vec!["x".into()],
            assumptions: vec![],
            goal: parse_relation("x^12 - x^9 + x^4 - x + 1 > 0")?,
        };
        let rel = solve_relation(&p_strict12, &BaselineStrategy, &cfg);
        assert_eq!(rel.evidence, verify::EvidenceLevel::Proved);
        assert_eq!(rel.relation.as_deref(), Some(">"));
        Ok(())
    }

    #[test]
    fn test_wave3d_upgrades() -> Result<(), Box<dyn std::error::Error>> {
        let lim = PolyLimits::default();
        let cfg = ProverConfig::default();

        let cases: &[(&str, &[&str], &[&str], &str)] = &[
            (
                "even_power_sum_bound",
                &["a", "b", "c"],
                &["a^4 + b^4 + c^4 = 1"],
                "a^5 + b^5 + c^5 <= 1",
            ),
            (
                "4factor_holder",
                &["a", "b", "c", "d"],
                &["a > 0", "b > 0", "c > 0", "d > 0"],
                "(a^6 - a^2 + 4)*(b^6 - b^2 + 4)*(c^6 - c^2 + 4)*(d^6 - d^2 + 4) >= (a + b + c + d)^4",
            ),
            (
                "even_square_elim",
                &["a", "b", "c"],
                &["a^2 + b*c = 1"],
                "1/(a^2 + 1) + 1/(b^2 + 1) + 1/(c^2 + 1) <= 5/2",
            ),
            (
                "separable_tangent_cden_div_dall",
                &["a", "b", "c"],
                &[
                    "a > 1",
                    "b > 1",
                    "c > 1",
                    "1/(a^2 - 1) + 1/(b^2 - 1) + 1/(c^2 - 1) = 1",
                ],
                "1/(a + 1) + 1/(b + 1) + 1/(c + 1) <= 1",
            ),
            (
                "factor_product_eq_homog",
                &["a", "b", "c"],
                &["a > 0", "b > 0", "c > 0", "a*b + b*c + c*a = 3"],
                "(a^3 - a + 5)*(b^5 - b^3 + 5)*(c^7 - c^5 + 5) >= 125",
            ),
            (
                "2v2_sqrt_sum_diff",
                &["x", "y"],
                &["x >= 0", "y >= 0"],
                "sqrt(x^3 + y) + sqrt(y^3 + x) >= (1)*(sqrt(x^3 + x) + sqrt(y^3 + y))",
            ),
            (
                "sqrt_sum_cauchy_div_const",
                &["a", "b", "c"],
                &["a > 0", "b > 0", "c > 0"],
                "sqrt(a*(b + 1)) + sqrt(b*(c + 1)) + sqrt(c*(a + 1)) <= 3*sqrt((a + 1)*(b + 1)*(c + 1))/2",
            ),
            (
                "sqrt_var_subst_denom_eq",
                &["a", "b", "c"],
                &["a > 0", "b > 0", "c > 0", "1/a + 1/b + 1/c = 3"],
                "sqrt(a) + sqrt(b) + sqrt(c) >= 3",
            ),
            (
                "linear_param_cauchy",
                &["a", "b", "x"],
                &["x^4 + a*x^3 + 2*x^2 + b*x + 1 = 0"],
                "a^2 + b^2 >= 8",
            ),
            (
                "assumption_sqrt_lift_567_p454",
                &["a", "b", "c", "d"],
                &["a*d - b*c = sqrt(3)"],
                "a^2 + b^2 + c^2 + d^2 + a*c + b*d >= 3",
            ),
            (
                "assumption_sqrt_lift_imo_1962",
                &["x"],
                &[
                    "0 <= 3 - x",
                    "0 <= x + 1",
                    "(2 * sqrt(3 - x) * sqrt(x + 1))^2 < (4 - 1/4)^2",
                ],
                "4 * (x + 1) * (3 - x) < 225 / 16",
            ),
        ];

        for &(name, vars, assumps, goal_s) in cases {
            let mut parsed_assumps = Vec::with_capacity(assumps.len());
            for a in assumps {
                parsed_assumps.push(parse_relation(a)?);
            }
            let prob = Problem {
                variables: vars.iter().map(|v| (*v).to_string()).collect(),
                assumptions: parsed_assumps,
                goal: parse_relation(goal_s)?,
            };
            match BaselineStrategy.solve(&prob, &cfg) {
                SolveOutcome::Proved(c) => verify_proof(&prob, &c, lim)?,
                other => {
                    return Err(format!("expected wave3d proof for {name}, got {other:?}").into());
                }
            }
        }
        Ok(())
    }
}
