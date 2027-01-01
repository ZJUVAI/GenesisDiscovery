//! Built-in arithmetic theories. The default policy uses declaration order.
//! Custom policies can register individual groups through the same interface.
use super::*;
use crate::engine::Theory;
use verify::logic::Goal;

/// An ordered group of certificate producers. The group cannot accept proofs.
pub struct ArithmeticTheory {
    pub name: &'static str,
    tactics: &'static [Tactic],
}

impl ArithmeticTheory {
    pub fn names(&self) -> impl Iterator<Item = &'static str> {
        self.tactics.iter().map(|t| t.name)
    }
}

impl Theory for ArithmeticTheory {
    fn propose(&self, goal: &Goal, actions: &mut Vec<Action>) {
        if matches!(
            goal.target,
            expr::logic::Formula::Atom(_) | expr::logic::Formula::False
        ) {
            actions.extend(self.names().map(Action::Named));
        }
    }
}

pub static THEORIES: &[ArithmeticTheory] = &[
    ArithmeticTheory {
        name: "quadratic",
        tactics: &[tactic!(crate::exact::quadratic, direct)],
    },
    ArithmeticTheory {
        name: "tangents",
        tactics: &[
            tactic!(tangent::prove_via_tangent_line, direct),
            tactic!(tangent::prove_via_cyclic_telescoping, direct),
            tactic!(tangent::prove_via_constrained_pairwise_tangent, direct),
            tactic!(tangent::prove_via_abcd_pairwise_collapse, direct),
        ],
    },
    ArithmeticTheory {
        name: "root_means",
        tactics: &[
            tactic!(l1_apply::prove_radical_sum_via_l1, degree),
            tactic!(l1_apply::prove_recip_radical_sum_via_l1, degree),
            tactic!(l1_apply::prove_kth_root_sum_via_l1, degree),
            tactic!(l1_apply::prove_cuberoot_sum_via_power_mean, degree),
        ],
    },
    ArithmeticTheory {
        name: "factorization",
        tactics: &[
            tactic!(crate::bound_rel::prove_via_radon_titu_l0, direct),
            tactic!(crate::bound_rel::prove_via_holder_power_l0, direct),
            tactic!(crate::bound_rel::prove_via_minkowski_cauchy_l0, direct),
            tactic!(crate::bound_rel::prove_via_box_separable_l0, direct),
            tactic!(crate::bound_rel::prove_via_schur_even_l0, direct),
            tactic!(amgm::prove_via_factor_amgm, direct),
            tactic!(cauchy::prove_via_cyclic_recip_pair, direct),
            tactic!(amgm::prove_via_univar_factor_bound, recursive),
            tactic!(subst::prove_via_even_power_subst, degree),
        ],
    },
    ArithmeticTheory {
        name: "cauchy",
        tactics: &[
            tactic!(cauchy::prove_via_titu_cauchy, degree),
            tactic!(cauchy::prove_via_complement_titu, degree),
            tactic!(cauchy::prove_via_reverse_am_gm, degree),
            tactic!(cauchy::prove_via_denom_pow_amgm, degree),
            tactic!(cauchy::prove_radical_sum_via_cauchy, degree),
        ],
    },
    ArithmeticTheory {
        name: "holder",
        tactics: &[
            tactic!(holder::prove_recip_radical_via_holder, recursive),
            tactic!(holder::prove_recip_cuberoot_via_holder, recursive),
            tactic!(holder::prove_recip_radical_upper_via_cauchy, recursive),
            tactic!(holder::prove_via_square_lift, recursive),
            tactic!(holder::prove_via_sixth_power_lift, recursive),
        ],
    },
    ArithmeticTheory {
        name: "radical_bounds",
        tactics: &[
            tactic!(rad_lower::prove_sqrt_sum_via_linear_lower, recursive),
            tactic!(rad_lower::prove_via_assump_sqrt_amgm, recursive),
            tactic!(rad_lower::prove_mixed_denom_sqrt_cauchy, recursive),
            tactic!(rad_lower::prove_radical_sum_via_amgm, recursive),
            tactic!(rad_lower::prove_via_e2_sqrt_factor, recursive),
            tactic!(rad_lower::prove_via_sqrt3_e2_bound, direct),
            tactic!(rad_lower::prove_sqrt_ratio_strict_amgm, direct),
            tactic!(rad_lower::prove_carleman_mixed_root, direct),
            tactic!(rad_lower::prove_cbrt_avg_upper_bound, direct),
            tactic!(rad_lower::prove_strict_2var_sqrt_amgm, direct),
            tactic!(rad_lower::prove_holder_e2_ge_3_sqrt, direct),
        ],
    },
    ArithmeticTheory {
        name: "quadratic_cases",
        tactics: &[
            tactic!(casesplit::prove_sphere_cubic_bound, direct),
            tactic!(casesplit::prove_s3_cubic_sqrt3_bound, direct),
            tactic!(casesplit::prove_real_s3_quad_sqrt3, direct),
            tactic!(casesplit::prove_quad_shift_casesplit, direct),
        ],
    },
    ArithmeticTheory {
        name: "reciprocal_bounds",
        tactics: &[
            tactic!(cauchy::prove_denom_quad_lower_cauchy, direct),
            tactic!(amgm::prove_s_p_ge_e2_recip_bound, direct),
            tactic!(amgm::prove_e2_weighted_recip_amgm, direct),
            tactic!(cauchy::prove_recip_sum_ge_1_cauchy, direct),
            tactic!(cauchy::prove_shifted_weighted_nesbitt, direct),
            tactic!(cauchy::prove_4var_cyclic_cubic_denom, direct),
        ],
    },
    ArithmeticTheory {
        name: "normalized_radicals",
        tactics: &[
            tactic!(rad_lower::prove_unit_sum_xy_sqrt_third, direct),
            tactic!(rad_lower::prove_sqrt_sum_xy_lower, direct),
            tactic!(rad_lower::prove_sqrt_pair_sum_ge, direct),
            tactic!(rad_lower::prove_sqrt_ratio_cube_lower, direct),
            tactic!(rad_lower::prove_unit_sum_sqrt3_abc, direct),
        ],
    },
    ArithmeticTheory {
        name: "product_bounds",
        tactics: &[
            tactic!(amgm::prove_unit_sum_deg5_factor_sos, direct),
            tactic!(amgm::prove_abc_ge_1_cyclic_linear_shift, direct),
            tactic!(amgm::prove_4var_cyclic_cube_prod, direct),
            tactic!(amgm::prove_2var_quad_shift_prod, direct),
            tactic!(amgm::prove_abc_ge_1_recip_prod_27_8, direct),
            tactic!(cauchy::prove_5var_cyclic_unit_prod_cauchy, direct),
            tactic!(cauchy::prove_abc_ge_1_recip_pow432, direct),
            tactic!(cauchy::prove_e2_3_recip_quad_sum, direct),
        ],
    },
    ArithmeticTheory {
        name: "sos",
        tactics: &[
            tactic!(crate::bound_rel::prove_via_box_affine_reduction, configured),
            tactic!(sos::prove_via_conic_product_lp, direct),
            tactic!(sos::prove_via_sparse_newton_sos, direct),
            tactic!(buffalo::prove_via_buffalo_way, false),
            tactic!(sos::prove_inequality_sos, degree),
            tactic!(crate::sparse_sos::prove_via_highvar_quadratic_sos, direct),
            tactic!(crate::sparse_sos::prove_via_chordal_sos, direct),
            tactic!(crate::sparse_sos::prove_via_symmetry_sos, direct),
        ],
    },
    ArithmeticTheory {
        name: "order_and_substitution",
        tactics: &[
            tactic!(buffalo::prove_via_buffalo_way, true),
            tactic!(casesplit::prove_via_pigeonhole_one, configured),
            tactic!(subst::prove_via_prod_one_recip, degree),
            tactic!(subst::prove_via_prod_one_param, degree),
            tactic!(casesplit::prove_via_wlog_split, configured),
            tactic!(crate::sign_search::prove_sign_tree, configured),
        ],
    },
    ArithmeticTheory {
        name: "composition",
        tactics: &[
            tactic!(rad_env::prove_via_rational_sqrt_envelope, recursive),
            tactic!(multistep::prove_multistep, recursive),
        ],
    },
    ArithmeticTheory {
        name: "homogenization",
        tactics: &[
            tactic!(
                constraint_homog::prove_via_drop_unused_constraints,
                recursive
            ),
            tactic!(constraint_homog::prove_via_ineq_homog, recursive),
            tactic!(constraint_homog::prove_via_expr_eq_homog, recursive),
            tactic!(constraint_homog::prove_via_rat_eq_homog, recursive),
            tactic!(constraint_homog::prove_via_linear_eq_elim, recursive),
            tactic!(
                constraint_homog::prove_via_real_prod_one_sq_amgm,
                configured
            ),
        ],
    },
    ArithmeticTheory {
        name: "local_bounds",
        tactics: &[
            tactic!(crate::step_env::prove_via_ravi_subst, recursive),
            tactic!(crate::local_bound::prove_via_local_bounds, direct),
        ],
    },
];

pub(super) fn tactics() -> impl Iterator<Item = &'static Tactic> {
    THEORIES.iter().flat_map(|g| g.tactics)
}
