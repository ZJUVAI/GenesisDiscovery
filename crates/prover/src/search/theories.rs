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
        name: "weighted_rad_holder",
        tactics: &[tactic!(
            crate::bound_rel::prove_via_weighted_radical_holder_l0,
            direct
        )],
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
            tactic!(crate::bound_rel::prove_via_aczel_l0, direct),
            tactic!(
                crate::bound_rel::prove_via_young_power_popoviciu_stengle_l0,
                direct
            ),
            tactic!(subst::prove_via_shifted_lower_bound, direct),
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
            tactic!(rad_env::prove_via_radical_squaring, direct),
            tactic!(subst::prove_via_ravi_triangle_subst, recursive),
            tactic!(subst::prove_via_cuberoot_subst, recursive),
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
            tactic!(subst::prove_via_odd_orthant_split, degree),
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

// ===========================================================================
// Wave 2: Upgraded Algebraic Equality Prover (`RelOp::Eq`)
// ===========================================================================

use expr::{Monomial, Poly};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proof::CertBuilder;
use std::collections::{BTreeMap, BTreeSet};
use verify::{L0Rule, RadicalLift};

/// Exact Gaussian elimination over `BigRational` solving `A * x = b` (`rows` equations, `cols` unknowns).
fn solve_linear_system_rat(
    mut mat: Vec<Vec<BigRational>>,
    cols: usize,
) -> Option<Vec<BigRational>> {
    let rows = mat.len();
    let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
    let mut cur_row = 0usize;
    for col in 0..cols {
        if cur_row >= rows {
            break;
        }
        let Some(piv_rel) = (cur_row..rows).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(cur_row, piv_rel);
        let piv_val = mat[cur_row][col].clone();
        let inv = piv_val.recip();
        for cell in &mut mat[cur_row][col..=cols] {
            *cell = &*cell * &inv;
        }
        for r in 0..rows {
            if r == cur_row || mat[r][col].is_zero() {
                continue;
            }
            let factor = mat[r][col].clone();
            let piv_row = mat[cur_row][col..=cols].to_vec();
            for (c_off, pv) in piv_row.into_iter().enumerate() {
                mat[r][col + c_off] = &mat[r][col + c_off] - &factor * &pv;
            }
        }
        pivot_cols.push((cur_row, col));
        cur_row += 1;
    }
    // Check consistency on non-pivot rows (`0 == rhs`).
    for row in &mat[cur_row..] {
        if !row[cols].is_zero() {
            return None;
        }
    }
    let mut sol = vec![BigRational::zero(); cols];
    for (r, c) in pivot_cols {
        sol[c] = mat[r][cols].clone();
    }
    Some(sol)
}

/// Generate all monomials in `vars` of total degree `<= max_deg` (capped at `limit`).
fn gen_monomials_upto(vars: &[String], max_deg: u32, limit: usize) -> Vec<Monomial> {
    let mut out = Vec::new();
    fn rec(
        vars: &[String],
        idx: usize,
        rem_deg: u32,
        cur: &mut BTreeMap<String, u32>,
        out: &mut Vec<Monomial>,
        limit: usize,
    ) {
        if out.len() >= limit {
            return;
        }
        if idx == vars.len() {
            out.push(Monomial::from_powers(cur.clone()));
            return;
        }
        rec(vars, idx + 1, rem_deg, cur, out, limit);
        for e in 1..=rem_deg {
            if out.len() >= limit {
                return;
            }
            cur.insert(vars[idx].clone(), e);
            rec(vars, idx + 1, rem_deg - e, cur, out, limit);
            cur.remove(&vars[idx]);
        }
    }
    let mut cur = BTreeMap::new();
    rec(vars, 0, max_deg, &mut cur, &mut out, limit);
    out
}

fn monom_to_poly_eq(m: &Monomial, limits: PolyLimits) -> Option<Poly> {
    let mut p = Poly::one();
    for (v, &e) in m.powers() {
        p = p.mul(&Poly::var(v).pow(e, limits).ok()?, limits).ok()?;
    }
    Some(p)
}

/// Bounded polynomial ideal-membership solver (`deg <= max_deg`):
/// searches for polynomials `H_i` with `deg(H_i * E_i) <= d_cap` (`d_cap <= max_deg`)
/// such that `sum_i H_i * E_i == target`, returning `Vec<(H_i.to_expr(), step_id_i)>`.
fn solve_poly_ideal_membership(
    eq_polys: &[(Poly, usize)],
    target: &Poly,
    max_deg: u32,
    limits: PolyLimits,
) -> Option<Vec<(Expr, usize)>> {
    if target.is_zero() {
        return Some(vec![]);
    }
    if eq_polys.is_empty() {
        return None;
    }
    // Fast exact polynomial division up to degree 30 (handles high-degree univariate
    // cube-root equalities like `r^(1/3) + 1/r^(1/3) = 3 |- r^3 + 1/r^3 = 5778`, deg 18!).
    for (ep, es) in eq_polys {
        if !ep.is_zero()
            && target.degree() <= 30
            && let Some(q) = crate::constraint_homog::exact_poly_div(target, ep, limits)
        {
            return Some(vec![(q.to_expr(), *es)]);
        }
    }
    // Collect active variables across `eq_polys` and `target`.
    let mut var_set: BTreeSet<String> = BTreeSet::new();
    for m in target.terms().keys() {
        for v in m.powers().keys() {
            var_set.insert(v.clone());
        }
    }
    for (ep, _) in eq_polys {
        for m in ep.terms().keys() {
            for v in m.powers().keys() {
                var_set.insert(v.clone());
            }
        }
    }
    let active_vars: Vec<String> = var_set.into_iter().collect();
    let min_cap = target
        .degree()
        .max(eq_polys.iter().map(|(p, _)| p.degree()).min().unwrap_or(0));
    let hard_cap = max_deg.min(8);

    for d_cap in min_cap..=hard_cap {
        if crate::search::deadline_exceeded() {
            return None;
        }
        // Build candidate columns `(gen_idx, mult_monom, mult_poly * E_i)`.
        let mut cols: Vec<(usize, Monomial, Poly)> = Vec::new();
        let mut too_big = false;
        for (gi, (ep, _)) in eq_polys.iter().enumerate() {
            let ed = ep.degree();
            if ed > d_cap {
                continue;
            }
            let m_deg = d_cap - ed;
            let mons = gen_monomials_upto(&active_vars, m_deg, 240);
            for m in mons {
                let Some(mp) = monom_to_poly_eq(&m, limits) else {
                    continue;
                };
                let Ok(prod) = mp.mul(ep, limits) else {
                    continue;
                };
                cols.push((gi, m, prod));
                if cols.len() > 220 {
                    too_big = true;
                    break;
                }
            }
            if too_big {
                break;
            }
        }
        if too_big || cols.is_empty() {
            continue;
        }
        // Index all monomials appearing in `cols` and `target`.
        let mut mon_idx: BTreeMap<Monomial, usize> = BTreeMap::new();
        for m in target.terms().keys() {
            let next = mon_idx.len();
            mon_idx.entry(m.clone()).or_insert(next);
        }
        for (_, _, p) in &cols {
            for m in p.terms().keys() {
                let next = mon_idx.len();
                mon_idx.entry(m.clone()).or_insert(next);
            }
        }
        let n_rows = mon_idx.len();
        let n_cols = cols.len();
        if n_rows > 260 {
            continue;
        }
        let mut mat = vec![vec![BigRational::zero(); n_cols + 1]; n_rows];
        for (ci, (_, _, p)) in cols.iter().enumerate() {
            for (m, c) in p.terms() {
                if let Some(&ri) = mon_idx.get(m) {
                    mat[ri][ci] = c.clone();
                }
            }
        }
        for (m, c) in target.terms() {
            if let Some(&ri) = mon_idx.get(m) {
                mat[ri][n_cols] = c.clone();
            }
        }
        if let Some(sol) = solve_linear_system_rat(mat, n_cols) {
            let mut per_gen: BTreeMap<usize, Poly> = BTreeMap::new();
            for ((gi, m, _), coeff) in cols.into_iter().zip(sol) {
                if coeff.is_zero() {
                    continue;
                }
                let mp = monom_to_poly_eq(&m, limits)?.scale(&coeff);
                let entry = per_gen.entry(gi).or_insert_with(Poly::zero);
                *entry = entry.add(&mp, limits).ok()?;
            }
            let ideal_terms: Vec<(Expr, usize)> = per_gen
                .into_iter()
                .filter(|(_, h)| !h.is_zero())
                .map(|(gi, h)| (h.to_expr(), eq_polys[gi].1))
                .collect();
            return Some(ideal_terms);
        }
    }
    None
}

/// Extract exact integer base-exponent representation `c = base^k` for small positive integers.
fn factor_prime_power(n: i64) -> Option<(i64, i64)> {
    if n < 2 {
        return None;
    }
    for base in 2..=100i64 {
        let mut acc = base;
        let mut k = 1i64;
        while acc < n {
            acc = acc.checked_mul(base)?;
            k += 1;
        }
        if acc == n {
            return Some((base, k));
        }
    }
    None
}

/// Try proving a constant-base exponential equality (`10^x * 100^(2*x) = 1000^5`, etc.)
/// by checking whether constant-base exponent equations fix variable values and yield a
/// kernel-verified certificate.
fn try_const_base_exp_equality(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let has_sym_pow = problem.assumptions.iter().chain([&problem.goal]).any(|r| {
        fn check(e: &Expr) -> bool {
            match e {
                Expr::Pow(_, exp) => !exp.free_vars().is_empty(),
                Expr::Neg(a) => check(a),
                Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
                    check(a) || check(b)
                }
                Expr::Call(_, args) => args.iter().any(check),
                Expr::Num(_) | Expr::Var(_) => false,
            }
        }
        check(&r.lhs) || check(&r.rhs)
    });
    if !has_sym_pow {
        return None;
    }
    // Extract `(common_base, exponent_poly)` for products/quotients of `c^e`.
    fn extract_exp_form(e: &Expr, limits: PolyLimits) -> Option<(i64, Poly)> {
        match e {
            Expr::Num(r) if r.is_integer() && r.is_positive() => {
                let n = r.numer().to_i64()?;
                let (b, k) = factor_prime_power(n)?;
                Some((b, Poly::constant(BigRational::from_integer(k.into()))))
            }
            Expr::Pow(base, exp) => {
                let br = base.eval_rational(&BTreeMap::new()).ok()?;
                if !br.is_integer() || !br.is_positive() {
                    return None;
                }
                let bn = br.numer().to_i64()?;
                let (b, k) = factor_prime_power(bn)?;
                let ep = Poly::from_expr(exp, limits).ok()?;
                Some((b, ep.scale(&BigRational::from_integer(k.into()))))
            }
            Expr::Mul(a, b) => {
                let (b1, e1) = extract_exp_form(a, limits)?;
                let (b2, e2) = extract_exp_form(b, limits)?;
                if b1 != b2 {
                    return None;
                }
                Some((b1, e1.add(&e2, limits).ok()?))
            }
            Expr::Div(a, b) => {
                let (b1, e1) = extract_exp_form(a, limits)?;
                let (b2, e2) = extract_exp_form(b, limits)?;
                if b1 != b2 {
                    return None;
                }
                Some((b1, e1.sub(&e2, limits).ok()?))
            }
            _ => None,
        }
    }
    // Check if the goal itself is `b^E1 = b^E2` with `E1 == E2` identically or modulo assumptions!
    if let (Some((b1, e1)), Some((b2, e2))) = (
        extract_exp_form(&problem.goal.lhs, limits),
        extract_exp_form(&problem.goal.rhs, limits),
    ) && b1 == b2
        && e1 == e2
        && let Some(reduced) = problem.fixed_power_goal()
        && let Some(cert) = prove_equality_cert(&reduced, limits)
        && problem.check_proof(&cert, limits).is_ok()
    {
        return Some(cert);
    }
    None
}

/// Pure-L0 Upgraded Algebraic Equality Prover (`RelOp::Eq`):
/// 1. Constant-base exponential exponent extraction (verified via `problem.check_proof`).
/// 2. Iterative fractional-power lifting (`sqrt`, `^(1/3)`, `root(..., 3)`, including nested roots
///    and positivity derived from constant equality bindings like `a = 8`).
/// 3. Denominator clearing across both assumptions and goal with nonzero guards (`prove_domain_obligation`).
/// 4. Bounded polynomial ideal-membership search (`deg <= 8`) with `DivPosFactor` positive-factor
///    cancellation (`y - x > 0`, quadratic/cubic conjugates `L + R > 0`, `L^2 + L*R + R^2 > 0`).
pub(super) fn prove_algebraic_equality(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() || problem.goal.op != RelOp::Eq {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }

    if let Some(cert) = try_const_base_exp_equality(problem, limits) {
        return Some(cert);
    }

    let _guard =
        crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));
    let mut guard_budget = 10usize;
    let mut guard_helper =
        |ob: &proof::DomainObligation| sos::prove_domain_obligation(ob, &mut guard_budget, limits);

    // Start builder, seed assumptions, and also derive positivity for variables bound to positive constants
    // (e.g. `a = 8 |- a > 0`, enabling nested cube-root lifting in `minif2f_mathd_algebra_114`!).
    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);

    let mut const_eqs: Vec<(String, BigRational, usize)> = Vec::new();
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq || a.lhs.has_radicals() || a.rhs.has_radicals() {
            continue;
        }
        for (l, r) in [(&a.lhs, &a.rhs), (&a.rhs, &a.lhs)] {
            if let Expr::Var(v) = l
                && let Ok(c) = r.eval_rational(&BTreeMap::new())
                && c.is_positive()
            {
                const_eqs.push((v.clone(), c, idx));
            }
        }
    }
    for (v, c, idx) in const_eqs {
        let vp = Poly::var(&v);
        if builder.pos_steps.contains_key(&vp) {
            continue;
        }
        let eq_s = builder.push_step(L0Rule::Assume(idx));
        let c_pos = builder.push_step(L0Rule::ConstPos(c.clone()));
        // Check sign of `Assume(idx)`: either `v - c = 0` or `c - v = 0`.
        let a = &problem.assumptions[idx];
        let sign = if a.lhs == Expr::Var(v.clone()) {
            Expr::int(1)
        } else {
            Expr::int(-1)
        };
        let v_pos = builder.push_step(L0Rule::PolyIdentity {
            target: Expr::Var(v.clone()),
            base: Some(c_pos),
            ideal_terms: vec![(sign, eq_s)],
        });
        builder.pos_steps.insert(vp.clone(), v_pos);
        builder.nonneg_steps.insert(vp, v_pos);
    }

    // Lift radicals across assumptions and goal (supporting nested roots up to depth 3!).
    let mut lifted_assumps: Vec<(usize, Expr, Expr)> = Vec::new();
    let mut lifted_lhs = problem.goal.lhs.clone();
    let mut lifted_rhs = problem.goal.rhs.clone();

    // Collect fractional-power/sqrt radicands iteratively (innermost first!).
    let mut lift_counter = 0usize;
    for _round in 0..4 {
        let mut rads: Vec<(Expr, u32)> = Vec::new();
        let collect_expr = |e: &Expr, out: &mut Vec<(Expr, u32)>| {
            for r in e.sqrt_radicands() {
                if !r.has_radicals() && !out.iter().any(|(er, d)| er == &r && *d == 2) {
                    out.push((r, 2));
                }
            }
            for (r, d) in e.frac_power_radicands() {
                if d != 2
                    && (3..=6).contains(&d)
                    && !r.has_radicals()
                    && !out.iter().any(|(er, ed)| er == &r && *ed == d)
                {
                    out.push((r, d));
                }
            }
        };
        collect_expr(&lifted_lhs, &mut rads);
        collect_expr(&lifted_rhs, &mut rads);
        for a in &problem.assumptions {
            let mut al = a.lhs.clone();
            let mut ar = a.rhs.clone();
            for rl in &builder.radical_lifts {
                al = al.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
                ar = ar.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
            }
            collect_expr(&al, &mut rads);
            collect_expr(&ar, &mut rads);
        }
        if rads.is_empty() {
            break;
        }
        let mut lifted_any_this_round = false;
        for (rad, deg) in rads {
            if lift_counter >= 6 {
                break;
            }
            if !builder.guard_all_denominators_with(problem, &rad, &mut guard_helper) {
                continue;
            }
            let Ok((rn, rd)) = Poly::rational_from_expr(&rad, limits) else {
                continue;
            };
            let rn_expr = rn.to_expr();
            let nn_opt = builder
                .prove_pos(&rn_expr)
                .or_else(|| builder.prove_nonneg(&rn_expr))
                .or_else(|| {
                    // Try `SquareNonNeg` sum for sums of squares like `x^2 + y^2`.
                    let mut sum_s: Option<usize> = None;
                    for (m, c) in rn.terms() {
                        if !c.is_positive() || !m.powers().values().all(|&e| e.is_multiple_of(2)) {
                            return None;
                        }
                        let mut root_e = Expr::int(1);
                        for (v, &e) in m.powers() {
                            let half = e / 2;
                            let f = if half == 1 {
                                Expr::Var(v.clone())
                            } else {
                                Expr::mk_pow(Expr::Var(v.clone()), Expr::int(half as i64))
                            };
                            root_e = if root_e == Expr::int(1) {
                                f
                            } else {
                                Expr::mk_mul(root_e, f)
                            };
                        }
                        let sq = builder.push_step(L0Rule::SquareNonNeg(root_e));
                        let scaled = if c.is_one() {
                            sq
                        } else {
                            let cp = builder.push_step(L0Rule::ConstPos(c.clone()));
                            builder.push_step(L0Rule::MulNonNeg(cp, sq))
                        };
                        sum_s = Some(match sum_s {
                            None => scaled,
                            Some(prev) => builder.push_step(L0Rule::AddNonNeg(prev, scaled)),
                        });
                    }
                    let ss = sum_s?;
                    Some(builder.push_step(L0Rule::PolyIdentity {
                        target: rn_expr.clone(),
                        base: Some(ss),
                        ideal_terms: vec![],
                    }))
                });
            let Some(nn_step) = nn_opt else {
                continue;
            };
            let is_strict = builder.pos_steps.contains_key(&rn);
            let rvar = format!("__eqr{lift_counter}");
            lift_counter += 1;
            let lidx = builder.radical_lifts.len();
            builder.radical_lifts.push(RadicalLift {
                var: rvar.clone(),
                radicand: rad.clone(),
                nonneg_step: nn_step,
                degree: deg,
            });
            let r_nn = builder.push_step(L0Rule::RadicalNonNeg(lidx));
            let r_eq = builder.push_step(L0Rule::RadicalEq(lidx));
            builder.nonneg_steps.insert(Poly::var(&rvar), r_nn);
            if is_strict {
                builder.pos_steps.insert(Poly::var(&rvar), r_nn);
            }
            if let Ok(rp) = Poly::var(&rvar).pow(deg, limits)
                && let Ok(eq_p) = rd.mul(&rp, limits).and_then(|x| x.sub(&rn, limits))
            {
                builder.eq_steps.entry(eq_p).or_insert(r_eq);
            }
            lifted_lhs = lifted_lhs.replace_frac_power(&rad, deg, &rvar);
            lifted_rhs = lifted_rhs.replace_frac_power(&rad, deg, &rvar);
            lifted_any_this_round = true;
        }
        if !lifted_any_this_round {
            break;
        }
    }

    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }

    // Guard denominators of goal AND every `Eq` assumption (clearing denominators into `eq_polys`!).
    if !builder.guard_all_denominators_with(problem, &lifted_lhs, &mut guard_helper)
        || !builder.guard_all_denominators_with(problem, &lifted_rhs, &mut guard_helper)
    {
        return None;
    }
    for (idx, a) in problem.assumptions.iter().enumerate() {
        if a.op != RelOp::Eq {
            continue;
        }
        let mut al = a.lhs.clone();
        let mut ar = a.rhs.clone();
        for rl in &builder.radical_lifts {
            al = al.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
            ar = ar.replace_frac_power(&rl.radicand, rl.degree, &rl.var);
        }
        if al.has_radicals() || ar.has_radicals() {
            continue;
        }
        if !builder.guard_all_denominators_with(problem, &al, &mut guard_helper)
            || !builder.guard_all_denominators_with(problem, &ar, &mut guard_helper)
        {
            continue;
        }
        lifted_assumps.push((idx, al, ar));
    }

    let mut eq_polys: Vec<(Poly, usize)> = Vec::new();
    let mut seen_eq: BTreeSet<Poly> = BTreeSet::new();
    for (p, &s) in &builder.eq_steps {
        if !p.is_zero() && seen_eq.insert(p.clone()) {
            eq_polys.push((p.clone(), s));
        }
    }
    for (idx, al, ar) in lifted_assumps {
        if let (Ok((n1, d1)), Ok((n2, d2))) = (
            Poly::rational_from_expr(&al, limits),
            Poly::rational_from_expr(&ar, limits),
        ) && let Ok(mut diff) = n1
            .mul(&d2, limits)
            .and_then(|x| n2.mul(&d1, limits).and_then(|y| x.sub(&y, limits)))
        {
            if builder.negative_product(&d1, &d2) == Some(true) {
                diff = diff.neg();
            }
            if !diff.is_zero() && seen_eq.insert(diff.clone()) {
                let s = builder.push_step(L0Rule::Assume(idx));
                eq_polys.push((diff, s));
            }
        }
    }

    let (gn1, gd1) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (gn2, gd2) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let mut target = gn1
        .mul(&gd2, limits)
        .ok()?
        .sub(&gn2.mul(&gd1, limits).ok()?, limits)
        .ok()?;
    if builder.negative_product(&gd1, &gd2) == Some(true) {
        target = target.neg();
    }
    if target.is_zero() {
        let z = builder.push_step(L0Rule::ConstZero);
        let cert = builder.finish(z);
        if problem.check_proof(&cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    // Derive additional equalities via `DivPosFactor` on strictly positive linear assumptions
    // (`E_i - E_j = P * Q` with `P > 0`, e.g. `c - a > 0`) and pure-power roots (`u^3 = c^3 => u = c`).
    let pos_lin: Vec<(Poly, usize)> = builder
        .pos_steps
        .iter()
        .filter(|(p, _)| p.degree() == 1)
        .map(|(p, &s)| (p.clone(), s))
        .collect();
    for _round in 0..2 {
        let mut added = false;
        let cur_len = eq_polys.len();
        // 1. Pairwise elimination of a shared linear variable (e.g. `b = a^2+4a+6`, `b = 1/2 a^2+a+6` -> `1/2 a^2 + 3a = 0`).
        for i in 0..cur_len {
            for j in (i + 1)..cur_len {
                if eq_polys.len() >= 18 {
                    break;
                }
                let (p1, s1) = eq_polys[i].clone();
                let (p2, s2) = eq_polys[j].clone();
                for sign in [-1i64, 1i64] {
                    let comb_opt = if sign == -1 {
                        p1.sub(&p2, limits).ok()
                    } else {
                        p1.add(&p2, limits).ok()
                    };
                    let Some(comb) = comb_opt else {
                        continue;
                    };
                    if comb.is_zero() || comb.degree() > 4 {
                        continue;
                    }
                    // Keep elimination if it drops variable count or divides by a `pos_lin` factor `P > 0`!
                    for (pp, ps) in &pos_lin {
                        if let Some(q) = crate::constraint_homog::exact_poly_div(&comb, pp, limits)
                            && !q.is_zero()
                            && seen_eq.insert(q.clone())
                        {
                            let prod_s = builder.push_step(L0Rule::PolyIdentity {
                                target: comb.to_expr(),
                                base: None,
                                ideal_terms: vec![(Expr::int(1), s1), (Expr::int(sign), s2)],
                            });
                            let q_s = builder.push_step(L0Rule::DivPosFactor {
                                product_step: prod_s,
                                pos_factor_step: *ps,
                                quotient: q.to_expr(),
                            });
                            eq_polys.push((q, q_s));
                            added = true;
                        }
                    }
                    if comb.to_expr().free_vars().len()
                        < p1.to_expr()
                            .free_vars()
                            .len()
                            .max(p2.to_expr().free_vars().len())
                        && seen_eq.insert(comb.clone())
                    {
                        let comb_s = builder.push_step(L0Rule::PolyIdentity {
                            target: comb.to_expr(),
                            base: None,
                            ideal_terms: vec![(Expr::int(1), s1), (Expr::int(sign), s2)],
                        });
                        eq_polys.push((comb, comb_s));
                        added = true;
                    }
                }
            }
        }
        // 2. For lifted degree-3 radical variables `u`, check if `u^3 - c^3 = 0` for small integer `c in 1..=12`,
        //    and cancel `(u + c/2)^2 + 3*c^2/4 > 0` via `DivPosFactor` to derive `u - c = 0`!
        let lifted_cbrts: Vec<String> = builder
            .radical_lifts
            .iter()
            .filter(|rl| rl.degree == 3)
            .map(|rl| rl.var.clone())
            .collect();
        for u in lifted_cbrts {
            for c_int in 1..=12i64 {
                let c_rat = BigRational::from_integer(BigInt::from(c_int));
                let u_minus_c = Poly::var(&u)
                    .sub(&Poly::constant(c_rat.clone()), limits)
                    .ok();
                let Some(u_minus_c) = u_minus_c else {
                    continue;
                };
                if seen_eq.contains(&u_minus_c) {
                    continue;
                }
                let Ok(u3_minus_c3) = Poly::var(&u)
                    .pow(3, limits)
                    .and_then(|u3| u3.sub(&Poly::constant(&c_rat * &c_rat * &c_rat), limits))
                else {
                    continue;
                };
                if let Some(ideal) = solve_poly_ideal_membership(&eq_polys, &u3_minus_c3, 4, limits)
                {
                    let prod_s = builder.push_step(L0Rule::PolyIdentity {
                        target: u3_minus_c3.to_expr(),
                        base: None,
                        ideal_terms: ideal,
                    });
                    // `u^2 + c*u + c^2 = (u + c/2)^2 + 3*c^2/4 > 0`.
                    let half_c = &c_rat / BigRational::from_integer(2.into());
                    let sq_part = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_add(
                        Expr::Var(u.clone()),
                        Expr::Num(half_c),
                    )));
                    let rem_pos = builder.push_step(L0Rule::ConstPos(
                        BigRational::new(3.into(), 4.into()) * &c_rat * &c_rat,
                    ));
                    let q_sum = builder.push_step(L0Rule::AddNonNeg(sq_part, rem_pos));
                    let q_poly = Poly::var(&u)
                        .pow(2, limits)
                        .ok()?
                        .add(&Poly::var(&u).scale(&c_rat), limits)
                        .ok()?
                        .add(&Poly::constant(&c_rat * &c_rat), limits)
                        .ok()?;
                    let q_pos = builder.push_step(L0Rule::PolyIdentity {
                        target: q_poly.to_expr(),
                        base: Some(q_sum),
                        ideal_terms: vec![],
                    });
                    let eq_uc = builder.push_step(L0Rule::DivPosFactor {
                        product_step: prod_s,
                        pos_factor_step: q_pos,
                        quotient: u_minus_c.to_expr(),
                    });
                    if seen_eq.insert(u_minus_c.clone()) {
                        eq_polys.push((u_minus_c, eq_uc));
                        added = true;
                    }
                    break;
                }
            }
        }
        if !added {
            break;
        }
    }

    // 1. Direct bounded polynomial ideal membership (`deg <= 8`).
    if let Some(ideal_terms) = solve_poly_ideal_membership(&eq_polys, &target, 8, limits) {
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: None,
            ideal_terms,
        });
        let cert = builder.finish(concl);
        if problem.check_proof(&cert, limits).is_ok() {
            return Some(cert);
        }
    }

    // 2. Positive-factor ideal membership (`M * target in ideal(eq_polys)` with `M > 0`, cancelled via `DivPosFactor`).
    let mut pos_mults: Vec<(Poly, usize)> = Vec::new();
    // 2a. Any strictly positive linear/quadratic assumption `P > 0` (e.g. `y - x > 0`, `c - a > 0`).
    for (p, &s) in &builder.pos_steps {
        if p.degree() >= 1 && p.degree() <= 2 && p.num_terms() >= 2 {
            pos_mults.push((p.clone(), s));
        }
    }
    // 2b. Quadratic conjugate `L + R > 0` and cubic conjugate `L^2 + L*R + R^2 > 0` for `target = L - R`!
    if let (Ok(lhs_p), Ok(rhs_p)) = (gn1.mul(&gd2, limits), gn2.mul(&gd1, limits))
        && !lhs_p.is_zero()
        && !rhs_p.is_zero()
    {
        if let Ok(sum_lr) = lhs_p.add(&rhs_p, limits)
            && !sum_lr.is_zero()
            && let Some(s) = builder.prove_pos(&sum_lr.to_expr())
        {
            pos_mults.push((sum_lr, s));
        }
        // Also when `target = P - c` with `c > 0` constant and `P >= 0`: `P + c > 0` and `P^2 + c*P + c^2 > 0`!
        if let Some(c) = rhs_p.as_constant()
            && c.is_positive()
        {
            if let Some(l_nn) = builder.prove_nonneg(&lhs_p.to_expr()) {
                let c_pos = builder.push_step(L0Rule::ConstPos(c.clone()));
                let s = builder.push_step(L0Rule::AddNonNeg(l_nn, c_pos));
                if let Ok(sum_lr) = lhs_p.add(&rhs_p, limits) {
                    let s_id = builder.push_step(L0Rule::PolyIdentity {
                        target: sum_lr.to_expr(),
                        base: Some(s),
                        ideal_terms: vec![],
                    });
                    pos_mults.push((sum_lr, s_id));
                }
            }
            if lhs_p.degree() <= 2
                && let Ok(q_poly) = lhs_p
                    .pow(2, limits)
                    .and_then(|l2| l2.add(&lhs_p.scale(&c), limits))
                    .and_then(|s| s.add(&Poly::constant(&c * &c), limits))
            {
                let half_c = &c / BigRational::from_integer(2.into());
                let sq = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_add(
                    lhs_p.to_expr(),
                    Expr::Num(half_c),
                )));
                let rem = builder.push_step(L0Rule::ConstPos(
                    BigRational::new(3.into(), 4.into()) * &c * &c,
                ));
                let s_sum = builder.push_step(L0Rule::AddNonNeg(sq, rem));
                let q_pos = builder.push_step(L0Rule::PolyIdentity {
                    target: q_poly.to_expr(),
                    base: Some(s_sum),
                    ideal_terms: vec![],
                });
                pos_mults.push((q_poly, q_pos));
            }
        }
    }

    for (m_poly, m_pos_step) in pos_mults {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let Ok(boosted) = m_poly.mul(&target, limits) else {
            continue;
        };
        if boosted.degree() > 8 {
            continue;
        }
        if let Some(ideal_terms) = solve_poly_ideal_membership(&eq_polys, &boosted, 8, limits) {
            let prod_s = builder.push_step(L0Rule::PolyIdentity {
                target: boosted.to_expr(),
                base: None,
                ideal_terms,
            });
            let concl = builder.push_step(L0Rule::DivPosFactor {
                product_step: prod_s,
                pos_factor_step: m_pos_step,
                quotient: target.to_expr(),
            });
            let cert = builder.finish(concl);
            if problem.check_proof(&cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }

    None
}
