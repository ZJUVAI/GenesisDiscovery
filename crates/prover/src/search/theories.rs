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
            tactic!(subst::prove_via_sqrt_var_subst, recursive),
            tactic!(subst::prove_via_cuberoot_subst, recursive),
            tactic!(subst::prove_via_geom_mean_ratio_param, recursive),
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
            tactic!(rad_env::prove_via_assumption_sqrt_lift, direct),
            tactic!(constraint_homog::prove_via_linear_param_cauchy_l0, direct),
            tactic!(
                constraint_homog::prove_via_fast_highdeg_homog_or_elim,
                recursive
            ),
            tactic!(constraint_homog::prove_via_4factor_holder_l0, direct),
            tactic!(
                crate::bound_rel::prove_via_weighted_cs_or_slack_amgm_l0,
                direct
            ),
            tactic!(constraint_homog::prove_via_3factor_holder_l0, direct),
            tactic!(constraint_homog::prove_via_even_power_sum_bound_l0, direct),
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
            tactic!(constraint_homog::prove_via_separable_tangent_l0, direct),
            tactic!(constraint_homog::prove_via_factor_product_l0, recursive),
            tactic!(subst::prove_via_odd_orthant_split, degree),
            tactic!(buffalo::prove_via_buffalo_way, true),
            tactic!(casesplit::prove_via_pigeonhole_one, configured),
            tactic!(subst::prove_via_prod_one_recip, degree),
            tactic!(subst::prove_via_prod_one_param, degree),
            tactic!(subst::prove_via_mobius_sum_one_param, recursive),
            tactic!(subst::prove_via_single_var_elim, recursive),
            tactic!(casesplit::prove_via_wlog_split, configured),
            tactic!(crate::sign_search::prove_sign_tree, configured),
        ],
    },
    ArithmeticTheory {
        name: "composition",
        tactics: &[
            tactic!(rad_env::prove_via_3sqrt_squaring, direct),
            tactic!(rad_env::prove_via_2v2_sqrt_sum_diff, direct),
            tactic!(
                rad_env::prove_via_constraint_factored_sqrt_cauchy,
                recursive
            ),
            tactic!(rad_env::prove_via_amgm_sqrt_linearize, recursive),
            tactic!(rad_env::prove_via_cyclic_radical_term_envelope, direct),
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
            tactic!(constraint_homog::prove_via_deg3_cube_homog, recursive),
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

/// Exact univariate polynomial division with remainder in `Q[x]`, returning `(q, r)` with `a = q*b + r`.
fn uni_div_rem(a: &Poly, b: &Poly, var: &str, limits: PolyLimits) -> Option<(Poly, Poly)> {
    if b.is_zero() {
        return None;
    }
    let db = b.degree();
    let mut b_lead = BigRational::zero();
    for (m, c) in b.terms() {
        if m.powers().get(var).copied().unwrap_or(0) == db {
            b_lead = c.clone();
            break;
        }
    }
    if b_lead.is_zero() {
        return None;
    }
    let mut rem = a.clone();
    let mut quot = Poly::zero();
    for _ in 0..48 {
        if rem.is_zero() || rem.degree() < db {
            break;
        }
        let dr = rem.degree();
        let mut r_lead = BigRational::zero();
        for (m, c) in rem.terms() {
            if m.powers().get(var).copied().unwrap_or(0) == dr {
                r_lead = c.clone();
                break;
            }
        }
        if r_lead.is_zero() {
            break;
        }
        let coeff = r_lead / &b_lead;
        if coeff.numer().bits() > 512 || coeff.denom().bits() > 512 {
            return None;
        }
        let shift = dr - db;
        let term = if shift == 0 {
            Poly::constant(coeff)
        } else {
            Poly::var(var).pow(shift, limits).ok()?.scale(&coeff)
        };
        quot = quot.add(&term, limits).ok()?;
        rem = rem.sub(&term.mul(b, limits).ok()?, limits).ok()?;
    }
    if !rem.is_zero() && rem.degree() >= db {
        return None;
    }
    Some((quot, rem))
}

/// 1-variable exact extended Euclidean ideal-membership up to degree 36:
/// computes `g(x) = gcd(E_0, ..., E_{k-1}) = sum_i u_i(x) * E_i(x)` and checks `g | target`.
fn solve_univariate_euclid_deg36(
    eq_polys: &[(Poly, usize)],
    target: &Poly,
    var: &str,
    limits: PolyLimits,
) -> Option<Vec<(Expr, usize)>> {
    if target.degree() > 36 {
        return None;
    }
    let k = eq_polys.len();
    let mut g_poly: Option<(Poly, Vec<Poly>)> = None;
    for (gi, (ep, _)) in eq_polys.iter().enumerate() {
        if ep.is_zero() || ep.degree() > 36 {
            continue;
        }
        let mut vec_i = vec![Poly::zero(); k];
        vec_i[gi] = Poly::one();
        match g_poly {
            None => g_poly = Some((ep.clone(), vec_i)),
            Some((mut a, mut u)) => {
                let mut b = ep.clone();
                let mut v = vec_i;
                let mut iters = 0usize;
                while !b.is_zero() {
                    iters += 1;
                    if iters > 48 {
                        return None;
                    }
                    let (q, r) = uni_div_rem(&a, &b, var, limits)?;
                    let mut next_v = Vec::with_capacity(k);
                    for idx in 0..k {
                        let qv = q.mul(&v[idx], limits).ok()?;
                        next_v.push(u[idx].sub(&qv, limits).ok()?);
                    }
                    a = b;
                    u = v;
                    b = r;
                    v = next_v;
                }
                g_poly = Some((a, u));
            }
        }
    }
    let (g, u_vec) = g_poly?;
    let (q, r) = uni_div_rem(target, &g, var, limits)?;
    if !r.is_zero() {
        return None;
    }
    let mut out = Vec::new();
    for (gi, ui) in u_vec.into_iter().enumerate() {
        if !ui.is_zero() {
            let hi = q.mul(&ui, limits).ok()?;
            if !hi.is_zero() {
                out.push((hi.to_expr(), eq_polys[gi].1));
            }
        }
    }
    Some(out)
}

/// Leading term `(monomial, coeff)` under graded reverse-lexicographic order on `(v0, v1)`.
fn leading_term_2var(p: &Poly, v0: &str, v1: &str) -> Option<(Monomial, BigRational)> {
    let mut best: Option<(u32, u32, Monomial, BigRational)> = None;
    for (m, c) in p.terms() {
        let e0 = m.powers().get(v0).copied().unwrap_or(0);
        let e1 = m.powers().get(v1).copied().unwrap_or(0);
        let deg = e0 + e1;
        // Grevlex: higher total degree first, then higher e0 (i.e. lower e1).
        let key = (deg, e0);
        if best
            .as_ref()
            .is_none_or(|(bd, be0, _, _)| key > (*bd, *be0))
        {
            best = Some((deg, e0, m.clone(), c.clone()));
        }
    }
    best.map(|(_, _, m, c)| (m, c))
}

/// 2-variable bounded Gröbner reduction with exact cofactor tracking up to degree 36.
fn solve_bivariate_groebner_deg36(
    eq_polys: &[(Poly, usize)],
    target: &Poly,
    v0: &str,
    v1: &str,
    limits: PolyLimits,
) -> Option<Vec<(Expr, usize)>> {
    if target.degree() > 36 || eq_polys.is_empty() || eq_polys.len() > 10 {
        return None;
    }
    let _g = crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(350));
    let k = eq_polys.len();

    let bits_ok = |p: &Poly| -> bool {
        p.num_terms() <= 180
            && p.terms()
                .values()
                .all(|c| c.numer().bits() <= 512 && c.denom().bits() <= 512)
    };

    let reduce_with_cofactors =
        |p: &Poly, basis: &[(Poly, Vec<Poly>)], limits: PolyLimits| -> Option<(Poly, Vec<Poly>)> {
            let mut cur = p.clone();
            let mut cofs = vec![Poly::zero(); k];
            for _ in 0..96 {
                if cur.is_zero() || crate::search::deadline_exceeded() {
                    break;
                }
                let (lm_c, lc_c) = leading_term_2var(&cur, v0, v1)?;
                let mut reduced = false;
                for (bp, bcofs) in basis {
                    let Some((lm_b, lc_b)) = leading_term_2var(bp, v0, v1) else {
                        continue;
                    };
                    if let Some(div_m) = {
                        let mut out = BTreeMap::new();
                        let mut ok_d = true;
                        for (v, &eb) in lm_b.powers() {
                            let ec = lm_c.powers().get(v).copied().unwrap_or(0);
                            if ec < eb {
                                ok_d = false;
                                break;
                            }
                        }
                        if ok_d {
                            for (v, &ec) in lm_c.powers() {
                                let eb = lm_b.powers().get(v).copied().unwrap_or(0);
                                if ec > eb {
                                    out.insert(v.clone(), ec - eb);
                                }
                            }
                            Some(Monomial::from_powers(out))
                        } else {
                            None
                        }
                    } {
                        let ratio = &lc_c / &lc_b;
                        let mult = monom_to_poly_eq(&div_m, limits)?.scale(&ratio);
                        let next_cur = cur.sub(&mult.mul(bp, limits).ok()?, limits).ok()?;
                        if !bits_ok(&next_cur) || next_cur.degree() > 36 {
                            continue;
                        }
                        let mut next_cofs = Vec::with_capacity(k);
                        let mut cof_ok = true;
                        for idx in 0..k {
                            let Ok(added) = mult
                                .mul(&bcofs[idx], limits)
                                .and_then(|x| cofs[idx].add(&x, limits))
                            else {
                                cof_ok = false;
                                break;
                            };
                            if !bits_ok(&added) {
                                cof_ok = false;
                                break;
                            }
                            next_cofs.push(added);
                        }
                        if !cof_ok {
                            continue;
                        }
                        cur = next_cur;
                        cofs = next_cofs;
                        reduced = true;
                        break;
                    }
                }
                if !reduced {
                    break;
                }
            }
            Some((cur, cofs))
        };

    let mut basis: Vec<(Poly, Vec<Poly>)> = Vec::new();
    for (gi, (ep, _)) in eq_polys.iter().enumerate() {
        if ep.is_zero() || ep.degree() > 36 {
            continue;
        }
        let mut cofs = vec![Poly::zero(); k];
        cofs[gi] = Poly::one();
        basis.push((ep.clone(), cofs));
    }
    if basis.is_empty() {
        return None;
    }

    // Quick direct reduction before building S-polynomials.
    if let Some((rem, cofs)) = reduce_with_cofactors(target, &basis, limits)
        && rem.is_zero()
    {
        return Some(
            cofs.into_iter()
                .enumerate()
                .filter(|(_, h)| !h.is_zero())
                .map(|(gi, h)| (h.to_expr(), eq_polys[gi].1))
                .collect(),
        );
    }

    // Bounded S-polynomial completion (`<= 32` basis elements, `deg <= 36`).
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for i in 0..basis.len() {
        for j in (i + 1)..basis.len() {
            pairs.push((i, j));
        }
    }
    let mut p_idx = 0usize;
    while p_idx < pairs.len() && basis.len() < 32 {
        if crate::search::deadline_exceeded() {
            break;
        }
        let (i, j) = pairs[p_idx];
        p_idx += 1;
        let (Some((lm_i, lc_i)), Some((lm_j, lc_j))) = (
            leading_term_2var(&basis[i].0, v0, v1),
            leading_term_2var(&basis[j].0, v0, v1),
        ) else {
            continue;
        };
        let e0_i = lm_i.powers().get(v0).copied().unwrap_or(0);
        let e1_i = lm_i.powers().get(v1).copied().unwrap_or(0);
        let e0_j = lm_j.powers().get(v0).copied().unwrap_or(0);
        let e1_j = lm_j.powers().get(v1).copied().unwrap_or(0);
        // Buchberger's first criterion: coprime leading monomials produce redundant S-poly.
        if e0_i.min(e0_j) == 0 && e1_i.min(e1_j) == 0 {
            continue;
        }
        let l0 = e0_i.max(e0_j);
        let l1 = e1_i.max(e1_j);
        if l0 + l1 > 20 {
            continue;
        }
        let (Ok(mi_p), Ok(mj_p)) = (
            Poly::var(v0).pow(l0 - e0_i, limits).and_then(|a| {
                Poly::var(v1)
                    .pow(l1 - e1_i, limits)
                    .and_then(|b| a.mul(&b, limits))
            }),
            Poly::var(v0).pow(l0 - e0_j, limits).and_then(|a| {
                Poly::var(v1)
                    .pow(l1 - e1_j, limits)
                    .and_then(|b| a.mul(&b, limits))
            }),
        ) else {
            continue;
        };
        let si_mult = mi_p.scale(&lc_i.recip());
        let sj_mult = mj_p.scale(&lc_j.recip());
        let Ok(s_poly) = si_mult.mul(&basis[i].0, limits).and_then(|a| {
            sj_mult
                .mul(&basis[j].0, limits)
                .and_then(|b| a.sub(&b, limits))
        }) else {
            continue;
        };
        if s_poly.is_zero() || s_poly.degree() > 24 || !bits_ok(&s_poly) {
            continue;
        }
        let mut s_cofs = Vec::with_capacity(k);
        let mut ok_c = true;
        for idx in 0..k {
            let Ok(c_idx) = si_mult.mul(&basis[i].1[idx], limits).and_then(|a| {
                sj_mult
                    .mul(&basis[j].1[idx], limits)
                    .and_then(|b| a.sub(&b, limits))
            }) else {
                ok_c = false;
                break;
            };
            if !bits_ok(&c_idx) {
                ok_c = false;
                break;
            }
            s_cofs.push(c_idx);
        }
        if !ok_c {
            continue;
        }
        let Some((rem, red_cofs)) = reduce_with_cofactors(&s_poly, &basis, limits) else {
            continue;
        };
        if rem.is_zero() || rem.degree() > 24 || !bits_ok(&rem) {
            continue;
        }
        let mut final_cofs = Vec::with_capacity(k);
        for idx in 0..k {
            let Ok(fc) = s_cofs[idx].sub(&red_cofs[idx], limits) else {
                ok_c = false;
                break;
            };
            final_cofs.push(fc);
        }
        if !ok_c {
            continue;
        }
        let new_idx = basis.len();
        basis.push((rem, final_cofs));
        for prev in 0..new_idx {
            pairs.push((prev, new_idx));
        }
        if let Some((t_rem, t_cofs)) = reduce_with_cofactors(target, &basis, limits)
            && t_rem.is_zero()
        {
            return Some(
                t_cofs
                    .into_iter()
                    .enumerate()
                    .filter(|(_, h)| !h.is_zero())
                    .map(|(gi, h)| (h.to_expr(), eq_polys[gi].1))
                    .collect(),
            );
        }
    }
    None
}

/// Bounded polynomial ideal-membership solver (`deg <= max_deg`, with 1/2-var Euclidean/Gröbner
/// reduction up to degree 36):
/// searches for polynomials `H_i` such that `sum_i H_i * E_i == target`, returning
/// `Vec<(H_i.to_expr(), step_id_i)>`.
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
    // Fast exact polynomial division up to degree 36 (handles high-degree univariate
    // cube-root equalities like `r^(1/3) + 1/r^(1/3) = 3 |- r^3 + 1/r^3 = 5778`, deg 18!).
    for (ep, es) in eq_polys {
        if !ep.is_zero()
            && target.degree() <= 36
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

    // 1-var exact extended Euclidean GCD up to degree 36 (`< 0.2 ms`).
    if active_vars.len() == 1
        && let Some(res) = solve_univariate_euclid_deg36(eq_polys, target, &active_vars[0], limits)
    {
        return Some(res);
    }
    // 2-var bounded Gröbner reduction immediately when `target` exceeds the linear-system cap (`deg > 8`).
    if active_vars.len() == 2
        && target.degree() > 8
        && let Some(res) = solve_bivariate_groebner_deg36(
            eq_polys,
            target,
            &active_vars[0],
            &active_vars[1],
            limits,
        )
    {
        return Some(res);
    }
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
    // Fallback: 2-var bounded Gröbner reduction for low-degree targets needing higher-degree S-polynomials.
    if active_vars.len() == 2
        && target.degree() <= 8
        && let Some(res) = solve_bivariate_groebner_deg36(
            eq_polys,
            target,
            &active_vars[0],
            &active_vars[1],
            limits,
        )
    {
        return Some(res);
    }
    None
}

/// Factor a positive integer `n >= 1` (`n <= 1_000_000`) into its exact prime exponent vector
/// `BTreeMap<prime, exponent>` (e.g. `12 -> {2: 2, 3: 1}`, `1000 -> {2: 3, 5: 3}`, `1 -> {}`).
fn factor_prime_vec(mut n: i64) -> Option<BTreeMap<i64, i64>> {
    if !(1..=1_000_000).contains(&n) {
        return None;
    }
    let mut out = BTreeMap::new();
    let mut p = 2i64;
    while p * p <= n {
        if n % p == 0 {
            let mut k = 0i64;
            while n % p == 0 {
                n /= p;
                k += 1;
            }
            out.insert(p, k);
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if n > 1 {
        out.insert(n, 1);
    }
    Some(out)
}

/// Factor a positive rational `r = num / den > 0` into a signed prime exponent vector
/// (`num` contributes `+k`, `den` contributes `-k`).
fn factor_rational_prime_vec(r: &BigRational) -> Option<BTreeMap<i64, i64>> {
    if !r.is_positive() {
        return None;
    }
    let num = r.numer().to_i64()?;
    let den = r.denom().to_i64()?;
    let mut vec = factor_prime_vec(num)?;
    for (p, k) in factor_prime_vec(den)? {
        let entry = vec.entry(p).or_insert(0);
        *entry -= k;
        if *entry == 0 {
            vec.remove(&p);
        }
    }
    Some(vec)
}

/// Add or subtract two prime-exponent polynomial vectors `a ± b`.
fn combine_prime_poly_vecs(
    mut a: BTreeMap<i64, Poly>,
    b: BTreeMap<i64, Poly>,
    sub: bool,
    limits: PolyLimits,
) -> Option<BTreeMap<i64, Poly>> {
    for (p, bp) in b {
        let entry = a.entry(p).or_insert_with(Poly::zero);
        *entry = if sub {
            entry.sub(&bp, limits).ok()?
        } else {
            entry.add(&bp, limits).ok()?
        };
        if entry.is_zero() {
            a.remove(&p);
        }
    }
    Some(a)
}

/// Extract prime-base exponent vector `prod_p p^{E_p(vars)}` for products/quotients/powers of
/// positive rational bases and bound exponential variables (e.g. `p = 2^m`, `12^(m*n)`,
/// `(11^(1/4))^(3*x - 3)`).
fn extract_exp_prime_vec(
    e: &Expr,
    var_vecs: &BTreeMap<String, BTreeMap<i64, Poly>>,
    limits: PolyLimits,
) -> Option<BTreeMap<i64, Poly>> {
    match e {
        Expr::Num(r) => {
            let pv = factor_rational_prime_vec(r)?;
            Some(
                pv.into_iter()
                    .map(|(p, k)| (p, Poly::constant(BigRational::from_integer(k.into()))))
                    .collect(),
            )
        }
        Expr::Var(v) => var_vecs.get(v).cloned(),
        Expr::Pow(base, exp) => {
            let bv = extract_exp_prime_vec(base, var_vecs, limits)?;
            let ep = Poly::from_expr(exp, limits).ok()?;
            let mut out = BTreeMap::new();
            for (p, bp) in bv {
                let prod = bp.mul(&ep, limits).ok()?;
                if !prod.is_zero() {
                    out.insert(p, prod);
                }
            }
            Some(out)
        }
        Expr::Mul(a, b) => {
            let va = extract_exp_prime_vec(a, var_vecs, limits)?;
            let vb = extract_exp_prime_vec(b, var_vecs, limits)?;
            combine_prime_poly_vecs(va, vb, false, limits)
        }
        Expr::Div(a, b) => {
            let va = extract_exp_prime_vec(a, var_vecs, limits)?;
            let vb = extract_exp_prime_vec(b, var_vecs, limits)?;
            combine_prime_poly_vecs(va, vb, true, limits)
        }
        _ => None,
    }
}

/// Try proving a prime-base exponential equality (`10^x * 100^(2*x) = 1000^5`,
/// `p = 2^m, q = 3^n |- p^(2*n) * q^m = 12^(m*n)`, etc.) by factoring positive rational bases
/// into prime exponent vectors and checking whether the resulting kernel-verified `fixed_power_goal`
/// yields an accepted L0 certificate.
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

    // Collect variable exponential bindings `v = prod_p p^{E_p}` from equality assumptions.
    let mut var_vecs: BTreeMap<String, BTreeMap<i64, Poly>> = BTreeMap::new();
    for _ in 0..4 {
        let before = var_vecs.len();
        for a in problem.assumptions.iter().filter(|a| a.op == RelOp::Eq) {
            for (l, r) in [(&a.lhs, &a.rhs), (&a.rhs, &a.lhs)] {
                if let Expr::Var(v) = l
                    && !var_vecs.contains_key(v)
                    && let Some(pv) = extract_exp_prime_vec(r, &var_vecs, limits)
                {
                    var_vecs.insert(v.clone(), pv);
                }
            }
        }
        if var_vecs.len() == before {
            break;
        }
    }

    // Check if the goal itself reduces to matching prime-exponent vectors `E_p(lhs) == E_p(rhs)`
    // and replays via `fixed_power_goal` + `problem.check_proof`.
    if let (Some(vl), Some(vr)) = (
        extract_exp_prime_vec(&problem.goal.lhs, &var_vecs, limits),
        extract_exp_prime_vec(&problem.goal.rhs, &var_vecs, limits),
    ) && vl == vr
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
    // Fast bailout on variable-exponent equalities (unsupported by L0 verifier after constant-base check).
    let has_var_exp = |e: &Expr| -> bool {
        fn walk(ex: &Expr) -> bool {
            match ex {
                Expr::Pow(a, b) => !b.free_vars().is_empty() || walk(a) || walk(b),
                Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
                    walk(a) || walk(b)
                }
                Expr::Neg(a) => walk(a),
                Expr::Call(_, args) => args.iter().any(walk),
                _ => false,
            }
        }
        walk(e)
    };
    if has_var_exp(&problem.goal.lhs)
        || has_var_exp(&problem.goal.rhs)
        || problem
            .assumptions
            .iter()
            .any(|a| has_var_exp(&a.lhs) || has_var_exp(&a.rhs))
    {
        return None;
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

    // Pure-L0 Positive-Sum Square Equality (`A + B > 0, A^2 - B^2 == 0 (mod eqs) |- A = B`):
    // proves radical identities like `A = B` via `DivPosFactor` on `(A + B)*(A - B) = 0`!
    if let (Ok(a_p), Ok(b_p)) = (gn1.mul(&gd2, limits), gn2.mul(&gd1, limits))
        && let Ok(ab_sum) = a_p.add(&b_p, limits)
        && let Some(sum_pos) = builder.prove_pos(&ab_sum.to_expr())
        && let Ok(sq_diff) = a_p
            .pow(2, limits)
            .and_then(|a2| b_p.pow(2, limits).and_then(|b2| a2.sub(&b2, limits)))
        && let Some(ideal_sq) = solve_poly_ideal_membership(&eq_polys, &sq_diff, 8, limits)
    {
        let sq_zero = builder.push_step(L0Rule::PolyIdentity {
            target: sq_diff.to_expr(),
            base: None,
            ideal_terms: ideal_sq,
        });
        let ab_eq = builder.push_step(L0Rule::DivPosFactor {
            product_step: sq_zero,
            pos_factor_step: sum_pos,
            quotient: a_p.sub(&b_p, limits).ok()?.to_expr(),
        });
        let concl = builder.push_step(L0Rule::PolyIdentity {
            target: target.to_expr(),
            base: Some(ab_eq),
            ideal_terms: vec![],
        });
        let cert = builder.finish(concl);
        if problem.check_proof(&cert, limits).is_ok() {
            return Some(cert);
        }
    }

    // Binomial monomial elimination (`c1*m1 + c2*m2 = 0` and `d1*m3 + d2*m4 = 0` sharing a
    // monomial factor like `b^3` in `27*a^2*b^3 - 32 = 0` and `4*a - 27*b^3 = 0` -> `108*a^3 - 864 = 0`!).
    {
        let cur_n = eq_polys.len();
        'binom_outer: for i in 0..cur_n {
            if eq_polys[i].0.num_terms() != 2 {
                continue;
            }
            for j in (i + 1)..cur_n {
                if eq_polys.len() >= 18 {
                    break 'binom_outer;
                }
                if eq_polys[j].0.num_terms() != 2 {
                    continue;
                }
                let (p1, s1) = eq_polys[i].clone();
                let (p2, s2) = eq_polys[j].clone();
                let t1: Vec<(expr::Monomial, BigRational)> = p1
                    .terms()
                    .iter()
                    .map(|(m, c)| (m.clone(), c.clone()))
                    .collect();
                let t2: Vec<(expr::Monomial, BigRational)> = p2
                    .terms()
                    .iter()
                    .map(|(m, c)| (m.clone(), c.clone()))
                    .collect();
                for (m1, c1) in &t1 {
                    for (m2, c2) in &t2 {
                        // Check if `m2` divides `m1` (with `m2 != 1`, `m1 != m2`) or vice versa.
                        let (big_m, big_c, big_p, big_s, sm_m, sm_c, sm_p, sm_s) = if m2.degree()
                            > 0
                            && m2
                                .powers()
                                .iter()
                                .all(|(v, &e)| m1.powers().get(v).copied().unwrap_or(0) >= e)
                        {
                            (m1, c1, &p1, s1, m2, c2, &p2, s2)
                        } else if m1.degree() > 0
                            && m1
                                .powers()
                                .iter()
                                .all(|(v, &e)| m2.powers().get(v).copied().unwrap_or(0) >= e)
                        {
                            (m2, c2, &p2, s2, m1, c1, &p1, s1)
                        } else {
                            continue;
                        };
                        let mut q_p = Poly::constant(-big_c / sm_c);
                        let mut ok_q = true;
                        for (v, &e) in big_m.powers() {
                            let se = sm_m.powers().get(v).copied().unwrap_or(0);
                            if e > se {
                                if let Ok(vp) = Poly::var(v).pow(e - se, limits)
                                    && let Ok(nq) = q_p.mul(&vp, limits)
                                {
                                    q_p = nq;
                                } else {
                                    ok_q = false;
                                    break;
                                }
                            }
                        }
                        if !ok_q {
                            continue;
                        }
                        if let Ok(comb) = big_p.add(&q_p.mul(sm_p, limits).ok()?, limits)
                            && !comb.is_zero()
                            && comb.degree() <= 6
                            && !eq_polys.iter().any(|(ep, _)| *ep == comb)
                        {
                            let new_s = builder.push_step(L0Rule::PolyIdentity {
                                target: comb.to_expr(),
                                base: None,
                                ideal_terms: vec![(Expr::int(1), big_s), (q_p.to_expr(), sm_s)],
                            });
                            eq_polys.push((comb, new_s));
                        }
                    }
                }
            }
        }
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
        // 1. Pairwise elimination of a shared linear variable (with arbitrary rational coefficients,
        //    e.g. `b - a^2 - 4a - 6 = 0` and `2*b - a^2 - 2a - 12 = 0` -> `2*p1 - p2 = -a^2 - 6a = 0`)
        //    plus `p1 ± p2` for positive-factor cancellation!
        let lin_var_coeff = |p: &Poly, var: &str| -> Option<BigRational> {
            let mut coeff: Option<BigRational> = None;
            for (m, c) in p.terms() {
                let e = m.powers().get(var).copied().unwrap_or(0);
                if e > 1 || (e == 1 && m.degree() > 1) {
                    return None;
                }
                if e == 1 {
                    coeff = Some(c.clone());
                }
            }
            coeff
        };
        for i in 0..cur_len {
            for j in (i + 1)..cur_len {
                if eq_polys.len() >= 18 {
                    break;
                }
                let (p1, s1) = eq_polys[i].clone();
                let (p2, s2) = eq_polys[j].clone();
                let mut pairs_c: Vec<(BigRational, BigRational)> = vec![
                    (BigRational::one(), -BigRational::one()),
                    (BigRational::one(), BigRational::one()),
                ];
                let vars1 = p1.to_expr().free_vars();
                let vars2 = p2.to_expr().free_vars();
                for v in vars1.intersection(&vars2) {
                    if let (Some(c1), Some(c2)) = (lin_var_coeff(&p1, v), lin_var_coeff(&p2, v))
                        && !c1.is_zero()
                        && !c2.is_zero()
                    {
                        let pair = (c2, -c1);
                        if !pairs_c.contains(&pair) {
                            pairs_c.push(pair);
                        }
                    }
                }
                for (a_c, b_c) in pairs_c {
                    let comb_opt = p1.scale(&a_c).add(&p2.scale(&b_c), limits).ok();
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
                                ideal_terms: vec![
                                    (Expr::Num(a_c.clone()), s1),
                                    (Expr::Num(b_c.clone()), s2),
                                ],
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
                    if comb.to_expr().free_vars().len() < vars1.len().max(vars2.len())
                        && seen_eq.insert(comb.clone())
                    {
                        let comb_s = builder.push_step(L0Rule::PolyIdentity {
                            target: comb.to_expr(),
                            base: None,
                            ideal_terms: vec![
                                (Expr::Num(a_c.clone()), s1),
                                (Expr::Num(b_c.clone()), s2),
                            ],
                        });
                        eq_polys.push((comb, comb_s));
                        added = true;
                    }
                }
            }
        }
        // 2. For lifted degree-3 radical variables (and problem variables when a degree >= 3
        //    equation is present, e.g. `a^2*b^3 = 32/27, a/b^3 = 27/4`), check if `u^3 - c^3 = 0`
        //    for small positive rationals `c`, and cancel `(u + c/2)^2 + 3*c^2/4 > 0` via `DivPosFactor`!
        let mut cube_vars: Vec<String> = builder
            .radical_lifts
            .iter()
            .filter(|rl| rl.degree == 3)
            .map(|rl| rl.var.clone())
            .collect();
        let has_high_deg_eq = eq_polys.iter().any(|(p, _)| p.degree() >= 3);
        if has_high_deg_eq && problem.variables.len() <= 3 {
            for v in &problem.variables {
                if !cube_vars.contains(v) {
                    cube_vars.push(v.clone());
                }
            }
        }
        let mut c_cands: Vec<BigRational> = Vec::new();
        for c_int in 1..=12i64 {
            c_cands.push(BigRational::from_integer(BigInt::from(c_int)));
        }
        if has_high_deg_eq {
            for q in 2..=3i64 {
                for p in 1..=8i64 {
                    let r = BigRational::new(BigInt::from(p), BigInt::from(q));
                    if !c_cands.contains(&r) {
                        c_cands.push(r);
                    }
                }
            }
        }
        for u in cube_vars {
            if crate::search::deadline_exceeded() {
                break;
            }
            for c_rat in &c_cands {
                if crate::search::deadline_exceeded() {
                    break;
                }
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
                    .and_then(|u3| u3.sub(&Poly::constant(c_rat * c_rat * c_rat), limits))
                else {
                    continue;
                };
                let deg_cap = if has_high_deg_eq && problem.variables.len() <= 2 {
                    6
                } else {
                    4
                };
                if let Some(ideal) =
                    solve_poly_ideal_membership(&eq_polys, &u3_minus_c3, deg_cap, limits)
                {
                    let prod_s = builder.push_step(L0Rule::PolyIdentity {
                        target: u3_minus_c3.to_expr(),
                        base: None,
                        ideal_terms: ideal,
                    });
                    // `u^2 + c*u + c^2 = (u + c/2)^2 + 3*c^2/4 > 0`.
                    let half_c = c_rat / BigRational::from_integer(2.into());
                    let sq_part = builder.push_step(L0Rule::SquareNonNeg(Expr::mk_add(
                        Expr::Var(u.clone()),
                        Expr::Num(half_c),
                    )));
                    let rem_pos = builder.push_step(L0Rule::ConstPos(
                        BigRational::new(3.into(), 4.into()) * c_rat * c_rat,
                    ));
                    let q_sum = builder.push_step(L0Rule::AddNonNeg(sq_part, rem_pos));
                    let q_poly = Poly::var(&u)
                        .pow(2, limits)
                        .ok()?
                        .add(&Poly::var(&u).scale(c_rat), limits)
                        .ok()?
                        .add(&Poly::constant(c_rat * c_rat), limits)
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

    // Helper: try ideal membership first on the target-variable-only subset of `eq_polys`
    // (dropping already-eliminated variables like `b, d` in `minif2f_mathd_algebra_421`),
    // then on the full `eq_polys`.
    let try_ideal_with_subset = |tgt: &Poly, deg_cap: u32| -> Option<Vec<(Expr, usize)>> {
        let tgt_vars: BTreeSet<String> = tgt
            .terms()
            .keys()
            .flat_map(|m| m.powers().keys().cloned())
            .collect();
        let sub_eqs: Vec<(Poly, usize)> = eq_polys
            .iter()
            .filter(|(p, _)| {
                p.terms()
                    .keys()
                    .all(|m| m.powers().keys().all(|v| tgt_vars.contains(v)))
            })
            .cloned()
            .collect();
        if !sub_eqs.is_empty()
            && sub_eqs.len() < eq_polys.len()
            && let Some(res) = solve_poly_ideal_membership(&sub_eqs, tgt, deg_cap, limits)
        {
            return Some(res);
        }
        solve_poly_ideal_membership(&eq_polys, tgt, deg_cap, limits)
    };

    // 1. Direct bounded polynomial ideal membership (`deg <= 8`, 1/2-var up to deg 36).
    if let Some(ideal_terms) = try_ideal_with_subset(&target, 8) {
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
        if let Some(ideal_terms) = try_ideal_with_subset(&boosted, 8) {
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
