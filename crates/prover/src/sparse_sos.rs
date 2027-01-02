//! Stage 5B: Scalable Pure-L0 Sparse & Symmetry-Reduced SOS Engines.
//!
//! 1. `prove_via_highvar_quadratic_sos`: direct exact rational LDL^T and constrained
//!    quadratic SDP for degree-2 polynomials in up to 16 variables (basis size <= 17).
//! 2. `prove_via_chordal_sos`: shared-variable chordal clique decomposition (min-degree
//!    triangulation -> maximal cliques) with joint global affine coefficient matching
//!    and exact rational LDL^T recovery.
//! 3. `prove_via_symmetry_sos`: exact S_n / C_n permutation-orbit constrained SOS
//!    preserving all nontrivial representation components (never restricting to invariant
//!    squares) and cross-block multiplier orbits, recovering exact rational Gram matrices
//!    in the original monomial basis.
//!
//! All three engines emit standard pure-L0 `PolyIdentity` + `SquareNonNeg` certificates
//! independently verified by `verify::verify_proof` (zero kernel axiom changes).

use crate::sos::{
    WeightBlock, emit_sos_steps, extract_exact_rational_sos, gen_monomials,
    prove_domain_obligation, rational_ldlt, solve_sdp, solve_weighted_sos, strip_lcm_excess_factor,
};
use clarabel::solver::SupportedConeT;
use expr::{Monomial, Poly, PolyLimits, RelOp};
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proof::CertBuilder;
use std::collections::{BTreeMap, BTreeSet};
use verify::{L0Rule, Problem, ProofCert, verify_proof};

const MAX_SPARSE_VARS: usize = 16;
const MAX_CLIQUES: usize = 12;
const MAX_CLIQUE_VARS: usize = 5;
const MAX_BASIS_PER_BLOCK: usize = 128;
const MAX_TOTAL_GRAM_ENTRIES: usize = 50_000;

/// Lowered polynomial target with optional LCM-stripped positive denominator factor.
pub(crate) struct LoweredPolyTarget {
    pub(crate) builder: CertBuilder,
    pub(crate) target: Poly,
    pub(crate) raw_target: Poly,
    pub(crate) stripped_pos: Option<usize>,
    pub(crate) all_vars: Vec<String>,
    pub(crate) is_strict: bool,
}

fn wrap_stripped_concl(
    builder: &mut CertBuilder,
    concl: usize,
    raw_target: &Poly,
    stripped_pos: Option<usize>,
    is_strict: bool,
) -> usize {
    let Some(pos_s) = stripped_pos else {
        return concl;
    };
    let mul_s = if is_strict {
        builder.push_step(L0Rule::MulPos(concl, pos_s))
    } else {
        builder.push_step(L0Rule::MulNonNeg(concl, pos_s))
    };
    builder.push_step(L0Rule::PolyIdentity {
        target: raw_target.to_expr(),
        base: Some(mul_s),
        ideal_terms: vec![],
    })
}

/// Lower a real inequality problem to its cleared polynomial target and seeded `CertBuilder`
/// without homogenization, using depth-1 domain guard escalation.
pub(crate) fn lower_poly_target(
    problem: &Problem,
    limits: PolyLimits,
) -> Option<(CertBuilder, Poly, Vec<String>, bool)> {
    let lowered = lower_poly_target_raw(problem, limits, false)?;
    Some((
        lowered.builder,
        lowered.target,
        lowered.all_vars,
        lowered.is_strict,
    ))
}

fn lower_poly_target_lcm(problem: &Problem, limits: PolyLimits) -> Option<LoweredPolyTarget> {
    lower_poly_target_raw(problem, limits, true)
}

fn lower_poly_target_raw(
    problem: &Problem,
    limits: PolyLimits,
    use_lcm: bool,
) -> Option<LoweredPolyTarget> {
    if !matches!(
        problem.goal.op,
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt
    ) {
        return None;
    }
    if problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
        || problem.goal.lhs.has_abs()
        || problem.goal.rhs.has_abs()
    {
        return None;
    }
    let mut guard_budget = 8usize;
    let mut guard_helper = |obligation: &proof::DomainObligation| {
        prove_domain_obligation(obligation, &mut guard_budget, limits)
    };
    let (mut builder, lifted_lhs, lifted_rhs) =
        proof::lift_roots_with(problem, limits, true, &mut guard_helper)?;
    if lifted_lhs.has_radicals() || lifted_rhs.has_radicals() {
        return None;
    }
    let mut all_vars = problem.variables.clone();
    all_vars.extend(builder.radical_lifts.iter().map(|r| r.var.clone()));
    if all_vars.is_empty() || all_vars.len() > MAX_SPARSE_VARS {
        return None;
    }
    if !builder.guard_all_denominators_with(problem, &lifted_lhs, &mut guard_helper)
        || !builder.guard_all_denominators_with(problem, &lifted_rhs, &mut guard_helper)
    {
        return None;
    }
    let (n1, d1) = Poly::rational_from_expr(&lifted_lhs, limits).ok()?;
    let (n2, d2) = Poly::rational_from_expr(&lifted_rhs, limits).ok()?;
    let neg_denom = builder.negative_product(&d1, &d2).unwrap_or(false);
    let raw_diff = n1
        .mul(&d2, limits)
        .ok()?
        .sub(&n2.mul(&d1, limits).ok()?, limits)
        .ok()?;
    let raw_target = if matches!(problem.goal.op, RelOp::Le | RelOp::Lt) ^ neg_denom {
        raw_diff.neg()
    } else {
        raw_diff
    };
    let (target, stripped_pos) = if use_lcm {
        strip_lcm_excess_factor(
            &mut builder,
            &lifted_lhs,
            &lifted_rhs,
            &d1,
            &d2,
            &raw_target,
            limits,
        )
    } else {
        (raw_target.clone(), None)
    };
    let is_strict = matches!(problem.goal.op, RelOp::Gt | RelOp::Lt);
    Some(LoweredPolyTarget {
        builder,
        target,
        raw_target,
        stripped_pos,
        all_vars,
        is_strict,
    })
}

/// Build the unique symmetric rational Gram matrix for a degree-2 polynomial over `basis = [1, x_1, ..., x_n]`.
pub(crate) fn quadratic_gram_matrix(
    target: &Poly,
    basis: &[Monomial],
) -> Option<Vec<Vec<BigRational>>> {
    let m = basis.len();
    let half = BigRational::new(1.into(), 2.into());
    let mut q = vec![vec![BigRational::zero(); m]; m];
    let mut idx = BTreeMap::new();
    for (i, mon) in basis.iter().enumerate() {
        idx.insert(mon.clone(), i);
    }
    for (mon, coeff) in target.terms() {
        if mon.degree() > 2 {
            return None;
        }
        if mon.is_one() {
            let i0 = *idx.get(&Monomial::one())?;
            q[i0][i0] += coeff;
        } else if mon.degree() == 1 {
            let i0 = *idx.get(&Monomial::one())?;
            let i1 = *idx.get(mon)?;
            let h = coeff * &half;
            q[i0][i1] += &h;
            q[i1][i0] += h;
        } else {
            let powers: Vec<(&String, u32)> = mon.powers().iter().map(|(v, &e)| (v, e)).collect();
            if powers.len() == 1 && powers[0].1 == 2 {
                let i = *idx.get(&Monomial::var(powers[0].0))?;
                q[i][i] += coeff;
            } else if powers.len() == 2 && powers[0].1 == 1 && powers[1].1 == 1 {
                let i = *idx.get(&Monomial::var(powers[0].0))?;
                let j = *idx.get(&Monomial::var(powers[1].0))?;
                let h = coeff * &half;
                q[i][j] += &h;
                q[j][i] += h;
            } else {
                return None;
            }
        }
    }
    Some(q)
}

/// Stage 5B.1a: High-variable degree-2 exact LDL^T & constrained quadratic SOS (`n <= 16`).
pub fn prove_via_highvar_quadratic_sos(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let LoweredPolyTarget {
        mut builder,
        target,
        raw_target,
        stripped_pos,
        all_vars,
        is_strict,
    } = lower_poly_target_lcm(problem, limits)?;
    if target.degree() != 2 || target.is_zero() || all_vars.len() <= 6 {
        return None;
    }
    let min_deg = if target.is_homogeneous() == Some(2) {
        1
    } else {
        0
    };
    let basis = gen_monomials(&all_vars, min_deg, 1);
    if basis.is_empty() || basis.len() > MAX_BASIS_PER_BLOCK {
        return None;
    }

    // Fast path 1: direct exact rational pivoted LDL^T (no SDP needed for unconstrained PSD quadratics!).
    if !is_strict
        && builder.eq_steps.is_empty()
        && let Some(q_mat) = quadratic_gram_matrix(&target, &basis)
        && let Some(terms) = rational_ldlt(&q_mat, &basis, limits)
    {
        let strict_set = BTreeSet::new();
        let concl = emit_sos_steps(
            &mut builder.steps,
            &target,
            vec![(None, terms)],
            vec![],
            &strict_set,
        );
        let concl = wrap_stripped_concl(&mut builder, concl, &raw_target, stripped_pos, is_strict);
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }

    // Path 2: constrained degree-2 SDP with scalar (1x1) linear and pairwise-product inequality weights.
    let mut weights = vec![WeightBlock {
        poly: Poly::one(),
        step_id: None,
        basis: basis.clone(),
    }];
    let unit_basis = vec![Monomial::one()];
    let mut linear_nonneg: Vec<(Poly, usize)> = Vec::new();
    let mut strict_steps: BTreeSet<usize> = BTreeSet::new();

    for (p, &id) in &builder.nonneg_steps {
        if p.degree() == 1 || p.degree() == 2 {
            if builder.pos_steps.get(p) == Some(&id) {
                strict_steps.insert(id);
            }
            weights.push(WeightBlock {
                poly: p.clone(),
                step_id: Some(id),
                basis: unit_basis.clone(),
            });
            if p.degree() == 1 && linear_nonneg.len() < 24 {
                linear_nonneg.push((p.clone(), id));
            }
        }
    }

    // Add pairwise products `g_i * g_j >= 0` of degree-1 inequalities (capped at 64).
    let mut prod_count = 0usize;
    'outer: for i in 0..linear_nonneg.len() {
        for j in (i + 1)..linear_nonneg.len() {
            if prod_count >= 64 {
                break 'outer;
            }
            let (ref pi, idi) = linear_nonneg[i];
            let (ref pj, idj) = linear_nonneg[j];
            // Only add products whose variables share at least one monomial in target or complement.
            if let Ok(prod) = pi.mul(pj, limits)
                && prod.degree() <= 2
            {
                let step_id = if strict_steps.contains(&idi) && strict_steps.contains(&idj) {
                    let s = builder.push_step(L0Rule::MulPos(idi, idj));
                    strict_steps.insert(s);
                    s
                } else {
                    builder.push_step(L0Rule::MulNonNeg(idi, idj))
                };
                weights.push(WeightBlock {
                    poly: prod,
                    step_id: Some(step_id),
                    basis: unit_basis.clone(),
                });
                prod_count += 1;
            }
        }
    }

    let eq_constraints: Vec<(Poly, usize)> = builder
        .eq_steps
        .iter()
        .filter(|(p, _)| p.degree() <= 2)
        .map(|(p, &id)| (p.clone(), id))
        .collect();

    let (sos_blocks, eq_mults) =
        solve_weighted_sos(&target, 2, &weights, &eq_constraints, &all_vars, limits)?;
    let concl = emit_sos_steps(
        &mut builder.steps,
        &target,
        sos_blocks,
        eq_mults,
        &strict_steps,
    );
    let concl = wrap_stripped_concl(&mut builder, concl, &raw_target, stripped_pos, is_strict);
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Compute maximal cliques via min-degree chordal triangulation of the variable co-occurrence graph.
pub(crate) fn chordal_cliques(vars: &[String], polys: &[&Poly]) -> Option<Vec<Vec<String>>> {
    let n = vars.len();
    if !(3..=MAX_SPARSE_VARS).contains(&n) {
        return None;
    }
    let var_idx: BTreeMap<&str, usize> = vars
        .iter()
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for p in polys {
        for m in p.terms().keys() {
            let m_vars: Vec<usize> = m
                .powers()
                .keys()
                .filter_map(|v| var_idx.get(v.as_str()).copied())
                .collect();
            for i in 0..m_vars.len() {
                for j in (i + 1)..m_vars.len() {
                    adj[m_vars[i]].insert(m_vars[j]);
                    adj[m_vars[j]].insert(m_vars[i]);
                }
            }
        }
    }

    // Min-degree elimination ordering to form chordal cliques.
    let mut remaining: BTreeSet<usize> = (0..n).collect();
    let mut raw_cliques: Vec<BTreeSet<usize>> = Vec::new();
    while !remaining.is_empty() {
        let &v = remaining.iter().min_by_key(|&&u| (adj[u].len(), u))?;
        let neighbors: Vec<usize> = adj[v].iter().copied().collect();
        let mut clique: BTreeSet<usize> = neighbors.iter().copied().collect();
        clique.insert(v);
        if clique.len() > MAX_CLIQUE_VARS {
            return None;
        }
        raw_cliques.push(clique);
        // Add fill edges between all neighbors of `v`, then remove `v`.
        for i in 0..neighbors.len() {
            for j in (i + 1)..neighbors.len() {
                adj[neighbors[i]].insert(neighbors[j]);
                adj[neighbors[j]].insert(neighbors[i]);
            }
            adj[neighbors[i]].remove(&v);
        }
        adj[v].clear();
        remaining.remove(&v);
    }

    // Filter to maximal cliques (drop any clique strictly contained in another).
    let mut maximal: Vec<BTreeSet<usize>> = Vec::new();
    for c in raw_cliques {
        if maximal.iter().any(|m| c.is_subset(m)) {
            continue;
        }
        maximal.retain(|m| !m.is_subset(&c));
        maximal.push(c);
    }
    if maximal.len() < 2 || maximal.len() > MAX_CLIQUES {
        return None;
    }
    let out: Vec<Vec<String>> = maximal
        .into_iter()
        .map(|c| c.into_iter().map(|i| vars[i].clone()).collect())
        .collect();
    Some(out)
}

/// Stage 5B.1b: Shared-Variable Chordal / Correlative Sparsity SOS.
/// Splits overlapping variable cliques into smaller PSD Gram blocks coupled via joint
/// global affine coefficient matching in a single Clarabel SDP, then recovers exact
/// rational LDL^T factors per block into a pure-L0 certificate.
pub fn prove_via_chordal_sos(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    let LoweredPolyTarget {
        mut builder,
        target,
        raw_target,
        stripped_pos,
        all_vars,
        is_strict,
    } = lower_poly_target_lcm(problem, limits)?;
    let deg = target.degree();
    if deg == 0 || deg > 6 || !deg.is_multiple_of(2) || target.is_zero() {
        return None;
    }
    if is_strict || all_vars.len() < 3 || all_vars.len() > MAX_SPARSE_VARS {
        return None;
    }

    // Collect active polynomial constraints to include in variable co-occurrence graph.
    let eq_constraints: Vec<(Poly, usize)> = builder
        .eq_steps
        .iter()
        .filter(|(p, _)| p.degree() <= deg)
        .map(|(p, &id)| (p.clone(), id))
        .collect();
    let mut graph_polys: Vec<&Poly> = vec![&target];
    for (p, _) in &eq_constraints {
        graph_polys.push(p);
    }

    let cliques = chordal_cliques(&all_vars, &graph_polys)?;
    let half_deg = deg / 2;
    let is_homog = target.is_homogeneous() == Some(deg);
    let min_deg = if is_homog { half_deg } else { 0 };

    let mut weights: Vec<WeightBlock> = Vec::new();
    let mut total_gram_entries = 0usize;
    let mut clique_sets: Vec<BTreeSet<String>> = Vec::new();
    for c_vars in &cliques {
        let basis = gen_monomials(c_vars, min_deg, half_deg);
        if basis.is_empty() || basis.len() > MAX_BASIS_PER_BLOCK {
            return None;
        }
        let entries = basis.len() * (basis.len() + 1) / 2;
        total_gram_entries = total_gram_entries.saturating_add(entries);
        if total_gram_entries > MAX_TOTAL_GRAM_ENTRIES {
            return None;
        }
        weights.push(WeightBlock {
            poly: Poly::one(),
            step_id: None,
            basis,
        });
        clique_sets.push(c_vars.iter().cloned().collect());
    }

    // Attach clique-supported inequality multiplier blocks (`vars(g) subseteq C_i`).
    let mut strict_steps: BTreeSet<usize> = BTreeSet::new();
    for (g, &id) in &builder.nonneg_steps {
        let gd = g.degree();
        if gd == 0 || gd > deg {
            continue;
        }
        let g_vars: BTreeSet<String> = g.to_expr().free_vars();
        let Some(ci) = clique_sets.iter().position(|cs| g_vars.is_subset(cs)) else {
            continue;
        };
        let mult_half = (deg - gd) / 2;
        let m_min = if is_homog && g.is_homogeneous() == Some(gd) && (deg - gd).is_multiple_of(2) {
            mult_half
        } else {
            0
        };
        let basis = gen_monomials(&cliques[ci], m_min, mult_half);
        if basis.is_empty() || basis.len() > MAX_BASIS_PER_BLOCK {
            continue;
        }
        let entries = basis.len() * (basis.len() + 1) / 2;
        if total_gram_entries + entries > MAX_TOTAL_GRAM_ENTRIES {
            continue;
        }
        total_gram_entries += entries;
        if builder.pos_steps.get(g) == Some(&id) {
            strict_steps.insert(id);
        }
        weights.push(WeightBlock {
            poly: g.clone(),
            step_id: Some(id),
            basis,
        });
    }

    let (sos_blocks, eq_mults) =
        solve_weighted_sos(&target, deg, &weights, &eq_constraints, &all_vars, limits)?;
    let concl = emit_sos_steps(
        &mut builder.steps,
        &target,
        sos_blocks,
        eq_mults,
        &strict_steps,
    );
    let concl = wrap_stripped_concl(&mut builder, concl, &raw_target, stripped_pos, is_strict);
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SymGroup {
    None,
    Cyclic,
    Symmetric,
    /// Simultaneous cyclic shift on two equal-length variable blocks `(a_0..a_{k-1}, b_0..b_{k-1})`.
    PairedCyclic,
    /// Simultaneous full symmetric group $S_k$ on two equal-length variable blocks.
    PairedSymmetric,
}

fn permute_monomial(m: &Monomial, perm: &BTreeMap<String, String>) -> Monomial {
    let mut powers = BTreeMap::new();
    for (v, &e) in m.powers() {
        let nv = perm.get(v).cloned().unwrap_or_else(|| v.clone());
        *powers.entry(nv).or_insert(0) += e;
    }
    Monomial::from_powers(powers)
}

fn permute_poly(p: &Poly, perm: &BTreeMap<String, String>) -> Poly {
    let mut terms = BTreeMap::new();
    for (m, c) in p.terms() {
        let pm = permute_monomial(m, perm);
        let entry = terms.entry(pm).or_insert_with(BigRational::zero);
        *entry += c;
    }
    Poly::from_terms(terms)
}

fn is_poly_invariant(p: &Poly, perm: &BTreeMap<String, String>) -> bool {
    permute_poly(p, perm) == *p
}

fn are_assumptions_invariant(
    problem: &Problem,
    perm: &BTreeMap<String, String>,
    limits: PolyLimits,
) -> bool {
    // Compare canonical multiset of `(RelOp, diff_poly)` so strictness and directions must match!
    let canon =
        |a: &expr::Relation, pmap: Option<&BTreeMap<String, String>>| -> Option<(RelOp, Poly)> {
            if a.lhs.has_radicals()
                || a.rhs.has_radicals()
                || !a.lhs.denominators().is_empty()
                || !a.rhs.denominators().is_empty()
            {
                return None;
            }
            let mut d = Poly::from_expr(&a.lhs, limits)
                .ok()?
                .sub(&Poly::from_expr(&a.rhs, limits).ok()?, limits)
                .ok()?;
            let op = match a.op {
                RelOp::Le => {
                    d = d.neg();
                    RelOp::Ge
                }
                RelOp::Lt => {
                    d = d.neg();
                    RelOp::Gt
                }
                other => other,
            };
            if let Some(m) = pmap {
                d = permute_poly(&d, m);
            }
            Some((op, d))
        };
    let mut orig: Vec<(RelOp, Poly)> = Vec::new();
    let mut mapped: Vec<(RelOp, Poly)> = Vec::new();
    for a in &problem.assumptions {
        let Some(c1) = canon(a, None) else {
            return false;
        };
        let Some(c2) = canon(a, Some(perm)) else {
            return false;
        };
        orig.push(c1);
        mapped.push(c2);
    }
    orig.sort_by(|a, b| {
        (a.0 as u8)
            .cmp(&(b.0 as u8))
            .then_with(|| a.1.to_expr().to_string().cmp(&b.1.to_expr().to_string()))
    });
    mapped.sort_by(|a, b| {
        (a.0 as u8)
            .cmp(&(b.0 as u8))
            .then_with(|| a.1.to_expr().to_string().cmp(&b.1.to_expr().to_string()))
    });
    orig == mapped
}

/// Detect exact permutation symmetry ($S_n$, $C_n$, $S_k^{\text{pair}}$, or $C_k^{\text{pair}}$)
/// of the entire SOS problem (target polynomial + assumption multiset including strictness).
pub(crate) fn detect_symmetry(
    problem: &Problem,
    target: &Poly,
    vars: &[String],
    limits: PolyLimits,
) -> SymGroup {
    let n = vars.len();
    if (2..=8).contains(&n) {
        let mut cycle = BTreeMap::new();
        for i in 0..n {
            cycle.insert(vars[i].clone(), vars[(i + 1) % n].clone());
        }
        if is_poly_invariant(target, &cycle) && are_assumptions_invariant(problem, &cycle, limits) {
            if n == 2 {
                return SymGroup::Symmetric;
            }
            let mut swap01 = BTreeMap::new();
            for v in vars {
                swap01.insert(v.clone(), v.clone());
            }
            swap01.insert(vars[0].clone(), vars[1].clone());
            swap01.insert(vars[1].clone(), vars[0].clone());
            return if is_poly_invariant(target, &swap01)
                && are_assumptions_invariant(problem, &swap01, limits)
            {
                SymGroup::Symmetric
            } else {
                SymGroup::Cyclic
            };
        }
    }
    // Paired-variable symmetry on two equal-length blocks `(vars[0..k], vars[k..2k])` (`k in 2..=6`).
    if (4..=12).contains(&n) && n.is_multiple_of(2) {
        let k = n / 2;
        let mut pair_cycle = BTreeMap::new();
        for i in 0..k {
            pair_cycle.insert(vars[i].clone(), vars[(i + 1) % k].clone());
            pair_cycle.insert(vars[k + i].clone(), vars[k + (i + 1) % k].clone());
        }
        if is_poly_invariant(target, &pair_cycle)
            && are_assumptions_invariant(problem, &pair_cycle, limits)
        {
            if k == 2 {
                return SymGroup::PairedSymmetric;
            }
            let mut pair_swap = BTreeMap::new();
            for v in vars {
                pair_swap.insert(v.clone(), v.clone());
            }
            pair_swap.insert(vars[0].clone(), vars[1].clone());
            pair_swap.insert(vars[1].clone(), vars[0].clone());
            pair_swap.insert(vars[k].clone(), vars[k + 1].clone());
            pair_swap.insert(vars[k + 1].clone(), vars[k].clone());
            return if is_poly_invariant(target, &pair_swap)
                && are_assumptions_invariant(problem, &pair_swap, limits)
            {
                SymGroup::PairedSymmetric
            } else {
                SymGroup::PairedCyclic
            };
        }
    }
    SymGroup::None
}

/// Generate the permutation group generators (cycle + optional swap01) as maps on `vars`.
fn group_generators(vars: &[String], group: SymGroup) -> Vec<BTreeMap<String, String>> {
    let n = vars.len();
    match group {
        SymGroup::PairedCyclic | SymGroup::PairedSymmetric => {
            let k = n / 2;
            let mut cycle = BTreeMap::new();
            for i in 0..k {
                cycle.insert(vars[i].clone(), vars[(i + 1) % k].clone());
                cycle.insert(vars[k + i].clone(), vars[k + (i + 1) % k].clone());
            }
            let mut gens = vec![cycle];
            if group == SymGroup::PairedSymmetric && k >= 2 {
                let mut swap01 = BTreeMap::new();
                for v in vars {
                    swap01.insert(v.clone(), v.clone());
                }
                swap01.insert(vars[0].clone(), vars[1].clone());
                swap01.insert(vars[1].clone(), vars[0].clone());
                swap01.insert(vars[k].clone(), vars[k + 1].clone());
                swap01.insert(vars[k + 1].clone(), vars[k].clone());
                gens.push(swap01);
            }
            gens
        }
        _ => {
            let mut cycle = BTreeMap::new();
            for i in 0..n {
                cycle.insert(vars[i].clone(), vars[(i + 1) % n].clone());
            }
            let mut gens = vec![cycle];
            if group == SymGroup::Symmetric && n >= 2 {
                let mut swap01 = BTreeMap::new();
                for v in vars {
                    swap01.insert(v.clone(), v.clone());
                }
                swap01.insert(vars[0].clone(), vars[1].clone());
                swap01.insert(vars[1].clone(), vars[0].clone());
                gens.push(swap01);
            }
            gens
        }
    }
}

/// Stage 5B.2: Symmetry-Reduced SOS via Rational Permutation-Orbit Constraints ($S_n$ and $C_n$).
/// Preserves ALL nontrivial representation components (e.g. `x - y` in `(x - y)^2`) by keeping
/// a group-stable monomial basis and tying Gram entries across orbits (`Q_{pi(i),pi(j)} = Q_{ij}`),
/// including across permuted multiplier blocks.
pub fn prove_via_symmetry_sos(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let _sub_guard =
        crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(1200));
    let LoweredPolyTarget {
        mut builder,
        target,
        raw_target,
        stripped_pos,
        all_vars,
        is_strict,
    } = lower_poly_target_lcm(problem, limits)?;
    if !builder.radical_lifts.is_empty() || is_strict || target.is_zero() {
        return None;
    }
    let deg = target.degree();
    let sym_max_deg = if all_vars.len() <= 3 && target.is_homogeneous().is_some() {
        12
    } else if all_vars.len() == 4 && target.is_homogeneous().is_some() {
        10
    } else {
        8
    };
    let is_homog = target.is_homogeneous() == Some(deg);
    if deg == 0 || deg > sym_max_deg {
        return None;
    }
    // Allow odd degrees when homogeneous (via odd-degree positive-orthant weights) or when
    // lifting to even `sos_deg = deg + 1` for compact inhomogeneous problems.
    let sos_deg = if deg.is_multiple_of(2) || is_homog {
        deg
    } else if all_vars.len() <= 4 && deg < sym_max_deg {
        deg + 1
    } else {
        return None;
    };
    let group = detect_symmetry(problem, &target, &all_vars, limits);
    if group == SymGroup::None {
        return None;
    }
    let gens = group_generators(&all_vars, group);
    let mut weights: Vec<WeightBlock> = Vec::new();
    let mut strict_steps: BTreeSet<usize> = BTreeSet::new();

    if !is_homog || sos_deg.is_multiple_of(2) {
        let half_deg = sos_deg / 2;
        let min_deg = if is_homog { half_deg } else { 0 };
        let base_basis = gen_monomials(&all_vars, min_deg, half_deg);
        if base_basis.is_empty() || base_basis.len() > MAX_BASIS_PER_BLOCK {
            return None;
        }
        weights.push(WeightBlock {
            poly: Poly::one(),
            step_id: None,
            basis: base_basis,
        });
    }

    // Collect symmetry-closed orbits of degree-1 nonneg assumptions (needed both as linear
    // weight blocks when `sos_deg - 1` matches parity and as generators for pairwise products).
    let mut lin_weights: Vec<(Poly, usize)> = Vec::new();
    if sos_deg >= 1 {
        let mut visited: BTreeSet<Poly> = BTreeSet::new();
        for (p, _) in builder.nonneg_steps.clone() {
            if p.degree() != 1 || visited.contains(&p) {
                continue;
            }
            let mut orbit = vec![p.clone()];
            let mut idx = 0;
            let mut all_present = true;
            while idx < orbit.len() {
                let cur = orbit[idx].clone();
                idx += 1;
                for g in &gens {
                    let next = permute_poly(&cur, g);
                    if !orbit.contains(&next) {
                        if !builder.nonneg_steps.contains_key(&next) {
                            all_present = false;
                            break;
                        }
                        orbit.push(next);
                    }
                }
                if !all_present || orbit.len() > 16 {
                    all_present = false;
                    break;
                }
            }
            for q in &orbit {
                visited.insert(q.clone());
            }
            if all_present {
                for q in orbit {
                    let id = builder.nonneg_steps[&q];
                    if builder.pos_steps.get(&q) == Some(&id) {
                        strict_steps.insert(id);
                    }
                    lin_weights.push((q, id));
                }
            }
        }
    }

    if sos_deg >= 1 && (!is_homog || (sos_deg - 1).is_multiple_of(2)) && !lin_weights.is_empty() {
        let mult_half = (sos_deg - 1) / 2;
        let mult_min = if is_homog { mult_half } else { 0 };
        let lin_basis = gen_monomials(&all_vars, mult_min, mult_half);
        if !lin_basis.is_empty() && lin_basis.len() <= MAX_BASIS_PER_BLOCK {
            for (q, id) in &lin_weights {
                weights.push(WeightBlock {
                    poly: q.clone(),
                    step_id: Some(*id),
                    basis: lin_basis.clone(),
                });
            }
        }
    }

    // Include complete orbits of pairwise products of linear nonneg assumptions (e.g. box
    // constraints `(x_i - m)*(M - x_i) >= 0` or `(b_i - m*a_i)*(M*a_i - b_i) >= 0`) when `sos_deg >= 2`.
    if sos_deg >= 2 && (!is_homog || (sos_deg - 2).is_multiple_of(2)) && weights.len() <= 24 {
        let prod_half = (sos_deg - 2) / 2;
        let prod_min = if is_homog { prod_half } else { 0 };
        let prod_basis = gen_monomials(&all_vars, prod_min, prod_half);
        if !lin_weights.is_empty()
            && !prod_basis.is_empty()
            && prod_basis.len() <= MAX_BASIS_PER_BLOCK
        {
            let mut seen_prods: BTreeSet<Poly> = weights.iter().map(|wb| wb.poly.clone()).collect();
            let mut cand_map: BTreeMap<Poly, (usize, usize)> = BTreeMap::new();
            let all_pairs = lin_weights.len() <= 8;
            for i in 0..lin_weights.len() {
                let vars_i = lin_weights[i].0.to_expr().free_vars();
                for j in (i + 1)..lin_weights.len() {
                    if !all_pairs && vars_i.is_disjoint(&lin_weights[j].0.to_expr().free_vars()) {
                        continue;
                    }
                    let (pi, idi) = &lin_weights[i];
                    let (pj, idj) = &lin_weights[j];
                    if let Ok(prod) = pi.mul(pj, limits)
                        && !seen_prods.contains(&prod)
                    {
                        cand_map.entry(prod).or_insert((*idi, *idj));
                    }
                }
            }
            // Add complete permutation orbits atomically so symmetry closure is never broken.
            let mut visited_cand: BTreeSet<Poly> = BTreeSet::new();
            for p0 in cand_map.keys() {
                if visited_cand.contains(p0) {
                    continue;
                }
                let mut orbit = vec![p0.clone()];
                let mut idx = 0;
                let mut closed = true;
                while idx < orbit.len() {
                    let cur = orbit[idx].clone();
                    idx += 1;
                    for g in &gens {
                        let next = permute_poly(&cur, g);
                        if !orbit.contains(&next) {
                            if !cand_map.contains_key(&next) {
                                closed = false;
                                break;
                            }
                            orbit.push(next);
                        }
                    }
                    if !closed || orbit.len() > 24 {
                        closed = false;
                        break;
                    }
                }
                for q in &orbit {
                    visited_cand.insert(q.clone());
                }
                if closed && weights.len() + orbit.len() <= 24 {
                    for prod in orbit {
                        let (idi, idj) = cand_map[&prod];
                        seen_prods.insert(prod.clone());
                        let step_id = if strict_steps.contains(&idi) && strict_steps.contains(&idj)
                        {
                            let s = builder.push_step(L0Rule::MulPos(idi, idj));
                            strict_steps.insert(s);
                            s
                        } else {
                            builder.push_step(L0Rule::MulNonNeg(idi, idj))
                        };
                        weights.push(WeightBlock {
                            poly: prod,
                            step_id: Some(step_id),
                            basis: prod_basis.clone(),
                        });
                    }
                }
            }
        }
    }

    // For 3-variable odd-degree homogeneous positive-orthant polynomials, also include the
    // group-invariant triple product weight `v_0 * v_1 * v_2 >= 0` when `sos_deg >= 3`.
    if all_vars.len() == 3 && sos_deg >= 3 && (!is_homog || (sos_deg - 3).is_multiple_of(2)) {
        let var_steps: Vec<(Poly, usize)> = all_vars
            .iter()
            .filter_map(|v| {
                let p = Poly::var(v);
                builder.nonneg_steps.get(&p).map(|&id| (p, id))
            })
            .collect();
        if var_steps.len() == 3
            && let Ok(p01) = var_steps[0].0.mul(&var_steps[1].0, limits)
            && let Ok(p012) = p01.mul(&var_steps[2].0, limits)
        {
            let trip_half = (sos_deg - 3) / 2;
            let trip_min = if is_homog { trip_half } else { 0 };
            let trip_basis = gen_monomials(&all_vars, trip_min, trip_half);
            if !trip_basis.is_empty() && trip_basis.len() <= MAX_BASIS_PER_BLOCK {
                let s01 = if strict_steps.contains(&var_steps[0].1)
                    && strict_steps.contains(&var_steps[1].1)
                {
                    let s = builder.push_step(L0Rule::MulPos(var_steps[0].1, var_steps[1].1));
                    strict_steps.insert(s);
                    s
                } else {
                    builder.push_step(L0Rule::MulNonNeg(var_steps[0].1, var_steps[1].1))
                };
                let s012 = if strict_steps.contains(&s01) && strict_steps.contains(&var_steps[2].1)
                {
                    let s = builder.push_step(L0Rule::MulPos(s01, var_steps[2].1));
                    strict_steps.insert(s);
                    s
                } else {
                    builder.push_step(L0Rule::MulNonNeg(s01, var_steps[2].1))
                };
                weights.push(WeightBlock {
                    poly: p012,
                    step_id: Some(s012),
                    basis: trip_basis,
                });
            }
        }
    }

    // For 4-variable homogeneous even-degree positive-orthant polynomials, also include the
    // group-invariant quad product weight `v_0 * v_1 * v_2 * v_3 >= 0` when `sos_deg >= 4`.
    if all_vars.len() == 4 && sos_deg >= 4 && (!is_homog || (sos_deg - 4).is_multiple_of(2)) {
        let var_steps: Vec<(Poly, usize)> = all_vars
            .iter()
            .filter_map(|v| {
                let p = Poly::var(v);
                builder.nonneg_steps.get(&p).map(|&id| (p, id))
            })
            .collect();
        if var_steps.len() == 4
            && let Ok(p01) = var_steps[0].0.mul(&var_steps[1].0, limits)
            && let Ok(p23) = var_steps[2].0.mul(&var_steps[3].0, limits)
            && let Ok(p0123) = p01.mul(&p23, limits)
        {
            let quad_half = (sos_deg - 4) / 2;
            let quad_min = if is_homog { quad_half } else { 0 };
            let quad_basis = gen_monomials(&all_vars, quad_min, quad_half);
            if !quad_basis.is_empty() && quad_basis.len() <= MAX_BASIS_PER_BLOCK {
                let mul_step =
                    |b: &mut CertBuilder, st: &mut BTreeSet<usize>, a: usize, c: usize| {
                        if st.contains(&a) && st.contains(&c) {
                            let s = b.push_step(L0Rule::MulPos(a, c));
                            st.insert(s);
                            s
                        } else {
                            b.push_step(L0Rule::MulNonNeg(a, c))
                        }
                    };
                let s01 = mul_step(
                    &mut builder,
                    &mut strict_steps,
                    var_steps[0].1,
                    var_steps[1].1,
                );
                let s23 = mul_step(
                    &mut builder,
                    &mut strict_steps,
                    var_steps[2].1,
                    var_steps[3].1,
                );
                let s0123 = mul_step(&mut builder, &mut strict_steps, s01, s23);
                weights.push(WeightBlock {
                    poly: p0123,
                    step_id: Some(s0123),
                    basis: quad_basis,
                });
            }
        }
    }

    if weights.is_empty() {
        return None;
    }

    // Collect group-invariant equality constraints (e.g. `a+b+c = 1`, `ab+bc+ca = 1`, `abc = 1`)
    // and assign orbit-tied polynomial multipliers `h_e(x)` in the symmetry-reduced SDP.
    // Cap equality constraints to `sos_deg <= 6` so high-degree `a*b*c = 1` problems do not
    // spend seconds in large equality-constrained SDPs before `prod_one_param`.
    let eq_constraints: Vec<(Poly, usize)> = if sos_deg <= 6 {
        builder
            .eq_steps
            .iter()
            .filter(|(p, _)| p.degree() <= sos_deg && gens.iter().all(|g| is_poly_invariant(p, g)))
            .map(|(p, &id)| (p.clone(), id))
            .collect()
    } else {
        Vec::new()
    };
    let mut eq_bases: Vec<Vec<Monomial>> = Vec::with_capacity(eq_constraints.len());
    for (eq_p, _) in &eq_constraints {
        let eq_deg = eq_p.degree();
        let max_m_deg = (sos_deg - eq_deg).min(if all_vars.len() <= 3 { 5 } else { 3 });
        eq_bases.push(gen_monomials(&all_vars, 0, max_m_deg));
    }

    if eq_constraints.is_empty() {
        crate::sos::prune_monomial_weights_newton(&target, &all_vars, &mut weights);
    }
    if weights.is_empty() {
        return None;
    }

    // Build Union-Find over all `(block_idx, row, col)` (`row <= col`) under group generators,
    // tying both intra-block entries and cross-block permuted multiplier entries!
    let mut block_offsets = Vec::with_capacity(weights.len());
    let mut total_svec = 0usize;
    for wb in &weights {
        let m = wb.basis.len();
        block_offsets.push((total_svec, m));
        total_svec += m * (m + 1) / 2;
    }
    if total_svec == 0 || total_svec > 12_000 {
        return None;
    }

    let poly_to_block: BTreeMap<Poly, usize> = weights
        .iter()
        .enumerate()
        .map(|(i, wb)| (wb.poly.clone(), i))
        .collect();
    let basis_maps: Vec<BTreeMap<Monomial, usize>> = weights
        .iter()
        .map(|wb| {
            wb.basis
                .iter()
                .enumerate()
                .map(|(i, m)| (m.clone(), i))
                .collect()
        })
        .collect();

    let svec_pos = |bk: usize, r: usize, c: usize| -> usize {
        let (r, c) = if r <= c { (r, c) } else { (c, r) };
        block_offsets[bk].0 + c * (c + 1) / 2 + r
    };

    let mut parent: Vec<usize> = (0..total_svec).collect();
    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    fn unite(parent: &mut [usize], a: usize, b: usize) {
        let ra = find(parent, a);
        let rb = find(parent, b);
        if ra != rb {
            parent[rb] = ra;
        }
    }

    for g in &gens {
        for (bk, wb) in weights.iter().enumerate() {
            let p_poly = permute_poly(&wb.poly, g);
            let &pbk = poly_to_block.get(&p_poly)?;
            let m = wb.basis.len();
            let mut perm_idx = Vec::with_capacity(m);
            for mon in &wb.basis {
                let pm = permute_monomial(mon, g);
                let &pi = basis_maps[pbk].get(&pm)?;
                perm_idx.push(pi);
            }
            for col in 0..m {
                for row in 0..=col {
                    let u = svec_pos(bk, row, col);
                    let v = svec_pos(pbk, perm_idx[row], perm_idx[col]);
                    unite(&mut parent, u, v);
                }
            }
        }
    }

    let mut root_to_orbit: BTreeMap<usize, usize> = BTreeMap::new();
    let mut entry_to_orbit: Vec<usize> = vec![0; total_svec];
    for (i, slot) in entry_to_orbit.iter_mut().enumerate().take(total_svec) {
        let r = find(&mut parent, i);
        let next_id = root_to_orbit.len();
        let oid = *root_to_orbit.entry(r).or_insert(next_id);
        *slot = oid;
    }
    let num_gram_orbits = root_to_orbit.len();
    // Build symmetry orbits for each invariant equality constraint multiplier basis.
    let mut eq_entry_to_orbit: Vec<Vec<usize>> = Vec::with_capacity(eq_bases.len());
    let mut eq_var_offsets: Vec<(usize, usize)> = Vec::with_capacity(eq_bases.len());
    let mut total_eq_entries = 0usize;
    let mut next_orbit_id = num_gram_orbits;
    for basis in &eq_bases {
        let m_len = basis.len();
        eq_var_offsets.push((total_svec + total_eq_entries, m_len));
        total_eq_entries += m_len;
        let bmap: BTreeMap<Monomial, usize> = basis
            .iter()
            .enumerate()
            .map(|(i, m)| (m.clone(), i))
            .collect();
        let mut ep: Vec<usize> = (0..m_len).collect();
        for g in &gens {
            for (i, mon) in basis.iter().enumerate() {
                let pm = permute_monomial(mon, g);
                if let Some(&pi) = bmap.get(&pm) {
                    unite(&mut ep, i, pi);
                }
            }
        }
        let mut eroot: BTreeMap<usize, usize> = BTreeMap::new();
        let mut emap = vec![0usize; m_len];
        for (i, slot) in emap.iter_mut().enumerate().take(m_len) {
            let r = find(&mut ep, i);
            let oid = *eroot.entry(r).or_insert_with(|| {
                let cur = next_orbit_id;
                next_orbit_id += 1;
                cur
            });
            *slot = oid;
        }
        eq_entry_to_orbit.push(emap);
    }
    let num_orbits = next_orbit_id;
    if num_orbits == 0 || num_orbits > 900 {
        return None;
    }

    // Collect all monomials appearing in `target`, any `wb.poly * b_i * b_j`, or `eq_p * bm`.
    let mut all_monoms: BTreeSet<Monomial> = target.terms().keys().cloned().collect();
    for wb in &weights {
        for (i, mi) in wb.basis.iter().enumerate() {
            for mj in wb.basis.iter().skip(i) {
                if let Ok(m1) = mi.mul(mj, limits) {
                    for wm in wb.poly.terms().keys() {
                        if let Ok(full_m) = m1.mul(wm, limits) {
                            all_monoms.insert(full_m);
                        }
                    }
                }
            }
        }
    }
    for ((eq_p, _), basis) in eq_constraints.iter().zip(&eq_bases) {
        for em in eq_p.terms().keys() {
            for bm in basis {
                if let Ok(full_m) = em.mul(bm, limits) {
                    all_monoms.insert(full_m);
                }
            }
        }
    }
    let monom_list: Vec<Monomial> = all_monoms.into_iter().collect();
    let monom_idx: BTreeMap<Monomial, usize> = monom_list
        .iter()
        .enumerate()
        .map(|(i, m)| (m.clone(), i))
        .collect();
    let n_eq_rows = monom_list.len();

    // Build Clarabel SDP in the reduced orbit variables `u_0 .. u_{num_orbits - 1}`!
    let max_abs = target
        .terms()
        .values()
        .map(Signed::abs)
        .max()
        .unwrap_or_else(BigRational::one);
    let scale_down = if !max_abs.is_zero() {
        BigRational::one() / &max_abs
    } else {
        BigRational::one()
    };
    let scaled_target = target.scale(&scale_down);

    let mut col_entries: Vec<Vec<(usize, f64)>> = vec![Vec::new(); num_orbits];
    let mut b = vec![0.0f64; n_eq_rows];
    for (m, c) in scaled_target.terms() {
        if let Some(&row) = monom_idx.get(m) {
            b[row] = c.to_f64()?;
        }
    }

    let sqrt2 = std::f64::consts::SQRT_2;
    let mut cones: Vec<SupportedConeT<f64>> = vec![SupportedConeT::ZeroConeT(n_eq_rows)];
    let mut cur_row = n_eq_rows;

    for (bk, wb) in weights.iter().enumerate() {
        let (offset, m) = block_offsets[bk];
        if m == 0 {
            continue;
        }
        let svec_len = m * (m + 1) / 2;
        cones.push(SupportedConeT::PSDTriangleConeT(m));
        let mut idx_in_block = 0usize;
        for col in 0..m {
            for row in 0..=col {
                let orbit_var = entry_to_orbit[offset + idx_in_block];
                let mult = if row == col { 1.0 } else { 2.0 };
                let svec_scale = if row == col { 1.0 } else { sqrt2 };
                col_entries[orbit_var].push((cur_row + idx_in_block, -svec_scale));
                if let Ok(b_prod) = wb.basis[row].mul(&wb.basis[col], limits) {
                    for (wm, wc) in wb.poly.terms() {
                        if let Ok(full_m) = b_prod.mul(wm, limits)
                            && let Some(&eq_row) = monom_idx.get(&full_m)
                        {
                            let val = wc.to_f64()? * mult;
                            col_entries[orbit_var].push((eq_row, val));
                        }
                    }
                }
                idx_in_block += 1;
            }
        }
        cur_row += svec_len;
        b.resize(cur_row, 0.0);
    }

    for (ei, ((eq_p, _), basis)) in eq_constraints.iter().zip(&eq_bases).enumerate() {
        for (bi, bm) in basis.iter().enumerate() {
            let orbit_var = eq_entry_to_orbit[ei][bi];
            for (em, ec) in eq_p.terms() {
                if let Ok(full_m) = bm.mul(em, limits)
                    && let Some(&eq_row) = monom_idx.get(&full_m)
                {
                    col_entries[orbit_var].push((eq_row, ec.to_f64()?));
                }
            }
        }
    }

    let orbit_sol = solve_sdp(col_entries, &b, &cones, &vec![0.0; num_orbits], 120, 1e-15)?;
    // Expand each orbit into the entries of the original Gram matrix + equality multipliers.
    let mut full_sol: Vec<f64> = entry_to_orbit.iter().map(|&oid| orbit_sol[oid]).collect();
    for emap in &eq_entry_to_orbit {
        for &oid in emap {
            full_sol.push(orbit_sol[oid]);
        }
    }

    for max_denom in [-8i64, -12, -16, 120, 2_520, 10_000] {
        if let Some((mut sos_blocks, mut eq_mults)) = extract_exact_rational_sos(
            &scaled_target,
            &weights,
            &eq_constraints,
            &eq_bases,
            &block_offsets,
            &eq_var_offsets,
            &full_sol,
            max_denom,
            is_homog,
            limits,
        ) {
            // Rescale exact rational weights and equality multipliers back by `max_abs`!
            for (_, terms) in &mut sos_blocks {
                for (d, _) in terms {
                    *d = &*d * &max_abs;
                }
            }
            for (h, _) in &mut eq_mults {
                *h = h.scale(&max_abs);
            }
            let concl = emit_sos_steps(
                &mut builder.steps,
                &target,
                sos_blocks,
                eq_mults,
                &strict_steps,
            );
            let concl =
                wrap_stripped_concl(&mut builder, concl, &raw_target, stripped_pos, is_strict);
            let cert = builder.finish(concl);
            if verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }

    // Fallback: if the target vanishes on a symmetric ray (e.g. `(1,...,1)`), delegate our
    // symmetry-closed `weights` to `solve_weighted_sos` only for compact problems (<= 5 vars,
    // <= 16 blocks) so high-var paired-symmetry problems never stall in unreduced SDP.
    let fallback_max_deg = if all_vars.len() <= 3 && is_homog {
        12
    } else if all_vars.len() == 4 && is_homog {
        10
    } else {
        8
    };
    if all_vars.len() <= 5
        && weights.len() <= 16
        && sos_deg <= fallback_max_deg
        && eq_constraints.is_empty()
        && let Some((sos_blocks, eq_mults)) = solve_weighted_sos(
            &target,
            sos_deg,
            &weights,
            &eq_constraints,
            &all_vars,
            limits,
        )
    {
        let concl = emit_sos_steps(
            &mut builder.steps,
            &target,
            sos_blocks,
            eq_mults,
            &strict_steps,
        );
        let concl = wrap_stripped_concl(&mut builder, concl, &raw_target, stripped_pos, is_strict);
        let cert = builder.finish(concl);
        if verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
    }
    None
}
