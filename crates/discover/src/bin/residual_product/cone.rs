//! Fit a nonnegative sum of products. Infer additional squares from equality.
use super::*;
use num_traits::{One, Signed};
use std::collections::{BTreeMap, BTreeSet};

// Phase I of the simplex method. Each artificial variable has cost one.
// Break ties by the variable index to prevent cycling.
fn weights(columns: &[Poly], target: &Poly, budget: usize) -> Option<(Vec<Q>, usize)> {
    let keys: BTreeSet<_> = columns
        .iter()
        .chain([target])
        .flat_map(|p| p.terms().keys())
        .collect();
    let n = columns.len();
    let m = keys.len();
    if m > 128 || n > 256 {
        return None;
    }
    let end = m + n;
    let mut mat = vec![];
    let mut basic: Vec<_> = (n..end).collect();
    for (i, key) in keys.into_iter().enumerate() {
        let mut row: Vec<_> = columns
            .iter()
            .map(|p| p.terms().get(key).cloned().unwrap_or_default())
            .collect();
        let mut rhs = target.terms().get(key).cloned().unwrap_or_default();
        if rhs.is_negative() {
            rhs = -rhs;
            for v in &mut row {
                *v = -v.clone();
            }
        }
        row.resize(end, Q::zero());
        row[n + i] = Q::one();
        row.push(rhs);
        mat.push(row);
    }
    for step in 0..=budget.min(2048) {
        if (0..m).all(|i| basic[i] < n || mat[i][end].is_zero()) {
            let mut out = vec![Q::zero(); n];
            for (row, j) in mat.iter().zip(basic) {
                if j < n {
                    out[j] = row[end].clone()
                }
            }
            return Some((out, step));
        }
        let col = (0..end).find(|&j| {
            let gain: Q = (0..m).filter(|&i| basic[i] >= n).map(|i| &mat[i][j]).sum();
            gain > if j >= n { Q::one() } else { Q::zero() }
        })?;
        let r = (0..m)
            .filter(|&i| mat[i][col].is_positive())
            .min_by_key(|&i| (&mat[i][end] / &mat[i][col], basic[i]))?;
        let pivot = mat[r][col].clone();
        for x in &mut mat[r] {
            *x /= &pivot
        }
        let selected = mat[r].clone();
        for (i, row) in mat.iter_mut().enumerate() {
            let f = row[col].clone();
            if i == r || f.is_zero() {
                continue;
            }
            for (v, w) in row.iter_mut().zip(&selected) {
                *v -= &f * w
            }
        }
        basic[r] = col;
    }
    None
}

pub(super) fn search(t: Task, learn: bool) -> Option<Value> {
    let n = t.variables.len();
    let l = PolyLimits::default();
    if !(1..=10).contains(&n) || t.premises.len() > 18 || !t.squares.is_empty() {
        return None;
    }
    let a = poly(&t.left)?;
    let b = poly(&t.right)?;
    let basis = t
        .premises
        .iter()
        .map(|s| poly(s))
        .collect::<Option<Vec<_>>>()?;
    let (k, values) = point(&t, &basis, None)?;
    let residual = a.sub(&b.scale(&Q::from_integer(k.into())), l).ok()?;
    if t.weighted {
        return weighted(t, k, values, residual);
    }
    let mut zeros = vec![];
    for code in 0..1usize << n {
        let env: BTreeMap<_, _> = t
            .variables
            .iter()
            .enumerate()
            .map(|(i, s)| (s.clone(), Q::from_integer(((code >> i) & 1).into())))
            .collect();
        if basis
            .iter()
            .all(|p| p.eval_rational(&env).is_some_and(|x| x >= Q::zero()))
            && residual.eval_rational(&env)?.is_zero()
        {
            zeros.push(env);
        }
    }
    let mut columns = vec![];
    let mut ops = vec![];
    if learn {
        let rows = zeros
            .iter()
            .map(|env| {
                std::iter::once(Q::one())
                    .chain(t.variables.iter().map(|s| env[s].clone()))
                    .collect()
            })
            .collect();
        let forms = algebra::rational_nullspace_basis(rows, n + 1)?;
        let mut previous = vec![];
        for f in forms {
            let mut p = Poly::constant(f[0].clone());
            for (v, c) in t.variables.iter().zip(f.iter().skip(1)) {
                p = p.add(&Poly::var(v).scale(c), l).ok()?;
            }
            if t.differences {
                for q in &previous {
                    let delta = p.sub(q, l).ok()?;
                    columns.push(delta.pow(2, l).ok()?);
                    ops.push(json!({"Square":delta.to_expr().to_string()}));
                }
                previous.push(p.clone());
            }
            columns.push(p.pow(2, l).ok()?);
            ops.push(json!({"Square":p.to_expr().to_string()}));
        }
    }
    let learned = columns.len();
    let mut factors = basis;
    factors.push(Poly::one());
    let count = factors.len() - 1;
    for (i, x) in factors.iter().enumerate() {
        for (j, y) in factors.iter().enumerate().skip(i) {
            let p = x.mul(y, l).ok()?;
            if p.is_zero()
                || !zeros
                    .iter()
                    .all(|z| p.eval_rational(z).is_some_and(|v| v.is_zero()))
            {
                continue;
            }
            columns.push(p);
            ops.push(json!({"Mul":[i,j]}));
        }
    }
    let (w, steps) = weights(&columns, &residual, t.budget)?;
    let mut proof = Steps {
        offset: count,
        rows: vec![],
    };
    proof.push(json!({"Square":"1"}));
    let mut ids = vec![];
    for (op, c) in ops.into_iter().zip(w) {
        if c.is_zero() {
            continue;
        }
        let mut id = proof.push(op);
        if !c.is_one() {
            let f = proof.push(json!({"Weight":[c.numer().to_u64()?,c.denom().to_u64()?]}));
            id = proof.push(json!({"Mul":[id,f]}));
        }
        ids.push(id)
    }
    let base = proof.sum(&ids)?;
    let target = format!("({})-{k}*({})", t.left, t.right);
    proof.push(json!({"Rewrite":[target,base,[]]}));
    let assumptions: Vec<_> = t.premises.iter().map(|s| format!("({s})>=0")).collect();
    Some(
        json!({"coefficient":k,"point":values,"zeros":zeros.len(),"learned":learned,"terms":ids.len(),"pivots":steps,
        "proof":{"variables":t.variables,"assumptions":assumptions,"goal":format!("{target}>=0"),"steps":proof.rows}}),
    )
}

// For a quadratic R, the derivative in direction i gives a local linear
// form. Match each pure cube, then check all remaining coefficients.
fn weighted(t: Task, k: u32, values: Vec<u32>, r: Poly) -> Option<Value> {
    if t.variables != t.premises || r.is_homogeneous() != Some(2) {
        return None;
    }
    let flips = match t.signs {
        Some(paired) => changes(&t, &r, paired)?,
        None => 0,
    };
    let w = if t.scaled_proof {
        scales(&t)?
    } else {
        vec![1; t.variables.len()]
    };
    let scale = if t.scaled_proof {
        t.variables
            .iter()
            .zip(&w)
            .map(|(v, c)| format!("{c}*{v}"))
            .collect::<Vec<_>>()
            .join("+")
    } else {
        t.variables.join("+")
    };
    let l = PolyLimits::default();
    let mut rem = r.mul(&poly(&scale)?, l).ok()?;
    let mut proof = Steps {
        offset: t.variables.len(),
        rows: vec![],
    };
    let mut ids = vec![];
    let mut groups = BTreeMap::<Q, Vec<usize>>::new();
    let forms = if t.mixture {
        mix(&t, &r, &rem)?
    } else {
        let mut rows = vec![];
        for (i, v) in t.variables.iter().enumerate() {
            let grad = algebra::derivative(&r, v);
            let d = grad.terms().get(&expr::Monomial::var(v.clone()))?;
            if !d.is_positive() {
                return None;
            }
            let factor = change(&t, grad.scale(&d.recip()), i, flips)?;
            rows.push((i, factor, d * Q::new(w[i].into(), 2.into())));
        }
        rows
    };
    for (i, factor, c) in forms {
        let term = factor
            .pow(2, l)
            .ok()?
            .mul(&Poly::var(&t.variables[i]), l)
            .ok()?
            .scale(&c);
        rem = rem.sub(&term, l).ok()?;
        let sq = proof.push(json!({"Square":factor.to_expr().to_string()}));
        let product = proof.push(json!({"Mul":[i,sq]}));
        groups.entry(c).or_default().push(product);
    }
    let mut pairs = BTreeMap::new();
    for (m, c) in rem.terms() {
        if !c.is_positive() {
            return None;
        }
        let mut vars = vec![];
        for (v, e) in m.powers() {
            let i = t.variables.iter().position(|x| x == v)?;
            vars.extend(std::iter::repeat_n(i, *e as usize));
        }
        let [a, b, cid]: [usize; 3] = vars.try_into().ok()?;
        let ab = *pairs
            .entry((a, b))
            .or_insert_with(|| proof.push(json!({"Mul":[a,b]})));
        let id = proof.push(json!({"Mul":[ab,cid]}));
        groups.entry(c.clone()).or_default().push(id);
    }
    for (c, terms) in groups {
        let mut id = proof.sum(&terms)?;
        if !c.is_one() {
            let h = proof.push(json!({"Weight":[c.numer().to_u64()?,c.denom().to_u64()?]}));
            id = proof.push(json!({"Mul":[id,h]}));
        }
        ids.push(id)
    }
    let base = proof.sum(&ids)?;
    let unit = proof.push(json!("Unit"));
    let target = format!("({})-{k}*({})", t.left, t.right);
    proof.push(json!({"Rewrite":[target,base,[[format!("-({target})"),unit]]]}));
    if proof.rows.len() > 128 {
        return None;
    }
    let assumptions: Vec<_> = t.premises.iter().map(|s| format!("({s})>=0")).collect();
    Some(
        json!({"coefficient":k,"point":values,"remainder":rem.terms().len(),
        "proof":{"variables":t.variables,"assumptions":assumptions,"goal":format!("{target}>=0"),"steps":proof.rows,"scale":scale}}),
    )
}

// Change signs only where a positive off-diagonal coefficient permits it.
// Each failed cubic coefficient must change in any successful extension.
struct Triple {
    lhs: i128,
    terms: [(u128, i128); 3],
    choices: Vec<u128>,
}
fn repair(rules: &[Triple], mask: u128, seen: &mut BTreeSet<u128>, limit: usize) -> Option<u128> {
    if seen.len() >= limit || !seen.insert(mask) {
        return None;
    }
    for rule in rules {
        let rhs: i128 = rule
            .terms
            .iter()
            .map(|(bits, c)| {
                if (bits & mask).count_ones() == 1 {
                    -c
                } else {
                    *c
                }
            })
            .sum();
        if rhs > rule.lhs {
            for &choice in &rule.choices {
                if mask & choice == 0
                    && let Some(found) = repair(rules, mask | choice, seen, limit)
                {
                    return Some(found);
                }
            }
            return None;
        }
    }
    Some(mask)
}
fn bit(i: usize, j: usize) -> u128 {
    1 << (10 * i + j)
}
fn changes(t: &Task, r: &Poly, paired: bool) -> Option<u128> {
    if t.scaled_proof {
        return None;
    }
    let d: Vec<_> = scales(t)?.into_iter().map(i128::from).collect();
    let n = d.len();
    let mut sign = vec![vec![1i128; n]; n];
    for i in 0..n {
        let grad = algebra::derivative(r, &t.variables[i]);
        for j in 0..n {
            let c = grad.terms().get(&expr::Monomial::var(&t.variables[j]))?;
            let abs = Q::from_integer((2 * d[i] * d[j]).into());
            if c.abs() != abs {
                return None;
            }
            if c.is_negative() {
                sign[i][j] = -1
            }
        }
    }
    let mut rules = vec![];
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                let mut lhs = 0;
                let mut choices = vec![];
                let terms = [(i, j, k), (j, k, i), (k, i, j)].map(|(a, b, c)| {
                    let weight = d[b] * d[c];
                    lhs += weight * sign[b][c];
                    for h in [b, c] {
                        if sign[a][h] > 0 && !(0..n).any(|z| sign[a][z] < 0 && sign[h][z] < 0) {
                            choices.push(bit(a, h) | if paired { bit(h, a) } else { 0 });
                        }
                    }
                    (bit(a, b) | bit(a, c), weight * sign[a][b] * sign[a][c])
                });
                rules.push(Triple {
                    lhs,
                    terms,
                    choices,
                });
            }
        }
    }
    repair(&rules, 0, &mut BTreeSet::new(), t.budget.min(100000))
}

fn change(t: &Task, mut factor: Poly, i: usize, flips: u128) -> Option<Poly> {
    for (j, name) in t.variables.iter().enumerate() {
        if flips & bit(i, j) == 0 {
            continue;
        }
        let c = factor.terms().get(&expr::Monomial::var(name))?.clone();
        factor = factor
            .sub(
                &Poly::var(name).scale(&(c * Q::from_integer(2.into()))),
                PolyLimits::default(),
            )
            .ok()?;
    }
    Some(factor)
}

fn mix(t: &Task, r: &Poly, goal: &Poly) -> Option<Vec<(usize, Poly, Q)>> {
    let l = PolyLimits::default();
    let vars = &t.variables;
    let mut rows = vec![];
    let mut columns = vec![];
    let gradients: Vec<_> = vars.iter().map(|v| algebra::derivative(r, v)).collect();
    let negative = |i: usize, j: usize| {
        gradients[i]
            .terms()
            .get(&expr::Monomial::var(&vars[j]))
            .is_some_and(Q::is_negative)
    };
    let keep = |m: &expr::Monomial| {
        if m.powers().len() == 1 {
            return true;
        }
        if m.powers().len() != 3 {
            return false;
        }
        let ix: Vec<_> = m
            .powers()
            .keys()
            .filter_map(|v| vars.iter().position(|a| a == v))
            .collect();
        ix.iter().any(|&i| ix.iter().any(|&j| negative(i, j)))
    };
    let project = |p: &Poly| {
        Poly::from_terms(
            p.terms()
                .iter()
                .filter(|(m, _)| keep(m))
                .map(|(m, c)| (m.clone(), c.clone()))
                .collect(),
        )
    };
    for (i, v) in vars.iter().enumerate() {
        let d = gradients[i].terms().get(&expr::Monomial::var(v))?;
        if !d.is_positive() {
            return None;
        }
        let mut masks = vec![0];
        for j in 0..vars.len() {
            if i != j
                && !negative(i, j)
                && !(0..vars.len()).any(|h| negative(i, h) && negative(j, h))
            {
                let more: Vec<_> = masks.iter().map(|&s| s | bit(i, j)).collect();
                masks.extend(more);
            }
        }
        if rows.len() + masks.len() > 128 {
            return None;
        }
        for mask in masks {
            let f = change(t, gradients[i].scale(&d.recip()), i, mask)?;
            columns.push(project(&f.pow(2, l).ok()?.mul(&Poly::var(v), l).ok()?));
            rows.push((i, f))
        }
    }
    let target = project(goal);
    for m in target.terms().keys().filter(|m| m.powers().len() == 3) {
        columns.push(Poly::from_terms([(m.clone(), Q::one())].into()))
    }
    let (coeff, _) = weights(&columns, &target, t.budget)?;
    Some(
        rows.into_iter()
            .zip(coeff)
            .filter_map(|((i, f), c)| c.is_positive().then_some((i, f, c)))
            .collect(),
    )
}
