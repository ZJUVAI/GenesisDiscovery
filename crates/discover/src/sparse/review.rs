//! Bounded direct derivations and exact premise challenges on the simplex.
use super::*;
use proof::CertBuilder;
use verify::L0Rule as L;

#[derive(Serialize)]
pub struct Review {
    pub reduction: Option<String>,
    pub premises: Vec<String>,
    pub reduced_gap: Option<String>,
}
fn remainder(g: &Poly) -> Option<Poly> {
    let d = poly(&E::mk_sub(sum(), E::int(3))).ok()?;
    Some(algebra::divide(g, &d, Default::default())?.1)
}
fn normalize(p: &Poly) -> Option<Poly> {
    Some(p.scale(&p.terms().values().next()?.abs().recip()))
}

pub struct Reference {
    sums: BTreeMap<Poly, (E, Poly)>,
    probes: Vec<Point>,
}
impl Reference {
    pub fn new() -> Result<Self> {
        let mut seeds = vec![];
        for (i, x) in V.iter().enumerate() {
            seeds.push(E::var(*x));
            seeds.push(E::mk_pow(E::var(*x), E::int(2)));
            for y in &V[i + 1..] {
                seeds.push(E::mk_pow(E::mk_sub(E::var(*x), E::var(*y)), E::int(2)));
            }
        }
        let mut terms = seeds.clone();
        // Include monomial products through degree six and elementary
        // substitutions of two monomials into a squared difference.
        let mut small = vec![];
        for d in 1..=6 {
            for i in 0..=d {
                for j in 0..=d - i {
                    let powers = V
                        .map(String::from)
                        .into_iter()
                        .zip([i, j, d - i - j])
                        .filter(|(_, k)| *k > 0)
                        .collect();
                    let term =
                        Poly::from_terms([(expr::Monomial::from_powers(powers), Q::one())].into())
                            .to_expr();
                    if d <= 2 {
                        small.push(term.clone())
                    }
                    terms.push(term);
                }
            }
        }
        for (i, a) in small.iter().enumerate() {
            for b in &small[i + 1..] {
                terms.push(E::mk_pow(E::mk_sub(a.clone(), b.clone()), E::int(2)));
            }
        }
        for x in &seeds {
            for y in &seeds {
                terms.push(E::mk_mul(x.clone(), y.clone()))
            }
        }
        for (i, x) in seeds.iter().enumerate() {
            for y in &seeds[i..] {
                terms.push(E::mk_add(x.clone(), y.clone()))
            }
        }
        let mut sums = BTreeMap::new();
        for e in terms {
            let h = remainder(&poly(&e)?).ok_or("reference reduction")?;
            if let Some(k) = normalize(&h) {
                sums.entry(k).or_insert((e, h));
            }
        }
        // Also add symmetric classical simplex bases (P2-3, 3-sum(ab), Schur3) for conic checks.
        for text in [
            "(a-b)^2 + (b-c)^2 + (c-a)^2",
            "a*(a-b)^2 + b*(b-c)^2 + c*(c-a)^2",
            "c*(a-b)^2 + a*(b-c)^2 + b*(c-a)^2",
            "a^2*(b-c)^2 + b^2*(c-a)^2 + c^2*(a-b)^2",
            "(a^2-b^2)^2 + (b^2-c^2)^2 + (c^2-a^2)^2",
        ] {
            if let Ok(e) = expr::parse(text)
                && let Ok(pe) = poly(&e)
                && let Some(h) = remainder(&pe)
                && let Some(k) = normalize(&h)
            {
                sums.entry(k).or_insert((e, h));
            }
        }
        let mut probes = vec![];
        for i in -2..=5 {
            for j in -2..=5 {
                for k in -2..=5 {
                    probes.push(
                        V.map(String::from)
                            .into_iter()
                            .zip([i, j, k].map(|x| q(x, 1)))
                            .collect(),
                    );
                }
            }
        }
        Ok(Self { sums, probes })
    }

    pub fn add_proved(&mut self, p: &Problem) {
        let e = E::mk_sub(p.goal.lhs.clone(), p.goal.rhs.clone());
        let Ok(g) = poly(&e) else { return };
        let Some(h) = remainder(&g) else { return };
        if let Some(k) = normalize(&h) {
            self.sums.entry(k).or_insert((e, h));
        }
    }

    pub fn direct(&self, p: &Problem) -> Option<(String, verify::ProofCert)> {
        let lim = Default::default();
        let target = poly(&E::mk_sub(p.goal.lhs.clone(), p.goal.rhs.clone())).ok()?;
        let rem = remainder(&target)?;
        let (e, h) = self.sums.get(&normalize(&rem)?)?;
        let ratio = rem.terms().values().next()? / h.terms().values().next()?;
        if !ratio.is_positive() {
            return None;
        }
        let term = E::mk_mul(E::Num(ratio), e.clone());
        let mut b = CertBuilder::new(lim);
        b.seed_assumptions(p);
        let id = b.prove_nonneg(&term)?;
        let d = poly(&E::mk_sub(sum(), E::int(3))).ok()?;
        let diff = target.sub(&poly(&term).ok()?, lim).ok()?;
        let (u, r) = algebra::divide(&diff, &d, lim)?;
        if !r.is_zero() {
            return None;
        }
        let eq = b.push_step(L::Assume(
            p.assumptions.iter().position(|a| *a == constraint())?,
        ));
        let end = b.push_step(L::PolyIdentity {
            base: Some(id),
            ideal_terms: vec![(u.to_expr(), eq)],
            target: target.to_expr(),
        });
        let c = b.finish(end);
        p.check_proof(&c, lim).ok()?;
        Some((term.to_string(), c))
    }

    /// Search for a nonnegative conic combination of elementary reference terms
    /// matching `p` modulo `a + b + c - 3 = 0`, then certify it as an exact L0 proof.
    pub fn conic(&self, p: &Problem) -> Option<(String, verify::ProofCert)> {
        if let Some(hit) = self.direct(p) {
            return Some(hit);
        }
        let lim = Default::default();
        let target = poly(&E::mk_sub(p.goal.lhs.clone(), p.goal.rhs.clone())).ok()?;
        let rem = remainder(&target)?;
        let deg = rem.degree();
        let cols: Vec<(&E, &Poly)> = self
            .sums
            .values()
            .filter(|(_, h)| h.degree() <= deg)
            .map(|(e, h)| (e, h))
            .collect();
        if cols.is_empty() {
            return None;
        }
        let mut mons = BTreeSet::new();
        for m in rem.terms().keys() {
            mons.insert(m.clone());
        }
        for (_, h) in &cols {
            for m in h.terms().keys() {
                mons.insert(m.clone());
            }
        }
        let mons: Vec<_> = mons.into_iter().collect();
        let m_len = mons.len();
        let n_len = cols.len();
        let to_f64 = |q: &Q| {
            use num_traits::ToPrimitive;
            q.numer().to_f64().unwrap_or(0.0) / q.denom().to_f64().unwrap_or(1.0)
        };
        let t_vec: Vec<f64> = mons
            .iter()
            .map(|m| rem.terms().get(m).map_or(0.0, to_f64))
            .collect();
        let a_cols: Vec<Vec<f64>> = cols
            .iter()
            .map(|(_, h)| {
                mons.iter()
                    .map(|m| h.terms().get(m).map_or(0.0, to_f64))
                    .collect()
            })
            .collect();
        let col_norms: Vec<f64> = a_cols
            .iter()
            .map(|col| col.iter().map(|v| v * v).sum::<f64>())
            .collect();
        // Solve min ||A_S s - t||_2^2 via normal equations (Gaussian elimination with partial pivoting).
        let solve_ls = |set: &[usize]| -> Option<Vec<f64>> {
            let k = set.len();
            let mut aug = vec![vec![0.0f64; k + 1]; k];
            for (r, &ci) in set.iter().enumerate() {
                for (c, &cj) in set.iter().enumerate() {
                    aug[r][c] = a_cols[ci].iter().zip(&a_cols[cj]).map(|(x, y)| x * y).sum();
                }
                aug[r][k] = a_cols[ci].iter().zip(&t_vec).map(|(x, y)| x * y).sum();
            }
            for col in 0..k {
                let piv =
                    (col..k).max_by(|&a, &b| aug[a][col].abs().total_cmp(&aug[b][col].abs()))?;
                if aug[piv][col].abs() < 1e-12 {
                    return None;
                }
                aug.swap(col, piv);
                let div = aug[col][col];
                for val in aug[col].iter_mut().skip(col) {
                    *val /= div;
                }
                for r in 0..k {
                    if r != col {
                        let f = aug[r][col];
                        for j in col..=k {
                            aug[r][j] -= f * aug[col][j];
                        }
                    }
                }
            }
            Some((0..k).map(|r| aug[r][k]).collect())
        };
        // Lawson-Hanson active-set NNLS: yields a sparse, linearly independent support.
        let mut active: Vec<usize> = vec![];
        let mut x = vec![0.0f64; n_len];
        let t_norm2: f64 = t_vec.iter().map(|v| v * v).sum();
        for _ in 0..(m_len * 4).max(32) {
            let mut residual = t_vec.clone();
            for &j in &active {
                let xj = x[j];
                for (r, a) in residual.iter_mut().zip(&a_cols[j]) {
                    *r -= xj * a;
                }
            }
            let err2: f64 = residual.iter().map(|r| r * r).sum();
            if err2 <= 1e-14 * t_norm2.max(1.0) {
                break;
            }
            let best = (0..n_len)
                .filter(|j| !active.contains(j) && col_norms[*j] > 1e-18)
                .map(|j| {
                    let g: f64 = a_cols[j].iter().zip(&residual).map(|(a, r)| a * r).sum();
                    (j, g / col_norms[j].sqrt())
                })
                .max_by(|a, b| a.1.total_cmp(&b.1));
            let Some((next_j, grad)) = best else { break };
            if grad <= 1e-10 {
                break;
            }
            active.push(next_j);
            for _ in 0..64 {
                let Some(s) = solve_ls(&active) else {
                    active.pop();
                    break;
                };
                if s.iter().all(|&v| v > 1e-12) {
                    for (&j, &sj) in active.iter().zip(&s) {
                        x[j] = sj;
                    }
                    break;
                }
                let alpha = active
                    .iter()
                    .zip(&s)
                    .filter(|(_, sj)| **sj <= 1e-12)
                    .map(|(&j, &sj)| x[j] / (x[j] - sj))
                    .min_by(|a, b| a.total_cmp(b))
                    .unwrap_or(0.0);
                for (&j, &sj) in active.iter().zip(&s) {
                    x[j] += alpha * (sj - x[j]);
                    if x[j] <= 1e-12 {
                        x[j] = 0.0;
                    }
                }
                active.retain(|&j| x[j] > 1e-12);
                if active.is_empty() {
                    break;
                }
            }
        }
        let mut residual = t_vec.clone();
        for &j in &active {
            for (r, a) in residual.iter_mut().zip(&a_cols[j]) {
                *r -= x[j] * a;
            }
        }
        let err2: f64 = residual.iter().map(|r| r * r).sum();
        if err2 > 1e-10 * t_norm2.max(1.0) || active.is_empty() {
            return None;
        }
        // Solve exact rational system sum_{j in active} w_j * h_j - z * rem = 0.
        let ncols = active.len() + 1;
        let mut mat = Vec::with_capacity(m_len);
        for mon in &mons {
            let mut row = Vec::with_capacity(ncols);
            for &j in &active {
                row.push(cols[j].1.terms().get(mon).cloned().unwrap_or_else(Q::zero));
            }
            row.push(-rem.terms().get(mon).cloned().unwrap_or_else(Q::zero));
            mat.push(row);
        }
        let basis = algebra::rational_nullspace_basis(mat, ncols)?;
        let weights = basis.into_iter().find_map(|vec| {
            let z = vec.last()?;
            if z.is_zero() {
                return None;
            }
            let ws: Vec<Q> = vec[..active.len()].iter().map(|v| v / z).collect();
            if ws.iter().all(|v| !v.is_negative()) && ws.iter().any(Signed::is_positive) {
                Some(ws)
            } else {
                None
            }
        })?;
        // Certify the exact conic combination as an L0 proof.
        let mut b = CertBuilder::new(lim);
        b.seed_assumptions(p);
        let mut terms_expr = vec![];
        let mut sum_step: Option<usize> = None;
        for (&j, wj) in active.iter().zip(&weights) {
            if wj.is_zero() {
                continue;
            }
            let e_j = cols[j].0.clone();
            let base_j = b.prove_nonneg(&e_j)?;
            let scale_j = b.push_step(L::ConstPos(wj.clone()));
            let prod_j = b.push_step(L::MulNonNeg(scale_j, base_j));
            sum_step = Some(match sum_step {
                None => prod_j,
                Some(acc) => b.push_step(L::AddNonNeg(acc, prod_j)),
            });
            terms_expr.push(E::mk_mul(E::Num(wj.clone()), e_j));
        }
        let base_id = sum_step?;
        let combined = terms_expr.into_iter().reduce(E::mk_add)?;
        let d = poly(&E::mk_sub(sum(), E::int(3))).ok()?;
        let diff = target.sub(&poly(&combined).ok()?, lim).ok()?;
        let (u, r) = algebra::divide(&diff, &d, lim)?;
        if !r.is_zero() {
            return None;
        }
        let eq = b.push_step(L::Assume(
            p.assumptions.iter().position(|a| *a == constraint())?,
        ));
        let end = b.push_step(L::PolyIdentity {
            base: Some(base_id),
            ideal_terms: vec![(u.to_expr(), eq)],
            target: target.to_expr(),
        });
        let c = b.finish(end);
        p.check_proof(&c, lim).ok()?;
        Some((combined.to_string(), c))
    }
    pub fn inspect(&self, lib: &mut Library, p: &Problem) -> Result<Review> {
        let reduction = if let Some((e, c)) = self.direct(p) {
            record(
                lib,
                p,
                Evidence::Proof(c.into()),
                "bounded direct consequence",
            )?;
            Some(e)
        } else {
            None
        };
        let mut premises = vec![];
        for i in 0..p.assumptions.len() {
            let mut reduced = p.clone();
            reduced.assumptions.remove(i);
            let counter = self.probes.iter().find_map(|x| {
                if i == 3 {
                    if x.values().any(Signed::is_negative)
                        || x.values().cloned().sum::<Q>() == q(3, 1)
                    {
                        return None;
                    }
                } else if !x[V[i]].is_negative() || x.values().cloned().sum::<Q>() != q(3, 1) {
                    return None;
                }
                let c = CounterexampleCert {
                    assignment: x.clone(),
                    precision_bits: 128,
                };
                reduced.check_counterexample(&c).is_ok().then_some(c)
            });
            let e = if let Some(c) = counter {
                premises.push("necessary".into());
                Evidence::Counterexample(Box::new(c))
            } else if let Some(c) = order::prove(&reduced)
                .or_else(|| proof::prove_order_cert(&reduced, Default::default()))
            {
                premises.push("removable".into());
                Evidence::Proof(c.into())
            } else {
                premises.push("unknown".into());
                Evidence::Unknown("premise test incomplete".into())
            };
            record(lib, &reduced, e, "premise removal")?;
        }
        let reduced_gap = poly(&E::mk_sub(p.goal.lhs.clone(), p.goal.rhs.clone()))
            .ok()
            .and_then(|g| remainder(&g))
            .and_then(|g| normalize(&g))
            .map(|v| v.to_expr().to_string());
        Ok(Review {
            reduction,
            premises,
            reduced_gap,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn direct_and_premise_controls() -> Result<()> {
        let r = Reference::new()?;
        for text in [
            "a^2-2*a*b+b^2",
            "c*(b-a)^2",
            "b*a",
            "(a-b)^2+(b-c)^2",
            "a^2+c-c",
        ] {
            let p = problem(expr::parse(text)?, E::int(0));
            let (_, c) = r.direct(&p).ok_or(text)?;
            p.check_proof(&c, Default::default())?;
        }
        let mut lib = Library::default();
        let p = problem(E::var("a"), E::int(0));
        let review = r.inspect(&mut lib, &p)?;
        assert_eq!(review.premises[0], "necessary");
        assert_eq!(review.premises[3], "removable");
        assert!(
            r.direct(&problem(E::mk_neg(E::var("a")), E::int(0)))
                .is_none()
        );
        let sum_p = problem(expr::parse("(a-b)^2 + 3*a*b*c + 2*(b-c)^2")?, E::int(0));
        assert!(r.direct(&sum_p).is_none());
        let (_, conic_c) = r.conic(&sum_p).ok_or("conic reduction missed")?;
        sum_p.check_proof(&conic_c, Default::default())?;
        assert!(
            r.conic(&problem(E::mk_neg(E::var("a")), E::int(0)))
                .is_none()
        );
        Ok(())
    }
}
