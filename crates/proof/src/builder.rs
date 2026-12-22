//! Explicit derivation-step table that exports L0 DAG `verify::ProofCert` objects
//! for denominator guards, radical lifts, and algebraic identities.

use expr::{Expr, Poly, PolyLimits, RelOp};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;
use verify::{L0Rule, Problem, ProofCert, RadicalLift};

/// Explicit derivation-step builder producing replayable `verify::ProofCert` DAGs.
pub struct CertBuilder {
    pub steps: Vec<L0Rule>,
    pub radical_lifts: Vec<RadicalLift>,
    pub denom_guards: Vec<(Expr, usize)>,
    pub pos_steps: BTreeMap<Poly, usize>,
    pub nonneg_steps: BTreeMap<Poly, usize>,
    pub nz_steps: BTreeMap<Poly, usize>,
    pub eq_steps: BTreeMap<Poly, usize>,
    pub limits: PolyLimits,
}

impl CertBuilder {
    pub fn new(limits: PolyLimits) -> Self {
        Self {
            steps: Vec::new(),
            radical_lifts: Vec::new(),
            denom_guards: Vec::new(),
            pos_steps: BTreeMap::new(),
            nonneg_steps: BTreeMap::new(),
            nz_steps: BTreeMap::new(),
            eq_steps: BTreeMap::new(),
            limits,
        }
    }

    pub fn push_step(&mut self, rule: L0Rule) -> usize {
        let id = self.steps.len();
        self.steps.push(rule);
        id
    }

    /// Seed the builder with all polynomial assumptions from `problem`.
    pub fn seed_assumptions(&mut self, problem: &Problem) {
        for (idx, a) in problem.assumptions.iter().enumerate() {
            // Only seed polynomial assumptions directly here (rational ones need guards first).
            if !a.lhs.denominators().is_empty()
                || !a.rhs.denominators().is_empty()
                || a.lhs.has_radicals()
                || a.rhs.has_radicals()
                || a.lhs.has_transcendental()
                || a.rhs.has_transcendental()
            {
                continue;
            }
            let Ok(lp) = Poly::from_expr(&a.lhs, self.limits) else {
                continue;
            };
            let Ok(rp) = Poly::from_expr(&a.rhs, self.limits) else {
                continue;
            };
            let Ok(diff) = lp.sub(&rp, self.limits) else {
                continue;
            };
            let step = self.push_step(L0Rule::Assume(idx));
            match a.op {
                RelOp::Gt => {
                    self.pos_steps.entry(diff.clone()).or_insert(step);
                    self.nonneg_steps.entry(diff.clone()).or_insert(step);
                    self.nz_steps.entry(diff).or_insert(step);
                }
                RelOp::Ge => {
                    self.nonneg_steps.entry(diff).or_insert(step);
                }
                RelOp::Lt => {
                    let neg = diff.neg();
                    self.pos_steps.entry(neg.clone()).or_insert(step);
                    self.nonneg_steps.entry(neg.clone()).or_insert(step);
                    self.nz_steps.entry(neg).or_insert(step);
                }
                RelOp::Le => {
                    self.nonneg_steps.entry(diff.neg()).or_insert(step);
                }
                RelOp::Eq => {
                    self.eq_steps.entry(diff).or_insert(step);
                }
                RelOp::Ne => {
                    self.nz_steps.entry(diff).or_insert(step);
                }
            }
        }

        // Second pass: seed rational assumptions (e.g., `a+b+c <= 3/2`, `1/a+1/b+1/c = 1`,
        // `a+b+c >= 1/a+1/b+1/c`) after guarding every denominator strictly positive!
        for (idx, a) in problem.assumptions.iter().enumerate() {
            if (a.lhs.denominators().is_empty() && a.rhs.denominators().is_empty())
                || a.lhs.has_radicals()
                || a.rhs.has_radicals()
                || a.lhs.has_transcendental()
                || a.rhs.has_transcendental()
            {
                continue;
            }
            if !self.guard_all_denominators(&a.lhs) || !self.guard_all_denominators(&a.rhs) {
                continue;
            }
            let (Ok((n1, d1)), Ok((n2, d2))) = (
                Poly::rational_from_expr(&a.lhs, self.limits),
                Poly::rational_from_expr(&a.rhs, self.limits),
            ) else {
                continue;
            };
            // Verify both cleared denominators are strictly positive so inequality signs never flip.
            if (d1 != Poly::one() && self.prove_pos(&d1.to_expr()).is_none())
                || (d2 != Poly::one() && self.prove_pos(&d2.to_expr()).is_none())
            {
                continue;
            }
            let Ok(lhs_c) = n1.mul(&d2, self.limits) else {
                continue;
            };
            let Ok(rhs_c) = n2.mul(&d1, self.limits) else {
                continue;
            };
            let Ok(diff) = lhs_c.sub(&rhs_c, self.limits) else {
                continue;
            };
            let step = self.push_step(L0Rule::Assume(idx));
            match a.op {
                RelOp::Gt => {
                    self.pos_steps.entry(diff.clone()).or_insert(step);
                    self.nonneg_steps.entry(diff.clone()).or_insert(step);
                    self.nz_steps.entry(diff).or_insert(step);
                }
                RelOp::Ge => {
                    self.nonneg_steps.entry(diff).or_insert(step);
                }
                RelOp::Lt => {
                    let neg = diff.neg();
                    self.pos_steps.entry(neg.clone()).or_insert(step);
                    self.nonneg_steps.entry(neg.clone()).or_insert(step);
                    self.nz_steps.entry(neg).or_insert(step);
                }
                RelOp::Le => {
                    self.nonneg_steps.entry(diff.neg()).or_insert(step);
                }
                RelOp::Eq => {
                    self.eq_steps.entry(diff).or_insert(step);
                }
                RelOp::Ne => {
                    self.nz_steps.entry(diff).or_insert(step);
                }
            }
        }
    }

    /// Try to derive an L0 step proving `expr > 0`.
    pub fn prove_pos(&mut self, expr: &Expr) -> Option<usize> {
        self.prove_pos_inner(expr, true)
    }

    fn prove_pos_inner(&mut self, expr: &Expr, allow_eq_shift: bool) -> Option<usize> {
        let poly = Poly::from_expr(expr, self.limits).ok()?;
        if let Some(&id) = self.pos_steps.get(&poly) {
            return Some(id);
        }
        if let Some(c) = poly.as_constant() {
            if c.is_positive() {
                let id = self.push_step(L0Rule::ConstPos(c));
                self.pos_steps.insert(poly.clone(), id);
                self.nonneg_steps.entry(poly.clone()).or_insert(id);
                self.nz_steps.entry(poly).or_insert(id);
                return Some(id);
            }
            return None;
        }
        if let Some(id) = self.prove_expr_pos_structural(expr, &poly) {
            return Some(id);
        }
        if let Some(id) = self.prove_quadratic_form_pos(&poly) {
            return Some(id);
        }
        if !allow_eq_shift {
            return None;
        }
        // Check if `poly` is equivalent to a known positive polynomial modulo a single linear `Eq` assumption
        // (e.g., `a + b + c - 1 = 0` => `1 - a = b + c > 0`).
        let eq_snapshot: Vec<(Poly, usize)> = self
            .eq_steps
            .iter()
            .map(|(p, &id)| (p.clone(), id))
            .collect();
        for (eq_p, eq_id) in &eq_snapshot {
            for sign in [1i64, -1i64] {
                let shifted = if sign == 1 {
                    poly.sub(eq_p, self.limits).ok()
                } else {
                    poly.add(eq_p, self.limits).ok()
                };
                if let Some(cand) = shifted
                    && cand != poly
                    && let Some(base_step) = self.prove_pos_inner(&cand.to_expr(), false)
                {
                    let id = self.push_step(L0Rule::PolyIdentity {
                        target: poly.to_expr(),
                        base: Some(base_step),
                        ideal_terms: vec![(Expr::int(sign), *eq_id)],
                    });
                    self.pos_steps.insert(poly.clone(), id);
                    self.nonneg_steps.entry(poly.clone()).or_insert(id);
                    self.nz_steps.entry(poly).or_insert(id);
                    return Some(id);
                }
            }
        }
        // Check if homogenizing `poly` via `S - K = 0` (`S` homogeneous of degree `d_eq in {1, 2}`, `K > 0`)
        // yields an obviously positive polynomial (e.g., `1 - x*y = (x+y+z)^2 - x*y > 0` under `x+y+z = 1`).
        for (eq_p, eq_id) in &eq_snapshot {
            if let Some(id) = self.prove_pos_via_homog_eq(&poly, eq_p, *eq_id) {
                return Some(id);
            }
        }
        None
    }

    /// Prove strict positivity of:
    /// (a) a 1-variable positive-definite quadratic `A*x^2 + B*x + C` (`A > 0, 4*A*C > B^2`), or
    /// (b) a 2-variable positive-definite homogeneous quadratic `A*x^2 + B*x*y + C*y^2`
    ///     (`A > 0, C > 0, 4*A*C > B^2`) when at least one of `x, y` is `> 0`.
    fn prove_quadratic_form_pos(&mut self, poly: &Poly) -> Option<usize> {
        if poly.degree() != 2 || poly.terms().len() < 2 || poly.terms().len() > 3 {
            return None;
        }
        let mut vars: Vec<String> = Vec::new();
        let mut all_deg2 = true;
        for m in poly.terms().keys() {
            if m.degree() != 2 {
                all_deg2 = false;
            }
            for v in m.powers().keys() {
                if !vars.contains(v) {
                    vars.push(v.clone());
                }
            }
        }
        let zero = BigRational::zero();
        let coeff_of = |p: &Poly, basis: &Poly| -> BigRational {
            basis
                .terms()
                .keys()
                .next()
                .and_then(|m| p.terms().get(m).cloned())
                .unwrap_or_else(|| zero.clone())
        };
        if vars.len() == 1 {
            let x = &vars[0];
            let m_xx = Poly::var(x).pow(2, self.limits).ok()?;
            let m_x = Poly::var(x);
            let m_1 = Poly::one();
            let a = coeff_of(poly, &m_xx);
            let b = coeff_of(poly, &m_x);
            let c = coeff_of(poly, &m_1);
            let four = BigRational::from_integer(4.into());
            let disc = &four * &a * &c - &b * &b;
            if a.is_positive() && disc.is_positive() {
                let two = BigRational::from_integer(2.into());
                let shift = &b / (&two * &a);
                let lin = Poly::var(x).add(&Poly::constant(shift), self.limits).ok()?;
                let sq_step = self.push_step(L0Rule::SquareNonNeg(lin.to_expr()));
                let a_pos = self.push_step(L0Rule::ConstPos(a.clone()));
                let t1 = self.push_step(L0Rule::MulNonNeg(a_pos, sq_step));
                let rem = &disc / (&four * &a);
                let rem_pos = self.push_step(L0Rule::ConstPos(rem));
                let sum = self.push_step(L0Rule::AddNonNeg(t1, rem_pos));
                let id = self.push_step(L0Rule::PolyIdentity {
                    target: poly.to_expr(),
                    base: Some(sum),
                    ideal_terms: vec![],
                });
                self.pos_steps.insert(poly.clone(), id);
                self.nonneg_steps.entry(poly.clone()).or_insert(id);
                self.nz_steps.entry(poly.clone()).or_insert(id);
                return Some(id);
            }
            return None;
        }
        if !all_deg2 || vars.len() != 2 {
            return None;
        }
        let (x, y) = (&vars[0], &vars[1]);
        let m_xx = Poly::var(x).pow(2, self.limits).ok()?;
        let m_yy = Poly::var(y).pow(2, self.limits).ok()?;
        let m_xy = Poly::var(x).mul(&Poly::var(y), self.limits).ok()?;
        let a = coeff_of(poly, &m_xx);
        let b = coeff_of(poly, &m_xy);
        let c = coeff_of(poly, &m_yy);
        if !a.is_positive() || !c.is_positive() {
            return None;
        }
        let four = BigRational::from_integer(4.into());
        let disc = &four * &a * &c - &b * &b;
        if !disc.is_positive() {
            return None;
        }
        // Choose the variable with a known `pos_steps` entry as the strictly positive `y^2` term.
        let (vx, vy, ca, cb, cc) = if self.pos_steps.contains_key(&Poly::var(y)) {
            (x, y, a, b, c)
        } else if self.pos_steps.contains_key(&Poly::var(x)) {
            (y, x, c, b, a)
        } else {
            return None;
        };
        let vy_pos = *self.pos_steps.get(&Poly::var(vy))?;
        let vy_sq_pos = self.push_step(L0Rule::MulPos(vy_pos, vy_pos));
        let two = BigRational::from_integer(2.into());
        let lin_poly = Poly::var(vx)
            .scale(&(&two * &ca))
            .add(&Poly::var(vy).scale(&cb), self.limits)
            .ok()?;
        let sq_step = self.push_step(L0Rule::SquareNonNeg(lin_poly.to_expr()));
        let inv_4a = BigRational::one() / (&four * &ca);
        let c1_step = self.push_step(L0Rule::ConstPos(inv_4a));
        let term1 = self.push_step(L0Rule::MulNonNeg(c1_step, sq_step));
        let c2 = (&four * &ca * &cc - &cb * &cb) / (&four * &ca);
        let c2_step = self.push_step(L0Rule::ConstPos(c2));
        let term2 = self.push_step(L0Rule::MulPos(c2_step, vy_sq_pos));
        let sum_step = self.push_step(L0Rule::AddNonNeg(term1, term2));
        let id = self.push_step(L0Rule::PolyIdentity {
            target: poly.to_expr(),
            base: Some(sum_step),
            ideal_terms: vec![],
        });
        self.pos_steps.insert(poly.clone(), id);
        self.nonneg_steps.entry(poly.clone()).or_insert(id);
        self.nz_steps.entry(poly.clone()).or_insert(id);
        Some(id)
    }

    /// Homogenize `poly` (degree `d <= 4`) using `eq_p = ±(S - K) = 0` (`S` homogeneous of degree
    /// `d_eq in {1, 2}`, `K > 0`) and check if the homogenized polynomial is structurally positive.
    fn prove_pos_via_homog_eq(&mut self, poly: &Poly, eq_p: &Poly, eq_id: usize) -> Option<usize> {
        let d = poly.degree();
        if d == 0 || d > 4 {
            return None;
        }
        // Extract `S` (all non-constant terms) and `c0` (constant term) from `eq_p`.
        let mut s_poly = Poly::zero();
        let mut c0 = BigRational::zero();
        let mut d_eq: Option<u32> = None;
        let term_poly = |m: &expr::Monomial, c: &BigRational| -> Option<Poly> {
            let mut p = Poly::constant(c.clone());
            for (v, &e) in m.powers() {
                p = p
                    .mul(&Poly::var(v).pow(e, self.limits).ok()?, self.limits)
                    .ok()?;
            }
            Some(p)
        };
        for (m, c) in eq_p.terms() {
            if m.degree() == 0 {
                c0 = c.clone();
            } else {
                match d_eq {
                    None => d_eq = Some(m.degree()),
                    Some(prev) if prev != m.degree() => return None,
                    _ => {}
                }
                s_poly = s_poly.add(&term_poly(m, c)?, self.limits).ok()?;
            }
        }
        let d_eq = d_eq?;
        if (d_eq != 1 && d_eq != 2) || c0.is_zero() {
            return None;
        }
        // Normalize so `eq_norm = S_pos - K = ±eq_p` with `K > 0`.
        let (s_pos, k_val, eq_sign) = if c0.is_negative() {
            (s_poly, -c0, BigRational::one())
        } else {
            (s_poly.neg(), c0, -BigRational::one())
        };
        if !k_val.is_positive() {
            return None;
        }
        // Build `homog_poly` and exact ideal quotient `q` such that `homog_poly - poly = q * (s_pos - k_val)`.
        let mut homog = Poly::zero();
        let mut q_acc = Poly::zero();
        for (m, c) in poly.terms() {
            let md = m.degree();
            let term = term_poly(m, c)?;
            if md == d {
                homog = homog.add(&term, self.limits).ok()?;
                continue;
            }
            if !(d - md).is_multiple_of(d_eq) {
                return None;
            }
            let r = (d - md) / d_eq;
            // `(S/K)^r - 1 = (S - K) * (1/K^r) * sum_{j=0}^{r-1} S^j * K^{r-1-j}`.
            let mut k_pow = BigRational::one();
            for _ in 0..r {
                k_pow *= &k_val;
            }
            let inv_k_pow = BigRational::one() / k_pow;
            let s_r = s_pos.pow(r, self.limits).ok()?;
            homog = homog
                .add(
                    &term.mul(&s_r, self.limits).ok()?.scale(&inv_k_pow),
                    self.limits,
                )
                .ok()?;
            let mut geom = Poly::zero();
            for j in 0..r {
                let sj = s_pos.pow(j, self.limits).ok()?;
                let mut kj = BigRational::one();
                for _ in 0..(r - 1 - j) {
                    kj *= &k_val;
                }
                geom = geom.add(&sj.scale(&kj), self.limits).ok()?;
            }
            q_acc = q_acc
                .add(
                    &term.mul(&geom, self.limits).ok()?.scale(&inv_k_pow),
                    self.limits,
                )
                .ok()?;
        }
        if homog == *poly || q_acc.is_zero() {
            return None;
        }
        let base_step = self.prove_pos_inner(&homog.to_expr(), false)?;
        // `poly = homog - q_acc * (s_pos - k_val) = homog + (-eq_sign * q_acc) * eq_p`.
        let ideal_q = q_acc.scale(&(-eq_sign));
        let id = self.push_step(L0Rule::PolyIdentity {
            target: poly.to_expr(),
            base: Some(base_step),
            ideal_terms: vec![(ideal_q.to_expr(), eq_id)],
        });
        self.pos_steps.insert(poly.clone(), id);
        self.nonneg_steps.entry(poly.clone()).or_insert(id);
        self.nz_steps.entry(poly.clone()).or_insert(id);
        Some(id)
    }

    fn prove_expr_pos_structural(&mut self, expr: &Expr, target_poly: &Poly) -> Option<usize> {
        match expr {
            Expr::Num(r) if r.is_positive() => {
                let id = self.push_step(L0Rule::ConstPos(r.clone()));
                self.pos_steps.insert(target_poly.clone(), id);
                Some(id)
            }
            Expr::Add(a, b) => {
                // Evaluate each child at most once to avoid exponential branching on deep sums.
                let pos_a = self.prove_pos_inner(a, false);
                let pos_b = self.prove_pos_inner(b, false);
                if let (Some(sa), Some(sb)) = (pos_a, pos_b) {
                    let id = self.push_step(L0Rule::AddNonNeg(sa, sb));
                    self.pos_steps.insert(target_poly.clone(), id);
                    return Some(id);
                }
                if let Some(sa) = pos_a
                    && let Some(sb) = self.prove_nonneg(b)
                {
                    let id = self.push_step(L0Rule::AddNonNeg(sa, sb));
                    self.pos_steps.insert(target_poly.clone(), id);
                    return Some(id);
                }
                if let Some(sb) = pos_b
                    && let Some(sa) = self.prove_nonneg(a)
                {
                    let id = self.push_step(L0Rule::AddNonNeg(sa, sb));
                    self.pos_steps.insert(target_poly.clone(), id);
                    return Some(id);
                }
                None
            }
            Expr::Mul(a, b) => {
                let sa = self.prove_pos_inner(a, false)?;
                let sb = self.prove_pos_inner(b, false)?;
                let id = self.push_step(L0Rule::MulPos(sa, sb));
                self.pos_steps.insert(target_poly.clone(), id);
                Some(id)
            }
            Expr::Pow(base, exp) => {
                let e_poly = Poly::from_expr(exp, self.limits).ok()?;
                let c = e_poly.as_constant()?;
                if !c.is_integer() || !c.is_positive() {
                    return None;
                }
                let k = c.numer().to_string().parse::<u32>().ok()?;
                if k == 0 || k > 12 {
                    return None;
                }
                let sb = self.prove_pos_inner(base, false)?;
                let mut cur = sb;
                for _ in 1..k {
                    cur = self.push_step(L0Rule::MulPos(cur, sb));
                }
                self.pos_steps.insert(target_poly.clone(), cur);
                Some(cur)
            }
            _ => None,
        }
    }

    /// Try to derive an L0 step proving `expr >= 0`.
    pub fn prove_nonneg(&mut self, expr: &Expr) -> Option<usize> {
        let poly = Poly::from_expr(expr, self.limits).ok()?;
        if let Some(&id) = self.nonneg_steps.get(&poly) {
            return Some(id);
        }
        if let Some(&id) = self.pos_steps.get(&poly) {
            return Some(id);
        }
        if let Some(c) = poly.as_constant() {
            if c.is_positive() {
                return self.prove_pos(expr);
            }
            if c.is_zero() {
                let id = self.push_step(L0Rule::SquareNonNeg(Expr::int(0)));
                self.nonneg_steps.insert(poly, id);
                return Some(id);
            }
            return None;
        }
        match expr {
            Expr::Add(a, b) => {
                let sa = self.prove_nonneg(a)?;
                let sb = self.prove_nonneg(b)?;
                let id = self.push_step(L0Rule::AddNonNeg(sa, sb));
                self.nonneg_steps.insert(poly, id);
                Some(id)
            }
            Expr::Mul(a, b) => {
                if a == b {
                    let id = self.push_step(L0Rule::SquareNonNeg((**a).clone()));
                    self.nonneg_steps.insert(poly, id);
                    return Some(id);
                }
                let sa = self.prove_nonneg(a)?;
                let sb = self.prove_nonneg(b)?;
                let id = self.push_step(L0Rule::MulNonNeg(sa, sb));
                self.nonneg_steps.insert(poly, id);
                Some(id)
            }
            Expr::Pow(base, exp) => {
                let e_poly = Poly::from_expr(exp, self.limits).ok()?;
                let c = e_poly.as_constant()?;
                if !c.is_integer() || !c.is_positive() {
                    return None;
                }
                let k = c.numer().to_string().parse::<u32>().ok()?;
                if k == 2 {
                    let id = self.push_step(L0Rule::SquareNonNeg((**base).clone()));
                    self.nonneg_steps.insert(poly, id);
                    return Some(id);
                }
                if k <= 12
                    && let Some(sb) = self.prove_nonneg(base)
                {
                    let mut cur = sb;
                    for _ in 1..k {
                        cur = self.push_step(L0Rule::MulNonNeg(cur, sb));
                    }
                    self.nonneg_steps.insert(poly, cur);
                    return Some(cur);
                }
                None
            }
            _ => None,
        }
    }

    /// Try to derive an L0 guard proving `expr > 0`, `expr < 0`, or `expr != 0`
    /// and register it in `denom_guards`.
    pub fn guard_denominator(&mut self, denom: &Expr) -> Option<usize> {
        // Handle nested rational denominators `num / den` (e.g. `1 / (a*b)` in `(1/a + 1/b)/(1/(a*b))`).
        if let Expr::Div(num, den) = denom {
            let s_num = self.guard_denominator(num)?;
            let _s_den = self.guard_denominator(den)?;
            return Some(s_num);
        }
        let poly = Poly::from_expr(denom, self.limits).ok()?;
        if let Some(c) = poly.as_constant()
            && !c.is_zero()
        {
            return Some(0);
        }
        if let Some(id) = self.prove_pos(denom) {
            self.denom_guards.push((denom.clone(), id));
            return Some(id);
        }
        let neg_expr = Expr::mk_neg(denom.clone());
        if let Some(id) = self.prove_pos(&neg_expr) {
            self.denom_guards.push((denom.clone(), id));
            return Some(id);
        }
        if let Some(&id) = self.nz_steps.get(&poly) {
            self.denom_guards.push((denom.clone(), id));
            return Some(id);
        }
        if let Some(&id) = self.nz_steps.get(&poly.neg()) {
            self.denom_guards.push((denom.clone(), id));
            return Some(id);
        }
        if poly.degree() <= 2
            && let Some(id) = self
                .sign(denom, crate::Sign::Positive)
                .or_else(|| self.sign(denom, crate::Sign::Negative))
        {
            self.denom_guards.push((denom.clone(), id));
            return Some(id);
        }
        // Handle product denominators like `a*(a - b)*(a - c)` where each factor is pos/neg/nz.
        if let Expr::Mul(a, b) = denom {
            let sa = self.guard_denominator(a)?;
            let sb = self.guard_denominator(b)?;
            let pa = Poly::from_expr(a, self.limits).ok()?;
            let pb = Poly::from_expr(b, self.limits).ok()?;
            if self.pos_steps.get(&pa) == Some(&sa) && self.pos_steps.get(&pb) == Some(&sb) {
                let id = self.push_step(L0Rule::MulPos(sa, sb));
                self.pos_steps.insert(poly.clone(), id);
                self.nz_steps.insert(poly, id);
                self.denom_guards.push((denom.clone(), id));
                return Some(id);
            }
            // Otherwise if both factors are proved nonzero (`Gt` or `Ne`), `MulPos` proves `a*b != 0`!
            let a_nz = self.pos_steps.get(&pa) == Some(&sa)
                || self.pos_steps.get(&pa.neg()) == Some(&sa)
                || self.nz_steps.get(&pa) == Some(&sa)
                || self.nz_steps.get(&pa.neg()) == Some(&sa);
            let b_nz = self.pos_steps.get(&pb) == Some(&sb)
                || self.pos_steps.get(&pb.neg()) == Some(&sb)
                || self.nz_steps.get(&pb) == Some(&sb)
                || self.nz_steps.get(&pb.neg()) == Some(&sb);
            if a_nz && b_nz {
                let id = self.push_step(L0Rule::MulPos(sa, sb));
                self.nz_steps.insert(poly, id);
                self.denom_guards.push((denom.clone(), id));
                return Some(id);
            }
        }
        None
    }

    /// Guard all syntactic denominators in `expr`. Returns `true` if all are guarded.
    pub fn guard_all_denominators(&mut self, expr: &Expr) -> bool {
        for d in expr.denominators() {
            if self.guard_denominator(&d).is_none() {
                return false;
            }
        }
        true
    }

    /// Build a `ProofCert` with the given `conclusion` step.
    pub fn finish(&self, conclusion: usize) -> ProofCert {
        ProofCert {
            radical_lifts: self.radical_lifts.clone(),
            homogenization: None,
            case_split: None,
            steps: self.steps.clone(),
            denom_guards: self.denom_guards.clone(),
            conclusion,
        }
    }
}

/// Try to prove an equality problem (`lhs = rhs`) using `CertBuilder` + exact polynomial reduction
/// modulo linear/monomial equality assumptions, and verify the resulting L0 DAG certificate.
pub fn prove_equality_cert(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.goal.op != RelOp::Eq {
        return None;
    }
    if problem.goal.lhs.has_transcendental() || problem.goal.rhs.has_transcendental() {
        return None;
    }
    equality_with_roots(problem, limits, false).or_else(|| {
        if !problem
            .assumptions
            .iter()
            .any(|a| a.lhs.has_radicals() || a.rhs.has_radicals())
        {
            return None;
        }
        equality_with_roots(problem, limits, true)
    })
}

fn equality_with_roots(
    problem: &Problem,
    limits: PolyLimits,
    include_assumptions: bool,
) -> Option<ProofCert> {
    let (mut builder, lhs, rhs) = crate::lift_roots(problem, limits, include_assumptions)?;
    if !builder.guard_all_denominators(&lhs) || !builder.guard_all_denominators(&rhs) {
        return None;
    }
    let (n1, d1) = Poly::rational_from_expr(&lhs, limits).ok()?;
    let (n2, d2) = Poly::rational_from_expr(&rhs, limits).ok()?;
    let diff = n1
        .mul(&d2, limits)
        .ok()?
        .sub(&n2.mul(&d1, limits).ok()?, limits)
        .ok()?;

    // Match the signed numerator used by the verifier after clearing fractions.
    let diff = if builder.negative_product(&d1, &d2) == Some(true) {
        diff.neg()
    } else {
        diff
    };

    // Case 1: unconditional exact polynomial identity (`diff == 0`).
    if diff.is_zero() {
        let concl = builder.push_step(L0Rule::ConstZero);
        let cert = builder.finish(concl);
        if verify::verify_proof(problem, &cert, limits).is_ok() {
            return Some(cert);
        }
        return None;
    }

    // Case 2: conditional identity modulo a single polynomial equality assumption `E = 0`
    // via multivariate division / exact linear elimination!
    let eqs: Vec<(Poly, usize)> = builder
        .eq_steps
        .iter()
        .map(|(p, &id)| (p.clone(), id))
        .collect();
    for (eq_poly, eq_id) in eqs {
        if let Some(quotient) = exact_poly_div_by_linear_or_binomial(&diff, &eq_poly, limits) {
            let concl = builder.push_step(L0Rule::PolyIdentity {
                target: diff.to_expr(),
                base: None,
                ideal_terms: vec![(quotient.to_expr(), eq_id)],
            });
            let cert = builder.finish(concl);
            if verify::verify_proof(problem, &cert, limits).is_ok() {
                return Some(cert);
            }
        }
    }
    let mut vars = problem.variables.clone();
    vars.extend(builder.radical_lifts.iter().map(|r| r.var.clone()));
    let cert = crate::linear::combination(builder, &diff, &vars)?;
    problem.check_proof(&cert, limits).ok()?;
    Some(cert)
}

/// Exact polynomial division `dividend / divisor` when `divisor` has a variable `v` appearing
/// linearly with a nonzero constant coefficient (e.g., `a + b + c = 0`, `a*b*c - 1 = 0`, `x - y = 0`).
fn exact_poly_div_by_linear_or_binomial(
    dividend: &Poly,
    divisor: &Poly,
    limits: PolyLimits,
) -> Option<Poly> {
    // Find a variable `v` with max degree 1 in `divisor` whose coefficient is a nonzero constant
    // OR a single monomial (handles both `a + b + c = 0` and `a*b*c - 1 = 0`!).
    let mut vars = std::collections::BTreeSet::new();
    for m in divisor.terms().keys() {
        for v in m.powers().keys() {
            vars.insert(v.clone());
        }
    }
    for v in vars {
        let max_deg = divisor
            .terms()
            .keys()
            .map(|m| m.powers().get(&v).copied().unwrap_or(0))
            .max()
            .unwrap_or(0);
        if max_deg != 1 {
            continue;
        }
        // Split divisor = c1 * v + c0 where c1, c0 do not contain v.
        let (c1, _c0) = split_by_var_degree(divisor, &v, 1);
        let Some(lead_const) = c1.as_constant() else {
            continue;
        };
        if lead_const.is_zero() {
            continue;
        }
        // Perform exact polynomial long division in variable `v`.
        let mut rem = dividend.clone();
        let mut quot = Poly::zero();
        for _ in 0..=dividend.degree() {
            let rem_deg = rem
                .terms()
                .keys()
                .map(|m| m.powers().get(&v).copied().unwrap_or(0))
                .max()
                .unwrap_or(0);
            if rem_deg == 0 {
                break;
            }
            let (lead_rem, _) = split_by_var_degree(&rem, &v, rem_deg);
            let factor = lead_rem.scale(&lead_const.recip());
            let v_pow = Poly::var(&v).pow(rem_deg - 1, limits).ok()?;
            let q_term = factor.mul(&v_pow, limits).ok()?;
            quot = quot.add(&q_term, limits).ok()?;
            let sub_part = q_term.mul(divisor, limits).ok()?;
            rem = rem.sub(&sub_part, limits).ok()?;
            if rem.is_zero() {
                return Some(quot);
            }
        }
        if rem.is_zero() {
            return Some(quot);
        }
    }
    // Also handle `a*b*c - 1 = 0` style binomials: substitute `a*b*c -> 1` greedily!
    if divisor.num_terms() == 2 {
        let mut const_term: Option<BigRational> = None;
        let mut monom_term: Option<(expr::Monomial, BigRational)> = None;
        for (m, c) in divisor.terms() {
            if m.is_one() {
                const_term = Some(c.clone());
            } else {
                monom_term = Some((m.clone(), c.clone()));
            }
        }
        if let (Some(_), Some((lead_m, lead_c))) = (const_term, monom_term) {
            let mut rem = dividend.clone();
            let mut quot = Poly::zero();
            for _ in 0..256 {
                // Find any monomial in `rem` divisible by `lead_m`.
                let found = rem
                    .terms()
                    .iter()
                    .find_map(|(m, c)| div_monomial(m, &lead_m).map(|qm| (qm, c / &lead_c)));
                let Some((qm, qc)) = found else {
                    break;
                };
                let mut q_map = BTreeMap::new();
                q_map.insert(qm, qc);
                // Build single-term poly for q_term.
                let q_term = poly_from_single_term(q_map);
                quot = quot.add(&q_term, limits).ok()?;
                let sub_part = q_term.mul(divisor, limits).ok()?;
                rem = rem.sub(&sub_part, limits).ok()?;
                if rem.is_zero() {
                    return Some(quot);
                }
            }
        }
    }
    None
}

fn split_by_var_degree(p: &Poly, v: &str, deg: u32) -> (Poly, Poly) {
    let mut hi_terms = BTreeMap::new();
    let mut lo_terms = BTreeMap::new();
    for (m, c) in p.terms() {
        let e = m.powers().get(v).copied().unwrap_or(0);
        if e == deg {
            let mut powers = m.powers().clone();
            powers.remove(v);
            hi_terms.insert(expr::Monomial::from_powers(powers), c.clone());
        } else {
            lo_terms.insert(m.clone(), c.clone());
        }
    }
    (
        poly_from_single_term(hi_terms),
        poly_from_single_term(lo_terms),
    )
}

fn div_monomial(num: &expr::Monomial, den: &expr::Monomial) -> Option<expr::Monomial> {
    let mut out = num.powers().clone();
    for (v, &de) in den.powers() {
        let ne = out.get(v).copied().unwrap_or(0);
        if ne < de {
            return None;
        }
        if ne == de {
            out.remove(v);
        } else {
            out.insert(v.clone(), ne - de);
        }
    }
    Some(expr::Monomial::from_powers(out))
}

fn poly_from_single_term(terms: BTreeMap<expr::Monomial, BigRational>) -> Poly {
    let mut acc = Poly::zero();
    let limits = PolyLimits::default();
    for (m, c) in terms {
        let mut term = Poly::constant(c);
        for (v, &e) in m.powers() {
            if let Ok(vp) = Poly::var(v).pow(e, limits)
                && let Ok(prod) = term.mul(&vp, limits)
            {
                term = prod;
            }
        }
        if let Ok(sum) = acc.add(&term, limits) {
            acc = sum;
        }
    }
    acc
}
