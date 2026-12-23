//! Exact algorithms for search. The verifier does not depend on this crate.
use expr::{Monomial, Poly, PolyLimits};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;

/// A candidate decomposition A = L diag(d) L^T over real algebraic numbers.
/// A zero diagonal pivot of a PSD matrix requires a zero residual column.
/// Return None on an indefinite matrix or exhausted algebraic arithmetic.
pub struct AlgebraicLdlt {
    pub lower: Vec<Vec<expr::Algebraic>>,
    pub diagonal: Vec<expr::Algebraic>,
}

pub fn algebraic_ldlt(matrix: &[Vec<expr::Algebraic>]) -> Option<AlgebraicLdlt> {
    use expr::Algebraic;
    use std::cmp::Ordering::{Equal, Greater, Less};
    let n = matrix.len();
    if n > 16 || matrix.iter().any(|row| row.len() != n) {
        return None;
    }
    for (i, row) in matrix.iter().enumerate() {
        for (j, value) in row.iter().take(i).enumerate() {
            if value.compare(&matrix[j][i])? != Equal {
                return None;
            }
        }
    }
    let mut a = matrix.to_vec();
    let mut lower = vec![vec![Algebraic::rational(Q::zero())?; n]; n];
    let mut diagonal = Vec::new();
    for k in 0..n {
        lower[k][k] = Algebraic::rational(Q::one())?;
        let pivot = a[k][k].clone();
        diagonal.push(pivot.clone());
        match pivot.sign()? {
            Less => return None,
            Equal => {
                for row in a.iter().skip(k + 1) {
                    if row[k].sign()? != Equal {
                        return None;
                    }
                }
            }
            Greater => {
                for i in k + 1..n {
                    if a[i][k].sign()? == Equal {
                        continue;
                    }
                    lower[i][k] = a[i][k].div(&pivot)?;
                    for j in k + 1..=i {
                        if a[j][k].sign()? == Equal {
                            continue;
                        }
                        a[i][j] = a[i][j].sub(&lower[i][k].mul(&a[j][k])?)?;
                    }
                }
            }
        }
    }
    Some(AlgebraicLdlt { lower, diagonal })
}
/// Pivoted exact rational LDL^T decomposition of a symmetric matrix `q` (n x n)
/// with respect to an arbitrary polynomial basis `basis`.
pub fn rational_ldlt_polys(
    q: &[Vec<BigRational>],
    basis: &[Poly],
    limits: PolyLimits,
) -> Option<Vec<(BigRational, Poly)>> {
    let n = q.len();
    if n != basis.len()
        || q.iter().any(|row| row.len() != n)
        || (0..n).any(|i| (0..i).any(|j| q[i][j] != q[j][i]))
    {
        return None;
    }
    let mut a: Vec<Vec<BigRational>> = q.to_vec();
    let mut perm: Vec<usize> = (0..n).collect();
    let mut terms = Vec::new();

    for k in 0..n {
        let mut pivot = k;
        let mut best = a[k][k].clone();
        for (i, row) in a.iter().enumerate().skip(k + 1) {
            if row[i] > best {
                best = row[i].clone();
                pivot = i;
            }
        }
        if best.is_negative() {
            return None;
        }
        if pivot != k {
            a.swap(k, pivot);
            for row in &mut a {
                row.swap(k, pivot);
            }
            perm.swap(k, pivot);
        }
        let d = a[k][k].clone();
        if d.numer().bits() > 2048 || d.denom().bits() > 2048 {
            return None;
        }
        if d.is_zero() {
            for entry in a[k].iter().skip(k + 1) {
                if !entry.is_zero() {
                    return None;
                }
            }
            continue;
        }
        let mut l_poly = basis[perm[k]].clone();
        let mut col_ratios: Vec<BigRational> = vec![BigRational::zero(); n];
        for j in (k + 1)..n {
            if !a[k][j].is_zero() {
                let r = &a[k][j] / &d;
                col_ratios[j] = r.clone();
                l_poly = l_poly.add(&basis[perm[j]].scale(&r), limits).ok()?;
            }
        }
        terms.push((d.clone(), l_poly));
        for i in (k + 1)..n {
            if col_ratios[i].is_zero() {
                continue;
            }
            let a_ki = a[k][i].clone();
            for j in i..n {
                if col_ratios[j].is_zero() {
                    continue;
                }
                let delta = &a_ki * &col_ratios[j];
                a[i][j] -= &delta;
                if a[i][j].numer().bits() > 2048 || a[i][j].denom().bits() > 2048 {
                    return None;
                }
                if i != j {
                    a[j][i] = a[i][j].clone();
                }
            }
        }
    }
    Some(terms)
}

/// Compute an exact rational basis for the right nullspace `{v : M * v = 0}` via RREF.
pub fn rational_nullspace_basis(
    mut mat: Vec<Vec<BigRational>>,
    n_cols: usize,
) -> Option<Vec<Vec<BigRational>>> {
    if mat.iter().any(|row| row.len() != n_cols) {
        return None;
    }
    let n_rows = mat.len();
    let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
    let mut row = 0usize;
    for col in 0..n_cols {
        if row >= n_rows {
            break;
        }
        let Some(piv) = (row..n_rows).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(row, piv);
        let pv = mat[row][col].clone();
        for cell in mat[row].iter_mut().take(n_cols).skip(col) {
            *cell = &*cell / &pv;
        }
        for r in 0..n_rows {
            if r != row && !mat[r][col].is_zero() {
                let factor = mat[r][col].clone();
                for c in col..n_cols {
                    let sub = &factor * &mat[row][c];
                    mat[r][c] -= sub;
                }
            }
        }
        pivot_cols.push((row, col));
        row += 1;
    }

    let pivot_set: BTreeSet<usize> = pivot_cols.iter().map(|&(_, c)| c).collect();
    let mut basis = Vec::new();
    for fc in 0..n_cols {
        if pivot_set.contains(&fc) {
            continue;
        }
        let mut v = vec![BigRational::zero(); n_cols];
        v[fc] = BigRational::one();
        for &(pr, pc) in &pivot_cols {
            if !mat[pr][fc].is_zero() {
                v[pc] = -mat[pr][fc].clone();
            }
        }
        basis.push(v);
    }
    Some(basis)
}

type Q = BigRational;

/// Bareiss elimination with row pivoting. The result is the rank.
pub fn rank(mut a: Vec<Vec<Q>>) -> Option<usize> {
    let n = a.first().map_or(0, Vec::len);
    if a.iter().any(|r| r.len() != n) {
        return None;
    }
    let mut prev = Q::one();
    let mut row = 0;
    for j in 0..n {
        let Some(k) = (row..a.len()).find(|&i| !a[i][j].is_zero()) else {
            continue;
        };
        a.swap(row, k);
        let (head, tail) = a.split_at_mut(row + 1);
        let pivot = &head[row];
        for r in tail {
            for i in j + 1..n {
                r[i] = (&r[i] * &pivot[j] - &r[j] * &pivot[i]) / &prev;
            }
            r[j] = Q::zero();
        }
        prev = pivot[j].clone();
        row += 1;
    }
    Some(row)
}

/// Divide by one polynomial in graded lexicographic order.
pub fn divide(p: &Poly, d: &Poly, lim: PolyLimits) -> Option<(Poly, Poly)> {
    let vars: BTreeSet<_> = p
        .terms()
        .keys()
        .chain(d.terms().keys())
        .flat_map(|m| m.powers().keys())
        .collect();
    let key = |m: &Monomial| {
        (
            m.degree(),
            vars.iter()
                .map(|v| m.powers().get(*v).copied().unwrap_or(0))
                .collect::<Vec<_>>(),
        )
    };
    let (lead, lc) = d.terms().iter().max_by_key(|(m, _)| key(m))?;
    let (mut q, mut r, mut rem) = (Poly::zero(), Poly::zero(), p.clone());
    for _ in 0..512 {
        let Some((m, c)) = rem.terms().iter().max_by_key(|(m, _)| key(m)) else {
            return Some((q, r));
        };
        let mut exp = m.powers().clone();
        if lead
            .powers()
            .iter()
            .all(|(v, k)| exp.get(v).is_some_and(|n| n >= k))
        {
            for (v, k) in lead.powers() {
                *exp.get_mut(v)? -= k
            }
            exp.retain(|_, n| *n != 0);
            let term = Poly::from_terms([(Monomial::from_powers(exp), c / lc)].into());
            q = q.add(&term, lim).ok()?;
            rem = rem.sub(&term.mul(d, lim).ok()?, lim).ok()?;
        } else {
            let term = Poly::from_terms([(m.clone(), c.clone())].into());
            r = r.add(&term, lim).ok()?;
            rem = rem.sub(&term, lim).ok()?;
        }
    }
    None
}

pub fn univariate_gcd(a: &Poly, b: &Poly, lim: PolyLimits) -> Option<Poly> {
    if a.to_expr()
        .free_vars()
        .union(&b.to_expr().free_vars())
        .count()
        > 1
    {
        return None;
    }
    let (mut a, mut b) = (a.clone(), b.clone());
    while !b.is_zero() {
        let (_, r) = divide(&a, &b, lim)?;
        a = b;
        b = r
    }
    let lc = a.terms().iter().max_by_key(|(m, _)| m.degree())?.1;
    Some(a.scale(&lc.recip()))
}

pub fn derivative(p: &Poly, v: &str) -> Poly {
    Poly::from_terms(
        p.terms()
            .iter()
            .filter_map(|(m, c)| {
                let mut exp = m.powers().clone();
                let k = *exp.get(v)?;
                if k == 1 {
                    exp.remove(v);
                } else {
                    *exp.get_mut(v)? -= 1;
                }
                Some((Monomial::from_powers(exp), c * Q::from_integer(k.into())))
            })
            .collect(),
    )
}

/// Extract a repeated square exactly. The remainder can still contain squares.
pub fn square_factor(p: &Poly, v: &str, lim: PolyLimits) -> Option<(Poly, Poly)> {
    let g = univariate_gcd(p, &derivative(p, v), lim)?;
    if g.degree() == 0 {
        return None;
    }
    let h = univariate_gcd(&g, &derivative(&g, v), lim)?;
    let (f, r) = divide(&g, &h, lim)?;
    if !r.is_zero() || f.degree() == 0 {
        return None;
    }
    let (q, r) = divide(p, &f.pow(2, lim).ok()?, lim)?;
    r.is_zero().then_some((f, q))
}

/// Necessary support condition for a square in an unconstrained SOS.
/// Bound the Newton polytope by axis and pairwise projection intervals.
pub fn newton_basis(p: &Poly, basis: &[Monomial], vars: &[String]) -> Vec<Monomial> {
    let mut kept = basis.to_vec();
    for (i, x) in vars.iter().enumerate() {
        for y in &vars[i..] {
            for sign in [-1, 1] {
                let project = |m: &Monomial| {
                    i64::from(*m.powers().get(x).unwrap_or(&0))
                        + sign * i64::from(*m.powers().get(y).unwrap_or(&0))
                };
                let mut values = p.terms().keys().map(project);
                if let Some(first) = values.next() {
                    let (lo, hi) = values.fold((first, first), |(l, h), v| (l.min(v), h.max(v)));
                    kept.retain(|m| (lo..=hi).contains(&(2 * project(m))));
                }
            }
        }
    }
    kept
}

/// Tensor Bernstein coefficients of p on a rational box.
/// Each index k denotes prod (x-lo)^k (hi-x)^(n-k) with the binomial
/// normalization included in the returned coefficient.
pub type BoxAxis = (String, Q, Q);
pub fn bernstein(p: &Poly, axes: &[BoxAxis]) -> Option<Vec<(Q, Vec<u32>)>> {
    let degrees: Vec<_> = axes
        .iter()
        .map(|(x, _, _)| {
            p.terms()
                .keys()
                .filter_map(|m| m.powers().get(x))
                .copied()
                .max()
                .unwrap_or(0)
        })
        .collect();
    let count = degrees
        .iter()
        .try_fold(1usize, |n, &d| n.checked_mul(d as usize + 1))?;
    if count > 256
        || p.degree() > 16
        || axes.iter().any(|(_, a, b)| a >= b)
        || axes.iter().map(|a| &a.0).collect::<BTreeSet<_>>().len() != axes.len()
        || p.to_expr()
            .free_vars()
            .iter()
            .any(|x| !axes.iter().any(|a| &a.0 == x))
    {
        return None;
    }
    let choose = |n: u32, k: u32| {
        Q::from_integer(
            (0..k)
                .fold(1u64, |v, i| v * u64::from(n - i) / u64::from(i + 1))
                .into(),
        )
    };
    let mut result = Vec::new();
    for mut code in 0..count {
        let idx: Vec<_> = degrees
            .iter()
            .map(|&d| {
                let k = code % (d as usize + 1);
                code /= d as usize + 1;
                k as u32
            })
            .collect();
        let mut sum = Q::zero();
        for (m, c) in p.terms() {
            let mut value = c.clone();
            for (i, (x, a, b)) in axes.iter().enumerate() {
                let n = degrees[i];
                let k = idx[i];
                let e = m.powers().get(x).copied().unwrap_or(0);
                let mut factor = Q::zero();
                for j in k.saturating_sub(n - e)..=k.min(e) {
                    factor += choose(e, j)
                        * choose(n - e, k - j)
                        * a.pow((e - j) as i32)
                        * b.pow(j as i32);
                }
                value *= factor / (b - a).pow(n as i32);
            }
            sum += value;
        }
        result.push((sum, idx));
    }
    Some(result)
}

/// Return c and f only after checking p = c f^2 and c > 0.
pub fn binomial_square(p: &Poly, lim: PolyLimits) -> Option<(Q, Poly)> {
    if p.num_terms() != 3 {
        return None;
    }
    let mut pos = p.terms().iter().filter(|(_, c)| c.is_positive());
    let (a, c) = pos.next()?;
    let (b, _) = pos.next()?;
    let cross = p.terms().values().find(|q| q.is_negative())?;
    let half = |m: &Monomial| {
        m.powers().iter().all(|(_, e)| e % 2 == 0).then(|| {
            Monomial::from_powers(m.powers().iter().map(|(v, e)| (v.clone(), e / 2)).collect())
        })
    };
    let f = Poly::from_terms(
        [
            (half(a)?, Q::one()),
            (half(b)?, cross / (Q::from_integer(2.into()) * c)),
        ]
        .into(),
    );
    (f.pow(2, lim).ok()?.scale(c) == *p).then_some((c.clone(), f))
}

/// A rational function carries its original restrictions after cancellation.
#[derive(Clone, Debug)]
pub struct RationalView {
    pub numerator: Poly,
    pub denominator: Poly,
    pub requirements: BTreeSet<expr::Requirement>,
}
impl RationalView {
    pub fn from_expr(e: &expr::Expr, lim: PolyLimits) -> Option<Self> {
        let (mut n, mut d) = Poly::rational_from_expr(e, lim).ok()?;
        if d.is_zero() {
            return None;
        }
        if d.degree() > 0 && n.num_terms() + d.num_terms() <= 96 {
            let g = univariate_gcd(&n, &d, lim).or_else(|| {
                let common = common_factor([&n, &d]);
                (common.degree() > 0).then_some(common)
            });
            if let Some(f) = g
                && f.degree() > 0
            {
                let (a, r) = divide(&n, &f, lim)?;
                let (b, s) = divide(&d, &f, lim)?;
                if !r.is_zero() || !s.is_zero() {
                    return None;
                }
                n = a;
                d = b;
            }
        }
        let k = d.terms().last_key_value()?.1.recip();
        Some(Self {
            numerator: n.scale(&k),
            denominator: d.scale(&k),
            requirements: e.requirements(),
        })
    }
}

pub fn common_factor<'a>(polys: impl IntoIterator<Item = &'a Poly>) -> Poly {
    let mut terms = polys.into_iter().flat_map(|p| p.terms().keys());
    let Some(first) = terms.next() else {
        return Poly::one();
    };
    let mut exp = first.powers().clone();
    for m in terms {
        exp.retain(|x, k| {
            *k = (*k).min(m.powers().get(x).copied().unwrap_or(0));
            *k > 0
        });
    }
    Poly::from_terms([(Monomial::from_powers(exp), Q::one())].into())
}

/// The Sturm chain guides a split. Only polynomial certificates decide the sign.
pub fn critical_split(p: &Poly, v: &str, lo: &Q, hi: &Q) -> Option<Q> {
    if lo >= hi
        || p.degree() < 2
        || p.degree() > 16
        || p.to_expr().free_vars() != BTreeSet::from([v.to_string()])
    {
        return None;
    }
    let d = derivative(p, v);
    let mut coeff = vec![Q::zero(); d.degree() as usize + 1];
    for (m, c) in d.terms() {
        coeff[m.degree() as usize] = c.clone()
    }
    let mid = (lo + hi) / Q::from_integer(2.into());
    if d.eval_rational(&[(v.to_string(), mid.clone())].into())?
        .is_zero()
    {
        return Some(mid);
    }
    let mut root = expr::Algebraic::isolate(coeff, lo.clone(), hi.clone())?;
    for _ in 0..6 {
        root.refine()?;
    }
    let iv = root.interval();
    Some((iv.lo() + iv.hi()) / Q::from_integer(2.into()))
}
