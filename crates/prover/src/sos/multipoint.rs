use super::*;

fn eval_monom_at_pt(m: &Monomial, vars: &[String], pt: &[BigRational]) -> BigRational {
    let mut acc = BigRational::one();
    for (v, &e) in m.powers() {
        if let Some(pos) = vars.iter().position(|x| x == v) {
            if pt[pos].is_zero() {
                if e > 0 {
                    return BigRational::zero();
                }
            } else {
                acc *= pt[pos].pow(e as i32);
            }
        }
    }
    acc
}

fn eval_poly_at_pt(p: &Poly, vars: &[String], pt: &[BigRational]) -> BigRational {
    let mut sum = BigRational::zero();
    for (m, c) in p.terms() {
        sum += c * eval_monom_at_pt(m, vars, pt);
    }
    sum
}

/// Multi-point Exact Rational Facial Reduction at exact rational boundary/pair-symmetric zeros.
#[allow(clippy::type_complexity)]
pub(super) fn solve_weighted_sos_multipoint_facial(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let nv = vars.len();
    if nv != 3 {
        return None;
    }
    let rat = |n: i64, d: i64| BigRational::new(BigInt::from(n), BigInt::from(d));
    let mut cand_pts: Vec<Vec<BigRational>> = Vec::new();
    let push_perms =
        |pts: &mut Vec<Vec<BigRational>>, a: BigRational, b: BigRational, c: BigRational| {
            for p in [
                vec![a.clone(), b.clone(), c.clone()],
                vec![a.clone(), c.clone(), b.clone()],
                vec![b.clone(), a.clone(), c.clone()],
                vec![b.clone(), c.clone(), a.clone()],
                vec![c.clone(), a.clone(), b.clone()],
                vec![c, b, a],
            ] {
                if !pts.contains(&p) {
                    pts.push(p);
                }
            }
        };
    for (n, d) in [(1, 1), (1, 2), (3, 2), (2, 1)] {
        push_perms(&mut cand_pts, rat(n, d), rat(n, d), rat(0, 1));
    }
    for n in [1, 2, 3] {
        push_perms(&mut cand_pts, rat(n, 1), rat(0, 1), rat(0, 1));
    }
    // Asymmetric boundary edge rays (e.g. `(4, 1, 0)` on `a^4*b+b^4*c+c^4*a <= 256/3125`):
    for (p, q) in [(2, 1), (3, 1), (4, 1), (5, 1), (3, 2)] {
        push_perms(&mut cand_pts, rat(p, 1), rat(q, 1), rat(0, 1));
        push_perms(&mut cand_pts, rat(p, p + q), rat(q, p + q), rat(0, 1));
    }
    // Pair-equal interior rays (e.g. `(3, 1, 1)` on `567_neq_P90`, `(2, 1, 1)`, `(1, 1, 1)`):
    push_perms(&mut cand_pts, rat(1, 1), rat(1, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(2, 1), rat(1, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(3, 1), rat(1, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(4, 1), rat(1, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(2, 1), rat(2, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(3, 1), rat(3, 1), rat(1, 1));
    push_perms(&mut cand_pts, rat(2, 1), rat(2, 1), rat(-1, 1));
    push_perms(&mut cand_pts, rat(1, 1), rat(1, 1), rat(-1, 1));
    push_perms(&mut cand_pts, rat(1, 1), rat(1, 1), rat(-2, 1));
    push_perms(&mut cand_pts, rat(1, 1), rat(-1, 1), rat(0, 1));

    let mut active_pts: Vec<Vec<BigRational>> = Vec::new();
    for pt in cand_pts {
        if !eval_poly_at_pt(target, vars, &pt).is_zero() {
            continue;
        }
        if !eq_constraints
            .iter()
            .all(|(p, _)| eval_poly_at_pt(p, vars, &pt).is_zero())
        {
            continue;
        }
        if !weights
            .iter()
            .all(|wb| !eval_poly_at_pt(&wb.poly, vars, &pt).is_negative())
        {
            continue;
        }
        active_pts.push(pt);
    }
    if active_pts.is_empty() {
        return None;
    }
    solve_weighted_sos_facial_at_points(
        target,
        sos_deg,
        weights,
        eq_constraints,
        vars,
        &active_pts,
        limits,
    )
}

// ===========================================================================
// Wave 3: Exact `Q[t]` GCD Irrational-Root Facial Reduction along 1D Lines
// ===========================================================================

type Poly1 = Vec<BigRational>;

fn poly1_trim(mut p: Poly1) -> Poly1 {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
    p
}

fn poly1_deg(p: &[BigRational]) -> usize {
    p.len().saturating_sub(1)
}

fn poly1_bits_ok(p: &[BigRational]) -> bool {
    p.iter()
        .all(|c| c.numer().bits() <= 512 && c.denom().bits() <= 512)
}

fn poly1_add(a: &[BigRational], b: &[BigRational]) -> Poly1 {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let av = a.get(i).cloned().unwrap_or_else(BigRational::zero);
        let bv = b.get(i).cloned().unwrap_or_else(BigRational::zero);
        out.push(av + bv);
    }
    poly1_trim(out)
}

fn poly1_mul(a: &[BigRational], b: &[BigRational]) -> Option<Poly1> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let mut out = vec![BigRational::zero(); a.len() + b.len() - 1];
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            if bj.is_zero() {
                continue;
            }
            out[i + j] = &out[i + j] + ai * bj;
        }
    }
    let trimmed = poly1_trim(out);
    if !poly1_bits_ok(&trimmed) {
        return None;
    }
    Some(trimmed)
}

fn poly1_monic(p: &[BigRational]) -> Option<Poly1> {
    let p = poly1_trim(p.to_vec());
    let lead = p.last()?.clone();
    if lead.is_zero() {
        return None;
    }
    let inv = lead.recip();
    let out: Poly1 = p.into_iter().map(|c| c * &inv).collect();
    if !poly1_bits_ok(&out) {
        return None;
    }
    Some(out)
}

fn poly1_div_rem(a: &[BigRational], b: &[BigRational]) -> Option<(Poly1, Poly1)> {
    let b = poly1_trim(b.to_vec());
    if b.is_empty() {
        return None;
    }
    let mut rem = poly1_trim(a.to_vec());
    let db = poly1_deg(&b);
    let lead_b = b.last()?.clone();
    if rem.len() < b.len() {
        return Some((Vec::new(), rem));
    }
    let mut quot = vec![BigRational::zero(); rem.len() - b.len() + 1];
    while !rem.is_empty() && poly1_deg(&rem) >= db {
        let dr = poly1_deg(&rem);
        let shift = dr - db;
        let factor = rem.last()?.clone() / &lead_b;
        quot[shift] = factor.clone();
        for (i, bi) in b.iter().enumerate() {
            rem[shift + i] = &rem[shift + i] - &factor * bi;
        }
        rem = poly1_trim(rem);
        if !poly1_bits_ok(&rem) {
            return None;
        }
    }
    let quot = poly1_trim(quot);
    if !poly1_bits_ok(&quot) {
        return None;
    }
    Some((quot, rem))
}

fn poly1_gcd(a: &[BigRational], b: &[BigRational]) -> Option<Poly1> {
    let mut x = poly1_trim(a.to_vec());
    let mut y = poly1_trim(b.to_vec());
    let mut iters = 0usize;
    while !y.is_empty() {
        iters += 1;
        if iters > 64 {
            return None;
        }
        let (_, r) = poly1_div_rem(&x, &y)?;
        x = y;
        y = if r.is_empty() { r } else { poly1_monic(&r)? };
    }
    if x.is_empty() {
        Some(Vec::new())
    } else {
        poly1_monic(&x)
    }
}

fn poly1_deriv(p: &[BigRational]) -> Poly1 {
    if p.len() <= 1 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (i, c) in p.iter().enumerate().skip(1) {
        out.push(c * BigRational::from_integer(BigInt::from(i as i64)));
    }
    poly1_trim(out)
}

fn poly1_eval_f64(p: &[BigRational], t: f64) -> Option<f64> {
    let mut acc = 0.0f64;
    for c in p.iter().rev() {
        let cf = c.to_f64()?;
        acc = acc * t + cf;
        if !acc.is_finite() {
            return None;
        }
    }
    Some(acc)
}

fn poly1_eval_rat(p: &[BigRational], t: &BigRational) -> BigRational {
    let mut acc = BigRational::zero();
    for c in p.iter().rev() {
        acc = &acc * t + c;
    }
    acc
}

/// Exact square-free decomposition in `Q[t]`: returns `(multiplicity, squarefree_monic_factor)`.
fn poly1_squarefree_decomp(g: &[BigRational]) -> Option<Vec<(u32, Poly1)>> {
    let g0 = poly1_monic(g)?;
    if poly1_deg(&g0) == 0 {
        return Some(Vec::new());
    }
    let dg = poly1_deriv(&g0);
    let mut d = poly1_gcd(&g0, &dg)?;
    let (mut w, _) = poly1_div_rem(&g0, &d)?;
    w = poly1_monic(&w)?;
    let mut out = Vec::new();
    let mut m = 1u32;
    while !w.is_empty() && poly1_deg(&w) > 0 {
        if m > 20 {
            return None;
        }
        let y = poly1_gcd(&w, &d)?;
        let (z, _) = poly1_div_rem(&w, &y)?;
        if poly1_deg(&z) > 0 {
            out.push((m, poly1_monic(&z)?));
        }
        let (next_d, _) = poly1_div_rem(&d, &y)?;
        w = y;
        d = if next_d.is_empty() {
            next_d
        } else {
            poly1_monic(&next_d)?
        };
        m += 1;
    }
    Some(out)
}

/// Exact integer square root if `n >= 0` is a perfect square.
fn exact_bigint_sqrt(n: &BigInt) -> Option<BigInt> {
    if n.is_negative() {
        return None;
    }
    let s = n.sqrt();
    if &s * &s == *n { Some(s) } else { None }
}

/// Split off any small rational roots (and exact quadratic rational splits) from a square-free
/// monic `h(t)` (`deg <= 6`), returning clean square-free monic factors of degree `1..=4`.
fn poly1_split_rational_factors(h: &[BigRational]) -> Vec<Poly1> {
    let mut cur = match poly1_monic(h) {
        Some(m) => m,
        None => return Vec::new(),
    };
    let mut factors: Vec<Poly1> = Vec::new();

    // 1. Peel off small rational roots `p/q` (`|p| <= 12, 1 <= q <= 8`).
    let mut cand_roots: Vec<BigRational> = vec![BigRational::zero()];
    for q in 1..=8i64 {
        for p in -12..=12i64 {
            if p == 0 {
                continue;
            }
            let r = BigRational::new(BigInt::from(p), BigInt::from(q));
            if !cand_roots.contains(&r) {
                cand_roots.push(r);
            }
        }
    }
    for r in cand_roots {
        if poly1_deg(&cur) <= 1 {
            break;
        }
        if poly1_eval_rat(&cur, &r).is_zero() {
            let lin = vec![-r, BigRational::one()];
            if let Some((q, rem)) = poly1_div_rem(&cur, &lin)
                && rem.is_empty()
                && let Some(qm) = poly1_monic(&q)
            {
                factors.push(lin);
                cur = qm;
            }
        }
    }

    // 2. If degree == 2 and discriminant is a rational square, split into two exact linear factors.
    if poly1_deg(&cur) == 2 {
        let c = &cur[0];
        let b = &cur[1];
        let disc = b * b - BigRational::from_integer(BigInt::from(4)) * c;
        if let (Some(sn), Some(sd)) = (
            exact_bigint_sqrt(disc.numer()),
            exact_bigint_sqrt(disc.denom()),
        ) {
            let sqrt_d = BigRational::new(sn, sd);
            let two = BigRational::from_integer(BigInt::from(2));
            let r1 = (-b + &sqrt_d) / &two;
            let r2 = (-b - &sqrt_d) / &two;
            factors.push(vec![-r1, BigRational::one()]);
            factors.push(vec![-r2, BigRational::one()]);
            return factors;
        }
    }

    if (1..=4).contains(&poly1_deg(&cur)) {
        factors.push(cur);
    }
    factors
}

/// Evaluate a monomial `m(x(t))` along a linear rational line `x_k(t) = a_k + b_k * t`.
fn eval_monom_on_line(
    m: &Monomial,
    vars: &[String],
    line: &[(BigRational, BigRational)],
) -> Option<Poly1> {
    let mut acc = vec![BigRational::one()];
    for (v, &e) in m.powers() {
        let pos = vars.iter().position(|x| x == v)?;
        let (ref a, ref b) = line[pos];
        let lin = poly1_trim(vec![a.clone(), b.clone()]);
        if lin.is_empty() {
            if e > 0 {
                return Some(Vec::new());
            }
            continue;
        }
        for _ in 0..e {
            acc = poly1_mul(&acc, &lin)?;
        }
    }
    Some(acc)
}

/// Evaluate a multivariate polynomial `p(x(t))` along a linear rational line `x_k(t) = a_k + b_k * t`.
fn eval_poly_on_line(
    p: &Poly,
    vars: &[String],
    line: &[(BigRational, BigRational)],
) -> Option<Poly1> {
    let mut acc = Vec::new();
    for (m, c) in p.terms() {
        let mp = eval_monom_on_line(m, vars, line)?;
        if mp.is_empty() {
            continue;
        }
        let scaled: Poly1 = mp.into_iter().map(|k| k * c).collect();
        acc = poly1_add(&acc, &scaled);
        if !poly1_bits_ok(&acc) {
            return None;
        }
    }
    Some(acc)
}

/// Find approximate real roots of a monic square-free polynomial `h(t)` (`deg in 2..=4`).
fn approx_real_roots_deg2_4(h: &[BigRational]) -> Vec<f64> {
    let d = poly1_deg(h);
    if d == 2 {
        let (Some(c), Some(b)) = (h[0].to_f64(), h[1].to_f64()) else {
            return Vec::new();
        };
        let disc = b * b - 4.0 * c;
        if disc <= 0.0 {
            return Vec::new();
        }
        let sd = disc.sqrt();
        return vec![(-b - sd) * 0.5, (-b + sd) * 0.5];
    }
    if !(3..=4).contains(&d) {
        return Vec::new();
    }
    // Cauchy bound `R = 1 + max |c_i|` and dense sign-change bracketing + bisection/Newton polish.
    let mut max_c = 0.0f64;
    for c in h.iter().take(d) {
        let Some(cf) = c.to_f64() else {
            return Vec::new();
        };
        max_c = max_c.max(cf.abs());
    }
    let bound = (1.0 + max_c).min(64.0);
    let dh = poly1_deriv(h);
    let n_grid = 256usize;
    let step = (2.0 * bound) / (n_grid as f64);
    let mut roots: Vec<f64> = Vec::new();
    let mut prev_x = -bound;
    let mut prev_y = poly1_eval_f64(h, prev_x).unwrap_or(0.0);
    for i in 1..=n_grid {
        let x = -bound + (i as f64) * step;
        let Some(y) = poly1_eval_f64(h, x) else {
            prev_x = x;
            prev_y = 0.0;
            continue;
        };
        if prev_y == 0.0 || y == 0.0 || (prev_y < 0.0) != (y < 0.0) {
            let mut lo = prev_x;
            let mut hi = x;
            let mut vlo = prev_y;
            for _ in 0..48 {
                let mid = 0.5 * (lo + hi);
                let Some(vm) = poly1_eval_f64(h, mid) else {
                    break;
                };
                if vm.abs() < 1e-15 {
                    lo = mid;
                    hi = mid;
                    break;
                }
                if (vlo < 0.0) == (vm < 0.0) {
                    lo = mid;
                    vlo = vm;
                } else {
                    hi = mid;
                }
            }
            let mut r = 0.5 * (lo + hi);
            for _ in 0..8 {
                if let (Some(fv), Some(dfv)) = (poly1_eval_f64(h, r), poly1_eval_f64(&dh, r))
                    && dfv.abs() > 1e-14
                {
                    r -= fv / dfv;
                }
            }
            if poly1_eval_f64(h, r).is_some_and(|v| v.abs() < 1e-7)
                && !roots.iter().any(|&ex| (ex - r).abs() < 1e-5)
            {
                roots.push(r);
            }
        }
        prev_x = x;
        prev_y = y;
    }
    roots
}

/// Canonical 1D rational lines `x_k(t) = a_k + b_k * t` for `nv in 2..=4`.
fn canonical_rational_lines(nv: usize, is_homog: bool) -> Vec<Vec<(BigRational, BigRational)>> {
    let z = BigRational::zero();
    let one = BigRational::one();
    let neg_one = -BigRational::one();
    let mut lines: Vec<Vec<(BigRational, BigRational)>> = Vec::new();
    let push_line = |ls: &mut Vec<Vec<(BigRational, BigRational)>>,
                     l: Vec<(BigRational, BigRational)>| {
        if !ls.contains(&l) {
            ls.push(l);
        }
    };

    if nv == 2 {
        push_line(
            &mut lines,
            vec![(z.clone(), one.clone()), (one.clone(), z.clone())],
        );
        push_line(
            &mut lines,
            vec![(one.clone(), z.clone()), (z.clone(), one.clone())],
        );
        if !is_homog {
            push_line(
                &mut lines,
                vec![(z.clone(), one.clone()), (z.clone(), z.clone())],
            );
            push_line(
                &mut lines,
                vec![(z.clone(), z.clone()), (z.clone(), one.clone())],
            );
            push_line(
                &mut lines,
                vec![(z.clone(), one.clone()), (z.clone(), one.clone())],
            );
            push_line(
                &mut lines,
                vec![(z.clone(), one.clone()), (one.clone(), neg_one.clone())],
            );
            push_line(
                &mut lines,
                vec![(one.clone(), one.clone()), (one.clone(), neg_one.clone())],
            );
        }
        return lines;
    }

    // 1. Boundary edges: `x_i = t, x_j = 1, x_{other} = 0` (`i != j`) — covers 2-var slices too!
    for i in 0..nv {
        for j in 0..nv {
            if i == j {
                continue;
            }
            let mut l = vec![(z.clone(), z.clone()); nv];
            l[i] = (z.clone(), one.clone());
            l[j] = (one.clone(), z.clone());
            push_line(&mut lines, l);
        }
    }
    // Inhomogeneous simplex boundary edges `x_i = t, x_j = 1 - t, x_{other} = 0`.
    if !is_homog {
        for i in 0..nv {
            for j in (i + 1)..nv {
                let mut l = vec![(z.clone(), z.clone()); nv];
                l[i] = (z.clone(), one.clone());
                l[j] = (one.clone(), neg_one.clone());
                push_line(&mut lines, l);
            }
        }
    }

    // 2. Symmetric lines: `x_i = t, x_{k != i} = 1`, plus diagonal `x_0 = ... = x_{n-1} = t`
    //    and boundary-pair `x_i = x_j = t, x_k = 0` for inhomogeneous polynomials (discovers
    //    rational & irrational diagonal extrema like `(1/2, 1/2, 1/2)` or `(2, 2, 2)` in 0.1 ms!).
    if !is_homog {
        push_line(&mut lines, vec![(z.clone(), one.clone()); nv]);
        if nv == 3 {
            for (i, j) in [(0, 1), (1, 2), (2, 0)] {
                let mut l = vec![(z.clone(), z.clone()); 3];
                l[i] = (z.clone(), one.clone());
                l[j] = (z.clone(), one.clone());
                push_line(&mut lines, l);
            }
        }
    }
    for i in 0..nv {
        let mut l = vec![(one.clone(), z.clone()); nv];
        l[i] = (z.clone(), one.clone());
        push_line(&mut lines, l);
    }
    if !is_homog && nv == 3 {
        let neg_two = BigRational::from_integer(BigInt::from(-2));
        for i in 0..3 {
            let mut l = vec![(z.clone(), one.clone()); 3];
            l[i] = (one.clone(), neg_two.clone());
            push_line(&mut lines, l);
        }
    }

    // 3. Skew-symmetric lines (`nv == 3`):
    //    `x_i = 1 + t, x_j = 1, x_k = 1 - t` and `x_i = t, x_j = -t, x_k = 1`.
    if nv == 3 {
        for (i, j, k) in [(0, 1, 2), (1, 2, 0), (2, 0, 1)] {
            let mut l1 = vec![(z.clone(), z.clone()); 3];
            l1[i] = (one.clone(), one.clone());
            l1[j] = (one.clone(), z.clone());
            l1[k] = (one.clone(), neg_one.clone());
            push_line(&mut lines, l1);

            let mut l2 = vec![(z.clone(), z.clone()); 3];
            l2[i] = (z.clone(), one.clone());
            l2[j] = (z.clone(), neg_one.clone());
            l2[k] = (one.clone(), z.clone());
            push_line(&mut lines, l2);

            let mut l3 = vec![(z.clone(), z.clone()); 3];
            l3[i] = (z.clone(), one.clone());
            l3[j] = (neg_one.clone(), z.clone());
            l3[k] = (one.clone(), z.clone());
            push_line(&mut lines, l3);
        }
    }

    // 4. For 4 variables, also pair-equal `(t, t, 1, 1)` and 3-var boundary faces `(t, 1, 1, 0)`.
    if nv == 4 {
        for (i, j) in [(0, 1), (0, 2), (0, 3)] {
            let mut l = vec![(one.clone(), z.clone()); 4];
            l[i] = (z.clone(), one.clone());
            l[j] = (z.clone(), one.clone());
            push_line(&mut lines, l);
        }
        for zero_idx in 0..4 {
            for t_idx in 0..4 {
                if t_idx == zero_idx {
                    continue;
                }
                let mut l = vec![(one.clone(), z.clone()); 4];
                l[zero_idx] = (z.clone(), z.clone());
                l[t_idx] = (z.clone(), one.clone());
                push_line(&mut lines, l);
            }
        }
    }

    lines
}

/// Exact `Q[t]` GCD Irrational-Root Facial Reduction:
/// Along canonical 1D rational lines `x(t)`, computes `g(t) = target(x(t)) in Q[t]` and its
/// square-free decomposition via `gcd(g(t), g'(t))`. For each square-free factor `h(t)`
/// (`deg h in 1..=4`) of even multiplicity in `g(t)` having a feasible real root, adds the exact
/// rational linear constraint `q(x(t)) == 0 (mod h(t))` on every weight block `wb` strictly
/// positive at that root (plus any exact rational zeros discovered along the lines).
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub(super) fn solve_weighted_sos_irrational_facial(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    irrational_only: bool,
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    if crate::search::deadline_exceeded() {
        return None;
    }
    let nv = vars.len();
    if !(2..=4).contains(&nv) {
        return None;
    }
    let is_homog = target.is_homogeneous().is_some();
    let mut lines = canonical_rational_lines(nv, is_homog);
    lines.extend(linear_eq_rational_lines(nv, eq_constraints, vars));

    let mut all_block_rows: Vec<Vec<Vec<BigRational>>> = vec![Vec::new(); weights.len()];
    let mut deg2_block_rows: Vec<Vec<Vec<BigRational>>> = vec![Vec::new(); weights.len()];
    let mut found_irrational = false;
    let mut found_nontrivial_rat = false;
    let mut found_deg_gt2 = false;
    let mut any_row = false;

    for line in &lines {
        if crate::search::deadline_exceeded() {
            return None;
        }
        // Require every equality constraint to vanish identically along `x(t)`.
        let mut eq_ok = true;
        for (eq_p, _) in eq_constraints {
            match eval_poly_on_line(eq_p, vars, line) {
                Some(ep1) if ep1.is_empty() => {}
                _ => {
                    eq_ok = false;
                    break;
                }
            }
        }
        if !eq_ok {
            continue;
        }
        let Some(g) = eval_poly_on_line(target, vars, line) else {
            continue;
        };
        if poly1_deg(&g) < 2 {
            continue;
        }
        let Some(sqf) = poly1_squarefree_decomp(&g) else {
            continue;
        };

        // Precompute `wb.poly(x(t))` once per line only if there is an even-multiplicity factor!
        let even_factors: Vec<Poly1> = sqf
            .into_iter()
            .filter(|(mult, h)| *mult >= 2 && mult % 2 == 0 && poly1_deg(h) >= 1)
            .flat_map(|(_, h)| poly1_split_rational_factors(&h))
            .filter(|h| (1..=4).contains(&poly1_deg(h)))
            .collect();
        if even_factors.is_empty() {
            continue;
        }

        let wb_lines: Option<Vec<Poly1>> = weights
            .iter()
            .map(|wb| eval_poly_on_line(&wb.poly, vars, line))
            .collect();
        let Some(wb_lines) = wb_lines else {
            continue;
        };

        for h in &even_factors {
            let dh = poly1_deg(h);
            // Determine feasibility and per-block positivity at a real root of `h(t)`.
            let mut active_blocks = vec![false; weights.len()];
            let mut feasible = false;
            if dh == 1 {
                let t0 = -&h[0];
                let mut ok = true;
                for (bk, wbl) in wb_lines.iter().enumerate() {
                    let v = poly1_eval_rat(wbl, &t0);
                    if v.is_negative() {
                        ok = false;
                        break;
                    }
                    active_blocks[bk] = v.is_positive();
                }
                feasible = ok;
            } else {
                let roots = approx_real_roots_deg2_4(h);
                for r in roots {
                    let mut ok = true;
                    let mut cur_pos = vec![false; weights.len()];
                    for (bk, wbl) in wb_lines.iter().enumerate() {
                        let Some(v) = poly1_eval_f64(wbl, r) else {
                            ok = false;
                            break;
                        };
                        if v < -1e-6 {
                            ok = false;
                            break;
                        }
                        if v > 1e-6
                            && let Some((_, rem)) = poly1_div_rem(wbl, h)
                            && !rem.is_empty()
                        {
                            cur_pos[bk] = true;
                        }
                    }
                    if ok {
                        feasible = true;
                        for bk in 0..weights.len() {
                            active_blocks[bk] |= cur_pos[bk];
                        }
                    }
                }
            }
            if !feasible {
                continue;
            }
            if dh == 1 {
                let t0 = -&h[0];
                if !t0.is_zero() && !t0.is_one() && t0 != -BigRational::one() {
                    found_nontrivial_rat = true;
                }
            }
            if dh >= 2 {
                found_irrational = true;
            }
            if dh > 2 {
                found_deg_gt2 = true;
            }
            // Add exact linear constraint rows `q(x(t)) == 0 (mod h(t))` (`dh` rows per active block).
            for (bk, wb) in weights.iter().enumerate() {
                if !active_blocks[bk] || wb.basis.len() <= 1 {
                    continue;
                }
                let mut rows = vec![vec![BigRational::zero(); wb.basis.len()]; dh];
                let mut basis_ok = true;
                for (ci, m) in wb.basis.iter().enumerate() {
                    let Some(mp) = eval_monom_on_line(m, vars, line) else {
                        basis_ok = false;
                        break;
                    };
                    let Some((_, rem)) = poly1_div_rem(&mp, h) else {
                        basis_ok = false;
                        break;
                    };
                    for (s, rc) in rem.into_iter().enumerate().take(dh) {
                        rows[s][ci] = rc;
                    }
                }
                if basis_ok {
                    for row in rows {
                        if row.iter().any(|c| !c.is_zero()) {
                            if dh <= 2 && !deg2_block_rows[bk].contains(&row) {
                                deg2_block_rows[bk].push(row.clone());
                            }
                            if !all_block_rows[bk].contains(&row) {
                                all_block_rows[bk].push(row);
                                any_row = true;
                            }
                        }
                    }
                }
            }
        }
    }

    if !any_row || (irrational_only && !found_irrational && !found_nontrivial_rat) {
        return None;
    }

    // Also include symmetric rational point `(1, ..., 1)` if `target` vanishes there, so combined
    // interior + boundary irrational zeros reduce the Gram matrix to the exact minimal face.
    let ones = vec![BigRational::one(); nv];
    let mut extra_pts = Vec::new();
    if eval_poly_at_pt(target, vars, &ones).is_zero()
        && eq_constraints
            .iter()
            .all(|(p, _)| eval_poly_at_pt(p, vars, &ones).is_zero())
        && weights
            .iter()
            .all(|wb| !eval_poly_at_pt(&wb.poly, vars, &ones).is_negative())
    {
        extra_pts.push(ones);
    }

    if let Some(res) = solve_weighted_sos_facial_with_rows(
        target,
        sos_deg,
        weights,
        eq_constraints,
        vars,
        &extra_pts,
        Some(&all_block_rows),
        limits,
    ) {
        return Some(res);
    }
    if found_deg_gt2 && deg2_block_rows.iter().any(|r| !r.is_empty()) {
        return solve_weighted_sos_facial_with_rows(
            target,
            sos_deg,
            weights,
            eq_constraints,
            vars,
            &extra_pts,
            Some(&deg2_block_rows),
            limits,
        );
    }
    None
}

/// Pure fallback: dynamically discover exact rational zeros (asymmetric, boundary, or symmetric)
/// of `target` on `{ eq_constraints == 0, weights >= 0 }` and run exact rational Facial Reduction!
#[allow(clippy::type_complexity)]
pub(super) fn solve_weighted_sos_dynamic_facial(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let nv = vars.len();
    let eval_f64 = |p: &Poly, x: &[f64]| -> f64 {
        let mut s = 0.0;
        for (m, c) in p.terms() {
            let mut t = c.to_f64().unwrap_or(0.0);
            for (i, v) in vars.iter().enumerate() {
                let e = m.powers().get(v).copied().unwrap_or(0);
                if e > 0 {
                    t *= x[i].powi(e as i32);
                }
            }
            s += t;
        }
        s
    };

    let obj = |x: &[f64]| -> f64 {
        let tv = eval_f64(target, x);
        let mut pen = tv * tv;
        for (eq_p, _) in eq_constraints {
            let ev = eval_f64(eq_p, x);
            pen += 100.0 * ev * ev;
        }
        for wb in weights {
            if wb.step_id.is_some() {
                let wv = eval_f64(&wb.poly, x);
                if wv < 0.0 {
                    pen += 1000.0 * wv * wv;
                }
            }
        }
        pen
    };

    let mut active_pts: Vec<Vec<BigRational>> = Vec::new();
    let mut try_add_pt = |pt: Vec<BigRational>| {
        if active_pts.len() >= 12 || active_pts.contains(&pt) {
            return;
        }
        if !eval_poly_at_pt(target, vars, &pt).is_zero() {
            return;
        }
        if !eq_constraints
            .iter()
            .all(|(p, _)| eval_poly_at_pt(p, vars, &pt).is_zero())
        {
            return;
        }
        if !weights
            .iter()
            .all(|wb| !eval_poly_at_pt(&wb.poly, vars, &pt).is_negative())
        {
            return;
        }
        active_pts.push(pt);
    };

    // Include `(c, ..., c)` for common rational `c` (`1, 1/2, 1/3, 2`, plus `0` for
    // inhomogeneous polynomials where `(0, ..., 0)` is a nontrivial zero!).
    if target.is_homogeneous().is_none() {
        try_add_pt(vec![BigRational::zero(); nv]);
    }
    for (num, den) in [(1i64, 1i64), (1, 2), (1, 3), (2, 1)] {
        let r = BigRational::new(BigInt::from(num), BigInt::from(den));
        try_add_pt(vec![r; nv]);
    }
    // For 2-variable inhomogeneous problems (e.g., orthant polynomials vanishing at `(0, 0)`
    // or small integer lattice points), scan `[-2..=2]^2` (25 points, < 0.02 ms).
    if nv == 2 && target.is_homogeneous().is_none() {
        for a in -2..=2i64 {
            for b in -2..=2i64 {
                try_add_pt(vec![
                    BigRational::from_integer(BigInt::from(a)),
                    BigRational::from_integer(BigInt::from(b)),
                ]);
            }
        }
    }
    // For 3-variable problems (e.g., sphere `a^2+b^2+c^2 = 9` with zeros `(-1, 2, 2)`),
    // scan the tiny `[-2..=2]^3` integer lattice (125 points, < 0.1 ms)!
    if nv == 3 {
        for a in -2..=2i64 {
            for b in -2..=2i64 {
                for c in -2..=2i64 {
                    try_add_pt(vec![
                        BigRational::from_integer(BigInt::from(a)),
                        BigRational::from_integer(BigInt::from(b)),
                        BigRational::from_integer(BigInt::from(c)),
                    ]);
                }
            }
        }
        // When `nv == 3` and there is a linear + quadratic equality pair (e.g. `a+b+c=2, a^2+b^2+c^2=2`),
        // solve exact pair-symmetric intersections `x_i = x_j = t` via rational quadratic roots!
        if let Some((lin_p, _)) = eq_constraints.iter().find(|(p, _)| p.degree() == 1)
            && let Some((quad_p, _)) = eq_constraints.iter().find(|(p, _)| p.degree() == 2)
        {
            for k in 0..3usize {
                let mut c_k = BigRational::zero();
                let mut c_t = BigRational::zero();
                let mut c_0 = BigRational::zero();
                for (m, c) in lin_p.terms() {
                    if m.degree() == 0 {
                        c_0 += c;
                    } else if m.powers().get(&vars[k]).copied().unwrap_or(0) == 1 {
                        c_k += c;
                    } else {
                        c_t += c;
                    }
                }
                if c_k.is_zero() {
                    continue;
                }
                // `x_k(t) = -(c_t/c_k)*t - (c_0/c_k)`
                let alpha = -&c_t / &c_k;
                let beta = -&c_0 / &c_k;
                let mut line: Vec<(BigRational, BigRational)> =
                    vec![(BigRational::zero(), BigRational::one()); 3];
                line[k] = (beta, alpha);
                if let Some(q1) = eval_poly_on_line(quad_p, vars, &line)
                    && poly1_deg(&q1) == 2
                {
                    let c_q = q1.first().cloned().unwrap_or_else(BigRational::zero);
                    let b_q = q1.get(1).cloned().unwrap_or_else(BigRational::zero);
                    let a_q = q1.get(2).cloned().unwrap_or_else(BigRational::zero);
                    let disc = &b_q * &b_q - BigRational::from_integer(4.into()) * &a_q * &c_q;
                    if !disc.is_negative() {
                        let nr = disc.numer().sqrt();
                        let dr = disc.denom().sqrt();
                        if &nr * &nr == *disc.numer() && &dr * &dr == *disc.denom() {
                            let sd = BigRational::new(nr, dr);
                            let two_a = BigRational::from_integer(2.into()) * &a_q;
                            for sgn in [-BigRational::one(), BigRational::one()] {
                                let t_root = (-&b_q + &sgn * &sd) / &two_a;
                                let mut pt = vec![t_root.clone(); 3];
                                pt[k] = &line[k].0 + &line[k].1 * &t_root;
                                try_add_pt(pt);
                            }
                        }
                    }
                }
            }
        }
    }

    // Fast numerical minimization from 16 deterministic starts to discover asymmetric rational zeros
    // (e.g., `(2, 4, 8)`, `(4/5, 1/5, 0)`, `(1/6, 1/6, 2/3)`).
    let mut seed: u64 = 0x9E37_79B9_7F4A_7C15 ^ (nv as u64);
    let mut next_u = || -> f64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed as f64) / (u64::MAX as f64)
    };
    for start in 0..16 {
        let mut x: Vec<f64> = (0..nv)
            .map(|i| {
                let u = next_u();
                if start == 0 {
                    (i + 1) as f64 * 2.0
                } else if start < 8 {
                    0.1 + 9.0 * u
                } else {
                    (u - 0.2) * 3.0
                }
            })
            .collect();
        let mut cur = obj(&x);
        let mut step = 1.0;
        for _ in 0..70 {
            let mut improved = false;
            for d in 0..nv {
                for dir in [-1.0, 1.0] {
                    let mut cand = x.clone();
                    cand[d] += dir * step;
                    let v = obj(&cand);
                    if v < cur - 1e-14 {
                        x = cand;
                        cur = v;
                        improved = true;
                    }
                }
            }
            if !improved {
                step *= 0.5;
                if step < 1e-7 {
                    break;
                }
            }
        }
        if cur < 1e-6 {
            let mut snapped = Vec::with_capacity(nv);
            let mut ok = true;
            for &xi in &x {
                if let Some(r) = snap_f64_rational(xi, 16) {
                    snapped.push(r);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                try_add_pt(snapped);
            }
        }
    }

    if active_pts.is_empty() {
        return None;
    }
    solve_weighted_sos_facial_at_points(
        target,
        sos_deg,
        weights,
        eq_constraints,
        vars,
        &active_pts,
        limits,
    )
}

fn snap_f64_rational(x: f64, max_den: i64) -> Option<BigRational> {
    if !x.is_finite() {
        return None;
    }
    let mut best: Option<(f64, i64, i64)> = None;
    for d in 1..=max_den {
        let n = (x * (d as f64)).round() as i64;
        let err = ((n as f64) / (d as f64) - x).abs();
        if err < 1e-3 && best.as_ref().is_none_or(|(be, _, _)| err < *be) {
            best = Some((err, n, d));
        }
    }
    let (_, n, d) = best?;
    Some(BigRational::new(BigInt::from(n), BigInt::from(d)))
}

#[allow(clippy::type_complexity)]
fn solve_weighted_sos_facial_at_points(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    active_pts: &[Vec<BigRational>],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    solve_weighted_sos_facial_with_rows(
        target,
        sos_deg,
        weights,
        eq_constraints,
        vars,
        active_pts,
        None,
        limits,
    )
}

#[allow(clippy::type_complexity, clippy::too_many_arguments)]
fn solve_weighted_sos_facial_with_rows(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    active_pts: &[Vec<BigRational>],
    extra_block_rows: Option<&[Vec<Vec<BigRational>>]>,
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let mut poly_bases: Vec<Vec<Poly>> = Vec::with_capacity(weights.len());
    let mut any_reduced = false;
    for (bk, wb) in weights.iter().enumerate() {
        let mut mat: Vec<Vec<BigRational>> = active_pts
            .iter()
            .filter(|pt| eval_poly_at_pt(&wb.poly, vars, pt).is_positive())
            .map(|pt| {
                wb.basis
                    .iter()
                    .map(|m| eval_monom_at_pt(m, vars, pt))
                    .collect()
            })
            .collect();
        if let Some(extra) = extra_block_rows
            && let Some(rows) = extra.get(bk)
        {
            for row in rows {
                if row.len() == wb.basis.len() {
                    mat.push(row.clone());
                }
            }
        }
        if mat.is_empty() {
            let mut pb = Vec::with_capacity(wb.basis.len());
            for m in &wb.basis {
                pb.push(monomial_to_poly(m, limits)?);
            }
            poly_bases.push(pb);
        } else {
            let null_vecs = rational_nullspace_basis(mat, wb.basis.len())?;
            if null_vecs.len() < wb.basis.len() {
                any_reduced = true;
            }
            let mut pb = Vec::with_capacity(null_vecs.len());
            for nv in null_vecs {
                let mut p = Poly::zero();
                for (ci, coeff) in nv.iter().enumerate() {
                    if !coeff.is_zero() {
                        let mp = monomial_to_poly(&wb.basis[ci], limits)?;
                        p = p.add(&mp.scale(coeff), limits).ok()?;
                    }
                }
                pb.push(p);
            }
            poly_bases.push(pb);
        }
    }
    if !any_reduced {
        return None;
    }

    solve_weighted_sos_with_poly_bases(
        target,
        sos_deg,
        weights,
        &poly_bases,
        eq_constraints,
        vars,
        true,
        limits,
    )
}

#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub(super) fn solve_weighted_sos_with_poly_bases(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    poly_bases: &[Vec<Poly>],
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
    allow_rref_refine: bool,
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let is_homog = target.is_homogeneous().is_some();
    let mut eq_bases: Vec<Vec<Monomial>> = Vec::new();
    for (eq_p, _) in eq_constraints {
        let eq_deg = eq_p.degree();
        if eq_deg <= sos_deg {
            let max_m_deg = (sos_deg - eq_deg).min(4);
            eq_bases.push(gen_monomials(vars, 0, max_m_deg));
        } else {
            eq_bases.push(Vec::new());
        }
    }

    let min_t_deg = if is_homog { sos_deg } else { 0 };
    let all_monoms = gen_monomials(vars, min_t_deg, sos_deg);
    let monom_idx: BTreeMap<Monomial, usize> = all_monoms
        .iter()
        .enumerate()
        .map(|(i, m)| (m.clone(), i))
        .collect();
    let n_eq_rows = all_monoms.len();

    let mut total_vars = 0usize;
    let mut block_offsets: Vec<(usize, usize)> = Vec::new();
    for pb in poly_bases {
        let rm = pb.len();
        block_offsets.push((total_vars, rm));
        total_vars += rm * (rm + 1) / 2;
    }
    let mut eq_var_offsets: Vec<(usize, usize)> = Vec::new();
    for basis in &eq_bases {
        eq_var_offsets.push((total_vars, basis.len()));
        total_vars += basis.len();
    }
    if total_vars == 0 || total_vars > 1600 {
        return None;
    }

    let mut col_entries: Vec<Vec<(usize, f64)>> = vec![Vec::new(); total_vars];
    let mut b = vec![0.0f64; n_eq_rows];
    for (m, c) in target.terms() {
        if let Some(&row) = monom_idx.get(m) {
            b[row] = c.to_f64()?;
        }
    }

    let sqrt2 = std::f64::consts::SQRT_2;
    let mut cones: Vec<SupportedConeT<f64>> = vec![SupportedConeT::ZeroConeT(n_eq_rows)];
    let mut cur_row = n_eq_rows;

    for (bk, wb) in weights.iter().enumerate() {
        let (offset, rm) = block_offsets[bk];
        if rm == 0 {
            continue;
        }
        let svec_len = rm * (rm + 1) / 2;
        cones.push(SupportedConeT::PSDTriangleConeT(rm));
        let mut idx_in_block = 0usize;
        for col in 0..rm {
            for row in 0..=col {
                let var_id = offset + idx_in_block;
                let mult = if row == col { 1.0 } else { 2.0 };
                let svec_scale = if row == col { 1.0 } else { sqrt2 };
                col_entries[var_id].push((cur_row + idx_in_block, -svec_scale));
                let prod = poly_bases[bk][row]
                    .mul(&poly_bases[bk][col], limits)
                    .ok()?
                    .mul(&wb.poly, limits)
                    .ok()?;
                for (pm, pc) in prod.terms() {
                    if let Some(&r) = monom_idx.get(pm) {
                        let v = pc.to_f64()? * mult;
                        if v != 0.0 {
                            col_entries[var_id].push((r, v));
                        }
                    }
                }
                idx_in_block += 1;
            }
        }
        cur_row += svec_len;
    }

    for (ei, ((eq_p, _), basis)) in eq_constraints.iter().zip(&eq_bases).enumerate() {
        let (offset, len) = eq_var_offsets[ei];
        for (bi, bm) in basis.iter().enumerate().take(len) {
            let var_id = offset + bi;
            for (em, ec) in eq_p.terms() {
                if let Ok(prod_m) = bm.mul(em, limits)
                    && let Some(&r) = monom_idx.get(&prod_m)
                {
                    let v = -ec.to_f64()?;
                    if v != 0.0 {
                        col_entries[var_id].push((r, v));
                    }
                }
            }
        }
    }

    let total_rows = cur_row;
    let mut full_b = vec![0.0f64; total_rows];
    full_b[..n_eq_rows].copy_from_slice(&b);

    let mut q_obj = vec![0.0f64; total_vars];
    for &(offset, rm) in &block_offsets {
        if rm == 0 {
            continue;
        }
        let mut idx_in_block = 0usize;
        for col in 0..rm {
            for row in 0..=col {
                if row == col {
                    q_obj[offset + idx_in_block] = 1e-3;
                }
                idx_in_block += 1;
            }
        }
    }

    let sol = &solve_sdp(col_entries, &full_b, &cones, &q_obj, 150, 0.0)?;
    for max_denom in repair_modes(sol, true) {
        let mut r_mats: Vec<Vec<Vec<BigRational>>> = Vec::with_capacity(weights.len());
        let mut snap_ok = true;
        for &(offset, rm) in &block_offsets {
            let mut r = vec![vec![BigRational::zero(); rm]; rm];
            let mut idx = 0usize;
            for col in 0..rm {
                for row in 0..=col {
                    let raw = sol[offset + idx];
                    let val = if raw.abs() < 1e-7 {
                        BigRational::zero()
                    } else if let Some(v) = snap_gram_entry(raw, max_denom) {
                        v
                    } else {
                        snap_ok = false;
                        break;
                    };
                    r[row][col] = val.clone();
                    r[col][row] = val;
                    idx += 1;
                }
                if !snap_ok {
                    break;
                }
            }
            if !snap_ok {
                break;
            }
            r_mats.push(r);
        }
        if !snap_ok {
            continue;
        }

        let mut eq_mults: Vec<(Poly, usize)> = Vec::new();
        for (ei, ((_, eq_step), basis)) in eq_constraints.iter().zip(&eq_bases).enumerate() {
            let (offset, len) = eq_var_offsets[ei];
            let mut h = Poly::zero();
            for (bi, bm) in basis.iter().enumerate().take(len) {
                let raw = sol[offset + bi];
                if raw.abs() >= 1e-7 {
                    let Some(c) = snap_gram_entry(raw, max_denom) else {
                        snap_ok = false;
                        break;
                    };
                    let Some(mp) = monomial_to_poly(bm, limits) else {
                        snap_ok = false;
                        break;
                    };
                    let Ok(nh) = h.add(&mp.scale(&c), limits) else {
                        snap_ok = false;
                        break;
                    };
                    h = nh;
                }
            }
            if !snap_ok {
                break;
            }
            if !h.is_zero() {
                eq_mults.push((h, *eq_step));
            }
        }
        if !snap_ok {
            continue;
        }

        let mut approx = Poly::zero();
        for (bk, wb) in weights.iter().enumerate() {
            let rm = poly_bases[bk].len();
            let mut quad = Poly::zero();
            for i in 0..rm {
                for j in i..rm {
                    let c = &r_mats[bk][i][j];
                    if c.is_zero() {
                        continue;
                    }
                    let coeff = if i == j { c.clone() } else { c + c };
                    let Ok(pij) = poly_bases[bk][i].mul(&poly_bases[bk][j], limits) else {
                        snap_ok = false;
                        break;
                    };
                    let Ok(nq) = quad.add(&pij.scale(&coeff), limits) else {
                        snap_ok = false;
                        break;
                    };
                    quad = nq;
                }
                if !snap_ok {
                    break;
                }
            }
            if !snap_ok {
                break;
            }
            if !quad.is_zero() {
                let Ok(wquad) = quad.mul(&wb.poly, limits) else {
                    snap_ok = false;
                    break;
                };
                let Ok(na) = approx.add(&wquad, limits) else {
                    snap_ok = false;
                    break;
                };
                approx = na;
            }
        }
        if !snap_ok {
            continue;
        }
        for (h, eq_step) in &eq_mults {
            if let Some((eq_p, _)) = eq_constraints.iter().find(|(_, s)| s == eq_step) {
                let Ok(prod) = h.mul(eq_p, limits) else {
                    snap_ok = false;
                    break;
                };
                let Ok(na) = approx.sub(&prod, limits) else {
                    snap_ok = false;
                    break;
                };
                approx = na;
            }
        }
        if !snap_ok {
            continue;
        }

        let Ok(residual) = target.sub(&approx, limits) else {
            continue;
        };
        if !residual.is_zero()
            && !exact_linear_repair_residual(
                &residual,
                weights,
                poly_bases,
                eq_constraints,
                &eq_bases,
                &mut r_mats,
                &mut eq_mults,
                limits,
            )
        {
            continue;
        }

        let mut out_blocks = Vec::new();
        let mut ldlt_ok = true;
        for (bk, wb) in weights.iter().enumerate() {
            if poly_bases[bk].is_empty() {
                continue;
            }
            if let Some(ldlt) = rational_ldlt_polys(&r_mats[bk], &poly_bases[bk], limits) {
                if !ldlt.is_empty() {
                    out_blocks.push((wb.step_id, ldlt));
                }
            } else {
                ldlt_ok = false;
                break;
            }
        }
        if ldlt_ok {
            return Some((out_blocks, eq_mults));
        }
    }
    if allow_rref_refine
        && let Some(res) = refine_poly_bases_via_rref(
            target,
            sos_deg,
            weights,
            poly_bases,
            eq_constraints,
            &block_offsets,
            sol,
            vars,
            limits,
        )
    {
        return Some(res);
    }
    crate::diagnostics::record(|e| e.exact_reconstruction_failure += 1);
    None
}

/// Generate exact 1D rational lines `x(t)` that satisfy a single linear equality constraint
/// `sum c_i * x_i = K` (`deg == 1`) identically, enabling exact `Q[t]` GCD facial reduction
/// on boundary edges `(t, (K - c_i*t)/c_j, 0)` and symmetric lines `((K - (c_i+c_j)*t)/c_k, t, t)`
/// (e.g. `(4/5, 1/5, 0)` on `a+b+c=1`, `(2, 1, 0)` on `a+b+c=3`, `(2, 1/2, 1/2)` on `a+b+c=3`).
fn linear_eq_rational_lines(
    nv: usize,
    eq_constraints: &[(Poly, usize)],
    vars: &[String],
) -> Vec<Vec<(BigRational, BigRational)>> {
    let mut lines = Vec::new();
    if eq_constraints.len() != 1 || !(2..=4).contains(&nv) {
        return lines;
    }
    let eq_p = &eq_constraints[0].0;
    if eq_p.degree() != 1 {
        return lines;
    }
    let mut coeffs = vec![BigRational::zero(); nv];
    let mut const_term = BigRational::zero();
    for (m, c) in eq_p.terms() {
        if m.degree() == 0 {
            const_term = c.clone();
        } else if m.degree() == 1
            && let Some((v, _)) = m.powers().iter().next()
            && let Some(vi) = vars.iter().position(|pv| pv == v)
        {
            coeffs[vi] = c.clone();
        }
    }
    // `sum coeffs[i] * x_i = k_val` where `k_val = -const_term`.
    let k_val = -const_term;
    let z = BigRational::zero();
    let one = BigRational::one();

    // 1. Pair boundary edges: `x_i = t`, `x_j = (k_val - c_i * t) / c_j`, all others `0`.
    for i in 0..nv {
        for j in (i + 1)..nv {
            if !coeffs[j].is_zero() {
                let mut l = vec![(z.clone(), z.clone()); nv];
                l[i] = (z.clone(), one.clone());
                l[j] = (&k_val / &coeffs[j], -&coeffs[i] / &coeffs[j]);
                lines.push(l);
            }
        }
    }
    // 2. Symmetric interior lines: all `k != idx` equal `t`, `x_idx = (k_val - sum_{k!=idx} c_k * t) / c_idx`.
    for idx in 0..nv {
        if !coeffs[idx].is_zero() {
            let mut sum_other = z.clone();
            for (k, ck) in coeffs.iter().enumerate() {
                if k != idx {
                    sum_other += ck;
                }
            }
            let mut l = vec![(z.clone(), one.clone()); nv];
            l[idx] = (&k_val / &coeffs[idx], -sum_other / &coeffs[idx]);
            lines.push(l);
        }
    }
    // 3. For `nv == 4`, also 2-2 symmetric lines `x_a = x_b = t`, `x_c = x_d = (k_val - (c_a+c_b)*t)/(c_c+c_d)`.
    if nv == 4 {
        for (a, b, c, d) in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)] {
            let sum_cd = &coeffs[c] + &coeffs[d];
            if !sum_cd.is_zero() {
                let sum_ab = &coeffs[a] + &coeffs[b];
                let mut l = vec![(z.clone(), z.clone()); 4];
                l[a] = (z.clone(), one.clone());
                l[b] = (z.clone(), one.clone());
                let cd_val = (&k_val / &sum_cd, -sum_ab / &sum_cd);
                l[c] = cd_val.clone();
                l[d] = cd_val;
                lines.push(l);
            }
        }
    }
    lines
}

/// Jacobi symmetric eigendecomposition for a small `m x m` symmetric matrix (`m <= 40`).
/// Returns `(eigenvalues, eigenvectors_as_rows)`.
fn jacobi_symmetric_eigh(a_in: &[Vec<f64>]) -> (Vec<f64>, Vec<Vec<f64>>) {
    let m = a_in.len();
    let mut a = a_in.to_vec();
    let mut v = vec![vec![0.0f64; m]; m];
    for (i, row) in v.iter_mut().enumerate() {
        row[i] = 1.0;
    }
    let max_sweeps = 60usize;
    for _ in 0..max_sweeps {
        let mut max_off = 0.0f64;
        for (p, row_p) in a.iter().enumerate() {
            for &val in row_p.iter().skip(p + 1) {
                let av = val.abs();
                if av > max_off {
                    max_off = av;
                }
            }
        }
        if max_off < 1e-13 {
            break;
        }
        for p in 0..m {
            for q in (p + 1)..m {
                let apq = a[p][q];
                if apq.abs() < 1e-14 {
                    continue;
                }
                let app = a[p][p];
                let aqq = a[q][q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p][p] = app - t * apq;
                a[q][q] = aqq + t * apq;
                a[p][q] = 0.0;
                a[q][p] = 0.0;
                for r in 0..m {
                    if r != p && r != q {
                        let arp = a[r][p];
                        let arq = a[r][q];
                        let nrp = c * arp - s * arq;
                        let nrq = s * arp + c * arq;
                        a[r][p] = nrp;
                        a[p][r] = nrp;
                        a[r][q] = nrq;
                        a[q][r] = nrq;
                    }
                    let vrp = v[r][p];
                    let vrq = v[r][q];
                    v[r][p] = c * vrp - s * vrq;
                    v[r][q] = s * vrp + c * vrq;
                }
            }
        }
    }
    let evals: Vec<f64> = (0..m).map(|i| a[i][i]).collect();
    let evecs: Vec<Vec<f64>> = (0..m)
        .map(|col| (0..m).map(|row| v[row][col]).collect())
        .collect();
    (evals, evecs)
}

/// Compute float64 Reduced Row Echelon Form (RREF) of an `r x m` matrix so degenerate
/// eigenspaces rotate into a canonical basis with clean rational entries.
fn float_rref(mut mat: Vec<Vec<f64>>, m: usize) -> Vec<Vec<f64>> {
    let rows = mat.len();
    let mut piv_row = 0usize;
    for col in 0..m {
        if piv_row >= rows {
            break;
        }
        let mut best_r = piv_row;
        let mut best_v = mat[piv_row][col].abs();
        for (r, row) in mat.iter().enumerate().skip(piv_row + 1) {
            let av = row[col].abs();
            if av > best_v {
                best_v = av;
                best_r = r;
            }
        }
        if best_v < 1e-4 {
            continue;
        }
        mat.swap(piv_row, best_r);
        let pv = mat[piv_row][col];
        for entry in &mut mat[piv_row] {
            *entry /= pv;
        }
        let piv_copy = mat[piv_row].clone();
        for (r, row) in mat.iter_mut().enumerate() {
            if r == piv_row {
                continue;
            }
            let factor = row[col];
            if factor.abs() > 1e-12 {
                for (c, &pc) in piv_copy.iter().enumerate() {
                    row[c] -= factor * pc;
                }
            }
        }
        piv_row += 1;
    }
    mat.truncate(piv_row);
    mat
}

/// Automatic RREF Numerical-to-Exact Nullspace Facial Reduction:
/// When Clarabel returns a numerically valid Gram solution `sol` whose exact rational
/// reconstruction failed (typically because `Q_bk` has boundary/interior zero eigenvalues
/// that perturb slightly negative upon snapping), extracts the numerical nullspace of each
/// block via Jacobi eigendecomposition, canonicalizes it via RREF, snaps the RREF rows to
/// exact `BigRational` constraints `C_bk`, and re-solves the strictly feasible reduced SDP
/// `Q_bk = V_bk * R_bk * V_bk^T` (`V_bk = ker(C_bk)`). 100% sound in L0 because any exact
/// rational `V_bk` with `R_bk >= 0` yields a valid exact SOS identity.
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub(super) fn solve_weighted_sos_rref_nullspace_facial(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    eq_constraints: &[(Poly, usize)],
    block_offsets: &[(usize, usize)],
    sol: &[f64],
    vars: &[String],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let max_sol = if vars.len() <= 3 { 200 } else { 130 };
    if crate::search::deadline_exceeded() || weights.is_empty() || sol.len() > max_sol {
        return None;
    }
    let poly_bases: Vec<Vec<Poly>> = weights
        .iter()
        .map(|wb| {
            wb.basis
                .iter()
                .map(|m| monomial_to_poly(m, limits))
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()?;
    refine_poly_bases_via_rref(
        target,
        sos_deg,
        weights,
        &poly_bases,
        eq_constraints,
        block_offsets,
        sol,
        vars,
        limits,
    )
}

/// Secondary RREF Numerical-to-Exact Nullspace Facial Reduction on ANY polynomial basis
/// `poly_bases` (unreduced monomial basis, `(c,...,c)` facial basis from `facial.rs`, or
/// multi-point facial basis from `multipoint.rs`). Composes `new_basis = V_bk * poly_bases[bk]`
/// where `V_bk = ker(RREF_snapped(nullspace(R_bk)))` and runs at most 2 bounded (`<= 350 ms`)
/// reduced SDP solves with zero risk of timeouts.
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub(super) fn refine_poly_bases_via_rref(
    target: &Poly,
    sos_deg: u32,
    weights: &[WeightBlock],
    poly_bases: &[Vec<Poly>],
    eq_constraints: &[(Poly, usize)],
    block_offsets: &[(usize, usize)],
    sol: &[f64],
    vars: &[String],
    limits: PolyLimits,
) -> Option<(
    Vec<(Option<usize>, Vec<(BigRational, Poly)>)>,
    Vec<(Poly, usize)>,
)> {
    let max_sol = if vars.len() <= 3 { 200 } else { 130 };
    if crate::search::deadline_exceeded() || weights.is_empty() || sol.len() > max_sol {
        return None;
    }
    let _rref_guard =
        crate::search::DeadlineGuard::enter_duration(std::time::Duration::from_millis(220));
    let mut block_eigs: Vec<Option<(Vec<f64>, Vec<Vec<f64>>, f64)>> =
        Vec::with_capacity(weights.len());
    for &(offset, m) in block_offsets {
        if !(2..=36).contains(&m) {
            block_eigs.push(None);
            continue;
        }
        let mut q = vec![vec![0.0f64; m]; m];
        let mut idx = 0usize;
        for col in 0..m {
            for row in 0..=col {
                let val = sol[offset + idx];
                q[row][col] = val;
                q[col][row] = val;
                idx += 1;
            }
        }
        let (evals, evecs) = jacobi_symmetric_eigh(&q);
        let max_eig = evals.iter().fold(0.0f64, |acc, &e| acc.max(e.abs()));
        if max_eig <= 1e-12 {
            block_eigs.push(None);
        } else {
            block_eigs.push(Some((evals, evecs, max_eig)));
        }
    }

    let mut tried_sigs: Vec<Vec<Vec<BigRational>>> = Vec::new();
    for &(rel_tol, max_denom, snap_err_tol) in
        &[(2e-5f64, 128i64, 2e-3f64), (4e-4f64, 1024i64, 5e-3f64)]
    {
        if crate::search::deadline_exceeded() {
            return None;
        }
        let mut new_poly_bases: Vec<Vec<Poly>> = Vec::with_capacity(weights.len());
        let mut sig_rows: Vec<Vec<BigRational>> = Vec::new();
        let mut any_reduced = false;
        let mut build_ok = true;
        for (bk, eig_opt) in block_eigs.iter().enumerate() {
            let m = poly_bases[bk].len();
            let Some((evals, evecs, max_eig)) = eig_opt else {
                new_poly_bases.push(poly_bases[bk].clone());
                continue;
            };
            let null_vecs: Vec<Vec<f64>> = evals
                .iter()
                .zip(evecs.iter())
                .filter(|&(&ev, _)| ev <= rel_tol * max_eig)
                .map(|(_, vec)| vec.clone())
                .collect();
            if null_vecs.is_empty() || null_vecs.len() >= m {
                new_poly_bases.push(poly_bases[bk].clone());
                continue;
            }
            let rref = float_rref(null_vecs, m);
            let mut snapped_rows = Vec::new();
            for row in &rref {
                let mut qrow = Vec::with_capacity(m);
                let mut row_ok = true;
                for &val in row {
                    if val.abs() < 1e-5 {
                        qrow.push(BigRational::zero());
                    } else if let Some(sr) = snap_rational(val, max_denom) {
                        let Some(sf) = sr.to_f64() else {
                            row_ok = false;
                            break;
                        };
                        if (sf - val).abs() > snap_err_tol * (1.0 + val.abs()) {
                            row_ok = false;
                            break;
                        }
                        qrow.push(sr);
                    } else {
                        row_ok = false;
                        break;
                    }
                }
                if row_ok && qrow.iter().any(|c| !c.is_zero()) {
                    snapped_rows.push(qrow);
                }
            }
            if snapped_rows.is_empty() {
                new_poly_bases.push(poly_bases[bk].clone());
                continue;
            }
            sig_rows.extend(snapped_rows.iter().cloned());
            let Some(null_basis) = rational_nullspace_basis(snapped_rows, m) else {
                new_poly_bases.push(poly_bases[bk].clone());
                continue;
            };
            if null_basis.len() < m {
                any_reduced = true;
            }
            let mut composed = Vec::with_capacity(null_basis.len());
            for nv in null_basis {
                let mut p = Poly::zero();
                for (ci, coeff) in nv.iter().enumerate() {
                    if !coeff.is_zero() {
                        let Ok(np) = p.add(&poly_bases[bk][ci].scale(coeff), limits) else {
                            build_ok = false;
                            break;
                        };
                        p = np;
                    }
                }
                if !build_ok {
                    break;
                }
                composed.push(p);
            }
            if !build_ok {
                break;
            }
            new_poly_bases.push(composed);
        }
        if !build_ok || !any_reduced {
            continue;
        }
        if tried_sigs.contains(&sig_rows) {
            continue;
        }
        tried_sigs.push(sig_rows);
        if let Some(res) = solve_weighted_sos_with_poly_bases(
            target,
            sos_deg,
            weights,
            &new_poly_bases,
            eq_constraints,
            vars,
            false,
            limits,
        ) {
            return Some(res);
        }
    }
    None
}
