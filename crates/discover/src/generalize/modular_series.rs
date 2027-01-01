//! Recover a monic relation from a formal series. No target weights enter the fit.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use verify::modular_series::{
    CubicGoal, CubicTransfer, Curve, Goal, Proof, QuadraticGoal, QuarticGoal,
};

fn product(a: &[Z], b: &[Z]) -> Vec<Z> {
    let mut out = vec![Z::zero(); a.len()];
    // Substitution q -> q^d leaves nonzero terms only at multiples of d.
    let right = b
        .iter()
        .enumerate()
        .filter(|(_, x)| !x.is_zero())
        .collect::<Vec<_>>();
    for (i, x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for &(j, y) in &right {
            if i + j >= out.len() {
                break;
            }
            out[i + j] += x * y;
        }
    }
    out
}

fn fit_raw(degree: u8, signature: u8) -> Option<(Curve, Vec<Z>)> {
    if !matches!(degree, 2..=7 | 11 | 13) {
        return None;
    }
    probe(degree, signature)
}

// The probe also covers degrees outside the verifier domain.
// A successful fit alone does not imply proof acceptance.
fn probe(degree: u8, signature: u8) -> Option<(Curve, Vec<Z>)> {
    if !(2..=31).contains(&degree) {
        return None;
    }
    let d = degree as usize;
    let m = d + 1;
    let size = m * m + 8;
    let (constant, power) = match signature {
        2 => (16, 8),
        3 => (27, 12),
        4 => (64, 24),
        _ => return None,
    };
    let mut x = vec![Z::zero(); size];
    x[1] = Z::from(constant);
    for j in 1..size {
        for _ in 0..power {
            if signature == 2 && j % 2 == 1 {
                for k in j..size {
                    let v = x[k - j].clone();
                    x[k] += v;
                }
            } else {
                for k in (j..size).rev() {
                    let mut v = x[k - j].clone();
                    if signature == 3 && k >= 2 * j {
                        v += &x[k - 2 * j];
                    }
                    x[k] += v;
                }
            }
        }
    }
    let mut y = vec![Z::zero(); size];
    for k in 1..=(size - 1) / d {
        y[d * k] = x[k].clone();
    }
    let powers = |s: &[Z]| {
        let mut p = vec![s.to_vec()];
        for i in 0..d {
            p.push(product(&p[i], s));
        }
        p
    };
    let a = powers(&x);
    let b = powers(&y);
    let mut residual: Vec<_> = a[d].iter().zip(&b[d]).map(|(x, y)| x + y).collect();
    let mut coeffs = vec![vec![Z::zero(); d]; d];
    // x^i y^j first contributes at order i+dj. These orders are distinct.
    for (j, bj) in b.iter().take(d).enumerate() {
        for (i, ai) in a.iter().take(d).enumerate() {
            let column = product(ai, bj);
            let pivot = i + 1 + d * (j + 1);
            let c = -&residual[pivot] / &column[pivot];
            for (v, w) in residual.iter_mut().zip(column) {
                *v += &c * w;
            }
            coeffs[i][j] = c;
        }
    }
    if residual.iter().any(|v| !v.is_zero()) {
        return None;
    }
    let mut poly = trace_polynomial(&coeffs)?;
    let mut traces = vec![];
    for t in -4096i64..=4096 {
        while poly.len() > 1 {
            let mut work = poly.clone();
            for j in (1..work.len()).rev() {
                let k = &work[j] * t;
                work[j - 1] += k;
            }
            if !work[0].is_zero() {
                break;
            }
            traces.push(t);
            poly = work[1..].to_vec();
        }
    }
    Some((
        Curve {
            degree,
            coeffs,
            traces,
        },
        poly,
    ))
}
fn trace_polynomial(coeffs: &[Vec<Z>]) -> Option<Vec<Z>> {
    let m = coeffs.len() + 1;
    if coeffs.iter().any(|r| r.len() != coeffs.len()) {
        return None;
    }
    // X^(-m) times the complementary polynomial. Write it in T=X+1/X.
    let mut diag = vec![Z::zero(); m + 1];
    diag[m] = Z::one();
    for (i, row) in coeffs.iter().enumerate() {
        for (j, c) in row.iter().enumerate() {
            if c != &coeffs[j][i] {
                return None;
            }
            if i >= j {
                diag[i - j] += c;
            }
        }
    }
    let mut prev = vec![Z::from(2)];
    let mut cur = vec![Z::zero(), Z::one()];
    let mut poly = vec![Z::zero(); m + 1];
    poly[0] = diag[0].clone();
    for c in &diag[1..] {
        for (p, a) in poly.iter_mut().zip(&cur) {
            *p += a * c;
        }
        let mut next = vec![Z::zero()];
        next.extend(cur.iter().cloned());
        for (a, b) in next.iter_mut().zip(prev) {
            *a -= b;
        }
        prev = cur;
        cur = next;
    }
    Some(poly)
}

// Only residues that are roots modulo M can represent integer roots.
// Always divide over the integers before recording a trace.
fn large_roots(curve: &mut Curve, p: &mut Vec<Z>) -> Option<()> {
    use num_traits::ToPrimitive;
    const M: i64 = 65537;
    let residues = p
        .iter()
        .map(|v| (v % M).to_i64())
        .collect::<Option<Vec<_>>>()?;
    for r in 0..M {
        if residues.iter().rev().fold(0i64, |x, y| (r * x + y) % M) != 0 {
            continue;
        }
        for k in -16..=15 {
            let t = r + M * k;
            if !(4097..=1_000_000).contains(&t.abs()) {
                continue;
            }
            while p.len() > 1 {
                let mut q = p.clone();
                for j in (1..q.len()).rev() {
                    let v = &q[j] * t;
                    q[j - 1] += v;
                }
                if !q[0].is_zero() {
                    break;
                }
                curve.traces.push(t);
                *p = q.split_off(1);
            }
        }
    }
    curve.traces.sort_unstable();
    Some(())
}

pub fn fit(degree: u8, signature: u8) -> Option<Curve> {
    let (mut curve, mut rem) = fit_raw(degree, signature)?;
    if degree > 7 {
        large_roots(&mut curve, &mut rem)?;
    }
    rem.iter().all(|x| x >= &Z::zero()).then_some(curve)
}

// Find a sign change above the smaller roots. A fixed-point estimate
// proposes a quadratic. Exact division checks every proposal.
fn outer_factor(p: &[Z]) -> Option<[Z; 3]> {
    use num_traits::{Signed, ToPrimitive};
    const SCALE: i64 = 1 << 38;
    let negative = |x: i64| {
        let mut value = Z::zero();
        for (i, c) in p.iter().rev().enumerate() {
            value = value * x + (c << (38 * i));
        }
        value.is_negative()
    };
    let mut hi = SCALE * (1 << 20);
    while hi > 4 * SCALE && !negative(hi / 2) {
        hi /= 2;
    }
    let mut lo = hi / 2;
    if !negative(lo) || negative(hi) {
        return None;
    }
    while hi - lo > 1 {
        let mid = (hi + lo) / 2;
        if negative(mid) { lo = mid } else { hi = mid }
    }
    for l in (1.max(lo / SCALE - 64)..=lo / SCALE).rev() {
        let h = ((Z::from(lo) * (lo - l * SCALE) + (Z::one() << 75usize)) >> 76usize).to_i64()?;
        if !(1..=1_000_000).contains(&h) {
            continue;
        }
        let mut q = p.to_vec();
        for j in (2..q.len()).rev() {
            let v = q[j].clone();
            q[j - 1] += &v * l;
            q[j - 2] += v * h;
        }
        if q[0].is_zero() && q[1].is_zero() {
            return Some([Z::from(-h), Z::from(-l), Z::one()]);
        }
    }
    None
}

pub fn extended() -> Vec<(QuadraticGoal, Curve)> {
    let mut out = vec![];
    for signature in 2..=4 {
        for d in [11, 13] {
            if let Some((curve, rem)) = fit_raw(d, signature)
                && let Some(f) = outer_factor(&rem)
                && let Some(g) = quadratic(&curve, signature, &f)
                && curve.check_quadratic(&g).is_some()
            {
                out.push((g, curve));
            }
        }
    }
    out
}

// For simple and double factors, p / gcd(p,p')^2 keeps just the
// simple factors. Reject any division with a nonzero remainder.
fn simple_part(p: &[Z]) -> Option<Vec<Z>> {
    use algebra::field::{Polynomial, Ring};
    let original = Polynomial::new(p.iter().cloned().map(Q::from_integer).collect())?;
    let mut a = original.clone();
    let mut b = Polynomial::new(
        p.iter()
            .enumerate()
            .skip(1)
            .map(|(i, v)| Q::from_integer(v * i))
            .collect(),
    )?;
    while !b.zero_test()? {
        let (_, r) = a.div_rem(&b)?;
        a = b;
        b = r;
    }
    let (q, r) = original.div_rem(&a.times(&a)?)?;
    if !r.zero_test()? {
        return None;
    }
    let lead = q.coefficients().last()?;
    q.coefficients()
        .iter()
        .map(|x| {
            let v = x / lead;
            v.is_integer().then(|| v.to_integer())
        })
        .collect()
}

fn cubic_candidate(signature: u8, degree: u8) -> Option<(CubicGoal, Curve)> {
    let (mut curve, mut p) = fit_raw(degree, signature)?;
    large_roots(&mut curve, &mut p)?;
    let simple = simple_part(&p)?;
    cubic_from_factor(signature, curve, &simple)
}

fn cubic_from_factor(signature: u8, curve: Curve, simple: &[Z]) -> Option<(CubicGoal, Curve)> {
    use num_traits::ToPrimitive;
    let [c, b, a, one] = simple else {
        return None;
    };
    if !one.is_one() {
        return None;
    }
    let coeff = [(-c).to_i64()?, (-b).to_i64()?, (-a).to_i64()?];
    let [offset, square] = coordinates(&curve, signature, coeff)?;
    Some((
        CubicGoal {
            signature,
            quadratic: coeff[2],
            linear: coeff[1],
            constant: coeff[0],
            offset,
            square,
        },
        curve,
    ))
}

/// Pick a candidate from the supplied library by degree and trace.
/// The verifier replays the parent before using its bound.
pub fn transfer_cubic(
    signature: u8,
    degree: u8,
    library: Vec<(Goal, Proof)>,
) -> Option<(CubicGoal, CubicTransfer)> {
    let (g, curve) = cubic_candidate(signature, degree)?;
    let lower = curve.traces.iter().copied().max().unwrap_or(2);
    let mut options = library
        .into_iter()
        .filter(|(goal, p)| {
            goal.signature == signature
                && p.chain.last().is_some_and(|c| c.degree < degree)
                && trace(goal).is_some_and(|t| t >= lower)
        })
        .collect::<Vec<_>>();
    options.sort_by_key(|(_, p)| {
        p.chain
            .iter()
            .map(|c| u64::from(c.degree).pow(2))
            .sum::<u64>()
    });
    for parent in options.into_iter().map(Some).chain(std::iter::once(None)) {
        let w = CubicTransfer {
            curve: curve.clone(),
            parent,
        };
        if w.check(&g).is_some() {
            return Some((g, w));
        }
    }
    None
}

pub fn cubic() -> Vec<(CubicGoal, Curve)> {
    let mut out = vec![];
    for signature in 2..=4 {
        for degree in [11, 13] {
            if let Some((g, c)) = cubic_candidate(signature, degree)
                && c.check_cubic(&g).is_some()
            {
                out.push((g, c));
            }
        }
    }
    out
}

mod compare;
pub use compare::same_series;
mod recovery;
pub use recovery::{RecoveryInput, recover};

// Evaluate in the basis 1,T,...,T^(N-1). Multiplication by T
// reduces the leading term with the monic trace equation.
fn coordinates<const N: usize>(c: &Curve, signature: u8, coeff: [i64; N]) -> Option<[[Q; N]; 2]> {
    let pair = |a: i64, b: i64| -> [Z; N] {
        if N == 1 {
            return std::array::from_fn(|_| Z::from(a) + Z::from(b) * coeff[0]);
        }
        std::array::from_fn(|i| {
            Z::from(match i {
                0 => a,
                1 => b,
                _ => 0,
            })
        })
    };
    let times_t = |v: &[Z; N]| -> [Z; N] {
        std::array::from_fn(|i| {
            let high = &v[N - 1] * coeff[i];
            if i == 0 { high } else { high + &v[i - 1] }
        })
    };
    let divide = |num: [Z; N], mut den: [Z; N]| -> Option<[Q; N]> {
        let mut rows = vec![vec![]; N];
        for _ in 0..N {
            for (row, x) in rows.iter_mut().zip(&den) {
                row.push(Q::from_integer(x.clone()));
            }
            den = times_t(&den);
        }
        for (row, x) in rows.iter_mut().zip(num) {
            row.push(Q::from_integer(-x));
        }
        let solution = super::series::unique(rows, N + 1, N)?;
        Some(std::array::from_fn(|i| solution[i].clone()))
    };
    let m = c.degree as usize + 1;
    let powers = |first: i64, initial: [Z; N]| {
        let mut list = vec![pair(first, 0), initial];
        for j in 2..=m {
            let prod = times_t(&list[j - 1]);
            list.push(std::array::from_fn(|k| &prod[k] - &list[j - 2][k]));
        }
        list
    };
    let plus = powers(2, pair(0, 1));
    let minus = powers(0, pair(1, 0));
    let mut second = plus[m].each_ref().map(|v| v * (m * m));
    let mut slope = minus[m].each_ref().map(|v| -(v * m));
    for (i, row) in c.coeffs.iter().enumerate() {
        for (j, v) in row.iter().take(i + 1).enumerate() {
            let a = v * (i + j + 2).pow(2);
            if i == j {
                second[0] += a;
            } else {
                for k in 0..N {
                    second[k] += &a * &plus[i - j][k];
                    slope[k] -= v * (i - j) * &minus[i - j][k];
                }
            }
        }
    }
    let product = times_t(&slope);
    let offset = divide(second, std::array::from_fn(|k| &product[k] - &slope[k] * 2))?;
    let sine = match signature {
        2 => 4,
        3 => 3,
        4 => 2,
        _ => return None,
    };
    let d = 4 * i64::from(c.degree);
    let square = divide(pair(2 * sine, sine), pair(-2 * d, d))?;
    Some([offset, square])
}

fn quadratic(c: &Curve, signature: u8, rem: &[Z]) -> Option<QuadraticGoal> {
    use num_traits::ToPrimitive;
    let [constant, linear, leading] = rem else {
        return None;
    };
    if !leading.is_one() {
        return None;
    }
    let l = (-linear).to_i64()?;
    let h = (-constant).to_i64()?;
    let [offset, square] = coordinates(c, signature, [h, l])?;
    Some(QuadraticGoal {
        signature,
        linear: l,
        constant: h,
        offset,
        square,
    })
}

pub fn irrational() -> Vec<(QuadraticGoal, Curve)> {
    let mut out = vec![];
    for signature in 2..=4 {
        for d in 2..=7 {
            if let Some((curve, rem)) = fit_raw(d, signature)
                && let Some(g) = quadratic(&curve, signature, &rem)
                && curve.check_quadratic(&g).is_some()
            {
                out.push((g, curve));
            }
        }
    }
    out
}

// At the complementary point evaluate symmetric and antisymmetric
// powers by recurrence in t=X+1/X. No square root of X is needed.
fn predict(c: &Curve, t: i64, signature: u8) -> Option<Goal> {
    let m = usize::from(c.degree) + 1;
    let mut plus = vec![Z::from(2), Z::from(t)];
    let mut minus = vec![Z::zero(), Z::one()];
    for j in 2..=m {
        plus.push(&plus[j - 1] * t - &plus[j - 2]);
        minus.push(&minus[j - 1] * t - &minus[j - 2]);
    }
    let mut second = &plus[m] * (m * m);
    let mut slope = -(&minus[m] * m);
    for (i, row) in c.coeffs.iter().enumerate() {
        for (j, v) in row.iter().take(i + 1).enumerate() {
            let a = v * (i + j + 2).pow(2);
            if i == j {
                second += a;
            } else {
                second += a * &plus[i - j];
                slope -= v * (i - j) * &minus[i - j];
            }
        }
    }
    if slope.is_zero() {
        return None;
    }
    let ratio = Q::new(second, slope * (t - 2));
    let b = Q::from_integer(ratio.denom().clone());
    let sine = match signature {
        2 => 4,
        3 => 3,
        4 => 2,
        _ => return None,
    };
    let square = &b * &b * Z::from(sine * (t + 2)) / Z::from(4 * i64::from(c.degree) * (t - 2));
    for radical in 1..=256u32 {
        let r = &square / Z::from(radical);
        let multiple = Q::new(r.numer().sqrt(), r.denom().sqrt());
        if multiple.pow(2) == r {
            return Some(Goal {
                signature,
                rate: Q::new(4.into(), (t + 2).into()),
                weights: [ratio * &b, b],
                radical,
                multiple,
            });
        }
    }
    None
}

/// Extract a testable rule from exact factor multiplicities. The
/// hypothesis class uses two nonnegative exponents shared by all
/// signatures and a small integer scale per signature.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct TraceRule {
    powers: [u32; 2],
    scales: [u32; 3],
    multiplicity: u8,
}

fn represented(e: u32, d: u32, p: u32, q: u32, k: u32) -> bool {
    let mut i = 1u32;
    while e * i.pow(p) < d {
        let mut j = 1u32;
        while k * j.pow(q) < d {
            if e * i.pow(p) + k * j.pow(q) == d {
                return true;
            }
            if q == 0 {
                break;
            }
            j += 1;
        }
        if p == 0 {
            break;
        }
        i += 1;
    }
    false
}
pub fn infer_traces(rows: &[(u8, u8, u8, u8)]) -> Option<Vec<TraceRule>> {
    if rows.len() > 512
        || rows
            .iter()
            .any(|&(h, e, d, _)| !(2..=4).contains(&h) || e < 2 || e >= d || d > 31)
    {
        return None;
    }
    let multiplicity = rows.iter().map(|r| r.3).find(|&n| n > 0)?;
    if rows.iter().any(|r| r.3 != 0 && r.3 != multiplicity) {
        return None;
    }
    let mut rules = vec![];
    for p in 0..=4 {
        for q in 0..=4 {
            let scales = |h: u8| {
                (1..=8)
                    .filter(|&k| {
                        rows.iter().filter(|r| r.0 == h).all(|&(_, e, d, n)| {
                            represented(e.into(), d.into(), p, q, k) == (n > 0)
                        })
                    })
                    .collect::<Vec<_>>()
            };
            for a in scales(2) {
                for b in scales(3) {
                    for c in scales(4) {
                        rules.push(TraceRule {
                            powers: [p, q],
                            scales: [a, b, c],
                            multiplicity,
                        });
                    }
                }
            }
        }
    }
    Some(rules)
}

// Exploratory fits only. The proof checker has a separate degree cap.
pub fn trace_probe(h: u8, d: u8) -> Option<Curve> {
    if !matches!(d, 23 | 29 | 31) {
        return None;
    }
    Some(probe(d, h)?.0)
}

/// Each test is a candidate predictor of a finite series fit.
/// Search all conjunctions, retaining all shortest consistent ones.
fn features(h: u8, d: u8) -> u8 {
    let k = match h {
        2 => 16,
        3 => 27,
        4 => 64,
        _ => return 0,
    };
    let mut bits = 0;
    let predicates = [
        (2..d).all(|j| !d.is_multiple_of(j)),
        (2..=d).all(|j| !(d.is_multiple_of(j) && k % j == 0)),
        (2..=d)
            .take_while(|&j| j <= d / j)
            .all(|j| !d.is_multiple_of(j * j)),
        !d.is_multiple_of(2),
        d.isqrt().pow(2) != d,
    ];
    for (i, v) in predicates.into_iter().enumerate() {
        if v {
            bits |= 1 << i;
        }
    }
    bits
}

fn learn(data: &[(u8, u8, bool)]) -> Vec<u8> {
    let mut masks = (0u8..32)
        .filter(|&m| {
            data.iter()
                .all(|&(h, d, hit)| (features(h, d) & m == m) == hit)
        })
        .collect::<Vec<_>>();
    if let Some(n) = masks.iter().map(|m| m.count_ones()).min() {
        masks.retain(|m| m.count_ones() == n);
    }
    masks
}

pub fn fit_study() -> serde_json::Value {
    let mut data = vec![];
    let mut out = vec![];
    for degrees in [
        &[2, 3, 4, 5, 6, 7, 11, 13][..],
        &[8, 9, 10, 12, 14, 15],
        &[16, 17, 18, 19, 20],
    ] {
        let masks = learn(&data);
        let mut rows = vec![];
        for &d in degrees {
            for h in 2..=4 {
                let votes = masks
                    .iter()
                    .map(|m| features(h, d) & m == *m)
                    .collect::<Vec<_>>();
                let hit = probe(d, h).is_some();
                rows.push(serde_json::json!({"signature":h,"degree":d,"votes":votes,"fit":hit}));
                data.push((h, d, hit));
            }
        }
        out.push(serde_json::json!({"masks":masks,"cases":rows}));
    }
    serde_json::json!({"features":["prime","coprime_to_K","squarefree","odd","nonsquare"],"batches":out})
}

/// Measure only the next batch. The driver accounts for setup
/// separately. Never interpret a skipped input as a failed proof.
pub fn fit_trial(policy: &str, history: Vec<(u8, u8, bool)>) -> Option<serde_json::Value> {
    let masks = match policy {
        "full" => vec![0],
        "prime" => vec![1],
        "learned" => learn(&history),
        _ => return None,
    };
    let mut attempts = vec![];
    for d in 16..=20 {
        for h in 2..=4 {
            if masks.is_empty() || masks.iter().any(|&m| features(h, d) & m == m) {
                attempts.push((h, d, probe(d, h).is_some()));
            }
        }
    }
    Some(serde_json::json!({"masks":masks,"attempts":attempts}))
}

// One formal fit per input. Select a proof rule from the remaining
// trace polynomial. Preserve misses so the caller can audit coverage.
pub fn survey() -> Vec<serde_json::Value> {
    let mut out = Vec::new();
    for h in 2..=4 {
        for d in (2..=7).chain([11, 13]) {
            let result = fit_raw(d, h).map(|(curve, p)| route(h, curve, p));
            out.push(serde_json::json!({"signature":h,"degree":d,"fit":result.is_some(),"result":result.flatten()}));
        }
    }
    out
}
fn route(h: u8, mut curve: Curve, mut p: Vec<Z>) -> Option<serde_json::Value> {
    use serde_json::json;
    if curve.degree > 7 {
        large_roots(&mut curve, &mut p)?;
    }
    if p.iter().all(|x| x >= &Z::zero()) {
        let (g, w) = integer_trial(h, curve, Start::LogBound)?;
        return Some(json!(["integer", g, w]));
    }
    let simple = simple_part(&p)?;
    if simple.len() == 4 {
        let (g, w) = cubic_from_factor(h, curve, &simple)?;
        w.check_cubic(&g)?;
        return Some(json!(["cubic", g, w]));
    }
    let (method, g) = if simple.len() == 3 {
        ("quadratic", quadratic(&curve, h, &simple)?)
    } else {
        ("outer", quadratic(&curve, h, &outer_factor(&p)?)?)
    };
    curve.check_quadratic(&g)?;
    Some(json!([method, g, curve]))
}

// Return untrusted proposals. The driver must replay each curve
// separately and report any rejection, including a failed fit.
pub fn high_degree(h: u8, d: u8) -> Option<serde_json::Value> {
    use num_traits::ToPrimitive;
    use serde_json::json;
    if !matches!(d, 17 | 19) {
        return None;
    }
    let (mut curve, mut p) = probe(d, h)?;
    large_roots(&mut curve, &mut p)?;
    let simple = simple_part(&p)?;
    let (mode, goal) = match simple.len() {
        3 => ("quadratic_modular", json!(quadratic(&curve, h, &simple)?)),
        4 => (
            "cubic_modular",
            json!(cubic_from_factor(h, curve.clone(), &simple)?.0),
        ),
        5 => {
            let coefficients: [i64; 4] = simple[..4]
                .iter()
                .map(|x| (-x).to_i64())
                .collect::<Option<Vec<_>>>()?
                .try_into()
                .ok()?;
            let [offset, square] = coordinates(&curve, h, coefficients)?;
            (
                "quartic_modular",
                json!(QuarticGoal {
                    signature: h,
                    coefficients,
                    offset,
                    square
                }),
            )
        }
        _ => return None,
    };
    Some(json!([mode, goal, curve]))
}

pub fn reverse() -> Vec<(Goal, Proof)> {
    (2..=4).flat_map(by_signature).collect()
}
fn by_signature(signature: u8) -> Vec<(Goal, Proof)> {
    let mut results = vec![];
    let mut chain = vec![];
    let mut lower = 2;
    for d in 2..=7 {
        let Some(c) = fit(d, signature) else {
            continue;
        };
        let roots: Vec<_> = c.traces.iter().copied().filter(|&t| t > lower).collect();
        let [t] = roots.as_slice() else {
            continue;
        };
        let Some(g) = predict(&c, *t, signature) else {
            continue;
        };
        let mut p = Proof {
            chain: chain.clone(),
            log_bound: None,
        };
        p.chain.push(c.clone());
        if p.check(&g).is_some() {
            lower = *t;
            chain.push(c);
            results.push((g, p));
        }
    }
    results
}

pub fn search(g: &Goal) -> Option<Proof> {
    let (_, p) = by_signature(g.signature)
        .into_iter()
        .find(|(pred, _)| pred.rate == g.rate)?;
    p.check(g)?;
    Some(p)
}

/// A trial receives a signature and a degree. It never receives the target sum.
#[derive(serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Start {
    Empty,
    Prior(Box<Goal>, Proof),
    Rebuild(u8),
    LogBound,
}

pub fn trial(signature: u8, degree: u8, start: Start) -> Option<(Goal, Proof)> {
    integer_trial(signature, fit(degree, signature)?, start)
}

fn integer_trial(signature: u8, curve: Curve, start: Start) -> Option<(Goal, Proof)> {
    let degree = curve.degree;
    let mut proof = Proof {
        chain: vec![],
        log_bound: None,
    };
    let lower = match start {
        Start::Empty => 2,
        Start::LogBound => {
            // Find the largest listed root below the analytic cutoff.
            let (k, sine) = match signature {
                2 => (16, 4),
                3 => (27, 3),
                4 => (64, 2),
                _ => return None,
            };
            let mut lower = 2;
            for &t in &curve.traces {
                if t <= lower {
                    continue;
                }
                let bits = (k * (t + 1)).ilog2() + 1;
                if 49 * sine * bits * bits < 3600 * u32::from(degree) {
                    lower = t;
                    proof.log_bound = Some(t as u32);
                }
            }
            lower
        }
        Start::Rebuild(d) if d < degree => {
            let (g, p) = trial(signature, d, Start::Empty)?;
            proof = p;
            trace(&g)?
        }
        Start::Prior(g, p) if g.signature == signature && p.chain.last()?.degree < degree => {
            p.check(&g)?;
            proof = p;
            trace(&g)?
        }
        _ => return None,
    };
    let mut remaining = curve.traces.iter().copied().filter(|&t| t > lower);
    let t = remaining.next()?;
    if remaining.next().is_some() {
        return None;
    }
    let g = predict(&curve, t, signature)?;
    proof.chain.push(curve);
    proof.check(&g)?;
    Some((g, proof))
}

fn trace(g: &Goal) -> Option<i64> {
    use num_traits::ToPrimitive;
    if g.rate.is_zero() || g.rate.numer().bits().max(g.rate.denom().bits()) > 128 {
        return None;
    }
    let value = Q::from_integer(4.into()) / &g.rate;
    if !value.is_integer() {
        return None;
    }
    value.to_integer().to_i64()?.checked_sub(2)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn trace_learning_requires_consistent_counts() {
        assert!(infer_traces(&[(2, 3, 7, 2), (3, 2, 5, 1)]).is_none());
        assert!(infer_traces(&[(2, 3, 7, 2), (2, 3, 7, 0)]).is_some_and(|v| v.is_empty()));
        assert!(infer_traces(&[(2, 3, 7, 0)]).is_none());
        assert!(fit_raw(23, 2).is_none());
    }
    #[test]
    fn conflicting_observations_disable_fit_prediction() {
        assert!(learn(&[(2, 3, true), (2, 3, false)]).is_empty());
        assert_eq!(features(2, 15) & 3, 2);
        assert_eq!(features(3, 17) & 3, 3);
        assert!(fit_raw(17, 3).is_none());
    }
    #[test]
    fn transfer_rejects_invalid_seed() -> crate::Result<()> {
        let (mut g, p) = trial(2, 7, Start::LogBound).ok_or("missing seed")?;
        g.rate = Q::zero();
        assert!(transfer_cubic(2, 11, vec![(g, p)]).is_none());
        Ok(())
    }
    #[test]
    fn simple_trace_factors() -> crate::Result<()> {
        let mut found = vec![];
        for h in 2..=4 {
            for d in [11, 13] {
                if let Some((g, _)) = cubic_candidate(h, d) {
                    found.push((h, d, g.quadratic, g.linear, g.constant));
                }
            }
        }
        assert_eq!(
            found,
            [(2, 11, 2090, 7604, 10936), (4, 13, 141510, 617716, 1606408)]
        );
        assert!(simple_part(&[-1, 3, -3, 1].map(Z::from)).is_none());
        Ok(())
    }
    #[test]
    fn integer_sieve_keeps_multiplicities() -> crate::Result<()> {
        let c = fit(11, 4).ok_or("integer curve")?;
        assert_eq!(c.traces, [-1298, -1298, 2, 34, 34, 9602, 9602, 39202]);
        assert_eq!(
            predict(&c, 39202, 4).ok_or("prediction")?.rate,
            Q::new(1.into(), 9801.into())
        );
        Ok(())
    }
    #[test]
    fn larger_trace_factors() -> crate::Result<()> {
        let mut found = vec![];
        for signature in 2..=4 {
            for degree in [11, 13] {
                let (_, p) = fit_raw(degree, signature).ok_or("missing curve")?;
                if let Some([c, l, _]) = outer_factor(&p) {
                    found.push((signature, degree, -l, -c));
                }
            }
        }
        assert_eq!(
            found,
            [
                (2, 13, 5188, 10364),
                (3, 11, 6204, 97596),
                (3, 13, 17739, 34753)
            ]
            .map(|(s, d, l, c)| (s, d, Z::from(l), Z::from(c)))
        );
        Ok(())
    }
    #[test]
    fn quadratic_endpoints_and_mutations() {
        let results = irrational();
        assert_eq!(
            results
                .iter()
                .map(|(g, c)| (g.signature, c.degree, g.linear, g.constant))
                .collect::<Vec<_>>(),
            [(2, 5, 68, 124), (3, 7, 540, 2812), (4, 7, 1988, 3196)]
        );
        for (g, c) in results {
            for i in 0..5 {
                let mut bad = g.clone();
                match i {
                    0 => bad.linear += 1,
                    1 => bad.constant += 1,
                    2 => bad.offset[0] += Q::one(),
                    3 => bad.offset[1] += Q::one(),
                    _ => bad.square[1] += Q::one(),
                }
                assert!(c.check_quadratic(&bad).is_none());
            }
            let mut bad = c.clone();
            bad.traces.pop();
            assert!(bad.check_quadratic(&g).is_none());
        }
    }
    #[test]
    fn independent_bound_and_parent_controls() -> crate::Result<()> {
        for (s, d, parent) in [(2, 7, 3), (3, 5, 2), (4, 5, 3)] {
            assert!(trial(s, d, Start::Empty).is_none());
            let (g, mut proof) = trial(s, d, Start::LogBound).ok_or("missing bound")?;
            assert_eq!(proof.chain.len(), 1);
            proof.log_bound = None;
            assert!(proof.check(&g).is_none());
            proof.log_bound = Some(1_000_000);
            assert!(proof.check(&g).is_none());
            let (mut seed, p) = trial(s, parent, Start::Empty).ok_or("missing parent")?;
            let (next, _) =
                trial(s, d, Start::Prior(Box::new(seed.clone()), p.clone())).ok_or("transfer")?;
            assert_eq!(g.rate, next.rate);
            seed.multiple += Q::one();
            assert!(trial(s, d, Start::Prior(Box::new(seed), p)).is_none());
        }
        Ok(())
    }
    #[test]
    fn check_transferred_curves() -> crate::Result<()> {
        for (signature, degree, trace) in [(2, 3, 14), (2, 7, 254), (3, 2, 6), (3, 5, 123)] {
            let results = by_signature(signature);
            let (g, p) = results
                .iter()
                .find(|(_, p)| p.chain.last().is_some_and(|c| c.degree == degree))
                .ok_or("missing degree")?;
            assert_eq!(g.rate, Q::new(4.into(), (trace + 2).into()));
            let mut swap = g.clone();
            swap.signature = 4;
            assert!(p.check(&swap).is_none());
            let mut wrong = p.clone();
            wrong.chain.last_mut().ok_or("empty")?.traces.pop();
            assert!(wrong.check(g).is_none());
        }
        Ok(())
    }
    #[test]
    fn recover_and_check_curves() -> crate::Result<()> {
        for (rate, b, radical, num, den) in [(9, 8, 3, 2, 1), (81, 10, 2, 9, 4)] {
            let g = Goal {
                signature: 4,
                rate: Q::new(1.into(), rate.into()),
                weights: [Q::one(), Q::from_integer(b.into())],
                radical,
                multiple: Q::new(num.into(), den.into()),
            };
            let p = search(&g).ok_or("no modular proof")?;
            let mut bad = p.clone();
            bad.chain.last_mut().ok_or("missing curve")?.coeffs[1][1] += 1;
            assert!(bad.check(&g).is_none());
            let mut changed = g.clone();
            changed.weights[1] += Q::one();
            assert!(p.check(&changed).is_none());
            if rate == 81 {
                let mut missing = p.clone();
                missing.chain.remove(0);
                assert!(missing.check(&g).is_none());
            }
        }
        Ok(())
    }
}
