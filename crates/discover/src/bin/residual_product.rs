//! Fit A = k B + m C U V. C is a common product of sums of squares.
//! U and V are nonnegative integer combinations of the premises.
#[path = "residual_product/cone.rs"]
mod cone;
use expr::{Poly, PolyLimits, parse};
use num_rational::BigRational as Q;
use num_traits::{ToPrimitive, Zero};
use serde::Deserialize;
use serde_json::{Value, json};
use std::io::{self, BufRead};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Task {
    variables: Vec<String>,
    premises: Vec<String>,
    squares: Vec<Vec<String>>,
    left: String,
    right: String,
    budget: usize,
    #[serde(default)]
    attained: bool,
    #[serde(default)]
    divide: bool,
    #[serde(default)]
    cone: Option<bool>,
    #[serde(default)]
    differences: bool,
    #[serde(default)]
    weighted: bool,
    #[serde(default)]
    scaled_points: bool,
    #[serde(default)]
    scaled_proof: bool,
    #[serde(default)]
    signs: Option<bool>,
    #[serde(default)]
    mixture: bool,
}

fn poly(s: &str) -> Option<Poly> {
    Poly::from_expr(&parse(s).ok()?, PolyLimits::default()).ok()
}
fn fit(a: &Poly, b: &Poly, p: &Poly) -> Option<(u32, u32)> {
    let (i, x) = b.terms().first_key_value()?;
    let z = Q::zero();
    let y = p.terms().get(i).unwrap_or(&z);
    let t = a.terms().get(i).unwrap_or(&z);
    for j in p.terms().keys().chain(b.terms().keys()) {
        let u = b.terms().get(j).unwrap_or(&z);
        let v = p.terms().get(j).unwrap_or(&z);
        let det = x * v - y * u;
        if det.is_zero() {
            continue;
        }
        let w = a.terms().get(j).unwrap_or(&z);
        let k = (t * v - y * w) / &det;
        let m = (x * w - t * u) / det;
        if !k.is_integer() || !m.is_integer() || k <= z || m <= z || m > Q::from_integer(32.into())
        {
            return None;
        }
        if &b.scale(&k).add(&p.scale(&m), PolyLimits::default()).ok()? != a {
            return None;
        }
        return Some((k.to_integer().to_u32()?, m.to_integer().to_u32()?));
    }
    None
}
struct Steps {
    offset: usize,
    rows: Vec<Value>,
}
impl Steps {
    fn push(&mut self, s: Value) -> usize {
        self.rows.push(s);
        self.offset + self.rows.len() - 1
    }
    fn sum(&mut self, terms: &[usize]) -> Option<usize> {
        let (&start, tail) = terms.split_first()?;
        Some(
            tail.iter()
                .fold(start, |i, j| self.push(json!({"Add":[i,j]}))),
        )
    }
}
fn scales(t: &Task) -> Option<Vec<u32>> {
    let a = poly(&t.left)?;
    t.variables
        .iter()
        .map(|v| {
            let m = expr::Monomial::from_powers([(v.clone(), 2)].into());
            let c = a.terms().get(&m)?;
            if !c.is_integer() {
                return None;
            }
            let x = c.to_integer().to_u64()?;
            let root = x.isqrt();
            (root > 0 && root * root == x).then_some(root as u32)
        })
        .collect()
}
fn point(t: &Task, basis: &[Poly], desired: Option<u32>) -> Option<(u32, Vec<u32>)> {
    let mut best: Option<(Q, Vec<u32>)> = None;
    if t.variables.len() > 12 {
        return None;
    }
    let a = poly(&t.left)?;
    let b = poly(&t.right)?;
    let mut units = vec![1; t.variables.len()];
    if t.scaled_points {
        use num_integer::Integer;
        let scale = scales(t)?;
        let common = scale
            .iter()
            .try_fold(1u32, |a, &b| (a / a.gcd(&b)).checked_mul(b))?;
        units = scale.iter().map(|x| common / x).collect();
    }
    for key in 0..1u32 << t.variables.len() {
        let values: Vec<_> = (0..t.variables.len())
            .map(|i| (key >> i & 1) * units[i])
            .collect();
        let env = t
            .variables
            .iter()
            .cloned()
            .zip(values.iter().map(|x| Q::from_integer((*x).into())))
            .collect();
        if !basis
            .iter()
            .all(|p| p.eval_rational(&env).is_some_and(|v| v >= Q::zero()))
        {
            continue;
        }
        let value = b.eval_rational(&env)?;
        if value <= Q::zero() {
            continue;
        }
        let ratio = a.eval_rational(&env)? / value;
        if let Some(k) = desired {
            if ratio == Q::from_integer(k.into()) {
                return Some((k, values));
            }
        } else if best.as_ref().is_none_or(|(r, _)| ratio < *r) {
            best = Some((ratio, values));
        }
    }
    let (r, v) = best?;
    if !r.is_integer() || r <= Q::zero() {
        return None;
    }
    Some((r.to_integer().to_u32()?, v))
}

fn search(t: Task) -> Option<Value> {
    if let Some(learn) = t.cone {
        return cone::search(t, learn);
    }
    let l = PolyLimits::default();
    let n = t.premises.len();
    if !(1..=6).contains(&n) || t.squares.len() > 8 || t.budget > 100000 {
        return None;
    }
    let mut a = poly(&t.left)?;
    let mut b = poly(&t.right)?;
    let mut proof = Steps {
        offset: n,
        rows: vec![],
    };
    let mut common = vec![];
    for block in &t.squares {
        if block.is_empty() || block.len() > 8 {
            return None;
        }
        let mut d = Poly::zero();
        for s in block {
            d = d.add(&poly(s)?.pow(2, l).ok()?, l).ok()?;
        }
        if d.is_zero() {
            continue;
        }
        let (aa, r) = algebra::divide(&a, &d, l)?;
        let (bb, s) = algebra::divide(&b, &d, l)?;
        if !r.is_zero() || !s.is_zero() {
            continue;
        }
        a = aa;
        b = bb;
        let ids: Vec<_> = block
            .iter()
            .map(|s| proof.push(json!({"Square":s})))
            .collect();
        common.push(proof.sum(&ids)?);
    }
    let basis = t
        .premises
        .iter()
        .map(|s| poly(s))
        .collect::<Option<Vec<_>>>()?;
    let mut index = std::collections::BTreeMap::new();
    let guided = if t.divide {
        if !t.attained {
            return None;
        }
        let (k, values) = point(&t, &basis, None)?;
        Some((
            a.sub(&b.scale(&Q::from_integer(k.into())), l).ok()?,
            k,
            values,
        ))
    } else {
        None
    };
    let mut sums = vec![(Vec::<usize>::new(), Poly::zero())];
    let mut attempts = 0;
    let mut rejected = std::collections::BTreeSet::new();
    for i in 0..256 {
        let (ids, old) = sums.get(i)?.clone();
        if ids.len() >= 6 {
            break;
        }
        for (j, term) in basis.iter().enumerate().skip(*ids.last().unwrap_or(&0)) {
            let mut next = ids.clone();
            next.push(j);
            let u = old.add(term, l).ok()?;
            sums.push((next.clone(), u.clone()));
            let mut start = 1;
            if let Some((residual, _, _)) = &guided {
                if u.is_zero() {
                    continue;
                }
                index.entry(u.clone()).or_insert(sums.len() - 1);
                if attempts >= t.budget {
                    return None;
                }
                attempts += 1;
                let Some((q, r)) = algebra::divide(residual, &u, l) else {
                    continue;
                };
                if !r.is_zero() {
                    continue;
                }
                let Some(&pos) =
                    (1..=32).find_map(|m| index.get(&q.scale(&Q::new(1.into(), m.into()))))
                else {
                    continue;
                };
                start = pos;
            }
            for (other, v) in sums
                .iter()
                .skip(start)
                .take(if t.divide { 1 } else { usize::MAX })
            {
                if !t.divide {
                    if attempts >= t.budget {
                        return None;
                    }
                    attempts += 1;
                }
                let Some((k, m)) = fit(&a, &b, &u.mul(v, l).ok()?) else {
                    continue;
                };
                if rejected.contains(&k) {
                    continue;
                }
                let witness = if let Some((_, bound, values)) = &guided {
                    if *bound != k {
                        continue;
                    }
                    Some(values.clone())
                } else if t.attained {
                    let Some((_, values)) = point(&t, &basis, Some(k)) else {
                        rejected.insert(k);
                        continue;
                    };
                    Some(values)
                } else {
                    None
                };
                let left = proof.sum(&next)?;
                let right = proof.sum(other)?;
                let mut id = proof.push(json!({"Mul":[left,right]}));
                for c in common {
                    id = proof.push(json!({"Mul":[id,c]}));
                }
                let base = proof.sum(&vec![id; m as usize])?;
                let target = format!("({})-{k}*({})", t.left, t.right);
                proof.push(json!({"Rewrite":[target,base,[]]}));
                let assumptions: Vec<_> = t.premises.iter().map(|s| format!("({s})>=0")).collect();
                let mut result = json!({"coefficient":k,"scale":m,"factors":[next,other],"attempts":attempts,
                "proof":{"variables":t.variables,"assumptions":assumptions,"goal":format!("{target}>=0"),"steps":proof.rows}});
                if let Some(values) = witness {
                    result["point"] = json!(values);
                    result["skipped"] = json!(rejected);
                }
                return Some(result);
            }
        }
    }
    None
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let out = serde_json::from_str(&line?).ok().and_then(search);
        println!("{}", serde_json::to_string(&out)?);
    }
    Ok(())
}
