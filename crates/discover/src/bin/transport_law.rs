//! Search injective observation maps for an entire set of prior identities.
use expr::{Expr, Poly, PolyLimits, parse};
use num_rational::BigRational as Q;
use num_traits::ToPrimitive;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Task {
    features: Vec<String>,
    arity: usize,
    laws: Vec<String>,
}
type Terms = Vec<(i128, Vec<usize>)>;
fn evaluate(terms: &Terms, map: &[usize], values: &[i128]) -> Option<i128> {
    terms.iter().try_fold(0_i128, |sum, (c, word)| {
        sum.checked_add(
            word.iter()
                .try_fold(*c, |a, &i| a.checked_mul(values[map[i]]))?,
        )
    })
}
struct Search {
    source: Vec<Expr>,
    laws: Vec<(Expr, Terms)>,
    samples: Vec<Vec<i128>>,
    hits: BTreeMap<Vec<Poly>, Vec<usize>>,
    tried: usize,
    symbolic: usize,
}
impl Search {
    fn visit(&mut self, map: &mut Vec<usize>, arity: usize) -> Option<()> {
        if map.len() < arity {
            for i in 0..self.source.len() {
                if !map.contains(&i) {
                    map.push(i);
                    self.visit(map, arity)?;
                    map.pop();
                }
            }
            return Some(());
        }
        self.tried += 1;
        if self.tried > 5_000_000 {
            return None;
        }
        for values in &self.samples {
            for (_, terms) in &self.laws {
                if evaluate(terms, map, values).is_some_and(|x| x != 0) {
                    return Some(());
                }
            }
        }
        self.symbolic += 1;
        if self.symbolic > 10000 {
            return None;
        }
        let rename: BTreeMap<_, _> = map
            .iter()
            .enumerate()
            .map(|(j, i)| (format!("y{j}"), Expr::var(format!("y{i}"))))
            .collect();
        let lim = PolyLimits::default();
        let mut bundle = vec![];
        for (f, _) in &self.laws {
            let p = Poly::from_expr(&f.substitute(&rename), lim).ok()?;
            let c = p.terms().first_key_value()?.1;
            bundle.push(p.scale(&c.recip()));
        }
        bundle.sort();
        if self.hits.contains_key(&bundle) {
            return Some(());
        }
        let bind = map
            .iter()
            .enumerate()
            .map(|(j, &i)| (format!("y{j}"), self.source[i].clone()))
            .collect();
        for (f, _) in &self.laws {
            if !Poly::from_expr(&f.substitute(&bind), lim).ok()?.is_zero() {
                return Some(());
            }
        }
        self.hits.insert(bundle, map.clone());
        Some(())
    }
}
fn solve(t: Task) -> Option<Value> {
    let n = t.features.len();
    if !(2..=16).contains(&n)
        || !(2..=n).contains(&t.arity)
        || t.laws.is_empty()
        || t.laws.len() > 64
    {
        return None;
    }
    let source = t
        .features
        .iter()
        .map(|s| parse(s).ok())
        .collect::<Option<Vec<_>>>()?;
    let vars: BTreeSet<_> = source.iter().flat_map(Expr::free_vars).collect();
    let mut seed = 17_u64;
    let mut samples = vec![];
    for _ in 0..3 {
        let env = vars
            .iter()
            .map(|v| {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                (
                    v.clone(),
                    Q::from_integer((((seed >> 32) % 17) as i64 - 8).into()),
                )
            })
            .collect();
        let values = source
            .iter()
            .map(|f| {
                let v = f.eval_rational(&env).ok()?;
                v.is_integer().then(|| v.to_integer().to_i128())?
            })
            .collect::<Option<Vec<_>>>();
        if let Some(x) = values {
            samples.push(x)
        }
    }
    let mut laws = vec![];
    for s in &t.laws {
        let f = parse(s).ok()?;
        let p = Poly::from_expr(&f, PolyLimits::default()).ok()?;
        if p.num_terms() < 2 {
            return None;
        }
        let mut terms = vec![];
        for (m, c) in p.terms() {
            let mut word = vec![];
            for (v, k) in m.powers() {
                let i = v.strip_prefix('y')?.parse::<usize>().ok()?;
                if i >= t.arity || v != &format!("y{i}") {
                    return None;
                }
                word.extend(std::iter::repeat_n(i, *k as usize));
            }
            if !c.is_integer() {
                return None;
            }
            terms.push((c.to_integer().to_i128()?, word));
        }
        laws.push((f, terms));
    }
    let mut search = Search {
        source,
        laws,
        samples,
        hits: BTreeMap::new(),
        tried: 0,
        symbolic: 0,
    };
    search.visit(&mut vec![], t.arity)?;
    let hits:Vec<_>=search.hits.into_iter().map(|(laws,map)|json!({"map":map,"laws":laws.iter().map(|p|p.to_expr().to_string()).collect::<Vec<_>>()})).collect();
    Some(json!({"tried":search.tried,"symbolic":search.symbolic,"hits":hits}))
}
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let out = if line.len() <= 65536 {
            serde_json::from_str(&line).ok().and_then(solve)
        } else {
            None
        };
        println!("{}", serde_json::to_string(&out)?);
    }
    Ok(())
}
