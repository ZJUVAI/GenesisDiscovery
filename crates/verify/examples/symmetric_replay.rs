//! Check all monomial types of a homogeneous expression. A monomial
//! of degree n contains at most n different variables.
use num_rational::BigRational as Q;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, Write};

type Term = (Vec<usize>, i64, i64);
type Job = (String, usize, Vec<Term>);

fn multinomial(counts: &[usize]) -> i64 {
    let fact = |n: usize| (1..=n as i64).product::<i64>();
    fact(counts.iter().sum()) / counts.iter().map(|&n| fact(n)).product::<i64>()
}

fn reflection(counts: &[usize], fixed: usize) -> i64 {
    if fixed == 0 {
        if counts.iter().any(|v| v % 2 != 0) {
            return 0;
        }
        return multinomial(&counts.iter().map(|v| v / 2).collect::<Vec<_>>());
    }
    let mut total = 0;
    for (i, &c) in counts.iter().enumerate() {
        if c != 0 {
            let mut rest = counts.to_vec();
            rest[i] -= 1;
            total += reflection(&rest, fixed - 1);
        }
    }
    total
}

fn coefficient(op: &str, n: usize, counts: &[usize]) -> Option<Q> {
    match op {
        "Permutations" => Some(Q::from_integer(1.into())),
        // A repeated letter gives an odd transposition in the stabilizer.
        // With distinct letters the two permutation parities give two orbits.
        "Even" => Some(Q::from_integer(
            if counts.len() == n { 2 } else { 1 }.into(),
        )),
        "Reversal" | "Dihedral" => {
            let rotations = op == "Dihedral";
            let size = if rotations { n } else { 1 };
            let mut total = if rotations {
                coefficient("Rotations", n, counts)? * Q::from_integer(n.into())
            } else {
                Q::from_integer(multinomial(counts).into())
            };
            for r in 0..size {
                // Reverse and then shift by r. Count the fixed positions
                // explicitly. All other positions occur in pairs.
                let fixed = (0..n).filter(|&i| (n - 1 - i + r) % n == i).count();
                total += Q::from_integer(reflection(counts, fixed).into());
            }
            Some(total / Q::from_integer((2 * size).into()))
        }
        "Signs" => Some(Q::from_integer(
            if counts.iter().any(|k| k % 2 != 0) {
                0
            } else {
                multinomial(counts)
            }
            .into(),
        )),
        "Rotations" => {
            let mut total = 0;
            for shift in 0..n {
                // Every cycle of a shift has the same length.
                let mut length = 1;
                while !(length * shift).is_multiple_of(n) {
                    length += 1;
                }
                if counts.iter().all(|k| k % length == 0) {
                    total += multinomial(&counts.iter().map(|k| k / length).collect::<Vec<_>>());
                }
            }
            Some(Q::new(total.into(), n.into()))
        }
        _ => None,
    }
}

// Count assignments of labelled factors to the variables of one
// fixed monomial. Equal remaining capacities are interchangeable.
fn assign(parts: &[usize], counts: &[usize], memo: &mut BTreeMap<(usize, Vec<usize>), i64>) -> i64 {
    let Some((&k, rest)) = parts.split_first() else {
        return i64::from(counts.iter().all(|&v| v == 0));
    };
    let key = (parts.len(), counts.to_vec());
    if let Some(&v) = memo.get(&key) {
        return v;
    }
    let mut total = 0;
    for (i, &v) in counts.iter().enumerate() {
        if v >= k {
            let mut next = counts.to_vec();
            next[i] -= k;
            next.sort_unstable();
            total += assign(rest, &next, memo);
        }
    }
    memo.insert(key, total);
    total
}

fn check((op, n, terms): Job) -> Option<()> {
    if !(1..=12).contains(&n) || terms.len() > 77 {
        return None;
    }
    let mut seen = BTreeSet::new();
    for (p, a, b) in &terms {
        if *a == 0
            || *b <= 0
            || p.len() > n
            || p.iter().any(|&v| v == 0 || v > n)
            || p.iter().sum::<usize>() != n
            || p.windows(2).any(|v| v[0] < v[1])
            || !seen.insert(p)
        {
            return None;
        }
    }
    let mut shapes = BTreeSet::new();
    for mask in 0..1usize << (n - 1) {
        let mut counts = vec![1];
        for i in 0..n - 1 {
            if mask & (1 << i) == 0 {
                *counts.last_mut()? += 1;
            } else {
                counts.push(1);
            }
        }
        counts.sort_unstable();
        shapes.insert(counts);
    }
    let mut tables = vec![BTreeMap::new(); terms.len()];
    for shape in shapes {
        let mut sum = Q::default();
        for ((part, a, b), memo) in terms.iter().zip(&mut tables) {
            sum += Q::new((*a).into(), (*b).into())
                * Q::from_integer(assign(part, &shape, memo).into());
        }
        if sum != coefficient(&op, n, &shape)? {
            return None;
        }
    }
    Some(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let jobs: Vec<Job> = serde_json::from_str(&line?)?;
        let flags = jobs
            .into_iter()
            .map(|job| check(job).is_some())
            .collect::<Vec<_>>();
        writeln!(out, "{}", serde_json::to_string(&flags)?)?;
        out.flush()?;
    }
    Ok(())
}
