//! Time exact path sums for the two checked examples at shift one.
//! Inputs specify a fixed budget. A separate audit checks the target widths.
use num_bigint::BigInt as Z;
use num_rational::BigRational as Q;
use num_traits::ToPrimitive;
use std::time::Instant;
use verify::shifted_wz::endpoint::{Parent, Policy, Rule};

struct Block {
    sum: Z,
    term: Z,
    den: Z,
}

fn combine(a: Block, b: Block) -> Block {
    Block {
        sum: a.sum * &b.den + &a.term * b.sum,
        term: a.term * b.term,
        den: a.den * b.den,
    }
}

struct Steps {
    moving: bool,
    score: [i128; 10],
    top: [i128; 10],
    den: [i128; 2],
}

fn coefficients<const N: usize>(v: &[Q]) -> Option<[i128; N]> {
    let mut out = [0; N];
    for (c, value) in out.iter_mut().zip(v) {
        let scaled = value * Q::from_integer(8.into());
        if !scaled.is_integer() {
            return None;
        }
        *c = scaled
            .to_integer()
            .to_i128()
            .filter(|t| (-1024..=1024).contains(t))?;
    }
    Some(out)
}
fn value(c: &[i128; 10], n: i128, y: i128) -> i128 {
    let [a, b, d, e, f, g, h, i, j, k] = *c;
    a + n * (b + n * (e + n * h)) + y * (d + n * (f + n * i) + y * (g + n * j + y * k))
}
impl Steps {
    fn new(parent: &Parent, r: &Rule, p: &Policy) -> Option<Self> {
        p.check(parent, r)?;
        let (top, den): (&[Q], _) = match parent {
            Parent::Moving(v) => (&v.numerator, &v.denominator),
            Parent::Cubic(v) => (&v.numerator, &v.denominator),
        };
        Some(Self {
            moving: matches!(parent, Parent::Moving(_)),
            score: coefficients(&r.score)?,
            top: coefficients(top)?,
            den: coefficients(den)?,
        })
    }
    fn block(&self, b: usize, n: &mut i128, y: &mut i128, greedy: bool) -> Block {
        if b > 1 {
            let a = self.block(b / 2, n, y, greedy);
            return combine(a, self.block(b - b / 2, n, y, greedy));
        }
        let (i, x) = (*n + 1, *y);
        let advance = if greedy {
            value(&self.score, i, x) > 0
        } else {
            !self.moving || *n < x
        };
        self.single(n, y, advance)
    }

    fn single(&self, n: &mut i128, y: &mut i128, advance: bool) -> Block {
        let (i, x) = (*n + 1, *y);
        let a = x + 2 * i - 1;
        // Each step adds P/D times the current term and multiplies it by U/V.
        let (p, d, u, v) = if advance {
            *n += 1;
            let top = value(&self.top, i, x);
            let den = self.den[0] + self.den[1] * i;
            if self.moving {
                (
                    x * top,
                    den * a * (a + 1),
                    2 * i * (2 * x + 2 * i - 1),
                    a * (a + 1),
                )
            } else {
                (
                    top,
                    den * a * a,
                    i.pow(4) * (x + i - 1),
                    (x + i) * a * a * (a + 1) * (a + 1),
                )
            }
        } else {
            *y += 1;
            if self.moving {
                (1, 1, x * x * (2 * x + 2 * i - 1), (2 * x + 1) * a * (x + 1))
            } else {
                (1, 1, x * x * (x + i - 1), a * a * (x + i))
            }
        };
        Block {
            sum: Z::from(p) * v,
            term: Z::from(u) * d,
            den: Z::from(d) * v,
        }
    }
}

// Direct one-index control. Combine the two steps in the moving parent.
fn direct(moving: bool, n: i128, b: usize) -> Block {
    if b > 1 {
        return combine(
            direct(moving, n, b / 2),
            direct(moving, n + (b / 2) as i128, b - b / 2),
        );
    }
    let (p, d, u, v) = if moving {
        (
            22 * n - 7,
            4 * (4 * n - 1),
            2 * n * n * (4 * n + 1) * (4 * n + 3),
            3 * (3 * n + 1) * (3 * n + 2) * (2 * n + 1) * (n + 1),
        )
    } else {
        (
            30 * n - 11,
            16 * (2 * n - 1),
            n.pow(3),
            4 * (n + 1) * (2 * n + 1).pow(2),
        )
    };
    Block {
        sum: Z::from(p) * v,
        term: Z::from(u) * d,
        den: Z::from(d) * v,
    }
}

type Request = (Parent, Rule, Policy, Vec<(usize, u8)>);
fn main() -> discover::Result<()> {
    if std::env::args().nth(1).as_deref() == Some("generate") {
        return generate();
    }
    if std::env::args().nth(1).as_deref() == Some("periods") {
        return periods();
    }
    let (p, r, c, cases): Request = serde_json::from_reader(std::io::stdin().lock())?;
    let steps = Steps::new(&p, &r, &c).ok_or("unchecked parent")?;
    let mut out = vec![];
    for (b, g) in cases {
        if !(1..=100_000).contains(&b) {
            return Err("step budget".into());
        }
        let (mut n, mut y) = (0, 1);
        let start = Instant::now();
        let result = match g {
            0 | 1 => steps.block(b, &mut n, &mut y, g == 1),
            2 => {
                if steps.moving && !b.is_multiple_of(2) {
                    return Err("incomplete pair".into());
                }
                let count = if steps.moving { b / 2 } else { b };
                n = count as i128;
                let mut res = direct(steps.moving, 1, count);
                if steps.moving {
                    y += n;
                    let d = 2 * (n + 1) * (4 * n + 3);
                    res.den *= d;
                    res.sum *= d;
                    res.term *= (3 * n + 2) * (3 * n + 3);
                }
                res
            }
            _ => return Err("unknown method".into()),
        };
        let elapsed = start.elapsed().as_nanos();
        out.push((n, y, elapsed, result.sum, result.term, result.den));
    }
    serde_json::to_writer(std::io::stdout().lock(), &out)?;
    Ok(())
}

struct Polynomials([Vec<i128>; 3]);
impl Polynomials {
    fn new(parent: &Parent, rec: &verify::shifted_wz::periodic::Recurrence) -> Option<Self> {
        rec.check(parent)?;
        let read = |p: &verify::pcf::UniPoly| {
            p.coeffs
                .iter()
                .map(|c| {
                    if c.is_integer() {
                        c.numer().to_i128()
                    } else {
                        None
                    }
                })
                .collect::<Option<Vec<_>>>()
        };
        Some(Self([
            read(&rec.sum)?,
            read(&rec.term)?,
            read(&rec.denominator)?,
        ]))
    }
    fn block(&self, start: i128, size: usize) -> Block {
        if size > 1 {
            return combine(
                self.block(start, size / 2),
                self.block(start + (size / 2) as i128, size - size / 2),
            );
        }
        let eval = |c: &Vec<i128>| {
            let result = c
                .iter()
                .rev()
                .try_fold(0i128, |v, w| v.checked_mul(start)?.checked_add(*w));
            result.map_or_else(
                || c.iter().rev().fold(Z::from(0), |v, w| v * start + *w),
                Z::from,
            )
        };
        Block {
            sum: eval(&self.0[0]),
            term: eval(&self.0[1]),
            den: eval(&self.0[2]),
        }
    }
}

type PeriodInput = (
    Parent,
    Vec<verify::shifted_wz::periodic::Recurrence>,
    Vec<(usize, usize)>,
);
fn periods() -> discover::Result<()> {
    let (parent, laws, requests): PeriodInput = serde_json::from_reader(std::io::stdin().lock())?;
    let rules = laws
        .iter()
        .map(|law| Polynomials::new(&parent, law))
        .collect::<Option<Vec<_>>>()
        .ok_or("invalid period")?;
    let mut times = vec![];
    let mut exact = std::collections::BTreeMap::new();
    for (id, b) in requests {
        if !(1..=100_000).contains(&b) {
            return Err("step budget".into());
        }
        let rule = rules.get(id).ok_or("unknown rule")?;
        let start = Instant::now();
        let res = rule.block(0, b);
        times.push(start.elapsed().as_nanos());
        let triple = (res.sum, res.term, res.den);
        if exact
            .entry(format!("{id}/{b}"))
            .or_insert_with(|| triple.clone())
            != &triple
        {
            return Err("inconsistent result".into());
        }
    }
    serde_json::to_writer(std::io::stdout().lock(), &(times, exact))?;
    Ok(())
}

fn generate() -> discover::Result<()> {
    use discover::generalize::shifted_wz::{
        endpoint::{learn, policy},
        periodic::{fast, lower},
    };
    use num_integer::Integer;
    let parent: Parent = serde_json::from_reader(std::io::stdin().lock())?;
    let rule = learn(&parent).ok_or("no comparison")?;
    let policy = policy(&parent, &rule).ok_or("no policy")?;
    let steps = Steps::new(&parent, &rule, &policy).ok_or("no parent")?;
    let mut out = vec![];
    for r in 1..=5u8 {
        for s in u8::from(steps.moving)..=4u8 {
            if r + s > 8 || r.gcd(&s) != 1 {
                continue;
            }
            let (mut n, mut y) = (0, 1);
            let samples: Vec<_> = (0..35)
                .map(|_| {
                    // Take the rises first. Replay uses the opposite order.
                    let mut block = steps.single(&mut n, &mut y, true);
                    for j in 1..r + s {
                        block = combine(block, steps.single(&mut n, &mut y, j < r));
                    }
                    [
                        Q::new(block.sum, block.den.clone()),
                        Q::new(block.term, block.den),
                    ]
                })
                .collect();
            out.push((r, s, lower(&samples), fast(r, s, &samples)));
        }
    }
    serde_json::to_writer(std::io::stdout().lock(), &(rule, policy, out))?;
    Ok(())
}
