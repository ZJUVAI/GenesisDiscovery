//! Fit distinct proof forms with a common order of exact observations.
//! The scheduler knows the grid coordinates only. No response is read ahead.
pub mod blind;
mod optima;
pub mod support;
use super::{binomial_log::integer, shifted_wz, state};
use num_rational::BigRational as Q;
use num_traits::{ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use verify::{
    series::{Family, PowerLaw},
    shifted_wz::Kernel,
    state_law::{Law, Pencil},
};

type Point = [u8; 2];
fn q(x: i64) -> Q {
    Q::from_integer(x.into())
}
#[derive(Clone, Copy, Serialize, Deserialize, Debug, PartialEq, Eq)]
pub enum Order {
    Prefix,
    Total,
    Axes,
    Lines,
    Shuffle(u32),
}

impl Order {
    pub fn points(self) -> Vec<Point> {
        let mut todo: Vec<_> = (0..6).flat_map(|x| (0..6).map(move |y| [x, y])).collect();
        if let Self::Shuffle(mut s) = self {
            for i in (1..todo.len()).rev() {
                s = s.wrapping_mul(1664525).wrapping_add(1013904223);
                todo.swap(i, ((u64::from(s) * (i + 1) as u64) >> 32) as usize);
            }
            return todo;
        }
        if self == Self::Prefix {
            return todo;
        }
        let mut done = Vec::<Point>::new();
        while !todo.is_empty() {
            let cost = |&[x, y]: &Point| {
                let mut hits = 0;
                if self != Self::Total {
                    for &[a, b] in &done {
                        hits += usize::from(x == a) + usize::from(y == b);
                        if self == Self::Lines {
                            hits += usize::from(x + y == a + b) + usize::from(x + b == y + a);
                        }
                    }
                }
                (hits, x + y, x)
            };
            let Some((i, _)) = todo.iter().enumerate().min_by_key(|(_, p)| cost(p)) else {
                break;
            };
            done.push(todo.remove(i));
        }
        done
    }
}

#[derive(Serialize, Deserialize, Clone)]
pub enum Task {
    Binomial(Point),
    Power(Family),
    Cancellation(Kernel),
    State(Pencil),
    Minimum([[i32; 3]; 3]),
    Sphere([u8; 2]),
}

#[derive(Serialize)]
pub enum Evidence {
    Binomial(
        verify::binomial_log::integer::Sum,
        verify::binomial_log::integer::Correction,
    ),
    Power(Box<PowerLaw>),
    Cancellation(verify::shifted_wz::Goal, Box<verify::shifted_wz::Proof>),
    State(Law),
    Minimum(Box<optima::Answer>),
    Sphere(Box<optima::Answer>),
}

#[derive(Serialize)]
pub struct Report {
    pub trace: Vec<(Point, usize)>,
    pub required: usize,
    pub outcome: &'static str,
    pub evidence: Option<Evidence>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub attempts: Vec<usize>,
}

// Keep a reduced pivot row for each determined coefficient.
// The final columns contain the negative right hand sides.
struct System {
    pivots: Vec<Option<Vec<Q>>>,
    rank: usize,
}
fn subtract(row: &mut [Q], pivot: &[Q], column: usize) {
    let k = row[column].clone();
    if !k.is_zero() {
        for (u, v) in row[column..].iter_mut().zip(&pivot[column..]) {
            *u -= &k * v;
        }
    }
}
impl System {
    fn insert(&mut self, mut row: Vec<Q>) -> Option<()> {
        for (j, p) in self.pivots.iter().enumerate() {
            if let Some(v) = p {
                subtract(&mut row, v, j);
            }
        }
        let Some(j) = row.iter().position(|c| !c.is_zero()) else {
            return Some(());
        };
        if j >= self.pivots.len() {
            return None;
        }
        let v = row[j].clone();
        for c in &mut row[j..] {
            *c /= &v;
        }
        for pivot in self.pivots.iter_mut().flatten() {
            subtract(pivot, &row, j);
        }
        self.pivots[j] = Some(row);
        self.rank += 1;
        Some(())
    }
    fn values(&self, index: usize) -> Option<Vec<Q>> {
        self.pivots
            .iter()
            .map(|p| Some(-p.as_ref()?.get(self.pivots.len() + index)?))
            .collect()
    }
}

// Compute only the requested coefficient ratio. Count a point once, even
// though its cost depends on both indices. The driver also measures CPU.
fn power(d: u8, p: usize, n: usize) -> Vec<Q> {
    let base: Vec<_> = (0..=n)
        .map(|k| q(1) / q((k * usize::from(d) + 1) as i64))
        .collect();
    let mut prev = base.clone();
    let term = |k: usize, prev: &[Q]| -> Q { (0..=k).map(|i| &base[k - i] * &prev[i]).sum() };
    for _ in 2..p {
        prev = (0..=n).map(|k| term(k, &prev)).collect();
    }
    let ratio = term(n, &prev) / prev.iter().sum::<Q>();
    vec![
        q(1),
        q(n as i64),
        q(p as i64),
        -&ratio,
        -&ratio * q(n as i64),
        -ratio * q(p as i64),
    ]
}

impl Task {
    fn width(&self) -> Option<usize> {
        match self {
            Self::Binomial([j, m]) if (2..=10).contains(j) && (1..=4).contains(m) => Some(4),
            Self::Power(f) => {
                f.check()?;
                Some(5)
            }
            Self::Cancellation(_) => Some(11),
            Self::State(p) if p.valid() && p.constant.len() == 2 => Some(16),
            Self::Minimum(form)
                if form[0].iter().all(|&v| v > 0)
                    && form.iter().flatten().all(|v| v.unsigned_abs() <= 10000) =>
            {
                Some(8)
            }
            Self::Sphere([n, m]) if (2..=5).contains(n) && *m > 0 => Some(4),
            _ => None,
        }
    }
    fn sample(&self, [x, y]: Point) -> Option<Vec<Q>> {
        match self {
            Self::Minimum(form) => Some(optima::minimum_row(
                form,
                i64::from(x) + 1,
                i64::from(y) + 1,
            )),
            Self::Sphere([n, m]) => Some(optima::sphere_row(
                *n,
                *m,
                i64::from(x) + 1,
                i64::from(y) + 1,
            )),
            Self::Binomial([j, m]) => integer::sample(j + x, m + y),
            Self::Power(f) => Some(power(f.d, usize::from(x) + 2, y.into())),
            Self::Cancellation(k) => {
                Some(shifted_wz::sample(*k, i64::from(x) + 1, i64::from(y) + 1))
            }
            Self::State(p) => {
                let m = p.specialize(x.into())?;
                let values = state::minors(&state::observations(&m, y.into()), &[0, 1]);
                // The three signed minors have degree at most three in
                // each variable. All three use the same interpolation basis.
                let mut row: Vec<_> = (0..4)
                    .flat_map(|i| (0..4).map(move |j| q(i64::from(y).pow(i) * i64::from(x).pow(j))))
                    .collect();
                row.extend(values.into_iter().map(|z| Q::from_integer(-z)));
                Some(row)
            }
        }
    }
    fn certify(&self, system: &System) -> Option<Evidence> {
        let mut v = system.values(0)?;
        if matches!(self, Self::Minimum(_)) && v.len() == 3 {
            v.resize(8, q(0));
        }
        v.push(q(1));
        match self {
            Self::Minimum(form) => Some(Evidence::Minimum(Box::new(optima::minimum(form, &v)?))),
            Self::Sphere([n, m]) => Some(Evidence::Sphere(Box::new(optima::supremum(*n, *m, &v)?))),
            Self::Binomial([j, m]) => {
                let coefficients = v[..4]
                    .iter()
                    .map(|a| {
                        if a.is_integer() {
                            a.to_integer().to_i32()
                        } else {
                            None
                        }
                    })
                    .collect::<Option<Vec<_>>>()?
                    .try_into()
                    .ok()?;
                let w = verify::binomial_log::integer::Correction { coefficients };
                let g = integer::predict(&w, *j, -(*m as i8), q(1) / q(3 * i64::from(*j)))?;
                Some(Evidence::Binomial(g, w))
            }
            Self::Power(parent) => {
                let w = PowerLaw {
                    parent: parent.clone(),
                    numerator: v[..3].to_vec().try_into().ok()?,
                    denominator: v[3..].to_vec().try_into().ok()?,
                };
                w.check()?;
                Some(Evidence::Power(Box::new(w)))
            }
            Self::Cancellation(kernel) => {
                let w = verify::shifted_wz::Proof {
                    kernel: *kernel,
                    numerator: v[..10].to_vec().try_into().ok()?,
                    denominator: v[10..].to_vec().try_into().ok()?,
                };
                let g = shifted_wz::reverse(&w)?;
                Some(Evidence::Cancellation(g, Box::new(w)))
            }
            Self::State(p) => {
                let mut coefficients = vec![];
                for i in 0..3 {
                    let values = system.values(i)?;
                    let mut terms = vec![];
                    for chunk in values.as_chunks::<4>().0 {
                        if !chunk.iter().all(Q::is_integer) {
                            return None;
                        }
                        let mut row: Vec<_> = chunk.iter().map(Q::to_integer).collect();
                        while row.last().is_some_and(Zero::is_zero) {
                            row.pop();
                        }
                        terms.push(row);
                    }
                    while terms.last().is_some_and(Vec::is_empty) {
                        terms.pop();
                    }
                    coefficients.push(terms);
                }
                let w = Law { coefficients };
                w.check(p)?;
                Some(Evidence::State(w))
            }
        }
    }

    pub fn run(&self, order: Order, limit: usize) -> Option<Report> {
        self.run_points(order.points(), limit, self.width()?)
    }

    /// Choose vertical lines where the two input coefficients have no common zero.
    /// If B is proportional to A, the minimum is affine in p and q.
    pub fn structured(&self, limit: usize) -> Option<Report> {
        self.width()?;
        let Self::Minimum([a, b, _]) = self else {
            return None;
        };
        let [a0, a1, a2] = a.map(i64::from);
        let [b0, b1, b2] = b.map(i64::from);
        let u = a2 * b0 - b2 * a0;
        let v = a2 * b1 - b2 * a1;
        if u == 0 && v == 0 {
            return self.run_points(vec![[0, 0], [0, 1], [1, 0]], limit, 3);
        }
        let mut lines = (0u8..4).filter(|&x| u + v * (1 + i64::from(x)) != 0);
        let mut points = Vec::new();
        for count in [4, 3, 1] {
            let x = lines.next()?;
            points.extend((0..count).map(|y| [x, y]));
        }
        self.run_points(points, limit, 8)
    }

    fn run_points(&self, points: Vec<Point>, limit: usize, required: usize) -> Option<Report> {
        self.fit(points, limit, required, None)
    }

    pub fn try_sparse(&self, order: Order, limit: usize) -> Option<Report> {
        self.fit(order.points(), limit, self.width()?, Some(&[]))
    }

    /// Use prior successful ranks as hints. Always try a unique fit.
    pub fn guided(&self, order: Order, limit: usize, ranks: &[usize]) -> Option<Report> {
        let width = self.width()?;
        if ranks.is_empty()
            || ranks.len() > width
            || ranks.iter().any(|&r| r == 0 || r > width)
            || ranks.windows(2).any(|a| a[0] >= a[1])
        {
            return None;
        }
        self.fit(order.points(), limit, width, Some(ranks))
    }

    fn fit(
        &self,
        points: Vec<Point>,
        limit: usize,
        required: usize,
        ranks: Option<&[usize]>,
    ) -> Option<Report> {
        let mut system = System {
            pivots: vec![None; required],
            rank: 0,
        };
        let mut result = Report {
            trace: vec![],
            required,
            outcome: "ambiguous",
            evidence: None,
            attempts: vec![],
        };
        for point in points.into_iter().take(limit) {
            let mut row = self.sample(point)?;
            if required == 3 {
                let rhs = row.pop()?;
                row.truncate(3);
                row.push(rhs);
            }
            let columns = row.len();
            let old_rank = system.rank;
            let consistent = system.insert(row).is_some();
            result.trace.push((point, system.rank));
            if !consistent {
                result.outcome = "inconsistent";
                break;
            }
            if system.rank > old_rank
                && ranks.is_some_and(|r| {
                    r.is_empty() || r.contains(&system.rank) || system.rank == required
                })
            {
                // Try zero for every free coefficient. The pivot rows are reduced.
                // Only a proof can stop the search before the fit is unique.
                result.attempts.push(result.trace.len());
                let mut trial = System {
                    pivots: system.pivots.clone(),
                    rank: system.rank,
                };
                for (j, slot) in trial.pivots.iter_mut().enumerate() {
                    if slot.is_none() {
                        let mut unit = vec![q(0); columns];
                        unit[j] = q(1);
                        *slot = Some(unit);
                        trial.rank += 1;
                    }
                }
                result.evidence = self.certify(&trial);
                if result.evidence.is_some() {
                    result.outcome = "candidate";
                    break;
                }
                if system.rank == required {
                    result.outcome = "rejected";
                    break;
                }
            } else if system.rank == required {
                result.evidence = self.certify(&system);
                result.outcome = if result.evidence.is_some() {
                    "candidate"
                } else {
                    "rejected"
                };
                break;
            }
        }
        Some(result)
    }
}

#[derive(Serialize)]
pub struct Training {
    pub trials: Vec<(Order, Vec<Report>)>,
    pub chosen: Order,
}

pub fn train(tasks: &[Task]) -> Option<Training> {
    if !(1..=16).contains(&tasks.len()) {
        return None;
    }
    let mut trials = vec![];
    let mut best = None;
    for order in [Order::Prefix, Order::Total, Order::Axes, Order::Lines] {
        let reports = tasks
            .iter()
            .map(|task| task.run(order, 36))
            .collect::<Option<Vec<_>>>()?;
        let failures = reports.iter().filter(|r| r.evidence.is_none()).count();
        let count: usize = reports.iter().map(|r| r.trace.len()).sum();
        let distance: usize = reports
            .iter()
            .flat_map(|r| &r.trace)
            .map(|([x, y], _)| usize::from(x + y))
            .sum();
        let score = (failures, count, distance);
        if failures < tasks.len() && best.is_none_or(|(s, _)| score < s) {
            best = Some((score, order));
        }
        trials.push((order, reports));
    }
    Some(Training {
        trials,
        chosen: best?.1,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dependent_and_inconsistent_rows() {
        let mut system = System {
            pivots: vec![None; 2],
            rank: 0,
        };
        assert!(system.insert(vec![q(0), q(2), q(3)]).is_some());
        assert!(system.insert(vec![q(0), q(4), q(6)]).is_some());
        assert_eq!(system.rank, 1);
        assert!(system.values(0).is_none());
        assert!(system.insert(vec![q(0), q(4), q(5)]).is_none());
        assert!(system.insert(vec![q(1), q(2), q(4)]).is_some());
        assert_eq!(system.values(0), Some(vec![q(-1), q(-3) / q(2)]));
    }

    #[test]
    fn ambiguous_or_invalid_tasks_cannot_train() {
        let task = Task::Minimum([[1, 1, 1], [0, 0, 0], [2, 1, 1]]);
        assert!(
            task.run(Order::Lines, 36)
                .is_some_and(|r| r.trace.len() == 36
                    && r.outcome == "ambiguous"
                    && r.evidence.is_none())
        );
        assert!(train(&[task]).is_none());
        assert!(Task::Sphere([2, 0]).run(Order::Total, 4).is_none());
        assert!(Task::Minimum([[0, 1, 1]; 3]).run(Order::Total, 8).is_none());
    }

    #[test]
    fn adapt_to_a_common_factor() {
        let simple = Task::Minimum([[1, 1, 1], [-2, -2, -2], [2, -1, 3]]);
        assert!(
            simple
                .structured(3)
                .is_some_and(|r| r.required == 3 && r.evidence.is_some())
        );
        assert!(simple.structured(2).is_some_and(|r| r.evidence.is_none()));
        let singular = Task::Minimum([[1, 1, 1], [-1, 1, 0], [2, -1, 3]]);
        assert!(
            singular
                .run(Order::Total, 8)
                .is_some_and(|r| r.evidence.is_none())
        );
        assert!(singular.structured(8).is_some_and(|r| r.trace.len() == 8
            && r.evidence.is_some()
            && r.trace.iter().all(|([x, _], _)| *x != 0)));
        assert!(Task::Sphere([2, 1]).structured(8).is_none());
    }

    #[test]
    fn free_coefficients_require_proof() {
        let simple = Task::Minimum([[1, 1, 1], [-2, -2, -2], [2, -1, 3]]);
        assert!(
            simple
                .try_sparse(Order::Lines, 3)
                .is_some_and(|r| r.evidence.is_some() && r.attempts == [1, 2, 3])
        );
        assert!(
            simple
                .guided(Order::Lines, 3, &[3])
                .is_some_and(|r| r.evidence.is_some() && r.attempts == [3])
        );
        assert!(
            simple
                .guided(Order::Lines, 3, &[1, 2])
                .is_some_and(|r| r.evidence.is_none())
        );
        assert!(simple.guided(Order::Lines, 3, &[3, 3]).is_none());
        let regular = Task::Minimum([[1, 1, 1], [-1, 1, 0], [2, -1, 3]]);
        assert!(
            regular
                .guided(Order::Lines, 8, &[3])
                .is_some_and(|r| r.evidence.is_some() && r.attempts == [3, 8])
        );
    }

    #[test]
    fn stop_at_limit_or_unique_fit() {
        for (task, width) in [
            (Task::Minimum([[1, 1, 1], [0, 1, -1], [0, 1, 0]]), 8),
            (Task::Sphere([2, 1]), 4),
        ] {
            assert!(
                task.run(Order::Lines, width - 1)
                    .is_some_and(|r| r.outcome == "ambiguous" && r.evidence.is_none())
            );
            assert!(
                task.run(Order::Lines, 36)
                    .is_some_and(|r| r.trace.len() == width && r.evidence.is_some())
            );
        }
        for order in [
            Order::Axes,
            Order::Total,
            Order::Lines,
            Order::Shuffle(u32::MAX),
        ] {
            let mut points = order.points();
            points.sort();
            assert_eq!(points, Order::Prefix.points());
        }
    }
}
