//! Descent & Repel (Raayoni et al., arXiv:1907.00205, section 4 and table 6).
use super::*;
use std::collections::BTreeSet;

type Point = [f64; 2];
struct Model {
    fig: u8,
    target: f64,
    depth: i32,
    bounds: [Point; 2],
    count: usize,
}
impl Model {
    fn new(fig: u8) -> Self {
        use std::f64::consts::{E, PI};
        match fig {
            4 => Self {
                fig,
                target: PI,
                depth: 10,
                bounds: [[-20., 20.], [-20., 20.]],
                count: 600,
            },
            5 => Self {
                fig,
                target: E - 3.,
                depth: 20,
                bounds: [[-30., 20.], [-40., 10.]],
                count: 500,
            },
            // Independent two-coordinate experiment on the zeta3 cubic box.
            3 => Self {
                fig,
                target: 6.0 / 1.202_056_903_159_594_2,
                depth: 32,
                bounds: [[1., 30.], [-10., 10.]],
                count: 500,
            },
            // Additional table 1 experiment, not a parameter set from table 6.
            1 => Self {
                fig,
                target: 4. / PI,
                depth: 32,
                bounds: [[-10., 10.], [-10., 10.]],
                count: 500,
            },
            _ => unreachable!(),
        }
    }
    fn line(&self, t: f64) -> Point {
        match self.fig {
            3 => [1. + 29. * t, -7.],
            4 => [10., 30. * t - 15.],
            5 => [15. * t - 10., -20.],
            _ => [5., 12. * t - 6.],
        }
    }
    fn loss(&self, [x, y]: Point) -> (f64, Point) {
        let (mut z, mut dx, mut dy) = (0., 0., 0.);
        for index in (0..self.depth).rev() {
            let n = index as f64;
            let (a, b, ax, ay, bx, by) = match self.fig {
                3 => {
                    let j = n + 1.;
                    let h = 2. * j + 1.;
                    let d = h * j * (j + 1.);
                    (d * x + h * y, -j.powi(6), d, h, 0., 0.)
                }
                4 => (n, n * n + n * y + x, 0., 0., 1., n),
                5 => (n + x, -n + y, 1., 0., 0., 1.),
                _ => (x * (n + 1.) + y, (n + 1.).powi(2), n + 1., 1., 0., 0.),
            };
            let d = a + z;
            z = b / d;
            dx = (bx - z * (ax + dx)) / d;
            dy = (by - z * (ay + dy)) / d;
        }
        if matches!(self.fig, 1 | 3) {
            z += y;
            dy += 1.
        }
        let r = z - self.target;
        (r.abs(), [dx * r.signum(), dy * r.signum()])
    }
    fn clamp(&self, p: &mut Point) {
        for (x, [lo, hi]) in p.iter_mut().zip(self.bounds) {
            *x = x.clamp(lo, hi)
        }
    }
    fn descend(&self, p: &mut Point, cap: f64) {
        let (loss, [x, y]) = self.loss(*p);
        let norm = x.hypot(y);
        if norm > 0. && norm.is_finite() && loss.is_finite() {
            let step = (loss / norm).min(cap) / norm;
            p[0] -= x * step;
            p[1] -= y * step;
            self.clamp(p);
        }
    }
    fn integer(&self, x: i64, y: i64) -> Option<Hit> {
        // Convert table 6's b(0)/(a(0)+...) into the standard form.
        let (name, a, b, m) = match self.fig {
            3 => (
                "zeta3",
                vec![2 * x, 3 * x, x + 2 * y, y],
                vec![-1, 0, 0, 0, 0, 0, 0],
                [0, 6, 1, 0],
            ),
            4 => ("pi", vec![1, 0], vec![1, y, x], [0, x, 1, 0]),
            5 => ("e", vec![1, x], vec![-1, y], [0, y, 1, -3]),
            _ => ("pi", vec![x, y], vec![1, 0, 0], [0, 4, 1, 0]),
        };
        if m[1] == 0 || (1..1000).any(|n| poly(&b, n) == 0) {
            return None;
        }
        let (p, q) = exact(&a, &b, 1000);
        Target::new(name, 160)
            .matches(m, &p, &q, 100)
            .then(|| (name.to_owned(), a, b, m))
    }
}
fn repel(points: &mut [Point], model: &Model, c: f64) {
    let mut forces = vec![[0., 0.]; points.len()];
    for (i, &[x, y]) in points.iter().enumerate() {
        for (j, &[a, b]) in points[..i].iter().enumerate() {
            let (dx, dy) = (x - a, y - b);
            let d2 = dx * dx + dy * dy;
            if d2 == 0. {
                continue;
            }
            let f = c / (d2 * d2.sqrt());
            for (k, h) in [dx * f, dy * f].into_iter().enumerate() {
                forces[i][k] += h;
                forces[j][k] -= h;
            }
        }
    }
    for (p, [dx, dy]) in points.iter_mut().zip(forces) {
        let damp = (dx.hypot(dy) / 1.25).max(1.);
        p[0] += dx / damp;
        p[1] += dy / damp;
        model.clamp(p);
    }
}
pub fn run(name: &str, with_repel: bool) -> Vec<Hit> {
    let fig = match name {
        "zeta3" => 3,
        "pi" => 4,
        "e" => 5,
        "table1" => 1,
        _ => panic!("expected pi, e, or table1"),
    };
    let model = Model::new(fig);
    let mut points: Vec<_> = (0..model.count)
        .map(|i| model.line(i as f64 / (model.count - 1) as f64))
        .collect();
    let mut trace = Vec::new();
    let strength = std::env::var("V7_REPEL")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0.0005);
    for i in 0..48 {
        for p in &mut points {
            for _ in 0..4 {
                model.descend(p, 0.8)
            }
        }
        if with_repel {
            repel(&mut points, &model, strength)
        }
        if i % 8 == 0 {
            trace.push((i, points.clone()))
        }
    }
    for _ in 0..64 {
        for p in &mut points {
            model.descend(p, 0.25);
            for x in p {
                *x += 0.35 * (x.round() - *x)
            }
        }
    }
    trace.push((112, points.clone()));
    let grid: BTreeSet<_> = points
        .iter()
        .map(|[x, y]| (x.round() as i64, y.round() as i64))
        .collect();
    let mut hits = Vec::new();
    for &(x, y) in &grid {
        if let Some(hit) = model.integer(x, y) {
            hits.push(hit)
        }
    }
    eprintln!(
        "{}",
        serde_json::json!({"figure":fig,"points":model.count,"strength":strength,"repel":with_repel,
        "evaluations":model.count*(48*4+64),"unique":grid.len(),"hits":hits.len(),"trace":trace})
    );
    hits
}
#[test]
fn derivatives() {
    for fig in [1, 3, 4, 5] {
        let m = Model::new(fig);
        let p = [3.4, 2.7];
        let (_, g) = m.loss(p);
        for j in 0..2 {
            let mut a = p;
            let mut b = p;
            a[j] += 1e-6;
            b[j] -= 1e-6;
            assert!(((m.loss(a).0 - m.loss(b).0) / 2e-6 - g[j]).abs() < 1e-6);
        }
    }
}
