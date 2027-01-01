//! For a dependence with at least two weights on each side, interpolate
//! between coefficient bounds with a rational function.
mod reduce;
use super::{R, Sign, change_basis, nonnegative, sparse_sos};
use expr::{Poly, PolyLimits};
use num_traits::{One, Signed, Zero};
use verify::{Problem, ProofCert};

// A step proves a nonnegative quantity. The flag records strict positivity.
#[derive(Clone, Copy)]
struct Step(usize, bool);

impl Step {
    fn mul(self, b: &mut proof::CertBuilder, other: Self) -> Self {
        let strict = self.1 && other.1;
        let rule = if strict {
            R::MulPos(self.0, other.0)
        } else {
            R::MulNonNeg(self.0, other.0)
        };
        Self(b.push_step(rule), strict)
    }
}

struct Grid {
    gaps: Vec<Vec<Step>>,
    one: Step,
}

impl Grid {
    fn product(&self, b: &mut proof::CertBuilder, rows: &[usize], cols: &[usize]) -> Step {
        rows.iter()
            .flat_map(|&i| cols.iter().map(move |&j| self.gaps[i][j]))
            .fold(self.one, |s, v| s.mul(b, v))
    }

    // Sum, over paths that go right or down, the product of all gaps
    // off the path. A single row or column has no gaps off the path.
    fn denominator(&self, b: &mut proof::CertBuilder, rows: &[usize], cols: &[usize]) -> Step {
        if rows.len() == 1 || cols.len() == 1 {
            return self.one;
        }
        let rem = self.denominator(b, &rows[1..], cols);
        let down = self.product(b, &rows[..1], &cols[1..]).mul(b, rem);
        let rem = self.denominator(b, rows, &cols[1..]);
        let right = self.product(b, &rows[1..], &cols[..1]).mul(b, rem);
        Step(
            b.push_step(R::AddNonNeg(down.0, right.0)),
            down.1 || right.1,
        )
    }
}

pub(super) fn propose(
    p: &Problem,
    x: &str,
    blocks: &[(Poly, Poly)],
    w: &[&Poly],
) -> Option<ProofCert> {
    if !(3..=6).contains(&blocks.len()) || w.len() != blocks.len() + 1 {
        return None;
    }
    let cap = PolyLimits::default();
    let rows = blocks
        .iter()
        .map(|(m, _)| {
            let key = m.terms().keys().next()?;
            Some(
                w.iter()
                    .map(|v| v.terms().get(key).cloned().unwrap_or_default())
                    .collect(),
            )
        })
        .collect::<Option<Vec<_>>>()?;
    let kernel = algebra::rational_nullspace_basis(rows, w.len())?;
    let [s] = kernel.as_slice() else { return None };
    if s.iter().any(Zero::is_zero)
        || s.iter().filter(|v| v.is_positive()).count() < 2
        || s.iter().filter(|v| v.is_negative()).count() < 2
    {
        return None;
    }
    let base = change_basis(blocks, &w[..blocks.len()])?;
    let mut lower = vec![];
    let mut upper = vec![];
    for (&weight, q) in w.iter().zip(s) {
        let bound = base
            .iter()
            .find(|(v, _)| v == weight)
            .map_or_else(Poly::zero, |(_, c)| c.scale(&(-q.recip())));
        let row = ((weight, q.abs()), bound);
        if q.is_positive() {
            lower.push(row);
        } else {
            upper.push(row);
        }
    }
    let (mut b, target, _, strict) = sparse_sos::lower_poly_target(p, cap)?;
    if strict {
        return None;
    }
    let mut gaps = vec![];
    for (_, l) in &lower {
        let mut row = vec![];
        for (_, u) in &upper {
            let gap = u.sub(l, cap).ok()?;
            if gap.is_zero() {
                return reduce::propose(p, x, &lower, &upper);
            }
            row.push(if let Some(id) = b.prove_pos(&gap.to_expr()) {
                Step(id, true)
            } else {
                Step(nonnegative(&mut b, &gap, &[x.to_owned()], true)?, false)
            });
        }
        gaps.push(row);
    }
    let one = Step(b.push_step(R::ConstPos(super::Q::one())), true);
    let grid = Grid { gaps, one };
    let rows = (0..lower.len()).collect::<Vec<_>>();
    let mut cols = (0..upper.len()).collect::<Vec<_>>();
    cols.sort_by_key(|&j| rows.iter().position(|&i| !grid.gaps[i][j].1));
    let den = grid.denominator(&mut b, &rows, &cols);
    if !den.1 {
        return reduce::propose(p, x, &lower, &upper);
    }
    let pos = den.0;
    let mut sum = None;
    for (side, weights) in [lower, upper].into_iter().enumerate() {
        for (i, ((weight, scale), _)) in weights.into_iter().enumerate() {
            let id = b.sign(&weight.to_expr(), Sign::Nonnegative)?;
            let scalar = b.push_step(R::ConstPos(scale));
            let scaled = b.push_step(R::MulNonNeg(id, scalar));
            let (mut rr, mut cc) = (rows.clone(), cols.clone());
            let factor = if side == 0 {
                rr.retain(|&v| v != i);
                grid.product(&mut b, &[i], &cols)
            } else {
                cc.retain(|&v| v != i);
                grid.product(&mut b, &rows, &[i])
            };
            let rest = grid.denominator(&mut b, &rr, &cc);
            let coeff = factor.mul(&mut b, rest);
            let term = b.push_step(R::MulNonNeg(scaled, coeff.0));
            sum = Some(match sum {
                None => term,
                Some(prev) => b.push_step(R::AddNonNeg(prev, term)),
            });
        }
    }
    let id = b.push_step(R::DivPosFactor {
        product_step: sum?,
        pos_factor_step: pos,
        quotient: target.to_expr(),
    });
    let cert = b.finish(id);
    p.check_proof(&cert, cap).ok()?;
    Some(cert)
}

#[test]
fn changing_bounds() -> Result<(), Box<dyn std::error::Error>> {
    use expr::parse_relation;
    let cap = PolyLimits::default();
    let mut stats = [[0; 3]; 2];
    for n in 2..=41 {
        for (group, (a, b, c, s)) in [(1, 1, 1, 0), (n, n + 1, 2 * n + 1, 1)]
            .into_iter()
            .enumerate()
        {
            let y = format!("({n}*x+{s})");
            let goal = format!("({b}*({y}-1)^2-{a})*(u-v)+{a}*(u+z)+{c}*({y}+1)^2*(u-z)>=0");
            let p = Problem {
                variables: ["x", "u", "v", "z"].map(String::from).to_vec(),
                assumptions: ["x+1>=0", "1-x>=0", "u+v>=0", "u-v>=0", "u+z>=0", "u-z>=0"]
                    .into_iter()
                    .map(parse_relation)
                    .collect::<Result<_, _>>()?,
                goal: parse_relation(&goal)?,
            };
            let (builder, f, _, _) = sparse_sos::lower_poly_target(&p, cap).ok_or("lower")?;
            let blocks = super::sections(&f, "x").ok_or("blocks")?;
            let w = builder
                .nonneg_steps
                .keys()
                .filter(|v| !v.to_expr().free_vars().contains("x"))
                .collect::<Vec<_>>();
            if super::contact::propose(&p, "x", &blocks, &w).is_some() {
                stats[group][0] += 1;
            }
            if let Some(cert) = propose(&p, "x", &blocks, &w) {
                verify::verify_proof(&p, &cert, cap)?;
                stats[group][1] += 1;
            }
            if let Some(cert) = super::propose(&p, &f, &builder) {
                verify::verify_proof(&p, &cert, cap)?;
                stats[group][2] += 1;
            }
        }
    }
    println!("contact, fraction, planner {stats:?}");
    assert_eq!(stats, [[0, 40, 40]; 2]);
    Ok(())
}

#[test]
fn larger_grids() -> Result<(), Box<dyn std::error::Error>> {
    use expr::parse_relation;
    let cap = PolyLimits::default();
    let mut stats = [0; 3];
    for (m, n) in [(2, 3), (3, 2), (2, 4), (4, 2), (3, 3)] {
        for k in 5..=10 {
            let mut variables = vec!["x".to_owned()];
            let mut assumptions = vec![parse_relation("x>=0")?, parse_relation("1-x>=0")?];
            let mut last = vec![];
            let mut terms = vec![];
            for i in 1..=m {
                variables.push(format!("a{i}"));
                assumptions.push(parse_relation(&format!("a{i}>=0"))?);
                last.push(format!("{i}*a{i}"));
                terms.push(format!("{i}*a{i}*({k}*x-{i})^2"));
            }
            let mut other = vec![];
            for j in 1..n {
                variables.push(format!("b{j}"));
                assumptions.push(parse_relation(&format!("b{j}>=0"))?);
                other.push(format!("{}*b{j}", j + 1));
                terms.push(format!("{}*b{j}*({k}*x-{j})^2", j + 1));
            }
            let rem = format!("({}-({}))", last.join("+"), other.join("+"));
            assumptions.push(parse_relation(&format!("{rem}>=0"))?);
            terms.push(format!("{rem}*({k}*x-{n})^2"));
            let p = Problem {
                variables,
                assumptions,
                goal: parse_relation(&format!("{}>=0", terms.join("+")))?,
            };
            let (b, f, _, _) = sparse_sos::lower_poly_target(&p, cap).ok_or("lower")?;
            let blocks = super::sections(&f, "x").ok_or("blocks")?;
            if super::ranked(
                &p,
                "x",
                &blocks,
                &b,
                None,
                &mut 0,
                super::SearchOrder::Planes,
            )
            .is_some()
            {
                stats[0] += 1;
            }
            let weights = b
                .nonneg_steps
                .keys()
                .filter(|v| !v.to_expr().free_vars().contains("x"))
                .collect::<Vec<_>>();
            if let Some(c) = propose(&p, "x", &blocks, &weights) {
                verify::verify_proof(&p, &c, cap)?;
                stats[1] += 1;
            }
            if let Some(c) = super::propose(&p, &f, &b) {
                verify::verify_proof(&p, &c, cap)?;
                stats[2] += 1;
            }
        }
    }
    println!("planes, grid, planner {stats:?}");
    assert_eq!(&stats[1..], &[30, 30]);
    Ok(())
}
