//! A bounded sign search over the original expression tree. Each branch
//! starts with a new builder. No local facts can escape through a cache.
use crate::{ProverConfig, casesplit};
use expr::{Expr, Poly, PolyLimits, RelOp};
use proof::{CertBuilder, Sign};
use verify::{L0Rule, Problem, ProofCert};

fn signed(b: &mut CertBuilder, e: &Expr, neg: bool, fuel: &mut usize) -> Option<usize> {
    *fuel = fuel.checked_sub(1)?;
    let p = Poly::from_expr(e, b.limits).ok()?;
    let p = if neg { p.neg() } else { p };
    if let Some(&id) = b.nonneg_steps.get(&p) {
        return Some(id);
    }
    let id = match e {
        Expr::Neg(a) => signed(b, a, !neg, fuel),
        Expr::Add(a, c) | Expr::Sub(a, c) => {
            let flip = matches!(e, Expr::Sub(..));
            signed(b, a, neg, fuel).and_then(|x| {
                signed(b, c, neg ^ flip, fuel).map(|y| b.push_step(L0Rule::AddNonNeg(x, y)))
            })
        }
        Expr::Mul(a, c) => [false, true].into_iter().find_map(|flip| {
            let x = signed(b, a, flip, fuel)?;
            let y = signed(b, c, neg ^ flip, fuel)?;
            Some(b.push_step(L0Rule::MulNonNeg(x, y)))
        }),
        _ => None,
    }
    .or_else(|| {
        b.sign(
            e,
            if neg {
                Sign::Nonpositive
            } else {
                Sign::Nonnegative
            },
        )
    })?;
    b.nonneg_steps.insert(p, id);
    Some(id)
}

fn tree(
    p: &Problem,
    e: &Expr,
    choices: &[Expr],
    lim: PolyLimits,
    depth: u8,
    fuel: &mut usize,
) -> Option<ProofCert> {
    *fuel = fuel.checked_sub(1)?;
    let mut b = CertBuilder::new(lim);
    b.seed_assumptions(p);
    if let Some(id) = signed(&mut b, e, false, &mut 48) {
        return Some(b.finish(id));
    }
    if depth == 0 {
        return None;
    }
    for (i, choice) in choices.iter().enumerate() {
        let (left, right) = casesplit::make_split_branches(p, choice);
        let Some(a) = tree(&left, e, &choices[i + 1..], lim, depth - 1, fuel) else {
            continue;
        };
        let Some(c) = tree(&right, e, &choices[i + 1..], lim, depth - 1, fuel) else {
            continue;
        };
        return Some(casesplit::wrap_split(choice.clone(), a, c));
    }
    None
}

pub fn prove_sign_tree(p: &Problem, cfg: &ProverConfig, lim: PolyLimits) -> Option<ProofCert> {
    let g = &p.goal;
    let (a, c) = match g.op {
        RelOp::Ge => (&g.lhs, &g.rhs),
        RelOp::Le => (&g.rhs, &g.lhs),
        _ => return None,
    };
    let e = if c == &Expr::int(0) {
        a.clone()
    } else {
        Expr::mk_sub(a.clone(), c.clone())
    };
    if !e.denominators().is_empty()
        || e.has_radicals()
        || e.has_abs()
        || Poly::from_expr(&e, lim).ok()?.num_terms() > 32
    {
        return None;
    }
    let mut stack = vec![&e];
    let mut choices = Vec::new();
    let mut nodes = 0;
    while let Some(t) = stack.pop() {
        nodes += 1;
        if nodes > 48 {
            return None;
        }
        match t {
            Expr::Mul(a, b) => {
                for f in [a.as_ref(), b.as_ref()] {
                    if !matches!(f, Expr::Num(_) | Expr::Pow(..)) && !choices.contains(f) {
                        choices.push(f.clone())
                    }
                    stack.push(f)
                }
            }
            Expr::Add(a, b) | Expr::Sub(a, b) => stack.extend([a.as_ref(), b.as_ref()]),
            Expr::Neg(a) => stack.push(a),
            _ => (),
        }
    }
    if choices.is_empty() {
        return None;
    }
    choices.truncate(3);
    tree(
        p,
        &e,
        &choices,
        lim,
        cfg.max_multistep_depth.min(2),
        &mut 10,
    )
}
