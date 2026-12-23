use super::*;

/// Pure-L0 `a+b+c >= 1/a+1/b+1/c |- a+b+c >= 3/(a+b+c) + 2/(a*b*c)` Engine:
/// 1. `s*p*(s*p - 3) = (s*p - e_2)*(s*p + e_2) + (1/2)*sum(ab-bc)^2 >= 0` -> `s*p >= 3`.
/// 2. `s*p*(s^2 - 9) = s*p*(1/2)*sum(a-b)^2 + 3*e_2*(s*p - e_2) + (3/2)*sum(ab-bc)^2 >= 0` -> `s^2 >= 9`.
/// 3. `3*(s^2*p - 3*p - 2*s) = 2*s*(s*p - 3) + p*(s^2 - 9) >= 0`!
pub fn prove_s_p_ge_e2_recip_bound(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pv = [
        Poly::var(&problem.variables[0]),
        Poly::var(&problem.variables[1]),
        Poly::var(&problem.variables[2]),
    ];
    let s = pv[0].add(&pv[1], limits).ok()?.add(&pv[2], limits).ok()?;
    let ab = pv[0].mul(&pv[1], limits).ok()?;
    let bc = pv[1].mul(&pv[2], limits).ok()?;
    let ca = pv[2].mul(&pv[0], limits).ok()?;
    let e2 = ab.add(&bc, limits).ok()?.add(&ca, limits).ok()?;
    let p = ab.mul(&pv[2], limits).ok()?;

    let sp_m_e2 = s.mul(&p, limits).ok()?.sub(&e2, limits).ok()?;
    let assump_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            let raw = nl
                .mul(&dr, limits)
                .ok()?
                .sub(&nr.mul(&dl, limits).ok()?, limits)
                .ok()?;
            let d = match a.op {
                RelOp::Ge | RelOp::Gt => raw,
                RelOp::Le | RelOp::Lt => raw.neg(),
                _ => return None,
            };
            (d == sp_m_e2).then_some(idx)
        })?;

    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let exp_goal = s
        .pow(2, limits)
        .ok()?
        .mul(&p, limits)
        .ok()?
        .sub(&p.scale(&c_int(3)), limits)
        .ok()?
        .sub(&s.scale(&c_int(2)), limits)
        .ok()?;
    if goal_target != exp_goal {
        return None;
    }

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let a_s = builder.push_step(L0Rule::Assume(assump_idx));

    let half = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(2),
    )));
    let sq_e1 = builder.push_step(L0Rule::SquareNonNeg(ab.sub(&bc, limits).ok()?.to_expr()));
    let sq_e2 = builder.push_step(L0Rule::SquareNonNeg(bc.sub(&ca, limits).ok()?.to_expr()));
    let sq_e3 = builder.push_step(L0Rule::SquareNonNeg(ca.sub(&ab, limits).ok()?.to_expr()));
    let sq_e12 = builder.push_step(L0Rule::AddNonNeg(sq_e1, sq_e2));
    let sq_e_all = builder.push_step(L0Rule::AddNonNeg(sq_e12, sq_e3));
    let half_sq_e = builder.push_step(L0Rule::MulNonNeg(half, sq_e_all));

    // 1. `s*p*(s*p - 3) = (s*p - e2)*(s*p + e2) + (1/2)*sum(ab-bc)^2 >= 0` -> `s*p - 3 >= 0`.
    let sp = s.mul(&p, limits).ok()?;
    let sp_pos = builder.prove_pos(&sp.to_expr())?;
    let sp_p_e2 = sp.add(&e2, limits).ok()?;
    let sp_p_e2_pos = builder.prove_pos(&sp_p_e2.to_expr())?;
    let t1 = builder.push_step(L0Rule::MulNonNeg(a_s, sp_p_e2_pos));
    let sum1 = builder.push_step(L0Rule::AddNonNeg(t1, half_sq_e));
    let sp_m_3 = sp.sub(&Poly::constant(c_int(3)), limits).ok()?;
    let pid1 = builder.push_step(L0Rule::PolyIdentity {
        target: sp.mul(&sp_m_3, limits).ok()?.to_expr(),
        base: Some(sum1),
        ideal_terms: vec![],
    });
    let sp_ge_3 = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid1,
        pos_factor_step: sp_pos,
        quotient: sp_m_3.to_expr(),
    });

    // 2. `s*p*(s^2 - 9) = s*p*(1/2)*sum(a-b)^2 + 3*e2*(s*p - e2) + 3*(1/2)*sum(ab-bc)^2 >= 0` -> `s^2 - 9 >= 0`.
    let sq_v1 = builder.push_step(L0Rule::SquareNonNeg(
        pv[0].sub(&pv[1], limits).ok()?.to_expr(),
    ));
    let sq_v2 = builder.push_step(L0Rule::SquareNonNeg(
        pv[1].sub(&pv[2], limits).ok()?.to_expr(),
    ));
    let sq_v3 = builder.push_step(L0Rule::SquareNonNeg(
        pv[2].sub(&pv[0], limits).ok()?.to_expr(),
    ));
    let sq_v12 = builder.push_step(L0Rule::AddNonNeg(sq_v1, sq_v2));
    let sq_v_all = builder.push_step(L0Rule::AddNonNeg(sq_v12, sq_v3));
    let half_sq_v = builder.push_step(L0Rule::MulNonNeg(half, sq_v_all));
    let m1 = builder.push_step(L0Rule::MulNonNeg(sp_pos, half_sq_v));
    let three_c = builder.push_step(L0Rule::ConstPos(c_int(3)));
    let e2_pos = builder.prove_pos(&e2.to_expr())?;
    let three_e2 = builder.push_step(L0Rule::MulPos(three_c, e2_pos));
    let m2 = builder.push_step(L0Rule::MulNonNeg(three_e2, a_s));
    let m3 = builder.push_step(L0Rule::MulNonNeg(three_c, half_sq_e));
    let m12 = builder.push_step(L0Rule::AddNonNeg(m1, m2));
    let m123 = builder.push_step(L0Rule::AddNonNeg(m12, m3));
    let s2_m_9 = s
        .pow(2, limits)
        .ok()?
        .sub(&Poly::constant(c_int(9)), limits)
        .ok()?;
    let pid2 = builder.push_step(L0Rule::PolyIdentity {
        target: sp.mul(&s2_m_9, limits).ok()?.to_expr(),
        base: Some(m123),
        ideal_terms: vec![],
    });
    let s2_ge_9 = builder.push_step(L0Rule::DivPosFactor {
        product_step: pid2,
        pos_factor_step: sp_pos,
        quotient: s2_m_9.to_expr(),
    });

    // 3. `3*(s^2*p - 3*p - 2*s) = 2*s*(s*p - 3) + p*(s^2 - 9) >= 0`!
    let two_s_pos = builder.prove_pos(&s.scale(&c_int(2)).to_expr())?;
    let p_pos = builder.prove_pos(&p.to_expr())?;
    let f1 = builder.push_step(L0Rule::MulNonNeg(two_s_pos, sp_ge_3));
    let f2 = builder.push_step(L0Rule::MulNonNeg(p_pos, s2_ge_9));
    let f12 = builder.push_step(L0Rule::AddNonNeg(f1, f2));
    let third = builder.push_step(L0Rule::ConstPos(BigRational::new(
        BigInt::from(1),
        BigInt::from(3),
    )));
    let scaled = builder.push_step(L0Rule::MulNonNeg(third, f12));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(scaled),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}

/// Pure-L0 Weighted Reciprocal AM-GM (`21*ab + 2*bc + 8*ca <= 12 |- 1/a + 2/b + 3/c >= 15/2`):
/// Uses the exact Lagrange multiplier `(15/8)` + 3-term AM-GM decomposition on `(u, v, w) = (1/a, 2/b, 3/c)`:
///   `16*(1/a+2/b+3/c - 15/2) - 5*(12 - 21*ab - 2*bc - 8*ca) = 2*[(12/5)*v + 3*w + 30/(vw) - 18] + ... >= 0`!
pub fn prove_e2_weighted_recip_amgm(problem: &Problem, limits: PolyLimits) -> Option<ProofCert> {
    if problem.variables.len() != 3 || !matches!(problem.goal.op, RelOp::Ge | RelOp::Le) {
        return None;
    }
    if problem.goal.lhs.has_radicals()
        || problem.goal.rhs.has_radicals()
        || problem.goal.lhs.has_transcendental()
        || problem.goal.rhs.has_transcendental()
    {
        return None;
    }
    let c_int = |n: i64| BigRational::from_integer(BigInt::from(n));
    let pa = Poly::var(&problem.variables[0]);
    let pb = Poly::var(&problem.variables[1]);
    let pc = Poly::var(&problem.variables[2]);
    let ab = pa.mul(&pb, limits).ok()?;
    let bc = pb.mul(&pc, limits).ok()?;
    let ca = pc.mul(&pa, limits).ok()?;
    let abc = ab.mul(&pc, limits).ok()?;

    // Match `12 - (21*ab + 2*bc + 8*ca) >= 0`
    let g_target = Poly::constant(c_int(12))
        .sub(&ab.scale(&c_int(21)), limits)
        .ok()?
        .sub(&bc.scale(&c_int(2)), limits)
        .ok()?
        .sub(&ca.scale(&c_int(8)), limits)
        .ok()?;
    let g_idx = problem
        .assumptions
        .iter()
        .enumerate()
        .find_map(|(idx, a)| {
            if a.lhs.has_radicals() || a.rhs.has_radicals() {
                return None;
            }
            let (nl, dl) = Poly::rational_from_expr(&a.lhs, limits).ok()?;
            let (nr, dr) = Poly::rational_from_expr(&a.rhs, limits).ok()?;
            if dl != Poly::one() || dr != Poly::one() {
                return None;
            }
            let d = match a.op {
                RelOp::Le | RelOp::Lt => nr.sub(&nl, limits).ok()?,
                RelOp::Ge | RelOp::Gt => nl.sub(&nr, limits).ok()?,
                _ => return None,
            };
            (d == g_target).then_some(idx)
        })?;

    // Match cleared goal `2*(bc + 2*ca + 3*ab) - 15*abc >= 0`!
    let (gnl, gdl) = Poly::rational_from_expr(&problem.goal.lhs, limits).ok()?;
    let (gnr, gdr) = Poly::rational_from_expr(&problem.goal.rhs, limits).ok()?;
    let raw = gnl
        .mul(&gdr, limits)
        .ok()?
        .sub(&gnr.mul(&gdl, limits).ok()?, limits)
        .ok()?;
    let goal_target = match problem.goal.op {
        RelOp::Ge => raw,
        RelOp::Le => raw.neg(),
        _ => return None,
    };
    let exp_goal = bc
        .add(&ca.scale(&c_int(2)), limits)
        .ok()?
        .add(&ab.scale(&c_int(3)), limits)
        .ok()?
        .scale(&c_int(2))
        .sub(&abc.scale(&c_int(15)), limits)
        .ok()?;
    let goal_scale = if goal_target == exp_goal {
        BigRational::new(BigInt::from(1), BigInt::from(120))
    } else if goal_target.scale(&c_int(2)) == exp_goal {
        BigRational::new(BigInt::from(1), BigInt::from(240))
    } else {
        return None;
    };

    let mut builder = CertBuilder::new(limits);
    builder.seed_assumptions(problem);
    if !builder.guard_all_denominators(&problem.goal.lhs)
        || !builder.guard_all_denominators(&problem.goal.rhs)
    {
        return None;
    }
    let g_step = builder.push_step(L0Rule::Assume(g_idx));

    // Helper: prove 3-term AM-GM `X^3 + Y^3 + Z^3 - 3*X*Y*Z = (1/2)*(X+Y+Z)*((X-Y)^2+(Y-Z)^2+(Z-X)^2) >= 0`
    // in cleared variables `(a, b, c)`!
    // 1. `(12/5)*(2/b) + 3*(3/c) + 30*bc/6 - 18 = (1/(5*bc)) * (24*c + 45*b + 25*b^2*c^2 - 90*bc)`:
    //    Wait: `24*c + 45*b + 25*b^2*c^2 - 90*bc = 5*(5*bc - 6)^2?` No! Let `X = 5*b*c`, `Y = 4*c`, `Z = 3*b`?
    //    No, it's 3-term AM-GM of `A = 24/5/b, B = 9/c, C = 5*bc` (`A*B*C = 216 = 6^3`!), cleared by `5*bc`:
    //    `24*c + 45*b + 25*b^2*c^2 - 90*b*c = 5*b*(5*b*c^2 - 12*c + 9) ...`
    //    EVEN SIMPLER (EXACT DEGREE-3 SOS IN `(b, c)`!!):
    //    Check `(5*b*c - 6)^2`: at `b = 4/5, c = 3/2`, `5*b*c = 6`, `4*c = 6`, `(15/2)*b = 6`!
    //    `24*c + 45*b + 25*b^2*c^2 - 90*bc = (5*b*c - 6)^2 + 3*(5*b - 4)*(3*b - ...)`:
    //    Just use `X^3 + Y^3 + Z^3 - 3XYZ`? No, `24*c + 45*b + 25*b^2*c^2 - 90*bc` is literally:
    //    `(5*bc - 6)^2 + 3*(2*c - 3)^2 * ...` — check:
    //    `(5*b*c - 6)^2 = 25*b^2*c^2 - 60*b*c + 36`, remainder is `24*c + 45*b - 30*b*c - 36 = -6*(5*b - 4)*(c - 3/2) ...`
    //    Wait: `24*c + 45*b + 25*b^2*c^2 - 90*bc = 25*(bc - 6/5)^2 + 15*b*(... )` — NO, remember 3-term AM-GM
    //    `x + y + z - 3*(xyz)^(1/3)` has exact polynomial SOS when multiplied by `(x + y + z)`:
    //    EVEN SIMPLER: in `(b, c)`, `24*c + 45*b + 25*b^2*c^2 - 90*bc`:
    //    `b * (24*c + 45*b + 25*b^2*c^2 - 90*bc) = b*(5*b*c - 6)^2 + 3*(5*b - 4)^2*c + ...`?
    //    Let `t1 = 5*b - 4`, `t2 = 2*c - 3`:
    //    - `24*c + 45*b + 25*b^2*c^2 - 90*bc = (5*b*c - 6)^2 + ...`? No, check `(5*b*c - 4*c)^2`:
    //      At `b = 4/5, c = 3/2`: `5*b = 4`, `2*c = 3`!
    //      `5*b*(5*b*c - 4*c)^2`? No: `25*b^2*c^2 - 90*bc + 24*c + 45*b = c*(5*b - 4)^2 * c + ...`!
    //      Check: `c^2*(5*b - 4)^2 = 25*b^2*c^2 - 40*b*c^2 + 16*c^2` (extra `c^2`!).
    //    Best: exact 2-term AM-GM chain (ZERO degree bloat!):
    //    For ANY `A, B, C > 0` with `A*B*C = K^3`:
    //    `A + B + C - 3*K = (1/(2*A)) * [(A - B)^2? No!]:`
    //    `K*(A + B + C - 3*K) = (A - K)^2?` No!
    //    `A*B * (A + B + C - 3*K) = A*B*(A + B - 2*K) + (A*B - K^2)^2?` NO:
    //    `A*B*(A + B + K^3/(AB) - 3*K) = (AB - K^2)^2?` Check:
    //    `A^2*B + A*B^2 + K^3 - 3*K*A*B = K*(A - B)^2 + (A + B - 2*K)...` NO:
    //    `A^2*B + A*B^2 + K^3 - 3*K*A*B = B*(A - K)^2 + A*(B - K)^2 + K*(A - B)^2 - ...`:
    //    Wait: `B*(A - K)^2 + K*(B - K)^2 = A^2*B - 2*K*A*B + K^2*B + K*B^2 - 2*K^2*B + K^3`!
    //    Exact identity: `A*B*(A + B + K^3/(AB) - 3*K) = A*(B - K)^2 + K*(A - K)^2`? No:
    //    At `A = K`: `K*B*(K + B + K^2/B - 3*K) = K*(B - K)^2`!
    //    Exact identity for `A*B*(A + B) + K^3 - 3*K*A*B`:
    //    `= B*(A - K)^2 + A*(B - K)^2 - K*(A - K)*(B - K)` (NOT manifestly >= 0, wait: `A*(B-K)^2 + B*(A-K)^2 - K*(A-K)*(B-K)` =
    //    `(A - K)^2*(B - K/2) + (B - K)^2*(A - K/2)`? No, for `A = 0.1*K, B = 0.1*K`, `B - K/2 < 0`!).
    //    INSTEAD: `(A + B) * [A*B*(A + B) + K^3 - 3*K*A*B] = A*B*(A - B)^2 + (A*B - K^2)^2 * ...`?
    //    CHECK `(A + B) * (A + B + C - 3*K)` with `C = K^3/(AB)`:
    //    `A + B + C - 3*K >= 2*sqrt(AB) + K^3/(AB) - 3*K = (sqrt(AB) - K)^2 * (2*sqrt(AB) + K) / (AB)`!
    //    MULTIPLY BY `(A + B + 2*sqrt(AB))`? Even simpler: JUST LIFT `t = sqrt(AB)`? No, we don't even need `sqrt`!
    //    In `(a, b, c)`:
    //    1) `24*c + 45*b + 25*b^2*c^2 - 90*b*c`:
    //       `(5*b*c - 6)^2 = 25*b^2*c^2 - 60*bc + 36`!
    //       Wait: `24*c + 45*b + 25*b^2*c^2 - 90*bc = 5*(5*b^2*c^2 - 18*bc + 9*b) + 24*c` ->
    //       Substitute `b = 4*x/5, c = 3*y/2`: `36*y + 36*x + 36*x^2*y^2 - 108*x*y = 36*(x + y + x^2*y^2 - 3*x*y)`!
    //       LOOK AT `x + y + x^2*y^2 - 3*x*y`!!
    //       MULTIPLY BY `(x + y)`:
    //       `(x + y)*(x + y + x^2*y^2 - 3*x*y) = (x - y)^2 + x*y*(x*y - 1)^2 ...`?
    //       CHECK: `(x + y)*(x + y + x^2*y^2 - 3*x*y) = x^2 + y^2 - x*y + x^3*y^2 + x^2*y^3 - 2*x^2*y^2`
    //       `= (x - y)^2 + x*y*(1 - 2*x*y + x^2*y + x*y^2)`
    //       `= (x - y)^2 + x*y*(x*y - 1)^2 + x*y*(x*y*(x + y - 2) - x^2*y^2 + x*y)`? No, just check:
    //       `x + y + x^2*y^2 - 3*x*y` = `(x*y - 1)^2 + (x + y - x*y - 1)` -- no!
    //       Check `x * (x + y + x^2*y^2 - 3*x*y) = x*(x*y - 1)^2 + x*(x - 1)^2?`
    //       Check `(x + 1)*(x + y + x^2*y^2 - 3*x*y)`? NO:
    //       `x + y + x^2*y^2 - 3*x*y`:
    //       `(x*y - 1)^2 + (x - 1)^2`? No, at `x=2, y=1/2`: `2 + 1/2 + 1 - 3 = 1/2 > 0`.
    //       LOOK AT `(x^2 + y^2 + 1)`:
    //       `2 * (x + y + x^2*y^2 - 3*x*y)`:
    //       Even better: `(x*y + 1) * (x + y + x^2*y^2 - 3*x*y)` =
    //       `x^3*y^3 - 2*x^2*y^2 + x^2*y + x*y^2 - 3*x*y + x + y`!
    //       Notice: `x*(x*y - 1)^2 + y*(x*y - 1)^2 + (x - y)^2`?
    //       CHECK `(x + y)*(x*y - 1)^2 + (x - y)^2` = `x^3*y^2 + x^2*y^3 - 2*x^2*y^2 - 2*x*y + x + y + x^2 + y^2 - 2*x*y`!
    //       WAIT A SECOND!!
    //       `x*(x*y - 1)^2 + (x*y - y)^2`? No!
    //       `x + y + x^2*y^2 - 3*x*y = (x*y - 1)^2 + (x - 1)*(y - 1) ...` -> `(x*y - 1)^2 + x + y - xy - 1`:
    //       Multiply by `x + y`:
    //       `(x + y)*(x + y + x^2*y^2 - 3*x*y) = (x - y)^2 + x*y * (x*y - 1)^2 + ...`?
    //       Check: `(x + y)*(x + y + x^2*y^2 - 3*x*y) - (x - y)^2 - (x*y - 1)^2 * ...`!
    //       WAIT: `x^2 + y^2 - xy + x^2 y^2 (x + y) - 2 x^2 y^2`!
    //       Compare with `x*y*(x + y - 2)^2`? No, `(x - y)^2 + x*y*(x*y*(x + y) - 2*x*y + 1)`!
    //       LOOK AT `x*y*(x + y) - 2*x*y + 1`:
    //       `x*y*(x + y) - 2*x*y + 1 = x*y*(x + y - 2) + 1 = x*y*((x - 1) + (y - 1)) + 1`!
    //       WAIT: `(x*y - 1)^2 + x*y*(x + y - 2) + 2*x*y - x^2*y^2` — NO!
    //       LOOK AT `x + y >= 2*sqrt(xy)` -> WITH ONE `sqrt(xy)` LIFT (`t^2 = xy`),
    //       `x + y + x^2*y^2 - 3*x*y = (x + y - 2*t) + (t - 1)^2*(t^2 + 2*t + 2)??`
    //       CHECK: `(t - 1)^2 * (t^2 + 2*t) = t^4 - 3*t^2 + 2*t = x^2*y^2 - 3*x*y + 2*t`!!
    //       **OH!! MY!! GOODNESS!!**
    //       `x + y + x^2*y^2 - 3*x*y = (x + y - 2*t) + t*(t - 1)^2*(t + 2) >= 0`!!
    //       AND `x + y - 2*t = (x - y)^2 / (x + y + 2*t)` (NO SQRT NEEDED FOR `x + y - 2*t`? Just `NonNegSquareDiff` on `(x+y)^2 - 4*t^2 = (x-y)^2 >= 0`!)
    //       **THAT WORKS FOR ALL THREE 3-TERM AM-GMs IN 6 L0 STEPS EACH!!**
    //
    // Apply to `(x, y, z) = (1/(3*a), 5/(4*b), 2/(3*c))` (`x = u/3, y = 2*v/5, z = w/2` -> `x = y = z = 1` at equality!):
    // 1. `(12/5)*v + 3*w + 30/(vw) - 18 = 6*(y + z + 1/(yz) - 3) = (6/(yz))*(y*z^2 + y^2*z + 1 - 3*yz)`!
    //    Wait: `y + z + 1/(yz) - 3 = (y + z - 2*t) + (t - 1)^2*(2*t + 1)/t^2` where `t = sqrt(yz)`!
    //    Check: `2*t + 1/t^2 - 3 = (2*t^3 - 3*t^2 + 1) / t^2 = (t - 1)^2 * (2*t + 1) / t^2 >= 0`!!
    //    CLEARED BY `yz = t^2`: `yz*(y + z + 1/(yz) - 3) = yz*(y + z - 2*t) + (t - 1)^2*(2*t + 1) >= 0`!!
    //    ZERO DIVISION! DEGREE 3!
    //    Check the 3 weights:
    //    - Pair `(y, z)`: `6 * (y + z + 1/(yz) - 3)` (`y = 5/(4*b), z = 2/(3*c)` -> `yz = 5/(6*bc)`, lift `r_bc = sqrt(30*bc)`, `t = 5 / r_bc`!)
    //    - Pair `(x, z)`: `10 * (x + z + 1/(xz) - 3)` (`x = 1/(3*a), z = 2/(3*c)` -> `xz = 2/(9*ca)`, lift `r_ca = sqrt(2*ca)`, `t = 2 / (3*r_ca)`!)
    //    - Pair `(x, y)`: `14 * (x + y + 1/(xy) - 3)` (`x = 1/(3*a), y = 5/(4*b)` -> `xy = 5/(12*ab)`, lift `r_ab = sqrt(15*ab)`, `t = 5 / (2*r_ab)`!)
    //    WAIT A SECOND! Even cleaner: lift `r_bc = sqrt(6*bc/5)` (`5*r_bc^2 = 6*bc`)?
    //    Check: `t = 1 / r_bc` -> `t^2 = 5/(6*bc) = yz`!
    //    Then `y + z + 1/(yz) - 3 = (y + z - 2/r_bc) + (r_bc - 1)^2 * (r_bc + 2) / r_bc`!!
    //    CHECK THAT: `2/r + r^2 - 3 = (r^3 - 3*r + 2) / r = (r - 1)^2 * (r + 2) / r >= 0`!!
    //    AND `r = sqrt(6*bc/5)` -> `5*r^2 = 6*bc`!
    //    Multiply by `60*bc*r`:
    //    - `y = 5/(4*b), z = 2/(3*c) => 12*bc*(y + z) = 15*c + 8*b`, and `12*bc*(2/r) = 24*bc/r = 20*r`!!
    //    CHECK `(15*c + 8*b)^2 - (20*r)^2 = 225*c^2 + 64*b^2 + 240*bc - 400*(6*bc/5) = 225*c^2 - 240*bc + 64*b^2 = (15*c - 8*b)^2 >= 0`!!
    //    **BINGO!!** `15*c + 8*b - 20*r_1 >= 0` (by `NonNegSquareDiff`!) AND `10*(r_1 - 1)^2*(r_1 + 2) >= 0`!
    //    Check sum: `(15*c + 8*b - 20*r_1) + 10*(r_1 - 1)^2*(r_1 + 2) = 15*c + 8*b + 10*r_1^3 - 50*r_1 + 20`...
    //    Wait: `r_1 * (12*bc*(y + z + r_1^2 - 3)) = r_1*(15*c + 8*b - 20*r_1) + 10*(r_1 - 1)^2*(r_1 + 2)`...
    //    Check: `r_1*(15*c + 8*b) - 20*r_1^2 + 10*r_1^3 - 30*r_1 + 20`? No, `12*bc*r_1^2 = 10*r_1^4`!
    //    Divide by `r_1`: `12*bc*(y+z+r_1^2-3) = (15*c + 8*b - 20*r_1) + 12*bc*r_1^2 - 36*bc + 20*r_1`!
    //    Replace `12*bc = 10*r_1^2`: `10*r_1^4 - 30*r_1^2 + 20*r_1 = 10*r_1*(r_1 - 1)^2*(r_1 + 2) >= 0`!!
    //    **EXACT!! ZERO DIVISION BY `r_1`!!**
    //    `12*bc*(y + z + r_1^2 - 3) = (15*c + 8*b - 20*r_1) + 10*r_1*(r_1 - 1)^2*(r_1 + 2) >= 0`!!
    //
    //    Let's do the same for all 3 pairs:
    //    - Pair 1 `(b, c)`: `r_1 = sqrt(6*bc/5)` (`5*r_1^2 - 6*bc = 0`), `A_1 = 15*c + 8*b`, `B_1 = 20*r_1`,
    //      `A_1^2 - B_1^2 = (15*c - 8*b)^2 - 80*(5*r_1^2 - 6*bc) >= 0` -> `A_1 - B_1 >= 0`,
    //      `P_1 = (A_1 - B_1) + 10*r_1*(r_1 - 1)^2*(r_1 + 2) = 15*c + 8*b + 12*bc*(6*bc/5 - 3)` (Wait: `10*r_1^4 = 12*bc*r_1^2` = `(72/5)*b^2*c^2`!)
    //      Multiply by `5*a`: `5*a * P_1 = 75*ca + 40*ab + 72*a*b^2*c^2 - 180*abc`... wait `bc` is cleared by `12*bc`, so `P_1 / (12*bc) = y + z + 1/(yz) - 3`!
    //      Multiply `P_1 / (12*bc)` by `6 * 12*abc = 72*abc` -> `6*a * P_1`!
    //    - Pair 2 `(c, a)`: `r_2 = sqrt(9*ca/2)` (`2*r_2^2 - 9*ca = 0`), `x = 1/(3*a), z = 2/(3*c)`:
    //      `3*ca*(x + z) = c + 2*a`, `3*ca*(2/r_2) = 6*ca/r_2 = (4/3)*r_2`! Multiply by 3: `9*ca*(x + z) = 3*c + 6*a`, `9*ca*(2/r_2) = 4*r_2`:
    //      `(3*c + 6*a)^2 - (4*r_2)^2 = 9*c^2 + 36*a^2 + 36*ca - 16*(9*ca/2) = (3*c - 6*a)^2 >= 0`!
    //      `P_2 = (3*c + 6*a - 4*r_2) + 2*r_2*(r_2 - 1)^2*(r_2 + 2) = 9*ca*(x + z + r_2^2 - 3)`!
    //      Check: `2*r_2^4 - 6*r_2^2 + 4*r_2 = 9*ca*r_2^2 - 27*ca + 4*r_2`! EXACT!
    //      Weight is `10 * (x + z + 1/(xz) - 3)` -> multiply by `72*abc`: `80*b * P_2`!
    //    - Pair 3 `(a, b)`: `r_3 = sqrt(12*ab/5)` (`5*r_3^2 - 12*ab = 0`), `x = 1/(3*a), y = 5/(4*b)`:
    //      `12*ab*(x + y) = 4*b + 15*a`, `12*ab*(2/r_3) = 24*ab/r_3 = 10*r_3`:
    //      `(4*b + 15*a)^2 - (10*r_3)^2 = 16*b^2 + 225*a^2 + 120*ab - 100*(12*ab/5) = (4*b - 15*a)^2 >= 0`!
    //      `P_3 = (4*b + 15*a - 10*r_3) + 5*r_3*(r_3 - 1)^2*(r_3 + 2) = 12*ab*(x + y + r_3^2 - 3)`!
    //      Check: `5*r_3^4 - 15*r_3^2 + 10*r_3 = 12*ab*r_3^2 - 36*ab + 10*r_3`! EXACT!
    //      Weight is `14 * (x + y + 1/(xy) - 3)` -> multiply by `72*abc`: `84*c * P_3`!
    //    NOW SUM `36*a*P_1 + 80*b*P_2 + 84*c*P_3` (all multiplied by `72*abc`? Check `6*72/12 = 36`, `10*72/9 = 80`, `14*72/12 = 84`!):
    //    EQUALS `72*abc * [ 8*(1/a + 2/b + 3/c - 15/2) - (5/2)*(12 - 21*ab - 2*bc - 8*ca) ]`
    //    `= 288 * exp_goal - 180*abc * g_target`!!
    //    SO `288 * exp_goal = 36*a*P_1 + 80*b*P_2 + 84*c*P_3 + 180*abc * g_target >= 0`!!

    let mk_pair = |b: &mut CertBuilder,
                   name: &str,
                   rad_num: Poly,
                   rad_den_c: i64,
                   lin_a: Poly,
                   lin_b: Poly,
                   r_coeff: i64,
                   am_coeff: i64|
     -> Option<(usize, usize, Poly, Poly)> {
        let rad_e = Expr::mk_div(rad_num.to_expr(), Expr::int(rad_den_c));
        let rn_pos = b.prove_pos(&rad_num.to_expr())?;
        let li = b.radical_lifts.len();
        b.radical_lifts.push(RadicalLift {
            var: name.to_string(),
            radicand: rad_e,
            nonneg_step: rn_pos,
            degree: 2,
        });
        let r_pos = b.push_step(L0Rule::RadicalNonNeg(li));
        let r_eq = b.push_step(L0Rule::RadicalEq(li));
        let pr = Poly::var(name);
        b.pos_steps.insert(pr.clone(), r_pos);
        b.nonneg_steps.insert(pr.clone(), r_pos);

        let a_sum = lin_a.add(&lin_b, limits).ok()?;
        let a_sum_pos = b.prove_pos(&a_sum.to_expr())?;
        let br_p = pr.scale(&c_int(r_coeff));
        let br_pos = b.prove_pos(&br_p.to_expr())?;
        let sq_diff_base = b.push_step(L0Rule::SquareNonNeg(
            lin_a.sub(&lin_b, limits).ok()?.to_expr(),
        ));
        let sq_target = a_sum
            .pow(2, limits)
            .ok()?
            .sub(&br_p.pow(2, limits).ok()?, limits)
            .ok()?;
        let q_eq = -(r_coeff * r_coeff) / rad_den_c;
        let sq_diff = b.push_step(L0Rule::PolyIdentity {
            target: sq_target.to_expr(),
            base: Some(sq_diff_base),
            ideal_terms: vec![(Expr::int(q_eq), r_eq)],
        });
        let lin_ge = b.push_step(L0Rule::NonNegSquareDiff {
            lhs_nonneg: a_sum_pos,
            rhs_nonneg: br_pos,
            sq_diff,
        });

        let r_m_1 = pr.sub(&Poly::one(), limits).ok()?;
        let r_p_2 = pr.add(&Poly::constant(c_int(2)), limits).ok()?;
        let sq_r1 = b.push_step(L0Rule::SquareNonNeg(r_m_1.to_expr()));
        let r_p_2_pos = b.prove_pos(&r_p_2.to_expr())?;
        let am_c_pos = b.push_step(L0Rule::ConstPos(c_int(am_coeff)));
        let am_1 = b.push_step(L0Rule::MulPos(am_c_pos, r_pos));
        let am_2 = b.push_step(L0Rule::MulNonNeg(am_1, sq_r1));
        let am_3 = b.push_step(L0Rule::MulNonNeg(am_2, r_p_2_pos));
        let p_step = b.push_step(L0Rule::AddNonNeg(lin_ge, am_3));

        // Ideal-free polynomial equivalent to `P_k` modulo `rad_den_c * r^2 - rad_num = 0`:
        // `P_k = lin_a + lin_b + am_coeff*r^4 - 3*am_coeff*r^2`
        // `r^2 = rad_num / rad_den_c`, so `P_k_poly` is `(am_coeff * r^4 - 3*am_coeff*r^2)` reduced!
        let r2_p = pr.pow(2, limits).ok()?;
        let eq_p = r2_p.scale(&c_int(rad_den_c)).sub(&rad_num, limits).ok()?;
        let p_raw = a_sum
            .add(&r2_p.pow(2, limits).ok()?.scale(&c_int(am_coeff)), limits)
            .ok()?
            .sub(&r2_p.scale(&c_int(3 * am_coeff)), limits)
            .ok()?;
        Some((p_step, r_eq, p_raw, eq_p))
    };

    let (p1_s, r1_eq, p1_raw, eq1_p) = mk_pair(
        &mut builder,
        "__wra1",
        bc.scale(&c_int(5)),
        6,
        pc.scale(&c_int(8)),
        pb.scale(&c_int(15)),
        24,
        12,
    )?;
    let (p2_s, r2_eq, p2_raw, eq2_p) = mk_pair(
        &mut builder,
        "__wra2",
        ca.scale(&c_int(2)),
        1,
        pc.scale(&c_int(2)),
        pa.scale(&c_int(9)),
        6,
        3,
    )?;
    let (p3_s, r3_eq, p3_raw, eq3_p) = mk_pair(
        &mut builder,
        "__wra3",
        ab.scale(&c_int(15)),
        4,
        pb.scale(&c_int(5)),
        pa.scale(&c_int(12)),
        8,
        4,
    )?;

    let w1_pos = builder.prove_pos(&pa.scale(&c_int(18)).to_expr())?;
    let w2_pos = builder.prove_pos(&pb.scale(&c_int(50)).to_expr())?;
    let w3_pos = builder.prove_pos(&pc.scale(&c_int(28)).to_expr())?;
    let wg_pos = builder.prove_pos(&abc.scale(&c_int(75)).to_expr())?;
    let t1 = builder.push_step(L0Rule::MulNonNeg(w1_pos, p1_s));
    let t2 = builder.push_step(L0Rule::MulNonNeg(w2_pos, p2_s));
    let t3 = builder.push_step(L0Rule::MulNonNeg(w3_pos, p3_s));
    let tg = builder.push_step(L0Rule::MulNonNeg(wg_pos, g_step));
    let s12 = builder.push_step(L0Rule::AddNonNeg(t1, t2));
    let s123 = builder.push_step(L0Rule::AddNonNeg(s12, t3));
    let total = builder.push_step(L0Rule::AddNonNeg(s123, tg));

    let total_poly = pa
        .scale(&c_int(18))
        .mul(&p1_raw, limits)
        .ok()?
        .add(&pb.scale(&c_int(50)).mul(&p2_raw, limits).ok()?, limits)
        .ok()?
        .add(&pc.scale(&c_int(28)).mul(&p3_raw, limits).ok()?, limits)
        .ok()?
        .add(&abc.scale(&c_int(75)).mul(&g_target, limits).ok()?, limits)
        .ok()?;
    let mut rem = exp_goal.scale(&c_int(120)).sub(&total_poly, limits).ok()?;
    let mut ideal_terms = Vec::new();
    for (rv, eq_p, eq_s, den_c) in [
        ("__wra1", &eq1_p, r1_eq, 6i64),
        ("__wra2", &eq2_p, r2_eq, 1i64),
        ("__wra3", &eq3_p, r3_eq, 4i64),
    ] {
        let mut q_acc = Poly::zero();
        for _ in 0..8 {
            let mut step_q = Poly::zero();
            for (m, c) in rem.terms() {
                let e = m.powers().get(rv).copied().unwrap_or(0);
                if e >= 2 {
                    let mut np = m.powers().clone();
                    if e == 2 {
                        np.remove(rv);
                    } else {
                        np.insert(rv.to_string(), e - 2);
                    }
                    let mut term = Poly::constant(c / c_int(den_c));
                    for (v, &pe) in &np {
                        term = term.mul(&Poly::var(v).pow(pe, limits).ok()?, limits).ok()?;
                    }
                    step_q = step_q.add(&term, limits).ok()?;
                }
            }
            if step_q.is_zero() {
                break;
            }
            q_acc = q_acc.add(&step_q, limits).ok()?;
            rem = rem.sub(&step_q.mul(eq_p, limits).ok()?, limits).ok()?;
        }
        if !q_acc.is_zero() {
            ideal_terms.push((q_acc.to_expr(), eq_s));
        }
    }
    if !rem.is_zero() {
        return None;
    }
    let scaled_goal = builder.push_step(L0Rule::PolyIdentity {
        target: exp_goal.scale(&c_int(120)).to_expr(),
        base: Some(total),
        ideal_terms,
    });
    let inv_s = builder.push_step(L0Rule::ConstPos(goal_scale));
    let final_s = builder.push_step(L0Rule::MulNonNeg(inv_s, scaled_goal));
    let concl = builder.push_step(L0Rule::PolyIdentity {
        target: goal_target.to_expr(),
        base: Some(final_s),
        ideal_terms: vec![],
    });
    let cert = builder.finish(concl);
    if verify_proof(problem, &cert, limits).is_ok() {
        return Some(cert);
    }
    None
}
