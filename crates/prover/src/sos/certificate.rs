use super::*;

/// Emit L0 DAG steps for a solved weighted SOS decomposition, returning the step ID for `boosted >= 0` (or `> 0`).
pub(crate) fn emit_sos_steps(
    cert_steps: &mut Vec<L0Rule>,
    boosted: &Poly,
    sos_blocks: SosBlocks,
    eq_mults: Vec<(Poly, usize)>,
    strict_steps: &BTreeSet<usize>,
) -> usize {
    let mut acc_step: Option<usize> = None;
    for (w_step, terms) in sos_blocks {
        let mut block_acc: Option<usize> = None;
        let mut block_is_strict = false;
        for (d_coeff, l_poly) in terms {
            let term_id = if let Some(c) = l_poly.as_constant()
                && !c.is_zero()
            {
                let c_id = cert_steps.len();
                cert_steps.push(L0Rule::ConstPos(&d_coeff * &c * &c));
                block_is_strict = true;
                c_id
            } else {
                let sq_id = cert_steps.len();
                cert_steps.push(L0Rule::SquareNonNeg(l_poly.to_expr()));
                if d_coeff.is_one() {
                    sq_id
                } else {
                    let c_id = cert_steps.len();
                    cert_steps.push(L0Rule::ConstPos(d_coeff));
                    let m_id = cert_steps.len();
                    cert_steps.push(L0Rule::MulNonNeg(c_id, sq_id));
                    m_id
                }
            };
            block_acc = Some(match block_acc {
                None => term_id,
                Some(prev) => {
                    let s_id = cert_steps.len();
                    cert_steps.push(L0Rule::AddNonNeg(prev, term_id));
                    s_id
                }
            });
        }
        if let Some(b_id) = block_acc {
            let weighted_id = match w_step {
                None => b_id,
                Some(ws) => {
                    let m_id = cert_steps.len();
                    if block_is_strict && strict_steps.contains(&ws) {
                        cert_steps.push(L0Rule::MulPos(ws, b_id));
                    } else {
                        cert_steps.push(L0Rule::MulNonNeg(ws, b_id));
                    }
                    m_id
                }
            };
            acc_step = Some(match acc_step {
                None => weighted_id,
                Some(prev) => {
                    let s_id = cert_steps.len();
                    cert_steps.push(L0Rule::AddNonNeg(prev, weighted_id));
                    s_id
                }
            });
        }
    }

    let base_id = match acc_step {
        Some(id) => id,
        None => {
            let id = cert_steps.len();
            cert_steps.push(L0Rule::SquareNonNeg(Expr::int(0)));
            id
        }
    };

    let ideal_terms: Vec<(Expr, usize)> = eq_mults
        .into_iter()
        .map(|(h, eq_s)| (h.to_expr(), eq_s))
        .collect();
    let boosted_id = cert_steps.len();
    cert_steps.push(L0Rule::PolyIdentity {
        target: boosted.to_expr(),
        base: Some(base_id),
        ideal_terms,
    });
    boosted_id
}
