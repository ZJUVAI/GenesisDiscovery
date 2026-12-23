//! Shared additive views. Preserve left-to-right order and partial terms.
use expr::Expr;
use num_traits::One;

fn visit<'a>(expr: &'a Expr, strip_unit: bool, emit: &mut impl FnMut(&'a Expr)) {
    let unit = |e: &Expr| {
        strip_unit
            && e.eval_rational(&Default::default())
                .is_ok_and(|q| q.is_one())
    };
    match expr {
        Expr::Add(a, b) => {
            visit(a, strip_unit, emit);
            visit(b, strip_unit, emit);
        }
        Expr::Mul(a, b) if unit(a) => visit(b, strip_unit, emit),
        Expr::Mul(a, b) if unit(b) => visit(a, strip_unit, emit),
        _ => emit(expr),
    }
}

pub(crate) fn flatten_add(e: &Expr, out: &mut Vec<Expr>) {
    visit(e, true, &mut |x| out.push(x.clone()));
}

pub(crate) fn summands<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    visit(e, false, &mut |x| out.push(x));
}

pub(crate) fn normalized_summands<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    visit(e, true, &mut |x| out.push(x));
}
