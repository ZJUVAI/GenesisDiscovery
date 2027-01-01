pub type Term = (Vec<u32>, i64, i64);

pub fn parts(rest: u32, limit: u32, v: &mut Vec<u32>, out: &mut Vec<Vec<u32>>) {
    if rest == 0 {
        out.push(v.clone());
        return;
    }
    for k in 1..=rest.min(limit) {
        v.push(k);
        parts(rest - k, k, v, out);
        v.pop();
    }
}
