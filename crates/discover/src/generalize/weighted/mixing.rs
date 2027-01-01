//! Identify a fixed integer combination of two hidden coordinates.
//! A determinant-one basis change preserves the signed minors.
use super::Pencil;
use num_integer::Integer;
use verify::recurrence::Matrix;

pub type Basis = [[i64; 2]; 2];

fn transform(m: &Matrix, t: Basis) -> Matrix {
    let [[a, b], [c, d]] = t;
    let inv = [[d, -b], [-c, a]];
    let mut out = m.clone();
    for k in 0..2 {
        for j in 0..2 {
            out[0][j + 1][k] = m[0][1][k] * inv[0][j] + m[0][2][k] * inv[1][j];
            for i in 0..2 {
                let mut value = 0;
                for (r, row) in inv.iter().enumerate() {
                    for h in 0..2 {
                        value += t[i][h] * m[h + 1][r + 1][k] * row[j];
                    }
                }
                out[i + 1][j + 1][k] = value;
            }
        }
    }
    out
}

pub(super) fn reduce(p: &Pencil) -> Option<(Basis, Pencil)> {
    if !p.valid() || p.constant.len() != 3 {
        return None;
    }
    let mut direction = None;
    for m in [&p.constant, &p.linear] {
        if m[1][0] != [0, 0] || m[2][0] != [0, 0] {
            return None;
        }
        for k in 0..2 {
            let (x, y) = (m[0][1][k], m[0][2][k]);
            if x == 0 && y == 0 {
                continue;
            }
            let g = x.gcd(&y);
            let [a, b] = *direction.get_or_insert([x / g, y / g]);
            if a * y != b * x {
                return None;
            }
        }
    }
    let [a, b] = direction?;
    if a == 0 || b == 0 {
        return None;
    }
    let bez = a.extended_gcd(&b);
    if bez.gcd != 1 || bez.x.unsigned_abs() > 10000 || bez.y.unsigned_abs() > 10000 {
        return None;
    }
    // The three factors in each product are bounded by 10,000.
    let t = [[a, b], [-bez.y, bez.x]];
    let q = Pencil {
        constant: transform(&p.constant, t),
        linear: transform(&p.linear, t),
    };
    q.valid().then_some((t, q))
}
