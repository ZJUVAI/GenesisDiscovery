//! Rebuild a PCF claim from archived coefficients. Certify equivalence and tail bounds independently.
#[path = "../v7/precision.rs"]
mod precision;
use num_bigint::BigInt as I;
use num_rational::BigRational as R;
use num_traits::{One, Zero};
use precision::Target;
use serde::Deserialize;
use std::{collections::BTreeMap, io::Write};
use verify::{Pcf, PcfGoal, PcfProofCert, UniPoly, verify_pcf_proof};

type Row = (String, Vec<i64>, Vec<i64>, [i64; 4]);
#[derive(Deserialize)]
struct Member {
    row: Row,
    offsets: [i64; 2],
}
#[derive(Deserialize)]
struct Class {
    row: Row,
    members: Vec<Member>,
    id: usize,
}
fn pcf(row: &Row) -> Pcf {
    let poly = |v: &[i64]| UniPoly::from_i64(&v.iter().copied().rev().collect::<Vec<_>>());
    let b = poly(&row.1);
    Pcf {
        b0: b.eval_i64(0),
        a1: None,
        b1: None,
        a: poly(&row.2),
        b,
    }
}

fn gauge(row: &Row, member: &Member) -> Result<(PcfGoal, PcfProofCert), String> {
    let [i, j] = member.offsets;
    let shift = j.checked_sub(i).ok_or("shift overflow")?;
    if !(-6..=6).contains(&shift) || row.0 != member.row.0 {
        return Err("invalid shift or constant".into());
    }
    let r = pcf(row);
    let s = pcf(&member.row);
    let [a, b, c, d] = row.3.map(I::from);
    let [e, f, g, h] = member.row.3.map(I::from);
    let [alpha, beta, gamma, delta] = [
        &a * &h - &b * &g,
        &b * &e - &a * &f,
        &c * &h - &d * &g,
        &d * &e - &c * &f,
    ]
    .map(R::from_integer);
    let x = r.b.clone();
    let y = s.b.shift(shift).map_err(|e| e.to_string())?;
    let start = 12usize;
    let prefix = |p: &Pcf, n: i64| {
        let (mut u, mut v, mut w, mut z) = (R::one(), p.b0.clone(), R::zero(), R::one());
        for k in 1..=n {
            let (an, bn) = (p.a.eval_i64(k), p.b.eval_i64(k));
            (u, v, w, z) = (v.clone(), u * &an + v * &bn, z.clone(), w * &an + z * &bn);
        }
        (u, w)
    };
    let (u, w) = prefix(&r, 11);
    let (v, z) = prefix(&s, 11 + shift);
    let scale = if !u.is_zero() {
        (u, &alpha * &v + &beta * &z)
    } else {
        (w, &gamma * &v + &delta * &z)
    };
    if scale.1.is_zero() {
        return Err("zero scale".into());
    }
    let cert = PcfProofCert::MatrixGauge {
        boundary_scale: scale.0 * x.eval_i64(11) / scale.1,
        lambda1: y.shift(-1).map_err(|e| e.to_string())?,
        lambda2: x.clone(),
        u: [[x, UniPoly::zero()], [UniPoly::zero(), y]],
        start_n: start,
        shift,
    };
    let goal = PcfGoal::MobiusEquiv {
        pcf1: r,
        pcf2: s,
        alpha,
        beta,
        gamma,
        delta,
    };
    verify_pcf_proof(&goal, &cert).map_err(|e| e.to_string())?;
    Ok((goal, cert))
}
fn eval(v: &[i64], n: i128) -> i128 {
    v.iter().fold(0, |a, &b| a * n + i128::from(b))
}
fn check(row: &Row, t: &Target) -> Vec<(usize, bool, bool)> {
    let (mut p, mut q, mut u, mut v) = (I::from(eval(&row.1, 0)), I::one(), I::one(), I::zero());
    let mut out = Vec::new();
    for i in 1..=4096 {
        let (a, b) = (eval(&row.1, i), eval(&row.2, i));
        (u, p) = (p.clone(), &p * a + u * b);
        (v, q) = (q.clone(), &q * a + v * b);
        if [
            31, 32, 63, 64, 127, 128, 255, 256, 511, 512, 1023, 1024, 2047, 2048, 3071, 3072, 4095,
            4096,
        ]
        .contains(&i)
        {
            out.push((
                i as usize,
                t.matches(row.3, &p, &q, 100),
                t.matches(row.3, &p, &q, 500),
            ));
        }
    }
    out
}
fn tail(row: &Row, t: &Target) -> Option<serde_json::Value> {
    use verify::pcf::tail::{TailBound, enclose};
    let p = pcf(row);
    let leading = row.1[0];
    for numerator in [6, 7, 5, 8, 4, 9] {
        let mut lower = vec![R::zero(); row.1.len()];
        lower[row.1.len() - 1] = R::new((numerator * leading.abs()).into(), 10.into());
        let cert = TailBound {
            lower: UniPoly::from_coeffs(lower),
            sign: leading.signum() as i8,
            start: 128,
            depth: 2048,
            rho: R::new(99.into(), 100.into()),
        };
        if let Some(interval) = enclose(&p, &cert) {
            let ok = [interval.lo(), interval.hi()]
                .iter()
                .all(|r| t.matches(row.3, r.numer(), r.denom(), 500));
            return Some(
                serde_json::json!({"certificate":cert,"interval":[interval.lo(),interval.hi()],"matches500":ok}),
            );
        }
    }
    None
}
type Link = (usize, usize, Row, Row, [Vec<i64>; 4], Vec<i64>);
fn links(path: &str) -> Result<(), Box<dyn std::error::Error>> {
    for line in std::fs::read_to_string(path)?.lines() {
        let (i, j, x, y, coeff, factor): Link = serde_json::from_str(line)?;
        if x.1.is_empty()
            || y.1.is_empty()
            || factor.len() > 4
            || x.0 != y.0
            || coeff.iter().any(|v| v.len() > 16)
        {
            return Err("invalid link".into());
        }
        let [a, b, c, d] = x.3.map(I::from);
        let [e, f, g, h] = y.3.map(I::from);
        let [alpha, beta, gamma, delta] = [
            &a * &h - &b * &g,
            &b * &e - &a * &f,
            &c * &h - &d * &g,
            &d * &e - &c * &f,
        ]
        .map(R::from_integer);
        let [u, v, w, z] = coeff.map(|v| UniPoly::from_i64(&v));
        if gamma.is_zero() && alpha.is_zero() {
            return Err("singular link".into());
        }
        let scale = if gamma.is_zero() {
            (u.eval_i64(0) + w.eval_i64(0) * R::from_integer(x.1[x.1.len() - 1].into())) / &alpha
        } else {
            w.eval_i64(0) / &gamma
        };
        let f = UniPoly::from_i64(&factor);
        if f.eval_i64(0).is_zero() {
            return Err("zero initial factor".into());
        }
        let scale = scale * f.eval_i64(11) / f.eval_i64(0);
        let goal = PcfGoal::MobiusEquiv {
            pcf1: pcf(&x),
            pcf2: pcf(&y),
            alpha,
            beta,
            gamma,
            delta,
        };
        let cert = PcfProofCert::MatrixGauge {
            u: [[u, v], [w, z]],
            start_n: 12,
            shift: 0,
            lambda1: f.shift(-1)?,
            lambda2: f,
            boundary_scale: scale,
        };
        verify_pcf_proof(&goal, &cert)?;
        println!("{}", serde_json::json!([i, j, goal, cert]));
    }
    Ok(())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args().nth(1).ok_or("expected classes.json")?;
    if path == "links" {
        return links(&std::env::args().nth(2).ok_or("expected links")?);
    }
    let rows: Vec<Class> =
        serde_json::from_reader(std::io::BufReader::new(std::fs::File::open(path)?))?;
    let mut targets = BTreeMap::new();
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for cls in rows {
        for r in std::iter::once(&cls.row).chain(cls.members.iter().map(|m| &m.row)) {
            if r.1.is_empty()
                || r.1.len() > 4
                || r.2.is_empty()
                || r.2.len() > 7
                || r.1
                    .iter()
                    .chain(&r.2)
                    .chain(&r.3)
                    .any(|x| x.unsigned_abs() > 1_000_000)
                || !matches!(
                    r.0.as_str(),
                    "e" | "pi" | "ln2" | "zeta2" | "zeta3" | "catalan"
                )
            {
                return Err("unsupported record".into());
            }
        }
        let t = targets
            .entry(cls.row.0.clone())
            .or_insert_with(|| Target::new(&cls.row.0, 600));
        let depths = check(&cls.row, t);
        let ok = depths.iter().rev().take(6).all(|d| d.2);
        let certs: Vec<_> = cls
            .members
            .iter()
            .map(|m| gauge(&cls.row, m))
            .collect::<Result<_, _>>()?;
        serde_json::to_writer(
            &mut out,
            &serde_json::json!({"id":cls.id,"row":cls.row,"depths":depths,"stable500":ok,"tail":tail(&cls.row,t),"equivalences":certs}),
        )?;
        writeln!(out)?;
    }
    out.flush()?;
    Ok(())
}
#[test]
fn rejects_changed_target() {
    let a = ("pi".into(), vec![2, 1], vec![1, 0, 0], [0, 4, 1, 0]);
    let mut b = Member {
        row: ("pi".into(), vec![4, 2], vec![4, 0, 0], [0, 8, 1, 0]),
        offsets: [24, 24],
    };
    assert!(gauge(&a, &b).is_ok());
    b.row.3[1] += 1;
    assert!(gauge(&a, &b).is_err());
}

#[test]
fn reduction_paths_agree() {
    use std::time::Instant;
    for row in [
        ("e".into(), vec![1, 3], vec![-1, 0], [1, 0, 0, 1]),
        ("pi".into(), vec![2, 1], vec![1, 0, 0], [0, 4, 1, 0]),
        (
            "zeta3".into(),
            vec![34, 51, 27, 5],
            vec![-1, 0, 0, 0, 0, 0, 0],
            [0, 6, 1, 0],
        ),
    ] {
        let fraction = pcf(&row);
        for depth in [32, 64, 128, 256] {
            let start = Instant::now();
            let (mut p, mut q) = (I::from(eval(&row.1, depth)), I::one());
            for n in (1..=depth).rev() {
                (p, q) = (&p * eval(&row.1, n - 1) + q * eval(&row.2, n), p)
            }
            let delayed = R::new(p, q);
            let first = start.elapsed();
            let start = Instant::now();
            let mut reduced = fraction.eval_b(depth as usize);
            for n in (1..=depth as usize).rev() {
                reduced = fraction.eval_b(n - 1) + fraction.eval_a(n) / reduced;
            }
            let second = start.elapsed();
            assert_eq!(delayed, reduced);
            eprintln!(
                "{} {depth} delayed_ns={} each_ns={}",
                row.0,
                first.as_nanos(),
                second.as_nanos()
            );
        }
    }
}
