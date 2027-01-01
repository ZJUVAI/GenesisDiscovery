//! Anonymous two-direction queries with a degree bound and one known value.
use discover::generalize::ratio_fit::interpolate::{Recovery, Table};
use discover::generalize::ratio_fit::{Design, twin};
use num_rational::BigRational as Q;
use std::io::{self, BufRead, Write};

fn main() -> discover::Result<()> {
    let mut input = io::stdin().lock().lines();
    let init = input.next().ok_or("setup")??;
    let mut out = io::stdout().lock();
    if std::env::args().nth(1).as_deref() == Some("counts") {
        let (indices, laws): (Vec<usize>, Vec<verify::relative::log_series::Ode>) =
            serde_json::from_str(&init)?;
        let reports: Vec<_> = laws
            .into_iter()
            .map(|v| discover::generalize::ratio_fit::composition::count(v, &indices))
            .collect();
        writeln!(out, "{}", serde_json::to_string(&reports)?)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("composition") {
        let inputs: Vec<Vec<Q>> = serde_json::from_str(&init)?;
        let reports: Vec<_> = inputs
            .iter()
            .map(|v| discover::generalize::ratio_fit::composition::search(v, 64))
            .collect();
        writeln!(out, "{}", serde_json::to_string(&reports)?)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("matching") {
        use discover::generalize::ratio_fit::matching::compare;
        let goals: Vec<[u8; 2]> = serde_json::from_str(&init)?;
        let reports: Vec<_> = goals.into_iter().map(|g| (g, compare(g))).collect();
        writeln!(out, "{}", serde_json::to_string(&reports)?)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("lift") {
        use discover::generalize::ratio_fit::simplex::{infer, lift};
        let input: Vec<([u8; 2], verify::relative::simplex::Partition)> =
            serde_json::from_str(&init)?;
        let rule = infer().ok_or("ambiguous fit")?;
        let results: Vec<_> = input
            .into_iter()
            .map(|(g, w)| (g, lift(g, &w, &rule)))
            .collect();
        writeln!(out, "{}", serde_json::to_string(&results)?)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("partition") {
        use discover::generalize::ratio_fit::simplex::{infer, partition};
        let goals: Vec<[u8; 2]> = serde_json::from_str(&init)?;
        let rule = infer().ok_or("ambiguous fit")?;
        let results: Vec<_> = goals
            .into_iter()
            .map(|g| (g, partition(g, &rule)))
            .collect();
        writeln!(out, "{}", serde_json::to_string(&results)?)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("simplex") {
        use discover::generalize::ratio_fit::simplex::{infer, predict};
        let goals: Vec<[u8; 2]> = serde_json::from_str(&init)?;
        let rule = infer().ok_or("ambiguous fit")?;
        let results: Vec<_> = goals.into_iter().map(|g| (g, predict(g, &rule))).collect();
        writeln!(out, "{}", serde_json::to_string(&(rule, results))?)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("grid") {
        use discover::generalize::ratio_fit::grid::{discover, fit};
        let degrees: Vec<u8> = serde_json::from_str(&init)?;
        let samples = degrees
            .into_iter()
            .map(|d| Some((d, discover(d)?)))
            .collect::<Option<Vec<_>>>()
            .ok_or("grid failed")?;
        let law = fit(samples.get(..3).ok_or("need three degrees")?).ok_or("missing fit")?;
        writeln!(out, "{}", serde_json::to_string(&(samples, law))?)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("twin") {
        let seeds: Vec<(Vec<Q>, Q)> = serde_json::from_str(&init)?;
        let proofs: Vec<_> = seeds.into_iter().map(|(p, c)| twin(&p, c)).collect();
        writeln!(out, "{}", serde_json::to_string(&proofs)?)?;
        return Ok(());
    }
    let mode = std::env::args().nth(1).ok_or("mode")?;
    let (init, grids): (
        Vec<(u8, Q)>,
        std::collections::BTreeMap<u8, verify::relative::grid::Basis>,
    ) = match mode.as_str() {
        "compact" | "tree" | "direct" => serde_json::from_str(&init)?,
        "recover" | "restart" | "once" => (serde_json::from_str(&init)?, Default::default()),
        _ => return Err("mode".into()),
    };
    if !(1..=64).contains(&init.len()) {
        return Err("invalid batch".into());
    }
    let mut plans = std::collections::BTreeMap::new();
    for (degree, w) in grids {
        let points = if matches!(mode.as_str(), "tree" | "direct") {
            discover::generalize::ratio_fit::grid::connected(degree, &w).ok_or("missing tree")?
        } else {
            w.check(&degree).ok_or("invalid grid")?;
            w.points
        };
        plans.insert(degree, points);
    }
    let mut scans = Vec::new();
    for &(d, _) in &init {
        if !(1..=5).contains(&d) {
            return Err("degree".into());
        }
        let points = if matches!(mode.as_str(), "compact" | "tree" | "direct") {
            plans.get(&d).ok_or("missing grid")?.clone()
        } else {
            let mut all = vec![];
            for s in [1, 0] {
                for t in 2..=4 * d {
                    for x in 1..=2 * d {
                        if t > x && t - x <= 2 * d {
                            all.push([x, t - x, s]);
                        }
                    }
                }
            }
            all
        };
        scans.push(points.into_iter());
    }
    enum Job<'a> {
        Linear(Design),
        Direct(Recovery<'a>),
    }
    let mut tables = std::collections::BTreeMap::new();
    if mode == "direct" {
        for &d in plans.keys() {
            tables.insert(d, Table::new(d).ok_or("bad degree")?);
        }
    }
    let mut jobs = init
        .into_iter()
        .map(|(d, q)| {
            if mode == "direct" {
                Some(Job::Direct(Recovery::new(d, q, tables.get(&d)?)?))
            } else {
                Some(Job::Linear(Design::new(d, q)?))
            }
        })
        .collect::<Option<Vec<_>>>()
        .ok_or("invalid batch")?;
    for _ in 0..=20 {
        let points: Vec<_> = jobs
            .iter_mut()
            .zip(&mut scans)
            .map(|(job, scan)| match job {
                Job::Direct(d) => d.choose(scan),
                Job::Linear(d) => match mode.as_str() {
                    "recover" => d.choose(false),
                    "restart" => d.choose_in(scan.as_slice().iter().copied()),
                    _ => d.choose_in(scan),
                },
            })
            .collect();
        if points.iter().all(Option::is_none) {
            let answers: Vec<_> = jobs
                .iter()
                .map(|job| match job {
                    Job::Linear(d) => d.answer(),
                    Job::Direct(d) => d.answer(),
                })
                .collect();
            writeln!(out, "{}", serde_json::to_string(&answers)?)?;
            return Ok(());
        }
        writeln!(out, "{}", serde_json::to_string(&points)?)?;
        out.flush()?;
        let values: Vec<Option<[Q; 2]>> = serde_json::from_str(&input.next().ok_or("response")??)?;
        if values.len() != jobs.len() {
            return Err("length".into());
        }
        for ((d, p), v) in jobs.iter_mut().zip(points).zip(values) {
            match (p, v) {
                (Some(p), Some(v)) => match d {
                    Job::Linear(t) => t.update(p, v),
                    Job::Direct(t) => t.update(p, v),
                }
                .ok_or("dependent equation")?,
                (None, None) => {}
                _ => return Err("missing value".into()),
            }
        }
    }
    Err("too many queries".into())
}
