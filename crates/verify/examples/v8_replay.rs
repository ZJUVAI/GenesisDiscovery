//! Offline replay. Supply the expected statements independently of the witnesses.
#[path = "v8_replay/optima.rs"]
mod optima;
#[path = "v8_replay/pattern.rs"]
mod pattern;
#[path = "v8_replay/shortest.rs"]
mod shortest;
#[path = "v8_replay/source.rs"]
mod source;
use num_rational::BigRational as Q;
use serde::de::DeserializeOwned;
use source::Row;
use std::{collections::BTreeMap, fs::read};
use verify::series::{
    BinomialProof, Family, IntegralSquare, LadderProof, Moment, Reuse, Transport,
};

type Catalog = BTreeMap<String, serde_json::Value>;

fn batch<G: DeserializeOwned, W: DeserializeOwned>(
    input: &str,
    cert: &str,
    catalog: Option<&Catalog>,
    check: fn(&W, &G) -> Option<()>,
    bind: fn(&Row, &G) -> Option<()>,
) -> Result<(), Box<dyn std::error::Error>> {
    let raw = read(input)?;
    let goals: BTreeMap<String, G> = serde_json::from_slice(&raw)?;
    let proof_bytes = read(cert)?;
    let proofs: BTreeMap<String, Option<W>> = serde_json::from_slice(&proof_bytes)?;
    if !goals.keys().eq(proofs.keys()) {
        return Err("goal mismatch".into());
    }
    let mut accepted = vec![];
    for (key, witness) in proofs {
        let Some(w) = witness else {
            continue;
        };
        let goal = &goals[&key];
        check(&w, goal).ok_or("invalid proof")?;
        if let Some(rows) = catalog {
            let row = rows.get(&key).ok_or("invalid catalog binding")?;
            if !matches!(row.as_array().map(Vec::len), Some(12 | 14)) {
                return Err("invalid catalog binding".into());
            }
            let raw: Row =
                serde_json::from_value(row.clone()).map_err(|_| "invalid catalog binding")?;
            bind(&raw, goal).ok_or("invalid catalog binding")?;
        }
        accepted.push(key);
    }
    // Record paired inputs only after replay and any requested source binding.
    if let Some(dir) = std::env::var_os("GENESIS_REPLAY_PAIRS")
        && !accepted.is_empty()
    {
        let mode = std::env::args().nth(1).ok_or("missing mode")?;
        let mut values: Catalog = serde_json::from_slice(&raw)?;
        let mut witnesses: Catalog = serde_json::from_slice(&proof_bytes)?;
        values.retain(|k, _| accepted.binary_search(k).is_ok());
        witnesses.retain(|k, _| accepted.binary_search(k).is_ok());
        let path = std::path::PathBuf::from(dir).join(format!("{}.json", std::process::id()));
        let file = std::fs::File::create_new(path)?;
        let mut writer = std::io::BufWriter::new(file);
        serde_json::to_writer(&mut writer, &(mode, catalog.is_some(), values, witnesses))?;
        std::io::Write::flush(&mut writer)?;
    }
    // Optional evidence inventory. Emit only after the entire batch passed.
    // Certification never uses this record as an input.
    if let Some(dir) = std::env::var_os("GENESIS_REPLAY_INVENTORY")
        && !accepted.is_empty()
    {
        let mode = std::env::args().nth(1).ok_or("missing mode")?;
        let mut values: Catalog = serde_json::from_slice(&raw)?;
        values.retain(|k, _| accepted.binary_search(k).is_ok());
        let path = std::path::PathBuf::from(dir).join(format!("{}.json", std::process::id()));
        let file = std::fs::File::create_new(path)?;
        let mut writer = std::io::BufWriter::new(file);
        serde_json::to_writer(
            &mut writer,
            &(
                mode,
                std::any::type_name::<G>(),
                std::any::type_name::<W>(),
                catalog.is_some(),
                values,
            ),
        )?;
        std::io::Write::flush(&mut writer)?;
    }
    println!("{}", serde_json::to_string(&accepted)?);
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = std::env::args().collect::<Vec<_>>();
    let catalog = if let Some(path) = args.get(4) {
        let mut map = BTreeMap::new();
        for line in std::fs::read_to_string(path)?.lines() {
            let entry: serde_json::Value = serde_json::from_str(line)?;
            let id = entry["id"].as_u64().ok_or("missing id")?.to_string();
            if map.insert(id, entry["row"].clone()).is_some() {
                return Err("duplicate id".into());
            }
        }
        Some(map)
    } else {
        None
    };
    let [_, mode, input, cert, ..] = args.as_slice() else {
        return Err("use family points law or search goals witnesses".into());
    };
    match mode.as_str() {
        "sample_exclusion" => batch(input, cert, catalog.as_ref(), pattern::exclusion, |_, _| {
            None
        })?,
        "sample_family" => batch(input, cert, catalog.as_ref(), pattern::check, |_, _| None)?,
        "weighted_dense" => batch(
            input,
            cert,
            catalog.as_ref(),
            shortest::Shortest::check::<false>,
            |_, _| None,
        )?,
        "catalog_match" => batch::<source::DecimalGoal, verify::series_product::Tail>(
            input,
            cert,
            Some(catalog.as_ref().ok_or("missing source")?),
            |w, (goal, cell)| {
                if &w.lower != cell {
                    return None;
                }
                w.check(goal)
            },
            Row::target_cell,
        )?,
        "catalog_tail" => batch(
            input,
            cert,
            Some(catalog.as_ref().ok_or("missing source")?),
            verify::series_product::Tail::check,
            Row::tail_goal,
        )?,
        "catalog_ratio" => batch::<source::RatioGoal, verify::series_product::Decomposition>(
            input,
            cert,
            Some(catalog.as_ref().ok_or("missing source")?),
            |w, g| w.check(&g.0),
            Row::ratio_goal,
        )?,
        "odd_cover" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::series_product::odd::Cover::check,
            |_, _| None,
        )?,
        "log_counts" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::relative::log_series::Counts::check,
            |_, _| None,
        )?,
        "log_series" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::relative::log_series::Ode::check,
            |_, _| None,
        )?,
        "probe_dual" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::relative::simplex::Dual::check,
            |_, _| None,
        )?,
        "probe_partition" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::relative::simplex::Partition::check,
            |_, _| None,
        )?,
        "simplex" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::relative::simplex::Basis::check,
            |_, _| None,
        )?,
        "relative_grid" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::relative::grid::Basis::check,
            |_, _| None,
        )?,
        "relative" => batch(
            input,
            cert,
            catalog.as_ref(),
            |w: &Vec<Q>, g| verify::relative::unique(w, g),
            |_, _| None,
        )?,
        "twin" => batch(
            input,
            cert,
            catalog.as_ref(),
            |w: &verify::relative::Twin, g: &Vec<Q>| w.check(g),
            |_, _| None,
        )?,
        "odd_law" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::series_product::odd::Proof::check,
            |_, _| None,
        )?,
        "trace_decide" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::series_product::trace::Decision::check,
            |_, _| None,
        )?,
        "trace" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::series_product::trace::Proof::check,
            |_, _| None,
        )?,
        "central" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::series_product::central::Proof::check,
            Row::central,
        )?,
        "comparison" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::series_product::comparison::Proof::check,
            |_, _| None,
        )?,
        "grouping" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::series_product::grouping::Exclusion::check,
            |_, _| None,
        )?,
        "separate_blocks" => batch(
            input,
            cert,
            catalog.as_ref(),
            |w: &verify::series_product::residual::Blocks,
             g: &Vec<verify::series_product::residual::Goal>| w.separated(g),
            |_, _| None,
        )?,
        "blocks" => batch(
            input,
            cert,
            catalog.as_ref(),
            |w: &verify::series_product::residual::Blocks,
             g: &Vec<verify::series_product::residual::Goal>| w.check(g),
            |_, _| None,
        )?,
        "residual" => batch(
            input,
            cert,
            catalog.as_ref(),
            |w: &verify::series_product::residual::Group,
             g: &Vec<verify::series_product::residual::Goal>| w.check(g),
            |_, _| None,
        )?,
        "series_product" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::series_product::Decomposition::check,
            |_, _| None,
        )?,
        "order_profile" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::state_law::profile::Profile::check,
            |_, _| None,
        )?,
        "weighted_shortest" => batch(
            input,
            cert,
            catalog.as_ref(),
            shortest::Shortest::check::<true>,
            |_, _| None,
        )?,
        "sample_optimum" => batch(
            input,
            cert,
            catalog.as_ref(),
            optima::Answer::check,
            |_, _| None,
        )?,
        "sample_state" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::state_law::Law::check,
            |_, _| None,
        )?,
        "sample_power" => batch(
            input,
            cert,
            catalog.as_ref(),
            |w: &verify::series::PowerLaw, g: &Family| {
                if w.parent != *g {
                    return None;
                }
                w.check()
            },
            |_, _| None,
        )?,
        "powers" => {
            let parent: Family = serde_json::from_slice(&read(input)?)?;
            let law: verify::series::PowerLaw = serde_json::from_slice(&read(cert)?)?;
            if law.parent != parent {
                return Err("invalid parent".into());
            }
            let values: Vec<_> = (5..=12)
                .map(|p| law.coefficients(p, 32).ok_or("invalid power law"))
                .collect::<Result<_, _>>()?;
            println!("{}", serde_json::to_string(&values)?)
        }
        "family" => {
            let f: Family = serde_json::from_slice(&read(cert)?)?;
            f.check().ok_or("invalid family")?;
            let points: Vec<Q> = serde_json::from_slice(&read(input)?)?;
            let out = points
                .iter()
                .map(|x| f.enclosure(x, 128))
                .collect::<Vec<_>>();
            println!("{}", serde_json::to_string(&out)?)
        }
        "reuse" => batch(
            input,
            cert,
            catalog.as_ref(),
            Reuse::check,
            Row::composition,
        )?,
        "search" => batch(
            input,
            cert,
            catalog.as_ref(),
            Moment::check,
            Row::recurrence,
        )?,
        "transport" => batch(
            input,
            cert,
            catalog.as_ref(),
            Transport::check,
            Row::recurrence,
        )?,
        "square" => batch(
            input,
            cert,
            catalog.as_ref(),
            IntegralSquare::check,
            Row::recurrence,
        )?,
        "cubic_transfer" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::CubicTransfer::check,
            |_, _| None,
        )?,
        "quartic_modular" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::Curve::check_quartic,
            |_, _| None,
        )?,
        "trace_polynomial" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::Curve::check_trace,
            |_, _| None,
        )?,
        "anchored_simple" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::Anchored::simple,
            |_, _| None,
        )?,
        "anchored_quadratic" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::Anchored::quadratic,
            |_, _| None,
        )?,
        "anchored_cubic" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::Anchored::cubic,
            |_, _| None,
        )?,
        "anchored_quartic" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::Anchored::quartic,
            |_, _| None,
        )?,
        "cubic_modular" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::Curve::check_cubic,
            |_, _| None,
        )?,
        "quadratic_modular" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::Curve::check_quadratic,
            |_, _| None,
        )?,
        "modular_series" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::modular_series::Proof::check,
            Row::modular_series,
        )?,
        "half_origin" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::inverse_pi::origin::Proof::check,
            Row::half_origin,
        )?,
        "inverse_pi" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::inverse_pi::Proof::check,
            Row::inverse_pi,
        )?,
        "tail_prefix" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::shifted_wz::tail::Prefix::check,
            |_, _| None,
        )?,
        "tail_uniform" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::shifted_wz::tail::Uniform::check,
            |_, _| None,
        )?,
        "remainder_change" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::shifted_wz::cancellation::Cancellation::check,
            |_, _| None,
        )?,
        "dougall" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::dougall::walk::Certificate::check,
            Row::dougall,
        )?,
        "diagonal" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::shifted_wz::diagonal::Proof::check,
            Row::diagonal,
        )?,
        "shifted_wz" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::shifted_wz::Proof::check,
            Row::shifted_wz,
        )?,
        "dilog" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::dilog::Proof::check,
            Row::dilog,
        )?,
        "integer_shift" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::binomial_log::integer::Correction::check,
            |_, _| None,
        )?,
        "odd" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::binomial_log::odd::Rule::check,
            |_, _| None,
        )?,
        "binomial_log" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::binomial_log::Proof::check,
            Row::binomial_log,
        )?,
        "wz" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::wz::Proof::check,
            Row::wz,
        )?,
        "harmonic_generator" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::harmonic::generator::Generator::check,
            |_, _| None,
        )?,
        "pair_combine" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::wz::transfer::Combination::check,
            Row::pair_target,
        )?,
        "pair_specialize" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::wz::transfer::Specialization::check,
            |_, _| None,
        )?,
        "pair_transfer" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::wz::Pair::check_expansion,
            |_, _| None,
        )?,
        "harmonic_order" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::harmonic::cubic::Witness::replay,
            |_, _| None,
        )?,
        "harmonic_path" => batch(
            input,
            cert,
            catalog.as_ref(),
            |v: &Vec<i32>, w| verify::harmonic::path::check(v, w),
            |_, _| None,
        )?,
        "harmonic_law" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::harmonic::parameter::ShiftLaw::check,
            |_, _| None,
        )?,
        "harmonic_difference" => {
            let (ids, goal): ([String; 2], verify::harmonic::Sum) =
                serde_json::from_slice(&read(input)?)?;
            let proof: verify::harmonic::square::Proof = serde_json::from_slice(&read(cert)?)?;
            let rows = catalog.as_ref().ok_or("missing catalog")?;
            let fetch = |id: &str| -> Option<Row> {
                let row = rows.get(id)?;
                if !matches!(row.as_array()?.len(), 12 | 14) {
                    return None;
                }
                serde_json::from_value(row.clone()).ok()
            };
            let [a, b] = ids.each_ref().map(|id| fetch(id));
            a.and_then(|r| r.harmonic_difference(&b?, &goal))
                .ok_or("invalid catalog binding")?;
            proof.check(&goal).ok_or("invalid proof")?;
            println!("{}", serde_json::to_string(&ids)?);
        }
        "harmonic_square" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::harmonic::square::Proof::check,
            Row::harmonic,
        )?,
        "harmonic_ode" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::harmonic::parameter::Equation::check,
            |_, _| None,
        )?,
        "harmonic_angle" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::harmonic::parameter::Equation::angle,
            |_, _| None,
        )?,
        "harmonic" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::harmonic::Proof::check,
            Row::harmonic,
        )?,
        "ladder" => batch(
            input,
            cert,
            catalog.as_ref(),
            LadderProof::check,
            Row::ladder,
        )?,
        "product" => batch(
            input,
            cert,
            catalog.as_ref(),
            verify::series::ProductProof::check,
            Row::product,
        )?,
        "binomial" => batch(
            input,
            cert,
            catalog.as_ref(),
            BinomialProof::check,
            Row::binomial,
        )?,
        _ => return Err("unknown mode".into()),
    }
    Ok(())
}
