//! Rank candidate moment shapes from replayed evidence. Hints never certify a result.
use discover::generalize::series::{Shape, ordered_search, shapes};
use num_rational::BigRational as Q;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use verify::series::{BaseProof, Series};

#[derive(Default, Deserialize, Clone, Copy)]
#[serde(rename_all = "snake_case")]
enum Policy {
    Fixed,
    Pruned,
    Degree,
    Difference,
    RankedDifference,
    RankedHybrid,
    Success,
    Failure,
    Structure,
    Hybrid,
    #[default]
    Mixed,
}

#[derive(Deserialize)]
struct Input {
    #[serde(default)]
    policy: Policy,
    #[serde(default)]
    zero_constant_only: bool,
    goals: BTreeMap<String, Series>,
    history: Vec<Trial>,
    budget: usize,
}
#[derive(Serialize, Deserialize)]
struct Trial {
    goal: Series,
    tried: Vec<Shape>,
    witness: Option<BaseProof>,
}
type Signature = (usize, usize, bool);
type Counts = BTreeMap<(Signature, Shape), (usize, usize)>;
fn signature(s: &Series) -> Signature {
    let [a, b] = &s.step;
    (
        a.degree(),
        b.degree(),
        a.coeffs
            .last()
            .zip(b.coeffs.last())
            .is_some_and(|(x, y)| x * y < Q::default()),
    )
}

fn learn(history: &[Trial]) -> discover::Result<Counts> {
    let mut counts = Counts::new();
    let allowed = shapes();
    for trial in history {
        let signature = signature(&trial.goal);
        let mut seen = BTreeSet::new();
        for &shape in &trial.tried {
            if !allowed.contains(&shape) || !seen.insert(shape) {
                return Err("invalid history".into());
            }
            counts.entry((signature, shape)).or_default().1 += 1;
        }
        if let Some(w) = &trial.witness {
            w.check(&trial.goal).ok_or("invalid prior witness")?;
            let BaseProof::Moment(w) = w else {
                if !trial.tried.is_empty() {
                    return Err("unexpected square history".into());
                }
                continue;
            };
            let shape = [w.a as usize, w.b as usize, w.d as usize];
            if trial.tried.last() != Some(&shape) {
                return Err("witness shape mismatch".into());
            }
            counts.entry((signature, shape)).or_default().0 += 1;
        }
    }
    Ok(counts)
}

fn plan(s: &Series, counts: &Counts, budget: usize, policy: Policy, zero_only: bool) -> Vec<Shape> {
    let sig = signature(s);
    let mut order = shapes();
    if matches!(policy, Policy::Pruned) {
        // A disabled expansion must not consume the attempt budget.
        if zero_only {
            order.retain(|shape| shape[0] != 0);
        }
        discover::generalize::moment_filter::retain(s, &mut order, !zero_only, true);
        order.truncate(budget);
        return order;
    }
    if matches!(
        policy,
        Policy::Degree | Policy::Difference | Policy::RankedDifference | Policy::RankedHybrid
    ) {
        discover::generalize::moment_filter::retain(
            s,
            &mut order,
            true,
            !matches!(policy, Policy::Degree),
        );
    }
    // Compare success rates with one pseudo-count for each outcome.
    // Stable ties preserve the original V8 order.
    order.sort_by(|a, b| {
        let (u, m) = counts.get(&(sig, *a)).copied().unwrap_or_default();
        let (v, n) = counts.get(&(sig, *b)).copied().unwrap_or_default();
        match policy {
            Policy::Fixed
            | Policy::Pruned
            | Policy::Degree
            | Policy::Difference
            | Policy::RankedDifference
            | Policy::Structure => std::cmp::Ordering::Equal,
            Policy::Success => v.cmp(&u),
            Policy::Failure => (m - u).cmp(&(n - v)),
            Policy::Mixed | Policy::Hybrid | Policy::RankedHybrid => {
                ((v + 1) * (m + 2)).cmp(&((u + 1) * (n + 2)))
            }
        }
    });
    if matches!(
        policy,
        Policy::Structure | Policy::Hybrid | Policy::RankedDifference | Policy::RankedHybrid
    ) {
        let dist = discover::generalize::ranking::distances(s);
        order.sort_by_key(|shape| dist[shape]);
    }
    order.truncate(budget);
    order
}
// Verify every record before deduplicating. A malformed duplicate must fail.
fn unique_parents(history: &[Trial]) -> discover::Result<Vec<&Trial>> {
    use discover::generalize::ranking::same_terms;
    learn(history)?;
    let mut parents: Vec<&Trial> = vec![];
    for t in history.iter().filter(|t| t.witness.is_some()) {
        if !parents.iter().any(|p| same_terms(&p.goal, &t.goal)) {
            parents.push(t);
        }
    }
    Ok(parents)
}

fn main() -> discover::Result<()> {
    if std::env::args().nth(1).as_deref() == Some("design_profile") {
        use discover::generalize::weighted::observation::profile::Design;
        let tasks: Vec<Design> = serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks.into_iter().map(Design::construct).collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("reuse_profile") {
        use discover::generalize::weighted::observation::profile::Reuse;
        let tasks: Vec<verify::state_law::Pencil> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let mut cache = Reuse::default();
        let out: Vec<_> = tasks.iter().map(|p| cache.solve(p)).collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("series_tail") {
        let tasks: Vec<verify::series_product::TailGoal> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks
            .iter()
            .map(discover::generalize::series_product::enclose)
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("odd_enumerate") {
        use discover::generalize::series_product::odd::{enumerate, learn};
        use verify::series_product::trace::{Decision, Goal};
        let (train, limit): (Vec<(Goal, Decision)>, u32) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let law = learn(&train).ok_or("no power law")?;
        let results = enumerate(&law, limit).ok_or("unsupported enumeration")?;
        serde_json::to_writer(std::io::stdout().lock(), &results)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("odd_law") {
        use discover::generalize::series_product::odd::{generate, learn, recover};
        use verify::series_product::trace::{Decision, Goal};
        type Inputs = Vec<(Goal, Decision)>;
        let (train, test, requests): (Inputs, Inputs, Vec<(Q, [u8; 2])>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let law = learn(&train).ok_or("no power law")?;
        let recovered: Vec<_> = test.iter().map(|x| recover(x, &law)).collect();
        let generated: Vec<_> = requests
            .into_iter()
            .map(|(t, p)| generate(&law, t, p))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &(recovered, generated))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("trace_decide") {
        use discover::generalize::series_product::trace::{decide, learn};
        use verify::series_product::{central, trace};
        let (g, w, tasks): (central::Goal, central::Proof, Vec<trace::Goal>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let rule = learn(&g, &w).ok_or("invalid trace training proof")?;
        let out: Vec<_> = tasks.iter().map(|t| decide(t, &rule)).collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("trace") {
        use discover::generalize::series_product::trace::{exclude, learn};
        use verify::series_product::{central, trace};
        let (g, w, tasks): (central::Goal, central::Proof, Vec<trace::Goal>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let rule = learn(&g, &w).ok_or("invalid trace training proof")?;
        let out: Vec<_> = tasks.iter().map(|t| exclude(t, &rule)).collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if let Some(mode @ ("central_reverse" | "central_screen")) = std::env::args().nth(1).as_deref()
    {
        use discover::generalize::series_product::central::{reverse, screen};
        let (tasks, limit): (Vec<Q>, i16) = serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks
            .iter()
            .map(|t| {
                if mode == "central_screen" && !screen(t) {
                    None
                } else {
                    reverse(t, limit)
                }
            })
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("central") {
        let tasks: Vec<verify::series_product::central::Goal> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks
            .iter()
            .map(discover::generalize::series_product::central::infer)
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("comparison") {
        let tasks: Vec<verify::series_product::grouping::Pair> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks
            .iter()
            .map(discover::generalize::series_product::comparison::compare)
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if let Some(mode @ ("grouping" | "grouping_rates")) = std::env::args().nth(1).as_deref() {
        use discover::generalize::series_product::grouping::{exclude, exclude_with_rates};
        let compare = if mode == "grouping_rates" {
            exclude_with_rates
        } else {
            exclude
        };
        let tasks: Vec<verify::series_product::grouping::Pair> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks.iter().map(compare).collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("blocks") {
        let (goals, limits): (Vec<verify::series_product::residual::Goal>, Vec<u8>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = limits
            .into_iter()
            .map(|d| discover::generalize::series_product::residual::align(&goals, d))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("residual") {
        let tasks: Vec<Vec<verify::series_product::residual::Goal>> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks
            .iter()
            .map(|g| discover::generalize::series_product::residual::group(g))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("series_product") {
        use discover::generalize::series_product::{Method, infer};
        let (method, tasks): (Method, Vec<[verify::UniPoly; 2]>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks.iter().map(|step| infer(step, method)).collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("order_profile") {
        use discover::generalize::weighted::observation::profile::infer;
        let tasks: Vec<verify::state_law::Pencil> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks.iter().map(infer).collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("weighted_strengthen") {
        use discover::generalize::weighted::observation::strengthen;
        let inputs: Vec<_> = serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = inputs.iter().map(strengthen).collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("weighted_shortest") {
        use discover::generalize::weighted::observation::shortest;
        let tasks: Vec<verify::state_law::Pencil> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = tasks.iter().map(shortest).collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("weighted_observation") {
        use discover::generalize::weighted::observation::{Policy, run};
        let (mode, tasks): (Policy, Vec<verify::state_law::Pencil>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(std::io::stdout().lock(), &run(mode, &tasks))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("weighted_recover") {
        use discover::generalize::weighted::recover::Graph;
        let (tasks, share): (Vec<verify::state_law::Pencil>, bool) =
            serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(std::io::stdout().lock(), &Graph::build(&tasks, share))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("weighted") {
        let input: discover::generalize::weighted::Request =
            serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(std::io::stdout().lock(), &input.run())?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("sample_unrestricted") {
        use discover::generalize::sampling::support::reverse::unrestricted;
        serde_json::to_writer(std::io::stdout().lock(), &unrestricted())?;
        return Ok(());
    }
    let skip = std::env::args().nth(1).as_deref() == Some("sample_skip");
    if skip || std::env::args().nth(1).as_deref() == Some("sample_apply") {
        use discover::generalize::sampling::support::reuse::{Family, apply};
        use verify::state_law::Pencil;
        let (laws, inputs): (Vec<Family>, Vec<Pencil>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(std::io::stdout().lock(), &apply(&laws, &inputs, skip))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("sample_families") {
        use discover::generalize::sampling::support::reverse::families;
        let parents: Vec<_> = serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(std::io::stdout().lock(), &families(&parents))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("sample_reverse") {
        use discover::generalize::sampling::support::reverse::infer;
        let parents: Vec<_> = serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(std::io::stdout().lock(), &infer(&parents))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("sample_support") {
        use discover::generalize::sampling::{Task, support::transfer};
        use verify::state_law::{Law, Pencil};
        type Input = (Vec<(Pencil, Law)>, Vec<Task>, usize, bool);
        let (parents, tasks, limit, prefix): Input =
            serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(
            std::io::stdout().lock(),
            &transfer(&parents, &tasks, limit, prefix),
        )?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("sample_structured") {
        use discover::generalize::sampling::Task;
        let (tasks, budget): (Vec<Task>, usize) = serde_json::from_reader(std::io::stdin().lock())?;
        let out = tasks
            .iter()
            .map(|t| t.structured(budget))
            .collect::<Vec<_>>();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("sample_train") {
        use discover::generalize::sampling::{Task, train};
        let tasks: Vec<Task> = serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(std::io::stdout().lock(), &train(&tasks))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("sample_guided") {
        use discover::generalize::sampling::{Order, Task};
        let (tasks, order, budget, ranks): (Vec<Task>, Order, usize, Vec<usize>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out = tasks
            .iter()
            .map(|t| t.guided(order, budget, &ranks))
            .collect::<Vec<_>>();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    let sparse = std::env::args().nth(1).as_deref() == Some("sample_sparse");
    if sparse || std::env::args().nth(1).as_deref() == Some("sample_transfer") {
        use discover::generalize::sampling::{Order, Task};
        let (tasks, order, budget): (Vec<Task>, Order, usize) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out = tasks
            .iter()
            .map(|t| {
                if sparse {
                    t.try_sparse(order, budget)
                } else {
                    t.run(order, budget)
                }
            })
            .collect::<Vec<_>>();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }

    if std::env::args().nth(1).as_deref() == Some("extend_boundary") {
        use verify::series::Transport;
        let seeds: BTreeMap<String, (Series, Transport)> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let mut out = BTreeMap::new();
        for (k, (g, w)) in seeds {
            w.check(&g).ok_or("invalid seed")?;
            for degree in 2..=6 {
                for sign in [-1, 1] {
                    out.insert(
                        format!("{k}/{degree}/{sign}"),
                        discover::generalize::boundary::extend(&g, &w, degree, sign),
                    );
                }
            }
        }
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }

    if let Some(mode @ ("convolve" | "predict")) = std::env::args().nth(1).as_deref() {
        let (parent, power, count): (verify::series::Family, usize, usize) =
            serde_json::from_reader(std::io::stdin().lock())?;
        if !(1..=32).contains(&power) || !(1..=128).contains(&count) {
            return Err("invalid size".into());
        }
        let values = if mode == "predict" {
            discover::generalize::series::power_law(parent)
                .and_then(|law| law.coefficients(power, count))
                .ok_or("no prediction")?
        } else {
            parent.check().ok_or("invalid parent")?;
            let base: Vec<_> = (0..count)
                .map(|n| Q::new(1.into(), (n * usize::from(parent.d) + 1).into()))
                .collect();
            let mut row = base.clone();
            for _ in 1..power {
                row = (0..count)
                    .map(|n| (0..=n).map(|i| &row[i] * &base[n - i]).sum())
                    .collect();
            }
            row
        };
        serde_json::to_writer(std::io::stdout().lock(), &values)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("powers") {
        let parent = serde_json::from_reader(std::io::stdin().lock())?;
        let law = discover::generalize::series::power_law(parent).ok_or("no power law")?;
        serde_json::to_writer(std::io::stdout().lock(), &law)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("product") {
        use verify::series::{ProductProof, ProductSum};
        let (goals, history): (BTreeMap<String, ProductSum>, Vec<Trial>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let history = unique_parents(&history)?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| {
                let found = history.iter().find_map(|trial| {
                    let BaseProof::Moment(w) = trial.witness.as_ref()? else {
                        return None;
                    };
                    let [u, v] = &trial.goal.step;
                    if u.coeffs.last()? != &(v.coeffs.last()? * &s.z) {
                        return None;
                    }
                    (1..=2)
                        .map(|stride| ProductProof {
                            base: trial.goal.clone(),
                            proof: *w.clone(),
                            stride,
                        })
                        .find(|w| w.check(s).is_some())
                });
                (k, found)
            })
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("raise") {
        use verify::series::{LadderProof, LadderSum};
        let seeds: BTreeMap<String, (LadderSum, LadderProof)> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let mut goals = BTreeMap::new();
        for (k, (s, w)) in seeds {
            let g = discover::generalize::series::raise_ladder(&s, &w)
                .ok_or("invalid parent or degree limit")?;
            goals.insert(k, g);
        }
        serde_json::to_writer(std::io::stdout().lock(), &goals)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("binomial") {
        let goals: BTreeMap<String, verify::series::BinomialSum> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::series::binomial(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("hyperbolic_transfer") {
        let (g, p, add, remove, reuse): (verify::dilog::Goal, verify::dilog::Proof, u8, u8, bool) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let hits = discover::generalize::harmonic::hyperbolic::transfer(&g, &p, add, remove, reuse);
        serde_json::to_writer(std::io::stdout().lock(), &hits)?;
        return Ok(());
    }
    if matches!(
        std::env::args().nth(1).as_deref(),
        Some("harmonic_shift" | "harmonic_minimal")
    ) {
        use verify::wz::{Goal, Proof};
        let (parent, orders): ((Goal, Proof), Vec<u8>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let outputs = discover::generalize::harmonic::cubic::shift::select(
            &parent,
            &orders,
            std::env::args().nth(1).as_deref() == Some("harmonic_minimal"),
        );
        serde_json::to_writer(std::io::stdout().lock(), &outputs)?;
        return Ok(());
    }
    if matches!(
        std::env::args().nth(1).as_deref(),
        Some("pair_combine" | "pair_select" | "pair_batch")
    ) {
        let select = std::env::args().nth(1).as_deref() == Some("pair_select");
        use verify::wz::{Pair, transfer::Target};
        let (pairs, goals): (Vec<Pair>, Vec<Target>) =
            serde_json::from_reader(std::io::stdin().lock())?;
        if std::env::args().nth(1).as_deref() == Some("pair_batch") {
            let out = discover::generalize::wz::transfer::batch(&pairs, &goals);
            serde_json::to_writer(std::io::stdout().lock(), &out)?;
            return Ok(());
        }
        let out = goals
            .iter()
            .map(|g| {
                if select && discover::generalize::wz::transfer::blocked(&pairs, g) {
                    None
                } else {
                    discover::generalize::wz::transfer::combine(&pairs, g)
                }
            })
            .collect::<Vec<_>>();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("pair_specialize") {
        use discover::generalize::harmonic::cubic::generator::Parent;
        let (pair, parents): (verify::wz::Pair, [Parent; 2]) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let hit = discover::generalize::wz::transfer::specialize(pair, &parents);
        serde_json::to_writer(std::io::stdout().lock(), &hit)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("pair_transfer") {
        use verify::wz::{Goal, Proof};
        let (parent, index, limit): ((Goal, Proof), usize, u8) =
            serde_json::from_reader(std::io::stdin().lock())?;
        let hits = discover::generalize::wz::transfer::generate(&parent, index, limit);
        serde_json::to_writer(std::io::stdout().lock(), &hits)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("harmonic_generator") {
        use discover::generalize::harmonic::cubic::generator::{Parent, learn, predict};
        let parents: [Parent; 2] = serde_json::from_reader(std::io::stdin().lock())?;
        let (goal, law) = learn(&parents).ok_or("invalid training pair")?;
        let predictions = (3..=5)
            .map(|d| predict(&law, d))
            .collect::<Option<Vec<_>>>()
            .ok_or("failed prediction")?;
        serde_json::to_writer(std::io::stdout().lock(), &(goal, law, predictions))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("harmonic_order") {
        use discover::generalize::harmonic::cubic::transfer::{Job, run};
        let job: Job = serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(std::io::stdout().lock(), &run(&job))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("harmonic_cubic") {
        let split: bool = serde_json::from_reader(std::io::stdin().lock())?;
        let hits = discover::generalize::harmonic::cubic::reverse(split);
        serde_json::to_writer(std::io::stdout().lock(), &hits)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("harmonic_tangent") {
        let pair: verify::wz::Pair = serde_json::from_reader(std::io::stdin().lock())?;
        let hits = discover::generalize::harmonic::tangent::reverse(&pair);
        serde_json::to_writer(std::io::stdout().lock(), &hits)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("harmonic_square") {
        let [limit, mask]: [u8; 2] = serde_json::from_reader(std::io::stdin().lock())?;
        let hits = discover::generalize::harmonic::square::reverse(limit, mask);
        serde_json::to_writer(std::io::stdout().lock(), &hits)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("harmonic_law") {
        use verify::harmonic::parameter::{Equation, Family};
        let parents: [(Family, Equation); 2] = serde_json::from_reader(std::io::stdin().lock())?;
        let law = discover::generalize::harmonic::parameter::infer(&parents);
        serde_json::to_writer(std::io::stdout().lock(), &law)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("harmonic_ode") {
        let jobs: BTreeMap<String, verify::harmonic::parameter::Family> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: BTreeMap<_, _> = jobs
            .iter()
            .map(|(key, g)| (key, discover::generalize::harmonic::parameter::fit(g)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("trilog_reverse") {
        let limit: i64 = serde_json::from_reader(std::io::stdin().lock())?;
        let result = discover::generalize::harmonic::trilog::reverse(limit);
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("hyperbolic_reverse") {
        let limit: i64 = serde_json::from_reader(std::io::stdin().lock())?;
        let result = discover::generalize::harmonic::hyperbolic::reverse(limit);
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("harmonic-reverse") {
        let parents: Vec<(verify::harmonic::Sum, verify::harmonic::Proof)> =
            serde_json::from_reader(std::io::stdin().lock())?;
        serde_json::to_writer(
            std::io::stdout().lock(),
            &discover::generalize::harmonic::reverse(&parents),
        )?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("reflect_moment") {
        let cases: Vec<(Series, verify::series::Moment)> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: Vec<_> = cases
            .iter()
            .map(|(s, w)| discover::generalize::series::reflect(s, w))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("refine_angle") {
        let goals: BTreeMap<String, Series> = serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::series::refine_angle(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("limit_rates") {
        use discover::generalize::inverse_pi::discover_limit;
        use verify::inverse_pi::Kernel;
        let mut rates = discover_limit(Kernel::Third).ok_or("missing third")?;
        rates.extend(discover_limit(Kernel::Quarter).ok_or("missing quarter")?);
        serde_json::to_writer(std::io::stdout().lock(), &rates)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("third_rates") {
        let rates = discover::generalize::inverse_pi::discover_third().ok_or("no solution")?;
        serde_json::to_writer(std::io::stdout().lock(), &rates)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("discover_rates") {
        let rates = discover::generalize::inverse_pi::discover_rates().ok_or("no rates")?;
        serde_json::to_writer(std::io::stdout().lock(), &rates)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("cubic_transfer") {
        let (signature, degree, library) = serde_json::from_reader(std::io::stdin().lock())?;
        let result =
            discover::generalize::modular_series::transfer_cubic(signature, degree, library);
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("modular_fit_trial") {
        let (policy, history): (String, _) = serde_json::from_reader(std::io::stdin().lock())?;
        let result = discover::generalize::modular_series::fit_trial(&policy, history)
            .ok_or("invalid policy")?;
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("modular_fit_study") {
        let list = discover::generalize::modular_series::fit_study();
        serde_json::to_writer(std::io::stdout().lock(), &list)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("high_modular") {
        let (h, d) = serde_json::from_reader(std::io::stdin().lock())?;
        let result = discover::generalize::modular_series::high_degree(h, d);
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("trace_compare") {
        let rows: Vec<_> = serde_json::from_reader(std::io::stdin().lock())?;
        let result: Vec<_> = rows
            .into_iter()
            .map(discover::generalize::modular_series::same_series)
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("trace_recover") {
        let rows: Vec<discover::generalize::modular_series::RecoveryInput> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: Vec<_> = rows
            .into_iter()
            .map(discover::generalize::modular_series::recover)
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("trace_learning") {
        let rows: Vec<_> = serde_json::from_reader(std::io::stdin().lock())?;
        let result = discover::generalize::modular_series::infer_traces(&rows);
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("trace_probe") {
        let (h, d) = serde_json::from_reader(std::io::stdin().lock())?;
        let result = discover::generalize::modular_series::trace_probe(h, d);
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("modular_survey") {
        let list = discover::generalize::modular_series::survey();
        serde_json::to_writer(std::io::stdout().lock(), &list)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("cubic_modular") {
        let list = discover::generalize::modular_series::cubic();
        serde_json::to_writer(std::io::stdout().lock(), &list)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("extended_modular") {
        let list = discover::generalize::modular_series::extended();
        serde_json::to_writer(std::io::stdout().lock(), &list)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("quadratic_modular") {
        let list = discover::generalize::modular_series::irrational();
        serde_json::to_writer(std::io::stdout().lock(), &list)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("modular_trial") {
        use discover::generalize::modular_series::{Start, trial};
        let requests: Vec<(u8, u8, Start)> = serde_json::from_reader(std::io::stdin().lock())?;
        let results: Vec<_> = requests
            .into_iter()
            .map(|(s, d, start)| trial(s, d, start))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &results)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("modular_reverse") {
        let list = discover::generalize::modular_series::reverse();
        serde_json::to_writer(std::io::stdout().lock(), &list)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("modular_series") {
        let goals: BTreeMap<String, verify::modular_series::Goal> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::modular_series::search(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("half_origin") {
        use verify::inverse_pi::{Goal, Proof};
        let parents: BTreeMap<String, (Goal, Proof)> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let out: BTreeMap<_, _> = parents
            .into_iter()
            .filter_map(|(k, (g, w))| {
                discover::generalize::inverse_pi::origin::generate(g, w).map(|p| (k, p))
            })
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("inverse_pi") {
        let goals: BTreeMap<String, verify::inverse_pi::Goal> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::inverse_pi::search(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("tail_select") {
        let (scan, targets): (bool, Vec<u16>) = serde_json::from_reader(std::io::stdin().lock())?;
        let results: Vec<_> = targets
            .into_iter()
            .map(|d| discover::generalize::shifted_wz::tail::select(d, scan))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &results)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("tail_prefix") {
        let goals: BTreeMap<String, verify::shifted_wz::tail::Accuracy> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(key, g)| (key, discover::generalize::shifted_wz::tail::prefix(g)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("tail_uniform") {
        let goals: BTreeMap<String, verify::shifted_wz::tail::Accuracy> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(key, g)| (key, discover::generalize::shifted_wz::tail::uniform(g)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("tail_balanced") {
        let jobs: Vec<(usize, usize)> = serde_json::from_reader(std::io::stdin().lock())?;
        let result: Vec<_> = jobs
            .iter()
            .map(|&(n, budget)| discover::generalize::shifted_wz::tail::balanced(n, budget))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("tail_fit") {
        let jobs: Vec<(usize, Vec<usize>)> = serde_json::from_reader(std::io::stdin().lock())?;
        let result: Vec<_> = jobs
            .iter()
            .map(|(n, axes)| discover::generalize::shifted_wz::tail::fit(*n, axes))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("remainder_change") {
        let goals: BTreeMap<String, verify::shifted_wz::cancellation::Change> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| {
                (
                    k,
                    discover::generalize::shifted_wz::cancellation::recover(s),
                )
            })
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("factorial_groups") {
        let tasks: Vec<([i8; 4], Q)> = serde_json::from_reader(std::io::stdin().lock())?;
        let result: Vec<_> = tasks
            .iter()
            .map(|(p, z)| discover::generalize::dougall::screen::extend(*p, z))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("dougall_screen") {
        let tasks: Vec<([i8; 4], Q)> = serde_json::from_reader(std::io::stdin().lock())?;
        let result = discover::generalize::dougall::screen::screen(&tasks);
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if let Some(mode @ ("dougall_generate" | "dougall_extend" | "dougall_unit")) =
        std::env::args().nth(1).as_deref()
    {
        let result = discover::generalize::dougall::walk::generate(
            mode != "dougall_generate",
            mode == "dougall_unit",
        )
        .ok_or("missing start")?;
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("dougall") {
        let fresh = std::env::args().nth(2).as_deref() == Some("fresh");
        let mut cache = discover::generalize::dougall::walk::Search::default();
        let goals: BTreeMap<String, verify::dougall::walk::Request> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| {
                if fresh {
                    cache = Default::default();
                }
                (k, cache.search(s))
            })
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("diagonal") {
        let goals: BTreeMap<String, verify::shifted_wz::diagonal::Goal> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::shifted_wz::diagonal::search(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("shifted_wz") {
        let goals: BTreeMap<String, verify::shifted_wz::Goal> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::shifted_wz::search(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("dilog") {
        let goals: BTreeMap<String, verify::dilog::Goal> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::dilog::search(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("integer_shift") {
        use discover::generalize::binomial_log::integer::{learn, predict};
        type InputInteger = (Vec<(u8, u8)>, Vec<(u8, i8, Q)>);
        let (training, cases): InputInteger = serde_json::from_reader(std::io::stdin().lock())?;
        let out = learn(&training).map(|w| {
            let goals = cases
                .into_iter()
                .map(|(j, d, t)| predict(&w, j, d, t))
                .collect::<Vec<_>>();
            (w, goals)
        });
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("odd") {
        use discover::generalize::binomial_log::odd::{learn, predict};
        type InputOdd = (Vec<verify::binomial_log::Proof>, Vec<(u8, i8, Q)>);
        let (parents, cases): InputOdd = serde_json::from_reader(std::io::stdin().lock())?;
        let out = learn(&parents).map(|w| {
            let goals = cases
                .into_iter()
                .map(|(h, d, r)| predict(&w, h, d, r))
                .collect::<Vec<_>>();
            (w, goals)
        });
        serde_json::to_writer(std::io::stdout().lock(), &out)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("binomial_log") {
        let goals: BTreeMap<String, verify::binomial_log::Goal> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::binomial_log::search(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("wz") {
        let goals: BTreeMap<String, verify::wz::Goal> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::wz::search(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("harmonic") {
        let goals: BTreeMap<String, verify::harmonic::Sum> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::harmonic::search(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("ladder") {
        let goals: BTreeMap<String, verify::series::LadderSum> =
            serde_json::from_reader(std::io::stdin().lock())?;
        let result: BTreeMap<_, _> = goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::series::ladder(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    let input: Input = serde_json::from_reader(std::io::stdin().lock())?;
    if input.budget == 0 || input.history.len() > 100_000 {
        return Err("invalid budget or history size".into());
    }
    if let Some(
        mode @ ("fit_boundary" | "linear_boundary" | "reuse_boundary" | "rank_fit" | "rank_linear"
        | "rank_reuse" | "rank_corrected" | "rank_degree" | "rank_fixed_degree"
        | "rank_infer" | "rank_static"),
    ) = std::env::args().nth(1).as_deref()
    {
        use discover::generalize::{boundary, series::transport_with_filter};
        let parents = unique_parents(&input.history)?;
        let mut memory = boundary::Library::default();
        let mut corrections = boundary::Corrections::default();
        let mut results = BTreeMap::new();
        let mut hits = vec![];
        let mut fits = 0;
        for (key, goal) in &input.goals {
            let mut result = None;
            for trial in &parents {
                let base = &trial.goal;
                let Some(proof) = &trial.witness else {
                    continue;
                };
                let lead = |s: &Series| -> Option<Q> {
                    let d = s.step[1].coeffs.last()?;
                    if d == &Q::default() {
                        return None;
                    }
                    Some(s.step[0].coeffs.last()? / d)
                };
                if base.kind != goal.kind || base.target != goal.target || lead(base) != lead(goal)
                {
                    continue;
                }
                let hint = match mode {
                    "rank_infer" => boundary::from_recurrence(goal, base, proof),
                    "rank_fixed_degree" => boundary::fixed_degree(goal, base, proof),
                    "rank_static" => boundary::fixed_correction(goal, base, proof),
                    "rank_degree" => corrections.predict_degree(goal, base, proof, true),
                    "rank_corrected" => corrections.predict(goal, base, proof),
                    "reuse_boundary" | "rank_reuse" => memory.predict(goal, base, proof),
                    "linear_boundary" | "rank_linear" => boundary::linear(goal, base, proof),
                    _ => None,
                };
                if hint.is_some() {
                    hits.push(key.clone());
                    result = hint;
                    break;
                }
                fits += 1;
                if let Some(found) =
                    transport_with_filter(goal, base, proof, mode.starts_with("rank_"))
                {
                    result = Some(found);
                    break;
                }
            }
            if let Some(w) = &result {
                // Replay every result before it can change future predictions.
                if matches!(
                    mode,
                    "rank_static"
                        | "rank_corrected"
                        | "rank_degree"
                        | "rank_fixed_degree"
                        | "rank_infer"
                ) {
                    corrections.observe(goal, w).ok_or("invalid correction")?;
                } else {
                    memory.observe(goal, w).ok_or("invalid boundary proof")?;
                }
            }
            results.insert(key, result);
        }
        serde_json::to_writer(std::io::stdout().lock(), &(results, hits, fits))?;
        return Ok(());
    }
    if std::env::args().nth(1).as_deref() == Some("transport") {
        let parents = unique_parents(&input.history)?;
        use discover::generalize::series::transport;
        let result: BTreeMap<_, _> = input
            .goals
            .iter()
            .map(|(k, s)| {
                let found = parents
                    .iter()
                    .filter_map(|t| Some((&t.goal, t.witness.as_ref()?)))
                    .filter(|(b, _)| {
                        let lead = |q: &Series| -> Option<Q> {
                            let den = q.step[1].coeffs.last()?;
                            if den == &Q::default() {
                                return None;
                            }
                            Some(q.step[0].coeffs.last()? / den)
                        };
                        lead(s) == lead(b)
                    })
                    .find_map(|(base, w)| transport(s, base, w));
                (k, found)
            })
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    let counts = learn(&input.history)?;
    if std::env::args().nth(1).as_deref() == Some("square") {
        let result: BTreeMap<_, _> = input
            .goals
            .iter()
            .map(|(k, s)| (k, discover::generalize::series::integral_square(s)))
            .collect();
        serde_json::to_writer(std::io::stdout().lock(), &result)?;
        return Ok(());
    }
    let mut output = BTreeMap::new();
    for (key, goal) in input.goals {
        let order = plan(
            &goal,
            &counts,
            input.budget,
            input.policy,
            input.zero_constant_only,
        );
        let mut tried = vec![];
        let witness = if std::env::args().nth(1).as_deref() == Some("moment_refined")
            && !input.zero_constant_only
        {
            order.iter().find_map(|shape| {
                let one = std::slice::from_ref(shape);
                ordered_search(&goal, one, &mut tried, false)
                    .or_else(|| discover::generalize::series::refine_shapes(&goal, one))
            })
        } else {
            ordered_search(&goal, &order, &mut tried, input.zero_constant_only)
        };
        output.insert(
            key,
            Trial {
                goal,
                tried,
                witness: witness.map(|w| BaseProof::Moment(Box::new(w))),
            },
        );
    }
    serde_json::to_writer(std::io::stdout().lock(), &output)?;
    Ok(())
}
