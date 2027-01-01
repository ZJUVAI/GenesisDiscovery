use clap::{Parser, Subcommand};
use discover::{Result, knowledge::Library, migration};
use std::path::PathBuf;
#[derive(Parser)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}
#[derive(Subcommand)]
enum Command {
    Refine {
        input: PathBuf,
        out: PathBuf,
    },
    Sparse {
        input: PathBuf,
        out: PathBuf,
    },
    CheckTarget {
        archive: PathBuf,
        target: PathBuf,
        out: PathBuf,
    },
    Enumerate {
        #[arg(long)]
        mode: Option<String>,
        manifest: PathBuf,
        space: PathBuf,
        out: PathBuf,
    },
    Probe {
        n: usize,
        mass: i64,
        out: PathBuf,
    },
    Recover {
        input: PathBuf,
        out: PathBuf,
    },
    Predict {
        model: PathBuf,
        inputs: PathBuf,
    },
    Sphere {
        input: PathBuf,
        out: PathBuf,
    },
    Round {
        manifest: PathBuf,
        out: PathBuf,
        #[arg(long)]
        grammar: Option<PathBuf>,
        #[arg(long)]
        library: Option<PathBuf>,
        #[arg(long)]
        targets: Option<PathBuf>,
    },
    /// Test one-probe goals or generate neighbors from checked proofs.
    Distance {
        input: PathBuf,
        out: PathBuf,
        #[arg(long)]
        archive: Option<PathBuf>,
        #[arg(long)]
        direct: bool,
        #[arg(long)]
        reverse: bool,
        #[arg(long, default_value_t = 1)]
        workers: usize,
    },
    /// Fit the missing moment transitions through the selected power.
    Moments {
        through: usize,
        out: PathBuf,
        #[arg(long)]
        archive: Option<PathBuf>,
        #[arg(long)]
        direct: bool,
        #[arg(long, default_value_t = 1)]
        workers: usize,
    },
    Start {
        manifest: PathBuf,
        out: PathBuf,
    },
    Resume {
        run: PathBuf,
        limit: usize,
        out: PathBuf,
    },
    Import {
        input: PathBuf,
        out: PathBuf,
    },
    Replay {
        file: PathBuf,
    },
    Export {
        file: PathBuf,
        out: PathBuf,
    },
    Audit {
        input: PathBuf,
        archive: PathBuf,
    },
    /// Compositional local-to-global discovery filtered against the strong baseline prover.
    Compose {
        input: PathBuf,
        out: PathBuf,
    },
    /// Screen one or more archives for unique proved simplex inequalities and L0-certified conic reductions.
    Screen {
        #[arg(long)]
        baseline_timeout: Option<u64>,
        files: Vec<PathBuf>,
    },
}
fn main() -> Result<()> {
    match Cli::parse().command {
        Command::Distance {
            input,
            out,
            archive,
            direct,
            reverse,
            workers,
        } => {
            let previous = archive
                .as_deref()
                .map(Library::load)
                .transpose()?
                .unwrap_or_default();
            let mut run = discover::generalize::distance::round(
                previous,
                serde_json::from_slice(&std::fs::read(input)?)?,
                !direct,
                reverse,
            )?;
            run.workers = workers;
            discover::engine::start(&out, &run)?
        }
        Command::Moments {
            through,
            out,
            archive,
            direct,
            workers,
        } => {
            let previous = archive
                .as_deref()
                .map(Library::load)
                .transpose()?
                .unwrap_or_default();
            let mut run = discover::generalize::moments::round(previous, through, !direct)?;
            run.workers = workers;
            discover::engine::start(&out, &run)?
        }
        Command::Refine { input, out } => {
            discover::sparse::refine::run(serde_json::from_slice(&std::fs::read(input)?)?, &out)?
        }
        Command::Sparse { input, out } => {
            discover::sparse::search(serde_json::from_slice(&std::fs::read(input)?)?, &out)?
        }
        Command::CheckTarget {
            archive,
            target,
            out,
        } => {
            let (id, evidence) = discover::relations::check_target(
                &Library::load(&archive)?,
                serde_json::from_slice(&std::fs::read(target)?)?,
            )?;
            evidence.export(&out)?;
            println!("{id}");
        }
        Command::Enumerate {
            mode,
            manifest,
            space,
            out,
        } => {
            let mut run: discover::engine::Run = serde_json::from_slice(&std::fs::read(manifest)?)?;
            if !run.queue.is_empty() || !run.snapshot.is_empty() {
                return Err("blind run requires empty inputs".into());
            }
            let space: discover::relations::Space = serde_json::from_slice(&std::fs::read(space)?)?;
            use discover::relations::Mode;
            let mode = match mode.as_deref() {
                None => Mode::Full,
                Some("legacy") => Mode::Legacy,
                Some("raw") => Mode::Raw,
                Some("orbit") => Mode::Orbit,
                Some("full") => Mode::Full,
                _ => return Err("bad mode".into()),
            };
            run.classes = mode == Mode::Full;
            let (jobs, stats) = space.search(mode)?;
            run.queue = jobs;
            println!("{}", serde_json::to_string(&stats)?);
            discover::evaluate::round(&out, run)?
        }
        Command::Probe { n, mass, out } => {
            let (results, f) = discover::generalize::sphere::probe(n, mass)?;
            results.export(&out)?;
            println!("{}", serde_json::to_string(&f)?);
        }
        Command::Predict { model, inputs } => {
            let f = serde_json::from_slice(&std::fs::read(model)?)?;
            let args: Vec<std::collections::BTreeMap<String, i64>> =
                serde_json::from_slice(&std::fs::read(inputs)?)?;
            for x in args {
                println!(
                    "{}",
                    discover::generalize::value(&f, &x).ok_or("undefined")?
                )
            }
        }
        Command::Recover { input, out } => {
            let experiment = serde_json::from_slice(&std::fs::read(input)?)?;
            let (results, summary) = discover::generalize::quadratic::run(&experiment)?;
            results.export(&out)?;
            println!("{}", serde_json::to_string(&summary)?);
        }
        Command::Sphere { input, out } => {
            let (results, f) = discover::generalize::sphere::experiment(&Library::load(&input)?)?;
            results.export(&out)?;
            println!("{}", serde_json::to_string(&f)?);
        }
        Command::Round {
            manifest,
            out,
            grammar,
            library,
            targets,
        } => {
            let mut run: discover::engine::Run = serde_json::from_slice(&std::fs::read(manifest)?)?;
            let mut lib = Library::default();
            for r in std::mem::take(&mut run.snapshot) {
                lib.insert(r)?
            }
            if let Some(file) = library {
                for r in Library::load(&file)?.records {
                    lib.insert(r)?
                }
            }
            if let Some(file) = grammar {
                let spec = serde_json::from_slice(&std::fs::read(file)?)?;
                run.queue.extend(discover::evaluate::generate(&spec, &lib)?);
            }
            if let Some(path) = targets {
                #[derive(serde::Deserialize)]
                struct Input {
                    variables: Vec<String>,
                    assumptions: Vec<String>,
                    goal: String,
                }
                let items: Vec<Input> = serde_json::from_slice(&std::fs::read(path)?)?;
                for item in items {
                    let problem = verify::Problem {
                        variables: item.variables,
                        assumptions: item
                            .assumptions
                            .iter()
                            .map(|s| expr::parse_relation(s))
                            .collect::<std::result::Result<_, _>>()?,
                        goal: expr::parse_relation(&item.goal)?,
                    };
                    run.queue.push(discover::engine::Job {
                        generator: "external".into(),
                        parents: vec![],
                        source: expr::logic::Statement::from(&problem).into(),
                    });
                }
            }
            run.snapshot = lib.records;
            discover::evaluate::round(&out, run)?
        }
        Command::Start { manifest, out } => {
            discover::engine::start(&out, &serde_json::from_slice(&std::fs::read(manifest)?)?)?
        }
        Command::Resume { run, limit, out } => {
            discover::engine::resume(&run, limit)?.export(&out)?
        }
        Command::Import { input, out } => migration::import(&input, &out)?,
        Command::Replay { file } => {
            let lib = Library::load(&file)?;
            let mut counts = std::collections::BTreeMap::new();
            for r in lib.records {
                *counts.entry(format!("{:?}", r.level)).or_insert(0usize) += 1
            }
            println!("{}", serde_json::to_string(&counts)?)
        }
        Command::Export { file, out } => Library::load(&file)?.export(&out)?,
        Command::Audit { input, archive } => {
            let tmp = archive.with_file_name(format!("audit-{}", std::process::id()));
            migration::import(&input, &tmp)?;
            for f in ["audit.jsonl", "records.jsonl"] {
                if std::fs::read(tmp.join(f))? != std::fs::read(archive.join(f))? {
                    return Err(format!("source mismatch in {f}").into());
                }
            }
            for f in ["audit.jsonl", "records.jsonl"] {
                std::fs::remove_file(tmp.join(f))?
            }
            std::fs::remove_dir(tmp)?;
        }
        Command::Compose { input, out } => {
            discover::compose::run(serde_json::from_slice(&std::fs::read(input)?)?, &out)?
        }
        Command::Screen {
            baseline_timeout,
            files,
        } => {
            let report = discover::sparse::screen_archives(&files, baseline_timeout)?;
            println!("{}", serde_json::to_string_pretty(&report)?);
        }
    }
    Ok(())
}
