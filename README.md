# GenesisDiscovery

A Rust engine for **proving** and **discovering** mathematical equations and inequalities.
The independent verifier uses only Rust. The optional [`egglog`](https://github.com/egraphs-good/egglog)
backend provides equality saturation and Datalog rules.

> See [PLAN.md](PLAN.md) for project goals, milestones and the current experiment. The archived Python v1 constants engine
> (PCF / CMF / 3F2) is on branch `legacy-python-2026-12` (commit `b68a60f`).

The [V9 experiments](tools/v9/README.md) include an offline proof bundle.
The [row index](tools/v9/CATALOG.md) separates verified series from numeric matches.

See the [V6 examples](examples/v6/README.md) for scoped proofs, algebraic matrices, real quantifier
elimination, limits, sharp bounds and independent replay.

## Core Architecture

- **Verification** uses exact rational, interval and polynomial arithmetic.
  `verify` checks ordered-field proofs (L0), scoped logic and real decision
  procedures. Each scoped proof reports the strongest checks it used.
  Polynomial continued fractions (PCF) have a separate verifier.
- **Proof search** proposes certificates. The solver, numerical libraries and
  policies have no authority to accept a claim. Replay checks the certificate
  against the expected statement.
- **Arithmetic** combines rational counterexample
  search, exact polynomial and guarded-rational elimination, pure-L0 SOS (`clarabel` SDP + Facial
  Reduction + exact rational $LDL^\top$ + high-var quadratic / chordal / $S_n$ / $C_n$ / paired
  $S_k^{\text{pair}}$ symmetry SOS), rational radical envelopes, Hölder / Cauchy-Schwarz / Titu /
  AM-GM reductions, subterm local bounding, constraint-driven homogenization, Buffalo Way,
  cooperative per-problem `--timeout` budgets, and a stateless JSON-RPC `StepEnv` for interactive
  multi-step search.
- **Symbolic discovery (`crates/discover`)** generates claims, checks evidence, reuses
  verified lemmas and recovers parameter formulas. The benchmark runner owns synthetic
  trace generation and comparison with proof suites.

## Workspace Layout

```text
crates/
  expr/      # Typed terms, scoped logic, structured objects, exact arithmetic and sign cells
  algebra/   # Exact fields, real extensions, matrix factors and polynomial reduction
  proof/     # Scoped proof DAG builder, L0 construction, root lifting and index relocation
  egraph/    # Native egglog integration, equality and order rules, proof compatibility exports
  verify/    # Independent logic, arithmetic, sign cell and counterexample replay in Rust
  prover/    # Search engine, theory registry, arithmetic actions and StepEnv JSON-RPC server
  discover/  # Symbolic generation, evidence archives, retrieval and formula recovery
  bench/     # CLI, parallel benchmark runner (rayon, <= 48 threads), and archive replay
ai/          # Optional neuro-symbolic search harness and vLLM client over StepEnv
benchmarks/  # Unified JSONL suites (Suites 0-6, 5,000 items); local *_solution.jsonl.gz are git-ignored
```

## Symbolic discovery

Build the standalone executable with
`cargo build --release -p discover --bin discovery`.
Run `target/release/discovery --help` for the archive and search commands.
Use the [isolated experiments](docs/HISTORY.md#3-symbolic-discovery-progress-p0p5) for evaluation.
Their launcher requires Linux Landlock ABI 3 or later on x86-64 or AArch64.
It stops if the search process can read the proof suites.
A direct invocation of the executable does not set up this sandbox.

The `enumerate` command uses simultaneous variable permutations and checked
certificate transport by default. `--mode raw`, `--mode orbit` and
`--mode legacy` provide comparison runs. The `sparse` command searches for
bounds on three nonnegative reals of sum three. The `refine` command tests
moment corrections to a supplied gap. Run the [P4 experiments](docs/HISTORY.md#3-symbolic-discovery-progress-p0p5)
with `python3 -B tools/discovery_p4.py results/discovery/new-run`.
Use a fresh directory. Finish Cargo builds and tests before starting a run.

## V6 benchmark

The [validation record](docs/HISTORY.md#2-benchmark-validation-v6) covers seven suites with
5,000 inputs. The engine proved 3,529 statements and disproved 377.
It left 1,094 unknown. These include 42 checked domain failures. Replay checks
proofs and counterexamples separately from domain failures.

## Evidence Levels

Every result has one evidence level. The kernel profile is a separate field.

| Level | Meaning |
| --- | --- |
| `proved` | The verifier accepted a proof of the claim. |
| `disproved` | The verifier accepted a counterexample or a disproof. |
| `numeric` | A numerical calculation supports the claim at the stated precision. |
| `known` | An exact certificate relates the claim to a known entry. |
| `checked` | The specified check completed, such as a literature search. |
| `unknown` | The run established neither a proof nor a disproof. |

## Expressions and proof search

Scalar input supports `sum(a,b,c)`, `prod(a,b,c)`, `mean(a,b,c)`, `square(x)` and
`root(x,k)`. The degree k can be an integer literal from 2 to 8 or a product of
two such integers. For example, the engine can check a 32nd root with a fourth
root followed by an eighth root. These forms expand into the existing AST. Aggregates require at least one argument. Roots use the nonnegative real branch.
Each root needs a proof that its argument is nonnegative. For example, under
`x >= 0`, the prover can check `root(x,5)^5 = x`. Finite lists do not quantify over
arbitrary dimensions. A parsed expression can still have an unknown proof status.

For interval evaluation, a power exponent must reduce to a single rational p/q
with |p| at most 256 and q at most 256. A rational assignment can give this
value even when the exponent is a variable. For a proof, `fixed_power_goal`
uses explicit equality assumptions to replace fixed parameters. The verifier
repeats this substitution on the original statement. A general real exponent
can still require a proof outside the algebraic rules.

`BaselineStrategy::solve_traced` records attempts in the top-level proof portfolio.
`step_env::Reduction` binds an action to its parent and children. Composition checks
each child under its own assumptions and replays the result on the parent.
`Problem::check_proof` returns a read-only pair of statement and certificate.
The same interface is available for `PcfGoal`. Check certificates again after loading.

### V6 search and diagnostics

The [engine](crates/prover/src/engine.rs) owns one traversal for logic,
arithmetic and transformations. Use `engine::evaluate` to inspect all outcomes.
Use `engine::prove` to request a scoped proof. Use `Strategy::solve` to request
L0 arithmetic proofs. `Strategy::decide` can also return sign partitions.
Extend the input language through `Lower`. Register a `Theory` with `Registry`
to add actions. See the [module test](crates/prover/tests/modules.rs) and the
[built-in groups](crates/prover/src/search/theories.rs).

Scoped certificates now use version 2. Regenerate old scoped certificates from
their sources. See the [format and replay guide](examples/v6/README.md).

Suite rows include search counters, certificate size, bound attainment and optional
domain evidence. A row with reason `undefined_at_witness` has a point that satisfies
the assumptions and makes a required operation undefined. Its evidence stays
`unknown`. Run `audit_unknown` to check each such point against the source JSONL.
For proved bounds, `attained: false` means that no exact witness was saved.

The process reads `V6_DISABLE` once. Set it before starting the program.
Use `V6_DISABLE=all` to disable optional reductions and repair. To test one feature,
set the variable to a comma-separated list of `planner`, `exact`, `boxes`, `ideal`,
`newton`, `roots`, `scale`, `multiplier`, `split`, `bridge`, `transform` or `repair`.
Domain and certificate checks stay active. The `trace_search --planner-only` example
reads proof goals from standard input and prints JSONL search statistics.
See [Quick Start](#quick-start) for the suite commands.

## Quick Start

Requires Rust (`rustc` / `cargo`) and `libopenblas-dev` (for `prover`'s `clarabel` SDP backend;
`verify` has zero C dependencies).

```sh
export PATH="$HOME/.cargo/bin:$PATH"

# Build, lint, and test
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --release --workspace

# Inspect expression forms in all seven suites without solving
cargo run --release -p bench -- suites benchmarks

# Solve and replay all seven suites with a 60-second cooperative per-problem budget.
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cargo run --release -p bench -- suites benchmarks --threads 32 --timeout 60 --out-dir results/suites

# Classify unknown real statements from this run.
cargo run --release -p bench --example audit_unknown -- benchmarks results/suites

# Match the saved results to the input statements and replay two archives.
python3 -B tools/audit_sources.py benchmarks results/suites --profiles
cargo run --release -p bench -- replay results/suites/suite6_lips_solution.jsonl.gz
cargo run --release -p bench -- pcf-replay results/suites/suite3_constants_solution.jsonl.gz
```

The `suites` command checks variable declarations and the scope of the bound
parameter C. For each real problem it tries up to 64 rational assignments. One
assignment must allow interval evaluation of both sides of all assumptions and
the goal. The probe checks evaluation only. It does not test whether the
assumptions hold. The command lists failures in `probe_failures` and returns
a failure status if a probe fails. PCF tasks use their own structured goals.
With `--out-dir`, each `*_rows.jsonl` file contains one result per input.
Only proved and disproved results have certificates.

The audit reads the input statements and their result IDs. It does not use
reference answers. The feature counts can overlap. Each unknown real statement
has one stage in a separate diagnostic path. This path checks task type, absolute
values, exponents, root lifting, denominator guards, and polynomial conversion.
It compares the goal size with the default SOS limits. A stage does not identify
the cause of a search failure. A small goal can still require a large proof.

### Reuse a proof or inspect a search

Use `prover::session::SearchSession` for related goals. The session accepts
a stored fact only when the variables and ordered assumptions match. Use
`solve_action` to solve the children of a `StepAction` and check the combined
proof. Each call to `BaselineStrategy::solve` starts a new session.

For a real proof goal, send one JSON object per line. The trace reports
microseconds per tactic. It includes time spent on recursive calls. The
SOS counters record size limits, missing denominator guards, solver failures,
and failures to recover an exact certificate. Multiple events can occur in
one attempt. Each returned proof or counterexample passes independent replay.

```sh
echo '{"id":"demo","variables":["a","b","c","x"],"assumptions":["a*x^2+b*x+c=0"],"goal":"b^2-4*a*c>=0"}' |
  cargo run --release -p bench --example trace_search
```

### Compare benchmark runs

Run `python3 -B tools/compare_runs.py BEFORE AFTER` on two complete suite
directories. It checks the task and evidence for each input. It fails if a
result changes to unknown or the two runs disagree on a conclusion.
Use `tools/profile_tail.py` with the same baseline directory on both builds
to compare a fixed set of slow tasks. These timings include process startup.

See [PLAN.md](PLAN.md) for architecture and experiment results, and
[AGENTS.md](AGENTS.md) for engineering rules.

## License

MIT. See [LICENSE](LICENSE).
