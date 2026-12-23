# GenesisDiscovery

A pure-Rust engine for **proving** and **discovering** mathematical equations and inequalities,
with an independent L0 verifier. The optional [`egglog`](https://github.com/egraphs-good/egglog)
backend provides equality saturation and Datalog rules.

> See [PLAN.md](PLAN.md) for the Rust migration and measurements. The archived Python v1 constants engine
> (PCF / CMF / 3F2) is on branch `legacy-python-2026-12` (commit `b68a60f`).

## Core Architecture

- **Minimal Trusted Kernel (`crates/verify`)**: 100% pure Rust with zero C dependencies and zero
  FFI. It replays L0 DAG proof certificates built from ordered-field axioms, $x^2 \ge 0$, exact
  `BigRational` / interval / polynomial arithmetic, denominator well-definedness guards
  ($Q \neq 0$), `RadicalLift`, `Homogenize` (with origin check), and `CaseSplitCert`.
- **Strict `prover` / `verify` Separation**: `prover` (including `clarabel` SDP, heuristics,
  and future AI models) is untrusted. Every `proved` or `disproved` result must pass independent
  replay in `verify`. A rejected certificate cannot establish a result.
- **Pure-Symbolic Proving Engine (`crates/prover`)**: combines exact-snapped counterexample
  search, exact polynomial and guarded-rational elimination, pure-L0 SOS (`clarabel` SDP + Facial
  Reduction + exact rational $LDL^\top$ + high-var quadratic / chordal / $S_n$ / $C_n$ / paired
  $S_k^{\text{pair}}$ symmetry SOS), rational radical envelopes, Hölder / Cauchy-Schwarz / Titu /
  AM-GM reductions, subterm local bounding, constraint-driven homogenization, Buffalo Way,
  cooperative per-problem `--timeout` budgets, and a stateless JSON-RPC `StepEnv` for interactive
  multi-step search.
- **Leak-Free Mathematical Discovery (`crates/discover`)**: operates with zero benchmark access.
  Includes reusable L1 lemma discovery (`l1.rs`), parametric sharp-constant discovery
  (`parametric.rs`), evolutionary Conjecture-Refutation + multi-zero SOS synthesis (`evo.rs`),
  and zero-leakage forward-wrapped synthetic trace generation (`synth_data.rs`).

## Workspace Layout

```text
crates/
  expr/      # Safe AST (no eval), parser, canonical printing, BigRational, rational intervals, sparse polynomials
  algebra/   # Exact linear algebra, polynomial reduction, Newton support and Bernstein coefficients
  proof/     # Certificate construction, root lifting, index relocation and exact elimination
  egraph/    # Native egglog integration, equality and order rules, proof compatibility exports
  verify/    # 100% pure-Rust minimal trusted L0 DAG certificate & counterexample verifier
  prover/    # Untrusted pure-symbolic solver, Strategy trait, and StepEnv JSON-RPC server
  discover/  # Leak-free L1 lemma, parametric sharp-constant, evolutionary, and synthetic data engines
  bench/     # CLI, parallel benchmark runner (rayon, <= 48 threads), and independent L0 replay
ai/          # Optional neuro-symbolic search harness and vLLM client over StepEnv
benchmarks/  # Unified JSONL suites (Suites 0-6, 5,000 items); local *_solution.jsonl.gz are git-ignored
```

## V5 benchmark

The [V5 results](PLAN.md#4-v5-proof-engine) cover 5,000 inputs. The engine proved
3,496 statements, disproved 377 and left 1,127 unknown. All 3,873 certificates
passed independent replay. The 40-thread baseline gained 60 proofs with no losses.
The 42 verified domain violations remain in the unknown group.

## Archived V4 Benchmark Results (5,000 Items)

All 5,000 input records passed validation with zero parse errors and zero
interval-probe failures. Every solved item below carries a locally generated certificate in
`benchmarks/*_solution.jsonl.gz` (git-ignored) that passes 100% independent replay through
`crates/verify` with **0 false proofs** (`--timeout 60`, 32 threads).

| Suite | Description | Problems | Pure Symbolic Solved |
| --- | --- | ---: | ---: |
| **Suite 0** | Soundness & Counterexample Traps | 300 | 295 disproved (98.3%) |
| **Suite 1** | Algebraic Identities & Equivalence | 300 | 300 proved (100.0%) |
| **Suite 2** | Competition Inequalities (IneqMath) | 1,850 | 1,356 proved (73.3%) |
| **Suite 3** | Constants & Polynomial Continued Fractions | 400 | 320 proved + 80 disproved (100.0%) |
| **Suite 4** | National & International Olympiad Inequalities (incl. Bottema) | 800 | 619 proved (77.4%) + 2 disproved |
| **Suite 5** | Research-Level & Literature Inequalities | 800 | 553 proved (69.1%) |
| **Suite 6** | LIPS (`lips_iclr2025`: 161, 110 proved) + `567NEQ` PDF originals (`567_neq_pdf`: 389, 177 proved) | 550 | 287 proved (52.2%) |
| **Total** | **All Suites (0–6)** | **5,000** | **3,812 verified (3,435 proved + 377 disproved, 76.2%)** |

## Evidence Levels

Every result carries exactly one mutually exclusive evidence level:
- `proved`: exact L0 DAG certificate replayed by `verify`.
- `disproved`: exact rational or rational-interval counterexample replayed by `verify`.
- `numeric`: numerical evidence at stated precision (not a proof).
- `known`: exact equivalence certificate to a known entry.
- `checked`: literature search completed (records sources; not a proof).
- `unknown`: neither proved nor disproved within budget.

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

### V5 fallback and diagnostics

The planner tries bounded algebraic reductions after the main portfolio. It shares
polynomial views within a problem and checks each composed proof against the parent.
The trusted kernel still accepts only the original proof rules.

Suite rows include search counters, certificate size, bound attainment and optional
domain evidence. A row with reason `undefined_at_witness` has a point that satisfies
the assumptions and makes a required operation undefined. Its evidence stays
`unknown`. Run `audit_unknown` to check each such point against the source JSONL.
For proved bounds, `attained: false` means that no exact witness was saved.

Use `V5_DISABLE=all` for the legacy search and repair schedule. To test one feature,
set the variable to a comma-separated list of `planner`, `exact`, `boxes`, `ideal`,
`newton`, `roots`, `scale`, `multiplier`, `split`, `bridge`, `transform` or `repair`.
Domain and certificate checks stay active. The `trace_search --planner-only` example
reads proof goals from standard input and prints JSONL search statistics.
See [the V5 plan](PLAN.md#4-v5-proof-engine) for comparison and ablation commands.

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

# Replay one archived file
cargo run --release -p bench -- replay benchmarks/suite6_lips_solution.jsonl.gz
cargo run --release -p bench -- pcf-replay benchmarks/suite3_constants_solution.jsonl.gz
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

The `suites` command uses each solver's internal budgets. The comparison script
adds a 20-second process limit per row. To reproduce a paired run, save the old
and new release binaries as `results/v3/before/bench` and `results/v3/after/bench`.
Run `python tools/suite_compare.py before`, then `after` and `report` with the same
script. Set `SUITE_RESULTS` to change the parent directory. The script records
the input and executable digests, exact results, timeouts and process errors.
Use `retry` to run the new binary again on timed-out rows with a 60-second limit.
The script saves those results separately in `longer/`.

See [PLAN.md](PLAN.md) for architecture, milestones, and experiment results, and
[AGENTS.md](AGENTS.md) for engineering rules.

## License

MIT. See [LICENSE](LICENSE).
