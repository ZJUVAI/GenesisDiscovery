# Lean solver prototype

The Linux prototype uses Lean 4.37.1 and [leanprover/sos](https://github.com/leanprover/sos/tree/8ba6c3434b3943527947a60c2d1d15a54dc142e5).
Use the Mathlib and CSDP versions pinned by that revision. The Rust comparison
uses the release build in this repository. Each program uses one solver process by default.

## Reproduce the pilot

Run the commands from the repository root. The first command loads the environment
on the development machine. On another machine, install Lean, BLAS, and LAPACK.
Check out the SOS revision above. Run `lake exe cache get` and `lake build SOS`
in that checkout. Set `SOS_DIR` to its absolute path and add Lean to `PATH`.

```bash
source /data/user/lean-genesis-tools/setup
mkdir -p results/lean-pilot
cargo build --release -p bench --example lean_pilot
bash lean-prototype/discover.sh
python lean-prototype/grid.py
python lean-prototype/small.py
python lean-prototype/report.py
```

Match rows in `results/lean-pilot/paired.csv` by suite, mode, and ID.
Suite 0 in this file contains generated quadratics. Mode 0 runs the strategy
portfolio. Mode 1 runs only the sum of squares (SOS) solver. Keep `timeout`
and `failed` separate. Neither status counts as a proof.

## Sampling and timing

- In file order, select the first 20 translatable proof tasks in Suite 1 and
  the first 20 translatable polynomial inequality proof tasks in Suite 4.
  Run the latter 20 again with direct SOS. Do not add the two scores.
  The sample is small and covers a narrow range of problems.
- Rust parses each problem with `expr` and renames variables by position.
  Domain restrictions on assumptions become premises. Denominator and root
  conditions in the goal become additional proof obligations. The translator
  supports the real expressions needed for this pilot. Strategy selection
  does not use reference answers.
- Run Lean with `lean -j1`. Measure tactic time from the prepared goal to a
  closed proof term. Measure `Kernel.check` and the type comparison with the
  original goal separately. Each command has 4 seconds from START, including
  statement processing and checking. Record a timeout as 4000 ms. Set a limit
  of 220000 heartbeats. Exclude startup and imports.
- Rust calls `BaselineStrategy` or `prove_inequality_sos`. Search time includes
  internal checks. Time one more call to `verify_proof` separately. Rust has
  no extra hard timeout. The two checkers give different guarantees. This
  pilot predates repairs to the Rust verifier found during review.
- For discovery, enumerate 1 ≤ a ≤ b ≤ 16. For integer points 1 ≤ x,y ≤ 32,
  take the minimum of floor((a x² + b y²)/(xy)) as c. Run compiled Lean and
  Rust eight times. Discard the first run and report the median. Compare
  each candidate with floor(sqrt(4ab)). Use SOS in each system to prove
  a x² + b y² ≥ c xy for all real x and y. This test covers one template.
- Lean uses CSDP. Rust uses Clarabel. Strategies and proof formats also differ.
  The times cannot isolate the effect of the programming language.

## Strategy comparison on 300 problems

Set up the environment and build the Rust example as above. The extended
version also needs the Mathlib module `MeanInequalities`. Run from the repository root.

```bash
(cd "$SOS_DIR" && lake exe cache get Mathlib.Analysis.MeanInequalities)
bash lean-prototype/build.sh
bash lean-prototype/check.sh lean-prototype/Tests.lean
WORKERS=32 CHUNK=4 python lean-prototype/compare.py rust old new report
bash lean-prototype/check.sh results/lean-pilot/Replay.lean
```

- Sample 100 proof tasks each from Suites 2, 4, and 5. Remove duplicates by
  assumption and goal text. Exclude the 60 earlier Suite 4 samples. See
  `compare.py` for the seed. The results apply only to the sampled statements,
  which include auxiliary lemmas and fixed-dimension instances.
- Allow 15 seconds per problem. Start Rust timing at process launch. Start
  Lean timing at START, after imports. Both Lean versions have a limit of
  220000 heartbeats. Strategy unit tests have a higher limit. Include
  unsupported inputs in the denominator.
- The extended translator accepts absolute values and some rational powers.
  For inputs supported by both versions, the script checks that the statements
  agree. The tactics in `Genesis.lean` cover part of the Rust strategy set.
  SOS still uses CSDP. The prototype receives no hints from Rust search.
- See `strategies.csv` for individual results and `strategies.md` for totals.
  Median times include only problems solved by Rust and the extended Lean
  version. The union of two runs uses extra time. For problems solved only by
  the extended version, `Replay.lean` repeats the search and lists the axioms.
  It does not load the original proof terms.
- This development sample cannot isolate the effect of one tactic. Strategy
  choice, input coverage, process count, and the solver can all affect scores.
