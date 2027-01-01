# V7 experiment record

Run from the repository root. The Rust executable has no formula-bank input.
The Python tools manage the external reference, sandbox, scoring and secondary
checks. [Proof ledger](PROOFS.md) maps every class ID to its argument.
The main plan records open acceptance conditions.

## Reproduce

Use a clean output path. The commands below use the CPUs of the recorded
machine. Change the affinity on another host. Landlock ABI 3 or later is
required for the isolated runs. Use Python without `-O` to retain assertions.

```sh
set -eu
export PATH="$HOME/.cargo/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 CARGO_BUILD_JOBS=8 RAYON_NUM_THREADS=4
D="$PWD/results/discovery/v7-repeat"
mkdir "$D"
RM=$(mktemp -d)
git clone https://github.com/RamanujanMachine/RamanujanMachine.git "$RM"
git -C "$RM" checkout --detach 6f8198f578b961ff78c1e5fa61ee23c1f92813db
for env in py py2; do
  uv venv --python 3.10.14 "$D/$env"
  uv pip install --python "$D/$env/bin/python" -r tools/v7/requirements.txt
done
PY="$D/py/bin/python"
cargo build --release -p discover --bin v7 --bin v7check
cargo test --release --workspace
"$PY" -B tools/v7/measure.py "$RM" "$D/one" --cores 12 > "$D/one.log"
"$D/py2/bin/python" -B tools/v7/measure.py "$RM" "$D/eight" --cores 20,21,22,23,24,25,26,27 > "$D/eight.log"
"$PY" -B tools/v7/library.py > "$D/library.jsonl"
"$PY" -B tools/v7/holdout.py "$D/holdout.json"
sha256sum "$D"/{library.jsonl,holdout.json} tools/v7/*.py crates/discover/src/bin/v7/*.rs target/release/v7 > "$D/freeze.sha256"
timeout 120 taskset -c 12 python3 -B tools/v7/blind.py "$D/holdout" --modes factor --workers 1
"$PY" -B tools/v7/holdout.py "$D/holdout.json" "$D/holdout" > "$D/holdout-score.json"
(time timeout 77.059 taskset -c 12 python3 -B tools/v7/blind.py "$D/quality" --workers 1 --modes d1 d2 cubic wide --cases e pi zeta3) > "$D/quality.log" 2>&1
python3 -B tools/v7/blind.py "$D/final" --workers 4 --modes d0 brute d1 d2 d3 cubic wide gd plain factor
"$PY" -B tools/v7/audit.py "$D/final" "$D/library.jsonl" > "$D/final-audit.log"
target/release/v7check "$D/final/classes.json" > "$D/tails.jsonl"
"$PY" -B tools/v7/transport.py "$D/final/classes.json" > "$D/transport-final.jsonl"
target/release/v7check links "$D/transport-final.jsonl" > "$D/links-final.jsonl"
"$PY" -B tools/v7/closure.py "$D/final/classes.json" > "$D/all-links.jsonl"
target/release/v7check links "$D/all-links.jsonl" > "$D/all-checked.jsonl"
"$PY" -B tools/v7/zeta3.py > "$D/zeta3.log"
"$PY" -B tools/v7/controls.py > "$D/controls.log"
python3 -B tools/v7/ablate.py "$D/ablation" > "$D/ablation.jsonl"
"$PY" -B tools/v7/report.py "$D" > "$D/inverse-report.json"
```

The recorded root is `results/discovery/v7/`. Its raw logs and binary copies
are ignored by Git. RM ran from an external checkout. SymPy 1.14 failed on
`with_metaclass`. The working environment used SymPy 1.8, NumPy 1.23.5
and mpmath 1.2.1. The lock file lists all installed packages. The original
runs used separate virtual environments on the same machine and disjoint
CPU sets. The machine was shared. Trial zero is warm-up. No application
cache survived across cases. Each timed process has an 1800 s timeout.
The clock includes launch, imports, table construction, search, refinement,
output and the common sorted JSONL conversion. RM also prints its default
Unicode output. Rust logs machine-readable counts. The comparison measures
the complete scripts including that output asymmetry. It excludes compilation,
environment setup, post-run scoring, proof generation and literature review.

## Search and verification

- The scripts in RM set 32 terms and a 10-place truncated key. The e and
  ζ(3) searches use integers. The π search uses binary64. The script consumes
  one extra B per complete NumPy chunk before it breaks. For this commit the
  omitted zero-based indices are 4056 and 8113. D1 mirrors this behavior.
  It tests 4,500, 3,618,536 and 101,180 pairs after zero-term checks.
  RM checks 100 significant digits at 1,000 terms. Its context is twice
  the configured 2,000 digits. Rust uses integer continuants and fixed-point
  target intervals with extra guard digits. Its bounded fast table key
  falls back to the full constant near a truncation boundary. Multi-entry
  buckets preserve collisions. No Bloom false positives need refinement.
  The stages use different arithmetic and table layouts. Matched output
  does not imply equal intermediate candidate counts.
- The first timed binary has SHA-256
  `e4d70e112a9559fffac92fb0e88732e0b448e7a00b0582bf5066fed0506f4946`.
  Its sources are in `timed-source/`. The later executable uses i128
  polynomial evaluation to prevent overflow at large sixth-degree terms
  in the wider cubic search. The D1 refinement trace in
  `check-cubic/steps.log` has only multipliers −1 and −4, within i64 at
  n=999. All three D1 result files match the later executable byte for
  byte. The later executable has a separate ablation measurement.
- D0 compares exact deep evaluation of 100,800 primitive pairs per target
  against key lookup. D2 uses both signs on linear and quadratic coefficients
  up to 6. The wide case uses bounds 12, 10 and 20 for A, B and the transform.
  D3 takes A=un²+vn+w with u=1..12, v=−4..16, w=−2..12 and
  B=n³(in+j) with i,j=−8..8. Cubic takes (2n+1)(un(n+1)+v)
  and wn⁶ with u=1..24, v=−12..12, w=−24..24. Both have transform bound 20.
  A zero B at steps 1..31 excludes a terminating candidate. Search misses
  from slow convergence remain possible. `V7_EXACT=1` bypasses guarded
  keys on the integer path. `V7_FAST=1` is exploratory only.
- Factor uses A=3n²+un+v, u,v=1..16 and
  B=−(2n+h)(n+i)(n+j)(n+k), −3≤h≤6, 0≤i≤j≤k≤4.
  The transform bound is 20. It tests 62,464 pairs per target at 128 terms,
  then uses the same deep comparison. The source bank comes from table 5.
  The printed partial numerators determine the first row's index shift.
  The original freeze includes the eight feasible rows, time cap, scripts,
  sources and binary. See `holdout-freeze.sha256`, `holdout-source/`,
  `holdout-bin` and `holdout-budget.txt`. This is a literature-guided
  test of a new domain. The two targets and domain were selected with
  knowledge of the table. The search process cannot read the bank.
- Blind runs start in empty directories. Landlock denies reads of repository
  data, tools and historical results. Each successful case has a manifest
  and SHA-256. Restarting the same invocation checks these hashes and
  resumes at case boundaries. A changed binary requires a new run root.
- GD uses the line grids, index convention and bounds of table 6. A backward
  derivative sweep differentiates the absolute residual. The chosen settings
  use 48 cycles of four capped gradient steps (cap 0.8) and inverse-square
  repulsion (displacement cap 1.25), then 64 alternating steps (cap 0.25,
  integer attraction 0.35). The deterministic grids have no random seed.
  The authors did not supply these step sizes. The initial strength 0.0005
  failed for e. Trials 0.005, 0.01, 0.05, 0.1, 0.5, 1 and 2 are archived.
  The final launcher selects 0.5. The additional π table 1 test searches
  A=xn+y, B=n² against 4/π. It is separate from figure 4.
- Constant calculations use the exponential series, Machin's arctangent
  formula, twice atanh(1/3), π²/6, the alternating central-binomial series
  for ζ(3) and the Euler transform for G. A signed 24-digit guard and
  conservative rounding radius protect the final integer comparison.
  The independent check uses reverse integer recurrence and mpmath at
  630 digits. The Rust check compares both parities through depth 4,096.
  See the proof ledger for the separate rigorous interval calculation.

## Interpretation

There are 505 records including repeated methods and controls. They reduce
to 63 normalized tails. Polynomial matrix links give 17 connected components.
These counts are relative to the tested transformations. They do not prove
inequivalence under every possible transformation. The 32-row regression
bank includes derived moment instances and slow controls. It is not a set of
32 independently sourced publications. Its direct-domain score is 10/10,
with 10/32 total coverage. The eight holdout tails give two components.
Both were recovered. A component can overlap the pilot through a different
tail. The sample is too small to infer a population-wide discovery rate.

For the quality comparison use the single-core cap of 77.059 s, fixed from
the official median. Official round 3 finished in 75.941 s. All official
rounds return the same set. Rust ran D1, D2, cubic and wide from empty output
directories in 35.120 s. The domains differ by design. Only e, π and ζ(3)
count. Depth is the first of two adjacent levels with relative error at most
10^−100 **after inversion to the constant**. Cost sums coefficient magnitude
bit lengths plus one per negative sign, including the transform. It excludes
syntax and is a proxy for coefficient size. The report lists every group.

| Target | Official groups | Extended groups | Best depth, official → extended | Cost of fastest, official → extended | Lowest cost |
| --- | ---: | ---: | ---: | ---: | ---: |
| e | 3 | 3 | 29 → 27 | 11 → 21 | 6 |
| π | 2 | 2 | 128 → 128 | 20 → 20 | 8 |
| ζ(3) | 2 | 3 | 32 → 32 | 26 → 26 | 20 |

The extra group is ID 61, already in the paper. It needs 166 steps and
27 coefficient bits. The faster e row has A=4n+10, B=1 and transform
(3−e)/(7e−19). It skips two terms in the ID 4 expansion. Its asymptotic
rate is unchanged. The π even contraction in `controls.py` goes from 130
to 65 steps on the unshifted reference, with two original layers per step.
Neither transformation counts as a new group. A separate negative test
checks that A=6n+3 and B=3n² gives 6√3/π. The Brouncker control still has
absolute error 0.00009999000075 at depth 10,000.

## Follow-up checks

The later sweep adds sorted keys, forward differences and batch widths
8, 32, 64 and 128. Each variant runs one warm-up and three measured
trials. All normalized bytes must match before a trial is retained.
The independent-prefix pass uses D0 tails, b0 and b1 in [−2,2],
a1 in {−2,−1,1,2} and transform bound 6. It checks the original and
folded transforms separately. Its eight outputs are duplicates of D0.
They are excluded from the fixed 505-row archive. The shard index is
the zero-based denominator coefficient position modulo the shard count.
The following checks use the same variables as the preceding commands.

```sh
python3 -B tools/v7/blind.py "$D/prefix" --modes prefix
python3 -B tools/v7/shards.py "$D/shards" d1 pi --stop-after 2
python3 -B tools/v7/shards.py "$D/shards" d1 pi
cmp "$D/shards/hits.jsonl" "$D/final/d1-pi/hits.jsonl"
python3 -B tools/v7/ablate.py "$D/sweep" > "$D/sweep.jsonl"
cargo test --release -p discover --bin v7check reduction_paths_agree -- --nocapture
```

At 256 layers the one-shot ζ(3) check took 0.440 ms for delayed
reduction and 56.790 ms for rational reduction at every layer.
These are isolated reverse-recurrence measurements. The recorded
`ablation.jsonl` predates the block sweep. `sweep.jsonl` contains the
extended configuration. Use `report-final.json` for the archived
quality comparison. Its parsed data match `inverse-report.json`.
