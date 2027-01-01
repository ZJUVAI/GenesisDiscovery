# V7 audit response and reproduction

The portable archive contains the independent audit under `revision/audit/`,
the full workspace source under `original/`, the previous evidence ZIP,
the prior proof evidence under `replay/`, and this run under `revision/`.
In the development tree the last two directories are
`results/discovery/v7-replay/` and `results/discovery/v7-audit/`.
Read [the proof](ANALYSIS.md) and [prior rules](../replay/README.md) in
`tools/v7/revision/` and `tools/v7/replay/`. No priority claim is made.

## First check

Extract the package into an empty directory. Run `bash check.sh` there.
The command verifies the manifest and builds with vendored Rust sources and
the locked reduced workspace. It runs the Rust regression tests and searches
the three complete coefficient boxes, the central-binomial π box and the
logarithm grid. It compares the raw results and the candidate sets with
the archives. It also replays the two original proof streams, the anonymous
claims and the two modular certificates. It checks rejection of the original
empty case. Use Rust 2024, Python 3, Bash and GNU coreutils. No Python
package installation is needed for this check.

The following additional commands use the Python environment in the
[original guide](../README.md) and the pinned dependencies in
`tools/v7/requirements.txt`. Use a fresh output directory for new timings.
Obtain the external official checkout separately. No license for distributing
that checkout was found. The portable build omits the unrelated solver and
its system libraries. To reproduce the timed Rust source exactly, make
a separate copy of the package, replace only the copy's
`crates/discover/src/bin/v7/` with `revision/one/source/`, and compile with
the flags in `revision/one/freeze.json`. The packaged timed binary is also
available there as `v7`. Use the final tree for the other tests.

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 CARGO_BUILD_JOBS=8 RAYON_NUM_THREADS=1
python3 -B tools/v7/revision/summary.py
python3 -B tools/v7/revision/negative.py revision/grid
python3 -B tools/v7/revision/blind_score.py revision/anonymous
D="$PWD/results/discovery/new-audit"
mkdir "$D"
RM=/path/to/RamanujanMachine
git -C "$RM" checkout --detach 6f8198f578b961ff78c1e5fa61ee23c1f92813db
cargo rustc --release -p discover --bin v7 -- -C target-cpu=native
python3 -B tools/v7/revision/paired.py "$RM" "$D/one" 12 >"$D/one.log"
python3 -B tools/v7/revision/paired.py "$RM" "$D/eight" 20,21,22,23,24,25,26,27 >"$D/eight.log"
bash tools/v7/revision/domain.sh "$D/domain" "$RM" >"$D/domain.log"
python3 -B tools/v7/revision/accuracy.py "$D" >"$D/accuracy.jsonl"
python3 -B tools/v7/revision/ablate.py "$D/ablate" >"$D/ablate.log"
taskset -c 7 python3 -B tools/v7/revision/blind.py "$D/anonymous"
python3 -B tools/v7/revision/bind.py "$D/anonymous" replay/complete replay/grid
target/release/examples/v7_replay "$D/anonymous/"{claims,proof}.json >"$D/anonymous/replayed.jsonl"
bash tools/v7/revision/quality.sh "$D/quality"
python3 -B tools/v7/revision/modular.py "$D/quality/hybrid/binomial-pi" "$D/modular" >"$D/modular.log"
target/release/examples/v7_replay "$D/modular/"{claims,proof}.json >"$D/modular/replayed.jsonl"
python3 -B tools/v7/revision/cost.py "$D" 30 >"$D/cost.log"
python3 -B tools/v7/revision/reverse_cost.py "$D" 30 >"$D/reverse.log"
bash tools/v7/revision/official_limit.sh "$D/official" "$RM"
```

The last command can exceed the cap. Keep that failure. The search sandbox
requires Linux Landlock ABI 3 or later. The named CPU IDs reflect the test
host. The two recorded suites overlapped on disjoint CPU sets. Use the
recorded CPU limits and note other machine activity in comparisons.
The driver sets a 4 GiB address-space cap per process. All native library
thread counts are one. The Rayon limit equals the CPU count. The Python
EfficientGCFEnumerator uses one thread even with eight CPUs available.
The governor was powersave. It was not changed.

## Audit issues 1 and 2. Isolation and failure behavior

The prior logarithm grid is a family regression. Its search condition
determines its labels. The two controls and 28 other parameters still pass.
The old 27 proof failures remain in `replay/grid/initial-failure.jsonl`.
The new grid score requires 30 distinct expected and actual records, with
identical sets. The reference order defines the claims. The final check
verifies the IDs, values and levels against that independent list. The
CLI rejects empty, repeated and unproved claims, and produces no partial
success stream. The library can still return unknown for analysis. See
`negative.log` for the 23 positive and negative subprocess checks.

The new run freezes six shuffled inputs, 19 reference equations, executable,
source, scoring code, 180 s per case, 128 and 1000 terms, 100 significant
digits and a Möbius coefficient bound of 20 before opening the search.
The reference generator uses 660-digit arithmetic and checks feasibility
by backward evaluation at depths 998 and 999. The child receives a
600-place decimal truncation of 1/(C+d) on standard input with d randomly
chosen from 1,2. It receives no names or coefficients. Landlock denies
the reference set, results tree, sources and benchmarks. Three common
coefficient domains and a complete independent Möbius search apply to
every input. They test 547,200, 194,688 and 67,200 polynomial pairs
per input. Every output is sealed before scoring. Reference sources and
proofs are those of the 17 earlier anchors plus the k=3,4 logarithms.
This is a new anonymous input protocol on known families. It does not
establish generalization to unseen mathematical families.

| Target | Recovered / eligible | All returned |
|---|---:|---:|
| e | 3/3 | 19 |
| π | 2/2 | 25 |
| ln 2 | 6/6 | 52 |
| ζ(2) | 4/4 | 6 |
| ζ(3) | 3/3 | 4 |
| Catalan | 1/1 | 4 |

All 110 returned rows passed independent finite-depth checking, with
no duplicates. The 91 other rows are outside the selected reference
list. They are not counted as newly proved discoveries. The 19 reference
hits were unmasked and separately replayed. The combined search took
113.144 s. The earlier 10/32, 8/8 and 30/35 results remain separate.

## Audit issues 3 and 4. Timing contract

The original script comparison remains 133.79× and 305.11× on final
output only. Its Bloom work and numerical policies differ. The new
comparison uses the pinned official LHS enumerator, polynomial domains,
EfficientGCFEnumerator and deep refinement via `reference.py`. It replaces
the Python storage hooks with an exact in-memory index. Both sides start
with empty application state, include the entire π box, exclude zeros at
indices 1…31, use primitive positive-numerator transforms, and drop the
neighboring rational buckets. There is no Bloom work, prior cache, database
write or native formula display on either side. Normalization, exact tail
grouping, and writes of the full pair list and hits are timed for both.
Analytic proof construction and literature checks are separate. The time
starts before each process and ends after writing the normalized recording.
The 32-term key truncates toward zero after multiplying by 10¹⁰. The
1000-term comparison uses 100 significant digits at 4000-place working
precision. RM uses mpmath with 50 and 4000 decimal digits. Rust implements
the same bucket and comparison semantics with guarded reductions, exact
integer fallback and 4000-place target intervals with 24 guard digits.
The internal arithmetic differs. No speedup is claimed for identical
machine instructions or the original Bloom pipeline.

For an independent precision audit, `domain.sh` compares all input coefficient
tuples, sorted signed transform records, deep pairs and hits byte for byte.
`V7_AUDIT` compares every optimized preliminary key to a direct integer
recurrence. `accuracy.py` checks both endpoints of the interval obtained by
truncating each constant to 50 decimal places. All 2,593,104 table entries
give the same bucket. All 105 pairs were recomputed backward using exact
integers and independently compared at 4000 digits. The respective pair
counts were 20,73,12 and the hits were 20,46,8. The full 74 rows match
the original scripts. The 31 rejected pairs are recorded as well.
The byte comparisons are in `domain.log`. The numerical decisions are
in `accuracy.jsonl`.

| CPU limit | RM median s | Rust median s | RM / Rust | Scan ratio |
|---|---:|---:|---:|---:|
| 1 | 55.479594 | 0.449987 | 123.29 | 138.40 |
| 8 | 57.917590 | 0.243422 | 237.93 | 625.64 |

One warm-up and five alternating measured pairs ran for each CPU set.
Each observation sums three cold processes. The independent reducer checks
their outputs before taking the ratio of the two medians. Single-core
total ranges were 55.060–56.766 s and 0.442–0.483 s. Per-case medians,
ranges and median absolute deviations are in `summary.json`. The scan
ratios omit setup and refinement and are separate diagnostics.

The optimized implementation multiplies five short integer matrices in a
batch of 32 lanes for e and π. A block has entries below 2^53 since the
absolute recurrence has coefficients at most 416 and 10,923 and the second
column starts at most 10,923. For ζ(3) the block length is one.
The absolute matrix products bound cancellation. Six blocks have at most
12 rounded operations on each path and 30 single steps have at most 60.
The respective error multipliers 2e−15 and 1e−14 cover these paths, scaling,
division and rounding of the majorant. A near-boundary result is recomputed
with short i128 matrix products and an exact fallback. The secondary fallback
uses three blocks of at most eleven steps for the small domain. For ζ(3) it
uses at most five steps per block. No target-dependent value is hardcoded.
The coefficient table stores one denominator sign and restores the sign on
lookup. The one-sided bit filter can only avoid absent hash slots.

## Audit issue 5. Quality under a common cap

The budget is 77.059 s on CPU 12 and 4 GiB per process. The in-memory
reference completed every measured single-core run within that cap.
Two separate attempts using the original printing and disk scripts under
the new cap timed out at 77.064 and 77.067 s before ζ(3) completed.
Their partial raw logs are in `official/` and `official-repeat/`. The
historical 75.941 s observation lacked a hard memory cap. No incomplete
trial is counted as a completed baseline.

| Method | Wall s | Raw | Observed groups |
|---|---:|---:|---:|
| Matched reference, median | 55.480 | 74 | 7 |
| Gradient search | 0.489 | 2 | 2 |
| Extended meet-in-the-middle | 41.278 | 379 | 8 |
| Hybrid with series search | 41.882 | 383 | 10 |

The hybrid includes all earlier observed groups. It adds ζ(3) group 61 and
two π groups. Group 61 takes 166 levels and 27 coefficient bits. The earlier
group 62 takes 32 levels and 26 bits. The extension improves count only for
ζ(3). The additional gradient model targets 6/ζ(3) in a cubic box. It
recovered group 62. The original figure 4 case still had no hit. The
historical shifted e improvement has no new independent group. The new
π groups come from a separate literature-guided hypergeometric search.
The [derivation](ANALYSIS.md) gives the exact transfer and independent
rate invariant. The new evaluator does not contract pairs of levels.

The faster-depth π PCF has A=[21840,67952,73008,29508,2607] and
B=[−7225344,−12558336,−876544,8491008,5127168,890368,0,0,0].
Coefficients descend in degree. F=A(0)+B(1)/(A(1)+…) equals 752/(16−5π).
The reference with the fewest levels among all 46 official π rows has
A=[2,5], B=[1,4,0] and F=8/(3π−8). The encoding cost rises from 20 to
232 bits. The other central-binomial result needs 163 levels for 100 digits.

### Single-value π evaluation

A separate benchmark uses CPU 30. Each method runs one warm-up and 11
alternating batches of 512 or 96 evaluations at 100 or 500 significant
digits. Each call evaluates the polynomials by Horner's method, applies
the inverse map and rounds. The first acceptable depth requires relative
error below 10^(-d) at two consecutive depths. A Machin integer enclosure
checks rounding separately. All four results passed. Forward evaluation
uses Python integers. Reverse evaluation uses libmpdec 2.5.1 at d+32 digits.

| Digits | RM / expanded levels | Forward µs, RM / expanded | Peak recurrence bits | Reverse µs, RM / expanded | Reverse speedup |
|---|---:|---:|---:|---:|---:|
| 100 | 128 / 53 | 88.68 / 94.39 | 897 / 1718 | 265.85 / 163.32 | 1.63× |
| 500 | 651 / 275 | 976.05 / 1354.43 | 6003 / 11343 | 6696.54 / 3047.29 | 2.20× |

The expanded PCF loses both forward comparisons. Its peak including
decimal conversion is 2051 and 13005 bits, compared with 1229 and 7664.
The gain applies to fixed-precision backward evaluation. Exact integer
evaluation of the original remains faster than either backward evaluator
in this implementation. See `cost.log`, `cost.json`, `reverse.log` and
the two `reverse-*.json` files.

### Ablations

The independent suite used one warm-up and three measured runs on CPUs
34 or 34–41. The per-process memory limit was 4 GiB. Every pair and hit
file matched. The three-case process medians in seconds were 0.592
(default), 11.099 (scalar recurrence), 0.716 (sorted index), 0.619
(no bit filter), 23.755 (integer keys), 1.174 (rebuild precision per
candidate), 0.166 (eight workers) and 24.790 (integer keys, sorted,
no bit filter, no precision cache). The scalar variant also removes
matrix blocking. The sorted variant includes sorting. These measurements
do not estimate isolated instruction costs. See all 96 records in
`ablate.log` and `ablate/report.json`.

## Remaining audit limits

The workspace run passed 193 tests with one ignored test. Formatting and
Clippy with warnings denied passed. The extracted build can emit JSON object
fields in another order. The package compares every decoded verdict with
the original external claim, its index and the required level. Raw search
files and candidate files still use byte comparison. Independent-prefix
verification is an explicit API and does not change the four-field row
format. A general classification algorithm, a successful figure 4 rerun,
hardware performance counters, a new-family generalization estimate and
formalization of the analytic lemmas in a foundational calculus remain open.
The matched comparison establishes the recorded finite-domain precision
contract. Its Rust interval method and RM multiprecision working registers
are different implementations. No performance claim extends to the proof
stage or to other machines.
