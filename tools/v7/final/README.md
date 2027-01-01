# V7 re-audit handoff

Extract the archive in a new directory. Run `bash check.sh` with Rust
1.100.1, Python 3.10+, GNU tools and Bash. No network is needed. This
checks the previous search and proof records, rebuilds the Rust tools,
checks the recorded domain tables, recounts both acceptance metrics,
replays ten external claims, tests a corrupted claim and recomputes
the finite precision records. The archive contains frozen executable
files for provenance. The check builds its own executables.

In the full tree use `results/discovery/v7-final/` for `final/` below.
The previous roots are `v7-audit/` for `revision/`, `v7-replay/` for
`replay/` and `v7-figure/` for `figure/`. See the original independent
report in `final/REAUDIT.md`. Its paths refer to the reviewer's workspace.
See [the source checks](SOURCES.md), [prior analysis](../revision/ANALYSIS.md)
and [map study](../figure/README.md) in tools/v7/final.

## Decision and scope

| Fixed task | Outcome | Direct evidence |
|---|---|---|
| Anonymous recovery | 19/19 eligible, 110 raw records across six constants | final/recount.json and revision/anonymous/ |
| Single CPU matched suite | 57.400014 / 0.508338 s = 112.92× | final/one/ |
| Eight CPU limit | 58.274657 / 0.274390 s = 212.38× | final/eight/ |
| Equal-budget groups | 7 reference, 2 GD, 8 expanded lookup, 10 hybrid | final/budget.log, capcheck.log, independent.log and revision/quality/ |
| Proof coverage | Ten actual hybrid representatives accepted, one per group | final/ten-index.json, ten/claims.json, ten/proof.json, verified.jsonl |
| π | 128/651 to 53/275 at 100/500 digits. Coding cost 20 to 232 bits. | revision/summary.json, cost.json, reverse-*.json |
| ζ(3) | Extra group 6 takes 166 layers versus 32 for group 7. No speed gain. | final/ten-index.json |

The ratios apply to the integer RM adapter under the fixed precision
contract. The original π code uses a different enumerator and application
cache. See figure/official.log for the unmodified scripts. The adapter
keeps RM construction and verification with 50 and 4000 decimal digit
contexts. Rust uses intervals and exact integer fallbacks. The measured
contract has 32 terms, 10 key places, 1000 verification terms and 100
significant digits. No proof time is part of these ratios. The 19-row
anonymous test concerns known classes. The 30/35 parameter-grid result
has a different denominator. No held-out family estimate follows.

The independent equal-budget cap covered search through raw writes.
The limit was 77.059 s on CPU 12 and 4 GiB per process. The adapter and
hybrid took 56.665 s and 42.191 s. Their output counts were 74 and 383.
The hybrid has 250 distinct literal rows. The ten proofs bind one
actual row per group. They rely on the extended verifier's reviewed
analysis rules. No assertion covers all literal rows or foundational
formalization of those rules. Published priority for the last two PCF
forms is unresolved. The fixed-precision backward π evaluation improved.
The forward integer evaluation slowed down.

## Acquisition and checks

Each paired job saved the raw axes, the retained axes and all signed
(key,matrix) records from the live table. The RM hook watches the series
used in the actual first pass. Rust mirrors the denominator sign when
expanding its half-table. A table record is a little-endian signed 64-bit
key and four signed bytes. The two natural traversal orders differ.
The timed processes write the streams. Their elapsed time includes
normalization of candidates, hits and equivalence classes. The independent
canonical sort, hashing and cross-comparison follow the timer. Each
`time.json` links an order-sensitive SHA-256 blob and observed.json.
Identical streams share one file after measurement. Six rounds include
warm-up zero. Subsequent orders alternate. Each case has its own diff
file. All 72 processes passed. The two suites ran concurrently on
disjoint CPU sets on a shared host. Other experiments ran on separate
CPUs. This does not isolate shared memory bandwidth. RM itself runs
single-threaded. The measured Rust efficiency is 23.16% at eight cores.
Per-case dispersion and separate scan ratios are in final/recount.json.
The scan timers include different setup boundaries. Use only the suite
ratio for end-to-end speed.

The analysis script joins prospective controls to old files by digest
and checks the old hit streams. It cannot date an absent historic freeze.
The first driver stopped after 66 jobs on a path collision. The first
60 complete runs remain usable. A retry selected an empty π shard and
a ζ(3) shard with no hits. Both sets remain under controls/ and tail/.
The replacement shards/ schedule was frozen separately before execution.
It requires positive counts and hits in each shard. Its 36 jobs complete
the 96-row matrix in final/analysis.json. The three matched full-domain
tiered/eager pairs use 16 CPUs. Eager computes every 1000-term RHS
before bucket lookup and reuses it for collisions. It does not discard
the 32-term matched contract. For π this changed 73 collision checks to
3,619,164 full evaluations. The elapsed samples are 0.085 and 272.307 s.
This single ablation is outside the performance score. The D0 path
already uses exact keys without SIMD, sieve or heuristic pruning.
Its applicable switches are sorted lookup, target reuse, finite
differences and eager refinement. The brute path bypasses the table.
The raw historical D0 oracle and configuration hashes appear in the
analysis file. D3 records cover only the finite listed subdomains.
The prefix run covers one complete shard of the linear-tail box.

The first Rust sample for e, π and ζ(3) processed 8.53, 13.95 and 2.24
million RHS per scan second. The table, sieve and series capacities cost
146.13, 6.06 and 158.45 bytes amortized over each full domain. These
ratios are storage divided by work. RSS is reported separately.
The stage samples distinguish setup, recurrence, lookup, sort, writes,
verification and unassigned time. Instrumented/plain wall ratios were
0.963, 0.988 and 1.012. Values below one are noise. Python cProfile
increased elapsed times from 1.099/42.912/11.883 s to
1.894/64.944/22.908 s. Its function fields give file, name, calls,
self and inclusive seconds. Do not sum nested inclusive times. The
residual includes startup, imports and shutdown. See profiles.jsonl,
shards/*/profile.json and replay/profiles/main/. Cachegrind simulates
cache misses. Hardware events were denied. The new Rust bounds test
checks both matrix columns up to 53 bits for five π steps and 127 bits
for the integer fallback blocks. Larger convergents use BigInt.

The recovery-all run killed the live slow shard, resumed two committed
shards, detected corruption, and merged 11 irregular completions.
All 351 A rows and 3,619,164 pairs were accounted for. Five permutations
of 505 legacy rows yield 63 identical representatives. The first
recovery/ experiment used only the 442 nonrepresentatives. Both are
retained. Two identical first fractions with different tails stay apart.
Depth files record n, status, rounded integer, outward residual bounds in
units of 10^−digits and maximum bit length. Target intervals use the
sealed anonymous decimal endpoints. Both evaluation directions agree.
The first 500-place cap left ID 4 unresolved at the earliest of the last
three tiers. The logged extension to 8192 gives three stable adjacent
pairs for all ten. The two depth files preserve the initial failure.
RSS is the cumulative process peak. It is not an allocation count.
The ten-index first-relative fields use two successive inverse transforms.
The triples of stable rounded values use the direct transform.

## New measurements

Work from a fresh copy. Set RM to the clean pinned clone. Use the Python
lock and CPU policy in tools/v7/revision/README.md. To time the same
source, copy final/one/source/*.rs into the copy's crates/discover/src/bin/v7/
before the first build. Restore the delivered current Rust source for
the controls. The source snapshot in controls/source/ also contains the
subsequent test-only integer bound check. Use the earlier archive from
v7-figure as the input to pack.sh when assembling the full handoff.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1 CARGO_BUILD_JOBS=8
D=$(mktemp -d)
cargo rustc --offline --locked --release -p discover --bin v7 -- -C target-cpu=native
python3 -B tools/v7/final/paired.py "$RM" "$D/one" 12 > "$D/one.log" &
first=$!
python3 -B tools/v7/final/paired.py "$RM" "$D/eight" 20,21,22,23,24,25,26,27 > "$D/eight.log"
wait "$first"
python3 -B tools/v7/final/recount.py "$D" revision
python3 -B tools/v7/final/profile.py "$D/profiles" "$RM" > "$D/profiles.jsonl"
# Restore the delivered Rust sources in the copy before continuing.
cargo rustc --offline --locked --release -p discover --bin v7 -- -C target-cpu=native
python3 -B tools/v7/final/controls.py "$D/controls" > "$D/controls.jsonl"
python3 -B tools/v7/final/controls.py "$D/shards" --tail > "$D/shards.jsonl"
unzip -q original/evidence.zip 'results/discovery/v7/*' -d "$D"
python3 -B tools/v7/final/recovery.py "$D/recovery-all" "$D/results/discovery/v7/final/classes.json"
python3 -B tools/v7/final/ledger.py final revision replay target/release/examples/v7_replay "$D"
```

The final driver uses unique directory names and runs all cases in one
pass. The historical join in check.sh verifies the original split runs.
