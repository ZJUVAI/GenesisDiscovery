# V7 receipt and evidence map

Use a fresh directory for each run. Extract portable.tar.gz and run
`bash check.sh` at its root. Use Linux, GNU utilities, Rust 1.100.1 and
Python 3.10 or 3.12. The reduced workspace has offline dependencies.
The script verifies the manifest, builds from source, tests, repeats the
fixed searches and proof checks, and reconstructs the measurement reports.
It reads archived timings. It does not issue a new speed measurement.
Use `bash tools/v7/receipt/cold.sh ARCHIVE NEW_DIR PYTHON_PATH` to isolate
Cargo, the target, and temporary files. The checksum file must accompany
the archive. FINAL.md describes the earlier handoff. R/receipt-index.json binds each milestone to its evidence by SHA-256. The original decision
and failed 3.12 replay are in receipt/ACCEPTANCE.md and receipt/cold.log.

## Acceptance matrix

Paths start at the archive root. V means results/discovery/v7 in
original/evidence.zip. R means receipt. F means final. The receipt adds
evidence to the original nine accepted rows. No historical denominator
or proof rule changed.

|V7|Action and artifact|Check and scope|
|---|---|---|
|1|Pin the source and compare contracts in tools/v7/final/README.md, figure/official.log, R/native.json|Nine original runs completed. The adapter has a different scan.|
|2|Check indexing, transforms and both recurrence directions in R/tests.log|The convention and sign tests pass.|
|3|Check the frozen domains in F/controls/freeze.json and F/shards/freeze.json|D0, D2, D3 and prefix have 625, 371293, 1092420 and 62500 raw curves.|
|4|Separate the 35 reference entries in F/library.json from 19 original conjectures in R/conjectures.json|Each conjecture has a table, row, source status and separate local verdict.|
|5|Trace every D0 index in R/d0.json|625 curves, 175 zero numerators, 20 poles and 430 finite curves. Each target uses 224 matrices. Only e has 10 hits.|
|6|Run the optional expanded window in R/search/expanded-*|All six sets match the exhaustive controls. The window adds no missing or extra hits.|
|7|Repeat descent, repulsion and lattice trials from figure/frozen and figure/inferred|Table 1 has 5/5 per constant with repulsion. Retain the Figure 4 miss and Figure 5 failures.|
|8|Recompute F/depth-* and R/stability.json, R/exceptions.json|120/120 at 100 places. At 500 places the first 9/10 and subsequent 10/10 remain separate.|
|9|Check V/all-links.jsonl and F/recovery-all/report.json|505 rows give 63 representatives under the tested relations.|
|10|Read R/matrix.json, R/paper.json, R/six.json and F/recount.json|19/19 sealed, 30/35 library. R/catalan-miss.json shows a two-bucket miss at 32 terms. The 128-term factor search finds claim 4.|
|11|Run the solver and PCF runner in R/interfaces, replay from external goals with verify|11/20 subgoals proved, nine unknown. F/ten and F/verified.jsonl contain the separate ten complete proofs.|
|12|Inspect R/profiles.json, R/profile and F/profiles|Both extra profiles reproduce 20 e hits. Allocation and simulated cache counts follow below.|
|13|Check V/sweep.jsonl and F/analysis.json|Compare batch sizes, throughput and capacity against scalar results.|
|14|Check F/controls and F/shards|The 96 effective controls have empty differences. D0 does not measure the finite-difference kernel.|
|15|Replay F/recovery-all/report.json and F/recovery.log as archived observations|11 shards, two reused. All 351 rows accounted for.|
|16|Run R/search/resume-* and the half-rounding and near-pole tests|105 initial pairs, 74 hits, 31 rejects. All three streams equal the adapter streams.|
|17|Recount F/one and F/eight with final/recount.py under tools/v7|Five paired rounds give 112.92× and 212.38× for the adapter only.|
|18|Check R/budget.jsonl, R/budget, R/failures.json, F/analysis.json and revision/quality|Four capped arms match the saved outputs. Keep empty shards, timeouts and losses.|
|19|Recheck R/literature.json, R/analysis-python*.json and the root check.sh|All ten have published precedents. Integer nanoseconds remove version-dependent summation.|
|20|Use R/six.json and F/recount.json for handoff|Import only complete replayed claims. Keep the sealed holdout separate. External sign-off remains independent.|

## Reading the records

Indices start at zero except printed table entries. R/d0.json stores each
curve and the first zero in the filter range. For each target take the
Cartesian product of the finite curve indices and the matrix indices.
Remove its matched list to obtain every unresolved limit. A finite
mismatch gives no proof of inequality. The two exact directions agree
at index 999. The expanded mode scans all table keys in the inclusive
truncated interval of radius 0.001 at 32 terms. This is a research
parameter. It gives no uniform tail bound. Wide keys require an exact
disjointness check. The first abort remains in R/search-first.
The resume mode retains both columns and advances candidates to
64, 128, 256, 512 and 1000 terms. Each trace reports both integer sizes.
These diagnostic paths do not change the measured fast path.

R/stability.json follows F/depth-* in order. For each depth it reports
the largest k up to the requested precision with absolute residual at
most 10^(-k), using the outer integer endpoints. Adjacent values use
the rounded difference plus one unit for both rounding errors. Null
means unavailable or a bound above one. The original three-pair
rounding rule determines the stop. Oscillation uses A=1, B=-1.
Brouncker uses A(0)=1 and A(n)=2 thereafter. The near-pole fixture
crosses zero. The Rust tests check both sides of the rounding boundary.

R/matrix.json has 116 records. The historic table1 model targets only pi. Each entry identifies each run and each output row by its line
index. Historic and prefix refer to V/final and V/prefix. New refers
to R/search. The other strategy names refer to R/budget. The reference
arm uses R/budget/NAME. Anonymous uses revision/anonymous/INDEX.
The frozen anonymous denominator uses each answers.json entry. Other
rows are retrospective diagnostics against revision/anonymous/claims.json
with degree, coefficient, and transform limits for those 19 rows.
They trim leading polynomial zeros. GD uses each model’s coordinate box and target. The binomial search has no
frozen PCF denominator. Its unscored IDs stay separate.
Null rates are unavailable. A false positive fails relative error
below 10^(-100) at index 999 against both target endpoints. Uncertain
endpoints stay unknown. Extra numerical hits carry no novelty claim.
R/paper.json uses literal polynomial and primitive matrix matches for
arXiv:1907.00205v4 Tables 1, 3, 4 and 5. Counts are 2/2, 9/15, 14/18
and 17/21. Table 1 uses the frozen GD trials. The rest combine the
indexed search outputs. Tables 2 and 6 contain no formula denominator.
Printed inconsistencies and unsupported targets stay in the denominator.
The conjecture status is the original paper status.

## Measurements and trust

In original/crates/prover/src/pcf.rs lines 487–694, discover_pcfs scans
36 constant pairs, then up to 216 coefficient tuples. Positive cases
use exact adjacent convergents before conversion to binary64. The gap
threshold is 1e-10. The transform search uses 1e-11 for e, pi, ln2,
pi squared over six, zeta3 and Catalan. Only e, pi and ln2 have Euler
reference branches. A successful matrix certificate checks its stated
relation. A float match cannot establish a constant. The depth-64 run
returned 31 rows. To rerun the original solver from the full workspace
with OpenBLAS and its Cargo dependencies, use
`cargo run --release -p bench --example v7_interfaces -- CLAIMS_JSON NEW_DIR`.
The offline replay checks the saved subproofs against their input goals.
The series goals concern finite identities. The transports have one
success at ID 1. Only the separate complete proofs support import.

On D1 e the scalar profile recorded 90,933 allocations and a 0.1% D1
miss rate. The adapter recorded 145,032 and 1.9%. Cachegrind simulates
cache accesses. See R/profile for commands and the loader read warnings
and brk diagnostic. These runs give no memory safety verdict.
To repeat the live probes use the pinned Python environment described
in FINAL.md. From the project root run
`bash tools/v7/receipt/profile.sh NEW_DIR RM VALGRIND_ROOT SCALAR_BIN`,
`python tools/v7/receipt/native.py RM FINAL_DIR` and
`python tools/v7/receipt/budget.py NEW_DIR RM > budget.jsonl`.
The budget script needs CPU 12, the profiles CPU 40. Use the release
binary in target/release and the original tools/v7 tree. Each complete
arm had 77.059 seconds and 4 GiB per process. Reference, hybrid, GD
and MITM took 71.5081, 42.1414, 0.4837 and 41.5742 seconds. They gave
74, 383, 2 and 379 rows. Byte agreement with the earlier runs links
them to the 7, 10, 2 and 8 groups. The extra zeta3 group takes 166
levels against 32. The fast pi representation trades forward cost
against lower reverse cost. See revision/quality and FINAL.md.

The unmodified pi iterator loses B indices 4056 and 8113 in three
chunks. This removes 628 surviving pairs. The nominal 32/1000/100
settings agree. Float64 keys, database and Bloom filter processing,
and Unicode output differ from the adapter. The original three suite
totals were 79.1181, 81.0151 and 75.9746 seconds. They cannot support
a same-work speed ratio. R/failures.json links both earlier timeouts.

R/literature.json supersedes the last two historical literature labels.
[From Euler to AI](https://proceedings.neurips.cc/paper_files/paper/2025/file/b394adff21327520268aaf565b63414c-Paper-Conference.pdf)
lists ID 8 on page 71 item 126 and ID 9 on page 64 item 96. To repeat
the source comparison install PyMuPDF and run
`python tools/v7/receipt/literature.py final NEW_EXISTING_DIR PDF_PATH`.
The offline replay compares the saved text with all coefficients and
the transform. It does not download the paper or repeat a web search.

The independent subgoal replay also checks empty, repeated, missing,
unlisted, mutated and reordered inputs. The first three e series
subgoals are identical. The wrong-goal test uses a pi series instead.
The V7.13 digest binds R/analysis-python3.json, the corrected byte
stream copied to F/analysis.json at packaging time. The historical
stream remains in F/analysis-legacy.json.
