# Search for a witness using failed checks

## Study 217. Select an order on four public equations

The [training protocol](PROTOCOL.md) gave the learner four shuffled
versions of the same 2,601 vectors for each of four equations. The
only feedback was the number of failed coefficient checks. The
[isolated Rust process](../../../../crates/discover/src/bin/witness.rs)
had no access to the equations or their coefficients. The independent
[reader](runner.py) checked every choice, loss and stopping time.
For a score of zero the formal verifier checked the entire series.
All 34 successful trials passed this check. There are four laws.

| Order | Successes in 16 trials | Charged attempts |
|---|---:|---:|
| Shuffled | 2 | 1,462 |
| Small | 0 | 1,552 |
| Sparse | 4 | 1,416 |
| Hamming | 11 | 903 |
| Total | 2 | 1,386 |
| Maximum | 1 | 1,458 |
| Edit | 14 | 735 |

The [selector](../../../../crates/discover/src/generalize/witness.rs)
chose Edit. It changes as few entries as possible in the best failed
candidate. Among ties it minimizes the sum of absolute changes.
The scores include 97 per failure. They exclude generation, ranking
and CPU cost. The public data measure one mechanism. They cannot show
transfer to other problems.

Build the witness binary and replay example. Use
`python3 -I tools/v9/evaluation/witness/train.py --generate`
to reproduce the [record](training.json.gz). Omit the flag to audit it.

## Study 218. Transfer to different witnesses

The [source lock](source.json) fixed the [protocol](PROTOCOL.md),
pilot record, search and checkers before the [seed](seed.txt) was drawn.
The selected policy remained Edit. The [runner](transfer.py) gave each
policy the same shuffled list for each problem. It returned only a
nonnegative integer loss. The Rust learner saw no problem definition.
The [separate verifier](../../../../crates/verify/src/finite_witness.rs)
received the original problem and candidate. It checked mathematical
conditions directly. All 149,937 candidate decisions agreed with the
zero sets of the scoring functions. Every case had at least one
solution. Each case also rejected two malformed vectors.

The [first run](transfer.json.gz) has 20,115 proposals across seven
policies. A second search matched the full record. An independent
reader checked every choice and every loss. Each failure costs 97.
The [first CPU measurements](cpu.json) were 0.094 s to generate tasks,
0.823 s for all searches together and 2.656 s for verification and
trace checks. These are combined parent and child CPU times. The
ranking by charged attempts makes no claim about CPU speed.

| Order | Solved out of 48 | Charged attempts |
|---|---:|---:|
| Shuffled | 18 | 3,336 |
| Small | 18 | 3,445 |
| Sparse | 18 | 3,509 |
| Hamming | 31 | 2,329 |
| Total | 32 | 2,378 |
| Maximum | 26 | 2,995 |
| Edit | 32 | 2,284 |

The 32 successes prove existence for their own inputs. The other 16
searches ended at the budget. Even the four failed norm problems each
had a solution. Full pool inspection was an evaluation check only.
No search received the full set of scores. The machine did not prove
a general law for any of the twelve operations in this experiment.

| Task | Shuffled cost | Hamming cost | Edit cost | Edit solved out of 4 |
|---|---:|---:|---:|---:|
| Reset | 15 | 13 | 13 | 4 |
| Fractions | 388 | 309 | 309 | 1 |
| Queens | 369 | 208 | 235 | 2 |
| Difference | 26 | 55 | 39 | 4 |
| Norm | 388 | 388 | 388 | 0 |
| Dice | 194 | 49 | 193 | 3 |
| Change | 344 | 304 | 156 | 3 |
| Matrix | 379 | 332 | 204 | 3 |
| Coloring | 388 | 167 | 97 | 4 |
| Separator | 204 | 55 | 250 | 3 |
| Diagram | 253 | 130 | 91 | 4 |
| Prefix | 388 | 319 | 309 | 1 |

### Dependency review

All 48 task statements differ. There were 21 different candidate
pools after removing order. Reset, Difference and Diagram each used
four pools. Each other task reused its pool four times. No identical
pool crossed tasks. The [task generator](tasks.py) makes a fresh
random stream for each instance and shuffle. A planted feasible
example sets some targets. In particular, the change examples make
two copies of the middle coin cheaper than greedy. The study tests
controlled cases. It gives no estimate for arbitrary real workloads.

For the proof comparison keep Queens and Coloring together because
both enforce pairwise exclusions. Keep Norm and Matrix together
because both impose a quadratic equation on integers. The remaining
checks use images of state transitions, a reciprocal sum, coverage of
a cyclic group by differences, strict dice comparisons, a cheaper
coin representation, affine separation, transposition of a partition,
and optimal prefix lengths. The prefix checker uses the two smallest
weights for each merge. The loss calculation instead enumerates length
profiles. The existence of a prefix code follows from the binary
tree slots checked at each depth. For optimality, two least weights
may occupy a deepest sibling pair by exchanging leaves. Merge this
pair and repeat. Each merge adds its combined weight to the cost.

There are ten groups under the two stated mergers. They are separate
for the task checks just described. All use finite vectors, integer
arithmetic and loss feedback. For a stricter test of score dependence
also group by feedback type. Use conflict counts for Queens, Coloring
and Separator. Use arithmetic gaps for Norm, Matrix, Fractions, Change,
Dice and Prefix. Use set cardinalities for Reset and Difference.
Diagram compares shapes. These four classes are a sensitivity check
chosen after the test. They are not new holdouts.

The [audit](groups.py) gives equal weight to each group and equal
weight to its cases. Costs below are means per case. Wins, ties and
losses compare Edit with Shuffled by group.

| Review | Groups | Shuffled | Hamming | Edit | Wins / ties / losses |
|---|---:|---:|---:|---:|---|
| Original tasks | 12 | 69.50 | 48.52 | 47.58 | 9 / 1 / 2 |
| Shared proof checks | 10 | 64.35 | 44.54 | 45.55 | 8 / 0 / 2 |
| Feedback types | 4 | 58.79 | 36.93 | 35.68 | 3 / 0 / 1 |

The comparison with shuffled order survives all three reviews.
Hamming beats Edit on mean cost under the ten-group review. The
extra tie rule has no reliable advantage here. This gives evidence
for transfer of witness ordering. The ten groups cannot establish
transfer of ten independent theorem discovery methods.

### Reproduce

Use the repository root. The records are now public. The first
command also builds the replay example used by the pilot.

```sh
cargo build --offline --release -p discover --bin witness -p verify --example witness_replay --example v8_replay -j 8
python3 -I tools/v9/evaluation/witness/train.py --generate
python3 -I tools/v9/evaluation/witness/transfer.py --generate
python3 -I tools/v9/evaluation/witness/groups.py
```

Omit both generation flags for replay. The original source lock,
seed and first run are preserved. Future experiments need other
inputs. Do not change the frozen files to obtain a different result.

## Study 219. Remove information from failed attempts

After opening the test, keep the 48 pools, orders, successes and
budget fixed. Replace every positive loss by one. In a second control
reverse the order of positive scores. In twelve more controls shuffle
only the positive scores within each task. The learner still has to
query an index to receive its score. Replay the checks on every pool
and audit each decision. The three policies that ignore feedback
kept exactly the same costs on every problem.

| Loss for a failed proposal | Edit successes | Edit charged attempts |
|---|---:|---:|
| Original | 32 | 2,284 |
| Constant | 11 | 3,816 |
| Reversed | 8 | 3,972 |
| Shuffled median | 12 | 3,755.5 |
| Shuffled range | 10–15 | 3,634–3,893 |

The performance difference depends on the information in the failures.
This control cannot separate the effect of training from the effect
of using a reasonable local search rule. It reuses the open cases.
Run `python3 -I tools/v9/evaluation/witness/feedback.py --generate`
to reproduce the [records](feedback.json.gz). Omit the flag for replay.

## Study 220. Predict a zero from failed attempts

At 8, 16, 32 and 64 failed Edit attempts, give the isolated Rust
[learner](../../../../crates/discover/src/generalize/absolute.rs) the
pool and the prefix of observed scores. It tries the absolute value
of a weighted sum plus a constant. It tests the inputs, their squares
and their reciprocals. First it tries equal weights. For each fit it
solves for the signs on independent rows. It requires a unique fit
up to sign within that choice and at least three extra observations.
The first predicted zero costs one attempt. After a miss, resume Edit
and reuse the answer if the same index occurs again.

Eight of nine proposals passed independent Rust replay. All four
fraction tasks and all four norm tasks took nine attempts each.
One of these already had a solution at attempt 18. The other seven
had reached the limit. A coin task gave a false prediction after
16 observations. Its score also penalizes excess coins. The verifier
rejected the proposal. The combined search solved 39 of 48 at a cost
of 1,659 against 32 at 2,284. These are public cases. The cost measures
requests only. Fitting and scanning the pool also take CPU time.

Build with `cargo build --release -p discover --bin absolute` and the
witness replay command above. Run `python3 -I tools/v9/evaluation/witness/models.py --generate`
to compare all predictions with the [record](models.json). Omit
the flag to check the saved fits and witnesses.
