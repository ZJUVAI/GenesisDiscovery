# Transfer of a witness search order

## Study 477. Test on fresh problems

The [pilot](../witness/RESULTS.md) selected Edit from seven rules
using formal series. It starts at the first shuffled choice. It
keeps the best score so far. It next changes as few entries of
that choice as possible. Among ties it minimizes the sum of the
absolute changes. Hamming omits that last step.

The [protocol](PROTOCOL.md) and [source hashes](lock.json) were
fixed before the [seed](seed.txt). A separate practice seed tested
agreement between the generator and the reader. No practice data
entered training. The [runner](trial.py) denied the learner file
access to the test data. It sent anonymous candidate lists and
scores. Each of the 60 goals was distinct. The [Rust reader](../../../../crates/verify/examples/fresh_witness.rs)
agreed with the external scorer on all 84,330 candidates. It
accepted 1,869 and rejected 120 additional malformed inputs.
Each success proves existence. No failure proves impossibility.

Each cell below gives the number solved out of five and the total
charge. A success costs its number of attempts. Failure after 96
attempts costs 97. Binary gives Edit only success or failure.

| Problem | Shuffled | Hamming | Edit | Binary |
|---|---:|---:|---:|---:|
| Stable | 1 / 440 | 4 / 202 | 5 / 243 | 2 / 406 |
| Cut | 0 / 485 | 4 / 240 | 4 / 240 | 0 / 485 |
| Ball | 0 / 485 | 2 / 401 | 5 / 255 | 1 / 426 |
| Action | 2 / 329 | 3 / 342 | 2 / 331 | 1 / 393 |
| Bracket | 1 / 433 | 5 / 218 | 5 / 218 | 1 / 397 |
| Schedule | 2 / 348 | 4 / 298 | 3 / 343 | 2 / 365 |
| Moments | 0 / 485 | 2 / 394 | 1 / 476 | 1 / 477 |
| Volume | 1 / 449 | 1 / 402 | 2 / 410 | 2 / 386 |
| Subsequence | 2 / 323 | 4 / 190 | 4 / 190 | 2 / 324 |
| Factor | 0 / 485 | 2 / 436 | 3 / 307 | 1 / 459 |
| Antichain | 5 / 27 | 5 / 98 | 5 / 144 | 5 / 144 |
| Domino | 0 / 485 | 4 / 252 | 4 / 233 | 0 / 485 |
| **Total** | **14 / 4774** | **40 / 3473** | **43 / 3390** | **18 / 4747** |

The other methods solved 13 for Small, 14 for Sparse, 39 for Total
and 25 for Maximum. Their charges were 4,964, 4,796, 3,478 and
4,253. All three methods that ignore feedback kept the same cost
on every task when the feedback changed. The [saved traces](trial.json.gz)
contain 28,896 requests with full feedback and 33,155 with binary
feedback. A second search reproduced both traces.

### Dependence on grouping

Each group has equal weight in these mean charges. The [review](review.py)
uses the three groupings fixed before the trial.

| Groups | Shuffled | Hamming | Edit | Binary | Edit wins / ties / losses against Shuffled |
|---|---:|---:|---:|---:|---|
| 12 sources | 79.57 | 57.88 | 56.50 | 79.12 | 10 / 0 / 2 |
| 10 after two mergers | 79.59 | 58.39 | 57.74 | 79.82 | 8 / 0 / 2 |
| 6 broad feedback groups | 78.70 | 56.58 | 58.28 | 80.49 | 5 / 0 / 1 |

Feedback helped against random order. The tie rule lost against
Hamming on five sources and won on four. It also lost under the
broadest grouping. Random order was particularly good at finding
antichains. Edit solved only one moment problem. The trial gives
evidence for reuse of a search order across distinct tasks. All
tasks still require a finite witness. Independent transfer of
general theorem discovery remains open.

[First run CPU seconds](cpu.json) were 0.092 for generation,
0.630 for full verification, 0.749 for all seven searches and
1.861 for their audit. Binary runs took 0.782 and 2.223 for the
searches and audit. These totals do not compare per-policy speed.

    cargo build --locked --offline --release -p discover --bin witness -p verify --example fresh_witness --example v8_replay -p bench --bin bench
    python3 -I tools/v9/evaluation/independent/trial.py
    python3 -I tools/v9/evaluation/independent/review.py

Use --generate on trial.py to repeat search with the locked seed.
The inputs are now public. Do not use them as fresh cases again.

## Study 478. When do the scores stop helping?

The [diagnostic](density.py) computes the exact chance of success
in a random order. With h solutions in n choices, the probability
of another failure after i failures is (n−h−i)/(n−i) while any
failures remain. Sum the survival probabilities from 0 through
96 to get the expected charge including the failure penalty.
The expected number solved was 17.70. The expected cost was 4,699.88.

The tie column gives the probability of equal scores for two distinct
failures, averaged over five tasks. The last columns count Edit
proposals that tied or improved its best score after the first try.
The totals include successes as improvements.

| Source | Solutions | Tie probability | Expected random wins | Expected random cost | Best ties | Improvements |
|---|---:|---:|---:|---:|---:|---:|
| Stable | 9 | 0.085 | 1.11 | 429.6 | 23 | 21 |
| Cut | 5 | 0.013 | 0.94 | 439.5 | 4 | 24 |
| Ball | 6 | 0.004 | 0.59 | 456.2 | 3 | 92 |
| Action | 71 | 0.126 | 1.71 | 385.5 | 16 | 12 |
| Bracket | 25 | 0.304 | 1.68 | 394.6 | 71 | 15 |
| Schedule | 6 | 0.026 | 0.77 | 447.2 | 32 | 24 |
| Moments | 6 | 0.817 | 0.90 | 441.1 | 357 | 7 |
| Volume | 18 | 0.012 | 1.32 | 415.1 | 6 | 23 |
| Subsequence | 79 | 0.071 | 2.47 | 348.5 | 21 | 18 |
| Factor | 10 | 0.001 | 0.95 | 438.1 | 3 | 37 |
| Antichain | 1623 | 0.803 | 5.00 | 31.7 | 125 | 5 |
| Domino | 11 | 0.273 | 0.25 | 472.7 | 51 | 21 |

Antichains supplied 1,623 of the 1,869 successful candidates.
Random order already had close to five expected wins there.
Moments had six successful candidates. Edit tied its best score
357 times and improved it seven times. The score reports only
the first wrong degree. More than one entry may have to change
to preserve a correct lower degree. This is a possible explanation
for slow progress. The next test keeps the same scores.

## Study 479. Change the response to ties

The [Rust search](../../../../crates/discover/src/bin/tied.rs)
used four rules on the public instances. Keep repeats the original
Edit trace. Move uses the latest choice tied for best. After four
ties at the current best, Jump prefers changes of at least two
entries. Restart returns to shuffled order until a better score.
Each improvement clears the tie count.

| Rule | Solved | Charge | Moment wins | Antichain charge |
|---|---:|---:|---:|---:|
| Keep | 43 | 3390 | 1 | 144 |
| Move | 42 | 3281 | 0 | 87 |
| Jump | 42 | 3462 | 1 | 115 |
| Restart | 44 | 3238 | 1 | 39 |

[Replay](ties.py) checks every decision and every winning witness
in the [record](ties.json.gz). Restart gained a schedule and a
subsequence but lost a domino problem. Antichains account for
105 of the 152 saved attempts. The main failure on moments persists.

    cargo build --offline --release -p discover --bin tied -p bench --bin bench
    python3 -I tools/v9/evaluation/independent/ties.py

## Study 480. Use the size of all three errors

Keep the public moment cases and choices. Return the sum of the
squares of the three integer errors. Its zero set is unchanged.
Edit now solved all five at charge 174. Total also solved five
at charge 177. Shuffled still solved none. The earlier score only
reported the first wrong degree. Changing the information given
to the learner is a separate intervention from changing search.

The [quadratic search](../../../../crates/discover/src/bin/squared.rs)
queries zero, each positive and negative unit vector and all sums
of two distinct positive unit vectors. These 15 scores determine
twice a quadratic polynomial in four variables. It scans the
pool for a predicted zero. The [independent checker](../../../../crates/verify/examples/squared.rs)
expands the actual squared errors and compares every coefficient.
It also checks the proposed solution directly. Only after acceptance
can the next goal reuse the quadratic coefficients. Then five
queries suffice to find the remaining linear and constant terms.

The [record](squares.json) gave all five solutions with charge 80
for independent fits and 40 with reuse including the first fit.
Both charges include one final proposal per case. All 150 changes
to coefficients failed. These numbers exclude the local pool scan.
Reuse assumes a common quadratic part. The next test will use the
fact that any true solution is a center of the squared distance.

    cargo build --offline --release -p discover --bin squared -p bench --bin bench -p verify --example squared
    python3 -I tools/v9/evaluation/independent/squares.py --generate

## Study 481. Minimum number of distance probes

Translate each coordinate range to the integers from 0 to b.
For a vector v let its image be the three sums of v_i, i v_i
and i² v_i over i=0,1,2,3. A probe returns the squared Euclidean
distance between two images. The target is the image. Several
vectors can have one image. The score model is known here.

The [solver](../../../../crates/discover/src/bin/resolve.rs)
reads only the quadratic part from the first verified model.
It groups equal images using the gradient of the quadratic form.
After a probe at zero, it tries to split every tie by one more
inner product. The [reader](../../../../crates/verify/examples/resolve.rs)
reconstructs the images and distances directly. It also checks
all 81 probes on the box of width two. Every probe there has
at least one collision. Any probe in a larger box belongs to a
translated copy of that smaller box. The same collision translates
with it because the image map is linear.

The [results](resolve.json) require one probe at width one and
two at widths 2 through 24. All 47 damaged records failed. The
second vector changed at widths 5 and 22. Fixed probes can fail
as more points enter the box. The next test will vary the second
probe with the width.

    cargo build --offline --release -p discover --bin resolve -p verify --example resolve -p bench --bin bench
    python3 -I tools/v9/evaluation/independent/resolve.py --search
