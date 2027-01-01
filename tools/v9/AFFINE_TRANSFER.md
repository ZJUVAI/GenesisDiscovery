# Study 317. Reuse affine proofs

Can an earlier proof help find nonnegative weights for a later
inequality? The [Rust search](../../crates/discover/src/bin/affine_cone/simplex.rs)
uses the first phase of the simplex method with exact fractions.
An artificial variable starts in each row. Pivot until their total
is zero. Bland's rule uses the first eligible variable in a fixed
order. The [checker](../../crates/verify/examples/affine_cone.rs)
expands the answer into an L0 proof from the original assumptions.

The [public experiment](affine_transfer.py) uses four settings.
A submodular function on four elements satisfies the two-element
diminishing returns inequalities. Use them to prove longer ones.
In a six-point metric use triangles to bound routes. In a sequence
use neighboring second differences to prove longer chord bounds.
In a square grid use coordinate steps to compare ordered pairs.

The fixed order takes the input rows as given. The direct order
first tries rows with positive dot product with the goal. Reuse
first tries rows used in the last accepted proof of that system.
A separate run shuffles each sequence with seed 317. All methods
start without prior proofs. The [record](affine_transfer.json)
stores pivots and L0 steps for each goal and three CPU times.

| Setting | Fixed | Direct | Reuse | Reuse after shuffle |
|---|---:|---:|---:|---:|
| Submodular | 259 | 187 | 253 | 237 |
| Metric | 402 | 177 | 365 | 395 |
| Convex | 250 | 250 | 250 | 250 |
| Order | 367 | 278 | 364 | 384 |
| Total pivots | 1,278 | 892 | 1,232 | 1,266 |

All 163 goals passed in every run. Median CPU seconds in table
order were 0.723, 0.748, 0.701 and 0.748. Starting new processes
at each round adds overhead. Direct ordering saved most pivots.
All four settings use the same affine combination method. They
give no independent transfer credit.

    cargo build --release --offline -p discover --bin affine_cone -p bench --bin bench -p verify --example affine_cone
    python3 -I tools/v9/affine_transfer.py

## Study 318. Add two earlier proofs

Keep the search and replay processes open for each sequence.
The [memory](../../crates/discover/src/bin/affine_cone/compose.rs)
maps an inequality to its weights in the original premises.
For goal g look up g−u for each stored u. On a match, combine
the two weight vectors. Otherwise use direct ranking and simplex.
The [runner](affine_compose.py) supplies earlier answers to memory
only after L0 replay passes. The checker always starts from the
original premises, so a corrupt memory entry has no authority.

| Search | Sum matches | Pivots | Median CPU seconds |
|---|---:|---:|---:|
| Direct | 0 | 892 | 0.123 |
| Premise pairs | 64 | 604 | 0.108 |
| Include earlier proofs | 110 | 288 | 0.096 |
| Direct after shuffle | 0 | 892 | 0.121 |
| Premise pairs after shuffle | 64 | 604 | 0.108 |
| Include earlier proofs after shuffle | 103 | 325 | 0.100 |

All 163 answers passed in all runs with 2,037 L0 steps per run.
The [record](affine_compose.json) includes three timing rotations.
Reuse eliminated all pivots on the ordered metric and grid tasks.
It did not solve any of the 50 convex goals by addition. Those
goals used 250 of the 288 remaining pivots. Check if intermediate
lemmas inside earlier proofs can supply the missing terms.

    python3 -I tools/v9/affine_compose.py

## Study 319. Reuse weighted parts of a proof

The solver now asks if a goal is a positive weighted sum of two
stored rows. Pick a coordinate h with g_h nonzero. For each row
v compute g_h v−v_h g and divide by the greatest common divisor.
Two nonzero results must point in opposite directions. Index these
directions and keep the row with greatest signed projection along
the goal per unit of scale. For a match, recover both weights and
require a positive total in the goal direction. A positive multiple
of the goal alone also suffices. Fall back to simplex if needed.

Split each accepted proof in input order. Add proper prefixes
and suffixes with at least two active premises and at most as
many nonzero coefficients as the goal. Divide by common factors.
Replay each candidate before adding it to memory. Each goal still
gets its own L0 proof in the original premises.

| Stored inputs | Matches | Pivots | Extra L0 steps | Median CPU seconds |
|---|---:|---:|---:|---:|
| Premises | 64 | 604 | 0 | 0.101 |
| Plus earlier goals | 120 | 238 | 0 | 0.094 |
| Plus parts | 152 | 63 | 1,010 | 0.106 |
| Premises after shuffle | 64 | 604 | 0 | 0.105 |
| Plus earlier goals after shuffle | 113 | 275 | 0 | 0.091 |
| Plus parts after shuffle | 142 | 129 | 1,025 | 0.115 |

The [record](affine_parts.json) shows 40 of 50 convex matches
against ten with whole proofs. The extra 98 certificates cost
more time than they saved. All 163 final proofs passed. Reduced
pivot counts do not establish a CPU improvement.

    python3 -I tools/v9/affine_compose.py --learn

## Study 320. Check parts at first use

Generate possible parts only from the preceding accepted proof.
Keep them pending until used in a proposed sum. Check each selected
part independently, then replay the full goal and return the
accepted rows to memory. An invalid part stops the run.

The [comparison](affine_defer.json) found the same 63 pivots and
98 extra checks in the original order. The first match can use
a pending row even when checked alternatives exist. The shuffled
order needed 83 checks against 99 with immediate replay. Median
CPU times were 0.112 and 0.115 seconds for delayed checks against
0.103 and 0.116 for immediate checks. Whole proofs alone took
0.096 and 0.098 seconds. Delay alone gave no consistent benefit.

    python3 -I tools/v9/affine_compose.py --defer

## Study 321. Prefer checked parents

First run the weighted pair search on checked rows only. If it
fails, include the pending parts. The [comparison](affine_prefer.json)
found the same matches and pivots. Extra checks fell from 98 to
52 in order and from 83 to 34 after shuffling. Extra L0 steps
fell from 1,010 to 524 and from 877 to 338. The two median CPU
times fell from 0.113 to 0.102 seconds and from 0.111 to 0.108.
Using only whole proofs still took less time at 0.098 and 0.100
seconds. These small public cases show a reduction in proof search
work. Their CPU times include process and data transfer costs.

    python3 -I tools/v9/affine_compose.py --prefer

## Cache integrity

The [negative control](affine_controls.py) obtains a valid parent
and checks it. It then increases its first weight before returning
it to the search. The search still proposes a sum. All four replay
modes rejected the damaged result and accepted the clean result.
Acceptance always uses the original premises.

    python3 -I tools/v9/affine_controls.py

## Study 323. Keep the weights and change the variables

The [matcher](../../crates/discover/src/bin/affine_cone/embed.rs)
keeps every positive weight from an accepted proof. It maps its
active variables to distinct variables of the new problem.
Each used row must occur under this map with exactly the same
coefficients. So must the goal. Match the smallest remaining
variable domain first. Give each attempted map search a budget
of 10,000 partial assignments.

The [runner](affine_embed.py) starts each setting with no parents.
It tries earlier parents in order. On failure it calls simplex
with direct ranking and adds the proof only after replay. A
second pass starts empty and shuffles both variables and premises
for each problem. Neither pass saves a matched instance as a
further parent. The reader reconstructs the mapped rows and
checks the weights. The Rust verifier replays each conclusion.

| Setting | Goals | Solved from scratch | Reused |
|---|---:|---:|---:|
| Submodular | 31 | 3 | 28 |
| Metric | 22 | 3 | 19 |
| Convex | 50 | 3 | 47 |
| Order | 60 | 5 | 55 |
| Total | 163 | 14 | 149 |

Both passes gave the same counts. The [record](affine_embed.json)
stores the parent index or null, visits in successful matches
only and L0 steps. The 14 seeds cover these orders. No minimality
claim follows. An injective change of variables does not produce
an independent formula or a new proof method.

    python3 -I tools/v9/affine_embed.py

## Study 324. Change the coefficients of the system

Freeze the 14 seed inputs from study 323. Regenerate their
certificates by direct search and replay them. Change the public
systems as follows. Shuffle the new rows and columns independently.
Do not add any new proofs to the seed set during evaluation.

* For sets, each additional element multiplies the upper marginal
  by two. Use both orientations of every local inequality.
* For increasing routes, multiply each edge by its starting
  index plus two. Keep only triangles in increasing order.
* For convexity, move point i to i². Recompute all chord weights.
* On the grid each horizontal step multiplies the lower value
  by three. Each vertical step multiplies it by two.

The [refit search](../../crates/discover/src/bin/affine_cone/embed.rs)
matches signs and zero positions. At a complete variable match
it collects all matching premise rows, then runs exact simplex
on this subset. If that fails, try the next variable assignment.
The checked conclusion always uses the original system.

[Fixed weights](affine_refit.json) solved zero of 163. The sign
match with refitting solved 163. Direct simplex also solved 163.
This [experiment](affine_refit.py) shows the structural restriction
preserved coverage on these inputs. The problems share generators
and some changes are coordinate scalings. No speedup or independent
transfer follows. Test goals longer than every seed proof.

    python3 -I tools/v9/affine_refit.py

## Study 325. Learn local cancellation rules

Start with the 14 checked seeds. Use only premises with positive
multipliers in each proof. Eliminate variables absent from the goal
by pairing opposite coefficients. Choose the column with the fewest
such pairs first. Keep a record only when elimination reproduces the
goal up to a positive factor. Each rule counts shared columns by
the two signs. It records which signs occur in unshared columns.
Multiplicities of unshared signs are ignored. Intermediate steps
from a successful run can include unused alternatives.

The [Rust search](../../crates/discover/src/bin/affine_cone/reduce.rs)
can now restrict elimination to recorded rules. The [test](affine_reduce.py)
uses widths 7 through 10. The four settings are a strip of weighted
set differences, a fan of triangles, a chord on a nonuniform grid
and two rows of ordered values. Use eight permutations of each
system. These give 16 goals and 128 trials.

| Setting | Rules from its own seeds | Full combinations | Restricted combinations |
|---|---:|---:|---:|
| Set differences | 3 | 240 | 240 |
| Metric | 1 | 208 | 208 |
| Convex | 1 | 208 | 208 |
| Order | 1 | 835 | 835 |

Direct simplex, full elimination, own rules and pooled rules each
solved 128 trials. Rules from the other three settings solved zero.
The [data](affine_reduce.json) show no reduction in combinations.
None of the candidate pairs encountered by full elimination were
excluded. This is reuse within each setting.

    python3 -I tools/v9/affine_reduce.py

## Study 326. Add redundant premises

For each long problem add six sums of two or three distinct
premises. Shuffle four times with different choices of the six
sums. Compare the learned rules with a direct rule that keeps
only rows of the most frequent width. Width counts nonzero variable
coefficients. Break a tie in favor of smaller width. Restore the
original row indices for L0 replay. All 16 targets are unchanged.

| Extra terms per sum | Strategy | Replayed /64 | Combinations in completed searches |
|---:|---|---:|---:|
| 2 | Full | 62 | 29,554 |
| 2 | Direct width | 64 | 736 |
| 2 | Own rules | 64 | 895 |
| 2 | Pooled rules | 64 | 1,013 |
| 3 | Full | 49 | 32,093 |
| 3 | Direct width | 64 | 736 |
| 3 | Own rules | 64 | 831 |
| 3 | Pooled rules | 64 | 944 |

The [run](affine_extra.py) kept the search limits of 512 distinct
rows per stage and 20,000 combinations. The full strategy returned
no answer 17 times. The [totals](affine_extra.json) omit work on
those failed runs. The direct width rule used fewer combinations
than learning. Each original system has one row width. Test what
happens when redundancy is more common than essential rows.

    python3 -I tools/v9/affine_extra.py

## Study 327. Fill every available row

Use the same construction but fill each system to 64 premises.
Two-term and three-term sums again give 64 trials each.
The [report](affine_dense.json) stores pivots for direct simplex
and combinations for elimination. Do not compare these two units.

| Search | Two-term successes | Three-term successes | Work on completed runs |
|---|---:|---:|---:|
| Most common width | 10 | 13 | 22,862 and 20,075 combinations |
| Minimum width | 64 | 64 | 736 and 736 combinations |
| Own rules | 64 | 64 | 3,022 and 1,855 combinations |
| Pooled rules | 64 | 64 | 6,954 and 3,149 combinations |
| Direct simplex | 64 | 64 | 1,257 and 2,125 pivots |

Most common width gave no result in 31 and 24 runs respectively.
Other unsuccessful runs finished without a proof. All original
premises have the same width and sums often increase it. This
design favors the minimum rule.

    python3 -I tools/v9/affine_extra.py --dense

## Study 328. Add nonnegativity assumptions

Give every variable a separate nonnegativity assumption, along with
six two-term sums. These are stronger hypotheses. The previous
proofs still work. The [test](affine_short.py) uses four shuffles
per goal. Each width strategy runs elimination on one width at a
time. The mixed-sign strategy keeps all rows with both signs.

| Strategy | Proved /64 | Elimination calls | Completed combinations |
|---|---:|---:|---:|
| Minimum width only | 0 | 64 | 0 |
| Widths in ascending order | 64 | 128 | 738 |
| Widths by frequency | 64 | 112 | 738 |
| Own rules | 64 | 64 | 934 |
| Pooled rules | 64 | 64 | 1,085 |
| Mixed signs | 63 | 64 | 27,093 |

The [record](affine_short.json) excludes the work of one incomplete
mixed-sign run from the last column. Trying several widths kept
the combination count low. All targets still have a proof using
just one width. Test whether the learned rules transfer when a
proof needs different widths.

    python3 -I tools/v9/affine_short.py

## Study 329. Prove that one width cannot suffice

In each of the 16 long problems fix one variable of the goal
to zero. Try every variable with nonzero coefficient in turn.
Remove the column in every row. Use the original premises without
additional sums or domain constraints. Each system now has two
premise widths. The [experiment](affine_project.py) checks a
rational counterexample to each one-width implication. All 148
passed the independent counterexample verifier.

| Setting | Cases | Full elimination | Own rules | Pooled rules |
|---|---:|---:|---:|---:|
| Set differences | 16 | 16 | 0 | 0 |
| Metric | 38 | 38 | 21 | 34 |
| Convex | 12 | 12 | 0 | 0 |
| Order | 8 | 8 | 0 | 0 |
| Total | 74 | 74 | 21 | 34 |

All 74 full proofs passed. The [record](affine_project.json)
distinguishes failures of the search rules from false implications
on restricted premises. The earlier seeds did not include a zero
substitution. Test that change using the same checked seed weights.

    python3 -I tools/v9/affine_project.py

## Study 330. Generate checked projections

For each of the 14 seed proofs set each active goal coordinate
to zero in turn. Keep the original certificate weights and
replay each changed implication against its own premises. This
gave 12 set differences, 15 routes, nine chords and ten order
comparisons. They are 46 substitutions and earn no formula credit.

Learn cancellation rules from the projected seeds only, from
those seeds plus the original parents of the same setting, or
from all 60 inputs together. All three arms solved the 74 mixed
problems. The [record](affine_expand.json) gives 659 combinations
per arm, the same as unrestricted elimination. The change
recovers lost coverage. It does not reduce work on clean inputs.

    python3 -I tools/v9/affine_project.py --expand

## Study 331. Mix widths and redundant premises

Add eight positive combinations of two randomly selected rows to
each projected problem. Use independent integer multipliers from
one to five. Keep the same 74 goals. Try a stronger direct rule.
Start with all shortest rows. If that fails, add the next width
and retry until a proof passes or all widths have been tried.

| Method | Proved /74 | Completed work | Median CPU seconds |
|---|---:|---:|---:|
| Original rules | 21 | 654 combinations | 0.093 |
| Projected rules | 74 | 952 combinations | 0.189 |
| Pooled projected rules | 74 | 1,866 combinations | 0.389 |
| Cumulative widths | 74 | 674 combinations | 0.065 |
| All rows | 51 | 121,117 combinations | 0.806 |
| Direct simplex | 74 | 868 pivots | 0.160 |

The [runner](affine_mix.py) includes regeneration of training
proofs and independent replay. It sends the training set on every
query, so the engine repeats rule extraction. The [record](affine_mix.json)
includes three order rotations. The all-row counts omit work on
23 incomplete trials. The cumulative rule wins here. Check the
cost of extracting the same rules only once.

    python3 -I tools/v9/affine_mix.py

## Study 332. Extract once per batch

[Batch the queries](affine_batch.py) by setting for own rules
and together for the pooled rule set. Send only unresolved
goals on each retry of the cumulative strategy. Include training
and independent replay. All six rotations reproduced every
decision and work count from study 331. The [CPU measurements](affine_batch.json)
gave medians 0.094 seconds for own rules, 0.100 for pooled rules
and 0.065 for cumulative widths. Extracting once saved time.
The direct strategy remains faster on these cases.

    python3 -I tools/v9/affine_batch.py
