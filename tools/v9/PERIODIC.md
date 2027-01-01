# Recurrences for repeated steps

## Study 276. Recover a common denominator

Start with a [checked parent](DIAGONAL.md) at shift one. A period
has r steps in N and s steps in y. It starts at (rj,1+sj).
Take r from 1 to 5 and s from 0 to 4. Require r+s≤8 and coprime
counts. Require s>0 on row 136. Otherwise its residual can persist.
For s>0 the tail is bounded by the reciprocal square tail at 1+sj.
For row 140 with s=0 use the original central binomial bound.

Let t be the first term of the remaining sum. Find three integer
polynomials A,B,C in j. Each period adds t A/C to the partial sum
and replaces t by t B/C. Initially t=1. The path order within a
period does not affect either result.

The [search](../../crates/discover/src/generalize/shifted_wz/periodic.rs)
receives the two ratios at 35 indices. At degree d multiply both
sequences by the same unknown polynomial C. Require their differences
of order d+1 to vanish. Solve for the coefficients of C. Interpolate
the two numerators by successive differences. Clear denominators.
The search uses no value of π or ζ.

The [checker](../../crates/verify/src/shifted_wz/periodic.rs) replays
the parent first. It requires C to be positive from zero. Each step
in y has a ratio of degree at most three. Each step in N uses two
ratios of degree at most three and five. The product of the step
denominators clears both results. After multiplication by C each
residual has degree at most 3s+8r+d. Checking one more point than
that bound proves both identities for every nonnegative integer j.

[Sixteen recurrences](periodic.json) passed out of 29. Ten use
row 136 and six use row 140. The other 13 had no fit through degree
16. All 48 changes to the two numerators and the denominator failed.
These are consequences of two parents. They earn no separate family
or formula credit.

    cargo build --offline --release -p discover -p bench --bin periodic -p verify --example periodic
    python3 -I tools/v9/periodic.py --generate
    python3 -I tools/v9/periodic.py

## Study 277. Compare compressed paths

Use every fit with r+s≤4. This gives five paths per parent.
Select the first complete period meeting the [same bound](DIAGONAL.md#studies-274-and-275-measure-the-cost-of-exact-sums).
The bound decreases because each increase in N decreases or preserves
the first term. A shift from y to y+1 reduces it by at least the
factor y²/(y+1)². The [audit](period_cost.py) independently checks
every sum and terminal term by the original ratios and factorials.

Use the same [binary splitting code](../../crates/discover/src/bin/path_sum.rs)
for all fitted recurrences. Rotate and reverse the order. Measure
ten runs after two warmups. Times exclude the fit, replay, choice
of budget and conversion of the final fraction. All 30 checks passed.

| Parent | Bits | Original (r,s) | Original µs | Fastest (r,s) | Fastest µs |
|---|---:|---|---:|---|---:|
| 136 | 128 | (1,1) | 62.2 | (1,2) | 46.6 |
| 136 | 512 | (1,1) | 518 | (1,2) | 407 |
| 136 | 2,048 | (1,1) | 4,942 | (1,2) | 4,129 |
| 140 | 128 | (1,0) | 5.42 | (1,2) | 2.50 |
| 140 | 512 | (1,0) | 30.8 | (1,1) | 12.7 |
| 140 | 2,048 | (1,0) | 310 | (1,1) | 112 |

[Recorded times](period_cost.json) are medians on one machine. At
128 bits the two leading cubic choices differed by less than 1%.
At 2,048 bits the best cubic period used 216 blocks. The (2,1)
period used only 135, but its denominator was 13,745 bits against
9,549. The best step count need not give the best time.

    cargo build --offline --release -p discover -p bench --bin path_sum
    python3 -I tools/v9/period_cost.py

## Study 278. Predict and verify the least degree

A common representation of degree d≤16 also gives 17−d independent
solutions at degree 16. Multiply A,B,C by 1,j,…,j^(16−d).
Independence follows because C is nonzero. At degree 16 there are
17 unknown denominator coefficients. The rank of the system of
order-17 differences is therefore at most d.

The [search](../../crates/discover/src/generalize/shifted_wz/periodic.rs)
reduces the differences modulo 1,000,003. The resulting rank gives
a lower bound. A denominator divisible by the prime disables this
shortcut. A low rank costs extra trials. It cannot skip a valid fit.
The search still requires the usual exact fit and replay.

The [verifier](../../crates/verify/src/shifted_wz/periodic.rs)
uses the full system with three sets of coefficients. To prove
a lower bound d it tests degree at most d−1. At each of 35 indices
it recomputes both ratios from the parent. Clear denominators and
require full column rank. Integer row operations produce a triangular
minor whose diagonal product is nonzero modulo 1,000,003. This implies
full rank over the rationals. A solution at any lower degree would
give a nonzero vector in the nullspace.

All 16 positive fits have the least possible maximum degree for
this representation. For all 13 misses the required degree is at
least 17. The [audit](period_rank.py) rejected every increase of
a proved minimum by one. Both search orders returned identical results.

| Cases | Count | Ascending search, seconds | Rank first, seconds |
|---|---:|---:|---:|
| Fit found | 16 | 7.621 | 2.133 |
| No fit through 16 | 13 | 84.986 | 0.005 |
| Total | 29 | 92.607 | 2.138 |

[Measurements](period_rank.json) use one run per method per case.
The order alternates. These times cover fitting with data in memory.
They exclude sample generation and independent verification. Most of
the 43.3× gain came from failures. The positive cases improved by 3.57×.
This is a comparison on public examples, with no independent transfer credit.

The [literature check](DIAGONAL_REVIEW.md#a-positive-match-for-a-generated-series)
matched the cubic period (1,1) to a 2014 formula.

    cargo build --offline --release -p discover -p bench --bin period_bench -p verify --example period_min
    python3 -I tools/v9/period_rank.py --generate
    python3 -I tools/v9/period_rank.py

## Study 279. Include sample generation and verification

Clear each sequence's denominators once before taking differences.
Apply fraction-free elimination to the resulting integer matrix.
At each pivot divide the cross products by the previous pivot.
Check every remainder. If a division fails, use the original rational
solver. Back substitution uses exact rationals. Retain the rank test
in both methods.

The [comparison](period_pipeline.py) includes source replay, generation
of 35 sample pairs per path, process startup, fitting, and independent
verification of all positive results and degree bounds. Each process
has the same input restrictions. Both methods reproduced all 29
outcomes exactly. The [three runs](period_pipeline.json) per method
gave median total CPU times of 4.066 seconds for rational elimination
and 2.473 seconds for integer elimination. The latter still used
1.842 seconds for samples, process startup and fitting. Compute each
sample directly from its own period next.

    cargo build --offline --release -p discover -p bench --bin periodic -p verify --example periodic --example period_min
    python3 -I tools/v9/period_pipeline.py

## Study 280. Generate all samples from the parent in Rust

The previous generator calculated the full prefix for each j and
subtracted consecutive sums. Only the current period contributes to
that difference. The [Rust generator](../../crates/discover/src/bin/path_sum.rs)
starts with the parent proof. It recovers the score and the policy.
It enumerates the coprime slopes and forms 35 local pairs per path.
Within each period it increases N first. Independent replay increases
y first. The generator uses no catalog answers or saved fits.

The [comparison](period_pipeline.py) keeps the integer solver and
rank test in both arms. It includes all source replay, generation,
fitting and verification. The local arm also checks the two policies.
The original arm uses a process per path. The local arm uses one
per parent. Thus process count, implementation language and the
amount of arithmetic all change.

All 29 outcomes agreed. [Three runs per arm](period_local.json)
gave median CPU times of 2.221 seconds for prefix subtraction and
0.760 seconds for local generation. Median generation and fitting
times were 1.701 and 0.242 seconds. Source replay now takes more
time than the local search. These results concern the two public
parents used to design the methods.

    cargo build --offline --release -p discover -p bench --bin path_sum --bin periodic -p verify --example periodic --example period_min --example greedy_path
    python3 -I tools/v9/period_pipeline.py --local
