# Can a sample order transfer to another proof?

## Public pilot protocol

Use a six by six grid with coordinates x,y from zero to five.
The engine sees only the input and the sampling policy.
Query one point at a time. Stop when the exact equations have full
rank. A dependent row still counts as a query. A failed independent
check gives no credit. Compare all methods at the minimum possible
sample count for the specified model and again at 36 points.
A lower sample count need not mean lower CPU time.

Use the four schedules below. Break ties by x+y and then x.

1. Prefix goes in order of x, then y.
2. Total uses x+y.
3. Axes minimizes the number of earlier points on the same row or column.
4. Lines also penalizes matches on either diagonal.

Train the choice on the binomial correction alone. Use starting points
(j,m) in {2,3} times {1,2,3,4}. For each point add (x,y). Use the same
four harmonic features as the [missing term experiment](ODD.md).
Choose by fewest failures, then fewest total queries, then least sum
of x+y. Break remaining ties by the list above. Replay all training
proofs before using the winner. Freeze the choice before running any
other task. Repeat the comparison against 12 shuffles with seeds 1 to 12.
Use the same shuffle across tasks for a given seed.

| Target | Query at (x,y) | Unknowns |
|---|---|---:|
| Logarithm powers, strides 1 and 2 | Ratio of coefficient y at power x+2 to the previous power's prefix | 5 |
| Two-index cancellation, square and triple | One equation at n=x+1 and shift y+1 | 11 |
| Two-state systems, Hermite and mixed | Three signed minors at parameter x and time y | 16 per minor |

Normalize the last coefficient of each rational model to one.
For state systems use all monomials of degree at most three in each
variable. Each point gives all three responses. Retain the target order
above. These are six public tasks. The two series methods share a
dependency in the [strict audit](INDEPENDENCE.md). No test here counts
as a fresh evaluation group. All data stay outside the discovery process
except the stated inputs.

## Pilot result

On eight binomial inputs, Prefix used 44 queries. The other three
orders used 32 each. Total won the distance tie with 32 against 96
and 104. Training took 129.61 ms including the trace audit.
The [saved pilot](sample_transfer.json) gives these results.

| Order | Power queries | Cancellation queries | State queries | Total queries | Solved at model size | Median CPU ms |
|---|---|---|---|---:|---:|---:|
| Prefix | 8, 8 | 19, 19 | 22, 22 | 98 | 0/6 | 36.50 |
| Total | 5, 5 | 12, 12 | 24, 24 | 82 | 2/6 | 36.61 |
| Axes | 8, 8 | 12, 11 | 17, 17 | 73 | 1/6 | 38.97 |
| Lines | 5, 5 | 11, 11 | 16, 16 | 64 | 6/6 | 44.96 |

All orders gave identical proofs within 36 queries per task. The median
shuffle used 66 queries. Five of twelve shuffles used 64. The initial
choice lost to the median shuffle. Lines used the fewest queries among
the four fixed orders. It also took the most CPU time.

## Transfer to optimization

Use the six pilot tasks as training data. The same selection rule
now chose Lines. Freeze [the training record](sample_feedback.json),
[protocol](evaluation/optima/PROTOCOL.md) and test inputs before
opening the test cases. The proof methods were public. Only the input
parameters were fresh. The [saved test](sample_optima.json) contains
one copy of each pair of proofs. The driver compared every copy.

| Order | Four minima | Four upper bounds | Total queries | Solved at model size | Median CPU ms |
|---|---:|---:|---:|---:|---:|
| Prefix | 52 | 16 | 68 | 4/8 | 281.32 |
| Total | 32 | 16 | 48 | 8/8 | 287.66 |
| Axes | 40 | 36 | 76 | 0/8 | 286.88 |
| Lines | 32 | 16 | 48 | 8/8 | 287.01 |

All methods solved all cases within 36 queries each. The median shuffle
also used 48 queries. Feedback gave no gain over Total here.
[The pilot times](sample_cost.json) cover eight rotations.
[The optimization times](sample_optima_cost.json) cover four.
Both include search and independent Rust replay. They exclude input
preparation and the separate Python rank audit.

Use positive parameters p and q. For a quadratic A x² + B x + C,
the coefficients are affine functions of p and q. Each query evaluates
the objective at its vertex for that input. Fit a quadratic numerator
over an affine denominator with constant term one. Verify a lower
bound for all real x and give an x that attains it.

For the sphere, all n coordinates are positive. Their squares sum
to M. Sum 1/(p + q xᵢ²) over the coordinates. Query a boundary point
where only one coordinate is nonzero. This point lies outside the
domain. The verifier requires both a strict upper bound and an interior
point within each positive tolerance. The fitted bound equals
(n−1)/p + 1/(p+Mq). Four distinct ratios q/p suffice. After clearing
denominators, a difference of two candidate fractions has a numerator
of degree at most three in q/p. Four roots force it to vanish.
The true numerator has no common factor with the denominator for
n ≥ 2 and M > 0. Normalization then gives unique coefficients.

## A rule for singular inputs

Use a separate [public stress test](sample_structured.json). Keep the
frozen experiment unchanged. For A = 1+p+q and B = p−1, Total needs
nine queries. If B is a constant multiple of A, all four orders still
leave free coefficients after 36 queries. The minimum then equals
C − B²/(4A), an affine function. Fit it at (1,1), (1,2) and (2,1).

Otherwise choose three positive values of p. Skip any value where A
and B have a common root in q. With A = a₀+a₁p+a₂q and B defined in
the same way, skip a zero of

    a₂(b₀+b₁p) − b₂(a₀+a₁p).

This expression is affine and nonzero as a polynomial. At most one
of the first four values must be skipped. Take four, three and one
successive q values starting at one on the three retained lines.

**Why eight points suffice.** Consider the difference of two solutions
to the linear fit. Write U for the change in the quadratic numerator.
The change in the normalized denominator is V = up+vq. The cubic

    H = 4 A U − (4 A C − B²) V

vanishes at all eight points. Its restriction to the first line has
four roots. Thus the first line divides H. The quotient has degree at
most two and vanishes at three points on the second line. The second
line also divides H. Evaluate H on each of these lines at the root
of A in q. Since B is nonzero there, V vanishes at both roots.
The two points lie on A = 0, which misses the origin. A linear form
through the origin that vanishes at both must be zero. Now U vanishes
at all eight points. The first two lines divide U, and the last point
forces the constant quotient to vanish. This proves uniqueness.
The Rust verifier checks the actual bound and witness separately.

| Order | Queries | Solved within eight | Solved within 36 |
|---|---:|---:|---:|
| Prefix | 457 | 0 | 18 |
| Total | 367 | 11 | 18 |
| Axes | 396 | 0 | 18 |
| Lines | 360 | 18 | 18 |
| Input rule | 162 | 24 | 24 |

Six examples have an affine minimum. The other 18 require eight
coefficients in this model. These are related development cases.

## Use proof feedback to stop early

Rank is the number of independent equations. At each increase in rank,
set free coefficients to zero. Try to prove the result. Continue after
failure. Keep the original full-rank policy separate. The rank of an
early success does not establish uniqueness. Independent replay checks
the mathematical claim. All three methods below use Lines.

[First comparison](sample_sparse.json), with [four timing runs](sample_sparse_cost.json).
The two groups of columns show full rank and early proof respectively.

| Public batch | Queries | Solved | CPU ms | Queries | Solved | CPU ms |
|---|---:|---:|---:|---:|---:|---:|
| Binomial | 32 | 8/8 | 27.80 | 32 | 8/8 | 28.31 |
| Pilot | 64 | 6/6 | 39.72 | 50 | 6/6 | 43.69 |
| Quadratic stress test | 360 | 18/24 | 237.38 | 162 | 24/24 | 350.81 |

The triple cancellation needed ten queries. The two state systems
needed nine and ten. Both power laws and the square cancellation still
needed full rank. The early method saved samples at extra CPU cost.

## Learn when to try a proof

Replay the previous proofs. Group successful ranks by task type.
For quadratics the ranks were 3 and 8. For state systems they were
9 and 10. Try a proof at these ranks and at full rank. Use only
the ranks from this training step. Test on [new public inputs](replay_guided.py)
with six parameter choices per construction. These include dense state
systems with two changing rows. Keep the frozen optimization test separate.

| Batch | Method | Queries | Proof attempts | Solved | Median CPU ms |
|---|---|---:|---:|---:|---:|
| Quadratic | Full rank | 264 | 6 | 6/12 | 113.80 |
| Quadratic | Each rank | 66 | 66 | 12/12 | 184.17 |
| Quadratic | Learned ranks | 66 | 18 | 12/12 | 157.47 |
| State | Full rank | 288 | 18 | 18/18 | 73.53 |
| State | Each rank | 210 | 210 | 18/18 | 59.31 |
| State | Learned ranks | 210 | 36 | 18/18 | 58.37 |

[Proof records](sample_guided.json) match for both early methods.
[CPU measurements](sample_guided_cost.json) cover three rotations.
Times include search and Rust replay. They exclude training, input
preparation and Python rank checks. The state timing difference between
early methods was under one millisecond. No reliable speed gain follows
from that difference. An unseen useful rank can be missed by this rule.
A failed attempt records when the engine tried. It does not disprove
the conjecture. These public tests add no catalog rows.

## Replay

Run from the repository root. The audit scripts read saved records.
They check the order and rank of observations. The independent Rust
checker replays the proofs against the original tasks.

```sh
cargo build --offline --release -p discover --bin v9 -p verify --example v8_replay
python3 -I tools/v9/replay_sampling.py
python3 -I tools/v9/replay_optima.py
python3 -I tools/v9/replay_structured.py
python3 -I tools/v9/replay_sparse.py
python3 -I tools/v9/replay_guided.py
python3 tools/v9/test_sampling.py
```

To regenerate reports in a working copy, run the five drivers in order.
They overwrite the corresponding reports and timing files. The first
two compare training results with the saved choices before evaluation.

```sh
python3 tools/v9/sample_transfer.py
python3 tools/v9/sample_optima.py
python3 tools/v9/sample_structured.py
python3 tools/v9/sample_sparse.py
python3 tools/v9/sample_guided.py
```

## When training misses a useful rank

Keep only the 12 earlier quadratic training cases with B = p−i.
Replay their proofs and collect the successful ranks. Only rank eight
remains. Reuse the 12 public quadratic inputs from the last comparison.
This is a deliberate stress test after inspecting the data.

| Method | Queries | Attempts | Solved | Median CPU ms |
|---|---:|---:|---:|---:|
| Training ranks | 264 | 6 | 6/12 | 220.78 |
| Also try half each learned rank | 72 | 18 | 12/12 | 268.41 |
| Try each rank | 66 | 66 | 12/12 | 177.68 |

[The extra check](sample_fallback.json) at rank four recovered every
missing proof. It cost one more sample per affine case. [Six rotations](sample_fallback_cost.json)
include reading and replaying the saved training proofs for both learned
policies. They exclude the original cost of generating that data.
The each-rank method needs no training. Every method includes Rust
replay on test outputs. Use each rank as the baseline for small batches.
Check whether one training replay can pay for itself across many batches.

Run `python3 -I tools/v9/replay_fallback.py` to audit the record.
Run `python3 tools/v9/sample_fallback.py` to replace it and its timings.

## Share one training replay across batches

Use 12 batches with disjoint values of k from 8 through 79. Each has
six affine and six rational minima. Use the same training set as the
missing-rank test. Recheck those proofs once per stream. Compare with
checking each rank and a fixed rule that tries half the model width
and the full width. The learned and fixed choices coincide here.
Repeat in all six orders. Include input construction, process startup,
trace checks and independent replay. The clock starts in the driver
after imports. Training reads existing proofs.

| Batches | Each rank, ms | Shared training, ms | Fixed ranks, ms |
|---:|---:|---:|---:|
| 1 | 257.81 | 352.96 | 227.16 |
| 4 | 1064.21 | 1047.80 | 890.64 |
| 8 | 1954.72 | 2019.71 | 1787.78 |
| 12 | 2976.81 | 2961.10 | 2697.31 |

All 144 proof pairs matched across methods. Shared training first
beat each rank on median CPU at four batches. It lost again at five
through eleven. At twelve batches it won four of six comparisons.
There was no stable break-even point. The fixed rule had the lowest
median at all twelve checkpoints. This is one public construction.
[Saved data](sample_batches.json) contain one copy of each proof.
Run `python3 -I tools/v9/replay_batches.py` to audit them. The driver
`python3 tools/v9/sample_batches.py` replaces the data and timing record.
