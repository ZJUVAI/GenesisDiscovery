# Transfer to ten operations

## Study 199. Frozen sample orders

The [protocol](PROTOCOL.md) fixed the groups and score before input
generation. [Training replay](../../sample_feedback.json) selected
Lines with 64 queries against 73 for Axes, 82 for Total and 98 for
Prefix. The [source digests and seed](frozen.json) reproduce the
[40 cases](cases.json). Each operation has four fresh input objects.
No V7 or benchmark input was used.

The [learner](../../../../crates/discover/src/bin/blind_fit.rs) requests
a grid point before receiving responses. The separate [point evaluator](oracle.py)
sends exact values for the active slots. The learner sees neither the
operation names nor problem definitions. It tries total degrees zero
through five. It must obtain enough independent equations for a unique
polynomial of the proposed degree. If earlier samples contradict the
model, discard it. The [checker](../../../../crates/verify/src/families.rs)
uses symbolic polynomial operations on the original definitions. It
receives no samples. Separate processes restrict file access with
Landlock. The only feedback on a candidate is whether to continue.

All 40 cases passed under each order. All 40 answer polynomials were
different. The 640 runs are paired comparisons on the same inputs.
They earn no distinct formula credit. A repeat reproduced the full
[transcript](trials.json.gz). Preflight covered 11 controls on all
16 orders. The table gives total queries over four cases per row.

| Operation | Prefix | Total | Axes | Lines |
|---|---:|---:|---:|---:|
| Signed area | 88 | 52 | 64 | 52 |
| Determinant | 88 | 52 | 64 | 52 |
| Distance | 76 | 42 | 52 | 42 |
| Scheduling | 88 | 52 | 64 | 52 |
| Polynomial maximum | 88 | 52 | 64 | 52 |
| Differential operators | 88 | 52 | 64 | 52 |
| Shortest path | 88 | 52 | 64 | 52 |
| Rotation classes | 88 | 52 | 64 | 52 |
| Independent sets | 88 | 50 | 60 | 50 |
| Sign moments | 76 | 42 | 52 | 42 |
| **All** | **856** | **498** | **612** | **498** |

Lines had zero wins, ten ties and zero losses against Total.
The twelve shuffle totals were 498, 509, 507, 498, 498, 511, 498,
498, 498, 509, 512 and 498. The median was 498.

## Study 200. Check the source of the result

The ten operations have separate definitions and proof steps as listed
in the protocol. No group reads proofs from another. The graph checks
use vertex removal and path bounds. The optimization checks use adjacent
exchanges, orthogonal projection and a factored polynomial gap.
The remaining checks use a triangle fan, the product rule, a rotation
average, a finite expectation and signed determinant expansion.

For sample selection they share a stronger dependency. Once the
degree d is known, the first full rank for (d+1)(d+2)/2 coefficients
depends only on the grid and order. A polynomial of lower degree cannot
pass the symbolic check. The [audit](audit.py) predicted all 640 query
counts from this fact. The 40 cases give four cost profiles. There are
11 quadratics, nine cubics, 13 of degree four and seven of degree five.
Thus the ten proof checks give **one sampling construction** under the
strict transfer rule. This does not satisfy the ten independent group
criterion. There is no gain over Total or the median shuffle.

Increasing each accepted constant by one failed all 40 checks.
Sending each answer to the next input also failed all 40 checks.
These are additional negative tests. They do not affect the score.

## Reproduce

Run from the repository root. The saved run requires only the verifier,
the pilot replay example and Python. The two fresh-run commands require
the learner. The generator refuses to overwrite the first inputs.
The repeat command compares the full transcript without replacing it.

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cargo build --offline --release -p verify --example v8_replay --example family_replay -p discover --bin blind_fit -j 8
python3 -I tools/v9/evaluation/methods/run.py
python3 -I tools/v9/evaluation/methods/audit.py
python3 -I tools/v9/evaluation/methods/run.py --preflight
python3 -I tools/v9/evaluation/methods/run.py --generate
```

## Study 201. Recover a polynomial from ratios

This is a public diagnostic on the same inputs after opening them.
Supply f(1,1) to fix the scale. At each requested point return the
ratio f(p+1,q+1)/f(p,q) as a reduced pair of integers. A zero lower
value uses (0,1) if the upper value is nonzero. Two zeros give (0,0)
and no equation. The [solver](../../../../crates/discover/src/generalize/ratio_fit.rs)
uses the resulting linear equations in polynomial coefficients. It
submits a fit only when all solutions are proportional and the anchor
fixes a unique scale. As before, symbolic replay decides acceptance.

The [four orders](ratios.json.gz) each solved 40 cases. The query totals
excluding the 40 anchors were 616 for Prefix, 458 for Total, 575 for
Axes and 458 for Lines. A ratio needs two evaluations if neither is
cached. These costs cannot be compared directly to study 199. Total
and Lines tied again. At fixed degree there was one difference. Axes
needed 13 ratios for case 22 and nine for each other quadratic.

To see why, put d = p−q. The checked answer to case 22 is

    f = 2 ((d−2)p + d−1).

The first twelve Axes queries have d in {−1,0,1}. Add the polynomial
d p + d(1−d)/3 to f. The anchor is unchanged. The new polynomial
is a constant multiple of f on each of those three lines, so the
observed ratios agree. At the thirteenth point d = −2 and the ratios
differ. The rank calculation explains why the earlier fit was ambiguous.

Run `python3 -I tools/v9/evaluation/methods/ratios.py` for replay.
Build `cargo build --offline --release -p discover --bin ratio_fit`
and append `--generate` to repeat discovery.

## Study 202. Choose a ratio that separates candidates

At the smallest degree still under consideration, find a basis of
polynomials satisfying all ratio equations so far. At each unused
grid point, evaluate the basis at the point and its diagonal neighbor.
Prefer the first point where these two rows are independent. Any
nonzero observed pair there gives a new linear constraint. When this
test fails everywhere the search keeps the original order. A double
zero still gives no equation in this experiment.

The [adaptive record](adaptive.json.gz) gives 458 ratios and 40 anchors
for every order. Prefix saved 158 ratios and Axes saved 117.
Total and Lines saved none. Case 22 needed five ratios with Axes.
The grid indices were (0,0), (0,1), (1,1), (1,0), (0,2). The last
one was the thirteenth original query. The [independent driver](ratios.py)
checks row ranks with integer elimination and replays every accepted
answer. Run `python3 -I tools/v9/evaluation/methods/ratios.py --adaptive`
and add `--generate` to repeat search. This is a public diagnostic.
