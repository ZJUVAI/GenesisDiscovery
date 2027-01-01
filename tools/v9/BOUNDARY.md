# Learn a boundary from a proof

A boundary is the factor B in the [telescoping identity](README.md#transfer-of-a-proof-by-telescoping).
The [Rust search](../../crates/discover/src/generalize/boundary.rs) can copy
the shape of B from a checked proof. It must find the scale again.

## Public experiment

Each run starts with 41 direct proofs and five integral squares. Search
receives 34 unsolved direct inputs and nine unsolved square inputs. The
driver shuffles them and replaces their row numbers with sequence numbers.
It rotates the order of the methods. Each method starts with empty memory.
All methods check each successful proof before storage. Each prediction
must use a different parent and child. The engine compares first terms,
targets and exact term ratios to exclude equivalent sequences.

All methods proved the same 30 of 43 rows. A call below means one entry
into the general solver. That solver can skip a fit or try many degrees.
CPU time includes search and independent batch replay. It excludes the
initial proof bundle check. These times apply only to this experiment.

| Experiment | Method | Calls | Median CPU, ms |
|---|---|---:|---:|
| [59](boundary_reuse.json) | General solver | 39 | 2198.95 |
| 59 | First try B proportional to m | 23 | 2203.11 |
| 59 | First try learned B | 19 | 2195.37 |
| [60](boundary_rank.json) | General solver | 39 | 2212.13 |
| 60 | Add the rank test | 39 | 258.98 |
| 60 | Rank test and linear B | 23 | 246.03 |
| 60 | Rank test and learned B | 19 | 251.29 |
| [61](boundary_corrected.json) | Rank test | 39 | 267.54 |
| 61 | Rank test and fixed correction | 35 | 255.96 |
| 61 | Rank test and learned correction | 36–37 | 260.18 |

The rank test gave an 8.54× speedup in study 60. Learned shapes skipped
easy fits. They did not show a clear time gain over the fixed rules.
These public cases cannot establish transfer to unseen problems.

## Ordinary boundary

When B(0)=0 and B(1) is nonzero, store B divided by B(1).
The first terms determine B(1) = (T₀−S₀)/S₁. Check the second term.
If it agrees, submit the full proof for exact replay.

The general solver samples y(i) = sum of (Tⱼ−Sⱼ) for j below i,
divided by Sᵢ. If B=P/Q fits and both degrees are at most six,
then Q(i)y(i)=P(i). The seventh difference of P vanishes. Fifteen
samples give eight linear equations in the seven coefficients of Q.
Clear denominators and use exact integer elimination. Rank seven rules
out every nonzero Q. Lower rank only permits more search. The test
leaves the correction path open. Tests cover all 49 degree pairs.

## Correction

Some proofs add C(m) Sₘ to the telescoping identity. Store the degree
of the polynomial B and the polynomial H=C/C(0). The new parent supplies
its scale z. Compute the positive rational square root r of 1−z.
Set C(m)=B(0) r H(m). For a degree d boundary, solve d+1 equations
for the coefficients of B, starting at m=0.

    Tₘ/Sₘ − 1 = B(0) r H(m) − B(m) + B(m+1) Sₘ₊₁/Sₘ

The verifier checks the correction recurrence, the initial value and
the full term identity. A failed prediction returns to general search.

The four proofs shared H(m)=1+2m and degree one. The fixed rule uses
this information in advance. The learned rule first needs a proof
from a different parent. It predicted two, three and two cases across
three orders. With fresh memory for each ordered pair, all eight
transfers between parents 82 and 86 passed. The eight pairs with
the same parent gave no hints. The two parents use the same integral
shape with different scales. These pairs test one mechanism.

## Repeat

Build the [release binaries](README.md#search-and-reproducibility) and
generate a fresh catalog first. Use a new directory for each command.

```sh
python3 tools/v9/boundary_reuse.py results/v9/catalog results/v9/ordinary
python3 tools/v9/boundary_reuse.py results/v9/catalog results/v9/rank --rank
python3 tools/v9/boundary_reuse.py results/v9/catalog results/v9/correction --corrected
python3 tools/v9/test_boundary.py
cargo test --offline --workspace --lib boundary::
```

## Generate a series and hide its proof

The [reverse test](reverse_boundary.py) adds either +m^d or −m^d
to the four verified boundaries for d from two through six. Each
change preserves the initial boundary and its correction. Write U/V
for the parent term ratio. Compute

    A(m) = (1+C(m)−B(m)) V(m) + B(m+1) U(m).
    T₀ = S₀ A(0)/V(0).
    Tₘ₊₁/Tₘ = U(m) A(m+1)/(V(m+1) A(m)).

Replay checks the new statement before the trial. The driver compares
each sequence with the seeds, the parents and earlier outputs by exact
cross products. All [40 sequences](reverse_boundary.json) differed.
They share one construction and receive no new theorem credit.

The next process receives the statements, both verified parents and
one example statement from the other parent. It gets no construction
parameters or child proofs. It solves the example first. Copying its
boundary degree gave zero direct predictions. A new degree estimate
gave 40. To see why, put R=T/S. The coefficient of 1/m in
R(m+1)/R(m) equals the degree of its numerator minus that of its
denominator. Subtract the normalized coefficients of the parent
and goal ratios in the order goal minus parent. Here the correction
has degree one and B has higher degree. The parent rate differs from
one. Thus the leading term of B cannot cancel and the gap gives d.
For other inputs cancellation can change this estimate. Replay and
the general solver remain necessary.

[Four rotations](boundary_controls.json) measured CPU including replay.
Each method recovered all 40 proofs after fallback. The example count
is two because each direction starts in a fresh process.

| Method | Example statements | Direct predictions on 40 goals | Median CPU, ms |
|---|---:|---:|---:|
| General solver with rank test | 2 | 0 | 862.25 |
| Learned correction with degree estimate | 2 | 40 | 510.87 |
| Fixed correction with degree estimate | 2 | 40 | 476.91 |
| Learned rule without examples | 0 | 0 | 724.66 |

The fixed rule already knows the correction. It matched all predictions.
The run without examples measures the effect of removing the source
proof. It has two fewer statements. This test measures related inputs.
It gives no estimate for independent families.

```sh
python3 tools/v9/reverse_boundary.py results/v9/reverse-boundary
python3 tools/v9/boundary_controls.py results/v9/reverse-boundary results/v9/controls
```

## Derive the correction without an example

Write H=C/C(0). The [correction check](../../crates/verify/src/series.rs#L767)
requires H(0)=1 and

    (2m+2) H(m+1) U(m) = z (2m+1) H(m) V(m).

Generate seven values from this recurrence. Interpolate a polynomial
of degree at most six. Check the full polynomial identity by exact
multiplication. For each degree from zero to six a regression test
changes U by a product that vanishes at the six sample indices.
The seven values stay the same. The full identity rejects all seven
changes. These are tests of the polynomial calculation alone.

### Why the shape is always the same here

The current [half-power substitution](../../crates/verify/src/series.rs#L297)
sets q=z h² and the weight to c h′. It requires h(0)=0 and h(1)=1.
Let Aₘ=binom(2m,m)/4^m. Integrating the derivative of h^(2m+1)
gives the parent term exactly.

    Sₘ = c Aₘ z^m / (2m+1).

All terms are nonzero. The correction recurrence forces
H(m) Sₘ = c Aₘ z^m. Thus H(m)=2m+1 at every nonnegative integer.
Polynomial equality follows. This argument applies to all parents
accepted by this substitution. A different scale, exponent or change
of variable cannot produce a different H here. This deduction explains
the fixed rule. It gives no extra family credit.

### When the degree estimate fails

On row 111 the leading coefficient of C is 25/2. The contribution
of the linear part of B is 8(z−1)=−25/2. They cancel. The new
predictor tries the larger of the degree gap and the degree of H.
This is a search hint. The verifier checks each predicted proof.

On the [43 public inputs](boundary_parents.json) the prediction
covered all four corrected proofs. The fixed shape with the raw degree
gap missed row 111. Both methods reached 30 proofs after fallback.
On the [40 generated inputs](boundary_infer.json) no example was given.
Three rotations gave a median of 1077.22 ms for general search,
608.71 ms for inference and 598.64 ms for the fixed shape. All 40
predictions passed with either shortcut. This is a comparison within
one construction. It provides no evidence of a speed gain from learning.

```sh
python3 tools/v9/boundary_reuse.py results/v9/catalog results/v9/parents --infer
python3 tools/v9/boundary_controls.py results/v9/reverse-boundary results/v9/inferred --infer
```

## Study 171. Compare combinations at one geometric rate

Take the 23 rational catalog rows whose four product powers are zero.
Add the elementary log 2 result from [study 166](DOUGALL.md#study-166-generate-series-from-the-two-starts).
Use the monic rational weights in the product records. Monic means
that each leading coefficient is one. Start every weight at j = 1.
These normalized weights can differ from catalog terms by a scale
or by a missing term at zero. We count identities of the normalized sums
only. No catalog entry changes level.

For 0 < |z| < 1 write S(W) = Σ_{j≥1} z^(j−1) W(j).
The [Rust search](../../crates/discover/src/generalize/series_product/residual.rs)
groups weights by z. It looks for a representation

    W(j) = R(j) + z B(j+1) − B(j).

R is a sum of powers 1/(j+r/12)^m with −11 ≤ r ≤ 0.
Use one representative per integer shift and pole order. B can contain
a polynomial and shifted powers. The search reads the denominator
to select the powers. It fits all coefficients with rational arithmetic.

The [verifier](../../crates/verify/src/series_product/residual.rs)
checks that no denominator vanishes at positive integers. It checks
the identity after clearing denominators. Let d be the sum of the
orders in R plus twice the sum of the orders in B. For W = U/V,
a degree bound is d + max(deg U, deg V + degree of the polynomial
part of B). One more point than this bound proves the identity.
All powers in B have positive bases for j ≥ 1. Its polynomial growth
and |z| < 1 imply z^N B(N+1) tends to zero. Thus

    S(W) = S(R) − B(1).

To compare several weights, find linear combinations that cancel every
coefficient of R. The verifier checks each cancellation and the constant
term. It checks distinct final pivot positions to exclude redundant
relations. The audit also computes the rank independently. The scope
is rational boundary correction at one rate. Special values of the
sums can give additional identities.

A regression test combines 1/j and 1/(j−1/2) at z = 1/2.
Shifting both arguments by one doubles each sum. The two initial
terms contribute a correction of −6. Removing this correction fails.

The [public run](residual.py) covered 24 weights at 14 rates. The
[records](residual.json.gz) contain seven relations. Each uses two
weights and has zero constant term. The search could not reduce the
generated log 2 weight to a combination of rows 74 and 97. Its integer
pole remains. Four damaged inputs failed. Run `python3 -I tools/v9/residual.py`
to check the results. Add `--generate` without `-I` to repeat search.

## Study 172. Require two parents and a nonzero endpoint

The [paired controls](residual_controls.py) use three rates and six
pairs of pole orders m,h. Use W₁ = 1/j^m, W₂ = 1/(j−1/2)^h and
B = 1/(j−1/3)^h. The target is

    (m+1) W₁ − 2h W₂ + z B(j+1) − B(j).

The sum needs both parents and the correction −(3/2)^h.
Add 1/(j−1/4) to a copy of each target. This adds a pole class
absent from both parents. Shuffle all 36 triples. Only the weights
and rates enter discovery. The search recovered all 18 relations
with the correct constants. Each altered triple had rank three.
Replay checked 108 weight reductions. The rank test excludes only
this form of reduction. All triples are constructed controls.

Run `python3 -I tools/v9/residual_controls.py` to check the
[records](residual_controls.json.gz). Repeat search with
`python3 tools/v9/residual_controls.py --generate`.

## Study 173. Group consecutive terms at different rates

The [search](../../crates/discover/src/generalize/series_product/residual.rs)
uses the same 24 weights as study 171. It picks powers that match the
largest available set of rates. A tie favors the smaller total stride.
The choice is greedy. It need not give the best partition.

For stride d, each original index is d(j−1)+t with j ≥ 1 and
1 ≤ t ≤ d. A residual term c/(j+r/12)^m at rate z splits into d
terms at rate z^d. The term for t has coefficient c z^(t−1)/d^m and
offset (r/12+t−d)/d. Absolute convergence permits this grouping.
The constant −B(1) stays fixed. The [verifier](../../crates/verify/src/series_product/residual.rs)
checks each original weight and independently expands the residuals.
Every rate, offset and order must cancel. The constants must cancel too.

| Maximum stride | 1 | 2 | 3 | 4 | 6 | 8 | 12 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Independent relations in the chosen partition | 7 | 11 | 11 | 13 | 13 | 13 | 13 | 13 |

The [audit](blocks.py) also computes 25 consecutive blocks per distinct
input and stride directly from the original weights. It subtracts the
boundary contribution at both ends. The ranks of these finite columns
match the bounds from the checked relations in all eight runs. This
checks 1,375 blocks. Four damaged inputs failed.

The generated log 2 series with first term 5/8 equals row 13 with
pairs of terms. Its term at j ≥ 1 is

    1/(2^(2j−1) (2j−1)) + 1/(2^(2j) 2j).

The first pair is 1/2 + 1/8. The audit checks the exact ratio against
the generated series. Exclude this repeat. Five generated cases remain
outside this comparison. No priority assessment follows.

Run `python3 -I tools/v9/blocks.py` for the [saved proofs](blocks.json.gz).
Run `python3 tools/v9/blocks.py --generate` to repeat discovery.

## Study 174. Exclude grouping at any positive integer stride

Compare each of the five remaining generated sums to the 99 rational
catalog terms. Allow consecutive groups of u terms on the left and v
on the right. Allow a constant multiple of the right group plus a
difference of a rational multiple of the right group. An integer shift
or omission of a finite prefix does not affect this test. We test the
term identity on the tail. We do not exclude other sum identities.

Write each term as H(j) W(j). Here W is the checked rational weight,
and H(j+1)/H(j) = h(j) is the rate times the checked product of linear
factors. We can work beyond all finite zeros and poles. A block of d
terms starting at dj is H(dj) times a nonzero rational function.
Indeed the ratio of that function to W(dj) tends to 1+z+...+z^(d−1),
which is nonzero for 0 < |z| < 1. A proposed correction therefore
requires a rational quotient of the two grouped terms.

The [search](../../crates/discover/src/generalize/series_product/grouping.rs)
compares the signed orders of zeros and poles of h modulo integer shifts.
A rational multiplier has zero effect on these orders by study 170.
Each nonzero order at offset x in [0,1) occurs at d distinct offsets
(x+i)/d for i from 0 through d−1. Thus u times the left support size
must equal v times the right support size. A single empty support
precludes a match. With both nonempty, the sizes fix a least stride
pair. A common expansion is injective on order lists. Hence a mismatch
at the least pair excludes every multiple. Unequal absolute rates at
this pair also exclude every multiple.

### Opposite signs at the least pair

Use this test only when the least left stride is one. Assume equal
order lists and opposite rates after the least grouping. The right
product then has step −h times a rational shift quotient. To see this,
pair linear factors of its quotient by −h in each integer class.
Each pair differs by an integer shift. A finite product of consecutive
factors gives its shift quotient. The leading constant is one. Absorb
the resulting rational factor into the right weight V.

On rational functions set D f(j) = h(j) f(j+1). For any further
common grouping by k the signed rates require k even. After division
by the common product, a correction would give

    (1+D+...+D^(k−1)) W = (1−D+...−D^(k−1)) V + (D^k−1) C.

These are rational identities since equality holds at infinitely
many integers. Each side has the common operator 1+D²+...+D^(k−2).
It is injective on rational functions. On a nonzero function its
leading coefficient at infinity is multiplied by a positive sum
of even powers of the limiting rate. Cancel it. This gives

    (1+D) W = (1−D) V + (D²−1) C.

Adding (1−D) W implies W = (1−D) R for some rational R.

The [verifier](../../crates/verify/src/series_product/grouping.rs)
checks that all denominator roots of W lie in [0,1) on the twelfth
grid. Suppose W has a pole of order m at x. All zeros and poles of
h lie in [−1,0). In the class x plus integers, R cannot have a pole
above x. Its last such pole would remain in W. Thus R has a pole of
order m at x. If h has zero order less than m at x−1, the pole must
propagate to x−1 and then indefinitely to the left. A rational
function cannot do this. A pole of h also forces propagation.

### Results

Of 495 pairs, 445 failed the order test and 41 failed the rate test.
The last nine failed the pole test. Opposite signs alone are insufficient.
A Rust control with two exact differences and opposite signs gives
no exclusion. Replay rejected four damaged inputs. No novelty claim.

Run `python3 -I tools/v9/grouping.py` to replay the [records](grouping.json.gz)
against the product and sum proofs. Use `python3 tools/v9/grouping.py --generate`
to repeat the shuffled search.
