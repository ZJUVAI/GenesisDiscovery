# Reuse three proofs by shifting one index

Can the same operation recover both families in the
[earlier test](ORDER_TRANSFER.md)? Yes. All eleven shifted sums match
individual coefficients. All five split sums match combinations.
One substitution proves the second match for every order.

## What the engine checked

The [search](../../crates/discover/src/generalize/wz/transfer.rs) takes
three pairs of functions from the proofs of rows 2, 10 and 45.
It checks the parent proof before it removes the weight of each pair.
It then shifts the second index and expands both parameters.
The [verifier](../../crates/verify/src/wz/transfer.rs) checks the original
polynomial identity again. It uses a different expansion method.

| Source | Sign in the sum | Orders | Coefficients |
|---|---|---|---|
| Row 2, factorial | alternating | 3 to 11 | 25 |
| Row 10, factorial | positive | 2 to 10 | 25 |
| Row 45, product | positive | 2 to 10 | 25 |

There are 60 coefficients that use the shift and 15 controls with no
shift. Both positive pairs give the same normalized sum at order two.
The 74 remaining vectors have rank 74 over the rationals. This test
treats harmonic terms as formal symbols. It separates sign and order.
It cannot establish independence under other series transformations.
All results use the same cancellation method. We give them no separate
credit toward the independent group or formula targets.

## Boundary calculation

Use the notation of [the pair identity](WZ.md). Replace k by k−h in
each rational factor. Keep the discrete sign d^k. For the factorial
ratio use the reciprocal product of k+i−h for i from 1 to 2n+1.
The adjacent ratios still satisfy the same polynomial identity.

Set b=3−j for a factorial pair and b=2 for a product pair.
At the first boundary, with y=k+1, the summand is

```text
d^k y^(−b) (1−h/y)^(2−b) / ((1−h/y)^2−t/y²).
```

Use d=1 for the product. For a term t^i h^r set D=2i+r and w=b+D.
Its sum is binom(w−1,r) times ζ(w). If d=−1 multiply by
1−2^(1−w), from separating the even denominators.

At the other boundary remove e^m / (binom(2m,m) m^b). For the
factorial pair the remaining expression is

```text
(e/2) (A−B h/m+C h²/m²+E t/m²)
  × product((1−h/i)^−1, i=1..2m)
  × product(1−t/i², i=1..m−1) / ((1−h/m)²−t/m²).
```

For the product pair use e=1. The remaining expression is

```text
(A−B h/m) × product(1−s t/i², i=1..m−1)
          / product((1−h/i)²−t/i², i=1..m).
```

For each fixed degree, expanding a product adds at most a constant
times (1+log(2n+k+2))^D to the bound as a multiplicative factor.
Indeed the sum of first reciprocal powers grows at most logarithmically.
All higher reciprocal powers have bounded sums. Apply the bounds in
[WZ.md](WZ.md#why-the-boundary-identity-holds) coefficient by coefficient.
For fixed n the far G term tends to zero even with decay of only 1/k.
For F, summing the logarithmic factor against (k+1)^−2 gives at most
a polynomial in log(2n+2). The inverse central binomial factor forces
this boundary to zero as n grows. The near G series converges absolutely.
This argument justifies the limits in writing. Rust checks the algebra.

## Independent coefficient checks

Write H_p(m) for the sum of 1/i^p over i from 1 to m. Each saved tag
2p−1 represents m^p H_p(m). Tag 2p represents m^p H_p(2m).
The outer denominator is m^w after these factors are included.
The search expands the exponential of each term in the formal logarithm.
Replay sets h=x and t=l²x². Each quadratic denominator then has slopes
1+l and 1−l. The checker multiplies the logarithmic derivative by the
series and recovers each coefficient by division by its degree.
At degree D the result has degree at most floor(D/2) in l².
The values l=0 through floor(D/2) determine the polynomial exactly.
The implementation accepts D from zero through eight.

A separate calculation multiplies the finite factors directly for
m=1 through 8 and l=0 through 4. All 1,080 comparisons agree.
These checks help detect errors in the boundary equations.

## A single substitution for all split sums

The two low orders give 2a=1 and 3a²+b=1 for h=ax and t=bx².
Thus h=x/2 and t=x²/4. For the product pair s=4. Set u=x/i.
The denominator becomes 1−u. The numerator becomes (1−u)(1+u).
Every factor before i=m reduces to 1+u. At m the denominator remains.
The polynomial in front is 3−x/m. The result is exactly

```text
(3−x/m)/(1−x/m) × product(1+x/i, i=1..m−1).
```

The first boundary gives one copy of ζ(D+2) at every degree D.
Rust checks the three polynomial identities, each of degree at most two.
The factorial pairs do not have this product form. They were excluded
by the form of the test. See the [earlier source review](ORDER_TRANSFER.md).
We make no claim about priority.

## Reproduce

Build the release search and replay programs as in [README.md](README.md).
Run `python3 tools/v9/pair_transfer.py` to regenerate the
[saved evidence](pair_transfer.json). Run
`python3 -I tools/v9/replay_pairs.py` to check it without discovery.

## Which catalog sums need the shift?

The comparison includes ten public inverse binomial sums with arguments
±1/4, targets π², ζ(3), π⁴ or ζ(5), and the weights supported by
[the input filter](replay_pairs.py). Both runs use the same three pairs.
For the control keep only r=0. Exact elimination compares each target
with all permitted columns at the same order and sign. Include the
zeta multiple in each vector.

| Allowed coefficients | Direct matches | Combinations | Outside the span |
|---|---|---|---|
| No shift | 2, 10, 60 | 45, 52 | 32, 42, 44, 56, 144 |
| Both parameters | 2, 10, 42, 56, 60 | 32, 45, 52 | 44, 144 |

Rust solves for the weights independently of this comparison. It receives
only the three pairs and normalized targets. For row 32 it uses 2/5 of
the positive factorial coefficient of h and 1/5 of the product coefficient
of h. Their constant terms cancel. The sum has weights 6/5 on H₁(m)
and 3/5 on H₁(2m), with one copy of ζ(3) on the other side.

The verifier checks each selected expansion and the weighted sum.
It also [reads the original row](../../crates/verify/examples/v8_replay/source.rs)
to check the sign, order, terms and normalization. Run
`python3 tools/v9/test_pairs.py` to test eight changes to the proof,
target or source binding. All eight must fail.

Row 44 needs H₁(m) in an alternating sum. At this degree the alternating
pair gives only a constant and H₁(2m). Row 144 needs both first harmonic
terms at degree three. Neither combination of the four available columns
gives its vector. The [existing proof](WZ.md#cubic-corrections-and-row-144)
uses an extra correction. Both rows remain proved by other methods.
This public comparison tests coverage. It does not test unseen groups.

## Why the two misses persist

The [audit](replay_pairs.py) looks for a short linear test that gives
zero on every available vector and one on the target. It tries subsets
of coefficients in order of size. It checks the answer again by direct
multiplication. For row 44 one coefficient suffices. The alternating
factorial pair never generates H₁(m). For row 144 the shortest test
uses three coefficients.

Here is a general version of the second test. Work with the formal
symbols X=m H₁(m) and Y=m² H₂(m). Write [M] for the coefficient of
exactly the monomial M with no other harmonic factors. At any degree
D=r+2 with r≥1, every column from the two positive pairs satisfies

```text
3 [X^r] + 3(r+1) [X^(r+1)] + 4 [X^r Y] = 0.
```

The factorial product has no X. For the product pair let z=h/m and
v=t/m². Set the other harmonic symbols to zero. Its series reduces to

```text
(3−2z) exp(2zX + (z²−3v)Y) / (1−4v).
```

This follows by taking the logarithm of the finite products. The missing
last numerator factor contributes the reciprocal 1/(1−4v). Divide all
three coefficients by 2^r/r!. At degree r+2 the first gives 12 z^r v.
The second gives −4 z^(r+2)/(r+1). The third gives 3 z^r (z²−3v).
The stated combination cancels both powers. Linearity permits any
combination at this degree.

Row 144 has r=1. Its normalized coefficients are −9/11, 0 and 0.
The test gives −27/11. Changing the weights of the same columns cannot
recover this row. The argument concerns the formal coefficient space.
It does not exclude other identities between the infinite sums.
This is a written derivation. The offline audit checks all 42 positive
columns at degrees three through eight with exact arithmetic.

## Choose a proof method

The [Rust filter](../../crates/discover/src/generalize/wz/transfer.rs)
uses the two coefficient tests before solving for weights. A failed test
sends a target to the existing harmonic search. It cannot reject a claim.
The positive test requires the product scale and numerator used above.
The alternating test needs only the absence of X.

Run `python3 tools/v9/pair_cost.py` with both release programs built.
The driver tries each of the six possible method orders once.
It measures CPU for the driver and its children, including process startup,
method selection in Rust, search and independent catalog replay.
It prepares the inputs for all methods before timing. The original cost
of finding the three pairs is excluded. Each method uses two search
processes and two replay processes. All ten public targets passed every time.

| Method | Sent to harmonic search | First median CPU | Repeat median CPU |
|---|---:|---:|---:|
| Direct fit by input form | 5 | 60.79 ms | 60.11 ms |
| Try combinations first | 2 | 63.56 ms | 68.34 ms |
| Test coefficients first | 2 | 61.43 ms | 61.60 ms |

The [first run](pair_cost_first.json) overlapped build checks. The
[repeat](pair_cost.json) followed them. Both reuse methods sent only
rows 44 and 144 to harmonic search. The tests saved two failed fits
but gave no clear gain over direct fitting. Keep the direct method
as the default. The comparison uses the same cases that exposed the
two failures. It gives no independent transfer result.

## Reuse an expansion within one batch

The search now keeps each checked expansion by pair position and degree.
It discards the table when the batch ends. Each output still includes
its full evidence. The independent process replays every proof.

Run `python3 tools/v9/pair_cost.py --batch` for the
[ten public rows](pair_batch.json). In this run direct fitting took
74.72 ms. Selection took 79.80 ms. Selection with shared expansions
took 79.21 ms. All values are medians of six runs including replay.
The gain from sharing was small. Direct fitting remains the default.

Run `python3 tools/v9/pair_grid.py` for the
[74 distinct formal vectors](pair_grid.json). The driver removes the
repeated vector, alternates method order and requires equal witnesses.
With six runs per method the median fell from 1,141.41 to 644.96 ms
including replay. This is a factor of 1.77. Each of the six paired
comparisons favored sharing. These targets come from the same three
pairs used to solve them. This measures repeated work in the solver.
It provides no evidence of transfer to unrelated problems.

Run `python3 tools/v9/test_pair_batch.py` to reverse the input order
and compare all 75 outputs with ordinary search without the filter.
