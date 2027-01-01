# Which proof methods work across different binomial products?

## Public diagnostic

Use the [catalog definition](../v7/auto_series/CATALOG.md) of A, B,
C and D. Give each source row the four integer exponents of these
products. Ignore the rate, weight, target, starting index and overall
scale. This groups many different sums together. It avoids credit for
a change of rate or weight alone.

These exponents are also recoverable from the ratio of consecutive
product terms. At the fractional offsets 1/2, 1/3, 1/4 and 1/6 the
signed factor counts give the four exponents. For a rational weight,
the ratio of shifted to original weight adds the same number of zeros
and poles in each class of offsets modulo one. Thus changing a rational
weight cannot change the counts. A harmonic weight has a different
form. In that case we classify only the explicit product.

Start from the verified source bindings. Recompute every proof path
with the existing operation labels. Report three levels of evidence
for reuse of a path.

1. The path occurs on two or more catalog rows.
2. It occurs on at least two distinct product groups.
3. It occurs on at least two product groups with disjoint recorded
   parent rows. Exclude a pair if either row is a parent of the other.

Also remove one entire product group at a time. Count which proved
rows still have at least one recorded path in another group. A path
that needs a removed parent cannot support the comparison. Repeat
with one row removed. Count each target row once. Keep the numeric
rows separate.

This is a retrospective coverage test. It does not train a policy.
The same algebraic substitution may connect different products.
There is no independent group, family, template or priority credit.

## Study 149 results

The original report contained 33 paths. Of these, 26
recur on multiple rows. Seven span more than one product. Each of
the seven also has a pair without a shared recorded parent.

| Path | Product groups | Rows |
|---|---:|---:|
| Modular transformation | 3 | 4 |
| Arctangent moment | 6 | 19 |
| Arctangent moment with a boundary | 3 | 9 |
| Logarithm moment | 5 | 23 |
| Logarithm moment with a boundary | 3 | 12 |
| Two-index cancellation with a binomial limit | 2 | 2 |
| Two-index cancellation with a periodic sum | 2 | 3 |

Of 147 proved rows, 140 have another row with a matching path.
Removing the product group and its use as a source parent leaves 69.
Also requiring a target parent outside the removed group and disjoint
parent lists leaves 48. These are counts of available examples.
The audit sees only the parent edges in the catalog.

Only 14 of the 19 products occur in proved rows. Seven of the eight
numeric rows belong to the other five groups. Row 138 shares its
product with row 140. Run `python -I tools/v9/product_groups.py`
and `python tools/v9/test_product_groups.py` to check this report.

## Update after study 165

The study 165 report includes the five proofs from
[study 165](DOUGALL.md#study-165-try-both-starts). It has 35 paths. Of these, 28 recur and eight span
products. The Dougall path spans several products.
Of 152 proved rows, 145 have another row with a matching path.
The counts after removing a product are now 73 and 52. Eighteen
products have proofs. Only row 136 has no proved example in its product.
Rows 87 and 138 each have one.

## Update after study 268

The [moving lower limit](DIAGONAL.md) covers the last product group.
The report at this stage had 36 paths across 153
proved rows and all 19 products. The added path has only one row.
The counts for repeated paths and transfer stay the same.

## Study 283. Reuse the proof of row 68

The [current report](product_groups.json) has 37 paths across 154
proved rows. The [new path](HALF_ORIGIN.md) has only row 87.
The 28 repeated paths cover 145 rows. Only row 138 remains open.

## Next test

Hide all product labels, targets and row numbers. Give the search
only a rational function that describes the ratio of consecutive terms.
Recover the four exponents, the geometric factor and a rational weight.
Check an exact polynomial identity for every result. Compare with the
explicit product after replay. Use all public rows with rational weights.
Keep harmonic rows separate. A formal ratio identity does not evaluate
an infinite sum. Test a shift beyond the discovery scan and an unknown
fractional factor. A missed fit must remain unknown.

## Studies 150–151. Recover a product from the term ratio

All 99 rational-weight series passed the final check. They contain
all 19 product groups, including every open row. We excluded the
56 harmonic-weight series. We passed the shuffled rational functions
alone to the isolated Rust engine. The checker used the original
function and exact integer evaluations of the cleared identity.
The source labels were used to score the result.

Write the ratio as

    U(n)/V(n) = z K(n) W(n+1)/W(n).

Here K is the ratio of consecutive binomial products and W is a
rational function. Each factor with denominator d in 2, 3, 4, 6
contributes (n+1/d)/(n+1). For d greater than two it also contributes
(n+1−1/d)/(n+1). Take each factor to the recovered signed power.
Equal degrees in U and V give z from the leading coefficients.
These are identities of rational functions. At poles only the
cleared polynomial identity is claimed.

The pilot fixed the constant coefficient of the fitted denominator
at one. It solved 44 rows. All 55 misses had U(0) = 0. Even W(n) = 1/n
fails this normalization. We moved the origin to the first regular
sample, fitted there, then shifted back. This solved all 99 cases.
The code tries a weight of degree at most six in each polynomial.
It uses up to 13 consecutive values and checks every fit by replay.

### A scan that tolerates misleading endpoints

At a rational point t let ord(t) be the multiplicity of a zero minus
the multiplicity of a pole. Sum the orders of U/V at j−1/d for j from
−r to r. The contribution of K is its requested exponent. The
contribution from W telescopes to

    ord_W(r+1−1/d) − ord_W(−r−1/d).

The pilot used r = 8. The ratio (2n+19)/(2n+17) fooled that scan.
One endpoint sees a pole. The other factor is just outside the range.
The denominator and numerator of W have at most 12 roots in total.
Each root can affect at most one nonnegative radius because the two
endpoint lists have no common entries. Thus the median over radii
0 through 24 always gives the correct exponent under the weight
degree limit. This argument concerns exponent recovery. The later
weight search can still fail under its sample and size limits.

The final method passed both the single bad radius and a control with
12 bad radii. A factor at 1/5 is outside this library and stayed
unknown. Five tests include nine deliberate changes. All nine failed
independent replay. No sum or priority claim follows from a recovered
product.

| Method | Checked | Unknown | Search CPU s | Replay and controls CPU s |
|---|---:|---:|---:|---:|
| Fixed origin | 44 | 55 | 2.7877 | 0.0229 |
| Shifted origin | 99 | 0 | 0.6364 | 0.0488 |
| Shifted origin and median | 99 | 0 | 0.6681 | 0.0510 |

These are [single runs](ratio_cost.json). Search includes the four
controls. One trusted check needs one more evaluation than the maximum
possible polynomial degree after clearing all denominators.
The verifier does not use the scan, its median or interpolation.

```sh
python -I tools/v9/replay_ratio.py
python tools/v9/test_ratio.py
python tools/v9/sample_ratio.py
```

The last command repeats all three searches and replaces the outputs.
It also requires identical results to the saved pilot.

## Studies 152–153. Recover a product from harmonic weights

Let T(n) = Z(n) H(n). The factor H includes the harmonic numbers
and the ordinary terms in the weight. Write g(n) = H(n+1) − H(n).
This is rational because each harmonic number adds a finite list
of fractions. Let R(n) = Z(n+1)/Z(n) = z K(n) (n/(n+1))^s.
A subscript 1 or 2 means a shift of one or two steps.

From T₁ = R(T + g Z) and Z₁ = R Z, eliminate Z to get

    T₂ = M T₁ − L T
    M = R₁ (1 + g₁/g)
    L = R R₁ g₁/g = z² K² W₁/W
    W = K g / (n^s (n+1)^s).

For nonzero rational g the ratio g₁/g tends to one. Thus M tends
to 2z. This recovers the sign that L loses. Each exponent in L is
twice its original value. The search sees just L. The separate
check uses M as well. We also repeated the elimination with second
coordinate (n−2)T + (n+1)Z. Both coefficients matched for all 56 rows.

| Method on 56 harmonic rows | Checked | Unknown | Search CPU s | Ratio replay CPU s |
|---|---:|---:|---:|---:|
| Fit degree at most 6 | 50 | 6 | 1.333 | 0.025 |
| Cancel shifted factors | 56 | 0 | 0.554 | 0.039 |

One run excludes input conversion and source checks. Rows 44, 45, 52,
56, 60 and 144 needed degrees 8 to 11. The second method uses 65
radii for weights of degree at most 16 on each side. After removal
of the product and rate, let A/B be the remaining ratio. For shifts
j = 0, 1, −1, …, 16, −16, remove the common polynomial h of A(n)
and B(n+j). The removed quotient h(n)/h(n−j) comes from a weight
with factors h(n−1) through h(n−j) for positive j. For negative j,
use the reciprocal product from h(n) through h(n−j−1). Cancel common
factors at the end. This works with irreducible polynomials. The
shift limit and intermediate size limits can still cause misses.

The same method checked all 99 rational weights. The Rust reader
rebuilds the identities from the frozen rows. After clearing denominators
the degree is at most 16 + 2 × 28 + 2 × 55 = 182. Each R needs at most
28 degrees on each side. Each of three weight differences needs at
most 18, with one extra degree allowed for the sum. The reader checks
183 distinct positive integers. It requires a nonzero weight or
increment. It rejected an exchanged row, a missing source, a missing
M, two changes to M and a harmonic input for a rational row.
These 155 checks establish formal ratios only. They give no value
for a sum and no independent test group.

Run the first command for standalone replay. The second repeats
the basis check with SymPy. The third repeats search and writes both bundles.

```sh
python3 -I tools/v9/catalog_ratio.py
python3 -I tools/v9/harmonic_ratio.py
python3 tools/v9/sample_harmonic_ratio.py
```

## Study 154. Bound the open sums and the proposed constants separately

The [saved certificates](catalog_tail.json) use each series divided by
its catalog multiple. The search gets only a consecutive ratio U/V,
the first term and the requested precision. For each row it proposes
the first omitted index N and a bound b halfway between the absolute
limiting ratio and one. The verifier checks that V is nonzero before N.
It changes the sign of both polynomials if V(N) is negative. It then
shifts bV + U and bV − U by N. A positive constant coefficient and
nonnegative higher coefficients give strict positivity for all n ≥ N.
Thus V cannot vanish there. Each term has magnitude at most b times
that of its predecessor after N. The absolute tail is at most
|T(N)|/(1−b). The verifier computes T(N) and the earlier sum exactly.
It checks that the entire interval fits strictly inside one decimal
cell (two consecutive integers divided by 10^100).

| Row | Target | Terms before N |
|---|---|---:|
| 87 | π/√3 | 105 |
| 115 | log 2 | 166 |
| 129 | π² | 166 |
| 130 | log 2 | 160 |
| 132 | Catalan's constant | 164 |
| 136 | π² | 433 |
| 137 | Catalan's constant | 432 |
| 138 | ζ(3) | 161 |

### Independent comparison

For each target use the alternating series with terms
A (−y)^j / (1+dj)^s, starting at j = 0. The columns below use
the logarithm and arctangent series, the alternating zeta identity,
the Basel sum and the definition of Catalan's constant. Those known
identities are analytic inputs to this comparison.

| Target | A | y | d | s |
|---|---:|---:|---:|---:|
| log 2 | 1 | 1 | 1 | 1 |
| π² | 12 | 1 | 1 | 2 |
| ζ(3) | 4/3 | 1 | 1 | 3 |
| Catalan's constant | 1 | 1 | 2 | 2 |
| π/√3 | 2 | 1/3 | 2 | 1 |

To see the error bound, integrate over the unit cube of dimension s.
Let X be the d-th power of the product of its coordinates. The integral
of X^j is (1+dj)^(-s). The finite geometric sum for 1/(1+yX) has
integrated remainder at most (1+d(j+1))^(-s) after index j.
Set r = y/(1+y). Expand the same function as
(1−r) times the geometric series in r(1−X). Each moment
D(k,s) of (1−X)^k lies in [0,1]. After m terms the omitted part is
at most r^m before multiplication by A. Expanding the moment with
the binomial theorem gives

    (1+dk) D(k,s) = dk D(k−1,s) + D(k,s−1).

Here D(0,s) = 1 and D(k,0) = 0 for k > 0. The recurrence follows
by writing 1+dk = (1+dj) + d(k−j) in the binomial sum.
The verifier computes 416 terms for 100 places with rational arithmetic.

Both checks put all eight pairs in the same decimal cells. The error
between each normalized sum and its target is less than 10^(-100).
Each equality keeps level `numeric`. The interval claims have level
`checked`. Changing a digit, the bound, the truncation or the source
row failed replay. Changing only the target left the series interval
valid and failed the independent comparison. Tests also cover a pole
in the prefix, a pole beyond N and a noncontracting ratio.

```sh
python3 -I tools/v9/catalog_tail.py
python3 tools/v9/catalog_tail.py --generate
```

The second command repeats search and writes the certificates.

## Study 188. Exclude changes of index and rational corrections

The [audit](path_separation.py) takes the 96 proved catalog rows with
rational weights. Replay both the source bindings and the sum proofs.
For each ordered pair try to [exclude consecutive grouping](BOUNDARY.md#study-174-exclude-grouping-at-any-positive-integer-stride)
with an arbitrary scale and rational difference on the tail. If either
direction remains unknown, keep both rows together. Join overlapping
groups. This conservative rule can keep unrelated sums together.
Require the two rows and any direct parents on opposite sides to lie
in separate groups. The comparison covers the recorded proof paths.
It cannot exclude other identities between sums.

Of 9,120 directions, 6,882 failed the order test and 1,496 failed the
rate test. Opposite signs excluded 14 more. The remaining 728 directions
were unknown. The [35 groups](path_separation.json) support 14 paths
with a separated pair among 19 repeated paths and 23 paths in all.
The largest group has 23 rows without binomial factors. When both
order lists are empty, the old rate test cannot choose a stride ratio.

## Study 189. Transfer the denominator test to geometric rates

If the factors are absent, each term is a rational weight times a
geometric power. A rational quotient of grouped terms requires the
absolute rates raised to the two strides to agree. Use the [trace
search](TRACE_PAIRS.md#study-181-decide-the-remaining-powers) on the
reduced rate denominators. If their powers can agree, the ratio of the
strides is forced. Test the absolute numerators at that ratio. The
checker uses repeated division to exclude incompatible denominators.
Otherwise it checks both powers directly.

The [new report](path_rates.json) records 300 exclusions by denominators
and 92 by numerators. All earlier decisions were preserved. This left
336 unknown directions, including 114 with no factors. The number of
groups rose from 35 to 40. Fifteen paths have separated examples.
Neither rate test can separate weights at matching rates.

## Study 190. Compare weights at a common geometric rate

[Replay](path_blocks.py) checks the 57 unordered pairs left by study
189 without binomial factors. Use [grouped fractions](BOUNDARY.md#study-174-exclude-grouping-at-any-positive-integer-stride)
to align rates. The [verifier](../../crates/verify/src/series_product/residual.rs)
checks each rational difference and writes the remaining fractions as
two columns of coefficients. A nonzero two by two determinant excludes
a scale between the columns. All remaining poles lie in [0,1).
A rational difference cannot have poles only in that interval. The
outer poles in each finite chain of translates would be at least one
unit apart. A further grouping sends each pole to disjoint copies
with nonzero coefficients. It preserves rank. Any two alignments have
a common multiple, so one rank test suffices.

Of [57 pairs](path_blocks.json.gz), 39 have verified exclusions and
18 have explicit links. Eight links used no grouping. Ten used a
stride of two on one side. Each link has two nonzero coefficients and
a checked constant. These comparisons concern the tail of the sum.
They do not equate catalog statements with different constants.
Finite checks of 25 blocks per column agreed. A deleted relation and
a wrong stride failed the exclusion test. The remaining 222 directed
comparisons involve binomial factors.

Run these commands after building the release verifier. Append
`--generate` to each in order to repeat search.

```sh
python3 -I tools/v9/path_separation.py
python3 -I tools/v9/path_separation.py --rates
python3 -I tools/v9/path_blocks.py
```

## Study 191. Bound every rational correction for matched products

Write a term as H(j) W(j) with H(j+1)/H(j) = h(j). The [checker](../../crates/verify/src/series_product/comparison.rs)
uses products whose h has all finite zeros and poles in [−1,0).
It requires the denominator V of W to split into factors with roots
in [−1,1) on a grid of twelfths. This includes the geometric controls.

With stride d, start a block at dn. Divide its sum by H(dn) to get
a rational function A(n). Each summand is W(dn+i) times the product
of the first i step ratios, for i from zero through d−1. All its poles
are in [−1,1). The grouped kernel K(n) is the product of all d step
ratios. Its finite zeros and poles remain in [−1,0). Require both
grouped kernels to agree by their linear factors and signed rates.
Absorb any constant ratio of the two starting products into the scale.

For grouped weights A and C, seek two nonzero constants a,b and a
rational function B such that

    a A(n) + b C(n) + K(n) B(n+1) − B(n) = 0.

### Pole bound

Consider any poles of B in one class modulo integer translations.
A nonreal pole furthest to the right survives in the difference.
This contradicts the real poles of A and C. A real pole furthest
to the right cannot be at or above 1 for the same reason. A leftmost
pole below 0 produces a pole below −1 in the shifted term. K is finite
and nonzero there. Thus every pole of B lies in [0,1). At such a pole
the shifted term is regular. Only the first summand in each block can
have a pole there. Hence the denominator of B divides

    D(n) = V₁(d₁ n) V₂(d₂ n).

Let e be the larger of zero and the two numerator degrees minus their
respective denominator degrees. Since the limit of K has magnitude
less than one, a leading power of B cannot cancel with its shift.
Thus B = P/D with degree of P at most degree of D plus e.

### Finite checks and arbitrary strides

The [solver](../../crates/discover/src/generalize/series_product/comparison.rs)
uses columns for A, C and each monomial of P. A link gives a vector
of coefficients with zero product against every row. To check it,
clear the denominators of all weight factors, the step factors of both
blocks and D(n)D(n+1). If kᵢ is the degree of the denominator of the
reduced hᵢ, a degree bound for the result is

    e + 2 deg D + Σ dᵢ (kᵢ + deg Vᵢ).

The verifier checks one more point than this bound. An exclusion uses
a different certificate. A linear combination of exact rows leaves
just one nonzero entry in one of the first two columns. This forces a
required scale to vanish. No assumption about a numerical rank is needed.

One aligned pair of strides suffices. Equal absolute rates force a
unique ratio of strides because each rate is strictly between zero
and one in magnitude. Two alignments have a common multiple. Let T
send f(n) to K(n) f(n+1). Further grouping by s applies
I + T + ... + T^(s−1) to the weights and changes T to T^s in the
difference, after replacing n by sn. This sum of operators is injective
on rational functions. Its leading multiplier at infinity is a finite
geometric sum with ratio of magnitude below one. Use
T^s − I = (I + ... + T^(s−1))(T − I) to cancel the common operator.
A relation for the larger blocks gives a relation for the original
blocks. Shifting a block start by a fixed number of terms changes the
weight by a rational difference. This argument concerns tails only.
The first search tried strides through four. It returned 97 exclusions,
67 links and eight unknowns among 172 unordered comparisons. All eight
unknowns were geometric controls that required a stride of six.
The updated solver takes the forced ratio of denominator powers.
If signs disagree, it doubles both strides. The checker accepts strides
through 16 and a degree bound through 128. Failure to align gives unknown.

### Results

The [updated search](path_compare.py) produced 105 exclusions and
67 links for the 172 unordered pairs left open in at least one direction
by study 189. Eight pairs had an exclusion in one direction already.
The new results agreed with these and all 57 geometric controls.
The [replay](path_compare.json.gz) includes a second calculation of the
step factors in Python. It tests each link at three arguments and each
exclusion on all its entries. Rust checks all required identities.
Replacing either type of certificate by zeros failed.

For the 96 proved rows with rational weights this gives 67 links and
4,493 exclusions among all 4,560 pairs. Every two distinct rows in a
group have a direct link. The [report](path_compare.json) has 59 groups.
Seventeen of the 19 repeated paths have examples in separate groups
with separate direct parents. These counts depend on the transformations
in this study. They do not establish 59 parameter families, 17 reusable
templates or independence for transfer tests.

## Study 192. Try the three unproved rows

[Compare](open_comparisons.py) each of rows 87, 136 and 138 with all
96 proved rows in this domain. Also compare the three with one another.
Row 87 failed the order test 95 times and the rate test once. The same
holds for row 138. Row 136 failed the order test 96 times. The three
mutual comparisons failed the order test. All [291 exclusions](open_comparisons.json.gz)
passed replay before the correction solver was needed. These exclusions
rule out one method. The sums keep their numeric status.

Run `python3 -I tools/v9/path_compare.py` and
`python3 -I tools/v9/open_comparisons.py` to replay. Append
`--generate` to repeat discovery.

## Study 193. Remove all members of each target group

Use the [59 groups](path_compare.json) from study 191. Remove row 135
from both training and scoring. Trace each parent to its actual proof.
Exclude a path if a parent lies outside the classified rows. Require
disjoint groups on the two sides, including all parents. On 86 of
the remaining 95 rows a path occurs elsewhere under these conditions.
The [source list](path_transfer.json) spans 51 groups. This is a count
of possible sources. It does not establish that a transfer works.

For an actual search use the lowest numbered direct moment proof in
each eligible group. A moment proof represents terms by integrals of
powers. Each search tries triples of exponents and an integration step.
The 33 representatives have known proofs. For each target the two
history policies receive only the 32 other successful shapes and their
certificates. The engine checks each certificate. Each input supplies
one successful attempt. Earlier failed attempts are unavailable here.
The remaining policies receive no examples. Only the goal and a fixed
label enter the isolated process for the target. The verifier checks
each success against the original catalog row.

| Policy | 1 shape | 4 shapes | 12 shapes | 24 shapes |
|---|---:|---:|---:|---:|
| Fixed order | 3 | 9 | 18 | 22 |
| Past success | 11 | 25 | 27 | 27 |
| Factor structure | 14 | 25 | 28 | 28 |
| Structure with past results | 18 | 27 | 28 | 28 |
| Structure with the exact difference filter | 26 | 28 | 28 | 28 |

The [saved trials](path_transfer.json.gz) show that the filter tried
the correct shape for rows 79, 92, 104, 112 and 121. The ordinary
weight and angle fits failed on all five. Shape counts do not measure
CPU time. The rows are public and share the moment method.

## Study 194. Retry the angle fit within a selected shape

The [refined search](../../crates/discover/src/generalize/series.rs)
can run the existing extra angle fits on one shape at a time. After
an ordinary failure it tries these fits before taking the next shape.
The cost per shape can increase. Keep the same representatives, training
split and proof checker. Add a policy that uses past results to order
ties after the exact difference filter and structural ranking.

| Policy | 1 shape | 4 shapes | 12 shapes | 24 shapes |
|---|---:|---:|---:|---:|
| Fixed order | 3 | 9 | 18 | 22 |
| Past success | 12 | 28 | 30 | 30 |
| Factor structure | 19 | 30 | 33 | 33 |
| Structure with past results | 23 | 32 | 33 | 33 |
| Structure with the exact difference filter | 31 | 33 | 33 | 33 |
| Filter, structure and past results | 33 | 33 | 33 | 33 |

The [refined trials](path_refined.json.gz) recover all five earlier
failures. The last two policies differ on first attempts for rows
127 and 128. Both use the same binomial product. Each can supply a
successful example for the other. This requires a stricter control.

Run `python3 -I tools/v9/path_transfer.py` for study 193. Add
`--refined` for study 194. Use `--generate` to repeat the isolated
searches in each case. Replay checks goals, attempted shape lists and
proofs. Reproduction of search failures requires the search binary.

## Study 195. Remove all examples connected by products

Keep the 33 representatives. Join all 96 rows that share a product
or a tail group. Close these links through all rows before taking
representatives. Six components contain 1, 3, 4, 4, 10 and 11 targets.
These components are still related by the moment proof method.

| First shape only | No history | Other tail groups | Outside the entire component |
|---|---:|---:|---:|
| Structure | 19 | 23 | 19 |
| Exact filter and structure | 31 | 33 | 31 |

The [one-attempt runs](path_control.json.gz) used the same refined
solver in each arm. Removing the connected products removed the gain
in both comparisons. The successes were identical to those without
history. Rows 127 and 128 both tried (1,2,1) and needed (2,1,1) in
this solver. There is no evidence here of transfer across products.

Run `python3 -I tools/v9/path_control.py` to check the source split and
replay each success. Append `--generate` to repeat the searches.

## Study 196. Reverse the variable of integration

For a direct moment proof with d = 1, replace t by 1−t. This exchanges
a and b and replaces W(x) by W(1−x). Write F/G for the rational
function used in the primitive. For logarithms the new ratio is
G(1−t)/F(1−t). For angles set A = F(1), B = G(1), U = F(1−t),
V = G(1−t), with target parameter r. The tangent subtraction formula
gives the new ratio (A V − B U)/(B V + r A U). The original verifier
must still accept the sign conditions and endpoints of the new proof.

The [converter](../../crates/discover/src/generalize/series.rs) checked
45 source proofs after withholding row 135. All 15 eligible proofs
converted and converted back. The [driver](reflect_moment.py) also
checks the reflected weight and restored primitive by exact polynomial
identities. In discovery mode it rejected 45 sources with zero scale.
Restoring the old weight without changing the other reflected data
failed replay for rows 127 and 128. Both rows have a proof with
(1,2,1) and (2,1,1). The solver's preference was a feature of its
weight fit. The shapes describe the same integral. Conversion requires
a proof, so this does not revise the first-attempt results.

Run `python3 -I tools/v9/reflect_moment.py` for the [saved records](reflect_moment.json.gz).
Use `--generate` to repeat both conversions and the invalid-source test.
