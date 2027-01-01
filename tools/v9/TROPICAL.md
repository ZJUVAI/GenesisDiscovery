# A six-element counterexample to the tropical Wick basis conjecture

## Study 354. A sum of two relations separates the two spaces

**Result.** The equality in [Rincón, Conjecture 4.8, arXiv version](https://arxiv.org/pdf/1004.4950#page=12)
fails. The counterexample has finite weights on every even subset.
The seven exceptional subsets are exactly those excluded from D₂
in [Noble and Williams, Section 3](https://arxiv.org/pdf/2612.05637#page=6).
They already prove nonrepresentability of this support. We give
the tropical calculation and a direct polynomial certificate below.
We make no priority claim.

### What the two tests mean

Use indices 1 through 6 in this note. Write 124 for the subset
{1,2,4}. Give each even subset S a variable x_S and a weight w_S.
Odd subsets have infinite weight. The weight of a product is the
sum of its weights. Combine like terms before finding the minimum.
A polynomial passes the tropical test if its minimum occurs at
least twice or all its terms have infinite weight.

The first space tests the Wick generators. The second tests every
polynomial in the ideal they generate, including their sums. See
[Definitions 4.2 and 4.5](https://arxiv.org/pdf/1004.4950#page=11).
To disprove equality it suffices to pass every generator and fail
one sum. This is a different question from the real sign problem
in [study 353](SIX.md#study-353-a-direct-audit-of-the-threshold).

### The weights

Set w_S=1 on these seven sets and w_S=0 on all other even sets.

    14    23    24    56    3456    1256    123456

For odd sets A and B list the elements of their symmetric difference
in increasing order. For each listed element i take the product
x_(A△{i}) x_(B△{i}). Here △ toggles membership. Give these products
alternating signs starting with plus. This is the Wick generator
up to an overall sign. Pairs with difference of size two cancel.
When A and B are both even the terms have infinite weight. Different
parities also give infinite weight. Empty differences impose no test.

The finite check below counts distinct lists of unordered products.
It gives all 60 four-term and 16 six-term tests. Each passes.

| Number of minimum terms | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|
| Four-term tests | 32 | 26 | 2 | 0 |
| Six-term tests | 4 | 4 | 6 | 2 |

This short loop reproduces the finite part of the proof. A bit
mask encodes a subset. The least significant bit represents 1.

    high = {9, 6, 10, 48, 60, 51, 63}
    odd = [a for a in range(64) if a.bit_count() % 2]
    for a in odd:
        for b in odd:
            d = a ^ b
            if d.bit_count() < 4:
                continue
            costs = [(a ^ i in high) + (b ^ i in high)
                     for i in (1, 2, 4, 8, 16, 32) if d & i]
            assert costs.count(min(costs)) >= 2

### The failed sum

Write M(S)=x_S x_(complement of S). Take the generators for
(A,B)=(4,12356) and (123,456).

    R = M(14) − M(24) + M(34) − M(∅) + M(45) − M(46)
    T = M(23) − M(13) + M(12) − M(1234) + M(46) − M(45)

The last two terms in each row cancel in R+T. The remaining
products have these weights.

| S | 14 | 24 | 34 | ∅ | 23 | 13 | 12 | 1234 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Weight of M(S) | 1 | 1 | 1 | 1 | 1 | 0 | 1 | 1 |

Only x_13 x_2456 has weight zero. Thus R+T fails the tropical
test. This proves the claim. All coefficients that remain are
1 or −1. The argument uses the minimum convention of the paper.

### Discovery and replay

The six-point sign study suggested adding equations before testing
their consequences. An exploratory search for complementary products
used linear algebra and a numerical optimizer. The weights were
simplified to zero and one. A literature search then identified
the equivalent D₂ support. The [Rust search](../../crates/discover/src/bin/wick_gap.rs)
reconstructs a witness without numerical optimization. It combines
two complementary generators, chooses one remaining product to have
weight zero and raises one factor of every other product. It checks
the original tests. Its unrestricted result is equivalent to D₂
by sending 123456 in order to 561234 and toggling 35. A second
run fixes the published subset list and recovers R+T. These are
two forms of the same example.

The [independent Rust checker](../../crates/verify/examples/wick_gap.rs)
enumerates every odd pair and computes the minima with integers.
It checks the sum in L0 by polynomial identity from the two generators.
The [runner](wick_gap.py) counts ties again by symmetric difference.
All 22 damaged inputs failed. The interpretation of the polynomial
test uses the written definitions above. No numerical solver or
language model is needed to reproduce the result.

    cargo build --offline --release -p discover --bin wick_gap -p bench --bin bench -p verify --example wick_gap
    python3 -I tools/v9/wick_gap.py

### Earlier work and limits

[Rincón's Theorem 4.6](https://arxiv.org/pdf/1004.4950#page=12)
settles sizes at most five and at least seven. The same page
explains the implication from the conjecture to representability
on six elements. [Noble and Williams, submitted 3 December 2026](https://arxiv.org/abs/2612.05637)
already give two nonrepresentable six-element examples. Their
result together with that implication already rules out the
conjecture. The proof above supplies an explicit full-support
weight vector and a short ideal certificate.

Search terms included the conjecture number, tropical pure spinor
space, tropical Wick basis, six-element even delta-matroids,
Delta-Dressian and both author names. The two papers above settle
the main attribution issue. Priority for this exact two-row
calculation has not been established.

## Study 355. How few exceptional weights suffice?

Work in the even coordinates over characteristic zero. Give each
coordinate x_S the incidence vector of S as its multidegree.
Terms in a Wick generator have the same multidegree. The ideal is
generated by quadratics. Thus its degree-two part is their linear
span. Different multidegrees have disjoint monomial sets. A unique
minimum must already be unique in one multidegree.

For a four-term relation the four differing indices and the common
subset are determined by the multidegree. Changing the odd pair
only changes the overall sign. All sixteen six-term relations
use the sixteen complementary products M(S). They span a space of
dimension six. The [exact audit](../../crates/verify/examples/wick_span.rs)
uses the six singleton expansions as a basis. It finds a minor
of determinant 2 and checks all sixteen rows by Cramer's rule.

A support is the set of products with nonzero coefficient. If a
linear combination has a unique minimum, take a smallest support
inside it that still contains that product. The columns outside
this support must span a space of dimension five. Otherwise two
independent combinations vanish on them. Eliminate another product
while keeping the minimum, using a combination zero at the
minimum. This contradicts minimality.

The checker visits all 4,368 selections of five columns. It computes
the perpendicular vector by signed minors, skips dependent selections
and removes duplicate supports. There are 16 supports of size six,
30 of size eight and 96 of size eleven. The size-six supports are
exactly the original ones. The size-eight supports are the symmetric
differences of pairs of original supports. The calculation uses
integers. Each minor of order at most six has magnitude at most 720
by expansion, so the arithmetic fits in a signed 64-bit integer.

Each raised coordinate affects just one complementary product.
With at most six positive weights and all others zero, every
support of size at least eight retains two zero products. Thus
seven positive weights are necessary to pass the generators
and fail any quadratic consequence. Study 354 attains the bound.
This lower bound is for quadratic certificates.

    cargo run --offline --release -p verify --example wick_span

## Study 356. The other seven exceptional subsets

Use the exceptions from D₁ in [Noble and Williams, Section 3](https://arxiv.org/pdf/2612.05637#page=6).

    12    34    56    1234    3456    1256    123456

All 76 generators pass. The six-term tests have four minima
in 12 cases and six minima in four cases. Only four complementary
products have positive weight. Study 355 therefore excludes every
quadratic certificate.

The [Rust search](../../crates/discover/src/bin/wick_lift.rs)
multiplies generators by pairs of variables to make every index
occur twice. It drops all products of positive weight, performs
exact row reduction and tracks the original summands. A row
with just one remaining product gives a candidate. The shortest
row found in this basis uses 20 multiples. Minimal length is open.

The [verifier](../../crates/verify/examples/wick_lift.rs) rebuilds
the full polynomial and combines like terms before testing the
weights. It checks membership in the ideal from the given multiples.
The [saved trace](wick_lift.json) has 26 terms after expansion.
The unique minimum is x_∅ x_1235 x_1346 x_2456. Replay used 21
steps. All 20 deletions and 20 coefficient reversals failed.
The earlier two-row test still passed after both checkers started
using the same generator audit.

    cargo build --offline --release -p discover --bin wick_lift -p bench --bin bench -p verify --example wick_lift
    python3 -I tools/v9/wick_lift.py
    target/release/examples/wick_lift < tools/v9/wick_lift.json

## Study 357. The fourth degree is necessary for D₁

The [degree audit](../../crates/verify/examples/wick_degree.rs)
multiplies each of the 76 generators by each of 32 variables.
These 2,432 rows span the degree-three part of the ideal.
Group them by the six incidence counts. There are 704 groups.
Order the columns by increasing weight and then by the three
variable indices. Reduce each matrix over the rationals. Keep
terms of every weight.

Every possible unique minimum appears in some reduced row. To see
this, take a combination with a unique minimum. Keep its group.
The first nonzero column is the pivot of the first selected row.
No other pivot of the same weight can be selected because pivot
columns contain only one nonzero entry. Rows with later, heavier
pivots cannot change terms of minimum weight. Thus the first
selected row already has that unique minimum.

For D₁ the pivots have weights zero in 1,298 rows and one in 462.
No reduced row has a unique minimum. For D₂ the same procedure
finds 41 rows with a unique minimum. This positive control also
follows from multiplying the earlier quadratic by variables.
The 41 rows are basis dependent.

The ideal is homogeneous. A polynomial of degree at most three
with a unique minimum would have a homogeneous part with that
property. Multiplication by a monomial preserves the property.
Together with study 356 this gives minimum degree four for D₁.
This is an exact finite computation and a written linear algebra
argument over characteristic zero.

    cargo run --offline --release -p verify --example wick_degree

## Study 358. Classify binary weights through seven exceptions

Take only weights zero and one. The [orbit checker](../../crates/verify/examples/wick_orbits.rs)
groups raised sets under permutations and symmetric difference
with any even subset. Adjacent swaps and toggling the first pair
generate this group. Toggling replaces both odd input sets by their
symmetric differences with the same set. The differing indices
stay fixed. A permutation also preserves the ideal up to signs
on coordinates. For a swap of adjacent indices, negate a coordinate
when its subset contains both indices. If both indices differ
between the two input sets this corrects the reversal of their
order in the alternating sum. If only one differs, the products
all have the same extra sign. These changes preserve weights.

Add one raised coordinate to every representative from the previous
size. Every orbit occurs because deleting a coordinate gives an
earlier case. The checker visits each orbit by the generators and
checks the sum of its sizes against the binomial coefficient.

| Raised coordinates | Passing orbits | Passing assignments | Failing orbits among those passing |
|---|---:|---:|---:|
| 0 | 1 | 1 | 0 |
| 1 | 1 | 32 | 0 |
| 2 | 3 | 496 | 0 |
| 3 | 4 | 4,320 | 0 |
| 4 | 13 | 22,360 | 0 |
| 5 | 15 | 67,264 | 0 |
| 6 | 27 | 115,136 | 0 |
| 7 | 20 | 116,352 | 2 |

Here passing means that all 76 Wick tests pass. The last column
counts failures of realizability. The two exceptions are exactly
D₁ and D₂ up to these symmetries. Their orbit sizes are 480 and
1,440 respectively. The [runner](wick_arc.py) checks the matching
permutations and toggles and replays both negative certificates.

For the other 82 orbits the [search](../../crates/discover/src/bin/wick_arc.rs)
uses matrices with entries a+bt. The [saved witnesses](wick_arc.json)
specify an even toggle and 15 integer pairs ordered by the numeric
mask of the edge. The [checker](../../crates/verify/examples/wick_arc.rs)
computes each coordinate as a principal Pfaffian after the toggle.
It checks that the least exponent with a nonzero coefficient equals
the requested weight. It also multiplies the resulting polynomials
to verify all 256 nontrivial alternating identities coefficient by
coefficient. With input magnitudes bounded by 1,000 each coefficient
has magnitude at most 15·8·1000³. A sum of six products with at most
four coefficient pairs per product fits in a signed 128-bit integer.
All 82 altered assignments failed.

Any polynomial in the ideal vanishes on these polynomial coordinates.
A unique lowest term would have nonzero leading coefficient and
could not cancel. Thus each witness rules out failure in every
degree. Seven ones are necessary and sufficient to separate the
two spaces among binary weights. The argument for arbitrary degree
uses the written reasoning here and exact finite replay.

    cargo build --offline --release -p discover --bin wick_arc -p bench --bin bench -p verify --example wick_arc --example wick_orbits --example wick_lift --example wick_gap
    python3 -I tools/v9/wick_arc.py

## Study 359. All binary weights on six indices

**Result over characteristic zero.** Of the 2^32 binary assignments,
750,068 pass the tropical Wick generators. Of these 747,956 are
realizable. Exactly 2,112 are excluded in three orbits.

| Exceptional orbit | Assignments | Minimum certificate degree |
|---|---:|---:|
| D₁ | 480 | 4 |
| D₂ | 1,440 | 2 |
| Ten raised entries | 192 | 2 |

Use [the full checker](../../crates/verify/examples/wick_orbits.rs)
with the option `--all`. It assigns one bit at a time. Check a
generator as soon as its last coordinate is assigned. If the minimum
is unique, discard the branch and count every completion. The total
of discarded and accepted assignments must be 2^32. Remove complete
orbits from the surviving set. Require each orbit member to be in
that set. This gives 233 orbits. The checker also repeats the
generator audit for each representative.

The [runner](wick_binary.py) verifies 229 polynomial witnesses by
the coefficient method of study 358. The all-one assignment follows
by multiplying the all-zero witness by t. The remaining three orbits
match the two previous exclusions and the following example.

    23   24   15   1235   45   16   36   1246   3456   123456

Here write R_A for the alternating generator on A and its complement.
The [search](../../crates/discover/src/bin/wick_lift.rs) tried
cubic combinations of incidence degree (1,1,1,1,1,1). Its three
multipliers all contained x_∅. We removed that factor from each
multiplier and cleared the common denominator. The checker replays
the resulting quadratic directly.

    −R_6 + R_126 + R_156

This has eleven products. Its only minimum is 2 x_1345 x_26 of
weight zero. Each other product has weight one. All three deletions
failed. The obstruction works whenever 2 is nonzero and has
valuation zero. The minimum degree is two because the homogeneous
ideal has no nonzero linear form.

### A change with the coefficient field

Over a field of characteristic two, the minimum term vanishes.
Use the matrix with pair entry one on low pairs and zero on high
pairs. Add t to the eight entries 12, 23, 24, 34, 15, 45, 16, 36.
Complete the matrix by skew symmetry with diagonal zero. The
[checker](../../crates/verify/examples/wick_arc.rs) reduced the
polynomials modulo two. It verified the requested orders and all
256 identities. The same matrix failed the characteristic-zero
test. This proves realizability for this orbit in characteristic
two. The count above concerns characteristic zero only.

The [full record](wick_binary.json) includes the 82 earlier positive
examples. The enumeration, coefficient checks and symmetry argument
have separate roles. The verifier examples perform the finite checks.
The written proof transfers them by symmetry and interprets the
least exponent. No claim of priority follows from this computation.

    cargo build --offline --release -p discover --bin wick_lift --bin wick_arc -p bench --bin bench -p verify --example wick_lift --example wick_gap --example wick_arc --example wick_orbits
    python3 -I tools/v9/wick_binary.py

## Study 360. Dependence on the field

Use an algebraically closed coefficient field with trivial valuation
on its nonzero constants. A polynomial lift uses the order in t.
The characteristic of the field is the least positive integer that
becomes zero, or zero if no such integer exists.

| Characteristic | Passing generators | Realizable | Failures |
|---|---:|---:|---:|
| Zero or odd | 750,068 | 747,956 | 2,112 |
| Two | 750,068 | 746,228 | 3,840 |

D₁ and D₂ fail in every characteristic. Their integral certificates
have minimum coefficient of magnitude one. The ten-entry obstruction
of study 359 fails only outside characteristic two. In characteristic
two the following nine-entry example fails instead, with 1,920
assignments in its orbit. The displayed masks use the chart obtained
by toggling 23 on the representative.

    24   34   15   35   1245   16   26   1346   2356

Add R_1, R_2 and R_3 and reduce modulo two. The only minimum is
x_∅ x_123456. The [polynomial checker](../../crates/verify/examples/wick_lift.rs)
first replays the exact integer sum and uses the odd coefficients
for the minimum test. It accepts this certificate only in the
characteristic-two run. It also reproduces the D₁ exclusion there.

### Coverage of all primes

Take the constant matrices in the 229 previously verified lifts.
The [checker](../../crates/verify/examples/wick_field.rs) factors
each nonzero constant Pfaffian by trial division. Its reduction
can vanish only at a prime in that list. The union over the 229
inputs gives 13 primes and 616 pairs of prime and orbit.

The [search](../../crates/discover/src/bin/wick_field.rs) tries
new constant matrices with the required support. For 615 pairs
it found replacements. All [saved replacements](wick_field.json)
passed. A zero matrix failed for every pair. The remaining pair
is the proved nine-entry exception. Over 2 use the field with
eight elements defined by z³+z+1. Over 3 or 5 the search can use
z²−2. The checker verifies that these polynomials have no root in
the prime field. Their degrees are two or three, so they are
irreducible. It expands the integer coefficient polynomials before
reduction. The bounds on the entries and the order six keep these
small products within signed 64-bit integers.

For each zero Pfaffian the checker requires a nonzero Pfaffian
obtained by removing a pair of its indices. This gives a nonzero
partial derivative. Add t times a matrix of free parameters.
The linear term at each zero is a nonzero linear form in those
parameters. Over an infinite field one can avoid the zeros of
finitely many nonzero linear forms at once. The positive orders
are then exactly one. This last argument is written. It applies
to the original constants at every good prime and to all replacements.

    cargo build --offline --release -p discover --bin wick_field -p bench --bin bench -p verify --example wick_field --example wick_lift
    python3 -I tools/v9/wick_field.py

## Study 361. A binary lift criterion for any size

Let w assign zero or one to every even subset, with at least one
zero. Assume all tropical Wick relations hold. Over an algebraically
closed field with trivial valuation on constants, w is realizable
if and only if the sets with weight zero are the nonzero coordinates
of a pure spinor. Here a pure spinor means a nonzero coordinate
vector satisfying the ordinary Wick equations. The statement uses
the standard description by principal Pfaffians on a chart with
one coordinate normalized to one. See [Rincón, Section 2 and
Lemma 5.6](https://arxiv.org/pdf/1004.4950#page=4).

**Necessity.** A realization has no negative orders. Taking the
constant terms gives a solution of the ordinary equations, nonzero
precisely at the zero weights. Equivalently, use the minimum face
in [Lemma 5.6](https://arxiv.org/pdf/1004.4950#page=17).

**A consequence of the generator tests.** Toggle a zero-weight
set to make the empty set have weight zero. Take any S of weight
one. Choose a largest subset U of S of weight zero. If S minus U
contains at least four elements, choose one of them i. The
generator for U∪{i} and S minus {i} has one product of weight
one, from U and S. Every other product adds a pair to U and
deletes that pair from S. Both results are larger subsets of S
than U, so each has weight one. This gives a unique minimum,
a contradiction. Thus U is obtained by removing exactly two
indices from S.

**Sufficiency.** Normalize the empty coordinate to one. Let A
be the alternating matrix representing the given support. Over
characteristic two an alternating matrix has zero diagonal.
Let B be a second alternating matrix with independent entries
above the diagonal. Group the matchings of S by the set U of
indices paired using A. This gives

    Pf((A+tB)[S]) = sum over even U inside S of
        sign(U,S) Pf(A[U]) Pf(B[S minus U]) t^((|S|−|U|)/2).

The sign comes from moving U to the front while preserving order
inside both parts. If w(S)=0 the constant coefficient is nonzero.
If w(S)=1 it vanishes. The preceding pair deletion supplies a
nonzero coefficient in the linear form multiplying t. Different
pairs give distinct B entries, so no cancellation removes this
coefficient. Choose one B outside the finite union of zero sets
of these nonzero linear forms. This is possible over an infinite
field. All orders now equal the prescribed weights. Undo the toggle.

The [expansion checker](../../crates/verify/examples/pfaffian_sum.rs)
replayed the polynomial identity in L0 for sizes 2, 4, 6 and 8.
It rejected four sign changes. The matching argument for arbitrary
size and choice of B are written. The connection between distance
from a feasible set and matrix nullity is known. See [Brijder and
Hoogeboom](https://arxiv.org/abs/1010.4497). The criterion here
also explains why the constant matrices in study 360 suffice.

    cargo run --offline --release -p verify --example pfaffian_sum
