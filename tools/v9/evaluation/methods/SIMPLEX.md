# Select probes in several variables

## Study 209. Learn which points to omit

A probe compares a polynomial at an integer vector x and at x+e_i.
Here e_i increases coordinate i by one. Let r be the number of variables,
d the degree bound and L = 2d−1. Use positive r and d. Start with all
nonnegative integer vectors whose entries sum to at most L. This
triangular set in r dimensions is a simplex grid. Use each direction
at each start. Translations of the entire grid work too.

The [Rust learner](../../../../crates/discover/src/generalize/ratio_fit/simplex.rs)
kept independent rows in order of direction and then total coordinate.
It used (r,d) = (1,1), (2,1), (2,2), (3,2). It tested all 128 conjunctions
of seven supplied conditions. The conditions check the outer layer,
first or last direction, nonzero current coordinate, all earlier or
all later coordinates zero, and a single nonzero coordinate.
Exactly one rule matched every omission.

**Omit a probe when the start is on the outer layer and every coordinate
after i is zero.** The rule is a fit within a supplied set of choices.
The general proof below was written separately.

The [verifier](../../../../crates/verify/src/relative/simplex.rs)
generated every start by a separate recursion and used columns of
binomial products to check the full rank and span. The [saved rule
and grids](simplex.json.gz) passed on all 17 other shapes. Five damaged
proofs failed. These tests vary the size of one construction.

| Variables | Ranks in order of degree, from d = 1 |
|---|---|
| 1 | 1, 3, 5, 7, 9 |
| 2 | 3, 15, 35, 63, 99 |
| 3 | 6, 45, 140, 315 |
| 4 | 10, 105, 420 |
| 5 | 15, 210 |
| 6 | 21, 378 |

### Written proof of the rank

For rational polynomials A and B of degree at most d, put

    W_i(x) = A(x) B(x+e_i) − B(x) A(x+e_i).

Consider all rational linear combinations of these vector polynomials.
Their dimension is

    r binom(L+r,r) − binom(L+r,r−1).

First, the terms of degree 2d cancel. Write U for the degree L terms
in W. Expansion gives U = A_d grad B_d − B_d grad A_d, where the
subscript selects the degree d terms. Thus x·U = 0 by Euler's identity.
This is one independent constraint for each monomial of degree L+1.
Indeed each coefficient of U contributes to exactly one such monomial
and each monomial receives a contribution. This gives the upper bound.

For equality take monomials with exponent vectors a and m−a. Write
t for the sum of the entries of m. In degree t−1 their coefficient
in component i at exponent m−e_i is m_i−2a_i. Omit indices with
m_i = 0. Different m use disjoint positions.

For 1 ≤ t < 2d put h = max(0,t−d). For any i in the support of m,
choose a of sum h with 0 ≤ a ≤ m−e_i. There is room since h ≤ t−1.
Both a and a+e_i are allowed choices for the first exponent. Their
coefficient vectors differ by 2e_i. Thus every lower coefficient
position can occur independently as a leading term.

For t = 2d all choices have sum d. For two different supported indices
i,j fill d−1 places within m−e_i−e_j. Add either e_i or e_j. The
coefficient vectors differ by twice a coordinate difference. Such
differences span all vectors with sum zero on that support. This
includes the zero space for one supported index. This attains the
upper bound at the top degree. Independence across degrees follows
by taking the highest nonzero degree first. This proves equality.

### Why the learned rule works

For an exponent vector b write |b| for its sum. Use the basis
N_b(x) = product of binom(x_j,b_j) over coordinates. At a start c
this vanishes unless b ≤ c coordinate by coordinate. Its value at b
is one. Thus evaluation in order of increasing sum is triangular with
diagonal one. The full grid therefore determines each component.

After all probes with |b| < L vanish, the remaining entries at |b| = L
are the coefficients of N_b. Its highest term is x^b divided by b!,
where b! is the product of the factorials of the entries. For every m
of sum L+1 the equation x·U = 0 gives

    sum over i with m_i > 0 of W_i(m−e_i)/(m−e_i)! = 0.

Each outer probe occurs in exactly one equation. The learned rule
omits exactly one term in each, at the last supported index of m.
All omitted terms must therefore vanish too. There are binom(L+r,r−1)
equations. The remaining number of probes equals the rank, so they
form a basis. The argument applies to the span of determinants.
It does not give the smallest grid for individual recovery.

### Source check and limits

We searched for discrete Wronski maps, shifts of multivariate
polynomials, Gaussian maps, trimmed polynomial differential forms
and interpolation on simplex edges. The target polynomial space and
its dimension are known. In [Arnold, Falk and Winther, section 5.1.3](https://sites.math.rutgers.edu/~falk/papers/bull1278.pdf#page=51)
take the trimmed space of polynomial 1-forms of order L. Contraction
with x means taking the dot product with x. Their degree condition
is exactly the restriction x·U = 0 used above.

[Work on Whitney edge elements, section 4](https://link.springer.com/article/10.1007/s10092-022-00481-6)
also studies minimal sets of edges for interpolation. Those measurements
integrate a field along an edge. Our rows evaluate a determinant of
endpoint values. [Mukhin, Tarasov and Varchenko](https://arxiv.org/abs/1102.5368)
study a discrete Wronski map with imaginary step. This search leaves
priority for the coordinate shift representation and deletion rule
open. We give no novelty credit.

### Replay

Build the [same binaries as study 203](DIRECTIONS.md#replay).
Run `python3 -I tools/v9/evaluation/methods/simplex.py --generate`
to learn and predict. Omit the flag to replay saved grids.

## Study 210. Generate all choices on the outer layer

Keep all starts with coordinate sum below L. Group the remaining
probes by their endpoint m = x+e_i. Multiply the equation in study
209 by m!. After the inner values vanish it reads

    sum over i with m_i > 0 of m_i W_i(m−e_i) = 0.

All weights are nonzero. Removing any one incoming probe from each
endpoint therefore gives a basis. Conversely, a basis containing all
inner probes must remove at least one from each endpoint. Otherwise
it contains a relation. The rank fixes the total number of removals,
so it must remove exactly one per endpoint.

The number of these bases is the product, for 1 ≤ k ≤ min(2d,r), of

    k ^ (binom(r,k) binom(2d−1,k−1)).

Choose the k positive coordinates of m. Split 2d into k positive
parts by placing k−1 separators into the 2d−1 gaps. Each such m
gives k choices. Different choices are grids for the same problem.

The [generator](../../../../crates/discover/src/generalize/ratio_fit/simplex.rs)
checks that the fitted rule leaves one omission per endpoint. It
proposes the groups, weights and count. The [verifier](../../../../crates/verify/src/relative/simplex.rs)
first removes the inner rows by exact elimination. It checks each
weighted sum against all remaining columns. It checks the partition,
the product of group sizes and the rank of one representative basis.
This last step excludes extra relations. The verifier can check a
partition without assuming the endpoint formula.

All [21 certificates](partitions.json.gz) passed. For example, r = 3,
d = 2 gives 13,824 bases and r = 3, d = 3 gives 1,934,917,632.
The checker rejected six changes including a false count, a wrong
weight and an exchange between two groups. Run
`python3 -I tools/v9/evaluation/methods/partitions.py --generate`
to build and check the certificates. Omit the flag for replay.

For (r,d) = (2,2), (2,3) and (3,1), the Rust test also tried every
outer subset of the required size. All 932 direct decisions agreed.
Of these, 8, 32 and 8 choices respectively gave bases.

## Study 211. Which probes can we drop anywhere?

Put D = 2d. Index probes by their direction i and endpoint a = x+e_i.
Thus 1 ≤ |a| ≤ D and a_i > 0. For every m of sum D take the equation

    sum over all probes (i,a) of
        (−1)^(D−|a|) a_i binom(m,a) W_i(a−e_i) = 0.

The binomial coefficient is the product over coordinates. Apply the
forward difference of order m−e_i at zero to W_i. This extracts the
coefficient of the corresponding binomial polynomial because the
degree is at most D−1. Multiply by m_i and sum over i. The top
degree constraint in study 209 gives zero. Expansion gives the
displayed equation since m_i binom(m−e_i,a−e_i) = a_i binom(m,a).

These equations are independent. On endpoints of sum D each equation
uses only its own endpoint. The rank from study 209 makes them complete.
Let H contain these equations as rows. The space of possible value
lists for linear combinations of determinants is exactly the nullspace
of H. A set of probes can be deleted while preserving span if and only
if its columns in H are independent. Indeed a dependence is a nonzero
value list supported on the deleted probes, and conversely.

Thus only the endpoints of deleted probes matter. Two probes ending at
the same point cannot both be removed. Distinct endpoints alone do not
suffice. The remaining test uses the columns binom(m,a) with all row
indices |m| = D. For example at r = 2 and D = 2 the endpoints (1,0),
(2,0) and (1,1) have dependent columns because the first is twice
the second plus the third. This prevents deleting those three probes.

The [Rust learner](../../../../crates/discover/src/generalize/ratio_fit/simplex.rs)
took the checked outer relations from study 210. It expanded each
one by repeated differences. The [verifier](../../../../crates/verify/src/relative/simplex.rs)
checks every proposed relation against the original determinants.
It checks that the relations are independent and that their number
plus the verified rank equals the number of probes. It does not
use the formula to accept a relation. All [21 sets](dual.json.gz)
passed and matched the closed expression. Six mutations failed,
including a duplicate relation that vanishes on every determinant.

The [driver](dual.py) then tried every deletion of the required size
on three small grids. A [separate executable](../../../../crates/verify/examples/probe_scan.rs)
saw only the retained probes. All 16,448 decisions agreed.

| Variables | Degree | Deletion sets | All endpoints distinct | Bases |
|---|---:|---:|---:|---:|
| 2 | 1 | 20 | 16 | 12 |
| 2 | 2 | 15,504 | 10,848 | 4,848 |
| 3 | 1 | 924 | 377 | 197 |

Build the additional executable with
`cargo build --offline --release -p verify --example probe_scan`.
Use `python3 -I tools/v9/evaluation/methods/dual.py --generate` after
the earlier builds. Without the flag it replays the saved relations
and repeats the exhaustive checks.

## Study 212. When does a matching give a basis?

Fix D = 2d. For every deleted endpoint a use the monomial
x^a z^(D−|a|) in r+1 variables. Set z = −sum x_i. Its coefficient
at x^m is

    (−1)^(D−|a|) binom(m,a) a! (D−|a|)! / m!.

This is the matrix from study 211 up to invertible row and column
scalings. Its columns form a basis exactly when the chosen monomials
span all homogeneous polynomials of degree D modulo z + sum x_i.
Indeed division by this linear polynomial amounts to the substitution.

Use the complementary monomials as rows. Include z^D because a probe
cannot end at zero. Use every degree D−1 monomial as a column. Put
a one when the column divides the row, and zero otherwise. This
square matrix represents multiplication by z + sum x_i followed by
restriction to the complementary monomials. Multiplication is injective.
The matrix is invertible precisely when the chosen monomials give a
basis in the quotient.

A perfect matching selects one entry equal to one in each row and
column. Its permutation has a sign. The determinant counts positive
matchings minus negative ones. A matching is necessary. Cancellation
can make it insufficient. The [Rust search](../../../../crates/discover/src/generalize/ratio_fit/matching.rs)
counts both signs separately after reordering rows. The order can
exchange the two signs. For r ≤ 3 it also checks a representative
grid for every endpoint set by direct elimination.

| Variables | Degree | Endpoint sets | Matchable | Bases by endpoints | Bases by probes |
|---|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 2 | 2 | 2 |
| 2 | 1 | 10 | 8 | 8 | 12 |
| 3 | 1 | 84 | 51 | 51 | 197 |
| 4 | 1 | 1,001 | 455 | 452 | 8,304 |
| 5 | 1 | 15,504 | 5,254 | 5,164 | 860,352 |
| 6 | 1 | 296,010 | 74,670 | 72,450 | 212,304,896 |
| 2 | 2 | 2,002 | 1,130 | 1,120 | 4,848 |

At r = d = 2 the deleted endpoints (0,1), (0,4), (1,2), (3,1),
(4,0) give one matching of each sign. The [record](matching.json)
includes a counterexample for each shape where the shortcut failed.
For r = 2 this is the multiplication and matching construction in
[Cook and Nagel, Proposition 8.10](https://arxiv.org/pdf/1305.1314#page=53)
with a monomial ideal generated by the selected degree D monomials.
See also their [signed tilings paper](https://arxiv.org/abs/1507.02507).
We do not claim a new matching criterion.

### A separate graph count at degree one

There are r+1 vertices for the variables including z. A complementary
quadratic gives an edge. A square gives a loop. The vertex z has a
required loop. To match every edge to a different incident vertex,
each component must have as many edges as vertices. Such a connected
component has a single cycle. Repeatedly remove any leaf and its
forced edge. The remaining cycle gives two choices, except that a
loop gives one. On an even cycle the two signs cancel. On an odd cycle
they agree. This proves the matching and rank tests, including loops.
The odd cycle criterion for the usual incidence matrix is known.
See [The Inverse of the Incidence Matrix of a Unicyclic Graph](https://arxiv.org/abs/2201.02580).

The [independent count](matching.py) gives loops a weight w. Use
w = 1 for endpoints or w = 2 for probes. For a component of size n
with one loop there are n^(n−1) choices including the loop location.
For a cycle of length k ≥ 3 choose k vertices, choose one of (k−1)!/2
undirected cycles and attach a rooted forest. The forest count is
k n^(n−k−1), equal to one at k = n. To see it, remove the smallest
nonroot leaf and record its parent until only roots remain. The last
parent must be a root. All earlier entries are free. Decode by choosing
the smallest remaining nonroot absent from the remaining list.
Build the full graph one component at a time around a specified vertex.

For probes, every deleted edge between two ordinary vertices has two
incoming choices. All other deletions have one. If b is the number
of loops and h the number of ordinary neighbors of z, the weight is
w^(binom(r,2)−r−1+b+h). A tree on n ≥ 2 vertices containing z with
weight w^h has total weight w(n−1+w)^(n−2) by its Prüfer sequence.
Each occurrence of z adds one to its degree above the initial one.
The isolated vertex contributes one before the loop weight.

The recurrence matched all 24 degree-one counts for the two weights
and two cycle rules. The counts are checks on the same construction.
Use `python3 -I tools/v9/evaluation/methods/matching.py --generate`
after the study 203 build. Omit the flag to check the saved record.
