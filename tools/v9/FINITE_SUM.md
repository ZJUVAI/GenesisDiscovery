# Recurrences for finite binomial sums

## Study 457. From samples to a proof at every length

For nonnegative integers n define

    T(n,k) = z^k binom(n,k)^a binom(n+k,k)^b binom(2k,k)^c
    S(n) = sum of T(n,k) from k=0 through n.

Use 1 ≤ a ≤ 5, 0 ≤ b ≤ a, 0 ≤ c ≤ 3 and nonzero integer z with
absolute value at most 64. Seek a recurrence of order r

    sum over s=0..r of C_s(n) S(n−s) = 0     for n ≥ r.

The [search](../../crates/discover/src/generalize/finite_sum.rs)
computes exact values by consecutive term ratios. It fits the
coefficients by elimination in the basis binom(n−r,i). It requires
a unique fit up to scale. It then reconstructs the boundary by
successive differences in k and n. Samples can suggest a law.
Only a complete certificate can establish it.

### Why the boundary proves the recurrence

Write f(x,j) for x(x−1)…(x−j+1), with f(x,0)=1. Put d=a+b+c.
For 0 ≤ k ≤ n define a common weight

    U(n,k) = T(n,k) / [f(n,r)^(a−b) f(n+k,r)^b].

Every denominator is positive. The ratio of T(n−s,k) to U is

    A_s = f(n−k,s)^a f(n−s,r−s)^(a−b) f(n+k−s,r−s)^b.

When k exceeds n−s, interpret that summand as zero. The first
factor gives exactly this zero. The [verifier](../../crates/verify/src/finite_sum.rs)
checks a polynomial P against

    sum_s C_s(n) A_s = B P(n,k+1) − k^d P(n,k)
    B = z (n−k)^a (n+k+1−r)^b (4k+2)^c.

For k below n, B U(n,k) equals (k+1)^d U(n,k+1). Multiply
by U and sum. The lower end vanishes because d is positive.
The upper end vanishes because B contains n−k. No factorial
at a negative argument is needed. The checker also recomputes the
r initial values by binomial coefficients. It requires a positive
constant and nonnegative remaining coefficients of C_0 in the
chosen basis. The law therefore determines every later value.

The two degrees of the residual are bounded separately by

    max(ar + max_s deg C_s, a+b + deg_n P)
    max(ar, d + deg_k P).

The verifier evaluates one more point than each bound in a
rectangular grid. Repeated polynomial interpolation proves the
identity. The grid includes points outside the summation triangle.
Only the cleared polynomial is evaluated there.

### First search

The [36 inputs](finite_sum.py) use 12 exponent triples and three
weights. Order at most three and degree at most four gave 26 proofs
and ten unknowns. The [original certificates](finite_sum.json)
passed replay. All 104 mutations failed. Direct summation checked
the first 56 values of every proved recurrence.

Two inputs produced identical laws and starting values. One uses
the square of binom(n,k) and weight 2. The other uses binom(n,k)
times binom(n+k,k) and weight 1. Their sums therefore agree at
every length. A count of different inputs would miss this identity.
The experiment uses one summand construction. Priority is open.

    cargo build --offline --release -p bench --bin bench -p discover --bin finite_sum -p verify --example finite_sum
    python3 -I tools/v9/finite_sum.py

## Study 458. Two missing boundaries

Suppose a=b, c=0 and z=(−1)^a. The leading powers of k in
B P(n,k+1) and k^d P(n,k) cancel. If the degree of P in k is h,
the coefficient at the next power is proportional to h−b(r−1).
The original search missed a possible second cancellation.
For a=b=2 and z=1, the order is two. The search allowed only a
linear P. A quadratic P works.

A second obstruction arose for a=b=1 and z=−1. The first
candidate requires a factor 1/n. Multiply the recurrence by n
before fitting P again. Since n ≥ r ≥ 1 this leaves the law
unchanged. The search tries up to two such multiplications.
The [revised bundle](finite_sum_extended.json) has 28 proofs and
eight unknowns. All 112 mutations failed.

## Study 459. Correct the degree bound

The first reader used b instead of a+b for the degree of B in n.
This could give an insufficient grid for submitted polynomials.
Both factors now contribute to the bound. For every stored proof
the other term in the maximum was already sufficient. The corrected
reader accepted all 26 original certificates and all 28 revised
certificates. It rejected all changes in both runs.

    python3 -I tools/v9/finite_sum.py --extended --search
    python3 -I tools/v9/finite_sum.py --extended

## Study 460. One proof for every real weight

The learner rescales fixed-weight proofs to make their first leading
coefficient equal. It represents a polynomial in z by its values
at consecutive integers starting at two. Given L nodes, the reader
checks the following conditions.

- All proofs have the same coefficient shapes and order r ≤ L.
- The leading column is constant in z and positive for n ≥ r.
- The difference of order L−1 vanishes for each coordinate of P.

Thus the recurrence coefficients have degree at most L−1 in z.
The boundary has degree at most L−2. B has degree one. The identity
holds at L points and hence at every real z. The r initial terms
have degree at most r−1, so their interpolation is exact too.
The product identity also holds at z=0. It needs no division by z.

The [search](finite_lift.py) gave [eight proofs](finite_lift.json)
from 12 exponent triples. Four remain unknown. The tests removed
a node, changed an initial value and changed an exponent in each
result. All 24 failed. An independent direct sum matched every
prediction for lengths zero through 24 at five weights, including
zero and two noninteger values. Some weights overlap the fit.
The eight proofs share one source grammar. They can also describe
the same sequence after a change of variable.

    python3 -I tools/v9/finite_lift.py --search
    python3 -I tools/v9/finite_lift.py

## Study 461. Recognize the same sum after a change of variable

For two proved families S and T ask whether

    M^n S(n,z) = D^n T(n,N/D),    N=az+b,    D=cz+d.

At D=0 expand the right side as a polynomial before evaluation.
The [search](../../crates/discover/src/generalize/finite_sum.rs)
tries integer c,d between −6 and 6 and M from one to four.
The linear term at n=1 determines a and b. Require integer entries
of magnitude at most 64, no common divisor and ad−bc nonzero.
Screen lengths two through four and submit every survivor to
[the checker](../../crates/verify/src/finite_sum/transform.rs).

Both families must replay and have the same order r. The checker
compares the first r values directly. Write C and H for the two
coefficient lists. The required identities for s from 1 to r are

    M^s C_s(n,z) H_0(n,N/D) = D^s H_s(n,N/D) C_0(n,z).

Each side gives the same recurrence after dividing by the leading
columns. The checker clears the interpolation denominators. With
L and K nodes the degree in z is at most L+K−2+r. The degree in n
is at most the sum of the two maximal column degrees. Check a full
grid, skipping any root of D. Induction on n proves equality away
from that root. The two polynomial sums then agree there too.

[All 56 ordered pairs](finite_transform.py) gave [four maps](finite_transform.json)
on the same unordered pair. Twenty changes failed. Let A be the
sum with exponents (2,0,0) and B the sum with exponents (1,1,0).
Two maps give

    A(n,z) = (1−z)^n B(n,z/(1−z))
           = (z−1)^n B(n,1/(z−1)).

The other two reverse these maps. With z=2 the second identity
explains the duplicate in study 457. The tempting shift B(n,z−1)
also agrees at two and fails in general. The first map is the
[classical Pfaff transformation](https://dlmf.nist.gov/15.8.E1)
with hypergeometric parameters −n, −n and 1. Reversing k in A
gives the second map. This is a rediscovery. Seven components
remain after this test. They share one source construction.
Absence of a map in the search range does not prove independence.

    python3 -I tools/v9/finite_transform.py --search
    sh tools/v9/replay_finite.sh

## Study 462. Compare fixed proofs with reuse

For each of the eight successful exponent triples, take weights
6 through 21. The [learner](../../crates/discover/src/bin/finite_reuse.rs)
refits its parent from scratch at consecutive weights starting at
two. It evaluates differences to obtain each requested recurrence.
The [independent check](../../crates/verify/examples/finite_reuse.rs)
replays the full parent once and compares every integer coefficient
and starting value by Lagrange interpolation.

[Four alternating pairs](finite_reuse.json.gz) gave all 128 results
in each arm. Median CPU including training, process startup, data
conversion and verification was 5.254 seconds from scratch and
0.754 with reuse. The 6.97 factor applies to public tasks selected
for an available parent. The fit and test weights are disjoint.
They share one generator. Next, improve the cost of a failed fit
and repeat both arms.

Separate checks used −1, 0, 1 and 2. The ordinary alternating
binomial sum at −1 was unknown in study 458. Its recurrence has
a zero last column at this point. The general identity gives
S(0)=1 and S(n)=0 for every n≥1. This specialization does not
pass as a positive-order fixed fit. It is a direct consequence of
the parameter law. The [test](finite_reuse.py) compared 56 terms
per case and rejected 48 changes to the result or parent.

    cargo build --offline --release -p bench --bin bench -p discover --bin finite_reuse -p verify --example finite_reuse
    python3 -I tools/v9/finite_reuse.py

## Study 463. Reduce the cost of direct search

A full column rank after reduction modulo 1,000,003 rules out
a rational recurrence at those degrees. An inconclusive result goes
to fraction-free integer elimination. Fix the first coefficient to
one during the fit. A valid unique candidate must have that entry
nonzero. Keep the checks of the original identity and initial values.

The test against rational elimination passed 192 matrices. Some
have a column divisible by the modulus. All proofs in both arms
matched the earlier bundle exactly. [Four paired repeats](finite_fast.json)
gave median CPU 0.1692 seconds for independent fits and 0.0451 for
reuse. The advantage fell from 6.97 to 3.75. Both methods improved.
Use the second comparison for the current engine.

    python3 -I tools/v9/finite_reuse.py --search

## Study 464. Increase the search order

Only the eight unknowns in study 458 entered this search.
[Order four and degree eight](finite_deep.py) gave
[four additional proofs](finite_deep.json). The checker limits
stayed fixed. The triples (4,0,0) at weight 2 and (5,0,0) at
weight 1 required orders four and three. The triple (2,2,0)
at weights −1 and 2 required order four. All four certificates
passed independent replay and a check of the first 56 values.
There are now 32 fixed proofs. Study 462 also covered the
alternating binomial sum by specialization. Three cases remain.

    python3 -I tools/v9/finite_deep.py --search
    python3 -I tools/v9/finite_deep.py

## Study 465. Let the leading column depend on the weight

The [learner](../../crates/discover/src/bin/finite_variable.rs)
starts with independently proved laws at z=2,3,… . Each node may
use a different scale. Solve for one positive scale per node by
requiring the highest difference of each boundary coordinate to
vanish. Use a result only when the system determines the scales
up to one common factor.

The [reader](../../crates/verify/src/finite_sum/weighted.rs)
checks the scaled nodes. It independently expands the leading
column in powers of z−2 and the binomial basis in n−r.
Nonnegative coefficients and a positive constant prove strict
positivity on z≥2. This gives an identity at all real weights
and a forward recurrence on the stated half-line. No division
by the leading coefficient is justified outside that domain
without a separate check.

[Three more triples](finite_variable.json) passed. Exponents (4,0,0)
needed seven nodes. Both (2,1,0) and (2,2,0) needed four. The
fifth power remains open in this search. All nine mutations failed.
In three controls the altered node was itself a valid proof.
Doubling just that node broke the joint polynomial identity.

    cargo build --offline --release -p discover --bin finite_variable -p bench --bin bench -p verify --example finite_variable
    python3 -I tools/v9/finite_variable.py --search
    python3 -I tools/v9/finite_variable.py

## Study 466. Extract a proof outside the uniform sign interval

At each of the eight integer weights from −8 through −1 interpolate
every entry of the law and boundary. Orient the result by the sign
of its leading constant. The original fixed checker then verifies
the result from the summand alone. [All 24 certificates](finite_extract.json)
passed and [changing the weight](finite_extract.py) failed each time.
This covers the alternating fourth power. The fixed checker now
covers 33 of the 36 original inputs. The specialization at −1
for the first power covers one more. The fifth powers at −1 and 2
remain open in the scalar search.

    python3 -I tools/v9/finite_extract.py --search
    python3 -I tools/v9/finite_extract.py

## Study 467. Recover the whole moment state

The remaining two inputs use the fifth power of binom(n,k).
Retain the sums with an extra factor k^j for 0 ≤ j < a. Call
these moments M_j(n). The original sum is M_0(n). The initial
vector is (1,0,…,0). The [learner](../../crates/discover/src/generalize/moments.rs)
seeks the update

    n^(a−1−j) M_j(n) = sum_t [P_jt(n) + z Q_jt(n)] M_t(n−1).

Allow degree at most a−1 in n. At n from 2a to 3a−1, take the
first 2a coefficients in z. Solve all rows by one elimination per
length. Use successive differences to interpolate in n. The
[checker](../../crates/verify/src/finite_sum/moments.rs)
starts from the two binomial ratios for the preceding length.
After multiplication by n^a and cancellation of binom(n,k)^a,
the coefficient identity is

    n^(2a−1−j) k^j =
        (n−k)^a sum_t P_jt(n) k^t + k^a sum_t Q_jt(n) (k−1)^t.

At k=0 and k=n the absent terms have zero multipliers. Both
degrees are at most 2a−1. The reader checks the cleared identity
at a grid of 2a by 2a points. Each result determines all lengths
and all real weights, including zero. The update divides only by
a power of n at positive n.

[All eight powers](finite_moments.json.gz) passed. The
[driver](finite_moments.py) compared 5,400 moment values at five
weights and rejected 80 edits. These are eight instances of one
construction. Both remaining fifth powers now have state proofs.
This covers the original 36 inputs by 33 direct scalar proofs,
one scalar specialization and two state proofs. The two missing
scalar recurrences remain open in the original search.

    cargo build --offline --release -p discover --bin finite_moments -p verify --example finite_moments -p bench --bin bench
    python3 -I tools/v9/finite_moments.py --search

## Study 468. Learn two coefficient ratios

At n=1 inspect the polynomial coefficients of k^t on the first
side and (k−1)^t on the second. For the first side start at t=j.
For the second start at zero and remove the alternating sign.
Call the resulting list u_i. Each list starts at one.
Fit u_(i+1)/u_i as the quotient of two affine functions of a,j,i.
The [search](../../crates/discover/src/generalize/moments.rs)
requires a one-dimensional solution space. Three initial powers
were insufficient. Four gave the [two ratios](moment_transfer.json)

    (a+i)/(i+1)       and       (a−j+i)/(i+1).

The search supplied the shift in the second list and the rule
for restoring n by homogeneity. It inferred the two ratios.
[Predictions](moment_transfer.py) for powers five through eight
matched every independently fitted coefficient. An altered
parent and a parent repeated as a target both failed.

Four alternating timing pairs gave median CPU 0.570 seconds for
fresh fitting and 0.031 for transfer. The latter includes reading
and checking the parents. Both arms check each returned proof.

## Study 469. Include training and identify the identity

[Six more pairs](moment_cold.json) included generation of powers
one through four in the transfer arm. The medians were 0.641
seconds for direct search and 0.041 with reuse. This 15.7 factor
compares two ways to construct the same public proofs. It does
not establish independent transfer. A direct algebraic construction
can also avoid the cost of fitting all the sums.

For any positive a and 0 ≤ j < a write x=k/n. The learned ratios
give the following identity after removing the factor x^j.

    1 = (1−x)^a sum_{i=0}^{a−j−1} binom(a+i−1,i) x^i
        + x^(a−j) sum_{i=0}^{a−1} binom(a−j+i−1,i) (1−x)^i.

For a direct proof, give a zero weight 1−x and a one weight x
in a binary word. Stop on the a-th zero or the (a−j)-th one.
Every word of length 2a−j−1 reaches one of these events first.
The suffix after stopping has total weight one. Counting the
possible prefixes before the last symbol gives the two terms.
This argument is polynomial and also works for real x outside
the unit interval.

Multiply by x^j and then by n^(2a−1). Expand the first polynomial
in k and the second in k−1. This gives the coefficient identity
of study 467. The word argument covers all powers on paper.
The independent reader currently checks each power through eight.

This is the [Chaundy–Bullard identity](https://arxiv.org/abs/0712.2125).
[Koornwinder and Schlosser](https://arxiv.org/abs/1205.6362)
trace earlier occurrences to 1713. [Straub and Zudilin](https://arxiv.org/abs/2112.09576)
study the order of telescoping recurrences for unweighted powers.
Our state dimension gives no claim of minimal order. Priority for
this application to weighted moments is open.

    cargo build --offline --release -p discover --bin moment_transfer -p bench --bin bench
    python3 -I tools/v9/moment_transfer.py --search
    python3 -I tools/v9/moment_transfer.py --cold

## Study 470. Resume a moment search

The common engine now stores each moment transition with its
power and evidence level. It checks the full transition on insert,
restart and export. The [journal test](moment_journal.py) first
fits powers one through three. They give no unique rule. The next
round records that failure and fits the fourth power directly.
The third round learns both ratios and solves powers five through
eight. The test stops after power five and resumes with three
workers. It checks every coefficient against direct search.
A final round has no jobs.

The first corruption test expected a wrong source to fail inside
the proof checker. The record ID check detected it earlier.
The test now changes the source both with and without a matching
ID. Both changes and a damaged proof failed. The ratio log is
search history. Each child transition is independently sufficient.

    cargo build --offline --release -p discover --bin discovery -p bench --bin bench
    python3 -I tools/v9/moment_journal.py

## Study 471. Minimum number of moments

For integers a,n ≥ 1 define the moment of order j by

    M_j(n,z) = sum_{k=0}^n k^j binom(n,k)^a z^k,    0^0 = 1.

Fix any one j from 0 to a−1. Use only M_0 through M_m at length
n−1. Each multiplier has the form A+Bz. A and B can depend on
a,n,j and the input order. Require equality for every real z.
The minimum number of consecutive inputs starting at zero is

    min(a, floor(n/2)+1).

The [search](../../crates/discover/src/bin/moment_min.rs) increased
the input count until it found all updates. The [independent check](../../crates/verify/examples/moment_min.rs)
multiplied out each update. For one fewer input it checked a list of
weights on the coefficients of z. Their weighted sum is zero on all
input columns and nonzero on each target. With no inputs only zero
is possible. The coefficient of z^n in each target is positive.
The [records](moment_min.json.gz) cover 144 pairs with a ≤ 8 and
n ≤ 18. All 648 target checks passed. All 263 damaged records failed.

### Written proof for all lengths

Study 469 gives the upper bound for m=a−1. Assume 0 ≤ m < a−1.
Compare coefficients of z^k and divide by binom(n,k)^a. The required
condition at each integer k from 0 to n is

    n^a k^j = (n−k)^a P(k) + k^a Q(k−1),

where P and Q have degree at most m. Put u=k/(n−k) and L=a+m.
Multiply by (1+u)^L/n^a. The target becomes

    n^j u^j (1+u)^(L−j).

The right side now has arbitrary coefficients at powers 0 through m
and a through L. Each block is free because the substitution
R(k) → (1+u)^m R(nu/(1+u)) is invertible on polynomials of degree
at most m. Translation by one is also invertible. At k=n take the
coefficient of degree L. At k=0 take the constant coefficient.

If n−1 ≤ 2m, set the two endpoint coefficients first. Fit the
remaining n−1 values with any n−1 remaining allowed powers.
The square system is invertible. By Descartes' rule of signs,
a nonzero polynomial with at most n−1 terms cannot vanish at
n−1 distinct positive points. For n=1 no interior points remain.

If n−1 > 2m, subtract any proposed fit. The endpoints remove
the first and last coefficients. Between powers m+1 and a−1
the coefficients are nonnegative, with at least one positive.
There are at most m other terms on either side. The difference
has at most 2m sign changes. It cannot vanish at all n−1 positive
points. This proves the minimum for each target separately.
The argument also applies to nonzero sums with nonnegative weights.
It does not bound other update forms. Priority is open.

    cargo build --offline --release -p discover --bin moment_min -p bench --bin bench -p verify --example moment_min
    python3 -I tools/v9/moment_min.py --search

## Study 472. Shortest signed combination

Keep the update rule of study 471. Supply c inputs with 1 ≤ c < a
and n ≥ 2c+1. No single target works. Allow real weights of either
sign on the a targets. Define

    d = min(a−c, n+1−2c).

Any d target orders fail. Any d+1 target orders work in exactly
one ratio. In increasing order their weights alternate in sign.

The [solver](../../crates/discover/src/bin/moment_mix.rs) found
all linear relations by exact elimination. The [checker](../../crates/verify/examples/moment_mix.rs)
verified a basis of relations and tested each set of d targets
with the input columns. A square minor with nonzero residue modulo
1,000,000,007 proves independence over the reals. A zero residue
would leave the check inconclusive. The [data](moment_mix.json.gz)
cover 336 input spaces through a=8 and n=18. All 910 basis updates
and 5,704 independence checks passed. All 1,008 damaged records
failed. Many updates share the same inputs. The counts measure
proof checks only.

### Written argument

Set m=c−1 and L=a+m. Use the coordinates of study 471. The 2c
input columns are independent by the endpoint and positive root
argument. Their powers omit the interval c through a−1. Call this
interval the gap. The targets with j=c through a−1 fill the gap
by triangular elimination. Their first nonzero coefficients are
at degree j. The joint space thus consists of all polynomials of
degree at most L evaluated on the n+1 nodes, including infinity.
Its dimension is min(n+1,L+1) by interpolation. The targets add
exactly d dimensions beyond the input columns.

Consider r distinct targets with weights w_j. Set all other weights
to zero. Divide the coefficient at power i by binom(L,i). This gives

    sum_j binom(i,j) b_j,    b_j = w_j n^j / binom(L,j).

This list has at most as many changes of sign as the weights.
Ignore zeros when counting. To see this, start with b and for
s=1 through L replace each entry i ≥ s by the sum of the old
entries i and i−1 in parallel. Pascal's recurrence gives the
displayed list. Each nonzero sum takes the sign of one of its
two entries. These source indices are in increasing order with
possible repeats. No pass can add a change of sign.

For r ≤ a−c the gap cannot be all zero. Use its last r rows,
i=a−r through a−1. Multiply row i by 1/i! and column j by
j!(a−1−j)! in the matrix binom(i,j). The entries become falling
factorials of a−1−j of orders a−1−i. This includes zeros for i<j.
They are monic polynomials of degrees 0 through r−1 in reverse
order. Evaluation at r distinct nodes is invertible.

Now suppose r ≤ d. After matching both endpoints, the difference
has at most 2m+r−1 changes of sign. This is less than n−1.
The nonzero gap prevents an identity. Descartes' rule excludes
a fit. Thus every d targets are independent modulo the inputs.
The dimension gives a unique relation up to scale on any d+1.

If d < a−c, the gap is still nonzero for d+1 terms. All d sign
changes are necessary to reach n−1 roots. If d=a−c, a nonzero
gap has at most d−1 changes and gives the same contradiction.
The gap must vanish. Its last d rows give a dependence at d+1
distinct nodes in the falling factorial matrix above. The signed
minors alternate because all ordered Vandermonde determinants
have the same sign. All row and column scales are positive.
This proves alternation in both cases.

### Scope of the source check

The search covered Franel polynomial recurrences, contiguous
hypergeometric functions, Pascal minors and sign variation.
[Straub and Zudilin](https://arxiv.org/abs/2112.09576) address
the number of shifts for scalar sums. [DLMF 16.3](https://dlmf.nist.gov/16.3)
describes general parameter shifts. [Total positivity](https://www.math.kth.se/math/GRU/2011.2012/SF2741/FZ.pdf)
provides standard tools for the minor argument. This first pass
leaves priority open for the fixed-length signed bound.

    cargo build --offline --release -p discover --bin moment_mix -p bench --bin bench -p verify --example moment_mix
    python3 -I tools/v9/moment_mix.py --search

## Study 473. Generate shortest relations from a basis

The [restriction operation](../../crates/discover/src/generalize/restrict.rs)
takes a list of relations and a list of positions to remove.
It solves for the combinations that vanish at those positions.
It returns a result only when the weights have one free parameter
and the resulting vector is nonzero. It scales the final nonzero
entry to one.

Starting from the 910 checked relations in study 472, this gave
[5,046 results](moment_expand.json.gz), including the parents.
All matched direct fits. The separate checker tested every
coefficient, the specified positions and the alternating signs.
All 672 deletions and sign errors failed. One run took 0.380 CPU
seconds for restriction and 24.055 for separate fits. Both use
the known support size. This excludes parent search and replay.
A direct solver can share work by computing a basis once.

    python3 -I tools/v9/moment_expand.py --search

## Study 474. Which updates work at all lengths?

A fixed update gives three polynomials U,V,W. Its coefficient
test at k uses U(k), V(k−1) and W(k) in that order. The
[search](../../crates/discover/src/bin/moment_scale.rs) substitutes

    P(x)=U(nx), Q(x)=V(nx−1), T(x)=W(nx).

It divides all three by the leading coefficient of T. The
[checker](../../crates/verify/examples/moment_scale.rs) verifies
this change and tests the identity

    (1−x)^a P(x) + x^a Q(x) + T(x) = 0.

The degree is at most L=a+c−1. Evaluation at L+1 distinct
integers suffices. At any length N ≥ 1 use x=k/N. The previous
moments use P(k/N) and z Q((k+1)/N) at their own index k.
A failed identity also fails at some point on the grid k/L.

Of 5,046 [records](moment_scale.json.gz), 3,835 passed at all
lengths. The 1,211 failures still hold at their original length.
Scaling gave 466 distinct triples after grouping by power,
input count and target positions. All 1,516 changes of source
length or verdict failed. These triples can be linearly related.

The exact transition was n ≥ L. In this range the n+1 original
points already determine the polynomial. For n < L the shortest
relation uses at most a−c targets by study 472. An identity would
give a relation on these targets at length L, which that study
excludes. This deduction uses the written bound. The Rust checker
decides each supplied identity separately.

    cargo build --offline --release -p discover --bin moment_scale -p bench --bin bench -p verify --example moment_scale
    python3 -I tools/v9/moment_scale.py --search

## Study 475. Reduce the scaled rules

The first [rank audit](moment_span.py) required a source at exactly
n=a+c−1 for each identity. It failed. Study 472 started at n=2c+1.
When c=a−1 the required length is 2c. The proof there also covers
n=2c, where d=1. A separate [boundary set](moment_mix_edge.json.gz)
keeps the first measurements unchanged.

The 28 extra spaces gave 140 basis updates and 168 independence
checks. All [462 pairs](moment_expand_edge.json.gz) matched direct
fits. Of these, [84 scaled](moment_scale_edge.json.gz) and 378
failed to scale. All 474 mutations failed. The combined totals
are 5,508 shortest relations, 3,919 successful lifts and 1,589
failed lifts. The 84 successful pairs were already present at
longer lengths.

Pad P and Q with zeros to degree a−2. At each power select the
a−1 identities whose target positions are 0 and j for j>0.
Their coefficients at positions 1 through a−1 form an identity
matrix. The [reader](../../crates/verify/examples/row_span.rs)
uses these positions as weights to reconstruct every coefficient
of P,Q,T. All 466 triples passed. It rejected all 21 missing,
duplicated or invalid lists of positions. The seven ranks sum to
28. This is a separate rank at each power. The [family audit](FAMILIES.md)
counts one source construction for the whole set.

    for name in mix expand scale
    do
        python3 -I tools/v9/moment_$name.py --edge --search
    done
    cargo build --offline --release -p verify --example row_span
    python3 -I tools/v9/moment_span.py
