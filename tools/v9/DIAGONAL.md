# Study 268. A moving lower limit for row 136

The [source](../v7/auto_series/CATALOG.md) asks for the sum over n ≥ 1 of

    B(n) [7/n − 6/(4n−1)] / n,    B(n) = binom(4n,n) / binom(2n,n)².

Its value is 2π²/3. The main idea is to remove one more term from
the start of a reciprocal square sum at each step. This produces
two contributions to the answer. One comes from the change in the
summand. The other comes from the change in the lower limit.

## How we found the factors

The [prime test](SHIFT_FILTER.md) allowed an integer start.
The [pilot search](integer_kernel.py) used the public row. For x=1+k,
take products of integer powers of (x+h/2)_{iN}, where (u)ₘ is a
product of m consecutive factors starting at u. Use reciprocal products
for negative lengths. Use h=0 or 1, slopes of magnitude 1 to 3,
negative slopes only for h=1, powers from −3 to 3, and total absolute
power at most eight. Match the factorial offsets and the sign between
x=1 and x=−N. Allow poles of order at most two. Divide by the value
of the product at x=1 and multiply by B(N). Add two denominator
factors x+iN+h/2 with i from 0 to 3.

For each N from 1 to 17, split the result into partial fractions.
Try a polynomial numerator of degree at most three in x. Its coefficients
and the common denominator have degree at most five in N. Require
the simple pole sums to cancel in each offset class. Match the double
poles to the desired multiple of ζ(2) and the finite corrections to
the first N source terms. For the ordinary sum the half class starts
at 3/2 and contributes 3ζ(2)−4. For the alternating sum require its
half class to cancel. Require decay at least as fast as 1/x² for
ordinary sums and 1/x for alternating sums.

| Sign | Products | Pole limit exceeded | Failed at one N | Failed joint fit | Passed |
|---|---:|---:|---:|---:|---:|
| Ordinary | 11 | 83 | 175 | 137 | 1 |
| Alternating | 16 | 106 | 380 | 90 | 0 |

These are search decisions modulo 1,000,003. They cannot exclude
all rational fits. The known alternating reciprocal square remainder
passed as a control. The surviving product was

    (x)ₙ (x+1/2)_{2n} / [(x+1/2)ₙ (x)_{3n} (x+n) (x+3n)].

Cancel common factors and set y=x+n. The double pole at y=0 fixes
the normalization. We supplied this simplified product to the Rust
search. It fitted the cancellation and recovered both weights.

## Proof for all positive shifts

For n ≥ 0 let

    T(n,y) = 4ⁿ n! (y+1/2)ₙ / [y (y)_{2n+1}].

For n ≥ 1 set

    W(n,y) = 4^(n−1) (n−1)! (y+1/2)_{n−1} / (y)_{2n+1},
    H(n,y) = W(n,y) P(n,y) / D(n).

All factors in T and W are positive for y>0. Cancel common factors to get

    T(n−1,y) − T(n,y) = W(n,y) (y−1),
    W(n,y+1) / W(n,y) = y(2y+2n−1) / [(2y+1)(y+2n+1)].

The [search](../../crates/discover/src/generalize/shifted_wz/diagonal.rs)
fits a quadratic P and a linear D on 16 points. Up to scale it gives

    P = (y−1/2)(y+2n),    D = n.

The [independent verifier](../../crates/verify/src/shifted_wz/diagonal.rs)
requires D positive at 1 with nonnegative slope. It checks

    (2y+1)(y+2n+1) [P(n,y) − (y−1) D(n)] = y(2y+2n−1) P(n,y+1).

Both degrees are at most four. Five points per variable prove the
polynomial identity. Thus T(n−1,y)−T(n,y)=H(n,y)−H(n,y+1).
For fixed n, H is O(y^(−n)), so its far boundary vanishes.

For x>0 sum over y=x+n−1+k with k ≥ 0. The next lower limit is
one larger. Summing over n=1 through N gives

    Σ_{k≥0} 1/(x+k)²
      = Σ_{n=1}^N [H(n,x+n−1) + T(n,x+n−1)]
        + Σ_{k≥0} T(N,x+N+k).

For y≥1 the first difference above gives 0<T(N,y)≤T(0,y)=1/y².
For N≥1 the remainder is at most 1/(x+N−1) by integral comparison.
This proves the shifted identity, including the limit at infinity.

## Source check

At x=1 use ζ(2)=π²/6. Cancelling factorials gives

    T(n,n) = B(n)/n²,    H(n,n)/T(n,n) = P(n,n)/[2(4n−1)D(n)].

For a proposed multiple M of π² and weights u,v the verifier checks

    2D(n)[(4n−1)u + nv] = 6M [2(4n−1)D(n) + P(n,n)].

Three points suffice for degree two. The fit at M=1 gives u=21/2
and v=−9. Multiplying by 2/3 gives 7 and −6. A separate
[source check](../../crates/verify/examples/v8_replay/source.rs)
binds the powers, rate, start, target, multiple and both weights.
The limit argument above is written mathematics. Rust checks the
polynomial certificates and the source. The proof uses the same
two-index cancellation principle as earlier work. Priority is open.

Run the [catalog commands](README.md#search-and-reproducibility) to
repeat the Rust fit and replay. Run the pilot separately with

    python3 -I tools/v9/integer_kernel.py

## Study 269. Transfer to a cubic denominator

The [cubic search](cubic_kernel.py) starts at 1/2 for row 138. It allows
three extra denominator factors with slopes 0 through 4. It permits
poles of order up to three. Product slopes have magnitude 1 through 4.
A negative length can occur only at offset zero. The marked position
is −cN for c from 1 to 4. Remove duplicate products before the fit.

At a pole with twice the offset equal to a, write the local expansion
as z^(−v) times a regular factor. Here z=x+a/2 and v is the pole
order. If the other factors are (x+b/2)^(−p), the logarithmic
derivative at zero is u=−Σ 2p/(b−a). Its derivative is w=Σ 4p/(b−a)².
Use the coefficients 1,u,(u²+w)/2 times the regular value. Multiply
by the numerator before summing. Require both simple pole totals to
vanish. The half class gives 3 times the square sum and 7 times the
cube sum. Match the square coefficient to zero and the cube coefficient
to 7/4. Match the rational part to the negative partial sum.

After the first failure, group b source terms in one step. This
changes each offset a to (a+j)/b for 0≤j<b and raises the rate to
power b. Compare against the first bN terms. Fit through N=18.

| b | Products | Pole limit | Single index failure | Joint fit failure | Passed |
|---|---:|---:|---:|---:|---:|
| 1 | 12 | 331 | 1,632 | 677 | 0 |
| 2 | 73 | 2,715 | 7,899 | 5,446 | 0 |
| 3 | 72 | 3,878 | 5,940 | 6,022 | 0 |

All three controls for row 140 passed with their indices scaled by b.
The modular screen found no candidate in 34,540 trials. Row 138
remains numeric. Run the script with argument 1, 2 or 3.

## Study 270. Minimize the actual error at a fixed budget

Start at (0,x) with x>0. One step adds T(N,y) and increases y by
one. The other adds H(N+1,y) and increases N by one. The cancellation
identity gives the same sum for every path to (N,y). The error is
the positive sum of T(N,y+k) over k≥0. A budget B counts steps.

Compare endpoints with n−1 and n steps in N. Use a common path to
(n−1,y) with y=x+B−n. The last steps differ by H(n,y)−T(n−1,y).
Its sign is the sign of

    y P(n,y) − D(n)(y+2n−1)(y+2n).

The [fit](../../crates/discover/src/generalize/shifted_wz/diagonal.rs)
looks for a zero at n=1, then tries a line y=sn through the origin.
It fits the remaining quadratic by linear equations. For the saved
parent it gives

    (y−2n) (y+2n) (y+n−1/2).

The [checker](../../crates/verify/src/shifted_wz/diagonal.rs) replays
the parent. It checks this cubic identity by four points per variable.
It requires the second factor after division by y−sn to have nonnegative
coefficients in n−1 and y, with a positive constant term.

Thus the error decreases strictly at n if x+B>3n. It ties at equality
and increases thereafter. The smallest minimizer is the smaller of
B and ceil((x+B)/3)−1. This holds for every positive real x and every
integer B≥0. The verifier checks the two neighboring inequalities
for each rational query. This comparison concerns actual error.
It gives no CPU speedup claim.

The [audit](diagonal_path.py) tested eight shifts from 1/7 to 200
and every budget from 0 to 96. All 776 choices matched an exact scan
of 38,024 endpoints. There were 94 ties. The optimum improved on
floor(B/2) steps in N in 738 cases. All 13 damaged cases failed.

At x=1 the original row uses equal numbers of both steps at even B.
An independent 512-term Euler transform enclosed ζ(2). Dividing the
two error intervals gave the following integer parts of the gain.

| Budget | Optimal N | Floor of original error divided by optimal error |
|---:|---:|---:|
| 12 | 4 | 1 |
| 24 | 8 | 2 |
| 48 | 16 | 4 |
| 96 | 32 | 14 |

    cargo build --offline --release -p discover -p bench --bin diagonal_path -p verify --example diagonal_path
    python3 -I tools/v9/diagonal_path.py --generate
    python3 -I tools/v9/diagonal_path.py

## Study 271. Transfer the error comparison to row 140

For [row 140](SHIFTED_WZ.md) the difference of the two last steps
has the sign of P(n,y)−D(n)(y+2n−1)². For row 136 use the polynomial
in study 270. Both errors are positive at every finite endpoint.
Call the respective cubic polynomial S. The [search](../../crates/discover/src/generalize/shifted_wz/endpoint.rs)
fits S and its drop S(n,y)−S(n+1,y−1) from ten points each.

The [verifier](../../crates/verify/src/shifted_wz/endpoint.rs) checks
the parent, S and the drop on a grid. The grid has four points per
variable. It requires the drop to have nonnegative coefficients in
n−1,y−1 and a positive constant. Adjacent comparisons have n≥1,y>1.
Thus the sign can change at most once along a fixed budget. Binary
search finds the first endpoint with no further improvement.

For row 140 put z=n+y. The fit gives

    S(n,y) = (z−1)(2z²−2z−4n²+3n)/8.

The drop is (z−1)(8n+1)/8. The linear threshold of study 270
does not describe this case. The sign test works for both parents.

[Exact scans](endpoint.py) agreed on all 776 small cases per parent,
using 38,024 endpoints each. Binary search made 4,156 score queries
for row 136 and 4,209 for row 140. Each parent also passed 24 larger
queries through budget 4,294,967,295 with at most 32 comparisons.
Replay rejected 41 damaged cases per parent.

At x=1 and budget 96 the optimum for row 140 uses 68 steps in N.
The original choice uses 96. The ratio of the original error to
the minimum is between 1.67 and 1.68 times 10^29. The 512-term Euler
interval could not determine the integer part of this ratio.
With 1,024 terms both ends give 167146196197160550608990519472.
The original method uses more arithmetic per step in N. The budget
counts steps and gives no timing result. Both parents are public.

    cargo build --offline --release -p discover -p bench --bin endpoint -p verify --example endpoint
    python3 -I tools/v9/endpoint.py --generate
    python3 -I tools/v9/endpoint.py

## Study 272. One optimal path for every stopping point

Choose the larger of the two available terms at each step. On a tie,
increase y. For these two sums this rule gives the least error at
every stopping point, even when the budget is unknown in advance.

### General argument

Let S(n,y) compare the step from n−1 to n with the step from y to y+1.
Suppose that a positive score stays positive when y increases by one
and a nonpositive score stays nonpositive when n increases by one.
These are conditions on signs. The magnitudes can behave differently.

At budget B let i be the smallest optimal number of steps in N.
Put y=x+B−i. If i>0 then S(i,y)>0. Hence S(i,y+1)>0.
If i<B then S(i+1,y−1)≤0. Hence S(i+2,y−1)≤0.
The single change of sign from study 271 now puts the smallest
optimum at budget B+1 in {i,i+1}. At an edge the missing inequality
follows from the range of possible indices. S(i+1,y) decides between
these two choices. Budget zero starts the induction.

### Find certificates for the signs

Set u=n−1. Use separate positive divisors A and C for the two axes.
The [search](../../crates/discover/src/generalize/shifted_wz/endpoint.rs)
tries quadratics in u,y with coefficients 0 through 3. To avoid a
polynomial fit for each trial, it fits the six contributions from
the monomial basis first. Each difference below has degree at most
four because the terms of degree five cancel.

    S(n,y) A(u+1,y) − S(n+1,y) A(u,y) > 0
    S(n,y+1) C(u,y) − S(n,y) C(u,y+1) > 0

The [checker](../../crates/verify/src/shifted_wz/endpoint.rs) expands
both products independently with exact polynomials. It checks each
difference and divisor for nonnegative coefficients. A positive term
free of u gives strict positivity even at u=0, since y>0.

| Parent | A | C |
|---|---|---|
| Row 136 | 1+2u | y |
| Row 140 | u²+2u+y | 1 |

The [audit](greedy_path.py) checked 768 successive choices per parent.
All matched the independently checked endpoints. There were 94 ties
on row 136 and none on row 140 in this grid. All ten damaged requests
failed. The two examples share the same proof step. Priority is open.

    cargo build --offline --release -p discover -p bench --bin greedy_path -p verify --example greedy_path
    python3 -I tools/v9/greedy_path.py --generate
    python3 -I tools/v9/greedy_path.py

## Studies 274 and 275. Measure the cost of exact sums

At shift one the first omitted term is T(N,y). For row 140 use F
from [the cubic proof](SHIFTED_WZ.md) in place of T. The remainder
lies between T(N,y) and (1+y)T(N,y). For row 140 keep the first
two factors 1/y in the denominator. The remaining product decreases
with y. For row 136 each ratio T(i,y)/T(i−1,y) decreases for y≥1
since y(y−1)/[(y+2i−1)(y+2i)] increases. Thus the relative tail
is at most the sum of y²/(y+k)² over k≥0. Integral comparison gives
1+y. We require the whole upper bound to be at most 2^(−bits).

The [Rust evaluator](../../crates/discover/src/bin/path_sum.rs)
uses binary splitting. A block returns three integers A,B,C. It adds
A/C times the current term and multiplies that term by B/C. The
[audit](path_sum.py) selects the first budget that reaches the target
width. For the original row 136 it uses complete pairs. It checks
the returned sum by taking all shift steps first. It checks the
final term separately by factorials. Times are median elapsed
microseconds for building the exact unreduced result. They exclude
selection of the budget, certificate replay, output and reduction.

The [first comparison](path_sum.json) measured ten trials per arm
after two warmups. The greedy path took less time at all six widths.
It still processed every step separately. The [second comparison](direct_sum.json)
added a direct recurrence for each original one-index series. It
cycled through all six orders four times and omitted the first cycle.
All values agreed exactly at matching endpoints.

| Parent | Bits | Original steps | Greedy steps | Original path µs | Greedy µs | Direct µs |
|---|---:|---:|---:|---:|---:|---:|
| 136 | 128 | 330 | 299 | 138 | 113 | 74 |
| 136 | 512 | 1,344 | 1,222 | 1,026 | 815 | 562 |
| 136 | 2,048 | 5,412 | 4,921 | 10,247 | 7,655 | 5,465 |
| 140 | 128 | 30 | 25 | 9.68 | 6.95 | 6.97 |
| 140 | 512 | 125 | 101 | 61.9 | 39.1 | 39.3 |
| 140 | 2,048 | 508 | 403 | 696 | 361 | 317 |

The direct recurrence wins clearly for row 136. For row 140 the two
smaller cases are close. The direct recurrence wins at 2,048 bits.
A smaller step count alone is insufficient. Try reducing a complete
block of a generated path before evaluating it.

    cargo build --offline --release -p discover -p bench --bin path_sum
    python3 -I tools/v9/path_sum.py
    python3 -I tools/v9/path_sum.py --direct
