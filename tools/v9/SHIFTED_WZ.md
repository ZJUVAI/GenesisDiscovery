# A shifted factorial sum for ζ(3)

Row 140 has a published precedent. [Hou and Sun, Remark 1.5](https://arxiv.org/pdf/2604.15172#page=7)
give the identity and refer to Chu and Zhang (2014), Example 11.
The starting function below is their [seed for Theorem 1.7](https://arxiv.org/pdf/2604.15172#page=19)
divided by four, with the integer argument k+1 replaced by a positive
real variable x. The [search](../../crates/discover/src/generalize/shifted_wz.rs)
fits a missing rational multiplier. We claim no priority for the sum
or the method.

## Cancellation

Write (x)ᵣ for the product of x through x+r−1. For n ≥ 1 put
a=x+2n−1, b=a+1 and c=x+n−1. Use

    F(N,x) = (N!)⁴ / ((x)_{2N+1}² (x+N))
    G(n,x) = F(n−1,x) P(n,x) / (D(n) a²).

The search gives P total degree at most three and D degree at most
one. It solves homogeneous linear equations at n,x from 1 through 5.
The [checker](../../crates/verify/src/shifted_wz.rs) requires D(1)>0 and
a nonnegative slope. It checks the following equality at 49 points.

    x² c P(n,x+1) − b²(c+1) P(n,x)
       = D(n) [ n⁴ c − a²b²(c+1) ].

The total degree is at most six. Seven values in each variable prove
the identity by polynomial interpolation. Division by the positive
factors gives F(n,x)−F(n−1,x) = G(n,x+1)−G(n,x).

For fixed n, G tends to zero as x grows. Even at n=1 its magnitude
is O(1/x²). Sum the identity at x+k over integers k ≥ 0. Sum again
over n from 1 to N. This gives

    ζ(3,x) = Σ from n=1 to N of G(n,x) + Σ from k=0 to infinity of F(N,x+k).

Here ζ(s,x) denotes the sum of (x+k)^(−s) over k ≥ 0. For y>0 the
product (y) of length 2N+1 is at least y (2N)!. Thus F(N,y) is at
most 1/(binom(2N,N)² y³). The remainder tends to zero for each x>0.

## Recover the weights

At x=1, G equals P(n,1)/(D(n) n⁵ binom(2n,n)²). The search fits
weights u and v with the coefficient M of ζ(3) fixed to one. It uses
n=1 and n=2. Replay requires M nonzero and checks the following
polynomial identity at five points, enough for degree four.

    M (2n−1) P(n,1) = D(n) n² [ (2n−1) u + n v ].

The inferred weights are 11/4 and 2. Rescaling by four gives row 140.
The [source check](../../crates/verify/examples/v8_replay/source.rs)
requires the series argument 1/16. Row 138 has argument 1/4 and
cannot use this boundary calculation unchanged.

## Reuse at higher orders

Replace x by x−t. The coefficient of t^j on the left is
binom(j+2,2) ζ(3+j,x). The residual is a sum of products of reciprocals
with nonnegative coefficients. At t=x/2 its value is bounded by

    [ (2/x)³ + (2/x)²/2 ] / binom(2N,N)².

This follows from the first term and the integral bound for a decreasing
sum. It also justifies the power series expansion near zero. Multiply
by (2/x)^j and divide by binom(j+2,2) to bound the error at order j.
The checker expands G using rational arithmetic.

The [comparison](shifted.py) uses the Euler–Maclaurin formula with 96
initial terms and corrections up to degree 64. For a reciprocal power
the absolute integral remainder is bounded by the magnitude of the last
correction. This follows from the Fourier series bound
|B₆₄(t)| ≤ |B₆₄(0)| on [0,1] for the Bernoulli polynomial. At shift one
a second reference uses the Euler transform of the alternating series.

[All 162 enclosures](shifted.json) contained the independent intervals.
They cover six shifts, orders 3 to 11 and N equal to 8, 24 or 48.
Each entry gives floor(−log₁₀(width)) using rational comparisons. At
N=48 this ranged from 48 to 57. The cases share one proof.

For any fixed positive shift the ratio of successive F terms as N
increases tends to 1/16. The rational factor in G has consecutive
ratio tending to one. Row 138 has consecutive ratio tending to 1/4.
A fixed shift alone cannot reproduce its terms.

```sh
cargo build --release --offline -p verify --example shifted_replay --example v8_replay
python tools/v9/shifted.py
```

## Tighten the remainder

The original bound used one radius for all orders. Instead, include
the first term F(N,x−t) of the remainder in the lower bound. The
coefficient of t^j in F(N,x+k−t), divided by F(N,x+k), decreases
with k. Each normalized reciprocal contributes a geometric series
whose positive coefficients decrease. Also

    F(N,x+k)/F(N,x) ≤ Rₖ²,    Rₖ = (x)ₖ / (x+2N+1)ₖ.

For k ≥ 1, Rₖ ≤ x/(x+2N+1). The sum of Rₖ for k ≥ 1 is x/(2N).
To see this, subtract successive terms of (x)ₖ/(x+2N)ₖ and multiply
by (x+2N)/(2N). The last term tends to zero. Thus the omitted part
at each order is at most the first coefficient at that order times

    x² / [2N(x+2N+1)].

The [revised bounds](shifted_tight.json) gained 5 to 14 decimal places
of interval width in 162 comparisons. All enclosed the reference.
At shift 1/3, order 11 and N=48 the width dropped from below 10^−48
to below 10^−58. The calculation makes one extra update of F. The
comparison measures width at the same N and does not measure CPU time.

## A second starting function

[Hou and Sun, Remark 1.4](https://arxiv.org/pdf/2604.15172#page=7)
give the series in row 131. They cite Chu and Zhang (2014), Example 24.
Use their [starting function for Theorem 1.6](https://arxiv.org/pdf/2604.15172#page=19)
multiplied by −2. The same search fits a cubic numerator and a linear
denominator. The step in x is now two. For n ≥ 1 put

    u = x+2n−2,    v = x+3n−1,    w = x+n−1
    A = (−1)^(n−1) n ((n−1)!)² / (w)_{2n}
    F(n−1,x) = A (1/u + 1/(u+1))
    G(n,x) = A P(n,x) / [ D(n) u(u+1) v ].

For x>0 all denominators are positive. The ratio of the next A in n
to the current A is −n(n+1)w/[v(v+1)(v+2)]. The ratio for a step
of two in x is w(w+1)/[v(v+1)]. Use both ratios to clear

    F(n,x) − F(n−1,x) = G(n,x+2) − G(n,x).

The degree is at most seven. The checker tests eight values per variable.
For fixed n, G tends to zero at infinity. At x ≥ 1, w ≤ v and v ≥ 3n.
Thus |F(n,x)| ≤ (2/9)|F(n−1,x)|. Summing over x = 1,3,5,… is valid
since F(0,x) = 1/x² − 1/(x+1)². Its sum is π²/12 by the
[reciprocal square identity](HARMONIC.md#parity-and-harmonic-sums).
The geometric bound sends the residual to zero.

At x=1 the boundary term equals

    (−1)^(n−1) (n!)³ P(n,1) / [ (3n)! D(n) 2n³(2n−1) ].

For weights r,s and a target Mπ² the checker compares coefficients via

    −12 M P(n,1) = 2n D(n) [ (2n−1)r + ns ].

The polynomial has degree at most three. The same five boundary checks
as in the first calculation suffice. The higher order interval code
applies only to the first starting function.

## Why a direct extension fails for row 138

The [filter](pole_filter.py) tests the following family with integers
1 ≤ a ≤ b and 0 ≤ c ≤ a. It requires a rational difference in x of
step one, a rational G/F in N and x, and the boundary at fixed x>0.

    F(N,x) = C(N) / [(x)_{aN+1} (x)_{bN+1} (x+cN)],     C(0)=1.

At each pole add the coefficients of the inverse cubes of the local
variable. Translation preserves their sum. A rational difference must
therefore have sum zero. This also holds separately for inverse squares.
At N=0 the cube sum is one. The only triple pole at N is at −cN.
Its leading coefficient fixes

    C(N) = ((cN)!)² ((a−c)N)! ((b−c)N)!.

For fixed x the term ratio tends to B(c,a−c) B(c,b−c), where here
B(r,t) = r^r t^t / (r+t)^(r+t) with zero powers taken as one.
The rational multiplier cannot change this limit. For positive r,t
this factor is at most 1/4, with equality only at r=t=1. Indeed the
derivative of its logarithm in r is log(r/(r+t))<0 and symmetry gives
the same result for t. With a zero argument the factor is one.

Thus a limit of 1/4 requires (a,b,c)=(1,2,1). At N=1 this gives
1/[x²(x+1)³(x+2)]. The inverse-square coefficients are 1/2 at zero
and 1 at −1. Their sum is 3/2. At N=0 the sum was zero. This rules
out the entire stated family for row 138, even without a slope cap.
It does not rule out another proof or a different numerator.

The [finite check](pole_filter.json) ran through 442 triples with b ≤ 12.
Only (2,2,1) passed the rate and pole checks for 1/16. It is the
starting function used for row 140. Run `python tools/v9/pole_filter.py`
to reproduce the check.

## Can a polynomial numerator repair row 138?

Keep the same two rising factorials. Multiply by a polynomial in x
with coefficients rational in N. Assume a nonzero initial triple pole
and a rational multiplier G/F. The triple coefficient forces the value
at −cN to be nonzero. Normalizing by this value changes the boundary
by only a rational factor in N. The rate test still forces (1,2,1).

At a fixed shift x the remaining boundary, up to rational factors, is

    (N!)³ / [(x)_{N+1} (x)_{2N+1}].

In its consecutive ratio, count the offsets of linear factors modulo
one. A rational multiplier R(N) contributes R(N+1)/R(N), which adds
zero net counts in each class. The three numerator offsets are integers.
The denominator offsets are x, (x+1)/2 and (x+2)/2. Row 138 requires
two integer numerator offsets and two half-integer denominator offsets.
Thus the denominator classes must be 0, 1/2 and 1/2 in some order.
The last two differ by 1/2. One must be an integer, so x must itself
be an integer. That gives two integer denominator offsets, a contradiction.

This argument applies to every fixed positive real shift. The
[regression check](pole_filter.json) tested all 180 reduced fractions
in (0,1] with denominator at most 24. None matched. For row 140 the
same test retained the correct shift class represented by 1.
A different set of factorials or a different boundary is necessary.

## Test products with half steps

The [factorial screen](factorial_screen.py) looks for a rational function
F(N,x) whose sum over x = 1/2, 3/2, … is the remainder after N terms.
At N=0 use 1/x³. The sum at N=0 is 7ζ(3), since the odd terms
contribute 7/8 of ζ(3). Thus subtract **four times** the first N terms
of row 138. This choice makes the triple pole coefficient one.

For positive N form products of the factors

    (x + d/2)_{iN} ^ e,    d in {0,1},    1 ≤ |i| ≤ 4.

A negative length −m means 1/(x+d/2−m)_m. Use negative lengths
only for d=0 with negative exponent. Each exponent has magnitude
at most three. The sum of the magnitudes is at most eight. Require
Σ i e ≤ 0 and at most double poles. At x=−cN, with 1 ≤ c ≤ 4,
adjust the power of x+cN to make a triple pole. Divide by its leading
coefficient. Call the result B(N,x). Test remainders of the form

    F(N,x) = B(N,x) Σ from j=0 to D of U_j(N)(x+cN)^j / U_0(N).

Each U has degree at most D. Require U_0(N) nonzero at positive
integers. Require decay at least as fast as 1/x² for each N.

### Ratio screen

A rational factor in N leaves the limiting ratio unchanged. It also
leaves the signed count of linear factors in each offset class modulo
one unchanged. The boundary at 1/2 must have limiting ratio 1/4 and
offset counts +2 at zero and −2 at 1/2. These follow directly from
the consecutive ratio of the terms in row 138. The test assumes a
rational boundary multiplier with no change in the summation index.

For a gamma factor Γ(iN+d/2), record one offset (k+d/2)/|i|
for each 0 ≤ k < |i| with the sign of i. Negative slopes use the
reciprocal product after reflection. At integer poles use the leading
coefficient of the Laurent series. Both conventions give the same
offsets modulo one for d=0 or 1. Record |i|^i by its prime exponents.
Track the alternating sign for negative slopes separately. A zero
slope contributes no factors. Write S(i,d) for these counts and
prime exponents. For each product factor the boundary contribution
after normalization is

    S(i,(d+1) mod 2) − S(i−c,d) + S(−c,d).

The adjustment at the marked pole changes only rational factors.
Solve the linear equations for the exponents and enumerate the free
integers. Seven products survived, all at c=1.

### Exact test at fixed N

Expand the candidate in partial fractions. For each pole −a of order
r, remove its singular factor and take the first r Taylor coefficients
of what remains. Check the resulting proper fractions against the
original product at the boundary. The sums of coefficients at each
order must match 1/x³ separately for integer and half-integer offsets.
This follows by summing the coefficients of a rational difference
over each class. To compute the finite correction for a term
1/(x+a)^m, add the first floor(a) terms starting at x=1/2+frac(a).
The first-order divergences cancel within each class.

Set the total correction equal to the required partial sum. Multiply
by U_0(N) to obtain linear equations. Add equations for decay at
infinity. A common solution must have a denominator that is nonzero
at every sampled N. Test this on a basis of the rational null space.
A finite union of proper linear subspaces cannot cover that space.
A pass would leave the infinite identity open.

Run `python3 tools/v9/factorial_screen.py` to rebuild the [report](factorial_screen.json).
With D=3, four products passed each of the nine separate fits.
None passed the joint fit. The control uses the product from row 140,
including its endpoint factor at −2N. Its boundary starts at one and
the correction uses one quarter of the row 140 sum.

Increasing D to six and using N=1 through 21 still gave no joint
solution. Five products had a nonzero null space. In each case the
denominator had to vanish at a required step. The control passed
both tests. The first control run exposed a floating-point division
at its additional endpoint. The corrected code uses rational inputs
and rejects any matrix with a floating-point entry. The screen is
a finite calculation. Row 138 keeps its numeric status.

### Extra endpoint factors

The row 140 product uses two copies of the factor 1/(x+2N).
The [endpoint search](factorial_endpoints.py) adds one factor

    1/(x+iN+h/2)^r,   0 ≤ i ≤ 4,   h in {0,1},   r in {1,2}.

Skip the marked triple pole. Allow at most a double pole elsewhere.
Normalize the leading coefficient again. This change preserves the
ratio test. Fit D=3 using N from 1 through 4, then 7, then 12.
Each failure excludes every longer fit in the same model.

Run `python3 tools/v9/factorial_endpoints.py` for the [endpoint report](factorial_endpoints.json).
Of 103 choices for row 138, 30 failed at the first check and 67 at
the second. The last six all used (x−N)_N divided by (x)_N² before
the pole adjustments. Each used an integer endpoint with i=2, 3 or 4.
All six failed at the third check.

### Three endpoint choices give the same remainder sum

Of 16 control choices, three survived. One was the original double
pole at −2N. The others had a single extra factor at −2N or −N−1/2.
The [comparison](factorial_duplicates.py) selects one valid fit for
each alternative. Write F for the original row 140 remainder term
and L for the fitted term divided by F. For N ≥ 1 put

    H(x) = F(N,x) (x+N)(x+2N)² R(x).

The search requires R(x)=(x−1)(a+b x). It solves for a and b as
rational functions of N. It then checks the exact identity

    L(x) − 1 = H(x+1)/F(N,x) − H(x)/F(N,x).

For the two choices the [saved corrections](factorial_duplicates.json)
are −(x−1)/(8N⁴) and −(x−1)(12N+5x−5)/(16N⁵).
The common factors cancel the apparent half-step pole in the second
fit. The denominators are nonzero for N ≥ 1. In both cases H(1)=0.
For fixed N, F is O(x^(−4N−3)), so H tends to zero. Summing the
difference from x=1 gives zero. This argument applies to these two
representatives. It makes no claim about all possible fits.

Run `python3 tools/v9/factorial_duplicates.py`. Both changes L → L+1
failed. These are checked polynomial identities. Only the original
row 140 proof has independent Rust replay.

## Replay a change to the remainder

For the square kernel let the new summand be F times P/D. Here P
has degree at most five in x and eight in N. The nonzero polynomial
D(N) has nonnegative coefficients and degree at most eight. Use an
integer polynomial R with degree at most three in x and five in N.
For any fixed positive rational start s require R(N,s)=0. Set

    H(x) = F(N,x) (x+N)(x+2N)² R(N,x) / D(N).

At N ≥ 1, H is O(x^(3−4N)). The first and last boundary terms vanish.
Thus the remainder sums agree if

    P − D = (x+N) [x² R(N,x+1) − (x+2N)² R(N,x)].

The [search](../../crates/discover/src/generalize/shifted_wz/cancellation.rs)
removes terms in descending powers of x, then N. At x degree j+2,
a term of R of x degree j contributes its coefficient times j−4N.
The leading N term determines that coefficient. A nonzero residual
or a failed integer division ends the search for this representation.

The [verifier](../../crates/verify/src/shifted_wz/cancellation.rs)
replays the parent, checks the boundary by coefficients and evaluates
the cleared equation on nine values of N and six of x. These exceed
the respective degree bounds. The equation holds everywhere by
interpolation. This rule checks equality of the sums. Individual
summands can change sign or value.

Run `python3 tools/v9/remainder_change.py` after the release build.
Both [earlier fits](remainder_goals.json) passed separate [Rust replay](remainder_proofs.json).
All 170 altered inputs failed. Tests include a denominator with a zero
at N=10 even though the cleared equation holds. Reverse generation
and recovery agreed on all 18 basis directions (3x−2)x^j N^i at
s=2/3, for 0 ≤ j ≤ 2 and 0 ≤ i ≤ 5. These are duplicate checks.

## Transfer to a shift of two

Use the second starting function above with n=N+1, N ≥ 1. Set
w=x+N and z=x+3N. Add A(P/D−1) to F, with the same degree bounds.
The difference has step two. Set H=A z(z+1)R/D. Since the ratio
A(x+2)/A(x) equals w(w+1)/[(z+2)(z+3)], the test becomes

    P − D = w(w+1) R(N,x+2) − z(z+1) R(N,x).

The high coefficient at degree j+1 now has multiplier 2j−4N.
H is O(x^(j−2N)) for fixed N and x degree j of R. At N=1 require
the quadratic and cubic coefficients to vanish. This extra condition
prevents a nonzero or infinite limit. At N ≥ 2 the degree cap suffices.
The starting boundary condition stays R(N,s)=0.

At s=2/3 the six linear directions from the earlier experiment passed.
The ten higher directions first failed the limit test. Multiplying by
1−N repaired the limit and kept the N degree at most five for the ten
tested directions. All 16 repaired or unchanged directions passed
generation and recovery. Changing s to 1 broke every witness.

## Denominators after reducing a change

Reducing P and D can remove a common factor that the integer
correction still needs. The search now tries 1, 2, 4 for the first
kernel and 1, 2 for the second. A witness with scale b stores bR.
The verifier multiplies P−D by b in the cleared equation. It checks
the same boundary conditions and rejects zero scale. Failure to
recover a witness gives no conclusion about equality.

### Finite check in Rust

Order coefficients by x degree first and N degree second. In the
current degree ranges each map M takes 24 input coefficients to
54 output coefficients. The [matrix search](remainder_scale.py)
uses Smith normal form, an integer diagonal reduction. It constructs
an integer matrix L with L M = b I. The first calculation produced
entries too large for standard JSON conversion. To shorten them,
reduce the entries modulo the absolute determinant of a nonsingular
24-row block. Restore the difference with that block's adjugate.

The [Rust check](../../crates/verify/examples/remainder_scale.rs)
rebuilds each column of M by multiplying linear factors. It checks
the [saved matrices](remainder_scale.json) with signed integer
arithmetic. It needs no diagonal reduction. All 48 columns passed.
The [damage test](test_remainder_scale.py) rejected 58 altered
matrices or parameters. A first overflow test changed a coefficient
on a zero row of M. That left the identity valid. The revised test
uses a nonzero row. If M R is integral then bR=L(MR) is integral.
This proves sufficiency within the dimensions of the check.
Rust still limits each stored coefficient to a signed 64-bit integer.

### Written argument for arbitrary degree in N

Let R be a polynomial with rational coefficients. Assume its image
under the difference map has integer coefficients. We use the fact
that multiplying by a primitive integer polynomial cannot remove a
denominator. To see this, clear the least common denominator. Reduce
modulo a prime that divides it. Both factors remain nonzero, and their
product cannot vanish in a polynomial ring over a field.

For step one keep x degree at most three. Write r_j for the coefficient
of x^j in R. Divide the image by x+N. Division by this monic factor
keeps integer coefficients. The coefficients at x powers 4, 3, 2 and
0 of the quotient are

    (3−4N)r_3,
    (2−4N)r_2 + (3−4N²)r_3,
    (1−4N)r_1 + (1−4N²)r_2 + r_3,
    −4N²r_0.

Reading in order shows that r_3, 2r_2, 2r_1 and 4r_0 are integral.
Thus 4R is integral. For the integer start 1 the condition R(N,1)=0
even gives integral 2R. At start 1/4 the example R=x−1/4 requires
scale four and has integral image.

For step two the argument allows any x degree. Every image of an
integer polynomial has even coefficients. Divide the operator by two.
Modulo any odd prime the highest x term of an input of degree j gives
a coefficient multiplied by j−2N. This polynomial is nonzero, so
the map is injective. Modulo two the divided map is

    (x+N)(x+N+1) ∂R/∂x − N R.

Write R=E+xO with E and O even in x. The odd part of the output is
x(1+N)O. A zero output forces O=0 and then E=0. Hence the divided
map is injective modulo every prime. Apply it to 2R. A prime dividing
the least denominator of 2R would contradict injectivity by the
same reduction argument. Thus 2R is integral. At start 1 the example
R=(x−1)/2 requires scale two. Both examples meet the limit conditions
and pass the Rust tests after reducing P and D.

This argument concerns denominators only. Higher powers of x can
violate the limit at infinity. The Rust degree limits remain in force.

## Alternating bounds for the omitted sum

The earlier bound includes F(N,x) in the lower endpoint. For the
remaining terms put m=2N and z=x+1+k for k=0,1,… . Define

    J(z) = (N!)⁴ / (z)_{m+1}²
    E(z) = (z)_a (z)_b
    T(z) = J(z) E(z) [p + q/(z+N)].

Start with a=b=p=0 and q=1. Then T(z)=F(N,z). Choose a factor to
remove from either product. Call its current length a and the other b.
The next product is E'(z)=(z+a)E(z). Set

    H(z) = w (z+m)² J(z) E(z).

Since J(z+1)/J(z)=z²/(z+m+1)², the identity T+T'=H(z)−H(z+1)
reduces to

    (p(z+N)+q) + (z+a)(p'(z+N)+q')
        = w (z+N) [(z+m)² − (z+a)(z+b)].

Primes denote the next state. The right side has degree at most two.
The [search](../../crates/discover/src/generalize/shifted_wz/tail.rs)
sets z=−N and z=−a and compares leading coefficients. This gives

    q' = q/(N−a),    w = (p+q')/(m−a)²,    p' = w(2m−a−b).

It chooses a less than N. The [Rust verifier](../../crates/verify/src/shifted_wz/tail.rs)
checks nonnegative states, positive weights, factor counts and the
cleared identity at three distinct integers. Each accepted step starts
with a+b less than 2m, so H tends to zero. Summing over k gives the
current tail as H(x+1) minus the next tail. Successive steps alternate
between upper and lower bounds.

The same signs hold for each coefficient after replacing x by x−t.
Every numerator factor in E cancels a denominator factor in J. Each
remaining reciprocal has nonnegative coefficients. This also holds for
H because both lengths are at most m. For |t| ≤ x/2 the tails are
bounded by the sums at t=x/2. The slowest allowed decay is O(k^−2).
This justifies the coefficient calculation. The verifier multiplies
the series for F(N,x−t) by (x−t)²(x+N−t) to obtain the initial H
without its weight. It updates this series by one linear factor per
step. Intersect every interval with the previous bounds.

Run `python3 tools/v9/tail_bounds.py` for the [paths](tail_paths.json)
and [comparison](tail_bounds.json). Use the same 8, 24 or 48 main terms,
six shifts and orders 3 to 11 as in the earlier study. Eight corrections
on one product added 0 to 10 decimal places of width, with median 4.
Alternating products added 0 to 12, with median 6. All 162 alternating
intervals were strictly narrower than their single-product counterparts.
At N=48 the width improved by a factor of at least 1,453,090 over the
old bound. All intervals contained the independent reference intervals.
Replay rejected all 34 mutations. One run used 3.522 CPU seconds for
the old bounds and 4.073 for alternating corrections, including process
startup and interval decoding. This comparison fixes the main term count.

## Why balanced paths minimize the bound

This comparison fixes N, the number of corrections and the two-product
rule above with both lengths at most N. It allows any positive shift
and any coefficient order. It concerns interval inclusion. It does
not compare the CPU cost of different proof methods.

First fix final lengths a,b with sum d. Let E_i be the partial products
along any path to these lengths. The polynomial B is the alternating
sum of w_i E_i for i from zero through d−1. Define

    L(B) = (z+m)² B(z) − z² B(z+1).

Adding the difference equations gives (z+N)L(B) congruent to 1
modulo E_d. In the basis E_0 through E_{d−1}, the image of E_i under
L is a multiple of E_i plus a multiple of E_{i+1}. Its diagonal
coefficient is (m−c)², where c is the length selected at step i.
Multiplication by z+N also has triangular form with diagonal N−c.
Both are nonzero since c<N. Thus B is unique. The endpoint bound
before intersection depends only on a and b.

Suppose a≥b+2. Compare paths that reach (a−1,b) in the same way.
Then select length a−1 or b. The weight (p+q/(N−c))/(m−c)²
increases strictly with c since p≥0 and q>0. The common factor
multiplying this weight has nonnegative series coefficients. A smaller
weight lowers the upper endpoint on odd steps and raises the lower
endpoint on even steps. By uniqueness, replacing (a,b) by (a−1,b+1)
improves the bound for any original path. Symmetry handles b≥a+2.
Alternating the two products reaches a balanced endpoint at every
prefix. Intersecting the successive bounds preserves this ordering.

Run `python3 tools/v9/tail_policy.py`. The [prefix check](tail_policy.json)
covered all 252 admissible paths of length ten at N=5 and all 1,024
at N=10. Exact polynomial calculations agreed on all 2,968 distinct
prefixes across these cases. All 35 transfers from a longer product
had the required sign. This supports the written argument.

## Cost at matched accuracy

Run `python3 tools/v9/tail_cost.py` for the [timing record](tail_cost.json).
Use shift 1/3 to choose the term count by binary search. Check that
one fewer term fails. For each target test the five other public
shifts and all nine orders. Each width must be at most 10 raised
to the negative target power. All 270 comparisons met their targets
and contained the independent intervals. Three rotations give median
CPU time per five shifts. This includes process startup and decoding.
It excludes calibration, path fitting and reference checks.

| Decimal places | Corrections | Main terms | Median CPU |
|---:|---:|---:|---:|
| 30 | 0 | 25 | 569 ms |
| 30 | 8 | 18 | 381 ms |
| 30 | 16 | 17 | 425 ms |
| 55 | 0 | 46 | 1,898 ms |
| 55 | 8 | 37 | 1,456 ms |
| 55 | 16 | 33 | 1,224 ms |

The fastest tested length changed with the target. These tests reuse a
single proof on public data. They give no independent transfer credit.

## One certificate for all shifts and orders

Let a,b be the lengths **before** the final correction and require
a,b≥1. Consecutive endpoints differ by the coefficients of the last
H(x+1−t). The final interval lies between these endpoints. After
cancelling the rising factors,

    H(z) = w (N!)⁴ / [(z+a)_{m−a} (z+b)_{m−b}].

The power series in t has nonnegative coefficients. At t=1 its value
is H(x)≤H(0) for any positive real x. Thus each coefficient is at
most H(0). The normalization by binom(j+2,2) can only reduce it.
Only H needs to be evaluated at t=1. The original sum can have a
smaller radius. The width for every order 3+j, j≥0, is at most

    C = w (N!)⁴ (a−1)! (b−1)! / ((2N−1)!)².

The [Rust verifier](../../crates/verify/src/shifted_wz/tail.rs)
replays the parent identity and every step. It computes C by division
over both ranges and requires C ≤ 10^(−places). The coefficient and
limit arguments are written above. The numerical interval evaluator
still limits j to eight and uses small positive rational shifts.

### Select a count without calibration

The search orders balanced paths by N and then by length. At state
(a,b) the reciprocal coefficient q equals
(N−a)!(N−b)!/(N!)². The next weight satisfies w/q≥1/(m²N).
Writing the same bound with binomial coefficients gives

    C = (w/q) m² / [ab binom(2N,N)² binom(N,a) binom(N,b)].

Since a,b≤N and binom(k,i)≤2^k, C≥1/(N³ 64^N). Skip a count
only if even this lower bound exceeds the target. The screen applies
to this certificate. A different proof may give a smaller width.

For the unlimited mathematical rule take a=b=r=floor(N/2), N≥2.
The ratio u=p/q starts at zero. At step i with selected length
c=floor(i/2), the update is

    u' = (2m−i) [(N−c)u+1] / (m−c)² ≤ u + 2/N.

Thus u≤4 and w/q≤5/N². Each central binomial coefficient is at least
the average coefficient, 2^k/(k+1). Together with the lower bound,
this shows that the Nth root of C tends to 1/64. This is a rate per
main term with about N extra corrections. It gives no rate per CPU
second. The finite implementation permits at most 64 terms and 64
corrections. No priority claim follows from this rate.

### Results

Run `python3 tools/v9/tail_uniform.py`. The [exact scan](tail_uniform.json)
checked the first passing pair against an exhaustive search with no
count skips. All targets from 1 through 115 passed independent replay.
The other 13 targets through 128 had no witness in this grid.
All 20 mutations failed. The [saved examples](uniform_goals.json)
and [witnesses](uniform_proofs.json) include the highest passing target.

| Decimal places | Main terms | Corrections |
|---:|---:|---:|
| 10 | 7 | 5 |
| 30 | 18 | 13 |
| 55 | 31 | 31 |
| 80 | 45 | 40 |
| 100 | 56 | 50 |

For each listed target test x=1/1024, 13/11 and 37/2 at orders 3
through 11. All 135 intervals met their targets and contained the
Euler–Maclaurin reference intervals with 256 terms and corrections
through degree 160. These are stress cases for one proof.

## Direct prefix control

Use the [Hurwitz zeta shift identity](https://dlmf.nist.gov/25.11.E3)
K times. Sum the first K terms directly and apply the earlier interval
rule at y=x+K. Take K≥2 and m=2N. The interval width at order 3+j
is at most y²/[m(y+m+1)] times the coefficient of t^j in F(N,y−t).
This coefficient is at most F(N,y−1) by positivity. The factor
y²/(y−1)² decreases with y and all remaining reciprocal factors
decrease. Substitute y=K to obtain the uniform bound

    B(N,K) = K² (N!)⁴ ((K−2)!)² /
        [m (K+m+1) (K+N−1) ((K+m−1)!)²].

The [verifier](../../crates/verify/src/shifted_wz/tail.rs) replays the
parent and multiplies the factors directly. The [search](../../crates/discover/src/generalize/shifted_wz/tail.rs)
minimizes N+K and uses smaller N to break ties. It limits N and K
to 64 each. This objective counts steps. Their CPU costs differ.
The interval evaluator applies the existing 12-bit rational limit
to both x and x+K. The uniform argument covers real x>0.

### Timing and width

Run `python3 tools/v9/tail_prefix.py`. All 128 target widths passed
replay. The nine changes to term counts or targets failed. The
[timing experiment](tail_prefix.json) used shifts 1/3, 1 and 7/3
and orders 3 through 11. All 243 intervals contained the independent
reference intervals. Times are median CPU milliseconds for all three
shifts over three rotations. They include startup and decoding.
They exclude selection and independent reference calculations.

| Places | Alternating N, steps | CPU | Direct at same counts | Selected N, K | Direct CPU |
|---:|---:|---:|---:|---:|---:|
| 30 | 18, 13 | 280 | 303 | 13, 7 | 150 |
| 55 | 31, 31 | 966 | 989 | 21, 16 | 397 |
| 100 | 56, 50 | 3,193 | 3,763 | 41, 25 | 1,584 |

At equal counts all 81 direct intervals were narrower. Direct replay
took longer in each timed group at those counts. Selecting the counts
for the target reversed the timing result. The alternating selector
minimized N first. The direct selector minimized N+K first.

### Compare the same objective

Run `python3 tools/v9/tail_tradeoff.py` to minimize total steps for
both certificates. [All 115 shared targets](tail_tradeoff.json)
required fewer steps with the direct certificate. Savings ranged
from 2 to 51. At 30, 55 and 100 places the alternating counts were
(21,6), (38,9) and (64,22). These counts were checked separately
from the timing study.

There is also a general reason. Let h=a+b be the number of factors
removed before the final alternating correction. Then a,b≥1 and
h≤2N−1. Its weight satisfies w≥1/(m² N^(h+1)) since each update
of q divides by at most N. At the same N take K=h, one fewer direct
term than the number of corrections. Dividing the two caps gives

    B(N,h)/C ≤ h² m N / [(h+m+1)(h+N−1)]
        × N^h/(m)_h × (h−2)!/(m)_h × binom(h−2,a−1).

The first product ratio is at most 2^(−h). The second is at most
2^(2−h)/[m(m+1)], since i/(m+1+i)≤1/2 for 1≤i≤h−2.
The binomial factor is at most 2^(h−2). Consequently

    B(N,h)/C ≤ h² N / [(h+m+1)(h+N−1)(m+1) 2^h] < 1.

The Rust regression test compares the two sides before these last
estimates for all 64,914 admissible triples (N,a,b) under the caps.
The inequality compares the two uniform certificates. It need not
order the actual errors or CPU times.

## Select counts by adjacent ratios

For fixed S=N+K write n=N and k=S−n. The ratio B(n+1,k−1)/B(n,k) is

    n(n+1)³ (k−1)² (S+n+1) / [k² (k−2)² (S+n+2) (S+n)²].

This increases with n for k≥3. Group the factors as n(n+1),
((n+1)/(S+n))², ((k−1)/(k(k−2)))² and (S+n+1)/(S+n+2).
Each increases. A binary search finds the minimum on each allowed
diagonal. The minimum decreases as S increases. Increasing K alone
reduces B because the ratio is bounded by (K+1)²/(K+2N)².
Increasing N alone reduces both the prefactor and F(N,K−1).
At least one of the two counts can increase until both reach 64.
Find the first passing diagonal, then the first passing n on its
decreasing side. This preserves the original tie rule.

Run `python3 tools/v9/tail_select.py`. The [selection benchmark](tail_select.json)
matched the exhaustive choices and replayed all 128 results. Full
width tests dropped from 140,501 to 1,584. Each target needed at
most 14 full tests plus cheap ratio comparisons. Four runs alternating
the order gave median CPU times of 79.42 ms for scanning and 11.62 ms
for the ratio search. This measures selection only. It includes
startup, table construction and decoding.

## Study 155. A signed recurrence for reciprocal squares

The comparison in [study 154](PRODUCT_GROUPS.md#independent-comparison)
suggested keeping the alternating sign in the sum for Catalan's
constant. We chose a factorial product with one double pole. The
[Rust search](../../crates/discover/src/generalize/shifted_wz.rs)
fits its multiplier and infers both weights. This design used the
public catalog. We make no claim of priority.

Let x > 0 and let s equal 1 or −1. Write (x)ₘ for the product of m
successive factors starting at x. For N ≥ 0 and n ≥ 1 put

    F(N,x) = s^N (N!)² / ((x)_{2N+1} (x+N))
    H(n,x) = s^(n−1) ((n−1)!)² P(n,x) / (D(n) (x)_{2n} (x+n−1)).

The identity to find is

    F(n−1,x) − F(n,x) = H(n,x) + s H(n,x+1).

The search takes P of total degree at most two. It tries a constant
denominator before a linear one. It solves rational linear equations
without the target weights. With b = x+2n and c = x+n the
[verifier](../../crates/verify/src/shifted_wz.rs) checks

    bc P(n,x) + s x(c−1) P(n,x+1)
      = D(n) ((b−1)bc − s n²(c−1)).

A five by five grid suffices because the degree is at most four.
The verifier requires D(1) > 0 and a nonnegative slope. The two fits,
up to scale, give

    s =  1    P/D = (x+3n−1)/2
    s = −1    P/D = [2x²+(8n−5)x+(5n−3)(2n−1)] / [2(2n−1)].

Multiply the identity at x+k by (−s)^k and sum over k ≥ 0.
Only H(n,x) remains on the right because H(n,x+k) tends to zero.
Even for n = 1 it is O(1/k). Sum over n from 1 through N.
The remaining F terms have absolute sum bounded by

    sum over k ≥ 0 of 1/(x+k)², divided by binom(2N,N).

Indeed (y)_{2N+1} ≥ y(2N)! and y+N ≥ y for y > 0.
This bound tends to zero. Thus for every real x > 0,

    sum over k ≥ 0 of (−s)^k/(x+k)² = sum over n ≥ 1 of H(n,x).

### Two catalog boundaries

At x = 1/2 the left side is 4 times Catalan's constant for s = 1.
For s = −1 it is π²/2 by the sum over odd reciprocal squares.
Denote these prefactors by L = 4 and L = 1/2. The catalog product
C satisfies (1/2)_{2n} = 4^n (n!)² C(n). Thus the boundary weights
u, v and the catalog multiple M must satisfy

    2 s M P(n,1/2) = L D(n) ((2n−1)u + n v).

Search solves for the weights at n = 1, 2 with M = 1. Replay checks
the entire polynomial identity and the [source](../../crates/verify/examples/v8_replay/source.rs).
The two signs share one proof structure.

| Row | s | Rate | u | v | M | Target |
|---|---:|---:|---:|---:|---:|---|
| 129 | −1 | −1/4 | 1 | 3 | −1/2 | π² |
| 132 | 1 | 1/4 | 1 | 4 | 8 | Catalan's constant |

The analytic argument above justifies the rule for infinite sums.
The Rust check covers the cleared identities, degree and sign bounds,
and catalog binding. It uses the usual odd-square evaluation as an
analytic input. This is a specialized series check outside the L0
ordered-field kernel. Neither sign gives the 16/27 rate of row 137.

## Study 156. Which products can this recurrence reach?

Keep the initial term 1/x². Consider a remainder of the form

    F(N,x) = C_N ∏ (1−x)_{aN} / ((x+tN)_{(b−t)N+1} (x+cN)).

The product can have any finite number of positive integer slopes a.
Assume integer 0 ≤ t ≤ c ≤ b. Use horizontal sign y = ±1 and
a rational certificate H satisfying F(N−1,x) − F(N,x) =
H(N,x) − y H(N,x+1). At x = 1/2 require the boundary term to
equal F(N,1/2) times a nonzero rational function of N for all
sufficiently large N. There is no change of index.

At the poles x = −j, sum the coefficients of the double poles with
weights y^j. This sum vanishes for a rational difference as above
because translation shifts the coefficients one place. Thus its value
for F stays at the initial value one. There is just one double pole
at −cN. Removing it gives

    C_N = [y^c (−1)^(c−t)]^N ((c−t)N)! ((b−c)N)!
          × ∏ (cN)!/((a+c)N)!.

The weighted sum of the simple pole coefficients must also stay zero.
The [screen](half_screen.py) uses that second condition only for
rejection. It checks N from 1 through 8 after matching the sign.

Use (1/2)ₘ = (2m)!/(4^m m!). Up to a rational function, the absolute
boundary is a product of factorials times 4^(dN), where
d = b−t−Σa. This representation is unique after cancellation.
In a quotient of two representations, let h be the largest remaining
factorial slope. The consecutive ratio has a nonzero signed factor
count at offset 1/h modulo one. No smaller slope contributes there.
A rational function of N has a consecutive ratio with zero counts.
Thus no such h can remain. The limiting ratio then fixes the scale.

For d > 0, every a and t is less than b. Each a+c is less than 2b.
Hence the unique largest slope is 2b with exponent −1. This fixes b.
It also bounds all choices for t, c and the partition of b−d−t.
For row 137 the factorial form is

    256^N (3N)! (2N)! N! / (6N)!.

The scale forces d = 4. The largest slope forces b = 3. This violates
d ≤ b. No choice in the stated class works, even with unbounded slopes.
It leaves open other pole structures, starts and changes of index.

Of 99 rational cases, 66 lie outside the positive-excess test.
Another 25 failed the scale condition, two failed the largest slope
test and one failed the remaining counts. Five passed these first
tests. Row 112 failed the simple residue test at N = 1. Rows 81
and 103 have target π. The surviving sign gives π²/2 at x = 1/2,
so this evaluation does not supply their targets by rational scaling.
Rows 129 and 132 gave exactly the slopes and signs of study 155.
The necessary tests alone give no proof of a sum.

Run `python3 -I tools/v9/half_screen.py` to reproduce the [screen](half_screen.json).

## Studies 157–158. Separate integer and half-integer poles

The [extended test](signed_screen.py) uses products of
(x+h/2)_{iN} raised to signed integer powers e. Use h = 0 or 1,
1 ≤ |i| ≤ 4 and |e| ≤ 3. Require Σ|e| ≤ 8 and Σ i e ≤ 0.
Negative lengths use h = 0 and e < 0. Allow at most simple poles
before the adjustment at −cN, where 1 ≤ c ≤ 4. Set that pole's
order to two. Normalize its coefficient so its weighted value is one.
The boundary at x = 1/2 must match the consecutive ratio up to
a rational multiplier and its shift. The test uses signed offset
counts and prime exponents as in the earlier ratio screen. The sign
of the boundary ratio follows from N = 1 and 2. Each product has
a fixed number of negative factors per increment of N up to a
constant offset. The rational multiplier has limiting ratio one.

The first version lost the alternating control. Its product omitted
the final factor x+2N. The revised test allows one extra simple
denominator factor x+iN+h/2 with 0 ≤ i ≤ 4 where no pole exists.
This includes the missing endpoint. At each N sum the coefficients
of simple poles separately at integers and half integers with
weight y^floor(j) at pole −j. Both sums must vanish. Check N = 1
through 8. The [records](signed_screen.json) include the first failure.

| Row | Ratio and sign matches | Passed both residue tests | Also matched the finite sums without correction |
|---|---:|---:|---:|
| 129 | 76 | 13 | 1 |
| 132 | 76 | 1 | 1 |
| 137 | 34 | 0 | 0 |

For the [finite test](signed_fit.py), write j = l + r for the
integer and fractional parts. Summing a pole of order m from x = 1/2
with sign y gives y^l times the sum from 1/2+r after removal of its
first l terms. Add those removed terms with the same weighted
coefficients. They must equal the first N boundary terms. Use the
normalized catalog terms times 4 for Catalan's constant or 1/2 for
π². Both controls recover exactly the product in study 155.

For row 137 repeat the test on all 34 forms. Multiply each by
Σ Uᵢ(N)(x+cN)^i / U₀(N), where 0 ≤ i ≤ 3 and each U has degree
at most three. This retains the normalized double pole. Require
decay at least as fast as 1/x². The equations for simple poles use
both the value and derivative of this multiplier at the double pole.
Thirty forms failed at N = 1 and one at N = 2. The three remaining
systems had zero nullity across N = 1 through 10. No nonzero choice
of coefficients met those conditions. This [finite exclusion](signed_fit.json)
applies only to the tested forms and limits.

```sh
python3 -I tools/v9/signed_screen.py
python3 -I tools/v9/signed_fit.py
```
