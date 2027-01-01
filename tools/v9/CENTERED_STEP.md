# Study 292. Generate weights by recurrence

The [previous test](CENTERED_WEIGHT.md) excluded weights rational in
the step n for 2≤j≤16. Allow the weights to depend on the previous
step. The resulting differences exist for every integer j≥2.
This uses the [Markov–WZ method](CENTERED_WEIGHT.md#study-291-compare-with-existing-methods).
The construction below concerns rational identities at finite steps.

Keep equation (1) of the previous test. Start with p₀=0. Put
m=floor(j/2), r=2m+3−j, and write

    Qₙ(x) = cₙ (2x−1)^(r−2) + dₙ (2x−1)^r.

### Generate one step

Match the coefficient at x^(2m+4). This fixes

    2^r j^j (2m+2−2n) dₙ = −[x^(2m)] pₙ₋₁(x).

Once dₙ is known, evaluate at x=n/j to get cₙ. The remaining
polynomial on moving all terms except pₙ to one side is even.
Its degree is at most 2m+2. Its two roots ±n/j allow division by
n²(n²−j²x²). This determines an even pₙ of degree at most 2m.

### The exceptional step

When n=m+1 the first divisor vanishes. The right side also vanishes.
Indeed, through step m we have the rational identity

    Fₘ(x) − 1/x³ = H(x+1) − H(x),
    Fₘ(x) = T(m,x) [1/x²+pₘ(x)].

A rational difference has zero coefficient of 1/x in the expansion
at infinity. Polynomial terms give no negative powers and translation
leaves the coefficient of 1/x unchanged. The leading term of T(m,x)
is (−j²)^m (m!)² x^(−2m−1). The coefficient of x^(2m) in pₘ
must therefore be zero. We may choose dₘ₊₁ freely. After this step
the divisor never vanishes again. Every subsequent coefficient is
an affine function of this one parameter.

### Checks

The [Rust search](../../crates/discover/src/generalize/shifted_wz/centered.rs)
builds coefficient lists and divides in ascending powers. The
[separate verifier](../../crates/verify/src/shifted_wz/centered.rs)
uses values at the m+3 integers from 0 to m+2. The residual is even
of degree at most 2m+4. These distinct squared arguments prove the
identity by interpolation. Replay checks the initial polynomial and
the free coefficient where it is used.

The [experiment](centered_step.py) gave just j, a count and a free
value to the isolated generator. For each j from 2 through 32 it
used values 0, 1 and −2/3 and ended at step m+6. It checked the
vanishing coefficient, agreement before the exceptional step and
affine dependence of every later coefficient. All 93 sequences
and 1,326 steps passed. All 124 changed cases failed. The
[report](centered_step.json) stores the length and a digest of the
three sequences at each j. They share one construction.

A finite difference does not establish the value of an infinite
sum. In particular H can have a nonzero limit at infinity. Its
contribution must be included before making a series claim.

    cargo build --offline --release -p discover --bin centered_step -p bench --bin bench -p verify --example centered_step
    python3 -I tools/v9/centered_step.py

## Study 293. Clear denominators once per step

The first implementation replayed the polynomial identity with
rational numbers at every point. Each rational operation can require
a reduction by a greatest common divisor. The revised verifier uses a
common positive denominator for the two weights and the flux. It
then works with integers at all m+3 points. Multiplication by the
common denominator preserves equality in both directions.

On the same 93 valid sequences, the first version used 14.744 CPU
seconds. The two runs around it with integer evaluation used 0.086
and 0.086 CPU seconds. The measurement used child user and system
time for one batch per run. It included decoding and excluded
generation. The old executable was a local build before this change.
This is a local timing comparison of verifier arithmetic. It does
not measure learning or transfer. Replaying the experiment also
preserved all 124 rejections and all saved digests.

## Study 294. Remove the upper boundary

Use j≥2, m=floor(j/2) and r=2m+3−j. Write V(x)=(1−j²x²)/(1−x²)².
For the generated sequence set

    T(N,x) = (1/x) ∏ from i=1 to N of V(x/i)
    Fₙ(x) = T(n,x) [1/x²+pₙ(x)]
    Hₙ(x) = T(n−1,x) (jx−n−j+1)ⱼ Qₙ(x)/(x−n)².

Equation (1) gives Fₙ−Fₙ₋₁=Hₙ(x+1)−Hₙ(x). For each integer
s from 1 to j−1 take h=s/j. At x=h the product in Hₙ has
a zero if n≤s. If n>s the numerator of T contains the zero
from i=s. No denominator vanishes on h plus a nonnegative integer.

Let G_N be the sum of Hₙ from 1 to N. For N≥m the function
F_N is O(x^(−3)) by the vanishing coefficient at step m and the
degree bound at subsequent steps. Since G_N(x+1)−G_N(x) is proper,
the polynomial part of G_N is constant. Denote it by C_N.
Telescoping over x=h,h+1,… gives

    Σ over k≥0 of F_N(h+k) = ζ(3,h) + C_N,

where ζ(3,h) is the sum of 1/(h+k)³. Both sums converge absolutely.
The initial fluxes can grow separately. They must be added before
taking the limit.

At infinity Hₙ is O(x^(2m+2−2n)). Therefore for N≥m+1,

    C_N = C_m + (−j²)^m (m!)² j^j 2^r dₘ₊₁.

Exactly one free coefficient cancels the upper boundary. For j=2
the value is −3/64. The identity then sums to 7ζ(3) at h=1/2.
Its difference from the original reciprocal cubes is explicit.
It gives no additional independent formula credit.

### Two calculations

Multiply G_N by the monic polynomial D_N=x ∏ from i=1 to N
of (x²−i²)². The generator builds coefficients at N=m. The
verifier evaluates the cleared polynomial at N=m+1. It uses
Dₙ Hₙ equal to

    (x+n)² (jx−n−j+1)ⱼ Qₙ(x) ∏ from i=1 to n−1 of i²(i²−j²x²).

The forward difference of order 4N+1 divided by (4N+1)! gives the
coefficient of degree 4N+1, hence C_N. The sum check requires zero.

The [direct test](centered_sum.py) found 11 parameters inside the
128-bit input bound among j=2 through 32. For each one a second
sequence passed all finite identities but failed the upper boundary
test. An independent partial fraction expansion checked 268 sums
including the nonzero corrections. It grouped the poles at ±i before
summing. The [direct record](centered_sum.json) lists the 11 values.
The remaining 20 inputs need a different representation.

    python3 -I tools/v9/centered_sum.py

## Study 295. Combine two checked sequences

Keep the input bound. Generate one sequence for dₘ₊₁=0 and one
for dₘ₊₁=1. Replay both. Call their upper limits A and B.
The verifier rejects mismatched factors, counts or free inputs.
It requires A≠B and computes c=A/(A−B). Taking 1−c times the
first sum plus c times the second gives the same cubic part.
Its upper constant is (1−c)A+cB=0. All derived arithmetic is exact.

The [comparison](centered_combine.py) matched the generator's
coefficient calculation for all 31 values j=2 through 32.
The [values](centered_combine.json) use up to 542 bits.
Twenty exceed the 128-bit input bound. All eleven smaller results
agreed with direct replay. All 93 damaged pairs failed.

For a further check, write the poles at t and −t for positive
integer t as

    aₜ [(x−t)^(−2) − (x+t)^(−2)] + bₜ [(x−t)^(−1) + (x+t)^(−1)].

Odd symmetry gives these signs. The pole at zero has cubic
coefficient one. The simple coefficient there is −2 Σ bₜ by
decay at infinity. The [partial fraction check](centered_sum.py)
computes aₜ and bₜ by value and derivative after clearing (x−t)².
At shift h, the double terms leave the sum of (h+i)^(−2) from
i=−t through t−1. The simple terms together with their share of
the pole at zero leave the sum of 1/(h+i) from −t to −1 minus
the sum from 0 through t−1. These finite corrections reproduced
both constants at all 496 positions s/j and both lengths m+1
and m+5. This gives 1,984 checks. Equivalent rational shifts can
recur at different j. All results share a boundary correction.

    python3 -I tools/v9/centered_combine.py

## Study 296. A lower bound for cancellation

Take h=s/j as above. Write B(x)=T(N,x)/x² and y=x². Every allowed
weight gives F_N(x)=B(x)P(y) with P(0)=1 and degree at most m+1.
This includes the combined sequence. Choose m+2 distinct grid
positions xᵢ=h+kᵢ beyond N/j. Put yᵢ=xᵢ². Interpolation at zero
gives

    wᵢ = ∏ over l≠i of y_l/(y_l−yᵢ)
    1 = Σ wᵢ P(yᵢ)
    max |F_N(xᵢ)| ≥ 1 / Σ |wᵢ/B(xᵢ)|.

No coefficient of P is needed. The [search](centered_loss.py)
locates a peak of |T| on the grid between N/j and N. Its successive
absolute ratio is

    [(x−N)/(x+N+1)]² (jx+N+1)ⱼ / (jx−N)ⱼ.

Each factor decreases on that interval. Use adjacent points around
the crossing. The [checker](../../crates/verify/examples/centered_loss.rs)
evaluates each product directly. It verifies all monomial moments
through m+1, then checks the bound. The [record](centered_loss.json)
lists j,N,s, first grid index and the floor of the base-two logarithm
of the bound divided by h^(−3)+1/(2h²). That denominator bounds
ζ(3,h) above by integral comparison.

All 72 bounds passed and 144 damaged certificates failed. At j=2,
N=96 and h=1/2, one term has magnitude at least 2^165 times the
answer. At j=16, N=96 and h=1/16 the factor is at least 2^743.
These are lower bounds on cancellation in direct summation. Exact
arithmetic remains valid. They give no timing or rounding guarantee.

### Exponential growth for fixed j

Take consecutive xᵢ=N/√2+O(1) on the grid for fixed j,s. Write

    g(t) = (1+t)^(1+t) |1−t|^(1−t).

Then |B(xᵢ)|^(1/N) tends to g(j/√2)/g(1/√2)². To see this,
write the product of |1−x²/k²| for k=1 through N as the product
of |k−x| and k+x divided by (N!)². For 0<x<N the first product
splits at floor(x) into two rising factorials with fixed fractional
offsets h and 1−h. For jx>N the first product is a falling
factorial. Stirling's formula in both cases gives g at the
corresponding scaled argument. Polynomial factors vanish after
taking Nth roots. At j=2 the ratio is four by direct simplification.
It increases with j since g is increasing above one. The interpolation
weights grow at most as a power of N since each yᵢ is O(N²) and
the gaps are of order N. Thus for fixed j the lower limit of the
Nth root of the largest magnitude is at least four. This written
bound applies even to weights chosen separately at each N.

    cargo build --offline --release -p verify --example centered_loss
    python3 -I tools/v9/centered_loss.py
