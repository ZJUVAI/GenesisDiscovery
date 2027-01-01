# Study 288. Can a product preserve a cubic pole?

## A control from row 2

Take the [factorial proof](WZ.md) of row 2 with t=0. Write N for
the old n and x=N+1+k. At fixed x the first part of the pair is

    F(N,x) = 1/x³ ∏ from j=1 to N of 1/(1−x²/j²).

To see this, pair the factors x−j and x+j around the center x.
Moving the center by one changes a difference by another difference.
In detail, if F₀ and G₀ are the old functions, write k=x−N−1.
Then F(N+1,x)−F(N,x) equals the forward difference in x of
G₀(N,k)−F₀(N+1,k−1). This identity holds over rational functions.

Remove R=1/x². The consecutive ratio A in x of the remaining
product is (x−N)/(x+N+1). Its offsets cancel at N=0 and its limit
is −1. The [rate law](ORIGIN_RATE.md) predicts absolute value one.
The N ratio V=1/(1−x²/(N+1)²) has zero first derivative at x=0.
Its second logarithmic derivative there is 2/(N+1)². This has
a nonzero sum of double pole coefficients at integer positions.
Thus the second derivative cannot be a rational difference.
The original F has a cubic pole, but R has only a double pole.
The extra factor 1/x is already in the product at N=0.

## A restricted class with an exact exclusion

Consider a rational function V with factors (1+jx) to arbitrary
integer powers for nonzero integers j. Cancel common factors.
Require V=1+O(x³) at zero, and numerator degree at most denominator
degree. The latter holds if the products

    x^(−3) ∏ from i=1 to N of V(x/i)

must tend to zero at large x for every N. Ask whether
(V(x)−1)/x³ can equal H(x+1)−s H(x) for a rational H and s=±1.
Only V=1 works. The first step alone gives a contradiction for
every other product in this class. The row 2 control has an x²
term in V. The exclusion does not apply to it.

### Reduce the possible poles

In each class of poles modulo one, the sum of coefficients of
each negative power must vanish after weighting by s to the
integer shift. This follows by translating H. At zero the
difference is regular. All other poles are at −1/j. A pole with
|j|>2 has no partner. The remaining pairs ±1 and ±1/2 must have
equal orders within each pair. Thus write

    V = ∏(1+jx) / [(1−x²)^a (1−4x²)^b].

The numerator list allows repetitions. Its length is at most 2a+2b.
The first two logarithmic derivatives at zero give Σj=0 and
Σj²=2a+8b.

At poles ±h of order d remove the singular factor from V/x³.
The two regular parts must agree up to a common sign through
degree d−1. Their logarithmic derivatives therefore agree through
degree d−2. For positive odd l<d define

    U_l(t) = (t/(t−1))^l + (t/(t+1))^l.

Comparing logarithmic derivatives of order l at ±h gives

    Σ U_l(jh) = 6 + 2d/2^l + 2e U_l(h/g),

where ±g is the other pair of order e. Here the term 6 comes
from x^(−3), and 2d/2^l from the opposite pole. Each numerator
contributes once. This equality is independent of the sign s.

### Bound the orders without a search cap

If b>0 and a≥2, every numerator has |j|≥3. With h=1 and l=1,
the left side is at most Σj²/4=a/2+2b. The right side is
6+a+8b/3, which is larger. Thus a≤1 when b>0.

If b=0 and a≥4, subtract the l=1 equation from the l=3 equation.
For |t|>1 the difference U₃(t)−U₁(t) is positive. This follows
by expanding (1±1/t)^(−l) and keeping even powers. The right side
is negative. Thus a≤3 when b=0.

If b≥6 use h=1/2. Combine orders 5,3,1 with coefficients
1,−10/9,1/9. The combination vanishes for |t|=1/2 since the
two bases are −1 and 1/3. For |t|>1 it is positive. In the
even power expansion the constant cancels and each coefficient
at degree n≥2 is twice

    binom(n+4,4) − (10/9) binom(n+2,2) + 1/9 > 0.

The ratio of the two binomials is (n+4)(n+3)/12. The other
pole pair contributes zero. The right side reduces to
2b times y(y²−1)(y²−1/9) at y=1/2, which is negative.
Thus b≤5. No numerator with |jh|=1 remains after cancellation.

### Exact finite check

The largest remaining square sum is 42. Hence |j|≤6. The
[search](origin_poles.py) chooses multiplicities of each absolute
value and splits them by sign. The [Rust check](../../crates/verify/examples/origin_poles.rs)
enumerates ordered lists by adding one signed factor at a time.
It evaluates the first Taylor coefficients by the product rule.
It also replays the parent proof of row 2.

Of [58 lists](origin_poles.json), 42 exceed the degree bound,
12 fail equality of the absolute leading coefficients, and four
fail the next coefficient. All five changed batches failed.
This proves the finite part with no arbitrary bound on the input
factors. The reduction above is a written proof. The result leaves
open products with rational slopes, additional rational weights,
and shifts that preserve only the first derivative. Priority is open.

    cargo build --offline --release -p verify --example origin_poles --example v8_replay
    python3 -I tools/v9/origin_poles.py
