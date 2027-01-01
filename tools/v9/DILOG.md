# Inverse binomial sums and the dilogarithm

The [search](../../crates/discover/src/generalize/dilog.rs) uses the scale
alone to find a ratio of weights and a multiple of π². The [verifier](../../crates/verify/src/dilog.rs)
checks the argument identities and every coefficient. This document gives
the analytic reductions used by the checker. Integration and convergence
are justified here. The Rust code does not formalize calculus.

## Reduce the sums

Let 0 < s < 2. Put L = asinh(s/2) and x = exp(−L). Then 0 < x < 1
and x² + sx = 1. Write Bₙ = binom(2n,n). Define two sums from n=1.

    S = Σ (−s²)ⁿ / (Bₙ n²)
    T = Σ (−s²)ⁿ / (Bₙ n(2n−1))

Define K(y) as the integral from 0 to 1 of 1/(1+y²u(1−u)) in u.
Substitution of 2u−1 gives K(y) = 4 asinh(y/2)/(y√(4+y²)) for y>0.
At zero K is one. The geometric series converges uniformly for
0 ≤ y ≤ s since s²/4 < 1.

The integral of (u(1−u))^(n−1) is 2/(nBₙ) by integration by parts.
Thus S'(s) = −s K(s). Since L' = 1/√(4+s²) and S(0)=0, S = −2L².

Also Bₙ = 2(2n−1)Bₙ₋₁/n. Shift the index by one. The integral of
(u(1−u))^m is 1/((2m+1)Bₘ). One more integration supplies the
second factor 1/(2m+1). Hence T = −s/2 times the integral of K(y)
from 0 to s. Substitute y = 2 sinh(t) to get

    T = −s ∫ from 0 to L of t/sinh(t) dt.

Expand 1/sinh(t) as twice the sum of exp(−nt) over positive odd n.
Monotone convergence applies to the positive terms. Let D(y) = Σ yⁿ/n²
denote the dilogarithm. Use the [odd reciprocal square sum](HARMONIC.md#parity-and-harmonic-sums)
and integrate the exponential terms. This gives

    T/s = −π²/4 + D(x) − D(−x) + L log((1+x)/(1−x)).

## Check the cancellation

When x^c (1+x) = 1−x the final logarithm equals cL. The checker
reduces powers modulo x²+sx−1. It accepts a relation only when both
rational coefficients agree. This test is sufficient even if the
quadratic factors over the rationals.

For positive integers i,j with x^i+x^j=1, the checker permits

    D(x^i) + D(x^j) = π²/6 − ij L²
    D(x^i) + D(−x^(i−j)) = −j² L²/2    for i>j.

These follow by differentiating the reflection and Landen identities
for D(y) + D(1−y) and D(y) + D(−y/(1−y)). Use D'(y)=−log(1−y)/y
and the limits at y=0. The second identity only needs 0 < y < 1/2.
Separating even powers gives D(y)+D(−y)=D(y²)/2. The search uses
linear elimination. Replay accumulates signed coefficients separately
for every argument, for L² and for π². All must vanish.

## Row 133

For s=1 the search found c=3 and x²+x=1. Subtracting the Landen
equation from the reflection equation at i=2, j=1 gives

    D(x) − D(−x) = π²/6 − 3L²/2.
    T = −π²/12 + 3L²/2.
    3S + 4T = −π²/3.

The search fixed the coefficient of T at one. It recovered 3/4 for
the coefficient of S and −1/12 for the result in units of π².
Multiplying by four gives the catalog formula. The [proof](proofs.json)
stores the rule multipliers −4 and 4. One successful scale does not
establish transfer to other scales. Priority has not been checked.

## Why this method stops at one rational scale

The [transfer test](../../crates/discover/src/generalize/dilog.rs) tried all
359 reduced fractions between 0 and 2 with denominator at most 24.
Only 1 passed. The following argument covers every rational scale.

The logarithm step requires x^(c+1)+x^c+x−1=0 for some positive
integer c. This is a monic integer polynomial with constant term −1.
Thus x and its reciprocal are algebraic integers. Their difference
1/x−x = s is an algebraic integer too. A rational algebraic integer
is an integer. Since 0 < s < 2, s must be 1.

Even a positive rational exponent c=p/q would force the same result.
Clearing powers gives x^p(1+x)^q−(1−x)^q=0, again monic with constant
term −1. A different scale needs a method that keeps more logarithms
or uses different relations. This is a limit on the method only.
