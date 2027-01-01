# Binomial sums with odd denominators

The [search](../../crates/discover/src/generalize/binomial_log.rs) constructs
two antiderivatives by integration by parts. The [checker](../../crates/verify/src/binomial_log.rs)
tests their derivatives by exact polynomial identities. This method uses
one substitution for a range of binomial coefficients.

## Domain and sum

Let h be a positive integer and j = 2h+1. Choose 0 < r < 1/√j.
Set x = r(1−r²)^h and z = x². Write Cₙ = binom(jn,n).
The goal is to sum the following series for rational weights w, m and p.

    Σ from n=1 to infinity of Cₙ zⁿ [w + m/(2n−1) + p/(2n+1)]

The implementation allows 1 ≤ h ≤ 12 and rational r. It gets r from
the logarithm argument (1+r)/(1−r). It checks the branch and z exactly.

## Generating function

Let t solve t = z(1−t)^(1−j) near zero. Put U = 1/(1−t).
Lagrange inversion gives the coefficient of zⁿ in U for n ≥ 1 as

    [t^(n−1)] (1−t)^((1−j)n−2) / n = Cₙ / ((j−1)n+1).

The constant term is one. Thus D = U + (j−1)z U' sums Cₙ zⁿ from
n=0. Differentiation gives D = 1/(1−jt). The ratio test gives radius
(j−1)^(j−1)/j^j. The map t ↦ t(1−t)^(j−1) increases from zero to
this radius on [0,1/j]. Hence t=r² is the correct branch throughout
the domain. Power series integration is valid inside the radius.

## Two checked primitives

Write I and J for the following functions of r, with u = 1−r².

    I = −1/r + Σ from i=1 to h of aᵢ r/uⁱ + c atanh(r)
    J = Σ from i=1 to h of bᵢ r^(2i−1)

The verifier checks I' = 1/(r² u^(h+1)) and J' = u^(h−1).
After clearing denominators the degrees in t are at most h+1 and h−1.
The verifier evaluates at h+2 distinct negative integers where all
denominators are nonzero. This proves the identities for every valid r.

Since dx/dr = u^(h−1)(1−jt), the two derivatives with respect to x
are D/x² and D. Near zero, I = −1/x + O(x) and J vanishes. These
facts fix the integration constants, including the pole in I.
Integrating each series term and removing n=0 gives the exact answer

    w(D−1) + m(xI+1) + p(J/x−1).

The verifier compares the rational part and the coefficient of
log((1+r)/(1−r)) separately, using atanh(r) = log((1+r)/(1−r))/2.

## Catalog application

For h=1, r=1/3 gives x=8/27, z=64/729 and D=3/2.
The coefficients are a₁=1/2, c=3/2 and b₁=1. Thus the three component
sums are 1/2, 1/6 + (2/9) log(2), and 1/8. The catalog factor B/A
equals binom(3n,n) (4/27)^n. Multiplication by (16/27)^n gives Cₙ zⁿ.

| Row | Weights (w,m,p) | Sum |
|---|---|---|
| 96 | (1,−3,0) | −2 log(2)/3 |
| 114 | (0,3,−4) | 2 log(2)/3 |

Both rows use one argument and one calculation. They give no separate
credit for independent families. Priority has not been checked.

## Reverse search

The generator receives the checked primitives and r. It computes the
rational parts A, B and C of the three component sums. The condition
for a pure logarithm is wA + mB + pC = 0. The two solutions (B,−A,0)
and (0,C,−B) remove one weight at a time. The generator clears common
denominators and divides out the greatest common divisor. It makes the
first nonzero weight positive.

At h=12 and r=1/26 the second solution has a 261-bit numerator in the
logarithm coefficient. The checker allows 256 bits. Dividing both sides
by 26 times 675 moves factors into the denominators. The test checks
that the original remains rejected and the scaled equation passes.

The direct test bounds binom(jn,n) by (j^j/(j−1)^(j−1))^n. This follows
from the single term with n successes in the binomial expansion of
(1/j + (j−1)/j)^(jn). After multiplication by zⁿ the bound is geometric.
The test divides by the logarithm coefficient and sums until the omitted
tail is at most 10^−28. It compares the interval with 40 terms of the
atanh series and its geometric tail. This is an extra arithmetic test.
Only the Rust checker accepts proofs.

```sh
cargo build --release --offline -p discover --bin reverse_log -p verify --example v8_replay
python tools/v9/reverse_log.py
```

[All 72 equations](reverse_log.json) passed replay and the direct test.
The direct sums needed 27 to 129 terms. For each h from 1 to 12 the
generator used r=1/k with k equal to 2h+1, 2h+2 and 2h+3. The first
point reproduced both catalog goals exactly. All points share the
same construction. They give no additional independent formula credit.
