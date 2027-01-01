# Two-index cancellation for inverse binomial sums

A Wilf–Zeilberger pair consists of functions F and G that satisfy

```text
F(n+1,k) − F(n,k) = G(n,k+1) − G(n,k).
```

The [search](../../crates/discover/src/generalize/wz.rs) tries signs,
a product scale and coefficients of a polynomial P. It solves rational
linear equations at eight points. The [verifier](../../crates/verify/src/wz.rs)
clears the denominators independently. The residual is a polynomial in
m, k and t of degrees at most 5, 5 and 2 respectively. At each of six
values of m, six values of k and three values of t it checks exact
equality. Repeated univariate interpolation proves the polynomial
identity everywhere. A second check combines the boundary coefficients
and compares them with the [source row](../../crates/verify/examples/v8_replay/source.rs).

## Templates and prior work

The starting templates come from the proofs of Koecher's, Leshchiner's
and Bailey–Borwein–Bradley's identities in the
[2008 paper by Kh. and T. Hessami Pilehrood, pages 3–5](https://www2.math.ethz.ch/EMIS/journals/EJC/Volume_15/PDF/v15i1r35.pdf#page=3).
The engine recovers their polynomial factors. This experiment tests
reproduction and reuse. The following conventions use t in place of
the squared parameter in that paper.

Let n,k ≥ 0, m = n+1, u = 2m+k, v = m+k and L(v) = v²−t.
The product over an empty set equals one.

For the factorial template let e,d each be 1 or −1 and j be 0 or 1.
Define

```text
H = eⁿ dᵏ k! product(i²−t, i=1..n) / ((u−1)! L(v))
F = H vʲ
G = H P(m,k,t) / (2 m^(1−j) u)
P = A m² + B mk + C k² + E t.
```

For the product template use an integer scale s from 1 to 8.

```text
F = (n!)² product(i²−s t, i=1..n)
    / ((2n)! product(i²−t, i=k+1..k+n+1))
G = F P(m,k) / (2(2m−1))
P = A m + B k.
```

## Why the boundary identity holds

Sum the pair equation over k first. For fixed n, G(n,k) tends to
zero as k grows. The factorial template gives at least quadratic
decay in k. The product template gives at least linear decay.
The same bounds hold for the coefficient of t. Summing next over n
therefore gives

```text
sum over k ≥ 0 of F(0,k) = sum over n ≥ 0 of G(n,0).
```

Here are estimates for the missing boundary. Write Cₙ = binom(2n,n).
At t = 0 the factorial ratio k!/(2n+k+1)! is at most
1 / ((2n)! (k+1)). Also v ≥ k+1. Thus |F| is at most
1 / (Cₙ (k+1)^(3−j)). For the product template each ratio
i²/(k+i)² is at most one. This gives 1 / (Cₙ (k+1)²).
For |t| ≤ 1/16 each bound increases by at most a constant independent
of n and k. Indeed, products of 1+8|t|/i² and reciprocals of 1−|t|/i²
are bounded since the reciprocal squares sum converges.
The remaining boundary thus tends to zero because Cₙ grows at least
as fast as 2ⁿ. At k = 0 the G terms decay geometrically up to polynomial
factors. Uniform convergence permits extraction of each coefficient
near zero. These analytic estimates are justified here in writing.

## Coefficients and signs

Use the sign eᵐ in the catalog. At order r the two columns stand for
the following sums over m ≥ 1.

```text
eᵐ / (Cₘ mʳ)
eᵐ H₂(m) / (Cₘ m^(r−2)).
```

At the factorial boundary the term G(m−1,0) is

```text
eᵐ / (Cₘ m^(3−j)) times
(e/2) (A+E t/m²) / (1−t/m²) times
product(1−t/i², i=1..m−1).
```

The constant coefficient gives the first column with multiplier
eA/2. The linear coefficient gives the two columns at order 5−j
with multipliers e(2A+E)/2 and −eA/2. The other boundary sums to
ζ(r) when d = 1. When d = −1 the odd and even terms give
(1−2^(1−r)) ζ(r).

For the product boundary use e = 1 and replace the expression after
the first factor by A/(1−t/m²) times the product of
(1−s t/i²)/(1−t/i²) up to m−1. The base order is 2. The first derivative
has coefficients sA and (1−s)A at order 4. The other boundary gives ζ(r).

For even orders the conversion factors are ζ(2) = π²/6 and
ζ(4) = π⁴/90. To see the latter, integrate the identity
sum (1−cos(2kx))/k² = πx−x² twice from zero to π/2. The left side
becomes ζ(2)π²/8 − 15ζ(4)/32. The right side is π⁴/64.
The identity follows from the same bounded argument integral as in
the [parity proof](HARMONIC.md#parity-and-harmonic-sums).

## Results

The factorial search found P = 5m²+4mk+k²−t for the odd orders.
One pair proves both rows 2 and 60. The other factorial pair has
P = 3m²+4mk+k²+t. It gives another proof for row 10. The product
search found scale 4 and P = 3m+2k. Combining the two even-order
derivatives with coefficients (4,−1) gives row 45. The pair of
coefficients (−14/3,13/9) gives row 52. The five proofs add four
rows. They do not give five independent families.

## Harmonic corrections

Use the factorial pair from row 2 at t = 0 with e = −1, d = 1
and j = 0 in the earlier notation. Write P = A m²+B mk+C k²,
R = P/(2mu), F = H and G = F R. Here H denotes the factorial
kernel. Write Hₙ for the harmonic number and H₀ = 0.

The [search](../../crates/discover/src/generalize/harmonic/tangent.rs)
fits eight rational coefficients. The corrected pair is F L and
F(R L+Q), with

    L = a Hₙ + b Hₖ + c Hᵤ₋₁ + d/v,
    Q = (e m + f k)/(2mu) + R(g/m + h/u).

Let N = F(n+1,k)/F(n,k) and K = F(n,k+1)/F(n,k). A plus sign
as a subscript denotes a shift of k by one. Subtract the parent
identity times L. The remaining equation is

    N [a/m + c/u + c/(u+1) − d/(v(v+1))] + Q
       = K R₊ [b/(k+1) + c/u − d/(v(v+1))] + K Q₊,
    N = −m²v²/[u(u+1)(v+1)²],    K = (k+1)v²/[u(v+1)²].

The search solves this homogeneous system at eight points. The
[checker](../../crates/verify/src/harmonic/tangent.rs) first verifies
the parent polynomial. It clears the new equation with the factor
2m²u²(u+1)²(v+1)³. Each term has total degree at most eight.
An exact nine by nine grid proves equality for all m and k.
The first implementation lost a factor u+1 when clearing the right
side. The checker rejected both directions until this was fixed.

For fixed n the corrected second member is O(log(k+2)/(k+1)²).
The corrected first member is bounded by a constant times
[1+log(n+2)+log(k+2)]/[binom(2n,n)(k+1)³] by the earlier estimate.
Hence the remote boundaries vanish. At k = 0 the series converges
absolutely by exponential decay. At n = 0 the first member sums to

    [(b+c)/4 + c + d] ζ(4).

Indeed Σ Hₖ/(k+1)³ = ζ(4)/4. To prove this, sum the identity

    1/(i²j²) = (1/i²+1/j²)/(i+j)² + 2(1/i+1/j)/(i+j)³

over i,j ≥ 1. The first part equals the off-diagonal portion of
ζ(2)². The second part is four times the desired sum. This leaves
the diagonal ζ(4). All terms are nonnegative.

At k = 0 the second member has common factor
(−1)ᵐ/[binom(2m,m)m³]. With p = −A/2 the remaining weights for
1/m, Hₘ and H₂ₘ are p(−a−c/2+d+g+h/2)−e/2, pa and pc.
Use ζ(4) = π⁴/90 as above.

[Reverse recovery](harmonic_lift.json) received the factorial pair
alone. It gave two directions. The table uses the catalog sign.

| Direction | 1/m | Hₘ | H₂ₘ | Multiple of π⁴ |
|---|---:|---:|---:|---:|
| U | −3/2 | 5 | 0 | −1/60 |
| V | −3 | 0 | −5/2 | 1/30 |

Row 44 is (4U−2V)/5. Row 56 is −2V. Both replay separately.
The [2020 paper by Wenchang Chu](https://cdm.ucalgary.ca/article/download/62721/54574/#page=2)
uses the opposite alternating sign. With the sign changed, its
equations (1.1) and (1.2) give 2U and row 44 respectively.
Five times (1.2) minus twice (1.1) gives row 56 after the same
sign change. [Xu and Zhao](https://arxiv.org/pdf/2203.04184#page=1)
give another proof of the two source identities in 2022.
These precedents establish both values. Proof priority remains open.

## Cubic corrections and row 144

The positive factorial pair from row 10 uses t = 0 and j = 1.
Put m = n+1, u = 2m+k and v = m+k for n,k ≥ 0. Start with

    F = (−1)ᵏ k! (n!)² / [(u−1)! v],    R = (u+m)/(2u).

The [search](../../crates/discover/src/generalize/harmonic/cubic.rs)
constructs a pair F Y and F(R Y + Q). The two functions Y and Q
are sums of terms of the following form.

    product of Hₚ(i) times v^(−d) (v/u)^b.

Here Hₚ(i) is the sum of 1/jᵖ for 1 ≤ j ≤ i. Choose each index i
from n, k, u−1 and v−1. Set d = 3 minus the sum of the orders p.
In Y take b = 0 and d ≥ 0. In Q take b = 1 or 2 and d ≥ 1.
This gives 59 terms for Y and 38 for Q. Products include repeated
factors. The atom code 3i+p−1 uses the zero-based position i in
the list of four indices.

Fit the difference at 13 by 13 points and both boundaries at 18
points each. Solve the linear system modulo 1,000,003. Try rational
coefficients with numerator magnitude and denominator at most 700.
The sampled equations only guide search.

### Exact check of the pair

The [checker](../../crates/verify/src/harmonic/cubic.rs) divides the
difference by F and uses the two ratios

    N = m² v / [u(u+1)(v+1)],   K = −(k+1)v / [u(v+1)].

It expands the identity

    N Y(n+1,k) − Y(n,k) = K (R Y + Q)(n,k+1) − (R Y + Q)(n,k).

Each increment of a harmonic sum adds the reciprocal power of the
new index. For example, the change to Hₚ(u−1) under the n shift is
1/uᵖ + 1/(u+1)ᵖ. Treat the original harmonic sums as formal variables.
Clear powers of m, k+1, u, u+1, v and v+1. Expand the remaining
linear factors in m and k. Every integer coefficient must vanish.
The checker limits products to 24 linear factors and certificates
to 128 terms. The integer bounds are in the source.

At n = 0 the first member is (−1)ᵏ Y(0,k)/(k+1)². At k = 0 the
second member is 2(R Y + Q)(n,0)/[binom(2m,m)m²]. On each axis
replace shifted harmonic sums by the unshifted sums plus the exact
increments. For example, at k = 0 replace Hₚ(u−1) by Hₚ(2m)−1/(2m)ᵖ.
Each term has total weight three. Thus the harmonic monomial fixes
the remaining inverse power of the index. The checker compares all
coefficients on both axes.

The factorial estimate above bounds |F| by 1/[binom(2n,n)(k+1)²].
The correction factors grow at most as a constant times
(1+log(n+2)+log(k+2))³. The sum of this bound over k tends to
zero as n grows. The second member tends to zero as k grows for
fixed n. These estimates justify summing the difference identity.

### Evaluate the alternating boundary

Let Eⱼ(k) sum products of j distinct numbers from 1, 1/2, …, 1/k.
Set E₀(k) = 1. For w ≥ 2 and 0 ≤ j ≤ w−2 put

    Aⱼ = Σ_{k≥0} (−1)ᵏ Eⱼ(k)/(k+1)^(w−j).

Then A₀ = (1−2^(1−w)) ζ(w) by separating even terms. A second
relation comes from splitting an integral at 1/2.

    ζ(w) = Σ_{j=0}^{w−2} (−1)ʲ Aⱼ + (−1)^(w−2) A_{w−2}.

Use letters 0 and 1 for dt/t and dt/(1−t). The first letter is
the outer integral. The word of w−1 zeros followed by one represents
ζ(w) on [0,1]. This follows by expanding 1/(1−t). Split the ordered
integration region at 1/2. Reverse and complement the prefix above
1/2 by t ↦ 1−t. Interleave the prefix and suffix in every way that
preserves their internal orders. This counts the integration regions
in the product of the two integrals.

For Aⱼ the word has w−j−1 zeros and j+1 letters dt/(1+t) on [0,1],
with sign (−1)ʲ. This follows by expanding the geometric series
successively, or by differentiating the nested sums inside the disk.
The outer exponent is at least two, so absolute convergence gives
the endpoint. Substitution t = x/(1−x) changes the zeros to 0+1
and the other letters to 1 on [0,1/2].

A word ending in r ones occurs r times in the split with nonempty
suffix. Each choice of its final suffix letter gives one interleaving.
The empty suffix gives one extra word, a zero followed by w−1 ones.
On the right the first sum counts min(r,w−1) copies. The last term
adds one copy when r ≥ w−1. This proves the relation, including
the word of all ones. The [word checker](../../crates/verify/src/harmonic/path.rs)
enumerates both sides for each tested weight from 2 to 16.

### Result and controls

For w = 5 the second relation is A₀ − A₁ + A₂ − 2A₃ = ζ(5).
The checker expands Eⱼ by Newton's identities. The saved certificate
has 76 terms with common denominator 324. Its first boundary is
(37/27) A₀ + A₁ − A₂ + 2A₃ = (11/9) ζ(5). The other boundary is

    Σ_{m≥1} [2/m − H(m) + H(2m)] / [binom(2m,m)m⁴].

[Reverse search](harmonic_cubic.json) received only the switch for
the second relation. With the switch off it found no replayed result.
With it on it recovered weights (18,−9,9)/11 for a unit target.
The comparison with the catalog followed replay. This is a test of
recovery within a selected family. The search used the cubic degree,
the positive pair and the zeta target type. The control gives no
impossibility result for other methods.

[Sun, equation (3.15)](https://arxiv.org/pdf/1010.4298#page=21)
states this exact value as a conjecture. [Chu, 2021, Proposition 3.2,
equation (20)](https://www.academia.edu/97851604/Further_Ap%C3%A9ry_Like_Series_for_Riemann_Zeta_Function)
gives a proof with both sides doubled. The formula has a precedent.
No claim is made about the priority of the proof method.
