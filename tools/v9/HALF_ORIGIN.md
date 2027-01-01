# Study 283. Start a sum at a second zero

Row 68 gives a series for 2√3/π. The same cancellation gives a
series for π/(6√3) after a change of the starting point. This is
row 87. Both statements use the same polynomial identity.

## Find the starting point

Use the [quarter product and notation](INVERSE_PI.md#products).
The boundary term is S(n,k)=n(d+en+fk)/(2k+1). A second zero
independent of k requires f=0 and e≠0. The [generator](../../crates/discover/src/generalize/inverse_pi/origin.rs)
reads a checked parent and computes h=−d/e. For row 68 this gives
h=1/2. The limit below applies to this product and this h only.

Write n=m+1/2. Define a new product for integers m,k≥0.

    U(0,k) = (7/6)ₖ (5/6)ₖ / (3/2)ₖ²
    U(m,k) = U(0,k) (1/9)^m (1)ₘ (3/4+3k/2)ₘ (5/4+3k/2)ₘ
             / [(3/2+k)ₘ² (3/2)ₘ]

The m ratio is the parent n ratio at n=m+1/2. For the k ratio,
combine the two quarter factors into a product of length 2m and
spacing 1/2. A step in k shifts that product by three places.
After cancellation the k ratio is

    (4n+6k+1)(4n+6k+3)(4n+6k+5) / [108(2k+1)(n+k+1)²].

This is the other parent ratio. All denominators are positive.
The parent proves a polynomial identity after clearing denominators.
It therefore holds on this grid too. The lower boundary is zero.
The m ratio is at most 1/4 since both quarter factors are at most
3(m+k+3/2)/2 and m+1≤m+3/2. This bound makes the upper boundary
zero in the limit. Summing the differences shows that

    sum over m≥0 of U(m,k) [a+b(m+1/2)+ck]

has the same value for every k.

## Evaluate the limit

Let Aₖ=binom(2k,k)/4^k. Then U(0,k) equals the product of
1−1/(36j²) for 1≤j≤k divided by [(2k+1)Aₖ]². Euler's sine
product gives 3/π for the numerator in the limit. The Wallis
limit k Aₖ² → 1/π gives k U(0,k) → 3/4.

For fixed m the ratio U(m,k)/U(0,k) tends to (1)ₘ/(3/2)ₘ times
4^(−m). The weighted terms are bounded by a constant times
(1+m)4^(−m) since (1+k)U(0,k) is bounded. We can take the limit
inside the sum. Integration by parts gives the integral of
(1−t²)^m from 0 to 1 as (1)ₘ/(3/2)ₘ. Summing the geometric
series under the integral gives

    4 ∫ from 0 to 1 of dt/(3+t²) = 2π/(3√3).

Multiply by 3c/4 to obtain cπ/(2√3) at k=0.

## Match the source

For j≥1 put B(j)=binom(4j,2j)/[9^j binom(2j,j)² j(4j−1)].
The first term is 1/18. The ratio B(j+1)/B(j) is

    j(j+1/4)(j−1/4) / [9(j+1/2)³].

This gives B(m+1)=U(m,0)/18. The catalog weight u+v/(4j−1)
therefore gives the polynomial 4um+3u+v multiplying B(m+1).
For a target Mπ/√3 the two coefficient checks are

    4uc = 36Mb
    (3u+v)c = 36M(a+b/2).

The generator first sets M=1. It recovers u=12 and v=−6 from
a=1, b=8 and c=6. Scaling by 1/6 gives the recorded weights 2
and −1. The catalog compares the generated result with the public
row only after generation.

The [Rust checker](../../crates/verify/src/inverse_pi/origin.rs)
replays the parent identity and checks the product type, second
zero, shift and coefficients. The source reader checks the original
row. Bundle replay also requires the same parent record. The
convergence argument and evaluation of the integral are written
proofs. The checker uses this analytic rule. This public example
gives no independent test of transfer or priority.

## Study 284. Check related series

[Guillera, equation 36](https://arxiv.org/pdf/0904.0406#page=10)
has the parent weights 8n+6k+1, the quarter factors and the rate 1/9.
Its summation starts at zero. Changing k alone leaves the factor
(1/2)ₙ/n! fixed. The translation here changes that factor too.
The proof therefore builds on a published construction.

The search used 8m+5, 3/4, 5/4, 3/2 and 1/9, with both k and n
as index names. We checked text matches in [Ramanujan series with
a shift](https://arxiv.org/pdf/1802.02023), [Ramanujan series
upside-down](https://arxiv.org/pdf/1206.3981) and two studies of
[bilateral sums](https://arxiv.org/pdf/1610.04839) and
[bilateral congruences](https://arxiv.org/pdf/1908.05123).
The search did not identify an exact match for the translated sum.
PDF text can lose fractions. This check also misses formulas given
only through a transformation. Priority remains open.
