# Study 290. Can polynomial weights repair the last factor?

Use the [centered product](CENTERED.md#the-last-numerator-factor)
with a=2, b=0 and one numerator factor j≥2. Thus

    V(x) = (1−j²x²)/(1−x²)²
    T(N,x) = x^(−1) ∏ from i=1 to N of V(x/i).

Replace F by T times [1/x²+p(N,x)]. Let p be any even polynomial
in x with rational functions of N as coefficients. Keep s=1 and
require H/T rational in both variables. The result below excludes
all these weights for each integer j from 2 through 16. It uses
no input degree cap on p. It does require the coefficient of 1/x²
to remain one.

## Reduce the degree in x

Write m=floor(j/2). We may subtract any forward x difference of
T times a rational function from F. Its N difference is still an
x difference. In particular use T times

    (jx−N−j)ⱼ (x+N)² (2x−1)^D.

Divide its x difference by T. The result is a polynomial with
leading coefficient 2^D j^j (D+j+1−2N) at degree D+j+1.
For D+j odd it is even by reflection. This eliminates every
even degree above 2m over the rational function field. The
operation is for the necessary identity only. It can change the
values at special N and the sum on a boundary.

Put n=N+1. Use the same substitution for H as in the unweighted
case. Write pₙ(x)=p(n,x). We obtain

    (jx+n)ⱼ (x−n)² Q(x+1) − (jx−n−j+1)ⱼ (x+n)² Q(x)
       = (2−j²)n² − x²
         + n²(n²−j²x²)pₙ(x) − (n²−x²)² pₙ₋₁(x).               (1)

The pole argument for the unweighted case still makes Q a polynomial
in x. Degree comparison gives degree at most 2m+3−j. Under x→−x
the operator interchanges its two coefficients up to sign. Thus take
Q in the two powers of 2x−1 of parity opposite to j in that range.
The operator has no polynomial kernel by its leading coefficient.

## Bound the poles in n

Let r=2m+3−j. Given pₙ₋₁, the coefficient of x^(2m+4) fixes
the degree r coefficient of Q. Its divisor is a nonzero constant
times m+1−n. Set x=n/j. The factor multiplying pₙ vanishes,
as does the second term on the left. The other coefficient is
(2n)ⱼ times n²(1/j−1)². This gives Q(1+n/j). To recover the
coefficient at degree r−2 divide also by (1+2n/j)^(r−2).
Now solve for pₙ by polynomial division. The only additional
possible pole is at n=0 from the leading divisor −j²n².

Consequently the first pole in a class modulo integers must be
m+1, zero or −i/2 with 1≤i≤2m. At each negative position the
forward step adds at most one to the pole order. All factors
there are simple and distinct.

In reverse, set x=n in (1) and differentiate once in x there.
Both the first term on the left and the pₙ₋₁ term have double
zeros in their factors. The divisor for Q(n) is 4n² times
((j−1)n−j+1)ⱼ. Its derivative equation gives Q′(n) with at most
two powers of this divisor. The two powers of 2x−1 in Q have
an invertible value and derivative matrix except at n=1/2.
Division by the monic (n²−x²)² now recovers pₙ₋₁.
The possible reverse singularities are all in [0,1]. Thus the
last pole of p is at most zero. At n=1 the divisor has a simple
zero and the evaluation matrix is invertible. The pole at zero
has order at most two. A common denominator is therefore

    U(n) = n² ∏ from t=1 to m of [(n+t)(2n+2t−1)]^(m+1−t).

This argument uses the first and last pole on each integer orbit.
It excludes nonreal poles too.

## Bound growth at infinity

Suppose the leading power of n in pₙ(nt) is d>−2 with nonzero
polynomial coefficient f(t). The power is integral. The same
leading coefficient occurs in pₙ₋₁(nt). Write

    B(t) = (jt+1)^j (t−1)² − (jt−1)^j (t+1)².

The leading power in Q(nt) must be d+2−j. Indeed a coefficient
g(t) at any leading power gives B(t)g(t) after scaling the left
side, and B is nonzero. Equation (1) gives

    B(t) g(t) = t² (2−j²−t²) f(t).

The degree of B is j+1. It has no common root with 2−j²−t².
For t=iy with y=√(j²−2), a common root would give equality of
j atan(1/(jy)) and 2 atan(1/y) modulo π. The former is less
than 1/y and the latter is strictly between 1/y and π. The
conjugate root is excluded too.

For odd j, B(0)≠0. This would require degree at least j+1 in f,
which exceeds 2m. For even j, B has a simple zero at zero with
derivative 2(j²−2). Hence f is proportional to B(t)/t and
g′(0)=−f(0)/2. Now evaluate (1) at x=0. The left side is
n²(n)ⱼ [Q(1)−Q(0)]. Its coefficient at n^(d+3) is g′(0).
On the right the same coefficient is d f(0) from the consecutive
difference. This requires d=−1/2, impossible. Thus d≤−2.

## Finite rank test

Write D=degree U=m(m+1)+2. The coefficient of x^(2i) in p has
numerator degree at most D−2i−2 over U. At each n from m+4
through m+4+D+8 eliminate the two local coefficients of Q.
All divisors in the forward calculation are nonzero there.
Keep the column for the fixed term of (1). Full column rank
then contradicts the required nonzero coefficient on this column.
A full rank minor modulo a prime is nonzero over the rationals.

The [search](centered_weight.py) evaluates at x=0 through m+2
modulo 1,000,003. The [Rust checker](../../crates/verify/examples/centered_weight.rs)
multiplies polynomials and compares their even coefficients modulo
1,000,033. It clears both U factors before elimination. All 15
[matrices](centered_weight.json) had full column rank, from 5
columns for j=2 to 586 for j=16. All 15 changed widths failed.
The pole and degree reductions are written proofs. For j>16 the
same reduction gives a finite test but no result is recorded here.

    cargo build --offline --release -p verify --example centered_weight
    python3 -I tools/v9/centered_weight.py

## Study 291. Compare with existing methods

This argument uses several established techniques.

- [Chen, Huang, Kauers and Li, section 4](https://arxiv.org/pdf/1501.04668#page=3)
  reduce polynomial multiples of a hypergeometric term by subtracting
  differences. Our leading coefficient calculation applies this idea
  to the centered product.
- [Van Hoeij, Barkatou and Middeke](https://arxiv.org/pdf/2007.02926#page=1)
  give denominator bounds for first order recurrence systems.
  Our two evaluations at n/j and n bound the poles for (1).
- [Mohammed, 2005](https://dmtcs.episciences.org/articles/342/download#page=1)
  allows coefficients that satisfy polynomial recurrences.
  [Hessami Pilehrood and Hessami Pilehrood](https://arxiv.org/pdf/0801.3310#page=4)
  give coupled equations for such coefficients in a zeta problem.
  A sequence defined by a recurrence can lie outside the rational
  functions of n tested here.

Search terms included rational solutions of first order difference
systems, universal denominators, hypergeometric polynomial reduction,
Markov–WZ products for ζ(3) and classification of WZ pairs. This
search located earlier methods and both parent constructions. It did
not settle priority for the restrictions on the centered products.
The rank calculation was repeated after rebuilding the Rust example.
The same 15 ranks passed. The general reduction has a written proof.
