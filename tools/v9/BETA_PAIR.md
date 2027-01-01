# Two beta factors

[Pair matching](beta_pairs.py) subtracts the first integral's signed
factor counts from the desired counts. A dictionary lookup finds the
second integral. The input is the [single integral screen](beta_screen.json).
Rational weights permit the shift test. Harmonic weights are outside
this search. [Seven rows](beta_pairs.json) match two nonempty signatures.
Only one pair of signatures fits rows 138 and 140 within this grid.

## The equal pair

Let Aₙ = binom(2n,n)/4ⁿ. Let Jₘ be the integral from 0 to 1 of
(1−t²)^m. Integration by parts gives J₀=1 and
Jₘ₊₁/Jₘ=(2m+2)/(2m+3). Thus Jₙ₋₁ = 1/(2n Aₙ). For 0 < z < 1
the target series with weights u and v takes the form

    4z Σ from m=0 of z^m Jₘ² (u/(m+1) + v/(2m+1)).

The two integrals in Jₘ² range over a unit square. For a fixed second
variable t put p = z(1−t²) and θ = asin(√p). One integral can be
removed. The sum of Jₘ p^m is the integral of 1/(1−p+p y²) from
y=0 to 1. This equals θ/√(p(1−p)). Hence

    Σ Jₘ p^m/(m+1) = θ²/p
    Σ Jₘ p^m/(2m+1) = (1/√p) ∫ from 0 to θ of y/sin(y) dy.

For the first formula integrate the generating function in p and divide
by p. For the second integrate in √p and divide by √p. Both have limit
one at p=0. The bound p ≤ z < 1 justifies integration term by term.
The remaining integral in t has no verified evaluation in this study.

## Recover weights

The [numerical search](beta_squared.py) receives the two public z values
and the form of the components. It considers positive coprime u,v ≤ 16
and a positive rational multiple of ζ(3) with denominator ≤ 16.
It bounds the omitted tail by keeping the first omitted J and both
denominators fixed and summing the geometric series. The reference
uses a separate [Euler transform](paths.py). Both intervals use exact
rational arithmetic. An overlap retains a candidate.

| z | Candidates at 4 terms | At 8 terms | Weights | Multiple |
|---|---:|---:|---|---|
| 1/4 | 33 | 1 | 1, 1 | 7/4 |
| 1/16 | 2 | 1 | 11, 8 | 4 |

The [same choices](beta_squared.json) survived through 120 terms.
The two finite sums also agreed exactly with direct binomial sums.
The script reads the catalog answers after selection. The design used
the public rows. This is a regression test. Row 138 remains numeric. [A separate cancellation proof](SHIFTED_WZ.md)
now covers row 140.

```sh
python tools/v9/beta_screen.py
python tools/v9/beta_pairs.py
python tools/v9/beta_squared.py
```

## Study 414. Reduce the polynomial weight

For integer d ≥ 2 set D=x d/dx and

    f(x) = 4 Σ from n=1 of J_(n−1)^d x^(2n−1)
    L = [D^d − x²(D+1)^d]/x.

On 0 < x < 1 the series and all fixed derivatives converge locally
uniformly since 0 < J ≤ 1. The consecutive ratio for J gives Lf=4
by coefficient comparison. For d=2 and x=√z the sum with weights
u,v above is the integral from 0 to x of f(t)(2u+xv/t) dt.

The [reducer](../../crates/discover/src/bin/beta_reduce.rs) writes
the integral of Wf as an endpoint expression P + Σ Qᵢ Dⁱf for
0 ≤ i < d plus the integral of (a/x+b)f. Here P and Qᵢ are
polynomials and P(0)=0. At the lower end all terms vanish.
The [checker](../../crates/verify/examples/beta_reduce.rs)
differentiates this expression with D. It replaces the highest
derivative by the equation for f after clearing 1−x². It checks
every coefficient independently.

For a polynomial q, integration by parts gives the formal adjoint
of L as (−1)^d L. In fact the adjoint of D in dx is −D−1, and
moving the powers of x to the left gives the stated sign. Since

    L x^j = j^d x^(j−1) − (j+1)^d x^(j+1),

one can remove the highest power repeatedly. This also explains
a limit. If Lq has only polynomial terms and a possible simple
pole at zero, a rational q must be a polynomial. A pole of order
h>0 at an ordinary point produces order h+d. At zero it produces
order h+1. At either ±1 the top derivative coefficient has a
simple zero. The next coefficient divided by the derivative of
the top coefficient there is d/2. The leading factor after taking
d−1 derivatives is proportional to −h−d+1+d/2, which cannot
vanish. The resulting pole has order h+d−1. Finally every nonzero
polynomial q raises degree by one under L. Thus this reduction
cannot remove either residual term alone or any nonzero combination.

The first implementation used the wrong sign for the top derivative
and failed replay. After correction [266 records](beta_reduce.json.gz)
passed for d=2 through 12. There were 176 zero residuals, including
88 weights explicitly formed from L. All 798 changes failed. For
row 138 twice the weight leaves 1/x+4. Row 140 leaves 2/x+22 and
has a separate proof. This test gives no evaluation for row 138.

    cargo build --offline --release -p bench --bin bench -p discover --bin beta_reduce -p verify --example beta_reduce
    python3 -I tools/v9/beta_reduce.py --search
    python3 -I tools/v9/beta_reduce.py

## Study 415. A quadratic primitive for odd powers

The [search](../../crates/discover/src/bin/beta_reduce.rs) fits a
symmetric homogeneous polynomial Q(U,V) of degree d−1. Interpret
U and V as Euler derivatives acting on separate factors of f·f.
Seek an expression with Euler derivative 8xf of the form

    Q(U,V)[f,f] − x² Q(U+1,V+1)[f,f].

For each order the fit uses two more coefficients than the number
of unknowns. It does not receive signs. Orders 3,5,…,17 all gave
alternating coefficients starting at 1. All eight even orders
from 2 to 16 failed. The [checker](../../crates/verify/examples/beta_reduce.rs)
sets V=1 and checks (U+V)Q=U^d+V^d at d+1 points. Homogeneity
proves the full identity. All 80 sign changes and eight even
extensions failed. See the [records](beta_quadratic.json).

For every odd d the alternating product telescopes. Applying D to
the second term shifts each derivative by one because D(x²)=2x².
The result is 2f times xLf, equal to 8xf. The primitive vanishes
at zero. Divide the expression by eight to evaluate the integral
of f. For even d, substitution U=1,V=−1 makes the required identity
impossible. This is one proof for all odd orders. It does not
evaluate the remaining integral of f/x or settle row 138.

    python3 -I tools/v9/beta_quadratic.py --search
    python3 -I tools/v9/beta_quadratic.py

## Study 416. Evaluate the endpoint at one

For d=2 write A(x) for the integral of f from zero to x and B(x)
for the integral of f(t)/t on that interval. Write G for Catalan's
constant. The two endpoint values are

    A(1) = 4πG − 7ζ(3)
    B(1) = 14ζ(3) − 4πG.

In the equal-pair calculation take z up to 1 by monotone
convergence and set t=cos θ. For aB(1)+bA(1), the first component
has integrand 2bθ²/sin θ. Interchange the two integrations in
the second component. The combined integral runs from 0 to π/2
and has integrand P(θ)/sin θ, where

    P(θ) = (2b−4a)θ² + 2aπθ.

Use twice the sum over positive odd l of ρ^l sin(lθ) with ρ
increasing to 1. The geometric sum is
2ρ(1+ρ²)sin θ / ((1−ρ²)²+4ρ²sin²θ). It tends to 1/sin θ
and is bounded by a constant times 1/sin θ for ρ ≥ 1/2.
The factor P makes the bound integrable. Integration by parts
twice gives, for u=2b−4a and v=2a,

    2 ∫ P(θ)sin(lθ) dθ = 2π(u+v)sin(lπ/2)/l² − 4u/l³

on those limits. Absolute convergence after integration permits
the limit. The two sums give G and 7ζ(3)/8.

For polynomial weights use study 414. Wallis gives n J_(n−1)²
tending to π/4. Thus f grows at most logarithmically and
(1−x²)Df tends to 2π by the geometric weighted mean of convergent
coefficients. The checker requires Q₀(1)=Q₁(1)=0. Therefore the
endpoint expression contributes P(1)−πQ₁′(1), using P here for
the polynomial of study 414. Equivalently, for Mⱼ the integral
of x^j f over (0,1) and j ≥ 0,

    (j+1)² M_(j+1) = j² M_(j−1) + 2π − 4/(j+1).

The [search](../../crates/discover/src/bin/beta_reduce.rs) divides
Q₁ by 1−x². The [checker](../../crates/verify/examples/beta_reduce.rs)
uses its derivative and the two integrated Fourier coefficients.
All 55 [records](beta_endpoint.json.gz) agreed with the recurrence
and all 275 changes failed. The analytic limits are written.
This is one family. Priority remains open.

**Remaining question.** Row 138 is equivalent to

    8A(1/2) + 2B(1/2) = A(1) + B(1).

The endpoint calculation alone cannot prove this relation.

    python3 -I tools/v9/beta_endpoint.py --search
    python3 -I tools/v9/beta_endpoint.py

## Study 417. A direct change of variable fails

For d=2 the homogeneous equation is (p f′)′−xf=0 with
p=x(1−x²). Locally put y=√p f. Then y″+I y=0 where

    I(x) = (1+x²)² / (4x²(1−x²)²).

Under x=R(t), use y(R(t))/√R′(t). Differentiating twice gives
potential I(R)R′² plus R‴/(2R′)−3(R″/R′)²/4. This last part
vanishes for linear fractional maps. At each of 0, 1, −1 and
infinity the double pole coefficient is 1/4 in a local coordinate.
Elsewhere it is zero.

At a preimage of multiplicity e, a double pole coefficient c
changes to e²c+(1−e²)/4 by the leading power of the local map.
Every preimage of the four poles is therefore one of the same
four poles if the potential is preserved. A rational map of
degree h has total ramification 2h−2 by Riemann–Hurwitz. Thus
the four fibers have at least 4h−(2h−2) distinct points and
h must be one. Even on a shared parameter curve, a point mapping
to 1 on one side and 1/2 on the other would give unequal double
pole coefficients.

The [search](../../crates/discover/src/bin/beta_symmetry.rs)
sampled small integer matrices. The [checker](../../crates/verify/examples/beta_symmetry.rs)
enumerated all permutations preserving the cross ratio. Three
images determine a linear fractional map. It checked the cleared
identity of degree at most 12 at 13 points. The [eight maps](beta_symmetry.json)
take 1/2 to ±1/2, ±1/3, ±2 and ±3. All 24 changes failed.

This excludes a direct change preserving the homogeneous equation.
It leaves open changes of equation, identities between particular
solutions and integral transformations. Row 138 remains numeric.

    cargo build --offline --release -p bench --bin bench -p discover --bin beta_symmetry -p verify --example beta_symmetry
    python3 -I tools/v9/beta_symmetry.py --search
    python3 -I tools/v9/beta_symmetry.py

## Study 418. Pair two different series

For any smooth function v, direct substitution gives

    L[v(1/t)/t] = (−1)^(d+1) (Lv)(1/t)/t.

This suggests using a second function with a reciprocal right
side. The original series need not converge at 1/t. To stay
inside the interval fix 0 < x < 1 and z > −1. Set

    aₙ = 4 Jₙ^d
    b₀(z) = 1
    bₙ(z) / b_(n−1)(z) = ((2n−1+z)/(2n+z))^d
    g(t) = (t/x)^z Σ bₙ(z) t^(2n).

Then Lg=z^d(t/x)^z/t by cancellation. Seek Q homogeneous of
degree d−1 as in study 415, now acting on f and g. The leading
term at each shift requires (1+z)Q(1,z)=1−(−z)^d.
The [search](../../crates/discover/src/bin/beta_reduce.rs) fits
d+2 rational shifts. The [checker](../../crates/verify/examples/beta_reduce.rs)
multiplies the result by U+V and checks U^d−(−V)^d. The same
alternating coefficients work for both parities.

Let W(t) be Q(U,V)[f,g]−t²Q(U+1,V+1)[f,g]. Product differentiation
gives W′=g Lf−(−1)^d f Lg. The lower endpoint vanishes as
O(t^(1+z)). All differentiated series converge locally uniformly.
Integration therefore gives

    W(x) = 4 ∫ g(t) dt − (−z)^d ∫ (t/x)^z f(t)/t dt

from 0 to x. Near z=0 each coefficient is analytic. Powers of
log(t/x) after differentiation are integrable against t^(−1/2).
The geometric factors give uniform convergence on compact shift
intervals around zero. Thus coefficient d in z recovers B(x)
at d=2. It also introduces the same coefficient in the integral
of g. This is a transformation, with one unknown integral left.

All 16 [orders](beta_mixed.json) passed. Direct convolution
matched 576 exact coefficients at shifts −1/3, 0 and 7/4.
All 152 changes failed. This is a form of integration by parts
for adjoint differential operators. Row 138 stays numeric.

    python3 -I tools/v9/beta_mixed.py --search
    python3 -I tools/v9/beta_mixed.py

## Study 419. Recover a coefficient at a zero denominator

At the upper end in study 418 expand W(x) in odd powers of x.
Its coefficient at index n, for x^(2n+1), is

    (4bₙ(z) − (−z)^d aₙ) / (2n+1+z).

The equality extends to rational functions of z because each
coefficient is a finite sum. This step makes no assertion about
integrals at negative shifts. At z=−2n−1 the original convolution
has no pole. The denominator of every b term is nonzero there.
Differentiate numerator and denominator. From the product,

    bₙ′/bₙ = d Σ from j=1 to n of (1/(2j−1) − 1/(2j)).

The coefficient at this shift is therefore 4d bₙ times the
alternating harmonic sum through 2n+1. The [checker](../../crates/verify/examples/beta_reduce.rs)
propagates the derivative by the product rule and checks the
parent polynomial. The [direct method](../../crates/discover/src/bin/beta_reduce.rs)
sums both convolutions, using the divided difference for Q and
its limiting value at zero denominator. The reuse method evaluates
the two boundary terms and the harmonic correction.

Both gave the same 1,040 [coefficients](beta_cost.json.gz) for
orders 2 through 5 and shifts 3, −1, −63 and −129 through index
64. All 68 changes failed. Four runs alternated order. Median
child CPU in seconds included process launch and input processing.

| Method | Generation | Generation and replay |
|---|---|---|
| Direct | 1.92247 | 1.98485 |
| Reuse | 0.05418 | 0.13229 |

The combined gain was 15.00× for this coefficient task. Both
methods used the same replay. Fitting the parent and the Python
driver are outside these times. This is no measure of independent
theorem discovery. The coefficient identity uses one rule.

    python3 -I tools/v9/beta_cost.py --search
    python3 -I tools/v9/beta_cost.py

## Study 420. Detect reflected step polynomials

**Correction in study 421.** The initial test used the same
reflection for both polynomials. That missed a shift by one.
All [12 original matches](beta_reflect_rejected.json) fail the
division test below. The original 60 mutations checked only
agreement with that incorrect test. The corrected rule follows.

Let aᵢ and bⱼ start at index zero and satisfy

    D(i) a_(i+1) = P(i) aᵢ
    E(j) b_(j+1) = R(j) bⱼ.

Suppose P(t)=uR(h−t) and D(t)=vE(h−1−t) with nonzero constants.
Replace bⱼ by (u/v)^j bⱼ and R by (u/v)R so both scales equal v.
With λ=−1−h the two polynomials

    U(i,j) = [D(i−1)−vE(j−1)] / (i+j+λ)
    V(i,j) = [P(i)−uR(j)] / (i+j+λ+1)

use R before the rescaling in the displayed numerator. Divisibility
follows by substitution. Multiply U by the products aᵢ bⱼ after
rescaling and sum over i+j=n. Subtract the analogous V sum over
i+j=n−1. Multiplication by n+λ leaves only

    D(−1) a₀ bₙ − v E(−1) aₙ b₀.

This follows by shifting one index in each part. At n+λ=0
the multiplied identity alone does not determine the sum.
If the starting index is 1, use D(0), E(0) and initial index 1
on the boundary instead, with the other index n−1.

The [search](../../crates/discover/src/bin/beta_reflect.rs)
shifts each denominator to make its next-to-leading coefficient
zero. It offsets the reflected numerator by one before comparing the
two monic polynomials.
The [checker](../../crates/verify/examples/beta_reflect.rs) derives
the only possible h from the numerator coefficients instead.
It tests polynomial equality by interpolation for each of 4,950
unordered pairs with repetition. The [reader](beta_reflect.py)
first replays the original catalog step polynomials. No rate or
factor may be dropped before checking the two multipliers.

## Study 421. Check both divisions and generate partners

The [corrected matches](beta_reflect.json) are all 21 unordered
pairs from rows 1, 3, 5, 7, 9 and 11, including self pairs.
They have h=0. Their step polynomials are linear and rescaling
makes each pair equivalent. This yields no independent families.
All 105 changes failed. A second test evaluates each numerator
on the zero line of its actual divisor. This catches the original
index error even if search and replay agree with each other.

For reverse generation set R(t)=(−1)^d P(h−t) and
E(t)=(−1)^d D(h−1−t), where d is the common degree. Choose a
negative integer h so both reflected polynomials have a constant
nonzero sign from 1. For each original polynomial check its
leading sign after a finite shift and inspect all earlier steps.
The first run divided by zero on row 96. Its weight vanishes at
2. Start its tail at 3. The other 98 start at 1. This uses a
normalized initial term of one for each sequence.

All [99 partners](beta_partner.json.gz) passed. The [reader](beta_partner.py)
also checked 13 finite boundaries for each partner and each of
the 21 forward matches. All 297 mutations failed. Row 138 gives
h=−1 and a reflected ratio

    (j+1)² (3j+1) / [(2j+3)² (3j+7)].

Its factors simplify to a rational weight on the original beta
moments. A proof of the infinite sum remains open.

    cargo build --offline --release -p bench --bin bench -p discover --bin beta_reflect -p verify --example beta_reflect --example v8_replay
    python3 -I tools/v9/beta_reflect.py --search
    python3 -I tools/v9/beta_reflect.py
    python3 -I tools/v9/beta_partner.py --search
    python3 -I tools/v9/beta_partner.py

## Study 422. Remove two neighboring poles

Let c₀=1 and c_(n+1)/cₙ=((n+1)/(sn+s+1))^d for integers
s,d ≥ 2. Put G(n)=an+b with a,b positive. Seek a polynomial H
of degree less than d and a constant K such that

    cₙ [1/(G(n)G(n+1)) + H(n)] = T(n) − T(n+1)
    T(n) = K cₙ (sn+1)^d / G(n).

After clearing factors, substitute n=−b/a and n=−1−b/a.
They require K(a−sb)^d = K(−b)^d = a^(d−1). Thus a=(s−1)b,
or for even d also a=(s+1)b. Conversely set K=a^(d−1)/(−b)^d.
The remaining polynomial vanishes at both roots, so division
by G(n)G(n+1) gives H with the required degree. The ratio of
the c terms tends to s^(−d), so T tends to zero.

The [search](../../crates/discover/src/bin/beta_reflect.rs)
fits at nonnegative indices. The [checker](../../crates/verify/examples/beta_reflect.rs)
uses d+2 negative indices for a polynomial of degree at most d+1.
For a missing fit it requires inconsistent root values. Among
[840 tasks](beta_cancel.json.gz) there were 90 fits and 750
exclusions within this form. All 270 changes failed. Each fit
passed 18 exact partial sums.

For the partner of row 138 use d=s=2, a=3 and b=1. This gives
cₙ=Jₙ²/4ⁿ, K=3 and H(n)=2+3n. Thus

    Σ cₙ / [(3n+1)(3n+4)] = 3 − Σ (2+3n)cₙ.

This simplifies the generated partner. It leaves the original
row open. Next, reduce the entire convolution.

    python3 -I tools/v9/beta_cancel.py --search
    python3 -I tools/v9/beta_cancel.py

## Study 423. Does the partner constrain row 138?

Use c from study 422 at d=s=2. Use the catalog numerator P and
denominator D of the term ratio. Normalize the first sequence at
index x+1 to cₓ a(x) and the partner at index y to cᵧ b(y) with

    a(x) = 1/(x+1) + 1/(2x+1)
    b(y) = 1/[(3y+1)(3y+4)].

The desired sum is Σ cₓ a(x). At h=−1 the two reflected
polynomials are −P(−1−y) and −D(−2−y). Both sequences above
satisfy their step equations from x=y=0. With n=x+1+y we have
n+λ=n. Divide the finite relation of study 421 by n and sum.
Since D(0)=−1, a(0)=2 and D(−1)=0, the result is

    Σ cₓ cᵧ K(x,y) = −2 Σ cᵧ b(y)/(y+1)
    K = a(x)b(y) [ (D(x)−D(−1−y))/(x+y+1)
                   − (P(x+1)−P(−1−y))/(x+y+2) ].

All series with these polynomial factors converge absolutely
because the ratio of the c terms tends to 1/4.

Set M(x)=3x²+2x and N(x)=3x³+x²−2x−1. The weighted sums of M
and N are 1 and 0. Subtract consecutive terms of cₓ(2x+1)²
and x cₓ(2x+1)² respectively. Set T(y)=b(y)+2+3y. Its weighted
sum is 3 by study 422. Now set

    R(y) = −(6+9y)b(y)
    S(x) = 2a(x)/3
    H(x) = [1/(x+1)−2/(2x+1)]/9.

The [joint fit](../../crates/discover/src/bin/joint_relation.rs)
uses a six by six grid. I chose the basis after symbolic reduction.
The first fit failed with a reversed boundary sign. After correction
the engine [recovered](beta_joint.json) the following equations.

    K(x,y) = 9 b(y) N(x) + R(y) M(x) + S(x) M(y)
             + H(x) T(y) + 3(x−y)
    R(y) + S(y) + 3H(y) = −2 b(y)/(y+1).

The [checker](../../crates/verify/examples/joint_relation.rs) requires
denominators positive by their coefficients on the nonnegative
quadrant. It clears them and checks both identities by L0. All
14 changes failed. These include a polynomial that vanishes at
every training point and a cancelled term with an undefined value.

The last term cancels by symmetry. Using only the three elementary
weighted sums and the second equation gives the whole convolution
identity. Thus this calculation gives no independent constraint
on the desired sum. Other kernels remain possible.

    cargo build --offline --release -p bench --bin bench -p discover --bin joint_relation -p verify --example joint_relation --example v8_replay
    python3 -I tools/v9/beta_joint.py --search
    python3 -I tools/v9/beta_joint.py

## Study 424. Transfer the cancellation

Change the power d to each of 2 through 6. Change the coefficients
of 1/(x+1) and 1/(2x+1) to (1,1), (1,2), (2,1), (3,1) and (1,4).
Use the corresponding two telescoping differences in x, the
constant and rational differences in y and the old x−y term.
The [joint fit](beta_transfer.py) passed only the five cases of
degree two. Inspection at degree four gave a cubic antisymmetric
polynomial. For even powers 2, 4 and 6 it suggested the difference
of the two divided differences in study 418.

Write σ=(−1)^d. Replace x−y by

    [(2x+1)^d − σ(2y+1)^d]/(x+y+1)
    − [(x+1)^d − σ(y+1)^d]/(x+y+2).

For its contribution to the single sum use (1−σ)/(y+1).
All 25 [fits](beta_transfer.json) passed independent replay.
All 25 substitutions of the old last term failed with these
new coefficients. An initial guess for one coefficient lacked
a factor of v. The case (1,2) exposed the error. The observations
suggest a single identity for all positive weights.

    python3 -I tools/v9/beta_transfer.py --search
    python3 -I tools/v9/beta_transfer.py

## Study 425. A cancellation independent of the power

For positive u,v put l=2u+v and m=u+v. Define

    g(y)=ly+u,  h(y)=g(y)+l,  b(y)=1/[g(y)h(y)]
    a(x)=u/(x+1)+v/(2x+1)
    R(y)=−(2ul+l²y)b(y)
    S(x)=2a(x)/l
    H(x)=−uv/[l(x+1)(2x+1)].

Let Xᵢ=(2i+1)^d, Yᵢ=(i+1)^d, σ=(−1)^d. Use c₀=1 and
c_(i+1) X_(i+1) = cᵢ Yᵢ. For d ≥ 2 the weighted sums converge
absolutely even after any fixed polynomial factor. Define

    M(i) = Xᵢ−Yᵢ
    N(i) = i Xᵢ−(i+1)Yᵢ
    T(i) = Xᵢ/g(i)−Yᵢ/h(i)
    P(i) = i^(d+1)(2i−1)(li+m)
    D(i) = (2i+1)^(d+1)(i+1)(li−u).

Use K from study 423 with these a,b,P,D. These P,D give the
ratio of cₓ a(x) at i=x+1. The reflected partner uses cᵧ b(y).
The six [identities](beta_general.py) verify the decomposition

    K = l² b(y) N(x) + R(y) M(x) + σ[S(x) M(y)+H(x) T(y)]
        + (Xₓ−σXᵧ)/(x+y+1) − (Yₓ−σYᵧ)/(x+y+2).

Specifically, expand D(x), D(−1−y), P(x+1), P(−1−y). Compare
the four coefficients of Xₓ,Yₓ,Xᵧ,Yᵧ as independent symbols.
After clearing positive factors these are the first four L0
checks. The other two give

    S(x)+H(x)/u=1/(x+1)
    R(y)+1/(y+1)=−um b(y)/(y+1).

All 18 changes failed, including six that vanish for all pilot
values of u. The four coefficient identities hold for arbitrary
values of the power symbols.

Weight by cₓ cᵧ and sum from zero. The single sums of M,N,T
are 1,0,1/u by telescoping. In the two divided differences shift
the terms with Y forward one position by the recurrence. This
leaves (1−σ) times the sum of cᵧ/(y+1). The last two identities
therefore give exactly the reflected boundary −um Σ cᵧ b(y)/(y+1).
No value of Σ cₓ a(x) was needed. This covers the entire tested
reflection with h=−1 for these weights and powers. It cannot
decide the target sum by itself. Other transformations remain open.

    python3 -I tools/v9/beta_general.py

## Study 426. Check the original domain

The joint relation reader once accepted 1/(1/x) = x on x,y ≥ 0.
At zero the inner division has no value. Clearing the outer fraction
removed the restriction before L0 received its polynomial goal.
The core verifier already checks divisors in the goals it receives.

The [reader](../../crates/verify/examples/joint_relation.rs) now checks
the original expression tree. Each divisor must be a polynomial with
nonnegative coefficients and positive constant term. Each exponent
must be a nonnegative integer literal. The unrestricted identity mode
accepts only polynomial syntax. This sufficient test can reject valid
expressions with more complex denominators.

All four additional controls failed. They cover a double reciprocal,
a zero power, a negative power and a zero multiplier. A Rust test also
covers x/x. The transfer reader now checks both coverage counts.
The first shell run missed the catalog argument. After correction,
a fresh build passed the catalog and twelve readers. The joint reader
rejected 18 changes. Coverage stayed at 5 and 25 out of 25.
The integral arguments and convergence steps still require written proofs.

    cargo test --offline -p verify --example joint_relation
    sh tools/v9/replay_beta.sh
