# Study 245. How high must the degree be?

Four quadratic bounds can force a polynomial between them to have
arbitrarily high degree. The exact answer below concerns one proof
method. The inequality itself has a short proof by cases.

## The problem

Take 0 < r < 1. Put y = x/r. For every x in [−1,1] require

    max(0, 1 − (y−1)²) ≤ h(x) ≤ min(1, (y+1)²).

The lower bounds never exceed the upper bounds. For the two curved
bounds the gap is 1 + 2y². We can select the larger lower bound at
each point. The difficulty is to use one polynomial on the whole interval.

This is also a problem from [study 244](CONTACT.md). Set
w₁ = u+v, w₂ = u−v, w₃ = u+z, w₄ = u−z. Require u ≥ |v| and u ≥ |z|.
The following target has degree two in x.

    F = ((y−1)²−1) w₂ + w₃ + (y+1)² w₄

Write F as a sum of the four weights times polynomial coefficients
that are nonnegative on the interval. The only linear dependence is
w₁ + w₂ = w₃ + w₄. Thus the coefficients must be

    h,  h−1+(y−1)²,  1−h,  (y+1)²−h.

Their least possible maximum degree equals the least degree of h.
This says nothing about proof methods that use other weights.

## Exact degree, written argument

Let d be the least odd integer at least π/(2 arcsin r). The minimum
degree is d. This holds for real coefficients. If r is rational,
rational coefficients also suffice. In particular, for r = 1/N the
degree grows as πN/2 when N tends to infinity.

### Why smaller degrees fail

The bounds force h(r)=1 and h(−r)=0. Thus g(x)=h(x)−h(−x) is odd,
g(r)=1 and |g|≤1. If deg h < d then deg g ≤ k = d−2.
For odd k the function Sₖ(x)=sin(k arcsin x) is a polynomial of
degree k. It is a [Chebyshev polynomial](https://dlmf.nist.gov/18.5)
up to sign. Its positive extrema, including the endpoint, occur at

    xⱼ = sin((2j+1)π/(2k)),    j = 0,…,(k−1)/2.

We have r < x₀. Choose Sₖ(r) < λ < 1. Then λg−Sₖ is positive at r,
negative at x₀ and alternates sign at the rest of these points.
This gives at least (k+1)/2 positive roots. Oddness gives the same
number of negative roots and one more at zero. This exceeds degree k.

### Why degree d works

Set θ = π/(2d), c = sin θ/r ≤ 1, p(x)=S_d(cx), h=(1+p)/2.
Then |p|≤1. By oddness it remains to prove (1−p)/2 ≤ (y−1)².

For d=3 we have r ≥ 1/2 and p=(3y−y³)/2. The quotient
(1−p)/(2(y−1)²) extends to (2+y)/4, between zero and one.
At r=1/2 the value at x=1 is one. No smaller common multiplier
on the two squares works uniformly at the same degree. Indeed,
any feasible cubic gives an odd g with g(r)=1 and g'(r)=0.
These conditions force this same cubic. The symmetrized solution
(1+g)/2 also satisfies the bounds with that multiplier.

For d ≥ 5 the quotient is strictly below one. Outside 0 ≤ y ≤ 2
this follows from |p|≤1. Inside, put t=arcsin(cx), a=(t−θ)/2.
Then 0 ≤ t < 3θ since sin(3θ)>2 sin θ and 3θ < π/2. We obtain

    (1−p)/(2(y−1)²) = [sin θ sin(da)/(2 sin a cos(a+θ))]².

Use the continuous value at a=0. The sine addition law gives
|sin(da)| ≤ d |sin a|. Also d sin θ/2 < π/4 and
cos(a+θ) ≥ cos(2θ) ≥ cos(π/5) > π/4. This proves the bound.

### Keeping the same degree with rational coefficients

Assume r is rational. The cubic above has rational coefficients.
If c=1 the Chebyshev polynomial already has integer coefficients.
Otherwise let d=2m+1 ≥ 5. The positive peaks after r are among
tⱼ=sin((2j+1)θ)/c for 1 ≤ j ≤ m−1. The last possible peak 1/c
lies outside the interval. Use polynomial interpolation to choose
L of degree at most m−2 so that

    H(x)=x(x²−r²)² L(x²),    H(tⱼ)=−p(tⱼ).

The nodes tⱼ² are distinct and the prefactor is nonzero there.
Add εH to p for a sufficiently small positive ε. This keeps degree
at most d. It keeps the value and slope at r. The quotient above
was strictly positive at r by its limit. Its only zeros were other
points with p=1. At each such point H is negative by construction
and oddness. This sign persists in a neighborhood of each zero.
On the compact remainder the quotient has a positive minimum.
The change in the quotient is uniformly small because H contains
(x−r)². Thus the changed quotient lies strictly between zero and one.

The linear conditions p(r)=1 and p'(r)=0 determine the coefficients
of x and x³ from the other odd coefficients. Their determinant is
2r³. Approximate the other coefficients by rationals and solve these
two equations exactly. Division by (y−1)² on this affine space gives
coefficients continuous in the free parameters. Both strict bounds
therefore persist for close enough rational choices.

## Independent replay

The [search](../../../../crates/discover/src/generalize/sandwich.rs)
uses approximate angles to propose the degree and nodes. It uses
integer bisection to scale the polynomial. It places a zero between
each two successive extra peaks to choose the signs of H. It then
repairs the value and slope exactly. The general proof above was
derived by hand. The code does not infer it from these examples.

The [checker](../../../../crates/verify/src/sandwich.rs) uses no
angles. It divides 1−p by (1−Nx)² exactly. It bounds the quotient
between 0 and 2 with Bernstein coefficients and midpoint subdivision.
On each interval the Bernstein basis is nonnegative and sums to one.
For the lower bound write g=xR(x²). A smaller degree would give
deg R < m. At m rational nodes xᵢ > r the bound |g(xᵢ)|≤1 and
[Lagrange interpolation](https://dlmf.nist.gov/3.3) imply

    |g(r)| ≤ Σᵢ (r/xᵢ) Πⱼ≠ᵢ |(r²−xⱼ²)/(xᵢ²−xⱼ²)|.

The checker requires this rational sum to be strictly below one.
It accepts no degree above 65. Failure to find a witness is inconclusive.

All 40 integer inputs N=2 through 41 passed. Example pairs (N,d)
are (2,3), (7,11), (12,19), (20,33) and (41,65). These are instances
of one construction. Only these finite results have independent
machine proofs. The [saved witnesses](sandwich.jsonl.gz) include
both bounds. Run from the repository root.

```sh
cargo build --offline --release -p discover --bin sandwich
gzip -dc tools/v9/evaluation/methods/sandwich.jsonl.gz | target/release/sandwich replay
target/release/sandwich | target/release/sandwich replay
cargo test --offline --workspace --lib sandwich
```

## Earlier work and limits

[Handelman, Appendix](https://arxiv.org/pdf/1102.2964#page=5)
extends earlier work of Fuchs on polynomial interpolation between
ordered bounds to subfields of the reals. This includes rational
coefficients. The existence result alone gives no minimum in this
example. The Chebyshev construction and alternation argument use
classical methods. The initial search covered Riesz interpolation
and polynomials with prescribed extrema. Priority for the precise
degree with the two curved bounds remains open.

## Study 246. Remove the degree cost with a fraction

Let L₁,L₂ be lower bounds and U₁,U₂ be upper bounds. Assume all
four gaps Uⱼ−Lᵢ are nonnegative and D=U₁+U₂−L₁−L₂ is positive.
Then h=(U₁U₂−L₁L₂)/D works. For example,

    D(h−L₁) = (U₁−L₁)(U₂−L₁)
    D(U₁−h) = (U₁−L₁)(U₁−L₂).

Exchange indices for the two other identities. In study 245 this
gives h=(y+1)²/(2+2y²). The numerator and denominator stay quadratic.

The [planner](../../../../crates/prover/src/exact/sections/fraction.rs)
recovers the dependence of the weights by exact linear algebra.
It multiplies the gap proofs, sums the weighted terms and cancels
D by the existing L0 rule DivPosFactor. This requires proof of strict
positivity. The method does not assume that division is safe at zero.

Use N=2 through 41 and x in [−1,1]. The first group repeats study 245.
The second uses y=Nx+1, L₁=0, L₂=N−(N+1)(y−1)², U₁=N and
U₂=(2N+1)(y+1)². Both groups use the same four weights.

| Method | Original | Changed |
|---|---:|---:|
| Repeated factors alone | 0/40 | 0/40 |
| Fraction alone | 40/40 | 40/40 |
| Integrated section search | 40/40 | 40/40 |

All successes passed independent L0 replay. This compares methods
on related examples. It gives no claim about other solvers.
Run `cargo test --offline -p prover --lib sections::fraction -- --nocapture`.

## Study 247. More than two bounds on each side

Put the gaps Gᵢⱼ=Uⱼ−Lᵢ in an m by n grid. For each path from the top
left to the bottom right, moving down or right, multiply the gaps
outside the path. Add these products to get D. Its degree in the
bounds is (m−1)(n−1). The empty product is one.

The path sum is symmetric under permutations of the rows and of
the columns. For earlier work see [Morales, Pak and Panova, Theorem
3.7](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2018/84-Morales-Pak-Panova.pdf#page=8)
with one path. Multiplication by all gaps converts reciprocal path
weights to products outside the path. The identity extends to zero
gaps because it is a polynomial identity.

Let Aᵢ be the product of row i times D for the grid without row i.
Define Bⱼ by deleting column j in the same way. Move i and j first.
Split the paths according to their first step. This gives

    Gᵢⱼ D = Aᵢ + Bⱼ.

Thus LᵢD + Aᵢ = UⱼD − Bⱼ is a common numerator. If D>0 the
fraction lies between all the bounds. The verifier checks each
expanded identity directly. It does not need the symmetry theorem.

At a fixed point the zero gaps form a rectangle. Each zero requires
a largest lower bound and a smallest upper bound with equal value.
D vanishes exactly when that rectangle has at least two rows and
two columns. No path can cover both opposite off-diagonal corners.
A single row or column of zeros can always be covered. The code
uses a sufficient test. It seeks one path whose omitted gaps all
have proofs of strict positivity over the full interval. Failure
does not imply a zero of D.

The test used grids 2×3, 3×2, 2×4, 4×2 and 3×3. For k=5 through 10,
Lᵢ=−(kx−i)² and Uⱼ=(kx−j)². Weights have unequal scales. The last
weight equals the sum of the first group minus the other weights in
the second group. The target was expanded before search.

Supporting planes solved 0/30. The grid and integrated section
search each solved 30/30 with exact replay. All 80 cases from study
246 still passed. These constructed tests admit the simpler choice
h=0 in the original coordinates. They test recovery after expansion.
Run the command in study 246. No claim of priority follows.

## Study 248. The unique fraction of least denominator degree

Let m,n ≥ 2. Treat the m lower and n upper bounds as independent
real variables. Require P/Q to be defined and between all bounds
whenever every gap is positive. Take P,Q to be real polynomials.
Then the smallest total degree of Q is d=(m−1)(n−1). At this degree
the fraction in study 247 is unique. The statement allows Q to
vanish on the boundary. It does not apply to bounds that already
depend on one common variable.

### Written proof

Write Gᵢⱼ=Uⱼ−Lᵢ. On a boundary with just Gᵢⱼ=0, approach from the
interior. The fraction is squeezed between Lᵢ and Uⱼ. Multiplication
by Q and continuity give P=LᵢQ there, even if Q vanishes. This
identity holds on the entire hyperplane because it holds on an open
part of it.

On the additional hyperplane Gₖₗ=0 with k≠i and l≠j we also have
P=LₖQ. The two values Lᵢ and Lₖ are independent on the intersection.
Thus Q vanishes on that intersection. This deduction uses the extended
polynomial identities. The two different values need not be feasible
at the same time.

Restrict Q to Gᵢⱼ=0. It is divisible by each of the d distinct linear
factors Gₖₗ outside row i and column j. Their product divides the
restriction. If deg Q < d, every such restriction is zero. Then
the product of all mn gaps divides Q. This is impossible for nonzero
Q of that degree. Study 247 attains d with D positive in the interior.

For degree d each restriction is a constant times the product outside
its row and column. The constants agree on cells sharing a row.
Indeed, set both corresponding gaps to zero. The two omitted columns
now have equal upper values. Both products agree and are nonzero as
polynomials on this intersection. The same argument works for cells
sharing a column. All constants are therefore equal. Subtract the
matching multiple of D. The difference vanishes on every gap hyperplane
and has degree less than mn, so it is zero.

Finally deg P ≤ d+1. Along each ray of the open cone, the bounds grow
linearly and Q grows at most as the d-th power. Any higher homogeneous
part of P would have to vanish on the open cone. After matching the
denominators, the two numerators agree on every gap hyperplane.
Their difference has degree ≤ d+1 < mn. It too is zero.

### Independent finite checks

The [verifier tests](../../../../crates/verify/src/sandwich/grid.rs)
enumerate paths by step masks and expand every identity GᵢⱼD=Aᵢ+Bⱼ.
They also form equations for all degree d homogeneous polynomials
that vanish on the indicated pairs of hyperplanes. Rows collect
monomials that become equal after the two substitutions. Elimination
modulo two proves a lower bound on real rank, since an odd integer
determinant is nonzero over the reals.

| Grid | d | Columns | Rank lower bound |
|---|---:|---:|---:|
| 2×2 | 1 | 4 | 3 |
| 2×3 | 2 | 15 | 14 |
| 2×4 | 3 | 56 | 55 |
| 2×5 | 4 | 210 | 209 |
| 3×3 | 4 | 126 | 125 |
| 3×4 | 6 | 924 | 923 |

The polynomial D supplies the missing dimension. A nonzero solution
of lower homogeneous degree would give at least two independent
solutions at degree d by multiplication by powers of two different
variables. Each homogeneous part satisfies the same restrictions.
These tests check the finite algebra. The boundary argument and
the proof for all m,n remain written arguments.

Run `cargo test --offline -p verify --lib universal_degree -- --nocapture`.

### Priority review in progress

[Theorem B on Greene functions](https://www-users.cse.umn.edu/~reiner/Papers/Greene.pdf#page=2)
already gives the polynomial outside each path for rectangular diagrams.
[Canonical forms of polytopes from adjoints, section 4](https://arxiv.org/pdf/2504.07272#page=7)
discusses vanishing on intersections of supporting hyperplanes.
[Brüser and Weigert](https://arxiv.org/abs/2511.13537) prove uniqueness
for arbitrary polytopes under specified orders of vanishing. These
results are close. The argument here needs only ordinary vanishing
on pairs of disjoint cells. Whether the full separator statement
already appears in this literature remains open. No novelty credit.

## Study 249. Remove zeros before division

Substitute polynomial bounds in one variable. If a lower and an upper
bound coincide identically, use this common value. Otherwise the
product of all gaps is a nonzero polynomial. Somewhere in the interval
all gaps are positive. Thus the path denominator is not identically
zero. Cancel the polynomial greatest common divisor of the numerator
and denominator. It equals the greatest common divisor of A₁ and D.

The reduced denominator has no zero on the closed interval. A zero
would be a pole, since relatively prime univariate polynomials have no
common root. That would contradict the bounds in a one-sided neighborhood.
The fraction extends by continuity. This argument needs a nontrivial
interval. For several variables, relatively prime polynomials can still
have a common zero.

The [search](../../../../crates/prover/src/exact/sections/fraction/reduce.rs)
uses the reduced polynomials only to propose a new identity. It proves
each coefficient nonnegative and the new denominator strictly positive
before cancellation in L0. Search can still fail to prove these signs.

Use x in [0,1], t in {x, 1−x, 2x−1} and k from 4 through 7. For each
pair take lower bounds −t² and −kt². Use upper bounds 2t², 3t² and
1+t². At t=0 a two by two rectangle of gaps vanishes. The full grid
has a nonzero gap at that point. There is no common factor of all gaps.

The reduced method first solved 8/12. The four failures at t=2x−1
had expanded quartic coefficients. For k=4 the failed polynomial was

    720 − 4320x + 10720x² − 12800x³ + 6400x⁴.

The coefficient of x³ identifies the center 1/2. The expanded
polynomial is 40 + 1120(x−1/2)² + 6400(x−1/2)⁴. The new
[exact step](../../../../crates/prover/src/exact.rs) uses the leading
two coefficients to find a center. It checks all Taylor coefficients
and emits a sum of squares when the odd terms vanish and the even
terms are nonnegative. The verifier checks the expanded identity.

The reduced method now solved 12/12. Both versions solved all 12
cases with the first lower and upper bounds replaced by zero. The
full planner already solved all 24 positive cases. The gain belongs
to the fraction method alone. Replacing 2t² by −2t² instead gave
12 exact counterexamples. No invalid case passed. All 110 previous
cases still passed. Run the command in study 246.

## Study 250. Transfer to centers that depend on a variable

Test the exact polynomial step on expanded inputs z^(2k)+jz²+1
for k=2,…,5 and j=1,…,6. The negative control subtracts two.
Set z=0 for an exact counterexample. No weight assumptions occur.
Both trials use the same cases. This is a development test.

| z | Constant center | Polynomial center |
|---|---:|---:|
| (j+1)x−j | 24/24 | 24/24 |
| (j+1)x−jy−1 | 0/24 | 24/24 |
| (j+1)x−jy²−1 | 0/24 | 18/24 |

For degree d in x let a and b be the two highest coefficients.
They are polynomials in the other variables. Divide b by da exactly.
If the remainder is zero, try powers of x+b/(da). This shift removes
the term of degree d−1. Subtract the even powers in descending order.
Require zero residual and a separate sign proof for each coefficient.
The [implementation](../../../../crates/prover/src/exact/centers.rs)
checks the result with the original problem. All 72 negative controls
passed counterexample replay. No false proof passed.

The six misses have total degree 20. The exact search stops at 16.
The check with replay took 0.228, 0.310 and 0.227 seconds by group
before the change and 0.176, 1.000 and 0.557 after it. These are
single debug runs on a shared machine. The gain is coverage. These
measurements do not establish a speed gain or transfer to other
theorems. Run `cargo test --offline -p prover --lib exact::centers -- --nocapture`.
