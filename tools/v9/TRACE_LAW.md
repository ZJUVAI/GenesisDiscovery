# When does an earlier root occur twice?

At signature 2 the curve of degree 7 contains the earlier trace from
degree 3 twice. The curve of degree 11 does the same for degree 7.
The [search](../../crates/discover/src/generalize/modular_series.rs)
found a rule that also predicts absences.

For signature h in {2,3,4}, put N=6−h. Let e<d be primes that do
not divide N. For the positive trace of the earlier degree e, the
multiplicity in the later complementary polynomial is

- two if d=e a²+N c² for positive integers a and c,
- zero otherwise.

For example, take signature 3, so N=3. Degree 23 contains the
degree 5 trace because 23=5·2²+3·1². It contains the degree 11
trace because 23=11·1²+3·2². Both predictions passed exact division.

## What was automated

The experiment supplied the form d=e a^p+K(h)c^q. It also supplied
the parameter ranges. Rust searched p,q from 0 to 4, and each of
the three integer scales from 1 to 8. It required a common positive
multiplicity and inferred its value from observations. Each candidate
uses existence of positive a,c. Only one of the 12,800 choices fit
all 30 comparisons at degrees up to 13. It has p=q=2 and scales
4,3,2. The equality K(h)=6−h describes these three values only.

[Predictions](trace_predictions.json) were saved before the first
fit at 23, 29 or 31. The 33 comparisons at 17 and 19 were development
data. They helped select the form of the rule and receive no blind
test credit. All 33 agreed. All [63 fresh comparisons](trace_results.json)
also agreed. Fourteen factors occurred twice and 49 were absent.
The new search received only a signature and a degree. All comparisons
belong to one construction. The fit at a new degree does not by
itself prove an inverse π series there.

## Mathematical argument

This is a written proof. It uses classical facts about modular
functions. The Rust verifier checks finite instances separately.

### Coordinates and the polynomial

Use a complex variable z in the upper half plane and q=exp(2πiz).
Write Γ for the matrices in SL₂(Z) with lower left entry divisible
by N. They act by fractional linear transformations. Set

    r = 24/(N−1),   K = N^(r/4),
    X(z) = K (η(Nz)/η(z))^r,   Wz = −1/(Nz).

Here η is the Dedekind eta function. By
[Maier, sections 3 and Table 2](https://arxiv.org/pdf/math/0611041#page=11),
X is the coordinate t_N/K on the compact modular curve for Γ.
Thus X separates Γ orbits. It has a simple zero at the cusp infinity
and a simple pole at the cusp zero. The Fricke involution W gives
X(Wz)=1/X(z). The coordinate is unramified at positive real values
in the upper half plane. The only elliptic values in the table for
these levels are negative. The product expansion is

    X(z) = K q product over N not dividing j of (1−q^j)^(−r).

Consequently X(iy) is positive and strictly decreasing for y>0.
It equals 1 at y=1/√N and takes every positive value once.

For a prime d coprime to N take the integral matrices of determinant
d with lower left entry divisible by N. Modulo left action by Γ,
representatives are diag(d,1) and the d matrices with rows (1,j),
(0,d) for 0≤j<d. Indeed the gcd of the first column is 1 or d.
Bézout row reduction puts this gcd on top and zero below it.
The lower left entry of the reducing matrix is divisible by N
because the gcd is coprime to N. Translation gives exactly the
listed representatives. Denote the set of representatives by R.

Define P_d by

    P_d(X(z),Y) = product over M in R of (Y−X(Mz)).

Right action by Γ permutes the left classes. The coefficients are
therefore modular functions of z. They are meromorphic at cusps by
the cusp expansions of X after each rational change of variable.
The only possible pole is at cusp zero. In fact a reduced cusp
fraction maps to cusp zero exactly when its denominator is coprime
to N. Each M preserves this condition since its diagonal entries
are units modulo N and any cancellation divides d. Thus each
coefficient is a polynomial in X.

At infinity the d+1 roots have orders d and 1/d repeated d times
in q. Their leading coefficients are K and K exp(2πij/d).
At cusp zero the orders are the negatives of these orders since W
conjugates the matrix set to itself and inverts X. The constant
coefficient in Y is therefore X^(d+1). Its leading sign is positive
because (−1)^(d+1) times the product of the d roots of unity is 1.
Every intermediate coefficient vanishes at infinity. It has pole
order strictly less than d+1 at zero. Hence

    P_d(X,Y) = X^(d+1) + Y^(d+1) + sum c_ij X^i Y^j,  1≤i,j≤d.

Putting Y=X(dz) makes the product zero. The orders i+dj are all
different. They cover d+1 through d(d+1). Thus those coefficients
of the series determine all c_ij by triangular elimination. In
particular they are rational. This proves that an exact fit through
the last order identifies P_d within this domain of prime degrees.
It does not replace the analytic checks for the series in this project.

### Count the branches at the earlier point

Let z_e=i√(e/N), x_e=X(z_e), and T_e=x_e+1/x_e. Then x_e<1.
The complementary polynomial is X^(d+1) P_d(X,1/X).
A branch vanishes at x_e exactly when X(Mz_e)=X(Wz_e).
As X separates orbits we can choose the representative so that
Mz_e=Wz_e. It is unique up to sign because Wz_e is not elliptic.

Write the rows of this representative as (a,b),(Nc,f).
Clearing denominators gives

    Na z_e² + N(b+c) z_e + f = 0.

Real and imaginary parts give b=−c and f=ea. The determinant
condition becomes d=e a²+N c². Conversely every integral solution
gives such a matrix. Neither a nor c can be zero under the hypotheses.

There is at most one positive pair. For two positive solutions
(a,c),(u,v), reduction modulo d gives (av)²=(uc)² modulo d.
Primality gives av=±uc modulo d. Both av and uc are positive
and strictly less than d/√(eN). Since eN≥4, their sum is strictly
less than d. Thus av=uc. Equal positive norms now give equal pairs.
A positive pair gives four sign choices, hence exactly two branches
after identifying a matrix with its negative.

Each branch has a simple zero. The cleared equation as a function
of z has derivative 2Na z_e at the solution. This is nonzero and
the denominators are nonzero. X is unramified at both points.
The change from X to T=X+1/X also has nonzero derivative at x_e.
This proves the multiplicity assertion. The reciprocal point gives
the same count by conjugation with W.

### Why the earlier series selects this trace

For d=e the same argument gives one branch from a=±1,c=0.
It is the only simple root with X in (0,1). At any such X take
the unique z=iy with X(z)=X. The cleared equation again gives
b=−c and f=Na y². If c is nonzero its two signs give different
branches. If a=0 then d=Nc², which is excluded. If c=0 then
af=d, so y is √(d/N) or 1/√(Nd). Only the first gives X<1.

The earlier certificates select a trace above two and check that
the first derivatives A and B sum to zero with B nonzero.
The derivative along the complementary line is A−B and cannot
vanish. Thus the selected trace is precisely the simple one.
The same argument works on the reciprocal branch. For a rational
polynomial, all conjugate roots of an irreducible factor have the
same multiplicity. Therefore testing the lifted minimal polynomial
of T_e gives the multiplicity in this statement. Its roots are
distinct because T_e is separable and has no conjugate equal to ±2.

## Evidence and scope

Run these commands from the repository root after the release build.

```sh
python3 tools/v9/trace_learning.py
python3 tools/v9/trace_parents.py
python3 tools/v9/trace_replay.py
target/release/examples/v8_replay trace_polynomial tools/v9/trace_goals.json tools/v9/trace_proofs.json
```

The [finite checker](../../crates/verify/src/modular_series/trace.rs)
uses the logarithmic derivative of the eta product. For
U=X/(Kq), the coefficient at q^j in qU'/U is r times the sum of
divisors of j that are not multiples of N. It reconstructs each
power of X independently, substitutes into the candidate polynomial
through order (d+1)²+7, and checks each exact factor count by
division. It requires one more failed division after the last success.
It does not certify an assertion about every prime.

[Murakami, section 4](https://arxiv.org/pdf/1806.01751#page=19)
studies intersection multiplicities for modular correspondences at
genus zero levels. The argument above specializes the matrix count
to a Fricke image of an imaginary point. A comparison with that
literature has not established priority for this formulation.
We claim no new theorem.

## Reuse one small proof to verify a larger curve

The finite identity above gives a second route to the global curve
relation. This route requires a verified smaller curve of the same
signature. It also uses the classical modular coordinate theorem.
The original direct proof still uses the full Schwarzian identity.

Write R(u)=F(1−t)/F(t), where t=exp(u)/(1+exp(u)) and
F is the hypergeometric function in [the analytic argument](MODULAR.md#the-function-and-its-derivatives).
Define H(y)=R(log X(iy)) for y>0. Let b be the smaller prime degree.
The verifier checks the entire earlier statement and proof by the
direct method. It requires exactly one curve in this proof. It
checks that both degrees are prime and coprime to N, with b<d.
It checks both coefficient identities with the independent divisor
sum recurrence. This identifies both curves as P_b and P_d.

Near X=0 the earlier proof gives a local branch with
Y/X^b tending to K^(1−b). The series for X(iby) has precisely this
limit relative to X(iy)^b. It is a solution because the matrix
diag(b,1) occurs in the product for P_b. Uniqueness from the
implicit function theorem therefore gives H(by)=b H(y) for all
sufficiently large y. The expansion at zero gives

    H(y) = 2π C y + o(1) = √N y + o(1),
    C = sin(π/h)/π.

For any sufficiently large y, iterate and divide by b^j.
The limit gives H(y)=√N y exactly. Both functions are real
analytic for y>0. The identity extends to the full interval.

Now H(dy)=d H(y). The product for P_d contains the branch X(idy).
Since X(iy) runs over all positive X and R is strictly decreasing,
this is the global relation needed for the target proof.
The checker still verifies the root, the nonzero slope, both
derivative identities and the scale by the same exact arithmetic.
No approximate equality, stored success flag or saved search result
can replace replay of the small proof.

This is a separate analytic proof rule. The classical facts about
modular functions and analytic continuation are part of its
mathematical justification. The Rust checker verifies its finite
hypotheses. The minimal ordered-field kernel is unchanged.

Run `python3 tools/v9/anchor.py` for the comparison. To replay
only the saved proofs, use the following commands.

```sh
for kind in quadratic cubic quartic
do
    target/release/examples/v8_replay "anchored_${kind}" \
        "tools/v9/high_${kind}_modular_goals.json" \
        "tools/v9/anchor_${kind}_proofs.json"
done
```

### Replay comparison

The [three rotations](anchor.json) use the same six saved statements
at degrees 17 and 19. Each policy gets the same target curve.
The driver runs three workers. It records total CPU across the six
cases for each rotation. The timer includes process startup and
replay. It excludes the original search for the target.

| Proof route | Accepted | Median total CPU | Range |
|---|---:|---:|---:|
| Full Schwarzian check on the target | 6/6 | 38.722 s | 38.519–47.552 s |
| Earlier proof and coefficient check | 6/6 | 0.845 s | 0.829–0.868 s |
| Rebuild the earlier proof and check coefficients | 6/6 | 0.941 s | 0.855–0.955 s |

The second route used 45.8 times less CPU than direct replay in
this comparison. The ratio between rebuilding and loading was 1.11.
Their ranges overlap. Most of the gain comes from using the small
proof to change the verification method. The timing does not
establish a large gain from retaining a file, from learning a search
policy or from transfer across independent theorem families.

All 36 changes failed. They include a wrong signature, an empty
chain, a changed seed, a target polynomial with unchanged local
derivatives, a wrong weight and a wrong scale for each case.
The alternate routes add no new statements.

## From repeated factors to nine series

The [search](../../crates/discover/src/generalize/modular_series/recovery.rs)
takes the nine previously checked curves at d=23,29,31. It receives
no target weights. The guided search uses the frozen predictions
to divide out each expected earlier trace factor twice. Both
divisions must be exact. The direct search skips this step.
Both remove boundary roots ±2 and compute the remaining simple
part by dividing p by gcd(p,p′)². A failed division rejects the
attempt. The leading coefficient is set to one.

For each monic factor F of degree n write

    F(T) = T^n − sum c_i T^i,    0 ≤ i < n.

The [nine statements](simple_goals.json) store c_i in ascending
order. The offset a and squared scale s use that same basis.
Set z=4/(T+2). The sum from k=0 to infinity of

    (k+a) (1/2)ₖ (1/h)ₖ (1−1/h)ₖ z^k / (k!)³

is √s/π. The search computes a and s by solving linear systems in
the quotient by F. A singular system ends that attempt. This works
even if F splits over the rationals. The degree of F need not be
the degree of the smallest possible equation for T.

### Why the new root check works

The [checker](../../crates/verify/src/modular_series/simple.rs)
requires 1≤n≤6, F(2)<0 and a prime degree coprime to N. It checks
the small proof and both coefficient identities as above. It lifts
F to G(X)=X^n F(X+1/X) by the binomial theorem. Write
D(X)=X^(d+1) P_d(X,1/X). Replay requires G to divide D exactly.
It requires gcd(G,D′)=1 modulo at least one prime up to 257.
This is sufficient. A common factor over the rationals would have
a monic integral divisor of G. Its reduction would remain nonconstant
and divide D′ modulo every prime.

Because F is monic and F(2)<0, at least one real root exceeds two.
Each such root gives a simple root of D in (0,1). The [branch
count](#why-the-earlier-series-selects-this-trace) proves that
there is exactly one. This identifies the required trace without
a logarithm estimate. The checker still requires the first and
second derivative identities modulo the full lifted polynomial.
At the root the first identity gives A+B=0. Simplicity gives
A−B≠0. Thus B≠0, even when F is reducible. The scale identity
holds modulo F. The analytic proof for the series then applies.

### Earlier sources and limits

[Table 7, N=23 and 29](https://arxiv.org/pdf/2602.09352#page=45)
and [Table 9, N=31](https://arxiv.org/pdf/2602.09352#page=47)
give three matches. The case h=4,d=29 is Ramanujan's 1914
equation 44. It has z=1/99⁴, a=1103/26390 and
s=9801²/(8·26390²). The [comparison](simple_sources.py)
checks the two quadratic rates and offsets and all three rational
parameters. The table for h=3,d=31 cites Chan and Liaw (2000)
and Aldawoud (2012). The entry h=4,d=23 has no attached date
for an earlier source in the table.

Searches by the integer coefficients of the six other factors
found no clear exact match. A transformed formula can use different
coefficients. These cases still fall under a [known general
construction](https://arxiv.org/pdf/2602.09352#page=7). This
limited review gives no priority claim.

### Reproduction

After the release build, run the following commands in order.

```sh
python3 tools/v9/trace_recovery.py
target/release/examples/v8_replay anchored_simple tools/v9/simple_goals.json tools/v9/simple_proofs.json
python3 tools/v9/simple_sources.py
python3 tools/v9/trace_integer.py
```

The first driver also checks 320-bit rational bounds for the trace.
The upper endpoint is one plus the sum of absolute coefficients,
which bounds all roots by the geometric sum estimate. The driver
checks opposite signs and bisects. It bounds each monomial separately
and checks that the two series intervals overlap within a combined
width below 10⁻⁵⁰. The interval test supplies a separate consistency
check. It cannot promote a numerical match to a proof.

### Cost of removing earlier factors

The [rational arithmetic comparison](trace_recovery_cpu.json) used
three runs of each policy on the same nine polynomials. Direct
recovery took 62.896 s median CPU. Guided recovery took 17.930 s.
Both produced the [same statements](trace_recovery.json). Separate
replay accepted all nine proofs and rejected 111 changes. The
mutations cover every coefficient of the trace, offset and scale,
a change to the curve and a seed of the wrong signature.

The cost came mainly from rational arithmetic in the polynomial
greatest common divisor. The [integer method](../../crates/discover/src/generalize/modular_series/recovery.rs)
uses pseudo-division. After each remainder it divides all coefficients
by their common integer factor and sets the leading sign positive.
This scaling preserves the monic greatest common divisor over the
rationals. The final divisor must be monic and divide twice exactly.

[Three rotations](trace_integer.json) produced these medians. Every
run matched the independently replayed statements exactly.

| Integer method | Parent factors tested | Double factors removed | CPU for nine cases |
|---|---:|---:|---:|
| Direct | 0 | 0 | 234 ms |
| Try the full library | 63 | 14 | 135 ms |
| Use predictions | 14 | 14 | 149 ms |

The integer method saved more time than the choice of parents.
The predictions removed 49 unsuccessful factor tests. The timing
ranges of the two library policies overlap. This test gives no clear
speed advantage to prediction over trying the full library.
All times include process startup. The inputs are previously fitted
polynomials and earlier trace data. Times exclude the original curve
fits, initial training and final replay. The arithmetic comparisons
were run separately. Their ratios do not measure total research time.

## Recover all nonseed statements

Run `python3 tools/v9/trace_unified.py` after the release build.
Keep one initial proof per signature. For the other 27 curves, remove
the roots, weights, scales and earlier factors. Infer the signature
from the coefficient of XY. Give Rust the signature, degree and curve
coefficients. Supply no learned rule or library. Read the earlier
statements only after the search returns.

[All 27 proposals](trace_unified.json) passed independent replay with
the three initial proofs. The comparison used exact division and
reduction of both weights modulo the original trace equation. Three
equations grew in degree. For signature 3 and curve degrees 5, 13
and 17, the respective changes were 1 to 2, 2 to 4 and 3 to 4.
The extra factors leave the selected value unchanged. These are
public examples. The test gives no credit for new formulas or
transfer to a separate family.

## Compare statements at the selected root

Exact division works when one equation divides the other. For example,
the equations (T−3)(T+1)=0 and (T−3)(T+2)=0 both select 3.
Neither polynomial divides the other. The Rust [comparison](../../crates/discover/src/generalize/modular_series/compare.rs)
handles this case after replay.

First require the same signature. Normalize the coefficient of the
summation index to one. Compute the greatest common divisor of both
trace polynomials and both differences in the normalized data
(offset and squared scale). Each trace polynomial has one simple
root above 2. Thus the divisor has a root above 2 exactly when its
sign at 2 differs from the sign of its leading coefficient.
This proves equality at the selected root even when the other
roots differ. The comparison assumes the root conditions from
replay. It cannot accept proofs.

The [pair audit](trace_comparison.json) used 30 saved statements
and 27 reconstructions. Of 1,596 pairs, 27 matched. Each match
paired a reconstruction with its source. The 30 distinct normalized
series share one construction. The test does not identify changes
of variable across signatures or other analytic transformations.
