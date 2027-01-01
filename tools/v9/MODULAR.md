# Recover inverse π series from a polynomial

[Row 72](CATALOG.md) has rate 1/81. The [earlier cancellation](INVERSE_PI.md#independent-check-of-the-obstruction)
requires 1/9. Here a polynomial relates two arguments of a function.
Its derivatives give the weights. The first run generated the known rows 68
and 72. The [extended search](#transfer-to-two-other-parameters)
uses the same method for two other parameters. [Guillera's table for level 2](https://anamat.unizar.es/jguillera/talks/Sem-RF-rama-method-2018.pdf#page=15)
lists these values. We claim no priority for the formulas or method.

| Degree d | Trace T | Rate z | Weight | Sum |
|---|---:|---:|---|---|
| 3 | 34 | 1/9 | 1+8n | 2√3/π |
| 5 | 322 | 1/81 | 1+10n | 9√2/(4π) |

The term before weighting is
(1/2)ₙ (1/4)ₙ (3/4)ₙ z^n / (n!)³. Here (a)ₙ is the product
of n consecutive factors starting at a. Its value at n=0 is one.

## Search and replay

The [search](../../crates/discover/src/generalize/modular_series.rs)
tries d from 2 through 7. It starts with the formal series

    X(q) = 64 q product over j≥1 of (1+q^j)^24
    Y(q) = X(q^d).

Set m=d+1. Start with P=X^m+Y^m. Add terms X^i Y^j with
1≤i,j≤d. The first order of each term is i+dj. These orders are
distinct. At each order, choose the integer coefficient that cancels
the residual. Check the remaining terms through order m²+7.
Search for all integer roots from −4096 through 4096 in the trace
calculation below. Degree, coefficient form and starting series are
inputs to the search. The catalog rates and weights are withheld.

The [checker](../../crates/verify/src/modular_series.rs) does not
use the formal series. It checks a polynomial identity, a local branch,
a complete factorization and two derivative conditions. The mathematical
argument below justifies the rule. Rust checks its algebraic hypotheses.
The analytic facts are not formalized in the ordered field kernel.

## The function and its derivatives

Put t=X/(1+X), u=log X and f(u)=F(t), where
F(t) is the hypergeometric function ₂F₁(1/4,3/4;1;t).
Write τ(u)=f(−u)/f(u). Put C=1/(π√2). The hypergeometric equation is

    t(1−t) F'' + (1−2t) F' − (3/16) F = 0.

Thus both f(u) and f(−u) solve f''=(3/16)X f/(1+X)².
Their Wronskian is constant. The [expansion at one](https://dlmf.nist.gov/15.8#E10)
with m=0 gives τ(u)=C(log 64−u)+o(1) as u tends to −∞.
In that expansion 2ψ(1)−ψ(1/4)−ψ(3/4)=6 log 2 by duplication.
The coefficient C follows from gamma reflection. As f tends to one,
the constant Wronskian gives τ' = −C/f². Thus τ decreases from
infinity to zero, with τ(0)=1.

For a function H write its Schwarzian derivative as
S(H)=H'''/H'−(3/2)(H''/H')². The ratio of the two solutions gives

    S(τ)(u) = −3X / [8(1+X)²].

## Certify a curve for all positive arguments

Use v=log Y. For X near zero, substitute Y=X^d w into P and
divide by X^m. At X=0 the result is 1−64^(d−1)w. This follows
from the checked coefficient of XY. The implicit function theorem
gives a positive local branch with v=du−(d−1)log 64+o(1).

Write Dx=X∂/∂X, Dy=Y∂/∂Y, A=Dx P and B=Dy P. On the curve,
v'=−A/B and differentiation in u equals D/B with D=B Dx−A Dy.
Both A and B are nonzero near the start. Put

    N = B D(A) − A D(B)
    M = A B²
    L = v''/v' = N/M.

The chain rule S(τ∘v)=S(τ)(v)(v')²+S(v) and S(v)=L'−L²/2
give the polynomial test. The checker divides the following expression
by P as a monic polynomial in Y. The remainder must be exactly zero.

    [8(AB D(N) − N(B D(A)+2A D(B))) − 4N²] (1+X)² (1+Y)²
      − 3(AB)² [Y A² (1+X)² − X B² (1+Y)²].

This proves S(τ∘v)=S(τ) locally. Two functions with the same
Schwarzian and nonzero derivatives differ by a fractional linear map.
Indeed their composition with the inverse has Schwarzian zero.
Solving L'=L²/2 gives such a map. Both ratios diverge at the start,
so this map is affine. The two constant terms and slopes above give
τ(v)=d τ(u).

Now define v globally by τ⁻¹(d τ(u)). It is real analytic for
all real u. The local polynomial identity extends to this function
by analyticity. This step avoids any assumption about which branch
to follow at crossings of the algebraic curve.

## Select the complementary point

There is one u>0 with τ(u)=1/√d. Then v=−u. The trace T=X+1/X
is greater than two and increases strictly with d. The verifier
divides X^m P(X,1/X) by the proposed factors X²−T X+1. Each
division must be exact. The remaining monic polynomial must have
nonnegative coefficients. It cannot vanish for X>0. It requires exactly one trace above the previous bound.

| Degree | All traces with multiplicity | Previous bound | Selected |
|---|---|---:|---:|
| 3 | −18, −18, 2, 34 | 2 | 34 |
| 5 | −194, −194, −2, 34, 34, 322 | 34 | 322 |

The degree 5 proof needs the degree 3 curve to exclude 34. No decimal
estimate selects a root. The verifier evaluates expressions modulo
X²−T X+1 after multiplying by X^m. This quadratic is irreducible
over the rationals for integer T>2. Its discriminant lies strictly
between (T−1)² and T². Thus a nonzero remainder proves B≠0 there.

## Recover the weighted sum

Let G(z) be the sum before weighting. At the complementary point set
r=(X−1)/(X+1)>0 and z=4/(T+2). The [quadratic transformation](https://dlmf.nist.gov/15.8#E18)
and [Clausen identity](https://dlmf.nist.gov/16.12#E2) give
G(4Y/(1+Y)²)=f(v)² for Y<1. The derivative of log z in v is r.

Differentiating τ(v)=d τ(u) gives v'=d f(v)²/f(u)². At the
complementary point f(u)=√d f(v) and v'=1. The verifier checks
A+B=0. Put l=v'' there. Differentiating log v' gives
l=2(f'(v)/f(v)−f'(u)/f(u)). The Wronskian gives the sum of
these two logarithmic derivatives as C/(√d f(v)²). Thus

    r z G'(z) = C/√d + (l/2) G(z)
    l = −(Dx+Dy)² P / B.

For weights a+bn the coefficient of G vanishes when
b(X+1)(Dx+Dy)²P=2a(X−1)B. The remaining value is b/(r√(2d)π).
For a claimed value M√h/π the checker requires matching signs and

    b²(T+2) = 2d(T−2) M² h.

Search derives a/b from the derivatives using the recurrences for
X^j+X^(−j) and (X^j−X^(−j))/(X−X^(−1)). It takes coprime integer
weights and tries h from 1 through 256 using exact rational square
roots. Replay checks the proposed result independently.

## Transfer to two other parameters

The signature h is the denominator of the parameter 1/h. Replace
1/4 and 3/4 by 1/h and 1−1/h throughout. The theorem applies to
h=2,3,4. Set p=(h−1)/h². The same hypergeometric equation has p in
place of 3/16. Thus f''=p X f/(1+X)² and S(τ)=−2p X/(1+X)².
The checker multiplies the displayed polynomial test by h²/4 and
uses 4(h−1) for the last coefficient in place of 3. Equivalently,
the three integer coefficients are 2h², −h² and −4(h−1).

Write K for the constant that replaces 64. The same expansion at
one gives log K=2ψ(1)−ψ(1/h)−ψ(1−1/h). Digamma multiplication
at 2, 3 and 4 gives the values below. Gamma reflection gives
C=sin(π/h)/π. For the new normalization the verifier checks

    4 sin²(π/h) b² (T+2) = 4 d (T−2) M² H,

where H is the integer under the square root in the output.
Here H plays the role of the lower-case h in the preceding section.
The input to the curve fit is Kq times a product over j≥1.

| Signature | K | 4 sin²(π/h) | Factor at j |
|---|---:|---:|---|
| 2 | 16 | 4 | (1+q^j)^8 for even j and (1−q^j)^(−8) for odd j |
| 3 | 27 | 3 | (1+q^j+q^(2j))^12 |
| 4 | 64 | 2 | (1+q^j)^24 |

The checker uses K in the coefficient of XY. Its proof does not
require the product expansion used for discovery.

| Signature | Degree | T | Rate | Weight | Sum | Catalog |
|---|---:|---:|---|---|---|---|
| 2 | 3 | 14 | 1/4 | 1+6n | 4/π | 67 |
| 2 | 7 | 254 | 1/64 | 5+42n | 16/π | Outside |
| 3 | 2 | 6 | 1/2 | 1+6n | 3√3/π | 65 |
| 3 | 5 | 123 | 4/125 | 4+33n | 15√3/(2π) | Outside |
| 4 | 3 | 34 | 1/9 | 1+8n | 2√3/π | 68 |
| 4 | 5 | 322 | 1/81 | 1+10n | 9√2/(4π) | 72 |

All six have precedents. See Guillera's tables for
[level 4](https://anamat.unizar.es/jguillera/talks/Sem-RF-rama-method-2018.pdf#page=14),
[level 3](https://anamat.unizar.es/jguillera/talks/Sem-RF-rama-method-2018.pdf#page=17)
and [level 2](https://anamat.unizar.es/jguillera/talks/Sem-RF-rama-method-2018.pdf#page=15).
The two outside rows stay separate. The six formulas share one proof rule.

At signature 2 and degree 7 the extra factor is
(X⁴+140X³+294X²+140X+1)². It has no positive root. Requiring
every factor to have an integer trace would lose this case.
The search does not handle arbitrary algebraic traces or negative rates.

## Repeat

After the [release build](README.md#search-and-reproducibility), run

```sh
python3 tools/v9/modular_reverse.py
target/release/examples/v8_replay modular_series tools/v9/modular_goals.json tools/v9/modular_proofs.json
cargo test --workspace --offline --lib modular_series
python3 tools/v9/test_replay.py
```

The [reverse run](modular_reverse.json) sends no goal to the isolated
search. It replays all six results before comparing them with the catalog.
Row 68 also has a [separate proof](INVERSE_PI.md). A mutation adds
(XY)²(XY−1)³ to the second curve. The endpoint and its first two
derivatives stay unchanged. The polynomial identity rejects the change.

## A lower bound without a parent curve

A higher degree can have several candidate traces greater than two.
The earlier proof gives a lower bound by monotonicity. A second rule
uses only the signature h and the requested degree d.

Let x=1/(1+X), where X>1 is the complementary point. Write
R(x)=F(1−x)/F(x) with parameters 1/h and 1−1/h. The Wronskian gives

    R'(x) = −C / [x(1−x) F(x)²],    C=sin(π/h)/π.

The coefficient ratio for F at index n is at most (n+1/2)/(n+1),
since (n+1/h)(n+1−1/h) ≤ (n+1/2)². Hence
F(x) ≤ (1−x)^(−1/2). Thus R'(x) ≤ −C/x. The difference
R(x)−C log(K/x) tends to zero at zero and is nonincreasing.
At the desired point R(x)=√d. If T=X+1/X ≤ L, then

    √d ≤ C log(K/x) < C log(K(1+L)).

Let N be the least integer with 2^N ≥ K(1+L). Use π>3 and
log 2 < 7/10. The latter follows from the first four terms of
exp(7/10). The checker rejects T≤L by contradiction when

    49 (4 sin²(π/h)) N² < 3600 d.

The certificate must explicitly request this test. The verifier
recomputes it before using L on the first curve. A chain with a
missing parent and no bound still fails.

### Does a saved proof help?

Run `python3 tools/v9/modular_transfer.py results/v9/transfer74` with
a fresh output directory. The [eight rotations](modular_transfer_runs.json)
use three higher degrees from the public reverse experiment. Each
search receives the signature and degree. The prior arm also receives
a checked lower statement and proof. Rebuild gets its degree alone.
The driver compares each predicted statement with the saved input
and replays the proof against it in a separate process.

| Starting information | Solved | Median CPU including replay |
|---|---:|---:|
| No bound | 0/3 | 38.91 ms |
| Saved proof | 3/3 | 657.55 ms |
| Rebuild the lower proof | 3/3 | 660.36 ms |
| Direct logarithm bound | 3/3 | 589.05 ms |

[The timings](modular_transfer.json) include process startup. They omit
the shared initial audit. No proof was available to replay in the
first arm. The saved proof restored coverage. Its time was close to
reconstruction. The direct rule had the lowest successful median.
The ranges overlap. All cases share one method. This test cannot
establish transfer to unrelated problems.

## A quadratic equation for the trace

The search now keeps a remaining factor of degree four. Set T=X+1/X.
The factor must equal X²(T²−LT−C), with L,C positive integers and
L²+4C a nonsquare. There is one positive root. Replay rules out all
integer traces above two with the logarithm bound. It checks that the
positive root exceeds two and every removed integer trace.

Write z=4/(T+2). For n starting at zero, multiply

    (1/2)ₙ (1/h)ₙ (1−1/h)ₙ z^n / (n!)³

by n+a. The sum is √s/π. The [three results](quadratic_modular.json)
store each of a and s as two rational numbers u,v for u+vT.

| h | d | T | z | a |
|---|---|---|---|---|
| 2 | 5 | 34+16√5 | 9−4√5 | (5−√5)/20 |
| 3 | 7 | 270+104√7 | (13√7−34)/54 | (7−√7)/42 |
| 4 | 7 | 994+704√2 | (249−176√2)/49 | (9−3√2)/56 |

The search calculates in the field with T²=LT+C. The checker uses
polynomial division in X. After removing negative powers, it checks
the first and second derivative identities above modulo the full
factor of degree four. It requires symmetry of P. If Dy P vanished
at the required X, the first identity would give Dx P=0 there.
Symmetry would give Dy P=0 at 1/X too. Their quadratic factor
has coefficients in the field generated by T. Conjugation would
then give the other quadratic factor too. Replay rejects a zero
remainder for Dy P. Finally it checks both coefficients in

    4d(T−2)s = 4 sin²(π/h)(T+2).

This fixes s>0. The coefficient of n is one, so the positive square
root applies. The same analytic argument as above supplies the limit.

Run `python3 tools/v9/quadratic_modular.py` after the release build.
The [driver](quadratic_modular.py) generates the [statements](quadratic_modular_goals.json)
and [proofs](quadratic_modular_proofs.json) without catalog access.
It replays all three. It changes each input parameter and adds
(XY)²(XY−1)³ to each curve in separate tests. This change preserves
the value and first two derivatives at XY=1. All 24 changes failed.

A separate check sums 44 terms with rational bounds. Each unweighted
coefficient before z^n is at most one. The geometric tail and its
derivative therefore bound the remainder. Machin's formula and two
alternating series bound π. For each example the intervals overlap
and their combined width is less than 10⁻⁵⁰. This check tests the
translation from proof data to the series.

### Earlier formulas

Campbell, Cooper and Ye list matching rates and offsets in their
2026 preprint. For h=2,3,4 multiply their X by 64,108,256 respectively
to compare z. Their λ is a. Their references give the dates below.
These dates give upper bounds on the first appearance of each formula.

| h | Entry | Earlier source cited there |
|---|---|---|
| 2 | [Table 11, N=5](https://arxiv.org/pdf/2602.09352#page=49) | Baruah and Berndt (2010), equation 7.1 |
| 3 | [Table 9, N=7](https://arxiv.org/pdf/2602.09352#page=47) | Chan and Liaw (2000) |
| 4 | [Table 7, N=7](https://arxiv.org/pdf/2602.09352#page=45) | Baruah and Berndt (2010), equation 13.1 |

All three share the same proof method. We claim no priority.

## Larger curves

Run `python3 tools/v9/extended_modular.py` for degrees 11 and 13.
All six formal fits succeeded. Each had factors outside the old search
for integer traces between −4096 and 4096. The new search looks for
a sign change by halving an upper bound. It uses bisection with 38
fractional bits to estimate the root r. Try integers L within 64
below floor(r). Round r(r−L) to propose C. Keep only exact divisors.
This search can miss roots. No estimate enters proof acceptance.

For these two degrees the quadratic checker allows coefficients of
up to 136 bits. The smaller degrees keep the 96-bit limit. After
division by the proposed factor, a polynomial Q can remain.
The checker tries a bound B that covers all removed integer traces.
It proves T>B by the logarithm test. It also checks B²<LB+C.
Since X>1 and T=X+1/X, we have X>B−1. If Q(U+B−1) has nonnegative
coefficients and leading coefficient one, Q cannot vanish there.
This excludes other factors without finding all their roots.

| h | d | Result of the quadratic search |
|---|---|---|
| 2 | 11 | Missed. The large trace satisfies a cubic equation. |
| 2 | 13 | T=2594+720√13 |
| 3 | 11 | T=3102+1800√3 |
| 3 | 13 | T=(17739+4921√13)/2 |
| 4 | 11 | Missed. The large trace is the integer 39202. |
| 4 | 13 | Missed. The large trace satisfies a cubic equation. |

For the two cubic cases the factors in T, in table order, are

    T³ − 2090 T² − 7604 T − 10936
    T³ − 141510 T² − 617716 T − 1606408.

The search does not yet issue certificates for these factors.
The [results](extended_modular.json), [statements](extended_modular_goals.json)
and [proofs](extended_modular_proofs.json) stay outside the catalog.

Run `python3 tools/v9/modular_sources.py` after both searches.
The [comparison](modular_sources.py) uses exact arithmetic to check
the six rates and offsets against entries transcribed from the tables.
[Table 11, N=13](https://arxiv.org/pdf/2602.09352#page=49) cites
Baruah and Berndt (2010), equation 12.1.
[Table 9, N=11 and 13](https://arxiv.org/pdf/2602.09352#page=47)
cites Chan and Liaw (2000) for N=11 and Aldawoud (2012) for N=13.
These are known formulas. The comparison does not date the first proof.

## Large integer traces

Run `python3 tools/v9/integer_modular.py`. For each of the six larger
curves, try the integer search without a bound and then with the
logarithm bound. Reduce the trace polynomial modulo 65537. An integer
root must give zero at its remainder modulo 65537. For each such
remainder, test all corresponding integers with absolute value between
4097 and 1,000,000. Repeat exact division to recover multiplicities.
The verifier repeats each division over the integers. It uses no sieve.

Without the bound the search gave no proof. With the bound it
recovered one [statement](integer_modular_goals.json) and
[proof](integer_modular_proofs.json) at h=4,d=11. The integer
traces are −1298 twice, 2, 34 twice, 9602 twice and 39202.
The logarithm test excludes T≤9602 since 39200<39600. The remaining
factor after removing the integer traces has nonnegative coefficients.
Thus T=39202, z=1/9801 and the weight is 19+280n. The sum is 18√11/π.

This is [Ramanujan's equation 43](https://arxiv.org/pdf/2602.09352#page=45)
from 1914, after multiplication by 99. The driver compares the exact
statement after search. It checks replay and rejects five changes to
the bound, multiplicity or trace. The two cubic cases remain open
for this engine.

## Cubic traces

Run `python3 tools/v9/cubic_modular.py` after building the release
binaries. The [two results](cubic_modular.json) use the series and
normalization in [the quadratic study](#a-quadratic-equation-for-the-trace).
Each triple (u,v,w) means u+vT+wT². In each case take the positive
root of T³−aT²−bT−c=0.

| Signature h | Degree d | a | b | c | Largest removed trace |
|---|---|---:|---:|---:|---:|
| 2 | 11 | 2090 | 7604 | 10936 | 254 |
| 4 | 13 | 141510 | 617716 | 1606408 | 39202 |

The search tries the six larger curves. Remove all detected integer
traces. For the remaining polynomial p, compute D=gcd(p,p').
Divide p by D² exactly and normalize the leading coefficient to one.
If all factors have multiplicity one or two, this leaves the simple
factors. A failed division ends this attempt. The two cubic factors
above survive. For both quadratic and cubic roots, division in the
power basis now uses an exact linear system.

Replay uses the [original curves](cubic_modular_proofs.json) and
[separate statements](cubic_modular_goals.json). It checks that all
three coefficients a,b,c are positive. Dividing by T³ shows that
a/T+b/T²+c/T³ decreases from infinity to zero on the positive axis.
Thus there is exactly one positive root. A reducible monic cubic
over the rationals has an integer root. Neither polynomial has a
root modulo 3. This proves irreducibility.

The checker divides by X³ F(X+1/X), where F is the claimed cubic.
It applies the same shift test to the remaining factor. The old
logarithm estimate at 39202 gives 47432 against a limit of 46800.
Instead use log 2 < 694/1000. The sum through degree four for
exp(694/1000) is 3000289173281/1500000000000, which exceeds two.
The new test gives 466223648 < 468000000. The proof for 254 also
passes. Earlier quadratic and rational proofs keep their original bound.

The derivative identities hold modulo the full degree six factor.
If the slope vanished at X it would also vanish at its reciprocal.
Division by X²−TX+1 would give zero remainder over the cubic field.
Conjugation gives all three quadratic factors. The checker rules
this out by a nonzero remainder modulo the product. It checks the
scale in the cubic field. As before, analytic identities and the
choice of branch rely on the mathematical argument in this file.

The driver bisects a rational interval around T and checks the
series independently. Both pairs of intervals overlap within a
combined width below 10⁻⁵⁰. Replay rejected all 22 mutations.

### Scope of the literature check

[Theorem 2.4 and equation 2.13](https://arxiv.org/pdf/2602.09352#page=7)
give the general construction for positive series. Campbell, Cooper
and Ye attribute the theorem to Chan, Chan and Liu (2004).
The corresponding level and N are (4,11) and (2,13).
Their tables focus on rational and quadratic values. Searches for
the cubic coefficients and for cubic irrational series did not
identify an explicit matching pair of statements. This limited
check leaves the publication history of the exact forms open.
We count no new theorem family or priority claim.

## Transfer from integer to cubic traces

Run `python3 tools/v9/cubic_transfer.py`. The engine receives a
signature, a degree and a library of seven earlier integer statements
with their proofs. It fits the target curve and searches for a
smaller degree with the same signature. The earlier trace must cover
the largest integer trace removed from the target. Replay checks the
entire earlier proof before using strict increase with degree. This
path disables the logarithm bound on the target. The earlier proof
can have its own bound.

| Target (h,d) | Earlier degree | Earlier trace |
|---|---:|---:|
| (2,11) | 7 | 254 |
| (4,13) | 11 | 39202 |

[Both proofs](cubic_transfer_proofs.json) replay against the same
[cubic statements](cubic_modular_goals.json). The [four runs](cubic_transfer.json)
gave 0/2 with no library, 2/2 with all seven parents, 0/2 with the
selected parent removed and 0/2 with that parent damaged. Replay
rejected six changes including a valid but insufficient earlier
proof for each case. Direct bounds already solve both. These are
public examples of reuse within a single method. They add no
statements and give no evidence of a speed gain.

## One search for all three root types

Run `python3 tools/v9/modular_survey.py`. The isolated Rust search
receives no statements. It fits each curve once. After integer
division it tests whether the remaining coefficients are nonnegative.
If so, it tries the integer method. Otherwise it removes repeated
factors and chooses by degree. A remaining degree above three
triggers the outer root search.

The [24 inputs](modular_survey.json) gave 15 fits. Seven used the
integer rule, five used a direct quadratic factor, one used an outer
quadratic factor and two used cubic factors. All 15 outputs matched
earlier statements exactly and passed separate replay against them.
Nine inputs failed to fit. The driver checks for duplicates by
signature and monic minimal polynomial of the positive trace.
It does not identify transformations across different signatures.
All 15 share a proof method. Four already appear in the catalog.

## Predict finite fits

Run `python3 tools/v9/modular_fit_study.py`. The Rust search tests
all 32 subsets of five conditions. Degree d can be prime, coprime
to K, squarefree, odd or nonsquare. A subset predicts a fit if all
its conditions hold. Keep every shortest subset that agrees with
all prior observations. Freeze these choices before each batch.
The driver independently recomputes the predictions.

The [first 24 observations](modular_fit_study.json) left three
pairs. Each required coprimality with K. Their other conditions
were prime, squarefree and nonsquare. Degrees 8, 9, 10, 12, 14 and
15 gave 18 failures. The three pairs made 0, 4 and 5 errors.
The sole remaining rule predicted all 15 fits or failures at
degrees 16 through 20. All three signatures fit at 17 and 19.
The other nine attempts failed. A fixed prime test also predicts
all 15, since primes above three are coprime to 16, 27 and 64.

A fit checks only the finite series through order (d+1)²+7,
integral coefficients, symmetry and the trace calculation.
The six larger fits have no accepted proof. This is a development
test on related inputs. It cannot establish a rule for all degrees.

## Cost of the fit prediction

Run `python3 tools/v9/modular_fit_trial.py`. The driver rotates
the three policies over the same 15 development inputs. The learned
policy receives the preceding 42 observations. It selects the
shortest consistent rule again in each run. The other policies get
no history. Times include startup and rule selection. They exclude
the cost of collecting history, proof search and replay.

| Policy | Fits attempted | Fits recovered | Median CPU | CPU range |
|---|---:|---:|---:|---:|
| All degrees | 15 | 6 | 11.153 s | 11.097–11.255 s |
| Prime degree | 6 | 6 | 2.793 s | 2.738–4.360 s |
| Learned pair | 6 | 6 | 4.308 s | 3.673–4.382 s |

[All nine runs](modular_fit_trial.json) recovered the same six fits.
The learned rule and the fixed prime test selected exactly the same
inputs. Their timing ranges overlap. Both saved work compared with
trying all degrees. The experiment gives no evidence of an advantage
over the fixed prime test. Keep this predictor out of proof acceptance.

## Degrees 17 and 19

Run `python3 tools/v9/high_modular.py` after the release build.
The search receives only a signature and a degree. Each of the six
fits from the prediction study gave one simple factor after integer
and repeated factors were removed. The [result file](high_modular.json)
stores the trace polynomial, offset and squared scale for each series.

| h | d | Trace degree | Largest coefficient in bits | Fit CPU | Replay CPU |
|---|---|---:|---:|---:|---:|
| 2 | 17 | 4 | 103 | 0.57 s | 5.05 s |
| 3 | 17 | 3 | 142 | 0.54 s | 5.91 s |
| 4 | 17 | 2 | 184 | 0.57 s | 7.30 s |
| 2 | 19 | 3 | 119 | 0.89 s | 8.10 s |
| 3 | 19 | 2 | 161 | 0.97 s | 8.42 s |
| 4 | 19 | 3 | 213 | 1.03 s | 11.03 s |

[CPU measurements](high_modular_cpu.json) cover one run with three
workers. Each replay uses a separate process. The time excludes
mutations and interval checks. All six proofs passed. All 63 changed
statements or proofs failed. For each case the two rational intervals
overlap and their combined width is below 10⁻⁵⁰.

Replay files by type with the following commands.

```sh
for kind in quadratic cubic quartic
do
    mode="${kind}_modular"
    target/release/examples/v8_replay "$mode" \
        "tools/v9/high_${mode}_goals.json" "tools/v9/high_${mode}_proofs.json"
done
```

### The fourth-degree case

Use the same series as for [quadratic traces](#a-quadratic-equation-for-the-trace).
Coordinates now use 1,T,T²,T³. For signature 2 and degree 17 the trace
is the unique positive root of

    T⁴ − 26376 T³ − 209384 T² − 943136 T − 1259504 = 0.

The coefficient list starts with the constant on the right when
T⁴ is alone on the left. As in the cubic case the right side divided
by T⁴ decreases from infinity to zero. The polynomial has no monic
linear or quadratic divisor modulo 3. Gauss's lemma therefore gives
irreducibility over the rationals. The checker tries small primes and
requires at least one to exclude both divisor degrees. It checks
the derivative identities modulo X⁴ F(X+1/X) and the scale modulo F.
The same conjugation argument proves that the slope is nonzero.

For the two larger degrees the checker limits curve coefficients to
224 bits. It uses π>3.14, since Machin's formula and the alternating
arctangent series give π>16(1/5−1/375)−4/239>3.14. It keeps the
bound log 2 < 0.694. It also tries B=2^j−1 up to j=22 to avoid
rounding B+1 to the next power of two. The smaller degrees keep
their earlier estimates. The proof still uses the analytic identities
described above.

### Earlier work on these cases

[Table 7, N=17](https://arxiv.org/pdf/2602.09352#page=45) cites
Aldawoud (2012). [Table 9, N=19](https://arxiv.org/pdf/2602.09352#page=47)
cites Chan and Liaw (2000) and Aldawoud (2012).
The [exact comparison](modular_sources.py) matches the two rates and
offsets after normalization. The other four use the same known
[general construction](https://arxiv.org/pdf/2602.09352#page=7).
Searches using each set of integer polynomial coefficients did not
locate exact matches for the cubic and quartic forms. This search
cannot detect every change of variable. We claim no priority.

## Polynomial replay cost

The verifier now accumulates products in a rectangular array.
For division by a monic polynomial in Y, it processes each row in
decreasing Y degree. If the dividend has X degree w and the divisor
has X degree m, a nonzero quotient cannot have X degree above w−m.
The checker rejects such a term before writing outside the array.
This follows from degree addition over the integral domain Z[Y].

The Rust test `dense_arithmetic_matches_sparse_reference` compares
54 products and 162 divisions with separate dictionary arithmetic.
Inputs include empty products, cancellation, changed constants and
terms outside the quotient degree bound. All comparisons passed.

[Four alternating runs](modular_polynomial_cpu.json) on the two
original cubic proofs gave median CPU times of 4.146 s with the
previous dictionary code and 2.713 s with the array. All replays
passed. These are measurements of two local release builds. The
earlier binary is not part of the portable evidence. The differential
test remains reproducible from the current code.
