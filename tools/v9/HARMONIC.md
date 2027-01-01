# Harmonic weights in the series catalog

The [search](../../crates/discover/src/generalize/harmonic.rs) uses four
methods and two extensions of [two-index cancellation](WZ.md#harmonic-corrections).
The [independent checker](../../crates/verify/src/harmonic.rs)
checks rational coefficients of the identities below. The analytic
justification is written here. The checker does not formalize limits,
integration or Fourier analysis. It has no table of catalog answers.
The [source check](../../crates/verify/examples/v8_replay/source.rs)
separately reconstructs the input and output from the frozen row.

Write H(n) for the sum of 1/j and H₂(n) for the sum of 1/j² from
j = 1 through n. Both vanish at zero. All sums start at 1.
The four input weights multiply 1/n, H(n), H(2n), H₂(n), in order.
For the trilogarithm method the first slot holds 1/n².

## Parity and harmonic sums

For r = 1, 2 consider the sum of Hᵣ(n) xⁿ/n at x = 1/2. Its derivative
is Liᵣ(x)/(x(1−x)), where Liᵣ(x) is the sum of xⁿ/nʳ. Substitute
x = u/(1+u). The differential factor becomes du/u. Then

```text
Li₁(x) = log(1+u)
Li₂(x) = −Li₂(−u) − log²(1+u)/2.
```

Differentiate the second equation and use the first. Both sides
vanish at zero. Integrating to u = 1 gives ζ(2)/2 for r = 1 and
3ζ(3)/4 − A for r = 2. Here Z, A, B and C sum 1/(n²m) over n > m ≥ 1,
with signs 1, (−1)ⁿ, (−1)ᵐ and (−1)ⁿ⁺ᵐ respectively.
The square of the log gives A by convolution, since the coefficient
of uⁿ in log²(1+u)/2 is (−1)ⁿ H(n−1)/n. The integrated series
converge absolutely by comparison with (1+log n)/n².

The proof stores multipliers of four equations.

```text
6ζ(2) = π²
Z = ζ(3)
B+C = A − 3ζ(3)/4
Z + 2(A+B+C) = 0.
```

For the first, integrate the imaginary part of −log(1−r exp(2ix))
from 0 to π/2 and let r increase to one. The bounded argument tends
to π/2−x in the interior. The result is the sum over odd 1/n²
equal to π²/8. For the next two, sum 1/(i j (i+j)) over positive
i,j, with sign 1 or (−1)ⁱ. Summing over j first gives H(i)/i²
before the sign. Splitting 1/(ij) as (1/i+1/j)/(i+j) gives 2Z
or B+C. The unsigned sum is finite, so both rearrangements are valid.
For the last equation, Z+A+B+C keeps only even n and m, with factor
four. Scaling both indices by two gives Z/2. The search solves for
the multipliers by exact linear elimination. This covers rows 15 and 16.

## Inverse central binomial sums

Let Cₙ = 4ⁿ/binom(2n,n) and z = sin²θ with 0 < θ < π/2. Split the
weight into

```text
Bₙ + c/n,    Bₙ = a(2H(2n)−H(n)) + b H(n−1).
```

The checker matches each of the three input coefficients. Define
T = sum Cₙ zⁿ/n, U = sum Cₙ Bₙ zⁿ/n and D = z d/dz.
The coefficient ratio Cₙ(n−1/2)/n = Cₙ₋₁ gives

```text
((1−z)D−1/2) T = z
((1−z)D−1/2) U = (a+bz) T.
```

For the second equality B₁ = 2a. For n ≥ 2 the difference Bₙ−Bₙ₋₁
is 2a/(2n−1) + b/(n−1). The ratio test permits all differentiations
and integrations inside the unit disk. Since D = tan(θ) d/dθ / 2,
the first equation gives T = 2θ tan θ. Integration of T against dz/z
gives 2θ². For the second equation set

```text
K(x) = a log(2 sin x) − (a+b) log(2 cos x).
(U/tan θ)' = 4θ K'(θ).
U = 4 tan θ [θ K(θ) − integral from 0 to θ of K(x) dx].
```

The integration constants vanish at zero, including the limit of
θ log θ. At θ = π/4 the sine and cosine log integrals are −G/2
and G/2, where G is the alternating sum of 1/(2j+1)² from j = 0.
Thus U = −b π log(2)/2 + 2(2a+b)G. At power 1 add c π²/8.
At power 0 use DU + cT = U + (2a+b+c)π/2. These rules cover
31, 142, 147 and 148.

## Removing the remaining Fourier sums

At power 2 integrate U + 2cθ² against dz/z. Integration by parts gives

```text
4cθ² log(2 sin θ) − 8 integral from 0 to θ of
    [(θ−2x) K(x) + c x log(2 sin x)] dx.
```

The first term vanishes when c = 0 or θ = π/6. The checker requires
this condition. Put uₘ = a − (a+b)(−1)ᵐ. The Fourier series of K is
the sum of −uₘ cos(2mx)/m. It follows from the real parts of the
logarithm series at ±r exp(2ix) as r increases to one. For r ≥ 1/2,
the sine log is bounded in absolute value by a constant plus |log x|
on the interval. The cosine log is bounded for θ ≤ π/3. This justifies
the limit under the integral. The integrated sums converge absolutely.

Integrating each cosine gives

```text
4θ sum (c−uₘ) sin(2mθ)/m²
+ 2 sum (2uₘ−c) (1−cos(2mθ))/m³.
```

At θ = π/k for k in {3,4,6}, the normalized sine sin(2mθ)/sin(2θ)
and cosine are rational and repeat after 12 steps. The checker verifies
the angle from z, uses angle addition, and checks the return to (1,0).
The search uses a separate second-order recurrence. For each periodic
list f and integer h ≥ 2 the following sequence sums to zero after
division by mᵖ for p > 1.

```text
f(m) − hᵖ [h divides m] f(m/h).
```

This is a change of index in an absolutely convergent series. The
search solves two linear systems for these lists. The checker requires
h times the list length to divide 12. It verifies the normalized sine
sum cancels and the cosine sum leaves the requested multiple of ζ(3).
This covers rows 32, 42, 149 and 152. The two derivations of row 149
can be compared with the [earlier integral argument](../v7/auto_series/DERIVATION.md).

## Scope

The original parity and angle search tried 34 normalized rows. Ten
passed. The other 24 attempts
do not change evidence levels from other methods. Fifty damaged inputs
or proofs failed. The [full bundle](proofs.json) includes the witnesses.
Use the [replay commands](README.md#independent-replay).

The general methods have prior literature, including
[Davydychev and Kalmykov on inverse binomial sums](https://arxiv.org/abs/hep-th/0303162)
and [Li on alternating Euler sums](https://arxiv.org/abs/1012.5192).
These references do not settle priority for each specialization.
No claim of novelty is made.

## Reverse search

Run `python tools/v9/reverse_harmonic.py` after building v9 and v8_replay.
For each parent proof the engine retains only its index changes h.
It solves the sine and cosine cancellation equations for the unknown
weights and target multiplier together. It removes the auxiliary
coefficients and tests exact linear independence at each z. Replay
checks the [resulting basis](harmonic_basis.json) in a separate process.

| Parent | Allowed factors | Rank at 1/4 | Rank at 1/2 | Rank at 3/4 |
|---|---|---:|---:|---:|
| None | None | 0 | 0 | 0 |
| 149 | 2 | 1 | 1 | 0 |
| 32, 42 or 152 alone | 2, 3 | 2 | 1 | 1 |

The four independent vectors lie in the span of the four catalog
rows at their respective points. This is a test of reuse on related
instances. It gives no new catalog rows and no independent transfer
credit. The zero case disables distribution rules entirely. It is
not a comparison with a full search that has all factors available.

## Negative arguments

Rows 146 and 151 have −1<z<0. Keep Cₙ, Bₙ, T, U and D from
the angle calculation above. The desired sum is

    Σ Cₙ zⁿ [a(2H(2n)−H(n)) + b H(n−1) + c/n] / n.

Set z=−sinh² t, t>0. Then D=(tanh t)d/dt / 2. The same coefficient
recurrences apply inside the unit disk. They give

    T = −2t tanh t,       Σ Cₙ zⁿ/n² = −2t²,
    (U/tanh t)' = −4t K'(t),
    K(t) = a log(2 sinh t) − (a+b) log(2 cosh t).

Indeed the first equation for T follows by substitution and the second
sum by integration against dz/z. In the equation for U, divide by
sinh² t after writing U as tanh t times its quotient. The resulting
derivative involves a coth t − (a+b)tanh t. Both quotients tend to zero
at the origin since the series start with z. Integration by parts gives
U=−4 tanh t times the difference between t K(t) and the integral of
K from zero to t. The term t log t vanishes there.

Put u=exp(−2t) and r=(1−u)/(1+u). The verifier requires 0<u<1 and
4uz=−(1−u)². Write L(v)=Li₂(v), the sum of v^j/j² for j≥1. Then

    K(t) = −bt + a log(1−u) − (a+b) log(1+u).

The derivative of L(±u) with respect to t is 2 log(1∓u). At t=0
the limiting values are π²/6 and −π²/12 by the reciprocal square
identity and separation of the even terms. Thus the desired sum is

    (rb−c) log²(u)/2
    + 2r log(u) [a log(1−u) − (a+b) log(1+u)]
    + 2r [a L(u) − (a+b)L(−u)] − r(3a+b)π²/6.

The [checker](../../crates/verify/src/harmonic/hyperbolic.rs) obtains
a,b,c directly from the three weights. It factors the positive rational
logarithm arguments into primes. It accepts exact cancellation of all
formal terms after subtracting a linear combination of these zeros.

| Rule | Expression equal to zero |
|---|---|
| Reflection | L(v)+L(1−v)+log(v)log(1−v)−π²/6 |
| Landen | L(v)+L(−v/(1−v))+log²(1−v)/2 |
| Duplication | L(v)+L(−v)−L(v²)/2 |

Here 0<v<1. Landen also requires v≤1/2 so all arguments stay in
[−1,1]. Reflection and Landen follow by differentiation using
L'(v)=−log(1−v)/v and taking the limit at zero. Duplication follows
by adding the series. Continuity at ±1 follows by absolute convergence.
The analytic steps are written here. Rust checks the domain, exact
change of variables and cancellation. It makes no independence
assumption about the logarithms.

### Search and reverse test

The [search](../../crates/discover/src/generalize/harmonic/hyperbolic.rs)
tries reduced fractions u with denominator up to 32. It builds
libraries of the three rules with argument denominators up to six.
A rational linear system supplies the multipliers. The replay tool
compares all input fields with the frozen source before accepting a
catalog entry. The forward run tested 34 normalized goals. Twelve
passed including the earlier ten. All 60 mutations failed.

| Row | z | u | (a,b,c) | Coefficient of π² | Reduction |
|---|---|---|---|---|---|
| 146 | −1/8 | 1/2 | (3/2,−3/2,1/2) | −1/12 | Half of reflection at 1/2 |
| 151 | −1/3 | 1/3 | (4,−2,1) | −1/2 | −2 Landen at 1/4, 4 Landen at 1/3, 2 reflection at 1/2 and −4 duplication at 1/2 |

The [reverse test](hyperbolic_reverse.py) supplies only a denominator
limit of 16 to an isolated Rust process. The algorithm fixes the
right side to π². It solves for the three weights and all relation
multipliers together. It checks each candidate before comparing with
the catalog. The [two results](hyperbolic_reverse.json) reproduce
both rows up to scaling. This search takes one solution per argument.
It does not classify all solutions. These public examples influenced
the choice of method. They provide no independent holdout credit.

[Davydychev and Kalmykov, equations 2.19 and 2.20](https://arxiv.org/pdf/hep-th/0303162#page=6)
give related inverse binomial sums with harmonic weights. That precedent
covers the general subject. This comparison leaves priority for the
two exact specializations open.

### Transfer from a different proof

Run `python3 tools/v9/hyperbolic_transfer.py` for the [comparison](hyperbolic_transfer.json).
First replay the inverse binomial proof for row 133. A damaged
parent failed. Its witness uses reflection and Landen. The new search
uses these rule types at rational arguments. It receives no harmonic
catalog rows. The choice of the hyperbolic substitution and the π²
target was made during development.

| Enabled operations | Recovered catalog rows |
|---|---|
| None | None |
| Reflection and Landen from the parent | 146 |
| Landen and duplication | None |
| Reflection and duplication | 146 |
| All three | 146 and 151 |

The experiment tried 66 admissible rational values of u with
denominators up to 16. A miss applies only to the tested library.
For the full library, one policy eliminates all columns from scratch
at each argument. The other reduces the rule columns to echelon form
once. It removes their pivots from the four columns for the three
weights and the target. For every hit it reconstructs the witness with
the original rules. The verifier checks this witness independently.
Both policies returned the same normalized statements. Four runs
alternating the order gave median CPU times of 177.95 and 62.33 ms,
including parent replay, process startup and independent result replay.
These figures measure this reverse search on a public construction.

## Row 50

Put Cₙ = 4ⁿ/binom(2n,n), Sₖ = Σ Cₙ zⁿ/nᵏ and D = z d/dz.
Take z = −sinh² t in (−1,0). Write r = tanh t, u = exp(−2t)
and ℓ = log u. Thus 4uz = −(1−u)². The earlier angle formula
gives S₂ = −2t². Put V = Σ Cₙ zⁿ H₂(n−1)/n. The ratio
(n−1/2)Cₙ = n Cₙ₋₁ and the increment of H₂ give

    ((1−z)D − 1/2)V = z S₂.

The left side is (sinh² t)/2 times the derivative of V/r.
Hence (V/r)' = 4t². The series starts at n = 2, so V/r tends
to zero at t = 0. This gives V = 4rt³/3 = −rℓ³/6.
Integrate D S₃ = S₂ to get

    S₃ = −4 ∫₀ᵗ y² coth y dy
       = ℓ³/6 − ℓ² log(1−u) − 2ℓ Li₂(u) + 2 Li₃(u) − 2ζ(3).

Differentiate the last line using d Liₖ(u)/du = Liₖ₋₁(u)/u.
The value tends to zero as u tends to 1. Absolute convergence
on compact subsets of |z| < 1 permits the series operations.

The [checker](../../crates/verify/src/harmonic/trilog.rs) uses the
following identity for 0 < x ≤ 1/2. Put h = log(1−x).

    Li₃(x) + Li₃(1−x) + Li₃(−x/(1−x))
        = ζ(3) + π² h/6 − log(x) h²/2 + h³/6.

The derivatives agree by reflection and the Landen identity above.
Both sides tend to ζ(3) at zero. Separating even terms gives
Li₃(x)+Li₃(−x) = Li₃(x²)/4 and Li₃(−1) = −3ζ(3)/4.
The checker can also multiply a dilogarithm identity by a logarithm.
It factors rational arguments into primes and checks each coefficient.

At u = 1/2 these rules give S₃ = −ζ(3)/4 + log³(2)/6 and
V = log³(2)/18. Since H₂(n) = H₂(n−1)+1/n², the sum is

    Σ Cₙ (−1/8)ⁿ (4/n² − 3 H₂(n))/n = S₃ − 3V = −ζ(3)/4.

[Reverse search](trilog_reverse.json) fixed the target ζ(3) and
the two weight types. It tried 66 rational values of u with denominator
at most 16 and −1 < z < 0. It recovered z = −1/8 and weights
−16 and 12 for a unit target. The source comparison came after replay.
The exact publication history of this sum remains open.

## One equation for all orders

The [search](../../crates/discover/src/generalize/harmonic/parameter.rs)
fits four coefficients at n = 0 through 4 with L = 1 and 2.
For positive rational b, let (b)ₙ = b(b+1)…(b+n−1). Use

    Y = 1 + L Σ (n!/(b)ₙ) zⁿ/nˢ ∏_{1≤j<n}(1 + L/jᵉ),
    (Az + Bz²) Y'' + (C + Dz) Y' = L Y.

The [verifier](../../crates/verify/src/harmonic/parameter.rs) requires
C = b at n = 0. The identity for n ≥ 1 after clearing denominators is

    (nA+C)(n+1)² nˢ (nᵉ+L) = [L−Bn(n−1)−Dn](n+b)(n+1)ˢ nᵉ.

Both sides have degree at most s+e+3 in n and at most one in L.
Testing s+e+4 distinct indices at L = 0 and 1 suffices. This argument
also covers zeros of the product. On bounded sets of L the product
has magnitude at most exp(|L| H(n)). The factorial ratio grows at
most as a power of n by the gamma ratio asymptotic. Thus the series
converges locally uniformly for |z| < 1. We can extract powers of L.

[Six cases](harmonic_ode.json) passed among five shifts, 1 ≤ s ≤ 4
and 1 ≤ e ≤ 6. The coefficient of L forces s = e by the order
of the zero at n = 0. The remaining equation is
(An+b)(n+1)² = (n+b)(n+1)ˢ. The constant term then requires
nˢ = −Bn(n−1)−Dn. Thus s ≤ 2. For s = 1 we must have b = 1,
A = B = 0 and D = −1. This gives Y = (1−z)^(−L).
For s = 2 all b work with A = 1 and B = D = −1.

Only b = 1/2 in the second case removes the first derivative under
z = sin² t or z = −sinh² t. The chain rule gives Yₜₜ = ±4 L Y
with Y(0) = 1 and Yₜ(0) = 0. Use the positive sign for sin² t
on 0 ≤ t < π/2 and the negative sign for −sinh² t with |z| < 1.
Let Eⱼ(n) be the sum of all products of j distinct elements of
{1/i² for 1 ≤ i < n}. Set E₀(n) = 1. For any integer k ≥ 1,
the coefficient of Lᵏ gives

    Σ Cₙ zⁿ Eₖ₋₁(n)/n² = (±4)ᵏ t^(2k)/(2k)!.

Apply z d/dz at k = 2 on the negative branch to recover V above.
This derivation is separate from the row certificate. The angle
identity is known from [DLMF 15.4.12](https://dlmf.nist.gov/15.4.E12)
with a² = −L. A direct product recurrence and powers of the earlier
square series agreed for n = 1 through 80 and k = 1 through 12.
These 960 comparisons include zeros. They count as checks only.

### Transfer to other shifts

The Rust search reads two checked equations with equal s and e.
It fits a line in b for each coefficient. It rejects identical shifts.
After substitution the cleared identity has degree at most two in b.
The verifier checks the full identity at b = 1, 2 and 3. This proves
the parameter law for all positive shifts. The angle condition still
requires a separate check.

[The comparison](harmonic_transfer.json) used parents 1/3 and 1/2.
The 100 test shifts were i/101 for 1 ≤ i ≤ 100. Fitting all equations
again and applying the learned law gave identical witnesses.
Each method replayed all 100 witnesses. Reuse also paid for checking
the parents, fitting the law, checking the law and evaluating it.
Both methods started with the training results available. Each time
includes the driver and its children. The order alternated over eight
pairs. Median CPU was 69.554 ms for fitting and 30.2495 ms for reuse.
These shifts belong to one family. The test measures a local speed gain.

### Two derivatives for three open sums

Take the coefficient of L in the second-order family. Add a numerator
shift p. For b > 0 and p near zero define

    F = Σ fₙ zⁿ,    fₙ = (1+p)ₙ₋₁ / [n (b)ₙ].
    f₁ = 1/b,       n(n+b−1) fₙ = (n−1)(n−1+p) fₙ₋₁  for n ≥ 2.

At p = 0 and b = 1/2 the coefficient is Cₙ/n². The logarithmic
derivative with respect to p is H(n−1). The logarithmic derivative
with respect to b is H(n)−2H(2n). Both follow by differentiating
the finite products. The ratio tends to one uniformly near the two
shifts. Thus the derivatives converge locally uniformly for |z| < 1.

Let I divide the coefficient at index n by n. This is integration
from zero against dz/z. The three columns are I F, ∂F/∂p and ∂F/∂b
at the given shifts. Combine the columns before applying I again.

| Row | I F | ∂F/∂p | ∂F/∂b | Further applications of I |
|---|---:|---:|---:|---:|
| 44 | 9/2 | 9/2 | −1/2 | 1 |
| 56 | 17/2 | 5/2 | −5/2 | 1 |
| 144 | 3/2 | −1/2 | −1/2 | 2 |

[The pilot](harmonic_tangent.json) fits the first three terms.
It computes the columns by differentiating the recurrence. It compares
them with the source terms from direct binomial and harmonic sums.
All 291 later terms agree. This is a check of the series coefficients.
This step gave no endpoint proofs. Later work proved rows 44, 56 and [144](WZ.md#cubic-corrections-and-row-144). At z = −1/4 the previous
substitution gives u = (3−√5)/2. The rational argument search excludes it.

## A square at a quadratic argument

Let z = −sinh² t with −1 < z < 0. Put r = tanh t and D = z d/dz.
Define two integrals from zero to t.

    F = ∫ y coth(y) dy,        G = ∫ y tanh(y) dy.

Let S sum Cₙ zⁿ [v/n + h H(n) + j H(2n)] / n³. Write a = j/2,
b = h+a and c = v+b. The earlier negative argument calculation gives

    D²S = −4a r F + 4(a+b) r G − 2c t².

Since D = (r/2) d/dt, we have D F = t/2 and D² F = r/4.
Thus D²(F²) = (t²+r F)/2. The [search](../../crates/discover/src/generalize/harmonic/square.rs)
matches the three coefficients. It recovers (v,h,j) = (−3/8,1/4,−1/4).
Both S and F² vanish at zero. A solution of D²Y = 0 is constant
plus a multiple of log(−z). The limit at zero forces both constants
to vanish. This proves S = F² throughout the negative interval.

Set u = exp(−2t). Integrating coth y = 1 + 2/(exp(2y)−1) gives

    F = t²/2 + t log(1−u) + π²/12 − Li₂(u)/2.

Differentiation verifies the formula. The limit at zero is zero.
Omitting the logarithm in the first attempt gave no match.

The [checker](../../crates/verify/src/harmonic/square.rs) uses the
positive root of x² + m x = 1. It represents numbers as a+b x.
The search tries 1 ≤ m ≤ 4 and 1 ≤ k ≤ 16. It takes u = xᵏ
and requires z = (2−u−1/u)/4 to be rational and in (−1,0).
It checks 1−u = xʲ before replacing logarithms by multiples of log x.
Of these 64 inputs only m = 1 and k = 2 pass the argument test.

For x = (√5−1)/2 we have 1−x = x². Reflection at x²,
Landen at x² and duplication at x give

    Li₂(x²) = π²/15 − log² x,      F = π²/20.

[The run](harmonic_square.json) found one solution. All seven proper
subsets of the three rules failed in this search. The source comparison
came after the search. The difference of rows 44 and 56 is 16 S,
so it equals π⁴/25. Rust checks both source rows and the scaled proof.
This identity alone cannot give either individual value.
