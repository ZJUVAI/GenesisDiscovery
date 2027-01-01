# Rational quotients of powers

## Study 180. Apply the fitted trace rule to quadratic numbers

Given two nonzero numbers X and Y in the same real quadratic field,
can X^m / Y^n be rational for positive integers m and n? A field here
consists of numbers a + b√D with rational a,b and positive nonsquare
rational D. Write X' for a − b√D. Set x = X/X' and y = Y/Y'.
A quotient is rational exactly when x^m = y^n. We ask for equality
at some exponents. Every positive answer must supply exponents.

The [input generator](trace_pairs.py) uses D = 2, 3, 5, 6, 7 and 10.
It includes powers of one base, conjugates, multiplication by numbers
with norm ±1 and pairs chosen by their trace denominators. The norm
of X is XX'. Remove rational scaling and exchange of the two inputs.
These public controls share algebraic structure. They give no separate
credit for independent theorem families.

Fit the recurrence on [trial 15](CENTRAL.md#study-179-fit-a-recurrence-and-verify-each-exclusion).
Use it to check unequal prime support of the denominators of
x+1/x and y+1/y. Separately form both sequences of powers up to 32
by integer multiplication. Compare coordinate pairs up to rational scale.

Of 1,405 pairs, 263 matched and 676 had a verified exclusion. No match
was excluded. This left 466 unknown. Equal denominators accounted
for 318, different denominators with a common factor for 70, unit
multiples for 48 and opposite directions for 30. The labels refer
to how we chose each pair, so the mathematical properties can overlap.
Run `python3 -I tools/v9/trace_pairs.py` to check the
[baseline](trace_pairs.json.gz). Repeat discovery with
`python3 tools/v9/trace_pairs.py --generate`.

## Study 181. Decide the remaining powers

For X = a+b√D, the sign of ab indicates whether |x| is greater
than, equal to or less than one. Different signs preclude a match.
If both are zero, squaring removes both signs.

Let A and B be the positive reduced denominators of the two traces.
By the [trace recurrence](CENTRAL.md#study-179-fit-a-recurrence-and-verify-each-exclusion),
every match requires A^m = B^n. When A,B > 1 this fixes m/n.
In lowest terms, m is at most the bit length of B and n is at most
the bit length of A. To see this, take the orders at any prime
dividing A. If powers agree, the prime divides B and m/n is the
ratio of the two orders in reverse order.

The [search](../../crates/discover/src/generalize/series_product/trace.rs)
merges the two increasing sequences of denominator powers up to these
bounds. The [verifier](../../crates/verify/src/series_product/trace.rs)
uses a different test for a failure. Suppose A > B > 1. Then n > m.
The rational number A/B has an integer mth power, so it is an integer.
If B does not divide A, equality is impossible. Otherwise replace A
by A/B. The new equation uses m and n−m. Exchange the two sides
when necessary. Each division decreases the larger integer. If
exactly one denominator is one, no powers can agree.

For a possible pair m,n, check the powers themselves. If the signs of
x^m and y^n differ, double both exponents. If x^(2m) differs from
y^(2n), no multiple of this ratio can work. Indeed two distinct
positive real numbers keep their order on raising to any positive
integer power. A positive certificate needs only an exact check that
the two powers of X and Y are proportional over the rationals.
The verifier uses repeated squaring and integer cross multiplication.

### When both traces are integers

Suppose both magnitudes exceed one. If both are smaller, take their
reciprocals first. Put u and v equal to these positive magnitudes.
The traces u+1/u and v+1/v are integers. If u > v > 1, then u/v
also has integer trace. Its trace and the trace of uv are rational
by conjugation. Their sum is the product of the two original traces.
Their product is the sum of the squares of the original traces minus
four. Thus both are rational roots of a monic integer polynomial,
so they are integers.

Replace the larger value by the quotient. The sum of the two positive
integer traces strictly decreases until the two values coincide.
Undo the steps to obtain u and v as positive powers of one value w.
Since w+1/w is an integer at least three, w > 2. Each exponent is
bounded by the bit length of its trace. The search compares the
integer traces of powers until they agree. Direct replay of the
resulting exponents suffices even without trusting this termination
argument. Inputs outside the arithmetic caps can remain unknown.

### Results

The [replay driver](trace_decisions.py) checks every decision and
also multiplies the positive powers directly in Python. The verifier
accepted 263 matches, 676 exclusions by a factor, 435 by the forced
power ratio, 30 by direction and one by incompatible denominator
powers. These cover all 1,405 original pairs. Eighteen additional
controls with exponents above 32 all matched. Each decision type
rejected a damaged certificate. These results are controls for the
general rule. They do not count as distinct theorem families.

Run `python3 -I tools/v9/trace_decisions.py` to check the
[decisions](trace_decisions.json.gz). Run
`python3 tools/v9/trace_decisions.py --generate` to repeat the search.

## Study 182. Search across different logarithm inputs

For each reduced t = a/b between zero and one with b ≤ 64, write
a²+b² = h²D with D squarefree. Exclude D = 1. The two [logarithm
arguments](CENTRAL.md) are proportional to b+h√D and a+h√D.
Compare all pairs with a common D and distinct t. The engine receives
only D and the two coordinate pairs, in shuffled order.

All [2,188 pairs](trace_series.json.gz) passed replay. There were
14 matches, 2,036 exclusions by factors, 124 by the forced ratio and
14 by incompatible denominator powers. All matched exponents were
odd. The unordered exponent pair (1,3) occurred five times, (3,5)
twice and seven other pairs once each. The largest exponent was nine.
This is evidence about the two arguments, before testing a general
series formula. Run `python3 -I tools/v9/trace_series.py` to replay,
or `python3 tools/v9/trace_series.py --generate` to repeat discovery.

## Study 183. Fit a rule for all odd powers

Write F(x) = x + √(1+x²). For x > 0 and x ≠ 1 define c(x) = 1
below 1 and c(x) = 2x above 1. Then L(x) = log(F(x)/c(x)) is
log V(x) below 1 and log U(1/x) above 1. The [series proof](CENTRAL.md)
gives L as −(B+C)/x below 1 and −A/2 above 1 at the respective inputs.

The [search](../../crates/discover/src/generalize/series_product/odd.rs)
used the five matches with largest exponent three. It recovered a
common parameter r for each pair as described below. It expanded
F(r) to powers 1, 3, 5 and 7. The prescribed form allowed a linear
start, a cubic second term, a quadratic multiplier and a constant
coefficient on the preceding term. Exact linear systems gave

    P₁(r) = r
    P₃(r) = 3r + 4r³
    Pⱼ₊₂(r) = (2 + 4r²) Pⱼ(r) − Pⱼ₋₂(r).

Set z = F(r). The [verifier](../../crates/verify/src/series_product/odd.rs)
substitutes r = (z − 1/z)/2. It checks both starts against
(zʲ − z⁻ʲ)/2 and the multiplier against z² + z⁻². Multiplication by
z³ gives polynomials of degree at most six. Seven distinct exact
checks prove each identity. Multiplication of the two powers by the
multiplier and subtraction of the preceding term proves the induction
step. Hence F(Pⱼ(r)) = zʲ for every positive odd j.

For positive odd m,n take x = Pₙ(r), y = Pₘ(r). For r > 0 with
x,y ≠ 1 we obtain

    m L(x) − n L(y) = log(c(y)ⁿ / c(x)ᵐ).

For example r = 1/3 gives 3 log V(1/3) − log U(27/31) = log(62/27).
Rust checks the power rule and each rational specialization through
exponent 63 within its size limits. The analytic argument is written.
The fitted rule recovered all nine other matches in the public sample.

### Why the rule covers these pairs

Suppose x,y are positive rationals in the sense above, and F(x), F(y)
belong to the same real quadratic field with irrational radicals.
Conjugation changes each F to −1/F. Thus a positive rational quotient
F(x)ᵐ/F(y)ⁿ has square (−1)^(m−n), so it equals one. Divide the powers
by their greatest common divisor. Positivity preserves equality.
Taking norms again shows the two reduced powers are odd.

Choose integers a,b with an + bm = 1. Then z = F(x)ᵃ F(y)ᵇ satisfies
zⁿ = F(x) and zᵐ = F(y). Thus z > 1. Since a+b is odd, the conjugate
of z is −1/z. Hence r = (z − 1/z)/2 is positive and rational. This
gives the required parameter. This converse is a written proof.

## Study 184. Generate pairs and recover their powers

Use eight rational parameters and six coprime exponent pairs with
largest powers 11 through 21. The [driver](odd_law.py) checks each
argument by a direct binomial expansion. It reconstructs the quadratic
coordinates from the arguments and field. Forward search sees only
those coordinates and the field. All 48 pairs gave the requested
exponents. Refitting from the original five and recovering the new
parameters reproduced every certificate exactly. Six damaged inputs
failed replay. The [records](odd_law.json.gz) give one construction,
with no independent family or priority credit.

Run `python3 -I tools/v9/odd_law.py` to replay the saved evidence.
Run `python3 tools/v9/odd_law.py --generate` to repeat both searches.

## Study 185. Bound the reverse search

The input t equals min(x,1/x). Its reduced denominator is the larger
of the numerator and denominator of x. Call this number the height of x.
For a height limit H, write 2r = u/v in lowest terms. Set

    S₀ = 2, S₁ = u/v, Sⱼ₊₂ = (u/v) Sⱼ₊₁ + Sⱼ.

The roots of the recurrence are z and −1/z. For odd j this gives
Sⱼ = 2Pⱼ(r). For j ≥ 1 the polynomial in u/v is monic with
nonnegative integer coefficients. Thus vʲ Sⱼ is at least uʲ and is
coprime to v. Its value and vʲ do not decrease with j, by the recurrence
after clearing denominators. If the height of Pⱼ is at most H,
both numbers are at most 2H. The larger odd exponent is at least three.
It follows that max(u,v)³ ≤ 2H. Stop when either bound fails.
Skip square radicals, unit arguments, reciprocal pairs and exponents
with a common factor. The [search](../../crates/discover/src/generalize/series_product/odd.rs)
reports an error if the certificate budget runs out.

At H = 128 direct search decided 11,552 pairs. The [two lists](odd_enumerate.json.gz)
had the same 23 matches, nine beyond H = 64. In four alternating runs,
[median CPU](odd_enumerate.json) was 918.862 ms for direct search and
28.136 ms for generation, a factor of 32.66. The task was to list
positive matches. Both times include fitting, process costs and positive
proof replay. The direct arm received precomputed pairs. The reverse
arm received five earlier matches and the bound. Direct search also
produced negative witnesses. Their replay ran outside the timed region.
The bound came from a written argument. This measures reuse within one
construction. It does not measure independent transfer.

## Study 186. Check that no match is missing

The [independent verifier](../../crates/verify/src/series_product/odd.rs)
checks each proof. It then constructs an expected list using only integers
until it needs a reduced fraction. For each admissible u,v it starts
with A₀ = 2 and A₁ = u. It uses Aⱼ₊₂ = u Aⱼ₊₁ + v² Aⱼ. At odd indices
the argument is Aⱼ/(2vʲ). The checker removes each required pair and
its reduced powers from the supplied set. A duplicate, a missing pair
or an unused entry fails the check. This uses the written converse and
height bound above. The verifier and search have separate implementations.

| Maximum denominator | Pairs | Distinct r | Largest power |
|---|---:|---:|---:|
| 128 | 23 | 14 | 9 |
| 4,096 | 188 | 133 | 17 |
| 65,536 | 1,025 | 858 | 23 |

All [three lists](odd_cover.json.gz) passed. The checker rejected a
deletion, a duplicate and two wrong limits. At 128, direct search and
replay of all 11,552 decisions took 1,439.819 ms [median CPU](odd_cover.json).
Generation and complete list replay took 29.445 ms. This is a factor
of 48.90 over four alternating runs. The inputs follow study 185.
One method emits each exclusion. The other certifies a complete list.
The 1,025 examples share a rule. They do not count toward the target
of 1,000 distinct formulas.

Run `python3 -I tools/v9/odd_enumerate.py` and
`python3 -I tools/v9/odd_cover.py` for replay. Use `--generate`
with each script to repeat discovery and timings in that order.

## Study 187. Identify the polynomial rule

The [Dickson polynomial equation](https://encyclopediaofmath.org/wiki/Dickson_polynomial)
gives Dⱼ(z+a/z,a) = zʲ + aʲ/zʲ. Setting a = −1 gives exactly Sⱼ
above, including even indices. Thus 2Pⱼ(r) = Dⱼ(2r,−1) for odd j.
The fitted polynomial rule is known. This source check covers the
algebraic rule only. It does not establish priority for the combined
series, the converse or the enumeration method.
