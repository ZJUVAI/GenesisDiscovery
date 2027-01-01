# Two ways to sum the same alternating series

## Study 159. Select the starting series

Write G for Catalan's constant. The difference of the sums of
1/(k+x)² at x = 1/4 and 3/4 is 16G by separation of even and odd
indices. The [ordinary rule](SHIFTED_WZ.md#study-155-a-signed-recurrence-for-reciprocal-squares)
at either shift has consecutive ratio tending to −1/4. Its two
terms at index n differ in magnitude by a factor of order √n,
from the ratio of the two rising factorials. Subtraction leaves
the same limiting ratio. This direct pairing cannot give 16/27.

[Guillera, Example 50](https://arxiv.org/pdf/1611.04385#page=5)
gives the route to the known Chu and Zhang formula. The printed
start Φ(3/2,1,1,1) and the displayed U use different second arguments.
Also the definition on page 1 gives B(a,b,c,d,0) = a.
We used the stated start and the slopes 3,0,2,2. We fitted both
multipliers and normalizations. We did not use the printed boundary
as a proof. The [earlier source review](../v7/auto_series/REVIEW.md)
also records the 2014 precedent. No priority claim follows here.

## Study 160. Fit and verify both paths

Take a real shift z ≥ 0 and an integer m ≥ 0. Set

    a = 3z + 3/2 + m,   b = z + 3/2 + m,   c = 2z + 1.
    B(z,m,k) = (−1)^k k! (c)ₖ² / ((a)ₖ (b)ₖ²).
    T(z,m,k) = (a+2k) B(z,m,k).
    S(z,m) = sum of T(z,m,k) over k ≥ 0.

Here (x)ₖ is the product of k consecutive factors starting at x.
In both paths the [search](../../crates/discover/src/generalize/dougall.rs)
solves linear equations for H/B and the factor r in

    T(current,k) − r T(next,k) = H(current,k) − H(current,k+1).

It uses z and k from 1 to 5. It also uses m from 0 to 3 on the
first path. Neither the catalog weights nor samples at z = 0 are
used to fit the polynomials. The path shapes were selected by hand.
The [independent check](../../crates/verify/src/dougall.rs) clears
the denominators. The first residual has degree at most four and
the second at most six. The grids 0 through 4 and 0 through 6 in
each variable prove both identities by polynomial interpolation.

### First path

Increase m by one with z fixed. The fit gives

    H/B = k + 2(a−c)
    r = (2c−a−1)(a−c)² / (a b²).

Let L₀ = 1 and Lₘ₊₁ = Lₘ r. Direct multiplication gives

    Lₘ = (−1)^m (1/2−z)ₘ / (3z+3/2)ₘ × ((2z+1)/(2z+2m+1))².

Thus S(z,0) is the sum of Lₘ (2z+2m+1) over m ≥ 0.
At z = 0 this is the defining series for G. At z = j+1/2 for
an integer j ≥ 0 it terminates after index j, because r vanishes.

### Second path

Set m = 0. Increase z by one. The fit gives

    H/B = P(z,k) / ((k+a)(k+a+1))
    P = k³ + (14z+9) k²/2 + (2z+1)(16z+13) k/2
        + (2z+1)²(22z+21)/8
    r = (z+1/2)c²(c+1)² / (a(a+1)(a+2)b²).

Let V₀ = 1 and Vₙ₊₁ = Vₙ r(z+n). Then

    Vₙ = (16/27)^n (z+1)ₙ² / ((z+5/6)ₙ (z+7/6)ₙ)
         × ((2z+1)/(2z+2n+1))².

This expresses the same S(z,0) as the sum over n ≥ 0 of

    Vₙ P(z+n,0) / ((3(z+n)+3/2)(3(z+n)+5/2)).

### Why both limits work

All rising factorials in denominators have positive arguments.
For fixed z,m the ratio of successive absolute T terms is
1 − (z+3m+1/2)/k + O(1/k²). Thus T tends to zero by comparison
with a product of factors 1−δ/k for some δ > 0. Both H terms
also tend to zero since H/B grows at most linearly in k.

The absolute T terms decrease. At m = 0 the denominator of
the absolute ratio minus its numerator is

    (2z+1)k³ + (9z²+12z+15/4)k²
    + (15z³+61z²/2+81z/4+35/8)k
    + 9z⁴+24z³+47z²/2+10z+25/16.

Every coefficient is positive. Increasing m only decreases the ratio
since b and a increase and (a+2k+2)/(a+2k) decreases.
The alternating sum therefore satisfies 0 < S(z,m) ≤ a.

Sum first in k at a fixed step. The first path leaves Lₘ S(z,m).
The absolute value of the rising factorial quotient in Lₘ is at
most one, by comparison of each pair of factors. The residual is
O(1/m). The second path leaves Vₙ S(z+n,0). The ratio of successive
V terms tends to 16/27, so this residual also tends to zero.
No exchange of conditionally convergent infinite sums is necessary.

### Recover the catalog statement

At z = 0 put j = n+1 and use the [catalog product D](../v7/auto_series/CATALOG.md).
The ratio of (16/27)^j / (D(j) j²) to Vₙ is
64(2n+1)² / (3(6n+5)). This follows by cancelling the rising
factorials. For weights u, v and multiple M the verifier checks

    3(6n+5) M P(n,0) = 64(2n+1) a(a+1) ((2n+1)u+v),

where a = 3n+3/2. Both sides have degree at most four.
The search infers u = 11/128 and v = 10/128 at M = 1.
The [source check](../../crates/verify/examples/v8_replay/source.rs)
binds these to row 137 at M = 128. Only that row changed.
The analytic argument justifies this series rule. The Rust verifier
checks the polynomial identities, normalizations and source. The
ordered-field kernel has no additional axiom.

### Checks

Run the following commands from the repository root.

```sh
cargo test --offline --workspace --lib recover_both_paths
cargo build --offline --release -p verify --example v8_replay
python3 -I tools/v9/dougall.py
```

All 26 single coefficient changes failed. The [finite check](dougall.py)
computes the original products on both paths. It checked 1,920 finite
rectangles at ten shifts and both catalog boundaries at zero. Four
terminating shifts gave 2, 40/9, 177/25 and 3373706/184041.
Each value lies in the interval from eight terms of the second path
and its tail bound. These checks use one parameter family.

## Study 161. Reuse the first path for a logarithm

The first polynomial identity uses two independent coordinates.
The inverse map is z = (c−1)/2, m = a−3c/2. It proves a polynomial
identity for all a,c after clearing denominators. We can therefore
change the start. We must check the denominators and limits again.
Use a new real shift t ≥ 0 and integer m ≥ 0. Set

    a = 2t + 3/2 + m,    c = t + 1/2,    b = a+1−c = t+2+m.

Use the same B and T with these values. All denominators are positive.
The first path now has scale

    Lₘ = (−1)^m (3/2)ₘ / (2t+3/2)ₘ × ((t+1)/(t+m+1))².

Its boundary multiplier is 2(t+m+1). At t = 0 the sum is
twice the alternating harmonic series, hence 2 log 2.

For the second path set m = 0. Increase t by one at each step.
The search tries a quadratic in t,k and one denominator factor.
It solves for the polynomial and the remaining linear factor of
the normalization. The result is

    H/B = P(t,k)/(a+k)
    P = k² + (3a−2c)k + a²−c²
    r = (a−c)² c² / (a(a+1)b²)
    Vₙ = (1/4)^n (t+1/2)ₙ² / ((t+3/4)ₙ (t+5/4)ₙ)
         × ((t+1)/(t+n+1))².

The verifier rejects terms of degree three. It checks the cleared
identity of degree at most five on a six by six grid. The same
limit argument applies. At m = 0 the denominator of the absolute
horizontal ratio minus the numerator is

    (4t+5)k³ + (12t²+30t+75/4)k²
    + (12t³+45t²+111t/2+177/8)k
    + 4t⁴+20t³+147t²/4+29t+65/8.

Increasing m decreases that ratio. The coefficient of 1/k in the
ratio is −(2t+5/2+3m). Both horizontal boundary terms tend to zero.
The first residual is O(1/m) since the rising factorial quotient
has magnitude at most one. The second scale ratio tends to 1/4.
Thus the two boundary sums agree for every t ≥ 0.

At t = 0 and j = n+1, the factor A(j)²/(4^j C(j)) divided by Vₙ is
(2n+1)²(n+1)²/(4n+3). With catalog weights u, v on 1/(2j−1)
and 1/(2j−1)², and the outside factor 1/j, the required condition is

    M P(n,0) = (n+1)((2n+1)u+v).

The weights at M = 1 are 3/2 and 1/2. The original row has M = 2.
This is row 130. The [finite check](dougall.py) now also checks this
path at the same ten shifts, for a combined 3,840 rectangles.

### Transfer cost

The cache stores a first path only after a full proof passes replay.
Each subsequent proof contains its own copy of the first path.
A rejected first goal leaves the cache empty. The two signs, target
multiples and source rows still pass through separate checks.
The search in each order received anonymous keys. The two arms
returned exactly the same witnesses in all runs.

| Order | Fresh search | Shared search | Fresh with replay | Shared with replay |
|---|---:|---:|---:|---:|
| 137 then 130 | 148.46 | 106.10 | 161.43 | 119.07 |
| 130 then 137 | 148.60 | 104.91 | 161.00 | 117.81 |

Values are median CPU milliseconds for six runs per arm per order.
We alternated the execution order. The first fit used 100 equations.
Sharing removed one such fit per pair. These are two public cases
with a common derivation. They give no independent test credit.
[Measurements](dougall_cost.json) include process startup. Repeat
with `python3 tools/v9/dougall_transfer.py` after building the release
search and verifier. This replaces the timing file.

## Study 162. Reject incompatible factorial ratios before fitting

The two successful scales have a common form. Allow a rational
multiplier in n and four rising factorials with lengths Cn, Dn,
An and Bn. Put the first two in the numerator and the last two in
the denominator. Use independent starting offsets. Let B = C+D−A.
Allow a negative length by (x)₋ₘ = 1/(x−m)ₘ. Consider only expressions
defined and nonzero for all sufficiently large n. This test includes
both fitted paths. It does not cover every possible Dougall identity.

The limiting ratio is C^C D^D / (A^A B^B), with 0^0 = 1 and the
sign of a negative B retained. A group of length l contributes
|l| equally spaced points modulo one. Count numerator factors with
positive sign and denominator factors with negative sign. Negative
length reverses that sign. The extra rational multiplier contributes
zero net counts to the ratio of consecutive terms. Each factor at
n+1 has a matching factor at n in the same class.

The [Rust search](../../crates/discover/src/generalize/dougall/screen.rs)
tries 1 ≤ A ≤ 48 and 0 ≤ C ≤ D < A. It selects a nonzero residual
count. Some group with that sign must contain the selected point.
One point fixes all the others in the group. Remove the group and
repeat. When all counts vanish, translate any remaining cancelling
groups together to place a point at zero. This covers arbitrary
starting offsets without an offset grid.

The search received 99 anonymous rational product signatures.
The [independent check](dougall_screen.py) enumerates the rates with
exact fractions. All group sizes that pass this step divide 12.
The source offsets are multiples of 1/12. Thus every group connected
by common points to a source offset lies on the same grid. Each
disconnected set must cancel. It can be translated onto the grid.
Full grid enumeration matched all [saved results](dougall_screen.json).

| Row | Rate matches (A,C,D) | Offset match |
|---|---|---|
| 87 | None | None |
| 115 | (2,0,1) | None |
| 130 | (2,1,1) | Yes |
| 136 | (3,2,2) | None |
| 137 | (3,2,2) | Yes |
| 138 | (2,1,1) | None |

The rate left 40 choices on 35 rows. The offset test left 29 choices
on 26 rows. Both controls survived. These are necessary conditions.
There is no claim of impossibility outside this class and slope range.
Run `python3 -I tools/v9/dougall_screen.py` to check the saved report.
Use `python3 tools/v9/dougall_screen.py --generate` to repeat the search.

## Study 163. Allow three rising factorials on each side

Drop the relation between the four lengths. Use up to three
positive integer slopes on each side. Require equal sums of slopes
at most 12. Allow an alternating sign and a rational multiplier.
Do not allow an external exponential factor. This condition matters
for the following rejection test.

For a prime p write vₚ(r) for its exponent in a nonzero rational r.
Each integer slope h contributes ±h vₚ(h) to the exponent of the
absolute limiting ratio. If p divides h, this contribution is a
multiple of p. Otherwise it is zero. Thus vₚ(r) must be divisible
by p for *any* number of integer slopes of *any* size. Row 87 has
rate 1/9 with v₃ = −2. A larger slope limit alone cannot help it.
The test also holds for negative lengths by taking reciprocals.
An external factor such as (1/9)^n changes the condition.

The [Rust search](../../crates/discover/src/generalize/dougall/screen.rs)
tested the primes through 47. It rejected 64 of 99 rational rows.
The remaining 35 had a rate match. Of these, 31 had at least one
offset match. This includes five rows that failed the earlier screen.
The tests used different slope bounds. A match only describes a
possible scale for the terms. It gives no sum.

| Row | Absolute rate matches | Matches after offset check |
|---|---:|---:|
| 87 | 0 | 0 |
| 115 | 13 | 0 |
| 130 | 13 | 12 |
| 136 | 9 | 1 |
| 137 | 9 | 9 |
| 138 | 13 | 1 |

Rows 136 and 138 each have one pair of slope lists. Row 136 uses
(1,2,2) over (1,1,3). Row 138 uses (1,1,1) over (1,2).
Positions of the offsets need not be unique. Both scales can be
obtained from the earlier controls by an extra quotient of two
length-one products, with suitable starting offsets for the groups.

The [independent check](factorial_groups.py) places each group on a
grid with denominator the least common multiple of 12 and all slopes.
As in study 162, each connected set meets a source offset or can
be translated to zero. Encode each vector of counts as an integer
in base 64. After moving negative entries to the opposite side,
each digit is at most 24, so there is no carry. Enumerate the two
sides separately and compare by exact lookup. This checked each
reported placement and the complete set of matching slope lists.
Run `python3 -I tools/v9/factorial_groups.py` to replay
[the report](factorial_groups.json.gz). Add `--generate` to run
discovery again.

## Study 164. Fit the direction

Use the two starting sums from studies 160 and 161. Write (x)ₖ for
the product of k successive factors starting at x. An empty product is 1.
Use three entries in each vector. Take v = (1,1,1) for G and
v = (1,1/2,1/2) for 2 log 2. For nonnegative integers n and k set

    a = 3/2 + sn,   xᵢ = vᵢ + tᵢ n,   yᵢ = 1 + a − xᵢ.
    B(n,k) = (−1)^k ∏ (xᵢ)ₖ / (yᵢ)ₖ,   T(n,k) = (a+2k) B(n,k).

The [search](../../crates/discover/src/generalize/dougall/walk.rs)
tries 1 ≤ s ≤ 3 and 0 ≤ tᵢ < s. Put dᵢ = s − tᵢ, W = Σdᵢ and
L = 2W − 3s. Require W ≤ 5 and 0 ≤ L ≤ 4. For hᵢⱼ = s − tᵢ − tⱼ,
use this estimate of the limiting ratio to select a direction.

    (−1)^(s+Σtᵢ) ∏ tᵢ^tᵢ ∏_{i<j} hᵢⱼ^hᵢⱼ / ∏ dᵢ^dᵢ.

Omit zero bases. This filter can miss proofs. The verifier does
not use it. Fit two polynomials P(n,k) and U(n) of total degrees
at most W−2 and L. Use the equations at n,k = 1 through 5.
The fit uses no first term or finite ratios. Set

    E(n,k) = ∏ (k+yᵢ)_{dᵢ−1},   H(n,k) = B(n,k) P(n,k) / E(n,k).
    r(n) = U(n) ∏ (xᵢ)_{tᵢ} / ∏ (yᵢ)_{dᵢ}.

We need T(n,k) − r(n) T(n+1,k) = H(n,k) − H(n,k+1).
After cancellation this is the polynomial identity

    P(n,k) ∏ (k+yᵢ+dᵢ−1) + P(n,k+1) ∏ (k+xᵢ)
      = (a+2k) ∏ (k+yᵢ)_{dᵢ} − U(n)(a+s+2k) ∏ (k+xᵢ)_{tᵢ}.

Each degree is at most W+1 ≤ 6. The [verifier](../../crates/verify/src/dougall/walk.rs)
checks the full grid from 0 to 6. All rising factorial denominators are positive.

For fixed n the absolute term ratio in k is 1 − c/k + O(1/k²).
Here c = 3a + 2 − 2Σxᵢ equals 1/2 + Ln for G and 5/2 + Ln
for the logarithm. Thus T tends to zero. The degree bound makes
H at most O(k B) in magnitude, so it also tends to zero.
To prove decrease, take all mixed forward differences at zero of

    (a+2k) ∏ (k+yᵢ) − (a+2k+2) ∏ (k+xᵢ).

Both degrees are at most four. The grid from 0 to 4 gives all
coefficients in the binomial basis. They must be nonnegative with
a positive constant. Thus the alternating sum has magnitude at most a.
The verifier requires the absolute coefficient of n^L in U times
∏ tᵢ^tᵢ to be less than ∏ dᵢ^dᵢ. Hence |r| tends to a value below 1.
The product of the first n ratios times a tends to zero.
Summing first over k and then over n gives the starting sum as

    Σ_{n≥0} H(n,0) ∏_{i<n} r(i).

For a source ratio N(j)/D(j), require D to have no positive integer
zero. Check the normalized first term against H(0,0), with factor 2
for the logarithm. Check D(n+1) r(n) H(n+1,0) = N(n+1) H(n,0)
at n = 0 through 26. The cleared degree is at most 16+5+3+2.
These checks bind the result to every term of the source.

## Study 165. Try both starts

Shuffle 29 public rational series for log 2 or G that start at 1.
Remove the row numbers and try both starts. The verifier accepted
five of 58 trials. The other 53 remain unknown for this method.

| Row | Start | Direction (s,t₁,t₂,t₃) | Effect |
|---|---|---|---|
| 115 | 2 log 2 | 2,1,0,0 | First proof in this catalog |
| 130 | 2 log 2 | 2,0,1,1 | Original control |
| 132 | G | 2,0,1,1 | Second proof |
| 134 | 2 log 2 | 3,1,1,2 | Second proof |
| 137 | G | 3,0,2,2 | Original control |

For row 115 the fitted values are

    P = k³ + (7n+6)k² + 4(n+1)(4n+3)k + (n+1)²(20n+13)/2.
    U = −(n+1)²(2n+3/2)(2n+5/2).
    H(n,0) = (20n+13)/8.
    r(n) = −(n+1)(4n+3)(4n+5) / (8(2n+3)³).

The original term at j = n+1 is the negative of the generated term.
It starts at −13/8. Its sum is −2 log 2. No priority claim follows.

Run `python3 -I tools/v9/dougall_walk.py` to check the [records](dougall_walk.json.gz).
Direct products checked 960 finite sums. Eight damaged inputs failed.
Use `python3 tools/v9/dougall_walk.py --generate` with SymPy and the
release search binary to repeat the fit. Row 134 links two previous
[groups](INDEPENDENCE.md). All five rows use one proof construction.

## Study 166. Generate series from the two starts

The [generator](../../crates/discover/src/generalize/dougall/walk.rs)
takes no catalog input. It tries each direction once up to exchange of
equal starting factors. Write H(n,0) = h(n)/e(n) and r(n) = u(n)/v(n).
Set the first term to H(0,0) for G or H(0,0)/2 for log 2.
At j = n+1 generate the next term by multiplication by

    u(n) e(n) h(n+1) / (v(n) h(n) e(n+1)).

The verifier checks the denominator, the recurrence and the sum.
The search then recovers the factorial product from the ratio.
Independent replay accepted ten sums and ten product identities.
Six directions gave no result. Forward search recovered all ten proofs
from the generated inputs. These tests share the same construction.

The [comparison](dougall_generate.py) uses polynomial cross products
on the ten ratios and all 99 rational ratios in the public catalog.
Five matches also agree on the first term and target. These are rows
115, 130, 132, 134 and 137. The other five are below.

| Start value of the sum | Direction | First term | Limiting ratio | Same product and rate in the 99 rows |
|---|---|---:|---:|---|
| G | 2,0,0,1 | 17/18 | −1/4 | None |
| G | 3,1,1,2 | 19/18 | −1/4 | None |
| log 2 | 2,0,0,1 | 3/4 | −1/4 | None |
| log 2 | 2,1,0,1 | 5/8 | 1/4 | 74 and 97 |
| log 2 | 3,2,1,1 | 23/32 | −1/4 | None |

For example, the fourth sum has term (1/j + 4/(2j−1))/(2·4^j)
for j ≥ 1. Summing the two terms separately gives log(4/3)/2
and log(3)/2 from the logarithm series. Their sum is log 2.
This elementary reduction shows why a different ratio alone gives
no evidence of originality. No extra family or catalog credit.

Build the release v9 binary and v8_replay example. Run
`python3 tools/v9/dougall_generate.py --generate` to repeat discovery.
Run `python3 -I tools/v9/dougall_generate.py` to check the
[records](dougall_generate.json.gz) and 1,920 finite sums.

## Study 167. Explain six failed directions

Run `python3 tools/v9/dougall_misses.py` with SymPy. For each fixed
direction, allow coefficients that are rational functions of n.
Compare powers of k in the cleared equation from study 164. The
[diagnostic](dougall_misses.py) finds one solution after normalization
in each case. It substitutes the solution back into the full equation.

For both starts, directions (1,0,0,0) and (2,1,1,1) have limiting
ratio −1. The geometric remainder bound does not apply. For log 2,
the other two directions have limiting ratio 16/27. The multiplier
for (3,2,0,2) has a pole at n = 0. The one for (3,0,2,2) has a pole
at n = 1/2. Only the latter avoids all nonnegative integers.

## Study 168. Fit a common denominator

For W = 5 and L = 1, allow P and U to have the same denominator
Z(n) = 1 + λn. Fit λ along with the numerators. Add the four degree
four terms divisible by n to the numerator of P. Allow a quadratic
numerator for U. The degree in k stays at most three for P.
Multiply the T(n,k) side of the polynomial identity by Z(n).
The verifier checks n from 0 to 7 and k from 0 to 6. It requires
λ > 0 or λ < −1. In the second case the root lies between 0 and 1.
Divide the leading coefficient for the rate test by λ.

The step ratio in study 166 has one extra factor Z(n+1) in its
denominator after cancellation. The cleared degree is at most
16+6+4+2 = 28. Check 29 points. Test the denominator at j = 1
separately and prove a constant sign from j = 2 onward.

The search recovered λ = −2 and a series for log 2 with first term
11/15. The product search first failed when an intermediate polynomial
exceeded degree 16. [Cancel each linear factor](../../crates/discover/src/generalize/series_product/cancel.rs)
against the opposite polynomial before multiplication. The bound stays
at 16. The product powers are (−2,0,2,−1) with rate 16/27.

Run `python3 tools/v9/dougall_extend.py --generate` to compare all
16 directions with study 166. Run `python3 -I tools/v9/dougall_extend.py`
to replay the [extra proof](dougall_extend.json). The ratio differs from
the ten earlier ratios and all 99 rational catalog ratios. This is
one more instance of the same method. No novelty claim.

## Study 169. Prove decay when the ratio tends to −1

Suppose |r(n)| tends to 1 and U is a polynomial of degree L.
Let u be the coefficient of degree L−1 divided by the leading
coefficient. Use u = 0 for a constant. Expand each factor to get

    |r(n)| = 1 − c/n + O(1/n²),
    c = Σᵢ Σ_{j<dᵢ} (yᵢ(0)+j)/dᵢ − Σᵢ Σ_{j<tᵢ} (xᵢ(0)+j)/tᵢ − u.

Each inner sum starts at zero. Omit empty sums. Require c > 1.
Choose 1 < b < c. For large n the ratio is at most 1 − b/n.
The inequality log(1−x) ≤ −x bounds the product by O(n^(−b)).
The bound on the inner sum grows at most linearly. Thus the remainder
tends to zero. The four exponents for G and log 2, in direction order
(1,0,0,0) then (2,1,1,1), are 3, 3/2 and 2, 7/2 respectively.

The [comparison](dougall_unit.py) reconstructs each original term
ratio independently. Direction (1,0,0,0) gives the defining alternating
series for each constant. Direction (2,1,1,1) returns T(0,k) with
the original normalization. Cross multiplication and equal first terms
identify all four as exact repeats. Exclude all four from discovery counts.

Run `python3 tools/v9/dougall_unit.py --generate` to compare with
study 168. Run `python3 -I tools/v9/dougall_unit.py` for independent
replay of the [records](dougall_unit.json.gz) and 768 finite sums.

## Study 170. Compare rational boundary corrections

Consider a public term S(j) and a generated term T(j). Allow a
constant multiple of S plus the difference of B(j)S(j) at successive
indices, where B is rational. This makes T(j)/S(j) rational wherever
defined. The following necessary tests apply even if we allow shifts
of the index and ignore a finite prefix.

Write R for that quotient. The quotient of the two step ratios must
equal R(j+1)/R(j). Its limit is 1. The total order of its zeros minus
poles in any class modulo integer translation is zero. Each factor
of R occurs once on each side of the shift. Thus the two rates must
agree. So must the four product powers. The classes with offsets
1/2, 1/3, 1/4 and 1/6 read off these powers from each verified product.
All rational weights cancel in these totals.

Run `python3 -I tools/v9/dougall_compare.py`. The [comparison](dougall_compare.py)
replays the products. Of 6 × 99 pairs, 592 fail these conditions.
The remaining two pair the elementary log 2 series with rows 74 and 97.
After removing the common geometric factor, their weights are proportional to

    generated     (j−1/6) / (j(j−1/2))
    row 74        1 / (j−1/2)
    row 97        (j+2/3) / (j+1/2).

Subtract any multiple of either public weight. Exactly one integer pole
remains. A rational difference C(j+1)/4 − C(j) has either no integer
pole or at least two. If C has integer poles from m to M, its difference
has uncancelled poles at m−1 and M. Thus neither pair works. No endpoint
test was needed. This argument excludes only the stated transformation.
The elementary logarithm reduction in study 166 still applies.

## Study 175. Check publication history after grouping

The five cases below use the zero-based trial indices in
[dougall_generate.json.gz](dougall_generate.json.gz) and the extra
[trial 12](dougall_extend.json). These indices differ from catalog IDs.
The first term fixes the scale. A different polynomial can result
from starting at zero instead of one. We searched for coefficients
in both conventions, with the target, product factors and rate.

| Trial | Sum | First term | Search terms and result |
|---|---|---:|---|
| 1 | G | 17/18 | 80, −84, 22, −1 and 80, 156, 94, 17 with Catalan, binomial, 4k. Unresolved. |
| 5 | G | 19/18 | 40, −24, 3 and 40, 56, 19 with Catalan and beta values. Exact 2010 match. |
| 7 | log 2 | 3/4 | 20, −14, 3 and 20, 26, 9 with 4n and binomial. Unresolved. |
| 12 | log 2 | 11/15 | 44, 20, −26, −11 with 16/27 and quarter parameters. Unresolved. |
| 15 | log 2 | 23/32 | 20, 4, −1 and 20, 44, 23 with central binomial and −16. Unresolved. |

Kh. Hessami Pilehrood and T. Hessami Pilehrood published
[Series acceleration formulas for beta values](https://dmtcs.episciences.org/articles/504)
in 2010. See [Theorem 3, equation 23, page 232](https://dmtcs.episciences.org/articles/504/download#page=10).
Their term contains the reciprocal of C(4j,2j)² C(2j,j).
Replace that reciprocal by (2j)!³ j!² / (4j)!². The
[comparison](dougall_prior.py) constructs the ratio from the factorials.
Polynomial cross multiplication and the first term 19/18 identify trial
5 exactly. The Rust verifier accepts the same proof for both forms.
The script also compares 64 steps with direct binomial coefficients.
Run `python3 -I tools/v9/dougall_prior.py`. This establishes a publication
by 2010. The date of first discovery remains open.

[Guillera, pages 1–2](https://arxiv.org/pdf/1611.04385#page=1)
describes the alternating Dougall starting sum and a general algorithm.
This is a method precedent. The full text of
[Chu and Zhang (2014)](https://doi.org/10.1090/S0025-5718-2013-02701-9)
was unavailable in this pass. Coefficient searches on the open web
and arXiv can miss equivalent forms and poorly indexed mathematics.
No claim of originality follows for the other four.
