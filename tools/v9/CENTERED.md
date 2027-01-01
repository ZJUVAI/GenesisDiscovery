# Study 289. Classify even products that start with a reciprocal cube

Let V be a finite product of (1−j²x²) raised to integer powers for
positive integers j. Take V nonconstant in reduced form. Require
numerator degree at most denominator degree. Set

    F(N,x) = x^(−3) ∏ from i=1 to N of V(x/i).

For a fixed s=±1 ask for an identity

    F(N+1,x)−F(N,x) = H(N,x+1)−s H(N,x),

where H/F is rational jointly in N,x. Require rational identities
in x for every nonnegative integer N, including the first two steps.

**Result.** Only s=1 and V=1/(1−x²) or 1/(1−x²)² work.
They give the centered products from rows 2 and 140. This statement
concerns the indicated class. Extra rational weights can change it.

## First restrictions

If the coefficient of x² in V is zero, the [previous exclusion](ORIGIN_POLES.md)
applies. Otherwise (V−1)/x³ has a simple pole at zero. It needs a
partner at an integer. The orbit argument in the same proof excludes
every denominator factor j>2. Therefore write

    V(x) = ∏ over j in J of (1−j²x²) / [(1−x²)^a (1−4x²)^b].

Here a≥1, b≥0 and J is a list with repetitions allowed. Each j≥2
and if b>0 each j≥3. Write l=a+b−length(J). In fact l≥1.

To prove this, take T=x^(3−l) F. The ratio of a numerator pair at
x+1 and x is

    x/(x+1) times (jx+N+1)ⱼ/(jx−N)ⱼ.

The power in T cancels all factors x/(x+1). Its x ratio A therefore
has no zero or pole at any fixed x over the field of rational functions
of N. If l=0, the difference divided by T has a single pole on the
integer orbit at x=0. A rational expression A S(x+1)−s S(x) has
either no pole on that orbit or at least two, from the two ends of
the poles of S. This contradiction proves l≥1.

## Exclude the half positions

Suppose b>0. At x=±1 the order of F(2,x) is d=a+b. The other
integer poles of F(2,x)−F(0,x) have orders at most a at ±2 and
one at zero. The leading coefficients at ±1 must cancel. Their
sign weights are the same. Since the function is odd, d is even.

If b≥2 the coefficients of order d−1 at ±1 must also cancel,
since d−1>a. For an odd function these two coefficients are equal,
so both are zero. Thus the derivative of the regular part at 1
vanishes. The first difference at ±1/2 has the same property for
order b−1. Indeed the leading coefficients determine s and the next
pair has the opposite parity. Apply the logarithmic derivative to
the regular parts after removing the local pole.

For F(2,x)=V(x) F(1,x/2)/8, the second factor already has zero
regular derivative at 1 by the half-position test. The regular
derivative of V at 1 must therefore vanish. Taking the two
derivatives explicitly gives

    4 Σ j²/(j²−1) = a + 16b/3
    4 Σ j²/(j²−4) = 6 + b − 2a/3.

The second left side is at least the first. Its right side is
smaller since 5a+13b>18. This excludes b≥2.

If b=1 then a is odd. For a≥3 the leading odd order at ±1 in
the first difference cannot cancel. Thus a=1. The degree bound
l≥1 leaves at most one numerator factor. Write j=0 if absent.
At ±1/2 the simple poles require s=−1. The signed sum of integer
residues is 5−j²−(1−j²)/3. It vanishes only at j²=7.

## Integer positions only

Now b=0. Odd a≥3 again fails at the leading poles. For a≥4
the regular parts at ±1 agree up to a common sign through degree
a−2. The simple pole at zero can only affect degree a−1.
For a≥6 the subtraction of orders 3 and 1 from the
[earlier proof](ORIGIN_POLES.md#bound-the-orders-without-a-search-cap)
gives a contradiction. For a=4 the first derivative requires
Σ j²/(j²−1)=5/2. Each summand lies in (1,4/3], so two are
needed. One must use j=2 since j≥3 gives at most 9/8. The
other would need j²=7.

For a=1 or 2 the sign must be positive. The sum of the finite
residues of (V−1)/x³ vanishes by decay. Switching to s=−1
negates the contributions at ±1 but leaves the nonzero residue
at zero unchanged. If J is empty both products occur. Center
[row 2](ORIGIN_POLES.md) as before. For [row 140](SHIFTED_WZ.md)
replace its x by x−N. Pairing x−i and x+i gives the squared
product above. The same shift of the difference gives rational H/F.

## The last numerator factor

It remains to exclude a=2 with J containing one integer j≥2.
Here l=1. Put n=N+1 and S=H/T. Substitute

    S = (jx−n−j+1)ⱼ P(x)/(x−n)².

After clearing denominators the equation is

    (jx+n)ⱼ (x−n)² P(x+1) − (jx−n−j+1)ⱼ (x+n)² P(x)
      = (2−j²)n² − x².

A rational P must be a polynomial in x. Otherwise take the first
and last poles in one class modulo one over the field of rational
functions of n. The first coefficient must vanish one step before
the first pole. The second must vanish at the last pole. Their roots
would differ by an integer. Their slopes in n are respectively
−1/j or 1, and 1/j or −1. These sets are disjoint.

For degree D≥0 the highest powers cancel. After division by the
leading coefficient of P, the coefficient of degree D+j+1 is
j^j times (D+j−1−2n). This is nonzero over the rational function
field. The degree exceeds two. Zero P also fails. This completes
the classification.

## Checks and scope

The [search](centered.py) multiplies local series one linear factor
at a time. The [independent check](../../crates/verify/examples/centered.rs)
expands the whole numerator and denominator in 2x and divides at
each pole. Both check the first two steps for both signs. The Rust
code also replays the two parent proofs. The degree argument and
the unbounded classification above are written proofs.

The [finite checks](centered.json) use a=1 through 5, b=0 through 4,
at most three numerator factors and j≤6, subject to l≥1. Of 1,540
cases, ten had zero quadratic coefficient. The first step excluded
1,522 and the second excluded one more. Five cases required the
joint degree argument. Only the two parents remained. All six
damaged batches failed. The sample bounds are for regression only.
This study gives no new catalog row or priority claim.

    cargo build --offline --release -p verify --example centered --example v8_replay
    python3 -I tools/v9/centered.py
