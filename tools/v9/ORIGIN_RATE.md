# Study 287. A repeated pole fixes the limiting rate

For row 138 the previous peak test excluded one family of products
under absolute convergence. Here we allow cancellation and arbitrary
nonzero rational slopes. A necessary condition still fails. This
result concerns a specified method of proof. Row 138 remains open.

## Statement

Let m count terms and let k change the summand. Write A and V for
the two consecutive ratios of a common product T. Assume

    A(m,k) = T(m+1,k)/T(m,k) = z ∏ (m+aᵢk+bᵢ)^eᵢ
    V(m,k) = T(m,k+1)/T(m,k)
    V(m,k) R(m,k+1) − R(m,k) = A(m,k) S(m+1,k) − S(m,k).

Here z is nonzero rational. The offsets bᵢ are rational. The slopes
aᵢ are nonzero integers of either sign. The exponents eᵢ are integers
with sum zero. All ratios and multipliers R,S are rational functions.
The ratios commute, so A(m,k+1)V(m,k)=V(m+1,k)A(m,k).
A common step in k clears rational slopes when the resulting ratios
and multipliers are rational. Absorb rational factors of T into R,S.
Fixed factors with zero slope must be removable this way for the
test to apply.

At k=0 let C(t) be the sum of eᵢ for bᵢ equal to t modulo one.
A rational multiplier of the summand leaves C unchanged because
the ratio of that multiplier at consecutive m has cancelling offsets.
The limiting ratio of the product for fixed m as k increases is

    L = z ∏ aᵢ^eᵢ.

Suppose R has a pole of order at least two at m=−h with rational h.
For now suppose no other pole of R differs from this one by an integer.
We work in rational functions of k, so isolated exceptional k do not
affect this condition. For each prime p let vₚ be the exponent of p
in a nonzero rational number. Set

    Wₚ(x) = 0 if p does not divide the reduced denominator of x
          = r + 1/(p−1) if that denominator has p exponent r>0.

Then

    vₚ(L) = vₚ(z) − Σ C(t) Wₚ(t−h).                         (1)

Thus the original term ratio and the position of the pole determine
the absolute limiting rate. A nonzero rational limiting weight in m
has consecutive ratio tending to one as m grows. A limit consisting
of reciprocal cubes therefore needs L=1.

## Why the pole gives a rational difference

At m=−h+j for integer j, both ratios are regular and nonzero over
the field of rational functions of k. For A this follows from the
nonzero slopes. For V use the product of (m+aᵢk+bᵢ)_{aᵢ}^eᵢ.
Here (x)_{−s}=1/(x−s)ₛ for s>0. This product has the required
ratio under m→m+1 by commutation. The remaining rational factor
is periodic in m, hence independent of m.

If S has poles on this set, the first and last give two distinct
poles of the right side. Only one position is available on the
left. Thus the left side is regular there. Write w=m+h and expand

    R = w^(−r) [u(k)+w v(k)+O(w²)],    u ≠ 0, r≥2.

Comparing the first two coefficients gives V(−h,k)u(k+1)=u(k) and

    (∂V/∂m)/V at m=−h = v(k)/u(k) − v(k+1)/u(k+1).

In a rational difference the sum of residues at poles that differ
by integers vanishes. Translation simply permutes the contributions.

If R has several poles in this class, transport them to one point.
For w near zero put P₀=1 and P_{j+1}=Pⱼ A(−h+j+w,k) for all
integers j. Form the sum of Pⱼ R(−h+j+w,k) over the finitely many
pole positions. Take only its negative powers of w. The result must
have order at least two for (1) to apply. To see this, multiply the
difference identity by Pⱼ and sum across an interval containing all
poles of R and S, with regular endpoints. The right side cancels
except for regular terms. Commutation gives
Pⱼ(k)V(−h+j+w,k)=V(−h+w,k)Pⱼ(k+1). The same coefficient comparison
now applies to this transported sum. Cancellation of all repeated
poles removes the hypothesis.

## Recover prime orders

For every positive integer s and rational x,

    (1/s) Σ from j=0 to s−1 of Wₚ((x+j)/s) = Wₚ(x) + vₚ(s).

When p divides the denominator of x all s terms have the same
weight. Otherwise put l=vₚ(s). Among the s numerators x+j the
fraction divisible by p^i is p^(−i) for 1≤i≤l. The average remaining
denominator exponent is l−Σ p^(−i). The extra weight contributes
(1−p^(−l))/(p−1), exactly the sum subtracted.

Weight the residues of the logarithmic derivative above by Wₚ at
each pole. Their sum is zero since Wₚ is periodic modulo one.
For a positive slope a the factor contributes e/a at each pole
−(b−h+j)/a for 0≤j<a. For a negative slope take the reciprocal
product. The residues are e/|a| and the offsets are reflected up
to integer shifts. Reflection preserves Wₚ. The averaging formula
therefore gives

    0 = Σ eᵢ [Wₚ(bᵢ−h)+vₚ(aᵢ)].

This proves (1). It uses only the first two coefficients at the pole.

## Apply the test

Row 138 has z=1/4, C(0)=2 and C(1/2)=−2. If the reduced denominator
of h is odd, exactly divisible by 2, or divisible by 4, the necessary
absolute rates are respectively 4, 1/64 and 1/4. None is one.
This rules out the reciprocal cube limit in this model for every
rational h with a surviving repeated pole. It leaves open other
limits, different products, and proofs with no such pole.

For a catalog grid of d offsets j/d, the sum of weights at j/d−h
is d times vₚ(d)+Wₚ(dh), by the same averaging formula. The four
catalog factors use grids of sizes 1,2,3,4 and 6. For p>3 the
weights cancel by balance. At p=2 only the denominator exponent
classes 0,1,2,≥3 matter. At p=3 the classes are 0,1,≥2. Once the
exponent exceeds every grid exponent, all grids have the same
average. Thus twelve cases cover all rational h.

The [search](origin_rate.py) adds the individual offset weights.
The [Rust checker](../../crates/verify/examples/origin_rate.rs)
uses whole grids and removes powers of 2 and 3 from the rate.
Both start from the checked catalog decompositions. The [report](origin_rate.json)
lists v₂(L), twice v₃(L) and a flag for absolute rate one, in order
of the classes above with the 3 exponent changing first. A fractional
prediction rules out a rational L. The initial code assumed integer
predictions and stopped on row 137. Storing twice the 3 order retains
that obstruction exactly.

Of 99 rows, 78 have no class with absolute rate one. All 1,188
class comparisons agreed. Changing the numerator and extending
the saturated denominator classes gave the same predictions.
All 297 changed reports failed. Rows 136 and 140 pass the rate
condition at integer shifts. This is a necessary test only. The
general argument is a written proof.

    cargo build --offline --release -p verify --example origin_rate --example v8_replay
    python3 -I tools/v9/origin_rate.py

## Prior work and scope

The rational difference criterion is classical. See [Chen and Singer,
Proposition 2.3](https://singer.math.ncsu.edu/papers/JofA%20article.pdf#page=6).
[Adamczewski and collaborators](https://arxiv.org/abs/2209.11075)
study valuations of rising factorials and integrality. We searched
for discrete residues with Wilf–Zeilberger pairs, prime valuations
of rising factorials and restrictions on hypergeometric terms.
This preliminary review leaves priority for (1) open.
