# Inverse π series

Rows 65 and 68 have published precedents. [Guillera, equations 37 and
36](https://arxiv.org/pdf/0904.0406#page=10), gives both identities
with a parameter k. We used the two products in that paper. The
[Rust search](../../crates/discover/src/generalize/inverse_pi.rs)
recovers the linear weights and the cancellation factors. It receives
the product type before it sees the target weights. We claim no priority.

## Products

Write (x)ₙ for the product from x through x+n−1, with (x)₀=1.
Let D(s,k)=(s)ₖ(1−s)ₖ/(k!)². For nonnegative integers n and k use

    Third
    T(n,k) = D(1/3,k) (1/2)^n
             (1/2+k)ₙ (1/3)ₙ (2/3)ₙ / [(1+k)ₙ (1+2k)ₙ n!]

    Quarter
    T(n,k) = D(1/6,k) (1/9)^n
             (1/2)ₙ (1/4+3k/2)ₙ (3/4+3k/2)ₙ / [(1+k)ₙ² n!]

At k=0 these products give the two catalog series before weighting.
The goal is the sum of T(n,0)(a+bn) for n from zero to infinity.

## Recover the weights

Set R=a+bn+ck and S=n(d+en+fk)/h. Use h=n+2k+1 for Third
and h=2k+1 for Quarter. Fit the following identity with a=1.

    T(n,k+1) R(n,k+1) − T(n,k) R(n,k)
      = T(n+1,k) S(n+1,k) − T(n,k) S(n,k).

Divide by T(n,k). The ratios follow by cancelling successive factors.
For the quarter parameters, combine the two products with spacing
one half into a single product of length 2n. A unit shift in k moves
its starting index by three. The first search solved 16 exact linear equations
using n and k from zero through three.

| Row | Product | a | b | c | d | e | f | Value |
|---|---|---:|---:|---:|---:|---:|---:|---|
| 65 | Third | 1 | 6 | 6 | 8 | 12 | 12 | 3√3/π |
| 68 | Quarter | 1 | 8 | 6 | 8/3 | −16/3 | 0 | 2√3/π |

The [independent checker](../../crates/verify/src/inverse_pi.rs)
clears the denominators. The two step denominators have degree at
most three each. The two factors h are linear. The numerator of S
has degree at most two. Thus total degree is at most ten. Checking
all 121 integer pairs from zero through ten proves the identity by
polynomial interpolation in each variable. All denominators are
positive on the domain. A separate [source check](../../crates/verify/examples/v8_replay/source.rs)
binds the rate, starting index, powers, weights, target and multiplier.

## Prove the limit

For Third the ratio T(n+1,k)/T(n,k) is at most 1/2. Pair the three
numerator factors with n+k+1, n+1 and n+2k+1 in that order.
For Quarter the ratio is at most 1/4. Each shifted numerator factor
is at most 3(n+k+1)/2. The remaining factor n+1/2 is below n+1.
Thus T S tends to zero as n grows for fixed k. Also S(0,k)=0.
Summing the identity shows that the sum of T R is independent of k.

For 0<s<1 the finite product gives

    D(s,k) = s/(k+s) times the product of (1−s²/j²) for j=1,…,k.

Euler's sine product gives k D(s,k) → sin(πs)/π. Also D≤1 and
k D≤s. Thus |T R| is bounded by (|a|+|b|n+|c|) 2^(−n) for all k.
This summable bound permits taking the limit inside the sum.

For Third, at fixed n>0 the factor (1+2k)ₙ forces T/D to zero.
At n=0 the ratio is one. The sum tends to c√3/(2π).

For Quarter, T/D tends to (1/2)ₙ (1/4)^n / n!. The binomial
series sums these terms to 2/√3. The sum tends to c/(π√3).
These two limits give the multiplier checks c=2M and c=3M
respectively, where M multiplies √3/π.

The analytic argument above justifies the verifier rule. Rust checks
the exact polynomial identity and its inputs. The proof relies on
the sine product and binomial theorem. It does not formalize those
theorems in the ordered field kernel.

## Repeat

Use the [catalog build and replay commands](README.md#search-and-reproducibility).
The latest catalog audit rejected 25 mutations across five rows.
Run `cargo test --offline --workspace --lib inverse_pi` for a separate
test of weight recovery, altered multipliers and changed products.

## A periodic sum for rows 66 and 67

[Guillera, equations 34 and 33](https://arxiv.org/pdf/0904.0406#page=9),
gives these two formulas with a free parameter. We used that product
and chose the denominator below from its shift ratios. The new search
removes both geometric factors and both linear weights before fitting.
The formulas and the product have published precedents.

Extend (x)ₖ to complex k by Γ(x+k)/Γ(x). For Re k ≥ 0 set

    D(k) = (27α)^k (1/6)ₖ (5/6)ₖ / (1)ₖ²
    T(n,k) = D(k) z^n (1/2−k)ₙ (1/2+k)ₙ (1/2+3k)ₙ
                     / [(1+k)ₙ (1+2k)ₙ n!]
    R(n,k) = a + bn + ck
    S(n,k) = n P(n,k) / [(2k+1−2n)(n+2k+1)].

Use the real logarithm for the positive base 27α. In order, the
coefficients of P multiply 1, n, k, n², nk and k². The same
cancellation as above gives the following [fits](cube_rates.json).

| Row | z | α | (a,b,c) | P coefficients | Sum at k=0 |
|---|---:|---:|---|---|---|
| 66 | −1/8 | 1/32 | (1,6,6) | 1, −12, −8, −12, −32, −20 | 2√2/π |
| 67 | 1/4 | 1/16 | (1,6,6) | −1, −20, −24, −20, −64, −44 | 4/π |

### Recover both rates from one product

Run `python3 tools/v9/cube_rates.py` after building the release binaries.
The isolated process takes no target. The driver opens the proof bundle
after the search. It compares each rate, scale, weight and witness to
the checked result. The analytic rules cover only the two rates above.

Write the two step ratios as z U and α V. Divide the cancellation by
T(n,k). Treat the coefficients of R, αR, P and zP as 18 separate
unknowns. The 25 pairs with 0 ≤ n,k ≤ 4 leave four free coefficients.
Every solution has c=6a. The first experiment copied this relation
to the next three columns. This left three free coefficients.

For a trial z, require the last six entries to equal z times the six
entries of P. This gives six equations on three unknowns. Every three
by three determinant must vanish. The first nonzero determinant was
proportional to z(4z−1)(8z+1). Drop zero. Solve the quadratic exactly.
For each root, solve all six equations, set a=1 and check all three
entries of αR. Reversing the sample order gives the same two rates.

The current solver copies all linear relations in both directions
between R and αR and between P and zP. Each scale is nonzero.
This leaves two free coefficients. A two by two determinant now
gives (4z−1)(8z+1) up to scale. The same calculation also works on
[another product](#a-rational-weight-for-row-63).

### Check the identity

Put t=2n+6k+1 and p=2n+2k+1. Cancelling consecutive factors gives

    U = (2n+1−2k) p t / [8(n+k+1)(n+2k+1)(n+1)]
    V = p t(t+2)(t+4) / [2(2k+1−2n)(n+k+1)(n+2k+1)(n+2k+2)].

The verifier clears both ratio denominators and the denominators of
S(n,k) and S(n+1,k). The total degree is at most 14. The 225 pairs
with 0 ≤ n,k ≤ 14 give a polynomial identity. None of the denominators
vanish at these integer pairs. This proves the cancellation wherever
division is valid. For fixed k away from half integers the upper
boundary vanishes by geometric decay. The lower boundary is zero.
Thus F(k), the sum of T(n,k) R(n,k), satisfies F(k+1)=F(k).
Continuity extends the equality across the exceptional shifts.

### Why the periodic sum is constant

Periodicity alone cannot evaluate F. We need a growth bound.
For 0<s<1, the ratio (s)ₖ/(1)ₖ is the integral of x^k against
the beta probability density with parameters s and 1−s. Its modulus
is at most one for Re k ≥ 0. Thus D is bounded on 0 ≤ Re k ≤ 1.

In T, pair the factors of (1/2−k)ₙ with (1+k)ₙ and those of
(1/2+k)ₙ with (1+2k)ₙ. Each ratio has modulus at most one.
The remaining numerator is bounded by (1/2+3|k|)ₙ. The binomial
series and its derivative give an absolutely convergent bound,
uniform on compact sets. F is holomorphic for Re k > 0 and
continuous up to the boundary. On the strip it satisfies

    |F(k)| ≤ C (1+|k|) (4/3)^(1/2+3|k|).

Periodicity extends F to an entire function. Its Fourier coefficient
at any nonzero integer j is the integral of F(k) exp(−2πijk) over
a unit interval. Shift the contour down for positive j and up for
negative j. The sides cancel. Since 3 log(4/3) < 2π, the shifted
integral tends to zero. All nonconstant Fourier coefficients vanish.
Hence F is constant.

At k=1/2 every term with n>0 vanishes. Gamma reflection and
Γ(3/2)=√π/2 give D(1/2)=4√α/π. Therefore

    F(0) = F(1/2) = (a+c/2) 4√α/π.

This is the normalization tested by the Rust checker. The analytic
argument uses the beta integral, gamma reflection and Fourier
uniqueness. These steps are mathematical justifications for the rule.
The Rust verifier replays the algebra and checks the rule's inputs.

## A rational weight for row 63

[Guillera, equation 40](https://arxiv.org/pdf/0904.0406#page=10),
gives the product and identity. Here we remove the rates and recover
the weights from the cancellation. Use

    D(k) = α^k (1/6)ₖ (5/6)ₖ / (1)ₖ²
    T(n,k) = D(k) z^n (1/2−k)ₙ (1/2+3k)ₙ (1/3+k)ₙ (2/3+k)ₙ
                     / [(1/2)ₙ n! (1+k)ₙ (1+3k)ₙ]
    R(n,k) = a + bn + k(c+dn+ek)/(2n+1)
    S(n,k) = n P(n,k) / [(2k+1−2n)(n+3k+1)(n+3k+2)].

The quadratic P failed to give a nonzero solution. Allowing degree
three gives ten coefficients. The order is increasing total degree,
then increasing power of k. The [rate search](cube_rates.py) uses
49 samples and 30 unknowns. The four coefficient blocks have lengths
5, 5, 10 and 10. The initial solution space has dimension seven.
Copying relations in both directions reduces it to two.

The determinant roots are −9/16 and 27/16. At the second rate the
magnitude of the term ratio tends to 27/16 at k=0. The terms cannot
tend to zero. The search keeps only the first root. It recovers
α=1/4, (a,b,c,d,e)=(1,5,7,16,6) and the following coefficients.

    P = (2/9, −158/9, −50/3, −24, −96, −72, −8, −56, −120, −72).

Put t=2n+6k+1 and p=3n+3k+1. At the recovered rates the two
ratios T(n+1,k)/T(n,k) and T(n,k+1)/T(n,k) are

    −(2n+1−2k) t p(p+1) / [32(2n+1)(n+1)(n+1+k)(n+1+3k)]
    t(t+2)(t+4) p(p+1) / [144(2k+1−2n)(n+k+1)(n+3k+1)(n+3k+2)(n+3k+3)].

The verifier clears these denominators, both denominators of S
and the common denominator of R. The total degree is at most 17.
For the weight terms the bound is 5+4+3+3+2. For the flux terms
it is 5+4+3+4+1. The identity passes on all 324 integer pairs
from zero through 17. The same boundary argument gives periodicity.

### Growth bound

In the right half plane pair 1/2+3k with 1+3k and 1/3+k with 1+k.
Both ratios have modulus at most one at every step. Put y=|k|.
The two remaining ratios are bounded by

    (2n+1) (1/2+y)ₙ/n!   and   (2/3+y)ₙ/n!.

For the first bound use n!/(1/2)ₙ ≤ 2n+1, which follows by induction.
The normalization D is bounded as above. Set r=3/4 so r²=|z|.
Bound the sum of the products by the product of the two positive
sums with rate r. The factor (2n+1)|R| is bounded by a polynomial
in n and y. Apply the binomial series and its first two derivatives
to absorb the powers of n. The resulting bound is a polynomial in
1+y times 4^(2y+7/6). It gives uniform convergence on compact sets.
Since 2 log 4 < 2π, the same contour shift proves constancy.

At k=1/2 the sum equals D(1/2)(a+c/2+e/4). Here D(1/2)=2/(3√3π).
Thus the coefficient M of √3/π satisfies 18M=4a+2c+e. This gives
M=4/3. The proof shares the periodicity argument with rows 66 and 67.
It uses a separate product and growth bound.

## Can the quarter product give row 72?

The first experiment supplied the rates for rows 65 and 68. The current
search also hides these rates. Use 25 pairs and four coefficient blocks
of length three. In addition to z, allow an unknown nonzero scale α
multiplying the ratio in k. In these two products it multiplies D(s,k)
by α^k. The recovered scale is one in both cases.

For Third the reduced solution space has dimension two. The determinant
gives (z+4)(2z−1) up to scale. The rate −4 gives a divergent series.
For Quarter only one free coefficient remains. Its two flux blocks
require z=1/9. All five recovered certificates match the saved bundle.

### Independent check of the obstruction

Keep the Quarter product with arbitrary nonzero z, the linear weight
R=a+bn+ck and S=n(d+en+fk)/(2k+1). Divide the cancellation by T.
Treat the coefficients of αR as separate unknowns A,B,C. Use the
column order a,b,c,A,B,C,d,e,f. Take n=0 through 4 at k=0 and
n=0,1,j at k=1. The eight equations have nine columns.

The signed minors that omit a,c,A,C are, respectively,

    D, 6D, 3(1−3z)D/2, 6D
    j=2    D=z(1251z−928)/42998169600
    j=3    D=71z(21z−16)/22394880000.

Only the last three columns depend on z. Each is linear in z. Thus
four exact samples determine every minor. Run
`python3 tools/v9/quarter_obstruction.py` to repeat the [check](quarter_obstruction.json).

At least one D is nonzero for every nonzero z. Its matrix has rank
eight. Its signed minors span the solutions. Any nonzero solution
has a nonzero a and satisfies c=C=6a. Since C=αc, this forces α=1.
Now A=αa gives 3(1−3z)/2=1. Hence z=1/9. Row 72 needs 1/81.
The obstruction covers only this product and the stated degrees.
Row 72 retains its numeric level.
