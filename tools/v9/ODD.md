# Learn a rule for odd denominators

For n from 1 to infinity, sum

```text
binom((2h+1)n,n) z^n / (2n+d).
```

Here h is a positive integer, d is any odd integer, 0 < r < 1/√(2h+1),
x = r(1−r²)^h and z = x². The answer is A + B log((1+r)/(1−r)).
A and B are rational at rational r. For positive d, B is zero.
At h=1 and r=1/3 the argument z is 64/729. With d=3 the sum is
541/6720. With d=−3 it is −779/4374 + (560/6561) log 2.

## How the engine learned the rule

The [earlier proof](BINOMIAL_LOG.md) used d=−1 and d=1.
Let u=1−r². Write F(a,b) for the odd primitive of r^a u^b.
For even integer a this derivative has only even powers near zero.
It has a convergent Laurent series, a power series with finitely many
negative powers. Integration gives an odd primitive with no constant.

The [search](../../crates/discover/src/generalize/binomial_log/odd.rs)
takes the earlier pairs of primitives in increasing order of h.
It checks each before use. It searches for a relation between F(a,b+1)
and F(a,b) with coefficients affine in a and b. It tries a right side
r^(a+p) u^(b+s) for p in {−1,1,3} and s in {0,1,2}.
This supplied form is a limit on what the search can discover.
The engine differentiates the input primitives at r=1/2, 1/3, 1/4 and 1/5.
Only the derivative identity is used here. It holds beyond the small
branch of the generating function. Two pairs give an ambiguous fit.
Three pairs at h=1,2,3 give

```text
(a+2b+3) F(a,b+1) − 2(b+1) F(a,b) = r^(a+1) u^(b+1).
```

The [checker](../../crates/verify/src/binomial_log/odd.rs) differentiates
the proposed relation. Divide by r^a u^b and multiply by t(1−t), t=r².
The polynomial has degrees at most 1, 1 and 5 in a, b and t. The checker
requires zero on a 2 by 2 by 6 grid. Odd parity fixes the constant.

This is a known incomplete beta recurrence. For positive parameters
put α=(a+1)/2, β=b+1 and t=r². Then F is half the incomplete beta
integral. Removing the normalization in [NIST DLMF 8.17.21](https://dlmf.nist.gov/8.17.E21)
gives this relation. The derivative argument also handles negative
exponents without using a divergent integral from zero. This comparison
does not settle priority for all the binomial sums.

## Why it sums the series

Use the [generating function](BINOMIAL_LOG.md#generating-function)
D=1/(1−(2h+1)r²). Include n=0 temporarily. Multiply the series by x^d.
Its derivative in x is x^(d−1) D. Multiplying by dx/dr gives
r^(d−1) u^(hd−1). Only finitely many terms have negative powers.
The rest converge locally inside the stated branch. Odd parity fixes
the constant, including for d<0. The desired sum is therefore

```text
F(d−1,hd−1)/x^d − 1/d.
```

For d>0 start at b=0 with r^d/d. Step upward using the learned rule.
The left coefficient is odd and nonzero. For d<0 start at b=−1 with
atanh(r) plus the sum of r^i/i for i=d,d+2,…,−1. Differentiate and
sum the finite geometric progression to check this start. Step downward
using b≤−2. The divisor 2(b+1) cannot vanish.

## Independent calculation and limits

Replay expands u^(hd−1) directly for positive d. For negative d put
m=(1−d)/2 and n=1−hd. Expand t^(−m)(1−t)^(−n) at zero and one.
The coefficients of t^(−j) and (1−t)^(−j) are binom(m+n−j−1,m−j)
and binom(m+n−j−1,n−j) on their respective ranges. Removing both
principal parts leaves a polynomial that tends to zero at infinity.
Integrate the first powers directly. For K_j with derivative u^(−j),
start with K₁=atanh(r) and use

```text
(2j−2) K_j = r/u^(j−1) + (2j−3) K_(j−1).
```

Differentiation proves this last step. The verifier uses these independent
values for A and B. The convergence and integral arguments are written.
Rust checks the polynomial identity and each finite result exactly.

The implementation limits h to 1 through 12, |d| to 15 and h|d| to 72.
The test uses r=1/(2h+1) and 1/(2h+3). All 276 cases passed, including
228 with |d|>1. Direct rational intervals agreed with a tail below
10^−32 on each side. Since |2n+d|≥1 the [old geometric bound](BINOMIAL_LOG.md#reverse-search)
applies without a weight. At most 142 series terms and 33 logarithm
terms were needed. The two original shifts recovered 48 old combinations.
All points belong to one construction.

Build the release programs as in [README.md](README.md). Run
`python3 tools/v9/odd.py` to recover the rule and regenerate
[the evidence](odd.json). Run `python3 -I tools/v9/replay_odd.py`
for independent replay without discovery.

## Integer denominators and the missing term

For even d, write 2n+d as 2(n+s). Divide the result below by two.
This calculation also works for every integer j≥2 in place of 2h+1.
Use 0<t<1/j, u=1−t, z=t u^(j−1), v=t/u and C_n=binom(jn,n).
Define S_s by summing

```text
C_n z^n / (n+s)     for n≥1 with n+s≠0.
```

For s<0 this definition explicitly omits one index. The original
expression containing a division by zero remains undefined.

For example, j=2 and t=1/6 give z=5/36. For s=−1 start at n=2.
The sum is 1/18 + (5/9) log(6/5). For s=1 start at n=1.
The sum is 1/5.

### Derive the two branches

As before D=1/(1−jt) sums C_n z^n from zero. The same generating
function argument uses j−1 in place of 2h. For positive s the derivative
of z^s (S_s+1/s) in t is t^(s−1) u^((j−1)s−1). The value at zero
is zero. Integrate the polynomial from zero to t. The search expands
in u. The verifier expands in t.

Now take s=−m with m≥0. Let T be the sum of C_n z^(n−m)/(n−m)
from n=0 with n=m omitted. Its constant in z is zero. Then

```text
dT = (z^(−m) D − C_m) dz/z
   = (1+v)^(jm) dv/v^(m+1) − C_m dz/z.
```

The second line uses z=v/(1+v)^j. Integration gives

```text
T = sum over 0≤i≤jm, i≠m of binom(jm,i) v^(i−m)/(i−m)
    + j C_m log(1+v) − K.
```

When m>0, S_(−m)=z^m T+1/m removes the n=0 term.
When m=0, S_0=T=j log(1+v).

### Recover the constant

H_N is the sum of 1/i from 1 to N, with H_0=0. In v, the original
series for T has constant −K from its negative powers of z. Substituting
z=v/(1+v)^j in those terms gives

```text
K = sum over 1≤k≤m of C_k C_(m−k)/k
  = j C_m (H_(jm) − H_((j−1)m)).
```

The [Rust search](../../crates/discover/src/generalize/binomial_log/integer.rs)
computes the first line. It fits K/(j C_m) in the supplied basis
1, H_m, H_((j−1)m), H_(jm). Six samples at j=2 leave the middle
two columns equal. The engine rejects this fit. The pairs (j,m)
(2,1), (2,2), (3,1), (4,3) give unique weights (0,0,−1,1).

To prove the second line, the constant in z of a Laurent series f(v)
is the constant in v of f(v) times 1−jv/(1+v). This follows by
substitution in the coefficient integral of f dz/z about zero.
Thus the constant in z of v^(−k) is j(−1)^k for k≥1.
Apply this to the integrated expression for T. Its zero constant
requires K/j to be the coefficient of v^m in

```text
(1+v)^(jm) log(1+v).
```

Differentiate the coefficient binom(N,m) with respect to N at N=jm.
The product of the m linear factors gives exactly the harmonic difference
above. The [checker](../../crates/verify/src/binomial_log/integer.rs)
also tests the fitted rule at m=0 and its increment with N fixed.
The ratio binom(N,m)/binom(N,m−1) is (N−m+1)/m. Its logarithmic
derivative is 1/(N−m+1). After clearing denominators the increment
test is affine in N and m. Two values of each suffice. This check
applies to the rule even when an individual sum needs no correction.

There is a separate precedent for this finite sum. In the
[Hagen–Rothe convolution](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i1p40/pdf#page=6)
set n=m, b=j and c=jm. Differentiate in a at zero. The k=0 factor
is constant after cancellation. Each k>0 contributes C_k C_(m−k)/(jk).
This gives the same result. The connection is our derivation from the
published identity. Priority of the entire shifted series is open.

### Independent check in t

The verifier integrates t^(−m−1) u^(−N−1) with N=(j−1)m.
It removes C_m log z to account for the missing term. The remaining
logarithm is −j C_m log u. The partial fractions at zero and one
give rational terms with powers t^(−i) and u^(−i). Their constants
in z are −(j−1) and 1 for i≥1. To see this use the same coefficient
integral with dz/z = (1−(j−1)t/u) dt/t. Subtract these constants
separately. This method does not use the search expansion in v.
The verifier also computes the logarithm coefficient convolution
at each missing index. The analytic steps above are written proofs.

Run `python3 tools/v9/integer_shift.py` to regenerate
[the integer cases](integer_shift.json). For offline replay run
`python3 -I tools/v9/replay_integer.py`. The grid uses j from 2 to 25,
t=1/(3j), and shifts 0, ±1, ±2, ±3, ±6, ±13, ±24 with j|s|≤144.
All 244 cases passed. Each of the 110 negative shifts needed a nonzero
correction. The 24 zero shifts gave the logarithm alone. The 110 positive
shifts gave rational values. Direct rational intervals agreed in every
case with both tails below 10^−32. They used at most 169 series terms
and 41 logarithm terms. The four training pairs are included in these
counts. The cases test one construction and give no independent group
or novelty credit.
