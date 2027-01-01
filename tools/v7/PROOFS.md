# V7 proof ledger

The row format is `[constant,A,B,[p,q,r,s]]`. Coefficients descend in degree.
Write F for A(0) plus the generalized continued fraction with numerator B(n)
and denominator A(n), starting at 1. The claim is F=(pC+q)/(rC+s).
All IDs below refer to the sorted `final/classes.json` from the recorded run.
Each class has one representative and the list of its raw records.

**Evidence boundary.** The Rust kernel checks rational tail enclosures and
matrix identities. The arguments below use analysis and cited theorems outside
that kernel. Keep the complete equality at `numeric` in the machine archive.
The 500-digit checks alone do not imply equality. No priority claim is made.

## Convergence and transport

Let P,Q be the numerator and denominator continuants. Start their columns at
(1,0) and (A(0),1). At step n use X(n)=A(n)X(n−1)+B(n)X(n−2).
The kernel checks every initial Q and a lower bound L for
r(n)=σ Q(n)/Q(n−1), σ=±1. It checks the base at 128 by exact substitution.
For all larger n it requires L>0, σA>L and (σA−L)L(n−1)+B>0.
These imply r(n)≥L(n) by induction, since r(n)=σA+B/r(n−1).
Both signs of B are allowed. A positive constant term and nonnegative
coefficients after translation prove each strict polynomial inequality.

For consecutive convergent differences Δ, the determinant identity gives
|Δ(n+1)| ≤ ρ|Δ(n)| if |B(n+1)| < ρ L(n)L(n+1).
The kernel checks both inequalities with ρ=99/100. The remaining absolute
error after step N is at most |Δ(N)|ρ/(1−ρ). The enclosure at N=2048 uses
integer division at scale 10^520 and two extra units for outward rounding.
See `verify::pcf::tail::enclose` and `tails.jsonl`. All 63 representatives pass.
The constant intervals in the search program are separate from this check.

For simple equivalence, remove finite prefixes by the inverse update
F(n+1)=B(n+1)/(F(n)−A(n)). Work in projective coordinates.
Normalize by A(n). The remaining numerators are B(n)/(A(n−1)A(n)).
Thirteen consecutive equal values imply a polynomial identity after
cross multiplication, since the degree is at most 12. Check the normalized
target matrix as well. The kernel checks each of the 442 resulting diagonal
matrix certificates. The normalized tail argument also applies to the bases
in the `analysis` field. Finite prefix denominators at the target can be
checked by rational enclosure. The inverse images of the finite nonzero
targets in this ledger are nonsingular.

For the additional links, let T be the product of the continuant matrices,
including the initial translation. The columns of T are consecutive
continuants. The kernel verifies a polynomial matrix U with nonzero
determinant on the tail, scalar multipliers without zeros, and the initial
boundary. Consequently T1(n)U(n) is a nonzero scalar multiple of H T2(n),
where H is the first target matrix times the adjugate of the second.
The distance of each normalized column of T1 from the limit line decays
geometrically by the tail bound. The relative norm of the residual matrix
after right multiplication increases by at most the condition number of U.
This grows at most polynomially by the adjugate formula. The residual still
tends to zero. Both columns of H T2 converge in direction to the same line,
so that line must be the limit line of T1. This argument avoids division
by a single column that could cancel. Equality at either end now implies
equality at the other. A common rescaling of A and B by h and h² multiplies
F by h. In the link from 8 to 47, multiply each denominator at n by n+1
and each numerator by n(n+1). This leaves F unchanged.

## Moment proofs for IDs 0–36 except 4, 9, 23, 25 and 26

Use the exact base and parameters in `classes.json` under `analysis`.
Write A(n)=tn+d, B(n)=cn²+kn, D(x)=1−tx−cx².
On [0,R] choose a positive integrable weight w with w(0)=1,
D(R)w(R)=0 in the limiting sense, and
(Dw)'=−[d+(c+k)x]w. Let m(n) be the integral of x^n w.
Integration by parts gives d m(0)+(c+k)m(1)=1 and

    n m(n−1) = (tn+d)m(n) + (cn+c+k)m(n+1).

Thus y(n)=m(n)/n! satisfies y(n−1)=A(n)y(n)+B(n+1)y(n+1).
The continuant determinant gives
|P(n)m(0)−Q(n)| = |B(1)⋯B(n+1)| y(n+1).
For the listed bases, |Q(n)|≥λ^n n!, with λ in the witness.
Indeed A(1)≥λ and t+d/n+min(0,c+k/n)/λ≥λ for n≥2.
It suffices to check 1/n=0 and 1/2 by concavity. The special rows with
t=7 use λ=2 and those with t=6 also use λ=2.
Since m(n)≤R^n m(0) and |c|R<λ, the error divided by Q(n) tends to zero
by the ratio test. Hence F=1/m(0).

- For t=1, c=0, k=±1 use R=1 and w=(1−x)^(d+k−1) exp(kx).
  The integral for exponent zero is (exp(k)−1)/k. For exponent j>0
  the update is I(j)=(j I(j−1)−1)/k. This also proves the exponential
  reference family by the Taylor remainder formula.
- For t=3, c=−2 use R=1/2 and
  w=(1−x)^(1−d−k)(1−2x)^(d−2+k/2). All listed exponents at R exceed −1.
  Substitution u=(1−2x)/(1−x) gives the integral of
  u^(d−2+k/2)(2−u)^(k/2−1) from 0 to 1.
  For even k expand in powers of 2−u. The only logarithm is ln 2.
  For odd k put u=2z²/(1+z²). The integrand becomes
  2^(d−1+k) z^(2d−3+k)/(1+z²)^(d−1+k) on [0,1].
  Expand the even power using z²=(1+z²)−1. For the integrals J(j)
  of (1+z²)^(-j), J(1)=π/4 and
  (2j−2)J(j)=(2j−3)J(j−1)+2^(1−j) for j≥2.
  Nonpositive j give polynomials. At k=1 this is also the sine-moment
  family in the public bank, with m(0)=2^d times the integral of
  sin^(2d−2) from 0 to π/4.
- For t=2, c=1, d=k+1 odd positive, R=√2−1 and w=D^(d/2−1).
  Put 1+x=√2 cos θ. The integral becomes 2^j times the integral of
  sin^(2j) from 0 to π/4, j=(d−1)/2. Integration by parts yields
  I(0)=π/4 and j I(j)=(2j−1)I(j−1)−1/2.
- For t=7, c=8 take R=1/8. For (d,k)=(4,−4),(12,4),(5,−12) the weights
  are (1−8x)^(-1/2)/(1+x), (1−8x)^(1/2)/(1+x), and
  (1−8x)^(-1/2)/(1+x)². Put z=√(1−8x). Integrate on [0,1] the functions
  2/(9−z²), 2z²/(9−z²), and 16/(9−z²)², respectively.
  The results are ln(2)/3, 3 ln(2)−2, and (4 ln(2)+3)/27.

## Elementary specializations

- ID 23 uses the same moment proof with t=6, d=9, c=−1, k=−2,
  R=3−√8 and w=√D. Integrating √((3−x)²−8) gives 3/2−2 ln 2.
- ID 4 follows from [DLMF 4.25.1](https://dlmf.nist.gov/4.25.E1)
  at i/2 by taking the reciprocal hyperbolic tangent. IDs 9 and 26
  use [DLMF 4.25.4](https://dlmf.nist.gov/4.25.E4) at i/3 and 3i/5.
  The principal values of atanh are ln(2)/2 and ln 2. Scaling the
  denominators by 3 and 5 gives the two bases.
- ID 25 follows from ID 7 by the checked link.

## Two generating functions

For IDs 37 and 39 put q(n)=P(n−1)/(n!)² and r(n)=Q(n−1)/(n!)².
Their initial pairs are (1,1) and (0,1). Both satisfy
(n+1)²u(n+1)=(3n²+3n+1)u(n)−b(n)u(n−1).
Here b(n)=2n² for ID 37 and n(2n−1) for ID 39.
Induction gives q(n+1)≥q(n)>0. The determinant gives increasing r(n)/q(n).
For the generating functions Q,R below, the differential equations follow
by summation. Their regular solutions extend to 0<t<1/2, and their series
converge there because no other singularity lies inside that disk.
In both cases Q diverges at 1/2. Thus R/Q has the same limiting value as
the increasing ratios of coefficients, by positive weighted averaging.

For ID 37, set D=t(1−t)(1−2t) and Ly=(Dy')'−(1−2t)y.
Then LQ=0 and LR=1. Let f(z) be the Gauss hypergeometric function
with parameters (1/2,1/2;1). Its equation gives Q=f(4t(1−t)) and
a second solution H=f((1−2t)²). The logarithmic term of f at 1 is
−log(1−z)/π, from [DLMF 19.12](https://dlmf.nist.gov/19.12).
The derivative of D(Hy'−H'y) is H Ly. At zero the boundary value is
y(0)/π. As t tends to 1/2, H tends to 1 and is regular. Integrating
(y/H)' shows that the ratio of logarithmic coefficients R/Q tends to
π times the integral of H on [0,1/2]. With modulus k=1−2t this equals
the integral of the complete elliptic integral K(k) from 0 to 1.
Integrate first in k to obtain the integral of θ/sin θ on [0,π/2].
Integration by parts gives −2 times the integral of log tan x on [0,π/4].
Substitute u=tan x and integrate the geometric expansion of 1/(1+u²)
against −log u. The absolute integrated series converges and gives 2G.
Thus F=1/(2G).

For ID 39, Ly=(1−t)[t(1−2t)y''+(1−5t)y'−y].
Again LQ=0 and LR=1. Direct substitution gives Q=(1−2t)^(-1/2).
Setting R=Qv gives (t√(1−2t)v')'=1/(1−t), v(0)=0.
Thus v(1/2) is the integral of −log(1−t)/(t√(1−2t)) on [0,1/2].
Set √(1−2t)=tanh x. The integral becomes twice the integral of
2 log(1+exp(−2x))−log(1+exp(−4x)) on [0,∞).
Termwise integration gives 3ζ(2)/4. Hence F=4/(3ζ(2)).
See also [Kadyrov et al., Theorem 1.5](https://arxiv.org/pdf/2103.03554).

## Remaining bases and proof sources

- ID 40 is [Kadyrov et al., Theorem 1.6](https://arxiv.org/pdf/2103.03554),
  with 18/π²=3/ζ(2). ID 43 is the [Franel-number theorem](https://doi.org/10.1007/s00283-025-10497-9),
  with 24/π²=4/ζ(2).
- IDs 45 and 62 use the [Apéry recurrences](https://sites.math.rutgers.edu/~zeilberg/purdue22/vdp.pdf).
  Divide P(n−1) and Q(n−1) by (n!)^s, with s=2 or 3. The resulting
  recurrence is (n+1)^s u(n+1)=A(n)u(n)±n^s u(n−1), with plus for
  s=2. The initial pairs are (1,3),(0,1) or (1,5),(0,1).
  Multiplying the second solution by 5 or 6 gives the standard companion
  whose ratio to the first tends to ζ(s). ID 62 changes the sign of A
  and F. These steps give the stated transforms.
- IDs 60 and 61 use [Singh's telescopers](https://github.com/mag-and-krotons/ramanujan-machine-proofs/blob/bfb4b9c6e4ff201135c21142b9283affeed47c72/zeta3/PROOF.md).
  The independent check in `zeta3.py` clears the two rational identities.
  For N≥0 define R1 as the product of (t+j/2)² for 0≤j<N divided by
  the product of (t+j)² for 0≤j≤N. For R2 use (t+j+1/2) above and
  (t+j)³ below. Sum −R1'/2 and R2 over t=1/2,3/2,... to get L1,L2.
  The script checks the forward difference in t after division by R.
  For R1 differentiate before summing. The double and single zeros at
  1/2 and decay at infinity remove the boundary terms.
  Use the positive orientation of A. Write U=P(N−1)/(N!)³ and
  V=Q(N−1)/(N!)³. With λ=7ζ(3)/8, the checked recurrences and the
  initial values at N=0,1 give L1=8λU−8V and 2^N(N!)²L2=8λU−12V,
  respectively. For the second initial value use
  (t+1/2)/(t³(t+1)³)=(t^(-3)+(t+1)^(-3)−t^(-2)+(t+1)^(-2))/2.
  Pairing factors gives |R1'|≤(4N+2)/t³ and R2≤1/(t³(N!)²).
  The U recurrence gives U(N+1)≥2U(N) in the first case for N≥1,
  and U(N+1)≥3U(N) in the second for N≥1. Check the first step
  directly, then substitute the previous ratio bound. Division by U
  now gives V/U tending to λ and 2λ/3. Restore the negative sign for
  ID 60. The source is a public proof manuscript, not a kernel axiom.

## Link index

The remaining IDs follow from the preceding bases by the verified matrix
argument. The input in `transport-final.jsonl` contains U and its scalar
factor. The replay output in `links-final.jsonl` contains the exact goals
and certificates. Each arrow below corresponds to one row.

| Base | Other IDs |
| --- | --- |
| 7 | 25 |
| 8 | 47 |
| 37 | 38, 41, 44, 48, 50, 53, 54, 57, 58 |
| 39 | 42, 46, 49, 51, 55, 56, 59 |
| 40 | 52 |

The literature review used the source links above and [the authors' tables 3–5](https://arxiv.org/pdf/1907.00205)
on 2026-12-30. Queries included the exact polynomials, reciprocal targets,
Franel numbers, Apéry recurrences and the Ramanujan Machine proof list.
The review does not establish priority for any representative.
