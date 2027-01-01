# Analysis rules for the two central-binomial PCFs

This is an extension of the [PCF analysis rules](../replay/README.md).
The L0 ordered-field kernel has no added axioms. The extended checker uses
the following general lemmas of real analysis. Their proofs are given below.
The code checks the polynomial conditions and binds them to external claims.
A reader still has to trust or review the analytic steps. The verifier does
not infer equality from a numerical residual or from an ID.

## Independent derivation by two pullbacks

Let G(z) be the power series with coefficients ((1/2)_k/k!)². Its recurrence
gives z(1−z)G''+(1−2z)G'−G/4=0. Termwise binomial expansion and the
Wallis integral give G(z)=(2/π)∫₀^{π/2}(1−z sin² t)^(-1/2)dt.
Thus G(1−z) grows as −log(z)/π as z decreases to zero. More precisely,
substitute x=cos t. On [0,1/2] replace
1/(√(1−x²)√(z+(1−z)x²)) by 1/√(z+x²).
The difference is bounded by a constant times x²/√(z+x²).
The rest of the integral stays bounded. The elementary integral is
asinh(1/(2√z)). Abel's identity, or differentiating the product below,
now gives

    z(1−z) [G'(z)G(1−z)+G(z)G'(1−z)] = 1/π.

Indeed the left side is constant. Integrating the derivative of
G(1−z)/G(z) near zero identifies that constant by the logarithmic term.

Put H(x)=Σ ((1/2)_k/k!)³ x^k. Then G(z)²=H(4z(1−z)) near zero.
For a derivation, write the equation of G as y''+P y'+Q y=0.
The product Y=y² satisfies

    Y''' + 3P Y'' + (2P²+P'+4Q)Y' + (4PQ+2Q')Y = 0.

This follows by eliminating y'². Substitution x=4z(1−z) reduces this
equation to [θ³−x(θ+1/2)³]H=0, θ=x d/dx. The analytic solution with
constant term one has exactly the coefficients above. Continuation on
0<z<1/2 needs no branch change.

Take integer N between 3 and 8. On 0<u≤1/2 put
R=u^N, S=1+R−(1−u)^N. Write α<β for the roots of z²−Sz+R=0.
They lie strictly between zero and one. At
x=u^(N−1)/(u^(N−1)+(1−u)^(N−1)) the quadratic is
−x(1−x)[1−u^(N−1)−(1−u)^(N−1)]<0 and its endpoint values are positive.
The derivative z'=(S'z−R')/(2z−S) is positive for each root since x=R'/S'.

For each root put D=2z−S, A=S'z−R', B=(S''z−R'')D²+2S'AD−2A²,
C=(S'''z−R''')D⁴+3S''AD³+3S'BD−6AB. Implicit differentiation gives
z'=A/D, z''=B/D³ and z'''=C/D⁵. Set h=z(1−z).
Removing the first derivative in the equation for G gives the normal
form with potential (1−h)/(4h²). Under substitution by z(u), the solution
Y=√(h/z')G(z) satisfies Y''+V Y=0 where

    V = z'² (1−h)/(4h²) + z'''/(2z') − 3(z''/z')²/4
      = [A⁴ D² (1−h) + (2AC−3B²) h²] / (4 A² D⁴ h²).

The checker verifies equality of V for both roots. D⁴ is common. Reduce
the remaining numerator and denominator modulo the monic quadratic to
linear functions of z. Their two coefficient vectors must have determinant
zero. With weights 1 for u and N for z, reduction does not increase degree.
The weights of D,A,B,C,h are bounded by N,2N,4N,6N,2N. Thus the numerator
has weight at most 12N, the denominator after cancellation at most 8N.
The checker tests 21N+1 distinct integers with exact arithmetic and no
division. This proves the polynomial identity, including at evaluation
points outside the analytic interval.

As u tends to zero, β~Nu and α~u^(N−1)/N, with convergent local power series
after factoring these leading powers. Consequently Yβ~√u and
Yα~√(u/(N−1)). Their quotient has a finite limit. Its derivative equals
a constant Wronskian divided by Yα². A nonzero constant would cause
logarithmic divergence. Therefore

    G(β)=m G(α),   m²=(N−1) β' α(1−α) / (α' β(1−β)).

At u=1/2 write r=2^(−N), δ=β−α=√(1−4r), t=2Nr and
h₀=4N(N−1)r−2t². Then β=1−α, α'=β'=t, α''=h₀/δ,
β''=−α'', m=√(N−1) and m'/m=δt/r−h₀/(δt).
Differentiate G(β)=mG(α) before substituting. The Wronskian above gives

    1/π = m δ θH(4r) + r m'/t H(4r).

All signs are fixed by positivity. The checker requires p,q,j>0,
p²=j²(N−1)δ² and (p−q)δ² t²=p r h₀. Thus, since
(1/2)_k/k!=binom(2k,k)/4^k,

    Σ (p k+q) binom(2k,k)³ / 2^((N+4)k) = j/π.

The two outputs give N=4 and 8. The search enumerated both signs of
2^k for k=7 through 20, 1≤p≤64, 1≤q≤16, gcd(p,q)=1 and 1≤j≤64.
The nearest integer only proposes j. The independent pullback test does
not rely on that estimate. This extension was guided by the known series.
For the (42,5) source see [Osburn and Zudilin, opening formula](https://arxiv.org/pdf/1504.01976).
The derivation above uses no supercongruence or named PCF equality.

## From the series to an ordinary PCF

Let U(k)=(2k−1)³(pk+q), V(k)=2^(N+1) k³(p(k−1)+q).
Normalize the series terms by q. Then t₀=1 and t_k/t_(k−1)=U(k)/V(k).
Their sums S_m increase to j/(qπ), strictly above one.
Consider the auxiliary PCF with b₀=1, b_k=V(k)+U(k), a₁=−U(1),
a_k=−U(k)V(k−1) for k≥2. Its continuants are
P_m=∏_{k=1}^m V(k) and Q_m=P_m S_m. The initial step follows by substitution.
For the inductive step the terms involving U(k) in the second column
produce U(k)P_(k−1)(S_(k−1)−S_(k−2))=P_k t_k.
This proves the formulas and excludes a pole. Removing the auxiliary
initial term gives the actual output

    A(n)=V(n+1)+U(n+1), B(n)=−U(n+1)V(n),
    F_(m−1)=U(1) S_m/(S_m−1),   F=U(1)j/(j−qπ).

The interval 0<4r<1 proves absolute convergence by the ratio test.
The checker constructs both polynomials and compares the full projective
target. The two asymptotic rates are 1/4 and 1/64. Indeed the nth root
of the adjacent difference tends to the term ratio by the finite identity.
The first-column and second-column norms differ by polynomial factors,
so the same limit holds for |det T|/‖T‖² to the power 1/n. For the two
earlier π groups this invariant equals (√2−1)² and 1/2. For the first
group Q_n/(n Q_(n−1)) follows a recurrence tending to x↦2+1/x on
x≥2, a contraction. For the other it tends to x↦3−2/x on x≥2,
again a contraction, with the lower bound from the cone. These limits
separate the four groups under the polynomial matrix convention. The
construction adds one summand per level and takes no even or odd contraction.

## Independent initial terms

For a proved base x=A(0)+B(1)/(A(1)+T), replacing the first three entries
by c,u,v yields c+u(x−A(0))/(B(1)+(v−A(1))(x−A(0))). This equality holds
on every common finite suffix in projective coordinates. The new denominator
is linear in x. Its two endpoint values on the exact tail enclosure must
have the same strict sign. The limit is then finite by continuity. The
checker also requires uB(1)≠0 and compares all four target coefficients.
