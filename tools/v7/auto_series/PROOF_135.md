# Formula 135 equals ln(2)

The first three terms are 57/80 − 1053/49280 + 14337/6223360.
The key step is to write every term as the integral of a power of one
polynomial. The powers sum to a geometric series. Its integral is a logarithm.

This is a written proof. The Rust verifier has no rule for this integration.
The [catalog](CATALOG.md) keeps its original evidence level `numeric`.

## Statement

For each positive integer $n$, put

$$
K_n=\frac{\binom{3n}{n}}{\binom{2n}{n}\binom{6n}{2n}},
\qquad
T_n=\left(-\frac{27}{4}\right)^n K_n
\frac{1-20n}{6n(4n-3)(4n-1)}.
$$

We show that $\sum_{n=1}^\infty T_n=\ln 2$.

## Step 1. Get the terms from one integral

On $0\le x\le1$, define

$$
q(x)=-\frac{27}{16}x^4(1-x^2),\qquad
P(x)=\frac{27(1-x^2)^2-3}{16}.
$$

We first show that $T_n=\int_0^1 P(x)q(x)^{n-1}\,dx$.
Set $D=(6n-3)(6n-1)$ and $E=(4n-3)(4n-1)$.
The substitution $t=x^2$ gives a beta integral,

$$
J_n=\int_0^1 x^{4n-4}(1-x^2)^{n-1}\,dx
=\frac{\Gamma(2n-3/2)\Gamma(n)}{2\Gamma(3n-3/2)}.
$$

Expand the binomial coefficients. The identity
$\Gamma(k+1/2)=(2k)!\sqrt{\pi}/(4^k k!)$ gives

$$
K_n=\frac{n!(4n)!(3n)!}{(2n)!(6n)!}
=\frac{n!\,\Gamma(2n+1/2)}{4^n\Gamma(3n+1/2)},
\qquad J_n=\frac{4^n D}{2nE}K_n.
$$

Two extra factors of $1-x^2$ raise the second beta argument from $n$
to $n+2$. The integral then equals $J_n\,4n(n+1)/D$.
Thus

$$
\int_0^1 P(x)q(x)^{n-1}\,dx
=\left(-\frac{27}{16}\right)^{n-1}
J_n\frac{3}{16}\left(\frac{36n(n+1)}{D}-1\right)
=T_n,
$$

since $36n(n+1)-D=3(20n-1)$.

## Step 2. Sum the powers

The maximum of $t^2(1-t)$ on $[0,1]$ is $4/27$ at $t=2/3$.
Thus $-1/4\le q\le0$ and $|P|\le3/2$. The geometric series
converges uniformly. We can integrate its sum term by term.

$$
\sum_{n=1}^\infty T_n=\int_0^1\frac{P(x)}{1-q(x)}\,dx.
$$

The absolute error after $N$ terms is at most $(3/2)4^{-N}$.
Indeed, the exact remainder inside the integral is $Pq^N/(1-q)$,
and $1-q\ge1$.

## Step 3. Evaluate the integral

Write $A=3x^2+3x+2$ and $B=3x^2-3x+2$. Both are positive.
Direct multiplication gives

$$
16(1-q)=(4-3x^2)AB,\qquad
16P=3(4-3x^2)(2-3x^2).
$$

The common factor cancels. The quotient is a logarithmic derivative,

$$
\frac{P}{1-q}=\frac{3(2-3x^2)}{AB}
=\frac12\left(\frac{A'}A-\frac{B'}B\right).
$$

At zero the ratio $A/B$ is 1. At one it is $8/2=4$.
The integral is therefore $\tfrac12\ln 4=\ln 2$, as claimed.

See the [literature comparison](REVIEW.md#row-135-logarithm-of-two)
for earlier work on the same coefficients and method.
