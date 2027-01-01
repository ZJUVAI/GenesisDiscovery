# Three values from one harmonic weight

The adaptive search produced rows 147 to 149. This is a human-readable
derivation after the search. It uses analysis outside the Rust verifier.
The machine records keep the level `numeric`.

Write $H_n=\sum_{k=1}^n 1/k$, with $H_0=0$. Set

$$
A_n=\frac{2^n}{\binom{2n}{n}},\qquad
B_n=\frac2n-3H_n+2H_{2n},\qquad
S_j=\sum_{n=1}^{\infty}\frac{A_n B_n}{n^j}.
$$

We derive $S_0=S_1=\pi\log 2$ and $S_2=7\zeta(3)/4$.
The ratio $A_{n+1}/A_n=(n+1)/(2n+1)$ tends to $1/2$.
Thus all three sums converge absolutely.

## Why two values coincide

Use $A_0=1$, $B_1=2$ and the identities

$$
A_n(1-1/n)=A_{n-1}-A_n,\qquad
B_{n+1}-B_n=2/(2n+1)-2/n.
$$

Summation by parts gives

$$
S_0-S_1=2+2\sum_{n\ge1}
\left(\frac{A_{n+1}}{n+1}-\frac{A_n}{n}\right)=2-2A_1=0.
$$

## The integral for the other two values

Use the beta integral and its derivative with respect to the second parameter.
At that parameter's value $1/2$ they give

$$
\frac{A_n}{n}=2^{-n}\int_0^1\frac{t^{n-1}}{\sqrt{1-t}}\,dt,
\qquad
\frac{A_n}{n}(2H_{2n}-H_n)
=2^{-n}\int_0^1\frac{-t^{n-1}\log(1-t)}{\sqrt{1-t}}\,dt.
$$

For the second identity, differentiate
$\mathrm B(n,b)=(n-1)!/\prod_{k=0}^{n-1}(b+k)$.
The integrand of the derivative is dominated near $b=1/2$ by
$(1-t)^{-3/4}|\log(1-t)|$. This function is integrable.

Now $B_n=(2H_{2n}-H_n)-2H_{n-1}$.
For $z=t/2$ use $\sum_{n\ge1}H_{n-1}z^n=-z\log(1-z)/(1-z)$.
This follows by summing each $1/k$ over $n>k$.
The powers of $1/2$ make the integrated series absolutely summable,
also with the logarithmic factor. Hence

$$
S_1=\int_0^1\frac{2\log(1-t/2)-\log(1-t)}{(2-t)\sqrt{1-t}}\,dt.
$$

Put $u=\sqrt{1-t}$ and then $u=\tan(\theta/2)$. This gives

$$
S_1=4\int_0^1\frac{\log((1+u^2)/(2u))}{1+u^2}\,du
=-2\int_0^{\pi/2}\log(\sin\theta)\,d\theta=\pi\log 2.
$$

The last integral follows by adding its reflected cosine form and using
$2\sin\theta\cos\theta=\sin(2\theta)$.

For $S_2$, divide both power series by $z$ and integrate from $0$ to $t/2$.
In particular $\sum_{n\ge1}H_{n-1}z^n/n=\log^2(1-z)/2$.
After the same substitution $u=\sqrt{1-t}$, set $L=\log((1+u^2)/2)$.
Then

$$
S_2=2\int_0^1\frac{2\log(u)L-L^2}{1-u^2}\,du.
$$

The numerator equals $\log^2u-\log^2((1+u^2)/(2u))$.
With $u=\tanh v$ the two squares become $f(v)$ and $f(2v)$,
where $f(v)=\log^2(\tanh v)$. This function is integrable at both ends.
Scaling the second integral by two gives

$$
S_2=2\int_0^\infty(f(v)-f(2v))\,dv
=\int_0^1\frac{\log^2u}{1-u^2}\,du
=2\sum_{k\ge0}\frac1{(2k+1)^3}=\frac74\zeta(3).
$$

The last expansion has nonnegative terms, so monotone convergence applies.
