# Literature and overlap review

The review covers selected rows of the [catalog](CATALOG.md). A date below
identifies evidence of prior work. It does not establish who first found a formula.

## Row 135. Logarithm of two

The [written proof](PROOF_135.md) gives the exact value. No exact earlier
statement was found in the sources below. Priority remains open. Let C(a,b) denote a binomial
coefficient. Add the following terms from n = 1 to infinity.

```text
ln(2) ≈ 57/80 - 1053/49280 + 14337/6223360 - ...

                C(3n,n)              1 - 20n
term = (-27/4)^n --------------- ---------------------
                C(2n,n) C(6n,2n)  6n (4n-3) (4n-1)
```

This follows by expanding the factors in row 135. In particular,
7/(4n-3) - 2/(4n-1) = (20n-1)/((4n-3)(4n-1)).
An equivalent form starts at m = 0. Set U(0) = 1 and use

```text
U(m+1)     -(m+1)(m+1/4)(m+3/4)
------ = -------------------------
 U(m)    4(m+3/2)(m+7/6)(m+11/6)

ln(2) = (3/80) sum over m >= 0 of (20m+19) U(m).
```

The signed ratio of successive terms tends to -1/4.
The direct factorial check in test_series.py agrees with ln(2) at 2,400
and 2,500 terms. The interval check uses the full infinite tail.

Queries included “20k-1” with “4k-3”, “4k-1” and “log 2”, the shifted
“20n+19” with “hypergeometric”, “1/4” and “log 2”, the parameters
“7/6” and “11/6” with “3/4” and “log 2”, and the 6n, 3n and 2n
binomial factors. We also inspected related papers on
[binomial series](https://arxiv.org/abs/2307.03086),
[hypergeometric recurrences](https://arxiv.org/abs/2212.09965)
and [Wilf–Zeilberger seeds](https://arxiv.org/abs/2312.14051).
Different index shifts, recurrence transformations and parameter specializations
can obscure a match. A search of PDF text cannot rule them out.

### Comparison with earlier work

The same factorial ratio has a second binomial form,

$$
K_n=\frac{\binom{4n}{2n}}{\binom{3n}{n}\binom{6n}{3n}}.
$$

- [Hou and Sun, Eq. (1.41), page 7](https://arxiv.org/pdf/2310.03699#page=7)
  give this ratio with the same denominator $n(4n-1)(4n-3)$.
  They credit Chu and Zhang (2014), Example 47. The power is $16^n$,
  the numerator is $22n^2-17n+3$, and the value is $2\pi$.
  The shared factors do not give the same series.
- [Zuniga, Part I (2025), Eq. (59), page 14](https://arxiv.org/pdf/2506.08245#page=14)
  gives the general coefficient. Set $m=2$, $\nu=1$, $N=3$ and
  $\lambda=27/4$. His $M(n)$ becomes $27^n K_n$. Multiplication by
  $(-1/4)^n$ gives our exponential factor times $K_n$. The table below
  Eq. (59) lists $(1,2)$, which reverses the two parameters. That table
  does not list $(2,1)$. Equations (61) and (62) give the beta integral
  method used here. The coefficient alone does not specify the numerator.
- I checked the paper and its [TeX source](https://arxiv.org/src/2506.08245),
  including the appended code. I also checked [Part II](https://arxiv.org/abs/2506.10321),
  [Bala's logarithm series](https://oeis.org/A002117/a002117.pdf#page=6),
  and Zuniga's [first](https://mathoverflow.net/q/463436) and
  [second](https://mathoverflow.net/q/466853) discussions.
  Further searches used both binomial forms, the fractions 57/80 and
  1053/49280, 20k+19, 27/16 and the imaginary quadratic parameter below.
  The search cannot exclude an equivalent formula in another form or an
  unpublished calculation.

### How a complex parameter gives the series

This comparison is separate from the real proof. It explains the connection
to [Zuniga, Eqs. (16) and (17)](https://arxiv.org/pdf/2506.08245#page=4)
and his [use of complex logarithms](https://arxiv.org/pdf/2506.08245#page=12).
The parameter choice and algebra here are our calculation.

Take $p=(-1+i\sqrt{15})/2$, $r=(p-1)/(p+1)=(3+i\sqrt{15})/4$,
and $z=r^2$. Then $|p|=2$ and $z^3/(1-z)=27/16$.
The real part of the integral of $2r/(1-zx^2)$ from zero to one is
$\ln|p|$. This follows by differentiating
$\ln|(1+rx)/(1-rx)|$. Put $t=x^2$. Then

$$
(1-zt)\left(1+zt+\frac{z^2 t^2}{1-z}\right)
=1+\frac{27}{16}t^2(1-t).
$$

The real part of $2r$ times the second factor is
$(24-54t+27t^2)/16$. This gives exactly $P(x)/(1-q(x))$ in the proof.
Here $|z|=3/2$, so the original power series in Eq. (16) cannot be
used directly. The factored denominator gives a convergent expansion
on the full interval. This distinction matters when assessing priority.

## Prior formulas and consequences

| Row | Evidence |
|---|---|
| 71 | The product reduces to 1/C(4n,2n) after including x^n. See the series with 10n-1 on [page 3 of Sun's paper](https://arxiv.org/pdf/2506.01870#page=3). |
| 137 | The numerator simplifies to 22n-1. [Sun, remark 4.15, page 35 of version 4](https://arxiv.org/pdf/2307.03086v4#page=35) gives the same Catalan formula and credits Chu and Zhang, example 50 (2014). |
| 44, 144 | See [Sun, equations 3.14 and 3.15](https://arxiv.org/pdf/1010.4298#page=21). The sign in row 44 uses (-1)^n. |
| 149, 152 | These are [Sun, equations 3.5 and 3.8](https://arxiv.org/pdf/1010.4298#page=19). |
| 147–149 | The [derivation](DERIVATION.md) gives a direct route. The values also follow from earlier inverse binomial sums. See below. |

In [Davydychev and Kalmykov, equations 2.19 and 2.20](https://arxiv.org/pdf/hep-th/0303162#page=6),
take u = 2 and theta = pi/2. Twice equation 2.20 minus three times
equation 2.19 cancels the log-sine terms. The result is row 148.
The identity 2H(2n)-3H(n)+2/n = 2H(2n-1)-3H(n-1) aligns the indices.
Row 147 then follows by summation by parts. The same combination of
[equations 2.35 and 2.36](https://arxiv.org/pdf/hep-th/0303162#page=9)
gives row 149 since Cl3(pi/2) = -3 zeta(3)/32.

## Earlier project runs

A direct comparison with the [ten-template catalog](../ten_search/CATALOG.md)
gives the following row pairs. The left ID is the current row.

```text
2 -> 14    4 -> 8     6 -> 11    8 -> 10    10 -> 9
12 -> 12   13 -> 15   15 -> 4    16 -> 3
```

For row 13, remove the zero weights and regroup the old blocks.
Rows 65, 66, 67, 68 and 72 also reproduce rows 4, 2, 1, 8 and 9 of the
earlier local factorial scan in results/discovery/v7-series-scan/proposed.jsonl.
Row 72 divides the old coefficients by four. This is a lower bound on overlap.
The filter does not compare a series with every continued fraction or
transform in the project. The experiment has no confirmed priority claim.
