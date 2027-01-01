# Study 273. Check prior work for the series and the path rule

## Row 136

We searched for the summand with numerator 22n−7, denominator
n²(4n−1), and the ratio of binomial coefficients in
[the proof](DIAGONAL.md). We also used the equivalent form starting at
k=0. Write (a)ₖ for the product of k consecutive factors starting at a.

    2π² = Σ (22k+15) (16/27)^k
             (1)ₖ² (5/4)ₖ (3/4)ₖ / [(4/3)ₖ (3/2)ₖ (5/3)ₖ (2)ₖ].

This follows by setting n=k+1. The factor 1/(4k+3) converts the
offset 7/4 to 3/4 and contributes 1/3. Dividing (2)ₖ by (k+1)²
gives (1)ₖ²/(2)ₖ.

Search terms included both numerators with k or n, the factors
4n−1, 4n, 2n and 16/27, and the names Chu, Zhang, Sun and Guillera.
We also searched for the quarter and third offsets with 22k+15.

| Source | Comparison and remaining limit |
|---|---|
| [Guillera, Example 50](https://arxiv.org/pdf/1611.04385#page=5) | The numerator 22n+21 belongs to a Catalan sum. Its target and offsets differ. |
| [Sun, Remark 4.15](https://arxiv.org/pdf/2307.03086v4#page=35) | The factor 22k−1 accompanies a Catalan sum. This is the known row 137. |
| [Guillera, The WZ method and flawless WZ pairs](https://arxiv.org/pdf/2503.00570#page=6) | The displayed numerator beginning with 22n³ has degree three. Its exponential is 4/27. |
| [Hou and Sun](https://arxiv.org/pdf/2604.15172) and [Fast Computing Formulas](https://arxiv.org/pdf/2601.12495) | Text searches for 22n and 22k found no match. A formula split over lines or a different representation can escape this check. |
| [Chu and Zhang, 2014](https://doi.org/10.1090/S0025-5718-2013-02701-9) | We could not retrieve the full paper from the publisher. Other papers refer to specific examples. The remaining examples need comparison. |

## Optimal paths

We searched for greedy, optimal path, fastest convergence, WZ pairs,
Markov, series acceleration, lattice paths and Hurwitz zeta.
[Kondratieva and Sadov](https://arxiv.org/pdf/math/0405592#page=1)
trace this type of series transformation to Markov.
[Hessami Pilehrood and Hessami Pilehrood](https://arxiv.org/abs/1104.3659)
use the Markov–WZ method for Hurwitz zeta identities.
[Earlier work in this repository](PATHS.md) already cites a diagonal
summation rule. We take the transformation and diagonal sums as prior
work. The narrower question concerns a path that minimizes the positive
remainder after **every** fixed number of unit steps.

No exact match surfaced for either the row or that optimization claim
in this limited search. The review leaves priority open for both.
In particular, a known monotonicity theorem in another field might
give the sign argument directly. The proof count does not change.

## A positive match for a generated series

The [period search](PERIODIC.md) also generated a faster path from
row 140. The period (1,1) has a published precedent.
[Hou and Sun, Remark 1.10](https://arxiv.org/pdf/2604.15172#page=12)
credit Chu and Zhang (2014), Example 118. This comparison uses their
printed summand, independently of the inaccessible 2014 full text.

Here j starts at zero. The fitted contribution A/C simplifies to

    (364j²+501j+173) / [36(3j+2)²].

At the start of period j, T is (j!)⁶ divided by
(2j+1)((3j+1)!)². Put k=j+1. The numerator becomes 364k²−227k+36.
Multiplication gives exactly one quarter of their f₁₀(k).
Their sum is 4ζ(3), which agrees with the normalization here.
The match concerns the generated path. It leaves row 136 open.

For row 136 the period (1,2) has cubic numerator
296j³+620j²+438j+105. Searches for the shifted coefficients 296,
−268, 86, −9 and the original coefficients with 27/64 found no
direct match. The [related 296 term](https://arxiv.org/pdf/2603.29973#page=17)
in Remark 5.7 is quadratic and evaluates a multiple of 1/π.
This limited comparison gives no priority credit.
