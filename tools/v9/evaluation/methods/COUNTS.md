# Learn a counting rule from graph data

## Study 213. Search after a change of variable

[Study 212](SIMPLEX.md#study-212-when-does-a-matching-give-a-basis)
gave four counts for each size n. A set can have a matching or give
a basis. Count either endpoints (w = 1) or probes (w = 2). Write C_n
for the count and put

    a_n = w^(n−binom(n,2)) C_n.
    F(x) = sum over n ≥ 0 of a_n x^n/n!.

The normalization removes the common factor from study 212 including
the required loop. The constant a_0 is one. The [Rust search](../../../../crates/discover/src/generalize/ratio_fit/composition.rs)
gets the seven normalized values at n = 0 through 6. It tries
G(t) = F(t exp(−s t)) for s = 0, 1, −1, 2, −2 in that order. It fits

    Q(t) G'(t) = P(t) G(t)

by exact linear equations. Both degrees are at most two and Q(0) = 1.
The search requires a unique normalized solution at the proposed
degrees. It orders pairs of degrees by their sum. A fit must regenerate
the input. The normalization and the set of substitutions were supplied
to the search. They came from the preceding graph argument.

### Why the change works

Let T count rooted labeled trees with an exponential generating function.
A root carries a set of rooted trees on disjoint labels. Thus T = x exp(T).
Write t = T(x), so x = t exp(−t). Decomposing labeled objects into
sets gives exponentials because distributing labels gives multinomial
coefficients and forgetting the order of k components divides by k!.

The branches at z contribute exp(w t) since each neighbor has weight w.
The components with a single loop contribute another exp(w t).
A cycle of k ≥ 3 rooted trees has k rotations and two orientations.
Use every length k ≥ 3 for matchings and only odd k ≥ 3 for bases.
For the appropriate set K of lengths this gives

    G(t) = exp(2w t + sum over k in K of t^k/(2k)).
    G'(t)/G(t) = 2w + sum over k in K of t^(k−1)/2.

The [verifier](../../../../crates/verify/src/relative/log_series.rs)
receives the coefficient list of this last series as a finite prefix
and a repeating tail. It multiplies by Q and compares with P. After
the prefix and all shifts have ended, one complete period suffices.
This checks a formal identity at all orders. The graph decomposition
and substitution have written proofs. They are separate from replay.

### How to compute a count

Extract the coefficient of x^n by taking the coefficient of x^(−1)
in F(x) x^(−n−1) dx. Under x = t exp(−s t) this coefficient is
unchanged. Indeed every power x^j dx with j different from −1 is a
derivative and contributes zero. The form dx/x becomes (1/t−s) dt.
Consequently

    a_n = n! [t^n] (1−s t) exp(s n t) G(t).

Call the series on the right before extraction H. Its equation is

    (1−s t) Q H' = ((1−s t)(P+s n Q)−s Q) H.

Starting at H(0) = 1, the coefficient at each degree determines
the next one because the factor on the left has constant term one.
The learner computes only the required terms. It uses exact rationals.

### Results and prior work

All four fits chose s = 1. No fit passed at s = 0 in these degree
bounds. For bases the fitted fraction is 2w + t²/(2(1−t²)).
For matchings it is 2w + t²/(2(1−t)). Each identity passed formal
replay. Five damaged inputs failed. All 232 predictions from n = 7
through n = 64 matched the independent graph recurrence. These are
checks on a common generating function construction.

The [graph enumeration survey](https://web.mat.upc.edu/marc.noy/uploads/2013/05/enhandbook-419-458.pdf#page=11)
covers the rooted tree function and graphs with one cycle.
[Cycles of given lengths in unicyclic components](https://arxiv.org/abs/2003.03552)
also treats restrictions on cycle lengths. We searched for the two
integer sequences and for counting labeled graphs with odd cycles.
The component method is known. The search does not settle priority
for the application to probe lists.

Run `python3 -I tools/v9/evaluation/methods/composition.py --generate`
after the [study 203 build](DIRECTIONS.md#replay). Without the flag
it checks the [saved coefficients and predictions](composition.json.gz).

## Study 214. How reliable is the matching test at large sizes?

Choose a set uniformly from the matchable endpoint sets at degree one.
Or choose uniformly from the matchable probe sets with distinct
endpoints. Both probabilities of getting a basis tend to zero. Their
common leading estimate is

    exp(1/4) 2^(3/8) Gamma(1/4) / Gamma(1/8) times n^(−1/8).

This is an asymptotic statement about a uniform choice. It does not
predict the performance of a search that ranks sets by cost.

### Written proof

Sum the logarithmic derivatives from study 213 with G(0) = 1.

    Bases       G(t) = exp((2w−1/2)t) ((1+t)/(1−t))^(1/4)
    Matchings   G(t) = exp((2w−1/2)t−t²/4) (1−t)^(−1/2)

Put u = 1−e x. At x = 1/e the tree series T has expansion
1−sqrt(2u)+O(u). To see this, expand x = t exp(−t) at t = 1.
The function u/(1−t)² is analytic with value 1/2. Take its local
square root and invert near 1. The real branch has t < 1.

The power series of T has nonnegative coefficients n^(n−1)/n! for
n ≥ 1, by the labeled tree count. Stirling's formula gives radius
1/e and absolute convergence on its boundary. Its value at 1/e is
one by the real inverse. At every other boundary point |T| < 1 by
strict triangle inequality on the first two terms. The derivative
of t exp(−t) there is nonzero. Thus the compositions extend across
the rest of the circle. The local inverse gives continuation in a
slit neighborhood of 1/e. These facts supply the domain for
[singularity analysis by Flajolet and Odlyzko](https://epubs.siam.org/doi/10.1137/0403019).

After substituting T, the leading terms are

    Bases       exp(2w−1/2) 2^(1/8)  u^(−1/8)
    Matchings   exp(2w−3/4) 2^(−1/4) u^(−1/4).

The relative errors are O(sqrt(u)) in that domain. A leading term
C u^(−a) contributes asymptotically C e^n n^(a−1)/Gamma(a) to the
coefficient of x^n. Dividing cancels w, the factorial and the common
normalization. This proves the estimate for both choices. The analytic
argument is written. The Rust verifier checks the finite computations
and the pole coefficients of the logarithmic derivatives separately.

### Exact checks at larger sizes

The [search](../../../../crates/discover/src/generalize/ratio_fit/composition.rs)
clears denominators in the equation for H. A separate [checker](../../../../crates/verify/src/relative/log_series.rs)
computes derivatives g_k of G at zero directly from Q G' = P G.
It then evaluates the following sum by Horner's rule for n ≥ 1.

    sum for k = 1,...,n of binom(n−1,k−1) n^(n−k) g_k.

This follows by expanding (1−t) exp(n t) in study 213. The checker
also verifies the coefficient of 1/(1−t) in G'/G by −P(1)/Q'(1).
The four coefficients were 1/4 for bases and 1/2 for matchings.
Both calculations agreed on [48 integers](size.json.gz). The checker
rejected a changed pole, index, count and length.

The first two fractions below are rounded from exact counts. The
last column evaluates the leading estimate numerically. At 4,096
it still underestimates both fractions.

| Variables | By endpoint | By probe | Estimate |
|---:|---:|---:|---:|
| 6 | 0.970269 | 0.991251 | 0.640545 |
| 64 | 0.638154 | 0.729086 | 0.476482 |
| 256 | 0.477729 | 0.536680 | 0.400672 |
| 1,024 | 0.371172 | 0.401415 | 0.336923 |
| 4,096 | 0.298096 | 0.312099 | 0.283318 |

Run `python3 -I tools/v9/evaluation/methods/size.py --generate`
after the earlier build. Omit the flag for replay. No novelty claim.
