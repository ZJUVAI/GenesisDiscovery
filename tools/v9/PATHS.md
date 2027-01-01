# Reuse a cancellation proof along different paths

The [three verified pairs](WZ.md) give sums for every integer order
3, 5, 7, ... in the odd case and 2, 4, 6, ... in the two even cases.
Here order s means the value ζ(s), the sum of 1/jˢ over positive j.
This study uses the first five orders of each pair. It counts no new
catalog rows. The method of summing along the diagonal already appears
in [Hessami Pilehrood and Hessami Pilehrood, Proposition 2](https://www2.math.ethz.ch/EMIS/journals/EJC/Volume_15/PDF/v15i1r35.pdf#page=3).

## Path and error

Start at (0,0). H adds G(n,k) and increases n by one. V adds F(n,k)
and increases k by one. A word specifies the order of these steps.
For example HV repeats a diagonal block with two terms. From the
pair identity, the sum of HV equals the sum of VH. A finite path
therefore depends only on its endpoint (N,K).

For the full sequence, the residual after a finite path is exactly
the sum of F(N,k) over k ≥ K. This follows by summing the identity
over k and interchanging adjacent steps. At (0,0) the sum of F(0,k)
has coefficient ζ(s) at degree i in t, where s is the base order
plus 2i. For the alternating k sign divide the coefficient by
1−2^(1−s). The bounds in the [parent proof](WZ.md#why-the-boundary-identity-holds)
show that any repeated word with an H has residual tending to zero.
They also justify coefficient extraction to every order.

For N ≥ 1 remove the outer signs in F(N,K). Change each numerator
factor j²−a t to j²+a t, leaving the denominator unchanged. Call the
result M. Its coefficients dominate the absolute values. Multiply each
coefficient of M by the following factor to enclose the full residual.

| Template | Factor |
|---|---|
| Factorial | (2N+K+1)/(2N) |
| Product | (N+K+1)/N |

For the factorial case the coefficient of the remaining factor
vʲ/(v²−t) decreases with k. Keep its value at K and sum the factorial
ratio. For positive r the sum of k!/(k+r+1)! over k ≥ K is
K!/(r(K+r)!), by subtraction of consecutive terms. Use r = 2N.
For the product case factor the reciprocal denominator as
(k!/(k+N+1)!)² times the product of 1/(1−t/j²) for k < j ≤ k+N+1.
Each coefficient of that product decreases with k. Freeze one factorial
ratio at K and sum the other with r = N. Apply the same normalization
as for the center of the interval.

## Audit

The [Rust search](../../crates/discover/src/generalize/wz_path.rs)
computes truncated power series by adjacent ratios. At fixed N+K
it scans the endpoints attainable by repeating a word of length at
most 32 and minimizes the largest radius across all requested orders.
The [verifier](../../crates/verify/src/wz_path.rs) first checks the full
parent proof. It separately forms each numerator and denominator from
integer products and performs formal power series division. It checks
the exact center and radius. It supports 128 steps and degrees 0 to 6.

The [independent audit](paths.py) also compares each result with the
Euler transform of the alternating zeta series. The j-th inner sum
is the alternating binomial sum of 1/(i+1)ˢ for i from 0 to j.
It is the integral of (1−x)ʲ against the probability density
(−log x)^(s−1)/(s−1)! on (0,1). Thus it lies in [0,1]. Summing these
integrals with weights 2^(−j−1) gives the integral of 1/(1+x), hence
the alternating zeta value. After 512 terms the tail is at most 2⁻⁵¹²
before normalization. The script combines the integer weights first.
It uses exact fractions for all comparisons.

Run these commands from the repository root.

```sh
cargo build --release -p discover --bin wz_path -p verify --example path_replay --example v8_replay
python tools/v9/paths.py
python tools/v9/paths.py --replay-only
```

The [saved estimates](path_proofs.json) cover 36 paths and 180 intervals.
The [results](path_results.json) give the greatest d for which the
absolute error is at most 10⁻ᵈ. Both ends of the reference interval
give the same d. The bound column uses just the Rust error certificate.
At 96 individual steps the base orders gave these results.

| Parent row | Value | Axis | Diagonal | Selected | Selected (N,K) |
|---|---|---:|---:|---:|---|
| 2 | ζ(3) | 62 | 72 | 77 | (68,28) |
| 10 | ζ(2) | 60 | 70 | 75 | (68,28) |
| 45, second pair | ζ(2) | 60 | 87 | 92 | (64,32) |

The checker rejected eight mutations per parent. The result compares
terms at equal cost in steps. It does not measure CPU time or prove an
optimal path for actual error. Each path is a rearrangement of its parent.

## Learn the base-order rule

At a fixed budget B = n+k, let R(n,k) be the ratio of the bound at
(n+1,k−1) to the bound at (n,k). Use n,k ≥ 1. The bound here is for
the constant coefficient in t. The engine computed 36 ratios at budgets
2 through 9, then fit rational functions of increasing total degree.
The [two distinct rules](path_rules.json) are

```text
Factorial  R = n(n+1) / (k(2n+k+1))
Product    R = n(n+1)² / (2(2n+1)k²).
```

To justify the check, remove factors constant at fixed B from the two
base bounds. What remains is (n!)² k! / (2n(2n+k)!) in the first case
and (n!)⁴ (k!)² / (n(2n)!) in the second. Cancellation of adjacent
factorials gives a quotient of degree at most three on each side.
The verifier compares the candidate against direct bound evaluations
on a 7 by 7 grid. After cross multiplication the residual has degree
at most six in each variable, so the grid proves identity.

For each proposed numerator and denominator, the verifier checks
positivity for n,k ≥ 1. It also checks that the next ratio is larger
by cross multiplication at n ≥ 1, k ≥ 2. For these polynomials of
degree at most six in each variable, the finite differences at the
lower corner are the coefficients in the binomial basis. A positive
constant and nonnegative remaining coefficients suffice on the entire
integer domain. Binary search therefore finds the first ratio at least
one, or selects the final endpoint if all ratios are smaller. This
minimizes the base bound, with ties going to smaller n. This test
considers every endpoint, without a word length restriction.

The [audit](path_rules.py) checked budgets 10 through 128 by direct
factorial evaluation. Each of three parents gave 119 correct minima.
The factorial rules used 714 comparisons each and the product rule used
713. Exhaustive selection used 8,092 per parent. The checker rejected
60 mutations. At one million steps the predicted n values were 707,107
and 666,667. The script checked the two adjacent inequalities there.
It did not sum a million terms.

## Cost of selecting an endpoint

[Raw timing data](path_cost.json) give child CPU time. Each process
receives one parent and all 119 budgets. All methods replay the parent.
The scan updates the bounds by exact adjacent ratios. The fit method
learns and verifies a rule before binary search. The reuse method
verifies a saved rule before binary search. Row 10 uses the law from
row 2. Each method runs six times, once in each ordering of the three
methods. The medians include process startup and verification.

| Parent | Scan (ms) | Fit (ms) | Reuse (ms) | Fit / reuse |
|---|---:|---:|---:|---:|
| 2 | 255.271 | 10.809 | 5.699 | 1.90 |
| 10 | 263.265 | 10.770 | 5.872 | 1.83 |
| 45 | 372.323 | 24.014 | 7.189 | 3.34 |

The scan comparison includes the gain from binary search. Only the last
column compares two methods using the same selection algorithm. These
measurements exclude summation and do not measure theorem search time.
The budgets are regression cases. They are not a sealed transfer test.

```sh
cargo build --release -p discover --bin path_rule --bin path_cost -p verify --example ratio_replay --example v8_replay
python tools/v9/path_rules.py
python tools/v9/path_cost.py results/v9/fresh-path-cost
```

## Select an endpoint for several powers

For each budget B from 10 to 128, allow every endpoint (n,B−n) with
1 ≤ n ≤ B. This removes the short word constraint from the first study.
At depth d minimize the largest error bound for orders s, s+2, …, s+2d.
Break ties by taking the smaller n. The bounds concern the remaining
sum. The true error can be smaller.

Write T(n) for the base bound. Divide each bound by T(n). Apart from
positive constants that depend on the order, the results are coefficients
of the following products in t.

- Factorial. Multiply 1+t/j² for j from 1 to n. Divide by 1−t/(B+1)².
- Product. Multiply 1+4t/j² for j from 1 to n. Divide by the product of
  1−t/j² for j from B−n+1 to B+1.

Increasing n adds factors with constant term one and nonnegative
coefficients. Each normalized bound can only increase. Start at the
first minimum of T given by the checked ratio. No point to its right
can improve the score. Move left until T exceeds the best maximum for
the full set. The ratio test implies that all earlier T are at least
as large. This also excludes them for every shorter prefix.

[All 2,499 choices](path_selection.json) matched a separate rational
scan. The search read 1,739 bound vectors across three parents. Full
scans read 24,633. This count excludes ratio tests and gives no CPU
estimate. On row 45 at B=11 the first two depths chose n=8. Depths
2 through 6 chose n=7. In every other case the base choice worked.

```sh
cargo build --release -p discover --bin path_selection -p verify --example v8_replay
python tools/v9/path_selection.py
```
