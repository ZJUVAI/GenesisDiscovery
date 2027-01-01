# Transfer between harmonic sums

## What changed

The engine can reuse a checked proof in two ways. It can reduce the list
of terms in its next search. It can also infer a formula that produces
proofs at other orders. We tested both methods on the factorial pair
from [row 10](WZ.md#templates-and-prior-work).

The [repeat run](order_reuse.json) produced these times for the same six
series. Times include independent replay. The CPU budget was 500 ms for
each batch of six. We measured the complete run even when it exceeded
the budget. Only batches that finished before the cutoff received credit.

| Method | Median CPU | Batches within budget | Exact matches after completion |
|---|---:|---:|---:|
| Full fit | 715.46 ms | 0 of 6 | 6 of 6 |
| Limits learned from row 144 | 266.68 ms | 6 of 6 | 6 of 6 |
| Two product rules | 30.90 ms | 6 of 6 | 6 of 6 |

The ratio of full time to product time was 23.15. In the
[first run](order_reuse_first.json) it was 18.31. A build overlapped
the first run. All six orders of the three methods were used once per
run. The driver measured CPU for itself and its children. It included
reading proofs in the engine, parent checks, fitting, process startup,
output and replay. Input preparation and the original discovery of the
parents preceded the timer. The two rules use one fitted generating
function and one supplied shift operation. The gain applies to their
combined use. These are public tests of related sums. The test gives
no credit for independent discovery, priority or additional catalog rows.

## Reproduce

Run from the root. Build both programs before starting the timers.

```sh
cargo build --offline --release -p discover --bin v9 -p verify --example v8_replay
python3 tools/v9/order_transfer.py
python3 tools/v9/order_generator.py
python3 tools/v9/order_shift.py
python3 tools/v9/order_reuse.py
```

For a check without discovery, build only the replay example. Run
`python3 -I tools/v9/replay_orders.py`. It checks 36 saved witnesses
and the parameter law. The count includes repeated controls. It also
compares the 16 output vectors with direct product expansions at the
first 16 indices. These checks do not reproduce the timing results.

The drivers replace the corresponding JSON reports. The first timing
snapshot stays separate. The discovery process receives explicit inputs
in an isolated directory. The Rust verifier checks each output in a
separate process. The analytic arguments below cover convergence and
the passage from a pair to its infinite sum.

## Learn which terms to keep

The [cubic proof](WZ.md#cubic-corrections-and-row-144) uses harmonic
numbers at n, k, u−1 and v−1. The order of Hₚ is p. The degree d of
a term counts those orders and the remaining powers of 1/v.
The coefficient of degree d gives a sum of weight d+2.

For each power of v/u and each of the four positions, record the
largest total harmonic order seen there in the checked proof.
With strict limits these maxima remain fixed. The second policy
allows an observed maximum to grow if it equals the largest value
allowed at training time. The other limits stay fixed. For instance,
the first member at u−1 kept a limit of one. It could have used three.

[The pilot](order_transfer.json) used degrees 1, 2, 4 and 5. For each
degree the two left boundaries are the alternating zeta series and
the [split integral](WZ.md#evaluate-the-alternating-boundary).
The right coefficients are unknown. The [search](../../crates/discover/src/generalize/harmonic/cubic/transfer.rs)
solves the two systems together and sets free variables to zero.
The [checker](../../crates/verify/src/harmonic/cubic.rs) recovers
the right boundary from the witness. It checks the complete identity
and both boundaries. It compares the resulting formal coefficients
with the supplied goal. It rejects a zero target or empty series.

| Degree | Full terms | Strict terms | Terms with growth | Strict matches | Matches with growth |
|---|---:|---:|---:|---:|---:|
| 1 | 7 | 7 | 7 | 2 | 2 |
| 2 | 29 | 26 | 26 | 2 | 2 |
| 4 | 282 | 171 | 204 | 0 | 2 |
| 5 | 744 | 313 | 487 | 0 | 2 |

The strict fit was inconsistent in the sampled system at degrees 4
and 5. That result does not exclude other proof forms. The method
with growth cost more at degrees 1 and 2 because it rechecked its
parent. At 500 ms it matched eight outputs, against six for full search
and four for strict limits. The pilot counted completed degrees in order.
It used the earlier sparse polynomial checker. The final comparison
used degrees 3, 4 and 5 and one complete batch. The checker now reuses
two arrays for polynomial coefficients. It tests each harmonic monomial
separately. A test compares the dense and sparse implementations.

## Infer a generating function

Keep m = n+1, u = 2m+k and v = m+k. Put

    F = (−1)ᵏ k! (n!)² / [(u−1)! v],     R = (u+m)/(2u),
    Pₙ(t) = ∏_{i=1}ⁿ (1+t/i).

The proposed family has six unknown integers a, b, c, A, B and D.
Use the two members F Pₙ(at) Pₖ(bt) Y and F Pₙ(at) Pₖ(bt) (R Y+Q),
where

    Y = (A v + B t)/(v−ct),      Q = D t v/[2u(v−ct)].

The [learner](../../crates/discover/src/generalize/harmonic/cubic/generator.rs)
receives the split proofs at degrees 1 and 2. The first harmonic
coefficients give Aa and Ab. Their cross term at degree 2 gives Aab.
Their product divided by the cross term gives A. The two pure inverse
powers give Ac+B and c(Ac+B). The first correction gives D/2.
Reject a zero divisor. Check every coefficient of both parents after
reconstruction. The recovered parameters are

    (a,b,c) = (1,−1,1),     (A,B,D) = (2,−1,1).

The [checker](../../crates/verify/src/harmonic/generator.rs) multiplies
the difference identity by 2u(u+1)(v+1)(v−ct)(v+1−ct) after factoring
out the common product. Each term has total degree at most five in
m, k and t. Six distinct values of each variable suffice. At n = 0
the coefficients give the split path. At degree zero its factor of
two gives twice the alternating zeta value. At k = 0 the numerator
is 3−t/m. Consequently, for |t| < 1,

    Σ_{s≥1} 1/[s(s−t)]
      = Σ_{m≥1} P_{m−1}(t) (3m−t) / [binom(2m,m) m² (m−t)].

For |t| ≤ ρ < 1, the two products together are bounded by a constant
times (n+1)^ρ (k+1)^ρ. The remaining rational factors are bounded.
The earlier estimate for F gives a summable majorant in k. Exponential
decay in n removes the far boundary. Thus we can compare coefficients
and use the split integral at every order. The checker verifies the
polynomial identity. This convergence argument and the general path
count are written proofs.

[Akhilesh, equations (133) and (134)](https://arxiv.org/pdf/1912.05204#page=33)
gives this series and its generating function. [Our test](order_generator.json)
recovered the formal right boundaries at degrees 3, 4 and 5. The three
proofs contain 26, 56 and 112 terms. Direct product multiplication agreed
with the harmonic expansion at m = 1 through 40 for all five degrees.
These 200 comparisons are checks. They do not count as extra proofs.

## Shift the second index

For the other boundary use the positive factorial pair from row 10.
Use t for the squared parameter of that pair. Replace k by k−h
inside the rational factors. Keep the sign (−1)ᵏ. The factorial ratio
is a reciprocal product of the factors k+i−h for 1 ≤ i ≤ 2n+1.
Thus for each n the pair relation follows from the same rational
identity at k−h. Divide the first member by F to get

    Y = ∏_{i=k+1}^{u−1} (1−h/i)^(−1) ∏_{i=1}ⁿ (1−t/i²)
        × v(v−h)/[(v−h)²−t].

The ratio of the second member to the first is

    1/2 + m/[2(u−h)] + t/[2(u−h)(v−h)].

At n = 0 the first member is (−1)ᵏ/[(k+1−h)²−t].
Its coefficient of tʲ hʳ is the alternating zeta summand of order
2j+r+2 times binom(2j+r+1,r). Divide by that binomial factor.
At a fixed degree the correction grows at most as a power of
1+log(n+k+2). The estimate for F again gives convergence on both
axes and removes the far boundaries.

The [generator](../../crates/discover/src/generalize/harmonic/cubic/shift.rs)
uses the recurrence for coefficients of the exponential of a formal
series to expand the two finite products. The checker uses exact
shifts of the harmonic indices. For f remaining powers of 1/v it permits
a power of v/u up to f+1 in the correction. This bound permits exact
integer scaling at k = 0. At most 32 linear factors enter each cleared
product. The degree cap for the original cubic catalog proof stays three.

[The shift test](order_shift.json) tried every pair (j,r) with
1 ≤ 2j+r ≤ 5. Choosing the smallest r recovered all five direct fits.
Other choices gave six more formal series. All eleven passed replay.
All 22 mutations failed. At degrees 1 through 5 the respective ranks
of the right coefficient vectors were 1, 2, 2, 3 and 3. Adding the split
output raised each rank by one. These ranks treat harmonic monomials
as independent symbols. They do not establish independence of the sums
or count distinct theorem families. The shift reuses a known factorial
pair. The exact publication history of these expansions remains open.
