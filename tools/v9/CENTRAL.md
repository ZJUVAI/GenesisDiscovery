# When two logarithms give a rational argument

## Study 176. A second proof of trial 15

The [search](../../crates/discover/src/generalize/series_product/central.rs)
takes a first term, a ratio of consecutive terms and a proposed log
argument. It uses the limiting ratio z and requires z = −t² with
rational 0 < t < 1. Write s = √(1+t²), U = (1+s)/2 and V = t+s.
Let c(j) = binom(2j,j)/4^j. The three sums below start at j = 1.

    A = Σ c(j) z^j / j           = −2 log U.
    B = Σ c(j) z^j / (2j−1)      = 1−s.
    C = Σ c(j) z^j / (2j−1)²     = s−1−t log V.

The binomial series gives Σ c(j) z^j = 1/s including j = 0.
Thus z A'(z) = 1/s − 1. The proposed expression for A has that
derivative and vanishes at zero. Expand √(1−z) to obtain B.
Applying t d/dt − 1 to C gives B. The proposed expression does this
because the derivative of log V is 1/s. Both sides are O(t²) at zero.
This excludes a homogeneous term proportional to t. All series
operations hold inside the radius of convergence.

The weight a/j + 2bj/(2j−1)² therefore gives a A + b(B+C).
Divide the first two terms by c(j) z^j to recover a and b from
a+2b and a/2+4b/9. Choose the least positive integer d making
i = −2ad and k = −btd integers. The proposed sum is log Y if
U^i V^k = Y^d. All bases are positive.

The [verifier](../../crates/verify/src/series_product/central.rs)
recovers a and b from i,k,d. It checks the first term and the cleared
ratio identity at 23 points. The degree is at most 16+1+2+3.
The input denominator must have constant nonzero sign from j = 1.
For the logarithm test the verifier multiplies pairs representing
x + y s. It checks both the square and the sign of Y^d − x.
This also handles rational s. The calculation uses exact fractions.

### Trial 15 in simple terms

Take t = 1/2, a = 1/4 and b = −3. For each integer j ≥ 1 use the term

    binom(2j,j) / (−16)^j × (1/(4j) − 6j/(2j−1)²).

The first term is 23/32. Here V = (1+√5)/2 and V³ = 4U.
The sum equals (3 log V − log U)/2 = log 2. This proof uses no
Dougall transformation. It gives a second explanation for the
[generated series](DOUGALL.md#study-166-generate-series-from-the-two-starts).
The question of prior publication remains open.

The [shuffled search](central.py) covered 44 logarithm inputs with
rational ratios. It recovered trial 15 and catalog row 82. The latter
has t = 3/4 and V = 2. Its catalog proof already uses the inverse
hyperbolic sine. Keep that row counted once. The other 42 inputs
remain unresolved by this method. Run `python3 -I tools/v9/central.py`
to replay the [records](central.json) and compare 64 binomial terms.
Use `python3 tools/v9/central.py --generate` to repeat discovery.

## Study 177. Reverse the logarithm calculation

For each reduced rational t between zero and one with denominator
at most 64, look for rational V^k/U^m. If s is rational, use V.
Otherwise compute each power as x+y s. The quotient is rational
exactly when the two pairs are proportional. Match y/x in a table.
Use the first match in increasing k. Turn the resulting powers into
a series. Infer its proof again from the first term and the ratio.

The [1,259 inputs](central_reverse.py) gave 12 matches with a power
limit of two. All 12 had rational s. Limits three and eight gave
one more, t = 1/2. The resulting argument 4 gives twice trial 15.
None of the reruns adds a separate family. Run
`python3 -I tools/v9/central_reverse.py` for [proof replay](central_reverse.json.gz).
Use `python3 tools/v9/central_reverse.py --generate` to repeat the fits.

### Why only one irrational square root works

The following is a mathematical argument. Rust verifies each accepted
series. It does not certify this general argument as a kernel theorem.

Assume s is irrational. If U^i V^k is rational for integer exponents
other than (0,0), conjugation s ↦ −s fixes the product. Put
A = (1+s)/t. The ratios of U and V to their conjugates are −A²
and −V². Thus A^i V^k = 1 since A,V are positive. Both exceed one.
There must be positive integers m,n with A^m = V^n.

For x > 1 let u = x−1/x. Then x^(2j) + x^(−2j) equals Pⱼ(u), where

    P₀ = 2,   P₁ = u²+2,   Pⱼ₊₁ = (u²+2) Pⱼ − Pⱼ₋₁.

Induction gives a monic integer polynomial of degree 2j for each
j ≥ 1. If u has reduced denominator d, Pⱼ(u) has reduced denominator
d^(2j). After multiplication by d^(2j) every prime dividing d divides
all terms except the leading one.

Now A−1/A = 2/t and V−1/V = 2t. The equality of powers implies
Pₘ(2/t) = Pₙ(2t). For reduced t = a/b the two denominators divide
a and b respectively. They are coprime. Equality therefore forces
both to be one. Hence a and b both divide two. Since 0 < a < b,
t = 1/2. Conversely V³ = 4U at this point. A = V³ also forces
k = −3i for every relation. This proves the exception within this
two-logarithm model. The argument makes no claim about other series.

Searches for rational ratios of inverse hyperbolic sines at reciprocal
arguments and for the golden ratio example gave no priority conclusion.
The special-value identity follows directly from the quadratic equation.

## Study 178. Use the denominator test before search

The Rust filter checks if s is rational. When s is irrational it
requires both 2t and 2/t to be integers. The search still fits the
powers and submits a proof for every proposed result. A skipped case
remains unknown to the program.

Use all 3,762 reduced fractions 0 < t < 1 with denominators from
65 through 128. None was in study 177. This tests larger inputs
within the same construction. The power limit is eight. Alternate
the order of two strategies across six pairs of runs. Both take the
same shuffled fractions. Include startup and data transfer. The second
timing column also includes checking the predictions and running the
separate verifier. Measure CPU of the driver and child processes.

| Strategy | Median search CPU, ms | Median CPU with replay, ms | Verified outputs |
|---|---:|---:|---:|
| Exact power matching | 836.886 | 864.518 | 10 |
| Denominator test then power matching | 49.670 | 76.526 | 10 |

All results, including missing fits and proof data, were identical
in all 12 runs. The ratio of medians with replay is 11.30. This
measures the cost of skipping failed power fits in one model.
The filter comes from the written argument in study 177. The program
did not invent that argument. No new family or independent group
credit follows from the timing.

Run `python3 -I tools/v9/central_cost.py` to check the
[proofs](central_cost.json.gz) and summarize the [samples](central_cost.json).
Run `python3 tools/v9/central_cost.py --generate` to measure again.

## Study 179. Fit a recurrence and verify each exclusion

Use a pair of numbers of the form X = a + b√D. The nonzero bases
share one positive nonsquare rational D. Let X' = a − b√D. For
x = X/X' define Tⱼ = x^j + x^(−j). This is the trace of x^j.

The [search](../../crates/discover/src/generalize/series_product/trace.rs)
replays trial 15. It computes T₀ through T₅ from the two endpoints.
It fits the rational coefficients A and B in

    Tⱼ₊₁ = A T₁ Tⱼ + B Tⱼ₋₁.

The [verifier](../../crates/verify/src/series_product/trace.rs)
requires A = 1 and A+B = 0. These are the coefficients obtained by
expanding the two outer and two inner powers of x. This proves the
identity for every j ≥ 1. It makes Tⱼ a monic polynomial of degree j
in T₁ with integer coefficients for j ≥ 1. The verifier computes T₁ by

    (a²−b²D) T₁ = 2(a²+b²D).

If positive powers of two bases have a rational quotient, their
conjugate ratios raised to those powers agree. Hence the corresponding
traces agree. By the denominator argument in study 177 the two reduced
denominators raised to those powers must agree. To exclude this, give
a factor greater than one of either denominator coprime to the other.
The factor need not be prime. The search removes common factors by
repeated greatest common divisors. The verifier checks the supplied
factor independently. Rational square roots bypass this test.

The form of the recurrence, the use of conjugates and the denominator
argument came from the design. The engine fits the coefficients,
generates each exclusion and routes the remaining inputs to power
search. No exclusion is a general claim about the value of a sum.

Use denominators 129 through 160. All 2,784 inputs are outside the
two earlier ranges. Alternate full power matching and the fitted rule
in four pairs of runs. Include fitting, input conversion for each
search, process startup, exclusion replay, survivor search and final
proof replay. Exclude shared seed and input preparation. The two
strategies returned identical results, including proof contents.
There were 2,778 checked exclusions and six verified series. All four
damaged certificates failed. Median CPU was 700.346 ms for full search
and 394.116 ms with the filter, a 1.78× gain on these inputs. Study
178 used a different input set and a specialized test. Its timing
cannot measure the cost of adding the exclusion certificates here.

Run `python3 -I tools/v9/trace_filter.py` to check the [certificates](trace_filter.json.gz)
and summarize the [timings](trace_filter.json). Run
`python3 tools/v9/trace_filter.py --generate` to repeat the experiment.
