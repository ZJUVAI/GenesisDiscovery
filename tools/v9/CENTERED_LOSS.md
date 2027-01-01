# Study 297. Find the least possible peak

The [previous bound](CENTERED_STEP.md#study-296-a-lower-bound-for-cancellation)
used adjacent points. What is the best possible bound if we can
choose the points? Let x=h+k, h=s/j, k≥0 and d=floor(j/2)+1.
Put B(x)=T(N,x)/x². We minimize

    max over k≥0 of |B(x) P(x²)|,    degree P≤d,    P(0)=1.

This is a relaxation. The polynomial need not satisfy the difference
equation or preserve the sum. Its minimum bounds all the normalized
solutions from below.

## Exchange one point

The [isolated Rust search](../../crates/discover/src/bin/centered_minimax.rs)
uses exact integer coefficients. At d+1 increasing positions beyond
N/j, interpolate the alternating values (−1)^i/|B(xᵢ)|. Divide by
the value at zero. The interpolation weights at zero have signs
(−1)^i, so this divisor is positive. The resulting peak on the
selected points equals the interpolation lower bound.

Find the worst violation on the finite grid. Replace its neighbor
with the same sign of the polynomial so that alternation persists.
If a violation is outside the selected interval it has the sign
of the nearest endpoint. Indeed there is already a root between
each pair of selected points. The lower bound strictly increases.
To see this, interpolate the old polynomial at zero on the revised
points. Every contribution has positive sign and the replacement
has strictly larger weighted magnitude. The reciprocal sum in the
bound must decrease. Only finitely many point sets exist.

The [separate checker](../../crates/verify/examples/centered_minimax.rs)
computes each product directly. It checks the degree, positive
constant coefficient, exact alternation and a matching upper bound.
It uses the variable (jx)² and divides out the constant coefficient.
No search order or interpolation calculation is trusted. Alternation
makes the lower bound equal to the attained maximum. The optimizer
is unique since equality in interpolation fixes all d+1 values.
This is a weighted discrete version of the classical exchange method.
See [Remez iteration in rational approximation](https://arxiv.org/pdf/1705.10132#page=7).
No priority claim follows.

## Why a finite check covers the infinite grid

Require 3d≤2N. The checker evaluates k≤4N and requires every selected
x below 2N. The earlier points with jx≤N have zero weight.
For x≥4N put u=x+1/2, v=N+1/2 and f(t)=log((u+t)/(u−t)).
The product of j ratios in the step of T has logarithm Σ f(tᵢ),
where tᵢ=(N+i)/j−1/2 for i=1 through j. Pair the denominator
factors in reverse order. Each tᵢ lies between zero and v and
their sum is v. Convexity and f(0)=0 give Σ f(tᵢ)≤f(v).
The square factor gives −2f(v). Thus the step of |T| has log
at most −f(v)≤−2v/u≤−2N/x.

All roots of P(x²) in the positive x variable are below 2N by
alternation. A pair of roots ±a contributes at most
1/(x−a)+1/(x+a)≤3/x to the log of the step. The d pairs therefore
cannot offset the decrease of T. The extra factor 1/x² decreases
strictly. This proves the claimed upper bound beyond the grid.

## Asymptotic rate

For fixed j,h let t be the unique root in (1/j,1) of

    ((1−t)/(1+t))² ((jt+1)/(jt−1))^j = 1.

The left side decreases from infinity to zero. The limiting Nth root
of the minimum is g(jt)/g(t)² with g as in study 296. The lower
bound follows from the same interpolation argument around Nt.
For the upper bound take P=1. The step ratio for T decreases up
to x=N and tends to the displayed expression when x/N tends to t.
Its first crossing has x/N tending to t. For x>N the convexity
argument just given still yields a negative logarithm for the step
of T. The last step across N is also below one for large N by
the square factor. Thus the maximum of |T| has the claimed rate
by Stirling's formula. Dividing by x² costs at most a factor h^(−2).
At j=2 one gets t=1/√2 and rate four. This argument concerns the
relaxed minimum. The sum-preserving weights may give larger peaks.

## Transfer

Try three starts on the same 72 public problems. The first uses
adjacent positions near the peak of T. The second spaces them
uniformly from the first nonzero term to the last x below N.
The third takes the verified solution at the preceding length.
It moves the center to the current crossing and scales the signed
distances by the square root of the length ratio. Rounding uses
integer square roots. At N=16 start with adjacent positions.

| N | Adjacent | Uniform | Reuse |
|---:|---:|---:|---:|
| 16 | 60 | 166 | 60 |
| 32 | 95 | 210 | 79 |
| 64 | 147 | 273 | 58 |
| 96 | 156 | 301 | 51 |

All 216 certificates agreed on the minima in their three-way
comparisons. All 144 changed certificates failed. Reuse saved
exchanges against adjacent points in 46 of 54 later cases, tied
four and lost four. It won all 54 against uniform spacing.
The [record](centered_minimax.json) stores j,N,s, selected indices,
the whole bits gained over the earlier bound and the three costs.
Gains ranged from zero to eight whole bits.

    cargo build --release --offline -p discover --bin centered_minimax -p bench --bin bench -p verify --example centered_minimax
    python3 -I tools/v9/centered_minimax.py

## Study 298. Compare with direct spacing

A square-root spacing rule uses no earlier proofs. For point i use
a signed displacement (i−d/2)√(N/(2d)) from the center, rounded
to the nearest integer with ties away from zero. Move right as
needed to keep distinct points above the last zero. This rule was
chosen after inspecting the public points. It is a development
comparison.

The [timing script](centered_cost.py) rotates all three orders. It
includes the initial length, point selection, isolated search, data
transfer and independent replay. All minima matched across nine
runs. The [report](centered_cost.json) stores per-length exchanges
and child plus parent CPU times in seconds.

| Start | Exchanges | Median CPU seconds |
|---|---:|---:|
| Adjacent | 458 | 1.635 |
| Direct spacing | 165 | 1.358 |
| Reuse | 248 | 1.411 |

The direct rule saved 83 exchanges over reuse. The CPU difference
was small and the timings overlap. A benefit over adjacent points
does not establish an advantage over a good direct rule.

    python3 -I tools/v9/centered_cost.py

## Study 299. Check adjacent points

For N/j < x < N the ratio |B(x+1)/B(x)| is

    ((x−N)/(x+N+1))² (x/(x+1))² ∏_{i=0}^{j−1} (jx+N+1+i)/(jx−N+i).

The first square decreases. The logarithmic derivative of the
product is the sum of −j(2N+1)/((jx+N+1+i)(jx−N+i)).
Each denominator is at most (jx+i+1/2)² ≤ j²(x+1)².
Thus the sum is at most −(2N+1)/(x+1)². This outweighs
2/(x(x+1)) from the second square since N≥3 and x>N/j≥3/4.

Alternation puts one positive root between each pair of selected
points. On each interval between roots, log |P(x²)| is concave.
It is a sum of logs of absolute linear factors. Thus the successive
ratios of |BP| decrease within each interval, including the first
and last intervals. If every selected index is below N, each
interval has a selected point. Its two neighbors suffice to test
maximality up to k=N. Ignore neighbors outside the interval.
The last step starts below N, as required.

For x>N the earlier convexity bound gives a log step of at most
−2N/x for T. If the last index is below N−d, each positive root
a is below N−d. Its pair contributes at most

    1/(x−a) + 1/(x+a) ≤ (N/d+1)/x.

The d pairs contribute at most (N+d)/x. Thus the tail decreases.
If the last index is in [N−d,N), check through k=2N and use
the bound 3d/x from x≥2N. Otherwise use the full check through
k=4N. Both tail tests include the step from the final checked
point when that point lies above N and the root bound applies.

Review found a missing boundary step in the first implementation.
Both scans now include the first grid point at or above their
tail threshold. The correction left all 72 results unchanged.

[Three rotations](centered_local.json) gave the same minima.
Full search and replay took 1.418 median CPU seconds and 165
exchanges. Adjacent checks took 0.174 seconds and 164 exchanges
with direct spacing. Reuse took 0.190 seconds and 246 exchanges.
Both checkers rejected 144 damaged certificates. The 8.14× speed
gain comes from a bound on the ratios. It gives no transfer credit.

    python3 -I tools/v9/centered_local.py

## Study 300. Test exact but insufficient witnesses

[Newton interpolation](centered_audit.py) uses the step ratio
to build the weights up to a common scale. It then fits exact
alternating values at every admissible choice of points below
2N for 23 small grids. Each input has the required degree, signs
and equal magnitudes. An independent scan through 6N found one
optimum per grid and 39,736 inputs with a larger value elsewhere.
Both Rust checks agreed on every decision and every returned value.

    python3 -I tools/v9/centered_audit.py

## Study 301. Reuse across shifts

Keep j and N fixed. Solve at s=1 with direct spacing. For each
successive s use the preceding verified indices unchanged. Compare
with direct spacing at every shift. Both methods use the same
batches and neighbor checks. The [experiment](centered_shift.py)
includes initial solutions, data transfer and independent replay.
The two orders alternate across three repetitions.

| N | Direct exchanges | Reused exchanges | Later cases with no exchange |
|---:|---:|---:|---:|
| 16 | 242 | 107 | 57 |
| 32 | 269 | 100 | 48 |
| 64 | 337 | 95 | 50 |
| 96 | 380 | 99 | 49 |

All 480 minima and index sets agreed for j=2 through 16 and
1≤s<j. The 60 initial searches cost 113 exchanges in each method.
Total exchanges fell from 1,228 to 401. Median CPU time fell from
1.486 to 1.119 seconds. These [public tasks](centered_shift.json)
use one construction. They do not measure transfer across methods.

In all 2,240 ordered pairs of shifts s<t, each optimum index at t
equaled the index at s or was smaller by one. This observation
suggests a test at the smallest allowed lengths.

    python3 -I tools/v9/centered_shift.py

## Study 302. Test short grids

For each j from 2 through 32 use the first five lengths with
3d≤2N. Test every shift. The [scan](centered_short.py) starts each
search with direct spacing. The full and local checks agreed on
all 2,480 results. All 24,800 pairs had the same index behavior
as in study 301. The [counts](centered_short.json) include any
first exception by factor. This finite test gives no general proof.

    python3 -I tools/v9/centered_short.py
