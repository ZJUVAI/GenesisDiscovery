# V9 experiments

Run `sh tools/v9/replay_implicit.sh` for [equations between measurements](IMPLICIT.md).

See the [isolated vertex](ISOLATED.md) for the link to vector coloring.

See [the path reduction](PLANAR.md) for the asymptotic estimate and finite tests.

See the [seven-cycle proof](SEVEN.md) for the first-order square certificate.

See [sign mixtures and unit vectors](SIGN_MIX.md) for the graph bounds and their limits.

Run `sh tools/v9/replay_dimension.sh` for the [distance proofs and source review](evaluation/independent/DIMENSION.md).

See [fresh witness transfer](evaluation/independent/RESULTS.md) for the locked test and replay commands.

Run `sh tools/v9/replay_finite.sh` to check the [finite sums and moment bounds](FINITE_SUM.md) in a clean build.

Run `sh tools/v9/replay_templates.sh` for a clean replay of the
[reviewed proof methods](TEMPLATES.md). It uses no search executable.

See the [proof inventory](INVENTORY.md) for replay counts and shared methods.
See [probe selection](evaluation/methods/SIMPLEX.md) and [counting rules](evaluation/methods/COUNTS.md) for the recent experiments.

See [sample selection and proof feedback](SAMPLING.md) and [reverse generation](SUPPORT.md) for the transfer tests.
See [weighted sums](WEIGHTED.md) for transfer to larger systems.
See [parameter exceptions](EXCEPTIONS.md) for complete real order checks.
See the [feedback review](FEEDBACK.md) for round counts and the audit command.
See [binomial product groups](PRODUCT_GROUPS.md) for proof path coverage.

See the [tail comparison](PRODUCT_GROUPS.md#study-188-exclude-changes-of-index-and-rational-corrections)
for checks of every pair of proved rational rows and the three open rows.

```sh
python3 -I tools/v9/path_separation.py
python3 -I tools/v9/path_separation.py --rates
python3 -I tools/v9/path_blocks.py
python3 -I tools/v9/path_compare.py
python3 -I tools/v9/open_comparisons.py
python3 -I tools/v9/path_transfer.py
python3 -I tools/v9/path_transfer.py --refined
python3 -I tools/v9/path_control.py
python3 -I tools/v9/reflect_moment.py
python3 -I tools/v9/endpoint_overlap.py
```

See [quadratic powers](TRACE_PAIRS.md) for the exclusions and the odd power rule.
Run the following after building the release verifier.

```sh
python3 -I tools/v9/trace_pairs.py
python3 -I tools/v9/trace_decisions.py
python3 -I tools/v9/trace_series.py
python3 -I tools/v9/odd_law.py
python3 -I tools/v9/odd_enumerate.py
python3 -I tools/v9/odd_cover.py
```

See the [frozen test of ten operations](evaluation/methods/RESULTS.md)
for sample selection, source hashes, replay and limits.

## Replay the two six-index results

[The sign problem](SIX.md) and [the binary weight problem](TROPICAL.md)
use the same polynomial equations. The first tests signs. The second
tests which terms have the smallest weight. Their proofs and counts
are separate. Earlier work is cited beside the statements.

The following commands need only the Rust verifier, its dependencies,
Python 3.10 or later and the saved witnesses. The replay uses the
Python standard library. It does not call discovery or read benchmarks.

```sh
cargo build --offline --release -p verify --example circulation --example five --example six --example wick_orbits --example wick_arc --example wick_gap --example wick_lift --example wick_field --example wick_span --example wick_degree --example pfaffian_sum
python3 -I tools/v9/replay_wick.py
python3 -I tools/v9/test_wick.py
cargo build --offline --release -p verify --example five --example dual_six --example sign_reuse --example seven --example metric_sign
python3 -I tools/v9/replay_dual.py
python3 -I tools/v9/sign_cover.py
python3 -I tools/v9/seven.py
python3 -I tools/v9/seven_reverse.py
python3 -I tools/v9/seven_scan.py
python3 -I tools/v9/replay_full.py
python3 -I tools/v9/seven_transfer.py
```

The [replay](replay_wick.py) uses [sign witnesses](wick_signs.json.gz),
[polynomial lifts](wick_binary.json), [the quartic proof](wick_lift.json)
and [replacement supports](wick_field.json). It checks index coverage,
orbit sizes, prime coverage and proof bindings. The Rust examples use
L0 for polynomial identities and exact assignments. They also perform
the finite enumerations and integer coefficient checks. The mathematical
interpretation, the general size arguments and the transfer by symmetry
are written proofs. Regenerate the sign witnesses with [pack_wick.py](pack_wick.py)
after building the discovery binaries named in the sign study. Run
without `--save` to check the saved output.

## Independent replay

The [proof bundle](proofs.json) covers the [catalog](CATALOG.md).
Use the Rust verifier and Python standard library. Replay reads no
search history. It compares each goal to the frozen source row,
checks the saved parent for each product and transfer, and counts each
row once. The source digest covers all 155 archived numeric records.

```sh
cargo build --offline --release -p verify --example v8_replay
python3 -I tools/v9/replay.py tools/v9/proofs.json
python3 tools/v9/test_replay.py
```

The 47 tests include a false conclusion, an exchanged catalog entry and
changes to both indices. Invalid witnesses produce expected error messages.
The standalone proof scan accepted 174 proofs on 154 rows. Twenty
rows have two methods. Only row 138 retains numerical evidence alone.

The [second starting point](HALF_ORIGIN.md) links row 87 to row 68.

The [moving lower limit](DIAGONAL.md) proves row 136.

The [signed recurrence](SHIFTED_WZ.md#study-155-a-signed-recurrence-for-reciprocal-squares)
covers rows 129 and 132. Both signs share one proof method.

The [Dougall paths](DOUGALL.md) cover rows 115, 130, 132, 134 and 137.
Run `python3 -I tools/v9/dougall.py` to check the two original paths.
Run `python3 -I tools/v9/dougall_walk.py` to check all five results.
Use `python3 tools/v9/dougall_walk.py --generate` to repeat the search.

Run `python3 -I tools/v9/dougall_generate.py` to check the ten
[reverse results](DOUGALL.md#study-166-generate-series-from-the-two-starts).

Run `python3 -I tools/v9/dougall_extend.py` to check the additional
[series for log 2](DOUGALL.md#study-168-fit-a-common-denominator).

Run `python3 -I tools/v9/dougall_unit.py` to verify the four slow
series and check why they give no extra discovery credit.

Run `python3 -I tools/v9/blocks.py` and `python3 -I tools/v9/grouping.py`
to check [consecutive grouping](BOUNDARY.md#study-173-group-consecutive-terms-at-different-rates).
Run `python3 -I tools/v9/dougall_prior.py` for the [2010 match](DOUGALL.md#study-175-check-publication-history-after-grouping).
Run `python3 -I tools/v9/central.py`, `python3 -I tools/v9/central_reverse.py`
and `python3 -I tools/v9/central_cost.py` for the [elementary logarithm
proofs and filter](CENTRAL.md).

Run `python3 -I tools/v9/trace_filter.py` for the [fitted recurrence and
exclusion checks](CENTRAL.md#study-179-fit-a-recurrence-and-verify-each-exclusion).

## Check the structure of the terms

Run `python3 -I tools/v9/catalog_ratio.py` with the same verifier.
It checks [155 product identities](PRODUCT_GROUPS.md) and six invalid
inputs. It does not check the value of an infinite sum.
Run `python3 -I tools/v9/catalog_tail.py` for separate bounds on the
eight sums open at study 154 and their proposed constants.

## Learn two rules for binomial sums

[Odd and integer shifts](ODD.md) include the case with a missing term.
Run these commands to check the stored cases and the mutation tests.

```sh
python3 -I tools/v9/replay_odd.py
python3 -I tools/v9/replay_integer.py
python3 tools/v9/test_shifted_binomial.py
```

For regeneration, build `cargo build --offline --release -p discover --bin v9`
as well. Run `python3 tools/v9/odd.py` and `python3 tools/v9/integer_shift.py`.

## Uniform bounds for shifted sums

The [derivation and measurements](SHIFTED_WZ.md#alternating-bounds-for-the-omitted-sum)
cover two methods. Run the following commands from the repository root.
The three replay commands after the build use saved statements and proofs.

```sh
cargo build --offline --release -p discover --bin v9 -p verify --example v8_replay --example tail_replay --example prefix_replay
target/release/examples/v8_replay tail_uniform tools/v9/uniform_goals.json tools/v9/uniform_proofs.json
target/release/examples/v8_replay tail_prefix tools/v9/prefix_goals.json tools/v9/prefix_proofs.json
python3 -I tools/v9/replay.py tools/v9/proofs.json
```

Reproduce the studies in order. Timing scripts update local measurement
files. The first script checks the earlier widths before comparison.

```sh
python3 tools/v9/tail_bounds.py
python3 tools/v9/tail_policy.py
python3 tools/v9/tail_cost.py
python3 tools/v9/tail_uniform.py
python3 tools/v9/tail_prefix.py
python3 tools/v9/tail_select.py
python3 tools/v9/tail_tradeoff.py
```

## Compare shifted remainders

See [the denominator bounds](SHIFTED_WZ.md#denominators-after-reducing-a-change).
The last two commands use the saved data and need no formula search.

```sh
cargo build --offline --release -p discover --bin v9 -p verify --example v8_replay --example remainder_scale
python3 tools/v9/remainder_change.py
python3 tools/v9/remainder_scale.py
target/release/examples/v8_replay remainder_change tools/v9/remainder_goals.json tools/v9/remainder_proofs.json
python3 tools/v9/test_remainder_scale.py
```

## Modular series

Run `python3 tools/v9/modular_survey.py` to [recover and replay all 15
statements](MODULAR.md#one-search-for-all-three-root-types) in one search.

After the release build below, run `python3 tools/v9/quadratic_modular.py`.
The [quadratic study](MODULAR.md#a-quadratic-equation-for-the-trace)
gives the proof rule, interval checks and earlier sources. Replay the saved
statements with the following command.

```sh
target/release/examples/v8_replay quadratic_modular tools/v9/quadratic_modular_goals.json tools/v9/quadratic_modular_proofs.json
```

For [degrees 11 and 13](MODULAR.md#larger-curves), run
`python3 tools/v9/extended_modular.py`. Then run
`python3 tools/v9/modular_sources.py` to compare eight rates and offsets
with earlier tables. The search reads no table entries.

Run `python3 tools/v9/integer_modular.py` for the
[large integer trace](MODULAR.md#large-integer-traces).

Run `python3 tools/v9/cubic_modular.py` to generate and replay the
[two cubic cases](MODULAR.md#cubic-traces).

Run `python3 tools/v9/cubic_transfer.py` to [test reuse of earlier
integer proofs](MODULAR.md#transfer-from-integer-to-cubic-traces).

Run `python3 tools/v9/modular_fit_study.py` to [test the rule for
finite fits](MODULAR.md#predict-finite-fits).

Run `python3 tools/v9/modular_fit_trial.py` for the [three policy
comparison](MODULAR.md#cost-of-the-fit-prediction).

Run `python3 tools/v9/high_modular.py` to generate and check the
[six cases at degrees 17 and 19](MODULAR.md#degrees-17-and-19).

See [the repeated factor law](TRACE_LAW.md) for training, frozen
predictions, the mathematical argument and independent replay.

Run `python3 tools/v9/anchor.py` for the [six-case comparison of
direct replay, reuse and rebuilding](TRACE_LAW.md#replay-comparison).

See [the nine larger series](TRACE_LAW.md#from-repeated-factors-to-nine-series)
for the proof rule, arithmetic comparison and commands. For a fast
replay of the saved statements run the following command.

```sh
target/release/examples/v8_replay anchored_simple tools/v9/simple_goals.json tools/v9/simple_proofs.json
```

Run `python3 tools/v9/trace_unified.py` to [recover all 27 statements](TRACE_LAW.md#recover-all-nonseed-statements)
and compare the results with the saved proofs.

## Search and reproducibility

Use the [V8 toolchain](../v8/README.md). Run commands from the project
root. The study uses Linux Landlock and stops if the allowlist fails.
The catalog experiments use the public V7 data. No experiment reads the
sealed V7 evaluation files.

```sh
cargo build --offline --release -p discover --bin v9 --bin v8 -p verify --example v8_replay
python3 tools/v9/study.py results/v9/comparison transfer fixed mixed structure hybrid
python3 tools/v9/catalog.py results/v9/catalog
python3 tools/v9/replay.py results/v9/catalog results/v9/proofs.json
cmp results/v9/proofs.json tools/v9/proofs.json
python3 tools/v9/reverse.py results/v9/catalog results/v9/reverse
```

Use fresh output directories. The [study protocol](evaluation/PROTOCOL.md)
specifies the order, cutoffs and limitations. The transfer cases are now
public regression inputs. The first CPU results depend on the machine.
The study driver stores replays, attempts and CPU nanoseconds in that order.
The snapshot in results/v9/study/frozen.sha256 identifies the initial run.

## Candidate ranking

The catalog now uses an [exact moment filter](MOMENT_FILTER.md).
The older root ranking below remains available for comparison.

Write the normalized recurrence as U(m)/V(m). The ratio of two adjacent
beta integrals is a quotient of linear factors. A polynomial weight in
the integral introduces a further factor H(m+1)/H(m), for rational H.
For each root in H this adds a zero and a pole separated by one.
Grouping rational roots modulo integers cancels these pairs. The engine
counts multiplicities in a finite window and sorts by the sum of absolute
differences with each proposed kernel. Roots outside the window may
affect order. The check accepts only an independent exact replay.

A rational factor with reduced root p/q greater than one gives
scale = q^(a+b) / (p^a (q-p)^b). The two integers are coprime.
Recover q by an exact integer root. For p>q the absolute denominator
increases strictly. Binary search from q+1 to q+abs(denominator)
finds the only possible p. Check the sign and exact equality.

## Transfer of a proof by telescoping

The [boundary experiments](BOUNDARY.md) compare learned shapes, fixed
rules and an exact test that excludes impossible fits.

Let S be a verified moment series and let T be the goal. Fit the
partial-sum difference divided by S_m to a rational function B(m).
The [verifier](../../crates/verify/src/series.rs) checks B(0)=0 and
rules out poles on the nonnegative integers. It verifies

```text
T_m = S_m + B(m+1) S_(m+1) − B(m) S_m.
```

For R(m) = 1 + B(m+1) U(m)/V(m) − B(m), check the initial term
and the recurrence of R(m) S_m. If base and goal steps have degrees
at most h and g, and B has degree at most j in both parts, the
cleared recurrence has degree at most g+3h+4j. One more exact point
than the degree proves it. A finite sum leaves B(N) S_N at its upper
boundary. The base moment has geometric decay and B has at most
polynomial growth. The boundary tends to zero.

Run `python3 -I tools/v9/residual.py` to check combinations of
geometric sums. Run `python3 -I tools/v9/residual_controls.py` for
[paired tests](BOUNDARY.md#study-172-require-two-parents-and-a-nonzero-endpoint)
with two parents and a nonzero constant correction.

## Arctangent moments

For the target pi/sqrt(r), use a rational function H=F/G with G
positive on [0,1]. To obtain an antiderivative of W/(1−q), reconstruct
H from the series solution of k H' = (1+r H²) W/(1−q) with H(0)=0.
The candidate primitive is k atan(sqrt(r) H)/sqrt(r). Exact checks
require F(1)>0 and r H(1)² equal to 3, 1 or 1/3 for k=3, 4 or 6.
Positivity and the principal branch give the angle pi/k. Replay
checks the derivative by polynomial identity, including the degrees
of F² and G². The beta recurrence and tail checks are unchanged.

When q(0) is nonzero, each Taylor step must divide by 1−q(0).
V9 includes this case. The V8 comparison profile keeps its historical
zero-constant search scope. The V7 archive remains unchanged.

## Binomial moments and initial values

Run `python3 tools/v9/catalog.py results/v9/catalog` in a fresh directory.
This includes the transport run. The analytic rules assume the binomial
theorem, integration of uniformly convergent series and elementary calculus.
They are separate from ordered-field L0 certificates.

Let A_m = binom(2m,m)/4^m. Its step is (2m+1)/(2m+2). Multiplying the
moment by A_m adds one to the cleared degree bound. With |q| <= rho < 1
the series sums under the integral to W/sqrt(1−q). Replay checks a
rational h with h(0)=0, h(1)=1, q=z h² and W=c h'. This gives
c asin(sqrt(z))/sqrt(z) for positive z. For negative z use asinh
and replace z by its absolute value in both square roots. For the
angle, verify the first zero of sin(k theta) by rational recurrence.
Earlier sines must be positive. For the logarithm check the positive
value of sinh(k log y) by integer powers of y.

A nonzero B(0) leaves a deficit of B(0) S_0 in the telescoping sum.
Search can add C(m) S_m. Replay checks its step against A_m z^m and
requires C(0)/B(0) to be the positive square root of 1−z. The binomial
sum supplies the exact deficit. The recurrence degree bound increases
by deg C. Dropping the correction or changing its sign must fail.

## Integral squares

Let Y(x) be the integral of 1/sqrt(1−z t²) from zero to x. For |z|<1
the chain rule gives (1−z x²)(Y²)'' − z x (Y²)' = 2. The coefficient of
x² is one. The step from x^n to x^(n+2) for even n >= 2 is
z n²/((n+1)(n+2)). Replay compares this ratio after clearing
denominators. The series converges at one by the ratio test.
For z positive the endpoint uses the same first sine zero as above.
For z negative check cosh(k log y)=1−2z and the scale of the square.

## Powers and harmonic weights

Let F_0=1. For j>=1 let F_j be the sum for n>=1 of
z^n e_(j−1)/(n² A_n). Here e_i sums products of i distinct numbers
from 1, 1/2², ..., 1/(n−1)². The empty product is one. Adjoining
1/n² adds e_(i−1)/n² to e_i. For D=z d/dz, this gives

```text
(1−z) D² F_j − D F_j/2 = z F_(j−1).
```

Indeed the coefficient of z^n on the left subtracts two consecutive
values of e_(j−1) divided by A_(n−1). At n=1 the coefficient is one
for j=1 and zero otherwise. For fixed j the symmetric factors are
bounded by a power of the convergent reciprocal square sum. The ratio
test on the remaining coefficients permits two derivatives for |z|<1.

Put z=sin²(theta) with 0<=theta<pi/2. The operator on the left is
z/4 times the second theta derivative. At zero each F_j for j>=1
and its first theta derivative vanish. Thus F_j=c_j theta^(2j),
with c_0=1 and 2j(2j−1)c_j=4c_(j−1). Search infers c_j from the
first nonzero term. Replay checks the recurrence for every level.
Quadratic weights in n give linear combinations of F_j, D F_j and
D² F_j. Eliminate D² with the displayed equation. Require all powers
except the target to cancel exactly. Odd powers have the common factor
tan(theta). At theta=pi/k, check its square and sign separately.

Run `python3 tools/v9/reverse.py results/v9/catalog results/v9/reverse`.
Each step raises the symmetric degree by one. The multiplier for a
power p changes by 4/((p+1)(p+2)k²). The engine checks the parent,
generates the next statement, and reconstructs all constants from
that statement. A separate process checks each proof before reuse.
The output groups equivalent endpoints. These are derived instances.

## Direct binomial weights

For the variable t let x=sqrt(1−t). Use the three sums B, V and W
with terms A_n t^n times 1/n, H1(n) and H1(2n), starting at n=1.
For weights u,v,w and the fixed endpoint h=sqrt(1−z), fit

```text
u B + x (v V + w W)/h = (a log x + b log((1+x)/2))/d.
```

Each side is zero at t=0. The first two Taylor coefficients determine
a/d and b/d. The binomial step gives B' = −2/(1+x) in the variable x.
For any prefix T with increments r_n and T_0=0, let S=sum A_n t^n T_n.
Then the x derivative of x S has coefficient −(2n+1) A_n r_(n+1)
at t^n. Apply the binomial expansion and its integral to get
(x V)' = −2/(x(1+x)) and (x W)' = (x V)'/2 − 1/x.
After multiplication by x(1+x) the identity is linear. Replay
checks both coefficients and the rational powers at x=h.

For H2(2n)−H2(n)/4 the increment is 1/(2n−1)². Put t=sin²(theta).
The preceding derivative rule gives (x S)' = −theta/sin(theta)
because the series for asin(y)/y has coefficients A_n/(2n+1).
Hence x S=theta²/2. Equivalently, for real |t|<1 it is t/2 times
the square of the integral Y(1) with scale t. This last identity
extends to negative t by equality of the convergent Taylor series.
The checker uses the integral square proof with the resulting scale.

## Harmonic sums by parity and angles

The [harmonic proof rules](HARMONIC.md) cover sixteen source rows.
The verifier checks the exact algebra under the stated analytic identities.
The search also uses the same angle transformation for a reverse search.

Run `python3 tools/v9/hyperbolic_reverse.py` for the [negative arguments](HARMONIC.md#negative-arguments).
The script searches without weights and compares the answers after replay.
Run `python3 tools/v9/hyperbolic.py` to refresh these entries in the bundle.

Run `python3 tools/v9/harmonic_ode.py` for the [parameter equations](harmonic_ode.json).
See the [derivation](HARMONIC.md#one-equation-for-all-orders) for the analytic steps.
The equation test is separate from [row 50](HARMONIC.md#row-50).

Run `python3 tools/v9/harmonic_transfer.py` to compare direct fitting with
[transfer from two equations](HARMONIC.md#transfer-to-other-shifts).

## Two-index cancellation

The [Wilf–Zeilberger search](WZ.md) recovers three published pairs.
It uses the constant term and first derivative to give five proofs.

The [harmonic correction](WZ.md#harmonic-corrections) recovers rows 44 and 56.
Run `python3 tools/v9/harmonic_lift.py` to generate two directions from row 2.
Run `python3 tools/v9/harmonic_square.py` for a [separate proof of the difference](HARMONIC.md#a-square-at-a-quadratic-argument).
The bundle stores only the two individual proofs. The method table counts
the two under the harmonic interface. The construction audit groups them
with two-index cancellation because the proofs use that operation.

Run `python3 tools/v9/harmonic_cubic.py` to recover [row 144](WZ.md#cubic-corrections-and-row-144).
This script tests the role of the second boundary relation. It checks
all 76 single coefficient changes and the split at weights 2 through 16.
Row 144 also uses two-index cancellation through the harmonic interface.

## Transfer across harmonic orders

[The comparison](ORDER_TRANSFER.md) tests learned term limits and two
generating functions on the same six outputs. With the replay example
built, run `python3 -I tools/v9/replay_orders.py` to check the saved
proofs offline. This command requires no discovery executable.

[Transfer across three pairs](PAIR_TRANSFER.md) checks the overlap
between the two generating functions. Run
`python3 -I tools/v9/replay_pairs.py` to replay all 27 expansions,
the substitution and eight catalog proofs. Run
`python3 tools/v9/test_pairs.py` to check corrupted proofs.

## Cauchy products

Replay a parent with terms c z^m/(d m+1) for m>=0. Verify the ratio by
polynomial identity before multiplying. Absolute convergence permits
regrouping. Pair complementary denominators by 1/(ab)=(1/a+1/b)/(a+b).
For d=1 use n=m+l+2 where m,l are the two indices. For d=2 use n=m+l+1.
The product is a sum over n>=1 with these terms.

```text
d=1    (2 c²/z²) z^n (H1(n)−1/n)/n
d=2    (c²/z) z^n (H1(2n)−H1(n)/2)/n
```

The first expression vanishes at n=1. The second also works for
negative z. Squaring a parent with value pi/sqrt(r) gives pi²/r.
Check the target factor before accepting the weights.

## Parent removal experiment

Run `python3 tools/v9/ablation.py results/v9/catalog results/v9/removal`.
The driver first replays the saved bundle. For each parent, it selects
the product and telescoping goals that used it. Repeat the search with
the full history, with that row removed, and with every equivalent
recurrence removed. Only direct moments and integral squares can be
parents in this experiment. For the five refined angles, the driver
reads the successful shape from `refinement.json`. It checks each
witness against the proof bundle. The other methods are outside the comparison.

Two recurrences share a class when the target, first term and term ratio
agree. Compare the cross products of the two rational functions. The
driver multiplies coefficients. The Rust search checks one more point
than the degree bound after verification of the denominators. This
criterion misses identities that change the first term or use a different
term sequence. The analysis measures dependence on the saved proof
library. It gives no CPU or blind transfer estimate.

## Inferring a recurrence for all powers

Run `python3 tools/v9/powers.py results/v9/catalog results/v9/powers`.
For a replayed parent let F(t) be the sum of t^n/(dn+1), and let
A_p(n) be the coefficient of t^n in F(t)^p. Search uses direct
convolution for p=2 to 4 and n=0 to 4. It fits an affine numerator
and denominator in n and p to the ratio of A_p(n) to the prefix sum
of A_(p−1). It recovers the multiplier p/(dn+p).

For |t|<1 the identity d t F'(t)+F(t)=1/(1−t) follows coefficient
by coefficient. The product rule gives the power recurrence. Replay
checks the fitted quotient by a polynomial identity of degree at most
two in each variable. It proves the denominator positive for n>=0
and p>=2. The parent gives the domain |x|<1 and the relation
c(x)^p F(z(x))^p = log(target(x))^p. The argument proves every
integer p>=2. The coefficient evaluator limits output to 128 terms
and p<=32. Prediction tests use independent rational convolution.

See the [three-parameter product result](products/README.md) for the symbolic rank partition and its literature review.

## State recurrence experiment

Read the [protocol](evaluation/systems/PROTOCOL.md) and the
[measurement record](../../docs/HISTORY.md#study-19-transfer-across-affine-state-systems).
Reproduce the independent audit from the repository root.

```sh
cargo build --offline --release -p discover --bin state -p verify --example state_replay
python3 tools/v9/state_audit.py tools/v9/evaluation/systems/replay.json
python3 tools/v9/systems.py development results/v9/state-development
python3 tools/v9/systems.py transfer results/v9/state-transfer
```

The transfer command checks the original hashes in policy.json, including
both executables. A different build can replay the saved proofs without
changing that file. The inputs are now public regression cases. Keep them
out of training. A rerun cannot establish fresh transfer.

## Parameter laws and minimum observations

See the [worked example](OBSERVATIONS.md) for the definitions and the
rank proof. Each search process reads only its task on standard input.
Use these commands from the repository root.

```sh
cargo build --release --offline -p discover --bin lift_state -p verify --example law_replay
python3 tools/v9/lift.py results/v9/lift
python3 tools/v9/prefix.py results/v9/lift results/v9/prefix
python3 tools/v9/gaps.py results/v9/lift results/v9/gaps
python3 tools/v9/minimum.py results/v9/lift results/v9/minimum.json
python3 tools/v9/profiles.py generate results/v9/profiles.json
cmp tools/v9/minimum.json results/v9/minimum.json
cmp tools/v9/profiles.json results/v9/profiles.json
```

To replay the two saved proof sets without search, build only the
law_replay example and run these commands. The recurrence method
succeeds on six systems. The rank method covers all ten. They are
two checks of the same claims where the systems overlap.

```sh
python3 tools/v9/minimum.py tools/v9/minimum.json
python3 tools/v9/profiles.py tools/v9/profiles.json
```

## Recovery from a single output

The [product study](products/README.md) gives the finite rank partitions
and the cases of permanent loss. The [window study](products/WINDOW.md)
bounds the number of observations for polynomial transitions. The
[four-variable proof](products/FOUR.md) includes commands for independent
replay of the 16 saved cases and for regeneration with the search engine.

## Reuse a two-index proof

The [path experiment](PATHS.md) extracts higher powers, bounds the truncation
error and learns how to choose an endpoint. It includes replay instructions,
the cost comparison and the limits of the timing results.

## Dependence on proof methods

Run `python3 tools/v9/dependencies.py` after building the replay tool.
The [audit](dependencies.json) starts with the 174 checked proofs.
Remove one method and all proofs that require it. Replay each reduced
bundle separately. A row stays covered if any proof survives. A direct
loss means that the row had a proof from the removed method. An indirect
loss means that the row required a parent proof from that method.

| Removed method | Rows left | Direct losses | Indirect losses |
|---|---:|---:|---:|
| Logarithm or arctangent search | 93 | 36 | 25 |
| Integral square | 145 | 4 | 5 |
| Integral powers | 147 | 7 | 0 |
| Binomial prefixes | 149 | 5 | 0 |
| Transfer by a boundary term | 129 | 25 | 0 |
| Cauchy product | 149 | 5 | 0 |
| Composition | 136 | 18 | 0 |
| Harmonic identities | 138 | 16 | 0 |
| Two-index telescoping | 150 | 4 | 0 |
| [Binomial logarithm](BINOMIAL_LOG.md) | 152 | 2 | 0 |
| [Dilogarithm cancellation](DILOG.md) | 153 | 1 | 0 |
| [Shifted factorial cancellation](SHIFTED_WZ.md) | 151 | 3 | 0 |
| [Inverse π cancellation](INVERSE_PI.md) | 151 | 2 | 1 |
| [Modular transformation](MODULAR.md) | 153 | 1 | 0 |
| [Paired Dougall cancellation](DOUGALL.md) | 151 | 3 | 0 |
| [Moving lower limit](DIAGONAL.md) | 153 | 1 | 0 |
| [Second starting point](HALF_ORIGIN.md) | 153 | 1 | 0 |

The audit also computes coverage for all 131,072 subsets using the checked
dependencies. Search, transfer and composition together cover 89 rows.
Every method has at least one row that the other sixteen cannot cover
with the saved proofs. These seventeen labels describe groups of software
methods. A count of independent mathematical families needs a separate
test. The audit does not run a fresh search for alternative proofs.

## Group proofs by mathematical steps

Run `python3 tools/v9/structures.py` to rebuild the [group index](structures.json).
The script first replays all 174 proofs. It records the method used by
each parent before any boundary correction or product. It keeps the
function used to evaluate an integral. It ignores fitted numbers, signs,
powers and the order of factors in a two-index cancellation.

This gives 37 groups. Twenty-eight contain more than one row. For example,
23 proofs integrate a moment and use a logarithm. Another 12 apply a
boundary term to that calculation. The two groups share the same base
operation. Repeated use shows where to test transfer. It does not prove
independence or establish a law for all parameter values.

## Audit overlap between constructions

Run `python3 tools/v9/constructions.py` to rebuild the [overlap report](constructions.json).
The script replays the bundle and checks the 37 paths against the saved
index. Group each path by its first operation. Keep products and boundary
corrections with their parent. Check that the parent occurs in that group.

All ten base operations have at least one row with no alternative in the
bundle. Thus all ten are necessary to cover the 154 proved rows under
this classification. An alternative proof links two operations.

| Linked operations | Shared rows |
|---|---:|
| Log composition and moment | 14 |
| Integral square and two-index cancellation | 1 |
| Modular transformation and two-index cancellation | 3 |
| Moment and two-index cancellation | 1 |

Keep each operation intact. Keep all proofs of a row together. Under
these two rules the catalog splits into at most six disjoint groups
with 126, 13, 7, 5, 2 and 1 rows. For example, row 10 and rows
65, 67 and 68 connect three operations through two-index cancellation.
Other mathematical links could reduce the count further. This audit
uses public data. It gives no independent evaluation credit and does
not count parameter families.

The [extended audit](INDEPENDENCE.md) checks additional proofs, nested
proofs and common rules. Run `python3 -I tools/v9/independence.py`
to reproduce it. Row 134 links the moment and cancellation proofs.

## Recover missing angle proofs

Run `python3 tools/v9/beta_screen.py` to repeat the [factor test](beta_screen.json)
on the 28 public rows from Study 44. The test found five angle cases and
one squared target. The second search in `catalog.py` receives every
unresolved angle goal. It receives no row-specific integral parameters.

An integral moment is the integral of a weight W times the nth power
of q(t) = scale t^(da) (1−t^d)^b. Different W can give identical
moments. Write y=1−t^d. For each rational root of 1−q outside the
integration range, try cancelling the linear factor in y. Also try
cancelling the complementary factor. The first method adds a zero of W
to the linear equations for its coefficients. The second uses the
polynomial quotient. Each proposal must pass the full recurrence check.

For an angle with target π/√R, write the primitive as
k atan(√R f/g)/√R. The new endpoint case has k=2, f(0)=0, f(1)>0
and g(1)=0. The checker substitutes t=y/(1+y) in g and clears the
denominator. A positive constant and nonnegative coefficients prove
g>0 on [0,1). The angle tends to π/2 at 1. The geometric bound keeps
the integrand finite there. The checker also verifies the derivative
as a polynomial identity. A common factor with an interior zero fails
the sign test even if the derivative identity holds.

| Row | a | b | d | Scale | k |
|---|---:|---:|---:|---:|---:|
| 79 | 0 | 3 | 2 | 1/4 | 2 |
| 92 | 1 | 2 | 1 | 1/2 | 2 |
| 104 | 1 | 2 | 2 | 1/2 | 2 |
| 112 | 1 | 2 | 2 | −1/4 | 2 |
| 121 | 1 | 2 | 2 | −27/16 | 3 |

The [bundle](proofs.json) stores W, f, g and the goal for each row.
These examples share the arctangent method. They add no independent
template credit. Row 133 uses [dilogarithm cancellation](DILOG.md).

## Harmonic derivatives

Run `python3 tools/v9/harmonic_tangent.py` for the [three coefficient fits](harmonic_tangent.json).
See [the derivation and limits](HARMONIC.md#two-derivatives-for-three-open-sums).

## Replay polygon bounds and chain laws

For a clean verification build and all checks, run
`sh tools/v9/replay_polygon.sh`. The script uses an empty build directory.
It removes that directory on exit.

For individual checks, run these commands from the repository root.

```sh
cargo build --offline --release -p verify --example polygon --example walk_law --example walk_matrix --example walk_delay --example walk_cutoff
python3 -I tools/v9/polygon.py
python3 -I tools/v9/polygon_cache.py
python3 -I tools/v9/polygon_period.py
python3 -I tools/v9/polygon_law.py
python3 -I tools/v9/walk_law.py
python3 -I tools/v9/walk_short.py
python3 -I tools/v9/walk_transfer.py
python3 -I tools/v9/walk_matrix.py
python3 -I tools/v9/walk_cache.py
python3 -I tools/v9/walk_delay.py
python3 -I tools/v9/walk_triangle.py
python3 -I tools/v9/walk_extend.py
python3 -I tools/v9/walk_cutoff.py
python3 -I tools/v9/walk_extreme.py
```

For discovery, build with
`cargo build --offline --release -p bench --bin bench -p discover --bin polygon --bin walk_law --bin walk_matrix --bin walk_delay`.
Add `--search` to the scripts to replace saved proposals.
See [the experiments and proof limits](POLYGON.md).

## Replay the beta moment reductions

Run `sh tools/v9/replay_beta.sh` to build in an empty directory and check
the catalog and all twelve readers. See [the integral identities](BETA_PAIR.md).
For discovery also build
`cargo build --offline --release -p bench --bin bench -p discover --bin beta_reduce --bin beta_symmetry --bin beta_reflect --bin joint_relation`
and add `--search` to each reader except `beta_general.py`.

```sh
cargo build --offline --release -p verify --example beta_reduce --example beta_symmetry --example beta_reflect --example v8_replay --example joint_relation
python3 -I tools/v9/beta_reduce.py
python3 -I tools/v9/beta_quadratic.py
python3 -I tools/v9/beta_endpoint.py
python3 -I tools/v9/beta_symmetry.py
python3 -I tools/v9/beta_mixed.py
python3 -I tools/v9/beta_cost.py
python3 -I tools/v9/beta_reflect.py
python3 -I tools/v9/beta_partner.py
python3 -I tools/v9/beta_cancel.py
python3 -I tools/v9/beta_joint.py
python3 -I tools/v9/beta_transfer.py
python3 -I tools/v9/beta_general.py
```

See [the finite proof audit](OPERATION_AUDIT.md) for the 40 public laws.

[Learn local graph rules](STAR.md) from small stars.

## Replay the star proofs

Run `sh tools/v9/replay_star.sh` with the locked Rust dependencies in
the local cache. It builds only the independent checkers in an empty
directory. The runs cover [star observations](STAR.md) and
[the constants in the width argument](STAR_WIDTH.md). See also
[the automatic proof search](STAR_DUAL.md). The general
probability argument is written. See [the prior work](STAR_REVIEW.md).
The individual studies list the commands for discovery.

[Journal tests](STAR_DUAL.md#study-446-restart-a-graph-search) cover restart,
edits and repairs. [Replacement counts](STAR_MINIMUM.md) have separate
proofs. Run `sh tools/v9/replay_families.sh` to audit the
[symbolic families](FAMILIES.md) without discovery.
