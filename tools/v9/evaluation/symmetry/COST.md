# Cost of reusing symmetric laws

Use the public three operations from studies 257 and 258. Each arm
must try them in the order even permutations, reversal, rotations with
reflections. The report measures complete operations. A success requires
all laws from degree two through twelve to pass independent replay.
Charge a common budget of two CPU seconds. Credit only operations
whose full replay finishes before this limit. Continue to the end to
measure total cost. Use the same order of tasks in all arms. Run arms
twice in reverse order on the second pass. Report both runs.

- Direct. Fit all degrees separately. Send one batch per operation.
- No parents. Fit through four. Use the conditional block search alone.
- Warm. Start with saved rotation and permutation laws. Include reading
  and verifying both parents. Then run the same block search with parents.
- Cold. Learn both parents from degrees two through four. Allow up to
  two unit-weight queries per parent. Include all training and verification.

Each block search gets at most two extra requests. The cost includes
the driver, numerical values, isolated process startup, training and
verification. Measure CPU of the parent and completed children. Exclude
the shared driver import and builds. These public results measure a
specific workflow. They cannot establish a speed ratio for other tasks.

## Study 259. Original solver

The [two runs](cost.json) gave the following results. Times include
independent checks. The counts are the number of successful operations
within two CPU seconds in each run.

| Arm | Queries | CPU seconds, first | CPU seconds, second | Within budget |
|---|---:|---:|---:|---:|
| Direct rational elimination | 810 | 5.463 | 5.373 | 1, 1 |
| Block search without parents | 31 | 0.740 | 0.732 | 1, 1 |
| Saved parents | 31 | 1.037 | 1.089 | 3, 3 |
| Learn both parents | 52 | 1.570 | 1.575 | 3, 3 |

Direct fitting eventually solved all three. Without parents the
block search solved only reversal. Relative to direct fitting,
learning both parents reduced observations by a factor of 15.58.
This comparison depends on the direct solver. Test faster elimination
before drawing a broader conclusion about CPU.

Run `python3 -I tools/v9/evaluation/symmetry/cost.py`. Rebuild the
[cache](parents.json) with `--prepare`. Use the builds from studies
255 and 258. Timing depends on the machine.

## Study 260. Improve the direct baseline

The [integer solver](../../../../crates/discover/src/bin/symmetric_direct.rs)
uses fraction-free elimination with pivoting. It checks that every
division has zero remainder. Back substitution uses exact rationals.
It accepts only square systems of full rank. All 33 direct fits passed
the original symbolic verifier on each run. A test checks a matrix
that needs an exchange of rows and a singular matrix. The number of
observations is unchanged.

| Arm | Queries | CPU seconds, first | CPU seconds, second | Within budget |
|---|---:|---:|---:|---:|
| Direct integer elimination | 810 | 1.201 | 1.218 | 3, 3 |
| Block search without parents | 31 | 0.714 | 0.677 | 1, 1 |
| Saved parents | 31 | 1.079 | 0.961 | 3, 3 |
| Learn both parents | 52 | 1.471 | 1.366 | 3, 3 |

The [new comparison](integer.json) changes the CPU conclusion.
Direct fitting beats learning both parents on these inexpensive
observations. Reusing saved parents still took less time on these
two runs. Per-process startup contributes to all times. The robust
benefit in this experiment is fewer observations. The extra cost of
learning parents divided by the 758 observations saved gives a
break-even estimate of 0.356 and 0.195 ms of added CPU per observation
respectively. This assumes uniform additional observation costs.

Build `cargo build --offline --release -p discover --bin symmetric_direct`
and run `python3 -I tools/v9/evaluation/symmetry/cost.py --integer`.
Run the solver test with `cargo test --offline --workspace --lib --bins pivot_and_singular`.

## Study 261. Compare a general point evaluator

Use exactly the same degrees, operations, sampling points, budget
and arm order as study 260. For each point, sum over multiplicities of
letters. Group equal multiplicities together. Count orbits for one
fixed assignment of multiplicities by the stabilizer or fixed words.
Evaluate each monomial symmetric function by assigning its exponents
to letters without replacement. Cache all subproblems across degrees
and across operations inside each arm. Clear the cache between arms.
Before timing compare every requested value on the complete partition
design and every possible unit-weight query against the earlier fast
evaluator. This measures the same task with another implementation.
The faster specialized evaluator remains available. A result on the
general evaluator cannot establish a speed gain when the fast one
is available.

The two evaluators agreed on all 1,515 calls. These include repeated
unit-weight inputs. [Two timed runs](points.json) gave 1.245 and 1.261
seconds for direct fitting. Learning both parents took 1.572 and
1.566. Saved parents took 1.000 and 1.055. The direct arm evaluated
19,148 different monomial subproblems. Learning both parents used
89. The three full strategies again met the two-second limit.
Efficient caching kept the extra work small. Run
`python3 -I tools/v9/evaluation/symmetry/points.py`.

## Study 262. Reduce process startup overhead

The earlier driver launched another Python interpreter for each batch.
The [new launcher](startup.py) runs the same file access guard in the
child immediately before starting Rust. It requires a single-threaded
driver on Linux and accepts only five fixed executables. Each batch
still uses a fresh directory and a separate process. The guard tests
that the data directories cannot be read. The compiler, engines,
fast point evaluator, operation order and CPU limit are unchanged.

| Arm | CPU seconds, first | CPU seconds, second | Within budget |
|---|---:|---:|---:|
| Direct integer elimination | 0.838 | 0.826 | 3, 3 |
| Block search without parents | 0.083 | 0.093 | 1, 1 |
| Saved parents | 0.202 | 0.192 | 3, 3 |
| Learn both parents | 0.270 | 0.285 | 3, 3 |

The [record](startup.json) has the same query counts and completed
operations as study 260. With this launcher learning both parents used
about a third of the direct CPU time. Startup costs changed the earlier
ranking because reuse sends more batches. The result still depends on
the direct algorithm. Run `python3 -I tools/v9/evaluation/symmetry/startup.py`.

## Study 263. Direct interpolation without a matrix

Use the same weights as the previous direct fits. Each input is an
integer partition of n. For a homogeneous symmetric polynomial of
degree n these data give a direct formula. The proof below also
explains why the square systems in study 253 had full rank.

First take a fixed number of coordinates. Write (x)ₖ for the falling
product x(x−1)…(x−k+1), with (x)₀=1. Sum over all nonnegative
integer vectors a with sum n.

    H(x) = Σₐ f(a) ∏ᵢ (xᵢ)_{aᵢ} / aᵢ!

On the sample grid only the term a=x survives. At every grid point
that term gives f(x). Such values determine the polynomial on the
plane Σxᵢ=n. To see this, eliminate the last variable. The remaining
integer vectors have sum at most n. The products of falling factorials
in these variables, divided by their factorials, form a triangular
evaluation matrix with diagonal one in increasing total degree.
Thus H and f agree throughout the plane. Multiply each term of degree
r by (P₁/n)^(n−r) to make H homogeneous of degree n. Scaling extends
the identity to Σxᵢ≠0. Polynomial identity extends it to the rest.

The [Rust implementation](../../../../crates/discover/src/bin/symmetric_simplex.rs)
groups ordered vectors by their positive parts. For each list use
distinct coordinates for its labelled parts. Divide by the factorial
of each multiplicity to remove repeats. To evaluate this sum, multiply
the unrestricted first factor by the sum on the remaining list. Then
subtract collisions with each other part. A collision uses

    (x)ₖ (x)ⱼ = Σₛ binom(k,s) binom(j,s) s! (x)_{k+j−s}.

Choose s shared positions in each list and a bijection between them.
The remaining positions must have distinct values. The solver caches
shorter expansions. It uses checked integer coefficients and exact
rational output. Its sample design is more restrictive than general
linear elimination. Missing or duplicated partition inputs fail.

| Arm | CPU seconds, first | CPU seconds, second | Within budget |
|---|---:|---:|---:|
| Direct formula | 0.153 | 0.155 | 3, 3 |
| Block search without parents | 0.084 | 0.087 | 1, 1 |
| Saved parents | 0.207 | 0.210 | 3, 3 |
| Learn both parents | 0.275 | 0.278 | 3, 3 |

The [measurements](simplex.json) use the faster launcher in all arms.
Direct fitting now beats both reuse arms on CPU. Learning still uses
52 observations against 810. Both comparisons matter. The data do
not justify a general speed claim. All direct laws passed symbolic
replay. Build `cargo build --offline --release -p discover --bin symmetric_simplex`
and run `python3 -I tools/v9/evaluation/symmetry/startup.py --simplex`.
