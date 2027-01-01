# Reuse a checked result on a changed object

## Study 229. Separate proposal rules from verification

Use the open cases from [study 199](RESULTS.md). Replay the first
order and check all 40 parent polynomials. Change each input. Supply
the following mathematical rules to propose the child as its parent
plus a correction. The original [Rust verifier](../../../../crates/verify/src/families.rs)
checks the child directly from its definition. It never sees the
parent or the proposed rule.

| Operation | Change and reason for the correction | Different corrections out of four |
|---|---|---:|
| Area | Insert the origin after the first vertex. Remove the first oriented edge term. | 4 |
| Determinant | Increase the first diagonal entry by one. Add its minor. | 4 |
| Distance | Add a coordinate with zero basis components. Add its square. | 1 |
| Jobs | Append a job of unit weight and duration equal to total duration. It runs last. Add twice the duration. | 4 |
| Maximum | Add a fixed polynomial and subtract the square of the linear factor at the maximum. The same point still attains the bound. | 1 |
| Operators | Swap adjacent unlike factors. Add or subtract the product with both removed by the product rule. | 4 |
| Path | Add a required final edge. Add its weight. | 1 |
| Rotations | Add a color of weight one. Average the extra fixed word weights over rotations. | 4 |
| Sets | Add a vertex adjacent to all vertices. Its singleton is the only extra set. | 1 |
| Signs | Add one fair sign. The second moment gains one. The fourth gains one plus six times the second moment. | 3 |

All 40 proposed children passed. The 80 source objects were distinct,
as were the 80 coefficient vectors after padding with zeros. Removing
the parent or correction failed all 80 checks. Replacing a parent by
each of the other three in its operation failed all 120 checks.

**Limits.** The rule table was supplied by hand. The verifier
recomputed the proof. Four corrections were constant across all
parents of their operation. The area and determinant rules both
use signed minors. The path and job rules use a forced final step.
All changes use addition of a correction. Do not add ten to the
template count or treat the cases as independent transfer groups.

Run `python3 -I tools/v9/evaluation/methods/extend.py` with the
study 199 binaries. The frozen inputs and policy are unchanged.

## Study 230. Learn a correction on three parents

Use the same four checked changes per operation. Hold one out in
turn. The isolated [Rust search](../../../../crates/discover/src/generalize/correction.rs)
sees only anonymous polynomial lists. The inputs are one, the first
four and last old entries, up to two extra entries at the end, the
change to the first entry and the two sums of entries. The search
tries one or two products with integer multipliers ±1, ±2, ±3, ±6.
The first three cases supply their verified differences. Only the
fourth difference is hidden. A fixed control copies the first
training difference. The [reader](corrections.py) checks each fit
and submits the proposed child to the symbolic verifier.

The learner solved 20 of 40 with 20 proposals. Copying solved 16.
The learner solved all four area, job, distance, path and set cases.
Copying solved distance, maximum, path and set cases. The learner
missed every determinant, maximum, operator, rotation and sign case.
A single constant can be useful when the edit never changes.

Change the four constant edits by replacing the added weight, new
coordinate or upward shift with a different linear polynomial per
case. Recheck every target before scoring. The original training
changes predicted 12 of 16. Training on the other three varied edits
also gave 12 of 16. Copying solved zero in both arms. All misses
were maxima. The change in the first coefficient also contains a
contribution from a square. The raw first change cannot isolate it.

Build `cargo build --release -p discover --bin correction` and run
`python3 -I tools/v9/evaluation/methods/corrections.py`. These are
open data. Repeated folds are paired tests. They add no independent
formula credit. The grouping by operation is supplied.

## Study 231. Search for a denominator

Run the same reader with four settings. With `--rich` add the changes
to entries 1 and 2, counting from zero. With `--ratio` allow a
denominator equal to a nonzero constant column times 1 through 8.
The numerator can use integer multipliers of magnitude 1 through 8.
It must divide exactly on the test case. Recheck the numerator on
all three training changes and the test prediction.

| Inputs and search | Original /40 | Varied test /16 | Varied training and test /16 |
|---|---:|---:|---:|
| Original | 20 | 12 | 12 |
| More columns | 20 | 12 | 12 |
| Ratios | 20 | 12 | 12 |
| Both | 24 | 16 | 16 |

Every issued prediction passed replay. With both changes, all twelve
maximum fits gave the same rule. Let A, B and C be the changes in the
constant, linear and quadratic coefficients of the objective.

    predicted change in maximum = (4AC − B²)/(4C).

This is the familiar vertex value of a quadratic. Its use here needs
a condition. The original function and the added quadratic must attain
their maxima at a common point. The samples all have this property.
A fit alone cannot justify it for other inputs.

## Study 232. Infer the square and the equality condition

Send the twelve accepted ratios to the [proof generator](../../../../crates/discover/src/generalize/correction_proof.rs).
It forms the numerator minus the denominator times the added
polynomial. It tries both signs and looks for a square of one or
two monomials. It takes square roots of terms with even powers and
checks the cross term by exact expansion. It found the square of
B + 2Ct and chose the positive denominator −4C.

Let u be the old value at t, M an upper bound on u, and w the
learned change. The first proof assumes C < 0 and the ratio equation.
It shows that M + w bounds the new value by the identity

    (−4C) (M + w − u − A − Bt − Ct²)
       = (−4C) (M − u) + (B + 2Ct)².

The second proof gives equality when u = M and B + 2Ct = 0.
The application must still find a common point in the domain.
All twelve fits gave the same [two certificates](maximum_proof.json).
The L0 verifier accepted them and rejected copies without the
equation defining w. These are two conclusions about one rule.

For a test with different maxima, use −a t² and −b (t−1)² on
[0,1], with a,b from 1 through 8. Each function has maximum zero.
The sum has maximum −ab/(a+b) at b/(a+b). All 64 claims of zero
failed. The 64 corrected values passed the independent maximum
checker. These values were supplied for the control.

Build `cargo build --release -p discover --bin lift_change --bin correction`.
Run `python3 -I tools/v9/evaluation/methods/lift.py` to regenerate
and compare the proofs and replay the controls.

## Study 233. Feed failures back into the search

Start with the first 16 checked corrections from study 232. For
positive weights aᵢ and positions xᵢ, the objective at t is the
negative sum of aᵢ(t − xᵢ)². Write M(i,j) for the sum of aᵢ to
power i times xᵢ to power j. The [Rust search](../../../../crates/discover/src/generalize/moment_change.rs)
tries one or two signed products divided by a nonzero feature.
Its features are one and M(i,j) for i = 0 through 2, j = 0 through
3. The powers and the form of the search were supplied. The learner
receives only the checked training examples and the test positions
and weights. An independent maximum checker verifies the true values
and the predictions. Add the first failed example to training.

| Training size | Development results /64 | New example as (weight, position) | Square proof |
|---:|---:|---|---|
| 16 | 16 | (1,0), (1,2) | No |
| 17 | 16 | (1,1), (1,3) | No |
| 18 | 28 | (1,1), (2,3) | No |
| 19 | 64 | None | Yes |

The final rule used three sums. Put W = M(1,0), S = M(1,1)
and T = M(1,2). It predicted the maximum S²/W − T.
The [proof record](moments.json) contains an eight-step bound
and a six-step equality proof. They use the square (Wt − S)²,
with W positive. In the generic bound take the old value and
old bound both zero. The objective expands to 2St − Wt² − T.
For positive weights the weighted mean S/W is between the least
and greatest positions. It therefore gives equality on an interval
containing them. The expansion and domain argument here are written.
The verifier uses a change of scale to map the interval to [0,1].

The same law passed 64 further examples with 3, 5, 10 and 20 terms,
16 of each. These are synthetic checks on the same quadratic model.
The result is the familiar weighted mean rule. No novelty claim.
Build `cargo build --release -p discover --bin moment_change` and
run `python3 -I tools/v9/evaluation/methods/moments.py`.

## Study 234. Find the endpoint conditions

For an objective f on [0,1], form f(e) − f(t) for e = 0 or 1.
The [generator](../../../../crates/discover/src/generalize/endpoint.rs)
expands each power tʲ as tʲ times (t + (1−t))^(d−j). This gives
coefficients of tⁱ(1−t)^(d−i), the Bernstein basis without its
binomial factors. Take nonnegativity of each nonzero coefficient
as a condition. The L0 checker multiplies each condition by the
corresponding factors and adds them. The generator supports d ≤ 16.
For a general polynomial the conditions are sufficient.

For f(t) = 2St − Wt² − T, the generated conditions at degree two are

- Left endpoint if S ≤ 0 and 2S ≤ W.
- Right endpoint if S ≥ W and 2S ≥ W.

These cover all cases except W > 0 and 0 < S < W.
Indeed if 2S ≤ W and the left test fails, S > 0 and W ≥ 2S > S.
If 2S ≥ W and the right test fails, W > S and S ≥ W/2 > 0.
The interior case has the maximum at S/W by study 233.
These arguments allow W = 0 and negative W. The positive-weight
mean interpretation has a smaller domain.

Both bound certificates passed. Damaging one coefficient in each
failed replay. For integer S,W between −12 and 12, exact endpoint
attainment selected left alone 276 times, right alone 276 times,
both seven times and neither 66 times. All 66 met the interior test.
The coverage argument above is written. Run
`cargo test --workspace --lib generalize::endpoint -- --nocapture`.

## Study 235. Reuse existing square proofs on separate coefficients

A nonzero sum of nonnegative multiples of tⁱ(1−t)^(d−i) is strictly
positive in the open interval. Thus no degree can certify a nonzero
gap with an interior zero by this method alone. Test the gap

    h(t) (dt − a)^k (u(1+t) + v(2−t))

for u,v ≥ 0, 0 ≤ t ≤ 1, h equal to t or 1−t and k equal to 2
or 4. Use seven fractions a/d in (0,1). Both the endpoint where h
vanishes and a/d give equality. Replacing the plus between the two
terms by a minus makes the claim false.

The [added search step](../../../../crates/prover/src/exact/sections.rs)
groups terms by all powers outside a bounded variable. It proves
the remaining one-variable coefficients by existing square and
interval proofs, then checks the sign of each multiplier. Combine
the proofs by multiplication and addition. No new verifier rule
is needed. The search tries up to six variables and twelve groups.

The previous exact step alone solved zero of 28. The extended step
solved all 28. The verifier checked all 56 equality points. With
the minus sign, all 28 proofs failed and exact counterexamples
passed at u = 0, v = 1 and the opposite endpoint. This comparison
covers one step of the prover. Run
`cargo test --workspace --lib tied_maxima -- --nocapture`.

## Study 236. Compare the complete transformation planner

The [driver](../../../../crates/prover/examples/sections.rs) calls
`planner::prove` twice per input in separate processes. Only the
availability of the coefficient step changes. Each proof must pass
independent L0 replay. The [runner](sections.py) alternates the order,
limits numeric libraries to one thread and records process CPU from
startup through replay. Score a proof only if it completes by the
cutoff. Compare 25, 100 and 500 milliseconds per problem. Use the
28 tied maxima, 28 cases with different roots in the two coefficients
and 14 positive controls without an interior zero.

| Cases | Original proofs | Extended proofs | Original median ms | Extended median ms |
|---|---:|---:|---:|---:|
| Common root | 0/28 | 28/28 | 5.172 | 6.006 |
| Different roots | 0/28 | 28/28 | 4.828 | 6.520 |
| Controls | 14/14 | 14/14 | 4.818 | 4.235 |

All cutoffs gave the same coverage. A second run reproduced the
counts. All 56 original misses returned unknown. The extra work
increased median CPU on the two groups that gained proofs. This
tests one planner on related public examples. It does not measure
the full solver portfolio or a general speedup.

Build `cargo build --release -p prover --example sections`.
Run `python3 -I tools/v9/evaluation/methods/sections.py --generate`
to time both arms. Omit the flag to read the [first run](sections.json).

## Study 237. Change the weights using the assumptions

Take two weights f,g. Assume af − dg ≥ 0 and g ≥ 0. Use these
weights on (2t−1)²(1+t) and (3t−1)²(2−t), respectively. Test all
a,d from 1 through 4, with (f,g) equal to (u,v), (u²,v²) or (uv,v²).

The raw coefficient of g is negative at t = 1/3. Splitting by the
original monomials gave zero of 48. The search now tries known
nonnegative expressions as weights. It solves exact linear systems
to express the old monomials in these weights. It applies the same
single variable proof step to the resulting coefficients. The L0
checker multiplies the proved expressions and checks the original
goal directly. This implementation tries up to 16 selections among
ten candidates with at most six weights in a basis.

All 48 certificates passed. Removing the comparison between f
and g invalidated them all. At u = 0, v = 1 and t = 1/3 all
48 reduced statements had verified counterexamples. This grid
repeats the same argument. It gives no extra family credit.
Run `cargo test --workspace --lib dependent_weights -- --nocapture`.

## Study 238. Learn which assumptions to try first

After a successful replay, [SectionHistory](../../../../crates/prover/src/exact/sections.rs)
records the sign and degree of each term in each selected weight.
It ignores names and coefficient sizes. The [driver](../../../../crates/prover/examples/weight_history.rs)
saves and reloads this information. It freezes updates during the
test and requires a fresh proof on each success. Training uses the
weights u − 11v and v. Another arm uses u − 11v and u + 11v.
The cold arm starts empty.

Each test has ten candidate weights and permits 16 pairs. Charge
17 for failure. Use a = 12 through 27. Swap variable names every
other case. The desired weights multiply different squared factors
as in study 237. The extra assumptions follow from the desired pair.

| Desired weights | Eight extra weights | Cold | Trained | Other training |
|---|---|---:|---:|---:|
| u − av, v | u + jv | 8 | 16 | 8 |
| u − av, v | u − jv | 0 | 16 | 0 |
| u − av, u + av | u and seven mixed signs | 0 | 0 | 0 |
| Charged attempts | All 48 | 688 | 304 | 752 |
| Median process CPU ms | Three runs | 215.306 | 132.715 | 232.783 |

All 32 trained wins took one attempt. All eight cold wins did too.
The alternate training required nine attempts for its eight wins.
The CPU includes training, saving and loading the pattern in memory,
test generation, search and replay. The arms rotated start order.
The inputs are public and share a construction. The chosen pattern
can help or hurt. In the third group even matching signs are ambiguous.

Build `cargo build --release -p prover --example weight_history`.
Run `python3 -I tools/v9/evaluation/methods/weights.py` to time again
and compare with the [saved decisions](weights.json).

## Study 239. Find which two inequalities imply the others

Represent a candidate weight as its two coefficients. Find two
independent vectors L,R in positive orientation. If a vector is
outside the angle, replace the corresponding end. At the end require
a positive determinant for L,R and nonnegative determinants for L,X
and X,R for every candidate X. Otherwise fall back to the usual order.

Solving in the chosen basis gives coefficients det(X,R)/det(L,R)
and det(L,X)/det(L,R). Both are nonnegative. Thus the two selected
inequalities imply all candidates. Try this pair first and check every
proof as before. The transformation planner now uses this order.

The direct rule solved all 48 on its first pair. The training rule
solved 32, the other two arms eight each. Median CPU over four
rotated runs was 85.251 ms for the direct rule, 167.545 for training,
211.668 for cold and 264.851 for other training. These public cases
favor a direct calculation. The learning result in study 238 depends
on the chosen comparison. Run `python3 -I tools/v9/evaluation/methods/weights.py --outer`
to replay the [additional decisions](outer.json) and time all four arms.

## Study 240. Replace a weaker inequality

With n independent columns as a basis, express every other weight
in that basis. If a weight has exactly one positive coefficient and
at least one negative coefficient, replace the basis column at the
positive position. Solving for the old column gives a nonnegative
combination of the new columns. Each step strictly enlarges the set
of combinations and no removed column needs to enter again. Stop if
no such replacement exists. Use the basis only if all coefficients
are now nonnegative. Otherwise try the original order.

The [driver](../../../../crates/prover/examples/weight_dimension.rs)
uses n weights in a chain. Each weight multiplies a square that
vanishes at n−1 of n rational test points. At the remaining point,
only this weight matters. Add inequalities involving two variables
or positive combinations of all weights. There are ten candidate
columns in each case. Rotate the variable names and vary the points.
Allow at most 16 proof attempts.

| Weights | Two variables /8 | All weights mixed /8 |
|---|---:|---:|
| 3 | 8 | 7 |
| 4 | 8 | 2 |
| 5 | 8 | 1 |

The original order found zero of 48. Replacement found 34 on the
first attempt. Median process CPU over four runs was 1,218.94 ms
and 976.74 ms respectively. A single replacement can stall when
several positive coefficients remain. These inputs share a construction.
Build `cargo build --release -p prover --example weight_dimension`
and run `python3 -I tools/v9/evaluation/methods/dimension.py`.

## Study 241. Find supporting planes when replacement stalls

A supporting plane here is a linear equation through the origin.
Every candidate column lies on the same side or on the plane.
Choose n−1 independent columns and compute a perpendicular vector
by rational elimination. Keep the plane only if the dot products
with all candidates have one weak sign. Store which columns give
zero. Skip later selections that lie on an existing plane.

Stop at n different planes. For each, look for a column on every
other plane and off this one. If all exist, orient each perpendicular
vector so its dot products are nonnegative. Pairing those vectors
with the chosen columns gives a diagonal matrix with strictly positive
diagonal. Thus the columns are independent. For any candidate, each
coordinate in the new basis is its dot product divided by the
corresponding positive diagonal entry. All coordinates are nonnegative.

The search is a fallback after single replacements. It can inspect
up to 252 subsets for six weights and ten candidates. If no basis
is found, keep the ordinary search. The verifier still checks the
original polynomial proof. The geometric choice has no proof authority.

All 48 inputs passed on the first proof attempt. Median CPU for
the 48 cases was 679.28 ms, including plane selection. On the same
run the replacement method used 1,100.52 ms for 34 proofs. The cold
order used 1,184.14 ms for zero. This measures the complete batch.
The comparison does not isolate the time spent on each of the 14
previous misses. The planner now uses the fallback. Run the study 240
reader with `--planes` to check the [additional record](planes.json).
