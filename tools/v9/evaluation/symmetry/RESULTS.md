# Transfer between word symmetries

## Study 256. Freeze the first rule class

The [protocol](PROTOCOL.md) and [pilot source digests](pilot.sha256)
were fixed before these tests. This is a transfer test inside one class
of counting problems. All four use permutations of positions in a word.
The driver gives the learner numerical observations and degree labels.
The learner receives no name or definition. Each group uses ten
observations for degrees two through four.

| Operation | Distinct forecasts | Degrees solved out of eight | Copy rotations | Fit separately |
|---|---:|---:|---:|---:|
| All permutations | 1 | 8 | 0 | 8 |
| Even permutations | 0 | 0 | 0 | 8 |
| Reversal | 0 | 0 | 0 | 8 |
| Rotations and reflections | 0 | 0 | 0 | 8 |

The learner made no extra requests. The failures had no fitting model.
There were no rejected predictions in the selected arm. The rotation
copy failed on all 32 tasks. Direct fitting used 260 more observations
per operation. This is a sample comparison. Timing remains open.

The [driver](transfer.py) uses multiset counts for permutations and
a second count for words with all distinct letters under even permutations.
It uses the number of paired and fixed positions for reflections.
The [verifier](../../../../crates/verify/examples/symmetric_replay.rs)
compares all monomial types. A repeated letter allows an odd swap
without changing the word. This explains why even permutations give
two orbits exactly when every letter is different. For reflections
the verifier finds the fixed positions and assigns each a letter.
Remaining counts must come in pairs. These arguments use the same
mathematics as the data generator. The calculations run separately.

Run the builds in [study 255](../methods/SYMMETRIC.md#replay), then
run `python3 -I tools/v9/evaluation/symmetry/transfer.py`. The
[record](results.json) retains every missing forecast. Later work
uses these tasks only as public development examples.

## Study 257. Combine checked laws

Use the frozen misses only for development. The [new search](../../../../crates/discover/src/bin/symmetric_mix.rs)
tries sums of one, two or three columns. Solve for rational coefficients
on degrees two through four. Keep all fits at the first size with any
solution. Require the selected columns to be independent on training
inputs. The two parents are checked rotation and permutation laws.
Each also supplies a signed version. A term with k factors in degree n
gets sign (−1)^(n−k), the sign of a permutation with k cycles.

A second source of columns fills n positions with blocks of size d,
for d from one to four. Leave unused positions as singletons. For
d>1 also try reserving one block of d positions as singletons.
A block of size d supplies P_d. The learner can request up to two
unit-weight observations to distinguish fits as in study 255.

- Even permutations had one fit using the permutation parent plus
  its signed version. It passed all eight degrees. Without the parents
  there was no fit.
- Reversal had three fits with or without parents. With two letters
  at length eight the answer 136 selected one. It averaged all
  words with the palindromes. All eight degrees passed.
- Rotations with reflections still had no fit. The two kinds of
  reflection at even lengths fix different numbers of positions.
  At odd lengths each reflection fixes one position.

## Study 258. Let the remainder determine the blocks

Allow a reservation only if d divides n, or only if it does not.
Repeat the comparison with the same observations. The new rule for
rotations with reflections gave weight 1/2 to the rotation parent.
Two columns each received 1/4. One uses all possible pairs. The
other reserves one pair as singletons only at even lengths. The
result passed all eight future degrees. This is the usual division
of reflections into types. Without parents no fit passed.

| Training through four | No parents | With parents |
|---|---:|---:|
| Fixed reservation | 8/24 | 16/24 |
| Conditional reservation | 8/24 | 24/24 |

With conditional reservation the reversal query used length nine
and gave 272. All other successful fits needed no further requests.
Training through six gave the same operation coverage on six later
degrees per operation. These are related cases from a development
study. The original transfer score remains 8/32.

Build `cargo build --offline --release -p discover --bin symmetric_mix`.
Run `python3 -I tools/v9/evaluation/symmetry/mix.py` after the earlier
builds. The first two columns give the operation and training limit.
The next two give the number of parents and the reservation option.
Then come initial fits, requests, remaining forecasts, successes and
the first remaining model. The learner receives anonymous laws.
