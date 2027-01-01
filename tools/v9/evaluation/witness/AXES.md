# What can the scores identify?

## Study 221. Change one coordinate at a time

Assume the score is the magnitude of a sum. At the origin the sum
is nonzero. Choose its sign so that its value A is positive. Moving
one step along coordinate i adds dᵢ. The next step adds dᵢ rᵢ.
Each further step multiplies the last increment by rᵢ > 0. Different
coordinates contribute independently. Use rᵢ = 1 for a constant axis.

This includes powers on a geometric grid. For example, if x takes
values 1, 2, 4, 8, then x² has increments 3, 12, 48. Its ratio is 4.
A reciprocal has ratio 1/2. Each coordinate can have its own ratio.
A ratio of 1 gives a linear function of the step number.

**Claim.** For n coordinates, at most 1 + 3n scores identify the
whole function in this class. Read the origin once. On each axis
read steps 1 and 2. Try both signs for each reading. The first two
increments give the step and the ratio. Discard impossible choices.
Read step 3 only if two choices remain.

**Proof.** Each nonconstant signed sequence is strictly monotone.
Two sequences moving in opposite directions from A cannot agree
again. If they have equal magnitudes at steps 1, 2 and 3, their
sum must vanish at all three steps. The increments of that sum
have the form b rᵏ + c sᵏ. Two consecutive zero increments force
both coefficients to vanish or r = s and b = −c. Either way the
sum is constant, which contradicts its initial value 2A.

For two sequences moving in the same direction the sum is strictly
monotone. It vanishes at most once. The sequences must therefore
agree at the origin and at two later steps. The increments of their
difference have at most one change of sign, since (r/s)ᵏ is monotone.
More precisely, zero sums on two disjoint consecutive blocks would
require the same weighted average of (r/s)ᵏ on both blocks, with
positive weights sᵏ. That forces r = s and equal first increments.
A constant and a strictly monotone sequence can have the same
magnitude at most twice. This covers zeros in the readings as well.
The shared sign at the origin now fixes how to add all axes.

**Why step 3 matters.** At x = 1, 2, 4 the expressions 3x − 15 and
x² − 13 both have magnitudes 12, 9, 3. At x = 8 they give 9 and 51.
At a zero origin the axes cannot align their signs. For example,
|u + v| and |u − v| agree on both axes. An extra term uv also
escapes every axis check. Independent checks of proposed zeros
remain necessary.

The [learner](../../../../crates/discover/src/generalize/axis.rs)
requests exact integer magnitudes. The [checker](../../../../crates/verify/src/axis.rs)
tries every sign on all supplied readings and requires one consistent
axis. It checks the finite data under the stated assumptions. The
general bound above has a written proof.

Use anchors 1 through 16 and first increments −16 through 16.
Take all reduced positive ratios with numerator and denominator
at most six. Scale by the denominator squared for integer readings.
All 12,144 trials passed replay. Of these, 441 included a zero and
11,107 required step 3. These trials include repeated constants.
The tests reject an ambiguous prefix, a wrong ratio and a zero anchor.

Run `cargo test --workspace --lib generalize::axis -- --nocapture`.

## Study 222. Combine the extra readings

Assume exact scores and unrestricted nonnegative integer step numbers.
The first two readings per axis leave at most two choices. To see
this, write x and y for their magnitudes. From A to −x the sequence
must decrease, so y must exceed x. From A to +x it can decrease
only when A > x. In that case both signs of y can work only if
y < x. From A to +x with x > A it must increase, allowing only +y.
Equal consecutive signed values require a constant sequence. A zero
has just one sign.

**Claim.** In the same class, 2n + 2 readings suffice. After the
origin and two steps per coordinate, choose one point that separates
every remaining choice. The calculation can take exponential space.

**Proof.** Start with the single partial sum A. Keep all partial
sums nonzero with distinct magnitudes. Add a coordinate by trying
positive integer distances k in order. Each extended sum is an old
sum plus the contribution of one possible axis. For each pair of
extended sums, exclude equality and opposition. Also exclude zero.

Each forbidden equality has at most two solutions. Its successive
differences have the form b rᵏ + c sᵏ, so the block argument above
applies unless the equality holds identically. Different parents
exclude an identity at k = 0. For the same parent, opposition is
impossible at zero. Equality for all k would mean the two axis
choices were identical. A single extended sum starts nonzero.
Thus, with m extended sums, at most 2m² distances are forbidden.
Some distance through 2m² + 1 works. Induction gives a point whose
one magnitude selects a unique complete model.

The implementation limits the search to eight axes and distance 16.
It can return no design. The verifier reconstructs the alternatives
from the first two readings and checks the complete list of predicted
magnitudes. This checks a specific point. The unrestricted existence
argument is a written proof. Input range and response size matter.

Use 32 deterministic trials per row. Every axis has two possible
laws after its first two readings. The true increments are positive
integers. The alternative can have a negative first increment.
Repeated trials use the same parameters on all axes within a trial.
Counts in the two limit columns use the maximum distance selected.

| Axes | Repeated | Through 3 | Through 8 | Largest distance | Distances tried | Final predictions |
|---:|:---:|---:|---:|---:|---:|---:|
| 2 | no | 32 | 32 | 3 | 130 | 128 |
| 2 | yes | 32 | 32 | 3 | 128 | 128 |
| 4 | no | 32 | 32 | 3 | 211 | 512 |
| 4 | yes | 0 | 32 | 5 | 326 | 512 |
| 6 | no | 26 | 32 | 5 | 357 | 2,048 |
| 6 | yes | 0 | 31 | 9 | 680 | 2,048 |
| 8 | no | 22 | 32 | 5 | 522 | 8,192 |
| 8 | yes | 0 | 31 | 11 | 1,166 | 8,192 |

All 256 designs passed. The 21,760 final predictions illustrate the
cost of the combined test. With eight coordinates the query count
fell from 25 to 18. Repeated axes require distinct positive distances
for one combined test. Otherwise swapping two axis choices preserves
the answer, or a zero distance hides a choice. Thus distance at least
n is necessary in the worst case for this design. These are synthetic
trials with shared rules. They give no transfer or formula credit.

## Study 223. Pair the unresolved coordinates

**Corrected claim.** One reading separates any two ambiguous
coordinates if distances through 4 are available. Distance 3 can
fail. Thus 1 + 2n + ⌈b/2⌉ readings suffice, where b is the number of
ambiguous coordinates after step 2. The number of predictions grows
linearly. Handle a leftover coordinate by reading step 3.

**Proof.** The two possible signed values on one axis at a chosen
step are m ± h with h positive. For two axes, the four joint sums
are C ± h ± g, where C is the sum of the two midpoints minus A.
Their magnitudes are distinct exactly when h and g differ and
C is outside {0, ±h, ±g}. This follows by subtracting and adding
each pair. One of the four magnitudes can be zero.

The sign analysis in study 222 gives three ambiguous types. The
first version missed the third type and failed the small grid test.

| Conditions | Two signed paths starting at A | First step with opposite signs | Half gap |
|---|---|---:|---:|
| A < x < y | (x, y) and (−x, −y) | 1 | x |
| A > x > y > 0 | (x, y) and (x, −y) | 2 | y |
| 0 < x < A and x < y | (x, −y) and (−x, −y) | 1 | x |

Use the listed steps when the gaps differ. Both midpoints vanish
and C = −A. If equal gaps exceed A, both axes have the first type.
Move one to step 2, which increases its gap.

For equal gaps below A, change just one axis. If either has the
second type, move it to step 3. Its two values are
±y − (x ∓ y)²/(A − x). Its half gap increases to
g = y + 2xy/(A − x). Now |C| − g = A − y + (x − y)²/(A − x) > 0.

For two axes of the third type, the two values at step 3 are
−y − (y + x)²/(A − x) and −y − (y − x)²/(A + x). Both are negative,
so |C| exceeds A and the new half gap g. Subtraction gives

    g = x (x² + y² + 2Ay) / (A² − x²).

If either g differs from x, move that axis to step 3. If both
equal x, move one to step 4. The paths agree at step 2. From
there the lower path has larger absolute increments and a larger
positive ratio, since (y + x)/(A − x) > (y − x)/(A + x).
The gap therefore increases strictly from step 3 to step 4.
Both values remain negative. This proves separation.

**Sharp example.** Take two copies of (A,x,y) = (17,1,7).
The two possible signed paths through step 4 are

    17,  1, −7, −11, −13
    17, −1, −7,  −9, −29/3.

At steps 0 and 2 there is no choice to observe. At steps 1 and 3
the half gap is one. Thus no pair of steps through 3 works.
The checker accepts all four possible replies at (1,4) after
scaling by 24. The test also checks all 16 smaller points.
This is a lower bound for one combined reading after the given
prefix. It does not cover other ways to choose the initial readings.

With A from 1 to 8 and the four readings from 0 to 8, the test
found 8,652 ordered ambiguous pairs. The largest step was 1 for
3,864 pairs, 2 for 3,164 and 3 for 1,624. Replay accepted all
34,608 predictions, including 1,512 zeros. The separate example
above exercises step 4. Run the study 221 command for all three tests.

## Study 224. Generate all exceptional triples

For the third type, the half gap stays equal to x exactly when

    (A + y)² = 2(A² − x²).

Choose coprime positive integers p,q with 2p² < q² and q < 2p.
Form three numbers

    D = q² + 2p²,    X = q² − 2p²,    Y = 4pq − D.

Divide all three by 2 if q is even. These give every primitive
integer triple (A,x,y) once. Here primitive means no common factor
greater than one.

**Proof.** The expressions satisfy the equation. Also D − X = 4p²
and Y − X = 2q(2p − q). The inequalities give exactly the required
order. For the converse take p/q = (A + y)/(2(A + x)) in lowest
terms. Substitution gives AX = xD and AY = yD by the equation.
Thus the original triple is proportional to the generated one.
The inverse ratio determines p,q uniquely. No odd prime divides
both D and X, since it would divide both p and q. For even q,
p is odd and D has remainder 2 modulo 4. For odd q, D is odd.
This proves the factor rule and gives p² ≤ A.

The [certificate generator](../../../../crates/discover/src/generalize/axis_proof.rs)
uses 89 L0 steps for seven algebraic claims. They include the gap
equation, strict increase at step 4, the three forward identities
and the two inverse identities. To prove strict increase it sets
u = A − x and v = y − x. It expands the difference after clearing
positive denominators and proves each remaining monomial positive.
The independent verifier accepted all seven proofs and rejected
all seven changed conclusions. The integer divisibility argument
and the connection between claims have written proofs.

At A ≤ 4,096 the generator gave 200 primitive triples. A direct
search over 8,386,560 pairs (A,x) gave exactly the same set. The
first three are (17,1,7), (43,7,17) and (57,7,23). Each repeated
pair selected step 4. This counts examples of one rule.

## Study 225. Overlap the readings

**Known method.** In the coin weighing problem a reading gives the
number of selected coins of one type. Lindström's bound for a family
closed under subsets appears as [Theorem 6.1 in this paper](https://arxiv.org/pdf/2012.00396#page=12).
The full family of subsets of r elements gives 2ʳ − 1 readings
for r 2ʳ⁻¹ binary choices. We use the same sizes. The related problem
of identifying a system from magnitudes has a different model in
[Beinert and Hasannasab](https://arxiv.org/abs/2103.10086).
This is a limited source check. Priority for the score model and
the weighted construction remains open.

**Weighted counts.** Suppose a reading returns the total weight
of selected positive choices. The weights are known and positive.
Use nonempty subsets S in order of their binary index. Assign |S|
coordinates to S, or fewer for the final group. Sort the weights
within each group in increasing order. For coordinate j starting
at zero, mark 2ʲ odd-sized subsets of S. Include that coordinate
in query T exactly when T intersects S in a marked subset.

Process the groups in reverse order. Sum the remaining answers
over nonempty T contained in S, with sign positive for odd size
and negative for even size. Every earlier group lacks at least one
element of S. Toggling that element cancels its contribution.
The omitted empty query would contribute zero. Each coordinate
in the current group now contributes 2ʲ times its weight if set.
This exceeds the sum of all earlier coefficients in that group.
Read the choices from largest to smallest and subtract them.

The [checker](../../../../crates/verify/src/axis_counts.rs) takes
subset differences of every column. It groups columns by their
last nonzero row. Within each group it checks strict dominance
after sorting absolute coefficients. If two assignments differ,
use the highest affected group. Its largest changed coefficient
cannot cancel. The checker does not assume the generator's ordering.

| Binary choices | 4 | 12 | 32 | 80 | 192 | 448 | 1,024 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Weighted counts | 3 | 7 | 15 | 31 | 63 | 127 | 255 |

All 21 designs passed. The [decoder](../../../../crates/discover/src/generalize/axis_counts.rs)
recovered 168 test assignments. Weights were equal, varied from
1 to 101, or close to the unsigned 64-bit limit. Removing a column's
contribution failed all 21 checks. Negative counts were rejected.
These are weighted counts. The original sensor returns a magnitude.

## Study 226. Read magnitudes directly

Take ambiguous axes of types two and three. Choose the first step
where the two signed values differ. These values are ±h with
0 < h < A. For a reading that selects k ≥ 2 axes, let S be their
signed total, H the sum of the h values and B = (k − 1)A.
The measured value is |S − B|.

**Claim.** This magnitude determines the signed total. If one sign
is negative, then S < B. More precisely, for a negative coordinate
with weight h, (S + H)/2 ≤ H − h < B. Thus S and H cannot have the
same magnitude after subtracting B. If the observed magnitude equals
|H − B|, take S = H. Otherwise subtract the magnitude from B to get
S. The weight of the positive choices is (S + H)/2. Apply study 225.

This argument also permits a zero magnitude. A singleton query cannot
identify the sign at this step. The implementation declines designs
with a singleton row. The full subset designs with r ≥ 2 have at least
two terms in each row. A query that contains two elements already
includes their two singleton columns. A singleton query also picks
a column from a two-element group that marks both odd subsets.

All 28 trials passed. They used repeated (17,1,7) readings, a mixture
of types two and three, and positive choices with anchors 3 or 4,096.
Before taking magnitudes, 1,500 joint sums were negative, one was
zero and 503 were positive. Changed and truncated replies failed
replay. For 1,024 ambiguous axes the total is 2,304 readings.
This includes the origin, 2,048 initial readings and 255 joint
readings. Separate step 3 checks would use 3,073. This assumes
exact observations and independent contributions as in study 221.

## Study 227. Use a reference only when needed

When a half gap exceeds the anchor, one magnitude can hide the
sign. For example take A = 6 and three weights 12, 12, 12. The offset is 12.
Signed totals 36 and −12 both give magnitude 24.

For each reading, compute the two possible totals B ± m. Reject
totals outside [−H,H]. Each total must be congruent to H modulo
twice the common divisor of the weights. Unless its magnitude is H,
it must be at most H minus twice the smallest weight. When both
distinct candidates survive, add a known nonzero change d on a
reference coordinate. The two possible squared replies differ by
4dm, so this resolves the sign. Replay checks the reference axis,
the selected values and each discarded alternative.

Use A = 6 and a reference with the three readings 12, 18, 24.
Use the two initial readings x and 2x on each other coordinate.
Choose the positive first value every third time, starting at zero.
The mixed case uses x = 7 + (13j mod 17). Count joint readings only.

| Inputs | 4 | 12 | 32 | 80 | 192 | 448 | 1,024 |
|---|---:|---:|---:|---:|---:|---:|---:|
| x = 12 | 3 | 8 | 16 | 32 | 63 | 127 | 255 |
| x = 7 | 3 | 7 | 15 | 31 | 63 | 127 | 255 |
| Mixed | 4 | 9 | 23 | 46 | 88 | 192 | 418 |

All 21 trials passed. For the mixed case at 1,024 inputs, the
total was 1 + 3 + 2,048 + 418 = 2,470. This includes the reference
and the origin. A missing required repeat failed replay. In real
use the reference needs a known nonzero change. These trials supply
a separate axis for it.

## Study 228. Use an input as the reference

Look for an ambiguous coordinate whose two possible signed values
at step 3 are both nonintegers. Read it once to select its path.
Keep it at step 3 for every joint query. Its contribution d is
now known. The other axes still use integer readings.

**Proof.** For each query, start from the value with every selected
sign negative. This equals an integer plus d. Every change of sign
adds twice an integer. For a magnitude m, try m and −m as signed
replies. If both fit, adding the two expressions would imply that
d is an integer. Thus only one works. Subtract the starting value
and divide by two to get the weighted count. This argument also
covers a half-integer d. It requires exact fractional readings.

The verifier enumerates the two paths on the reference coordinate.
It checks the signed values on all other axes, the weighted design
and every original magnitude. The reference is part of the input.

On the mixed data of study 227 the second coordinate has x = 20.
Its two possible third values are 40 + 400/14 and −40 − 400/26.
They are both fractional. All seven sizes passed with the original
signs and with all signs reversed. At 1,024 coordinates, one extra
reading and 255 joint readings gave 2,305 in total. Study 227 used
2,470 with a separate integer reference. Both counts include all
initial readings. This comparison assumes access to fractional
scores. It does not measure CPU time. All 14 changed replies failed
replay. For (6,12,24) both third values are integers. The algorithm
declined this control without a query.
