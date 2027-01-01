# How many distance measurements determine three moments?

## Study 482. Classification for all box sizes

Let N ≥ 1 be the number of positions. Each entry v_i is an integer
from 0 through b, where b ≥ 1. Use indices i=0 through D=N−1.
Define three moments

    X = sum v_i,     Y = sum i v_i,     Z = sum i² v_i.

The possible triples form a finite set. A probe is another triple
in that set. It returns the squared Euclidean distance to the
unknown triple. The task is to recover the triple. Different vectors
can give the same triple. The smallest number of fixed probes is
the metric dimension, since squaring preserves equality of distances.

| Width b | One probe suffices | Two probes are necessary and sufficient |
|---|---|---|
| 1 | N ≤ 14 | N ≥ 15 |
| 2 or 3 | N ≤ 2 | N ≥ 3 |
| ≥ 4 | N = 1 | N ≥ 2 |

No case needs zero probes. The all-zero vector and the first unit
vector give distinct triples. This classification combines an exact
finite certificate with a written argument for arbitrary sizes.

### One probe

The [search](../../../../crates/discover/src/bin/distance_border.rs)
appends one coordinate at a time. Once a probe fails, every extension
fails. Append the probe suffix to both points that it could not
distinguish. Their differences from the probe stay unchanged.
The [independent reader](../../../../crates/verify/examples/distance_border.rs)
turns each failed prefix into an interval of integers in base b+1.
It checks both points, their distinct triples, their distances and
exact coverage of the full list of probes. For a successful probe
it checks the distance of every image.

| b | Last successful length | Successful probe | Failed prefixes | Probes excluded at next length |
|---|---:|---|---:|---:|
| 1 | 14 | Unit vector at index 2 | 212 | 32,768 |
| 2 | 2 | Zero | 11 | 27 |
| 3 | 2 | Zero | 16 | 64 |
| 4 | 1 | Zero | 13 | 25 |

The [certificate](border.json) passed. All 267 deletions, wrong
points and other changes failed. Truncating a successful probe
also works by the suffix argument. At larger widths any probe
lies in a translated box of width four. For each coordinate choose
the left endpoint min(v_i,b−4). Translation preserves all distance
comparisons. For N=1 the zero probe works at every width.

### Two probes

Assume D ≥ 1. Take b−1 copies at index zero for the first probe
and b copies at index D for the second. Their triples are

    P = (b−1, 0, 0),    Q = (b, bD, bD²).

Suppose two triples have equal readings at both probes. Subtract
the two squared-distance equations. With Δ denoting the difference
between the unknown triples, this gives

    ΔX + bD (ΔY + D ΔZ) = 0.

If ΔX is nonzero, exchange the triples so that ΔX is positive.
It is an integer multiple of bD. Each of the D+1 entry differences
is at most b. If one were negative, the sum would be less than bD.
Thus every difference is nonnegative. Both ΔY and ΔZ are then
nonnegative, which contradicts the displayed equation.

The two X values therefore coincide. The probes now give equal
values of Y+D Z and of Y²+Z². Use the identity

    (D Y−Z)² = (1+D²)(Y²+Z²) − (Y+D Z)².

Both D Y−Z values are nonnegative because each term is i(D−i)v_i.
They must be equal. The two linear forms determine Y and Z because
the absolute determinant is 1+D². This proves the upper bound.

### Source review and limits

Search terms included metric dimension, resolving sets, Euclidean
lattices, integer bisectors, moment curves and discrete zonotopes.
The [survey by Tillquist, Frongillo and Lladser](https://arxiv.org/abs/1910.04103)
discusses the general problem of resolving points by distances.
[Bau and Lei](https://doi.org/10.1017/S0004972719000807) study
integer vector groups with distances from unit generators. That
distance differs from the Euclidean distance here. The initial
review leaves priority open. The program found the finite cutoffs.
The general two-probe construction was derived separately.

    cargo build --offline --release -p discover --bin distance_border -p verify --example distance_border -p bench --bin bench
    python3 -I tools/v9/evaluation/independent/border.py --search

## Study 483. Replay the field arguments

The [short proof reader](../../../../crates/verify/examples/field_steps.rs)
translates arithmetic steps into ordinary L0 certificates. It adds
no trusted rule. The [ten arguments](cone.py) passed in 40 steps.
Ten changes of conclusion failed.

The first argument uses probes (p,0,0) and (p+1,h,hm). The
difference equation holds for arbitrary real p,h,m. The next steps
show that a total change of at least h forces a nonnegative
individual change if all other entries sum to at most h. They
also show strict positivity of the projection under the stated
signs. Another check proves the sign of each cone term. The
last steps recover the two remaining coordinates from their norm
and projection. The proof for strict square ordering applies in
both directions.

The integer multiple argument, the passage from each entry to
a sum over arbitrary length and the assembly of the cases remain
written steps. The L0 checks cover the polynomial implications.
The finite reader independently checks the one-probe certificates.

    cargo build --offline --release -p verify --example field_steps
    python3 -I tools/v9/evaluation/independent/cone.py

## Study 484. Change the third moment

Replace Z by the sum of i^e v_i. The two-probe proof still
works for every integer e ≥ 1. Use m=D^(e−1) in study 483.
Each i^e is at most m i. The first projection equation still
has the factor bD.

The initial search discarded everything if it reached the cap
of 262,144 input vectors before finding a failure. This happened
at e=1,3,4. The new partial mode retains each successful probe.
It only reports an exact cutoff if it has a full collision cover.
The [replay](weights.py) checked all [16 records](weights.json.gz)
and rejected 32 mutations. Each number below is a length. A lower
bound applies to the last successful length.

| Exponent | Width 1 | Width 2 | Width 3 | Width 4 |
|---|---:|---:|---:|---:|
| 1 | ≥18 | ≥11 | 2 | 1 |
| 2 | 14 | 2 | 2 | 1 |
| 3 | ≥18 | ≥11 | 3 | 1 |
| 4 | ≥18 | ≥11 | 5 | 1 |

    python3 -I tools/v9/evaluation/independent/weights.py --search

## Study 485. An unlimited range for the zero probe

**Written theorem.** Let b be 1 or 2. For every positive length
and every integer e=1 or e≥3, one reading at the zero vector
determines (X,Y,Z), where Z is the sum of i^e v_i. This resolves
the six lower bounds of study 484 on paper. The exception e=2
is essential by study 482.

Use the letters x,y,z for the three moments of a particular point.
Two bounds will be useful.

    x² ≤ 4y+2x,       x² ≤ 8y+4.

To prove the first, add a copies at position i. The old mass is
at most 2i. The increase in its square is at most 4ia+2a.
For the second bound add (x−2)² to twice the first nonnegative
difference. When e≥3 we also have

    y² ≤ 2 sum i³ v_i ≤ 2z.

Indeed the old first moment is at most i(i−1). Its square
increases by at most 2i²(i−1)a+2i²a = 2i³a.

**Case e=1.** The reading is x²+2y². If two readings agree,
the y values have equal parity. Otherwise two squares of masses
would differ by 2 modulo 4. For y and a larger value at least
y+2, the increase in 2y² is at least 8y+8. The first mass square
is at most 8y+4. Thus y agrees, and x agrees by nonnegativity.

**Case e≥3.** First recover z. Since y and z have equal parity,
the reading modulo 4 determines the parity of z. The mass square
contributes 0 or 1 and the other two squares contribute 0 or 2.
If the other z is larger, its square increases by at least 4z+4.

For y≥5, x≤y. Otherwise x≥y+1 gives x²−2x−4y>0, contrary
to the first bound. Thus x²+y²≤2y²≤4z. For y=3 or 4 at least
one entry occurs at index 2 or higher. Then z≥y+6. The first
bound gives x≤4 at y=3 and x≤5 at y=4. In both cases x²+y²
is less than 4z+4. Finally y≤2 implies z=y. A competing larger
z below 8 must be 2 with the smaller z equal to zero by parity.
Its reading is at least 8 while the first is at most 4. For a
competing z≥8 the first reading is at most 4²+2²+2²=24.
This proves equality of z in all cases.

Next recover y. Its parity is fixed by z. An increase of four
or more raises y² by at least 8y+16. This exceeds x². The
remaining possible increase is two. Let u be the second mass.
Equality of readings requires

    x²−u² = 4(y+1).

Let t be the largest occupied index of the first vector. The
equation ensures x>0. Remove one entry at t. Apply the first
bound to the rest to get

    4(y−t) ≥ (x−1)(x−3),    so    4t ≤ 4x−u²−7.

Consequently

    4(y+2−tu) ≥ (x−2u)² + u ((u−5/2)² + 3/4) + 4 > 0.

The second vector has positive mass u and mean index (y+2)/u
greater than t. By convexity of the power function, its third
moment is at least (y+2)((y+2)/u)^(e−1). This exceeds the first
third moment, which is at most y t^(e−1). This contradiction
settles y. Nonnegative x now follows from its square.

[Seven L0 implications](zero_steps.py) passed in 54 steps. All
seven wrong conclusions failed. The first version of the last
check failed with fractional expressions. Clearing denominators
gave an integer certificate. The parity, induction and convexity
arguments remain written. Priority is open.

    python3 -I tools/v9/evaluation/independent/zero_steps.py

## Study 486. Decode a reading without searching the box

The [Rust decoder](../../../../crates/discover/src/generalize/moment_decode.rs)
takes a promised reading R and the exponent. It has no access to
the source vector or its length. The second lowest bit of R gives
the parity of z. For e=1 take the largest integer with that parity
at most sqrt(R/2). For e≥3 and R≥64 take the corresponding integer
at most sqrt(R). Below 64 the only possible z values are 0,1,2.
Parity identifies 1. A reading of at least 8 separates 2 from 0.

After subtracting z², take the largest possible y of that parity
under the remaining square root. Check it and the value two less.
The proof in study 485 excludes all smaller values. Recover x by an
exact square root. For e≥3 use the necessary inequalities

    y^e ≤ z x^(e−1),
    z 4^(e−1) ≤ y (4y−(x−1)(x−3))^(e−1).

The second inequality comes from the bound on t. The argument
for a gap of two in study 485 separates these choices. The code
handles zero mass separately. It accepts exponents 1 and 3 through
32 and readings up to 4,096 bits. The promise matters. A proposed
triple alone does not prove that a source vector exists.

[Tests](decode.py) covered all 19,683 ternary vectors of length
nine for each of six exponents. They added 372 longer cases and
one vector of a million twos. The [independent reader](../../../../crates/verify/examples/moment_decode.rs)
recomputed all three moments from each vector and the exact reading.
All 118,471 answers agreed. All 174 corrupted answers failed.
The [digest](decode.json) fixes the inputs and results. These
counts include repeated triples and measure test coverage only.

    cargo build --offline --release -p discover --bin moment_decode -p verify --example moment_decode -p bench --bin bench
    python3 -I tools/v9/evaluation/independent/decode.py

## Study 487. Independent replay and wider source review

Run from the project root.

    sh tools/v9/replay_dimension.sh

The script builds five Rust readers in a new directory offline.
It replays the original squared model, the fixed probe tests,
the collision covers, all 17 field implications and the partial
records. Direct sums regenerate the expected decoder output for
comparison with the saved digest. To run the decoder itself use
the command in study 486. The argument linking the steps is written.

### What would count as a precedent?

For study 482 look for a result on the image of a bounded integer
box under the matrix with columns (1,i,i²). The anchors must lie
in that image. A rule allowing an arbitrary real anchor outside
the set changes the problem. For study 485 also look for an
injective encoding by the sum of squares of the count, first
moment and one higher moment. The multiplicity cap of two matters.

The search covered the web and a paper index. The main term groups
were metric dimension with Euclidean subsets or integer grids,
resolving sets with moment curves or discrete zonotopes, distance
queries with detecting matrices, and recovery from power sums with
bounded multiplicities. The following sources answer nearby questions.

| Source | Comparison |
|---|---|
| [Gehér, 2015](https://arxiv.org/abs/1507.05114) | Distances from the vertices of a simplex determine a point under the conditions studied there. The two-probe proof here also uses integer spacing. |
| [Bau and Lei, 2019](https://doi.org/10.1017/S0004972719000807) | The lattice distance comes from unit generators. Here a probe reads a squared Euclidean distance in the image. |
| [Mora, Souto Salorio and Tarrío-Tobar, 2021](https://arxiv.org/abs/2112.08768) | Their grids have graph distance. Our points carry no grid edges. |
| [Melánová, Sturmfels and Winter, 2021](https://arxiv.org/abs/2106.13981) | They recover numbers from power sums. Here the observations are distances and the three sums are the unknowns. |

This review found no exact match in the sources examined. It
does not establish priority. It did not exhaust books, unpublished
proofs or equivalent statements in other coordinates. The two
results share a construction and should stay together in counts.

## Study 488. A wider range for odd powers

**Written theorem.** Width three also needs just one probe at
every length if e is odd and at least five. The zero probe works.
Together with the earlier cutoffs this settles every odd positive
exponent at every width.

### Which probes can work?

At any width b≥2, an interior entry of a probe permits adding or
subtracting one at that position. The resulting triples differ
and their distances agree. Thus every entry must be 0 or b.
If the probe has both values, reflect all entries about b/2 if
necessary so that entry zero is zero. Decrease one full entry at
a positive index by one. For the other candidate also increase
entry zero by two. The differences in total mass from the probe
are −1 and 1. The other two differences are unchanged. This
excludes every mixed corner. The two constant corners have the
same resolving power by reflection.

### Separate the largest moment

Use the notation of study 485. For entries at most three, adding
a copies at index i starts from mass at most 3i and first moment
at most 3i(i−1)/2. The two square increments give

    x² ≤ 6y+3x,    x² ≤ 8y+12,    y² ≤ 3 sum i³ v_i.

For the second inequality add (x−6)² to four times the first
nonnegative difference and divide by three. For i≥2 we have
i^e ≥ 16i and i^e ≥ 4i³. The entry at index one contributes
at most three. Thus

    z ≥ 16y−45,    4y² ≤ 3z+27.

For y≥4 this gives x²+y² < 4z. The [L0 check](wide.py)
verifies the last implication and the three local algebra steps
in 37 steps. All four wrong conclusions failed.

For y≤3 the first bound gives x≤6. If any index at least two
occurs then z≥32 and again x²+y² < 4z. Otherwise the point
comes from positions zero and one. Its reading is at most 54.
The width-three certificate in study 482 checks all 16 such
readings. They are distinct. Every other reading is at least
1,024. Thus the small case is separate.

In the large case the parity of z again follows from the reading
modulo four. The gap to the next square of that parity is 4z+4.
This determines z. For odd e, i^e and i have the same residue
modulo six. Indeed they agree modulo two and modulo three, since
each residue modulo three is 0, 1 or −1. Thus y is known modulo
six. The gap to the next square is 12y+36, larger than x².
This determines y and then x.

For every e≥1 the two-position images are identical. The width
four obstruction from study 482 therefore excludes all lengths
of at least two at width four or more. A single position always
works. At width three, e=1 and e=3 have the exact cutoffs in
study 484. At widths one and two use study 485 for all odd e.
The case of general even e≥6 at width three remains open.

    python3 -I tools/v9/evaluation/independent/wide.py

## Study 489. Decode width three

The wide mode enumerates the 16 small readings for e odd from
5 to 31. Otherwise it takes the largest z under the square root
with the required parity. After subtracting z² it takes the largest
y under the remaining square root with the same residue as z modulo
six. The remaining square gives x.

[Replay](decode.py) covered all vectors of length eight with entries
0 through 3 at four exponents. It added 84 longer vectors across
14 exponents. All [262,228 cases](decode_wide.json) agreed with the
direct reader. It rejected 387 wrong answers. The ordinary reader
still rejects entries above two. Only explicit wide mode changes
the input domain. The decoder assumes a valid reading.

    python3 -I tools/v9/evaluation/independent/decode.py --wide

## Study 490. A collision at exponent six

For e≥5 the large-moment separation in study 488 works without
the oddness assumption. Thus z agrees for equal readings. The
parity of y is fixed by z. A change of at least four in y would
increase its square by at least 8y+16. This exceeds x² by the
bound 8y+12. The only possible collision has y increasing by two.

For two vectors v,w define d=v−w. Seek first moment −2 and high
moment zero for d. The change in mass is even since the difference
of the squared masses is 4(y+1). Set its positive value to 2q.
The condition on the remaining common entries is linear.

    sum_i (q−i) v_i = q²+1,
    max(0,d_i) ≤ v_i ≤ min(3,3+d_i).

The [search](../../../../crates/discover/src/bin/moment_collision.rs)
bounds the possible high moments at each remaining first moment.
It then solves the displayed equation by storing reachable sums.
The first version skipped a common final entry. That restriction
could miss a solution. The saved search includes all such entries.

The [reader](../../../../crates/verify/examples/moment_collision.rs)
verified the [two examples](collisions.json). It checked both
constant corners and the changes covering every other probe
class in study 488. All eight mutations failed.

| Exponent | Length | First image | Second image |
|---|---:|---|---|
| 4 | 6 | (11,17,757) | (7,19,757) |
| 6 | 17 | (24,107,19678489) | (12,109,19678489) |

Both sixth-power triples give 387242929335146. They need two probes
at this length and every longer length by suffix extension.
The search gave no candidate at length 16. Exponent eight hit
the 50 million node limit at length 20. Neither failure establishes
a lower bound.

    cargo build --offline --release -p discover --bin moment_collision -p verify --example moment_collision -p bench --bin bench
    python3 -I tools/v9/evaluation/independent/collisions.py --search

## Study 491. Prove a finite exclusion independently

The [second reader](../../../../crates/verify/src/distance/gap.rs)
enumerates differences from the largest index down. It cuts a
branch only if a remaining sum exceeds three times the sum of
the remaining weights in absolute value. At each surviving leaf
it tries every difference at index zero. Write both vectors as
the positive and negative parts of the difference plus a common
vector. The possible changes to the difference of squared norms
form a finite set of sums. This reader checks their interval first
and enumerates the sums if necessary. An exhausted node budget
leaves the result unknown.

[Replay](gaps.py) excluded the gap of two at exponent six and
length 16. It visited 8,955,164 nodes. There were 1,165 surviving
tails before index zero. The same reader rejected exclusion at
length 17. This closes the width-three cutoff for exponent six
when combined with the written reduction. It also excludes the
gap at exponent eight through length 19 and exponent ten through
length 20. The length 20 check for exponent eight was inconclusive.
The fourth-power cases are controls with an independent answer
from study 484.

    cargo build --offline --release -p verify --example moment_gap
    python3 -I tools/v9/evaluation/independent/gaps.py

## Study 492. Restrict the total change in mass

The [new search](../../../../crates/discover/src/generalize/distance/tight.rs)
keeps bounds on the high moment at each mass and first moment.
It guesses the mass difference 2q. The two vectors must have
weighted sums q²+1 and −q²−1 under weights q−i. The largest
possible positive sum is 3q(q+1)/2. The largest negative
magnitude is 3(N−q−1)(N−q)/2. At an assigned coordinate,
a negative product (q−i)d_i reduces both available extremes by
its magnitude. Stop when either required sum becomes impossible.

The [record](tight.json) shows 114,220 visits at length 16 for
exponent six, down from 4,201,716. At exponent eight the old
limit of 50 million was reached at length 20. The revised search
used 2,475,352 visits there. Visits exclude table construction.
At length 22 it produced the two triples

    (28,146,38609534954)   and   (14,148,38609534954).

Both give the same norm because 28²−14² = 148²−146² = 588.
The separate reader accepted the pairs at exponents four, six
and eight. Nine damaged pairs failed. No candidate emerged at
length 24 for exponents ten, twelve, fourteen or sixteen. No
claim of uniqueness follows from those searches.

## Study 493. The eighth-power cutoff

For each unassigned prefix and each slope m=k^(e−1) in that
prefix, the [reader](../../../../crates/verify/src/distance/gap.rs)
uses the bound

    |z−m y| ≤ 3 sum_j |j^e − m j|.

Here y,z are the required remaining differences. This follows
term by term from |d_j|≤3. The reader intersects these bounds
before branching. It uses no table from discovery.

[Independent replay](tight.py) at exponent eight excluded the gap
of two through length 21. At length 21 it visited 109,919,368
nodes and checked 11,372 surviving differences before index zero.
The length 22 collision gives the other direction. Thus one probe
suffices through 21 and two are necessary from 22 onward, using
the written reduction of study 490. Padding with zeros preserves
the exclusion at shorter lengths. The comparison at exponent
six retained all 1,165 surviving differences at length 16.

    cargo build --offline --release -p discover --bin moment_collision -p bench --bin bench -p verify --example moment_collision --example moment_gap
    python3 -I tools/v9/evaluation/independent/tight.py --search

## Study 494. Store both sides of a probe claim

The [common engine](../../../../crates/discover/src/generalize/distance/mod.rs)
can now store a one-probe question, an explicit successful probe,
a collision refuting all probes at width at least two, or an unknown
result. [Rust replay](../../../../crates/verify/src/distance.rs)
checks each claim on insert, restart and export. A successful probe
restricts to a smaller box by translating a subbox to include that
probe. A failed constant corner extends by appending zeros and
increasing the allowed width. Each proposed result must pass a
fresh check. Parents guide the search. A child proof stands alone.

[The journal test](../../distance_journal.py) stopped after two
records, resumed with three workers and checked the saved segments.
The first six distinct goals gave two proofs, three disproofs and
one unknown. A duplicate input was skipped. Reverse generation
gave nine neighbors. Transfer settled all nine. Direct search
settled seven. Two wider boxes had no direct search in this mode.
This compares coverage only. Four changes to the source, witness
or evidence level failed. The test initially expected capitalized
levels in stored records. Only the summary uses that spelling.

The length 16 positive case at exponent six still returned unknown.
The separate gap reader had the needed evidence. The next step
is to connect that result to a full finite proof of uniqueness.

    cargo build --offline --release -p discover --bin discovery -p bench --bin bench
    python3 -I tools/v9/distance_journal.py

## Study 495. Verify the reduction for each finite input

The [finite reader](../../../../crates/verify/src/distance/separation.rs)
now checks the complete positive claim. For every attainable
mass and first moment it computes the least high moment by
adding one coordinate at a time. The proposed even modulus
must divide i^e−i at every position. Small readings with no
index above one are checked directly. All other high moments
are at least 2^e. For those, the reader verifies that a change
to the next high moment of the same parity exceeds the squared
contribution of the two lower moments. It then checks spacing
of the first moment. It calls the gap exclusion only if needed.
This finite proof no longer depends on the written reduction.

The [initial archive](common_initial.json) had 11 proofs, six
disproofs and one unknown. All 17 changed certificates failed.
The checks include lengths 16 and 17 at exponent six and lengths
21 and 22 at exponent eight. The journal now settles 11 reverse
jobs with reuse and nine directly. It rejects five corruptions.
A length 15 binary goal remained unknown in the journal even
though the earlier prefix certificate settled it separately.

## Study 496. Carry a binary cover in the journal

The [prefix search](../../../../crates/discover/src/generalize/distance/cover.rs)
now returns a complete list of failed binary prefixes when no
single probe survives. The [reader](../../../../crates/verify/src/distance/cover.rs)
checks both images and the exact intervals of covered binary words.
It rejects gaps, overlaps and duplicated prefixes. A larger box
contains a translated binary subbox around each probe. Appending
the probe suffix preserves both differences.

[Common replay](common.py) gave 11 proofs and seven disproofs
in the [updated archive](common.json). All earlier answers stayed
unchanged. The 212 failed prefixes settled the last case. All
230 mutations failed. The restart test still retains an unknown
case at length 64 with binary entries and exponent 12. A limit
on the number of prefixes stops search there.

    cargo build --offline --release -p discover --bin discovery -p verify --example distance_replay -p bench --bin bench
    python3 -I tools/v9/evaluation/independent/common.py --search
    python3 -I tools/v9/distance_journal.py

## Study 497. Choose the next length from the journal

The [selector](../../../../crates/discover/src/bin/distance_frontier.rs)
reads the last verified archive. A working probe also works in
a smaller box. In each coordinate, choose a subinterval of the
requested width that contains the probe entry. Fix unused entries
at the probe. Translation preserves distances and distinct images.
Thus failure also passes to larger boxes. Unknown results give
no bound. Ask the middle untried length between the bounds.

The [six traces](../../distance_frontier.json) use powers 1 to 4,
widths 1 to 5 and lengths 1 to 8. The [control](../../distance_frontier.py)
checks each choice and replays each explicit proof.

| Width order | Separate widths | Share bounds | Rounds with sharing |
|---|---:|---:|---:|
| All at once | 67 | 67 | 4 |
| Increasing | 67 | 55 | 15 |
| Decreasing | 67 | 49 | 15 |

All six runs imply 78 positive and 82 negative answers. With
all widths active at once, sharing saved no questions. Decreasing
width saved 18 of 67 questions but took more rounds than the
simultaneous run. These are question counts on public inputs.
They give no CPU comparison or independent family credit.

    cargo build --offline --release -p discover --bin distance_frontier --bin discovery -p bench --bin bench -p verify --example distance_replay
    python3 -I tools/v9/distance_frontier.py --search

## Study 498. Check each answer without its parent

The decreasing run supplied 49 answers. The journal filled the
[remaining 111](../../distance_grid.json) without a fresh search.
The [reader](../../distance_frontier.py) checks the parent index,
direction of change and actual transformed witness. It cuts a
working probe to length and clips each entry to the new width.
It extends a failing pair with zeros. The independent Rust reader
then sees just the target and its witness. It proved 78 and
disproved 82. No target was missing or repeated. This checks
transport on one finite grid. It adds no family or formula credit.

## Study 499. Let the engine choose both coordinates

For each power, the selector tries each unanswered pair of length
and width. It counts how many open answers would follow from each
outcome. It maximizes the smaller count, then their sum. It breaks
ties by shorter length and then larger width. Each power gets one
request per round. The [trace](../../distance_adaptive.json) records
11 rounds with 41 requests and 119 transfers. All 160 certificates
passed separate replay. The best fixed order used 49 requests in
15 rounds. The simultaneous control still used fewer rounds at four.
The comparison measures questions. The new selection rule also has
a cost. It scans the open pairs for each candidate.

## Study 500. Error in two squared distances

Fix the mass coordinate in the earlier proof. Subtract its known
contribution from each reading. The remaining problem has two
planar probes. Translate the first to zero. Call the second (a,b).
For points (y,z) and (v,w) let r and s be the differences of their
squared readings at the first and second probes. Use the same
order for both differences. Put

    D = a²+b²,  L = (y−v)²+(z−w)²,  g = r−s,
    T = by−az,  U = bv−aw,  H = T+U,
    P = a(y+v)+b(z+w),  F = 2Dr−gP.

For T,U ≥ c ≥ 0 the first certificate proves

    16 c² D L ≤ g² H² + F².

The right side equals 4 D L H². The difference factors as
4 D L (H−2c)(H+2c). The constant 16 is sharp. Take probes
(0,0),(0,1), points (1,0),(1,1) and c=1. Both sides equal 16.

At c=0 this bound gives no information. Order the two points
so that T ≥ U ≥ 0. The second certificate proves

    4 D L ≤ g² + 2 F.

The difference is 8 U (T−U). Equality holds on the boundary U=0.
For distinct probes and identical readings this forces L=0.
With the same probes as above and points (t,0),(0,0) for t>0,
each squared reading changes by t². The point moves by t.
No fixed multiple of the reading error bounds this movement
near zero. For quantitative use the bounds also depend on
the location of the points. They apply to the planar step only.

The [two hand-built certificates](stability.py) use 19 and seven
L0 steps. All eight changes failed. This is one symbolic family.
The checks make no claim about who found these bounds first.

## Study 501. The first proof can give a weak bound

The [Rust search](../../../../crates/discover/src/bin/residual_product.rs)
takes two expressions A,B, nonnegative premises and candidate
sums of squares. It divides out common factors C. It tries products
U V of sums of premises. Two polynomial coefficients determine
integers k,m in A = k B + m C U V. It checks the full identity
and sends a derivation to the L0 reader. The input specifies the
two sides but supplies no k, m or choice of product.

The [first results](product_search.json) gave k=4 after 1,142
products for the interior and k=4 after two for the edge. Both
proofs passed and both changes failed. Removing common factors
from the search left the interior open. The first answer reached
only one quarter of the hand bound. Its factors were H+c and H−c.

## Study 502. Require equality at a feasible point

The second search checks binary points after each proposed proof.
It asks for B>0 and A=kB at a point satisfying all premises.
The [independent reader](../../../../crates/verify/examples/attain.rs)
evaluates the original expressions at that point. A valid inequality
and a valid equality point together exclude every larger coefficient.

The [search](product_search.py) recovered 16 after 2,780 products
and 4 after two. The [two proofs](product_sharp.json) and both
equality points passed. Two wrong proof references, two zero points
and two wrong coefficients failed. Stopping one product earlier
gave no result in each search. An absent binary point does not
disprove a bound. This method misses optima attained elsewhere.

    cargo build --offline --release -p discover --bin residual_product -p bench --bin bench -p verify --example attain --example field_steps
    python3 -I tools/v9/evaluation/independent/product_search.py --search

## Study 503. Use equality before searching for proof terms

Find the least A/B over feasible binary points with B positive.
Try the resulting integer coefficient k. After removing the common
factors, divide A−kB by each proposed sum U. If division is exact,
look up the quotient among earlier sums times a positive integer.
The [saved witnesses](product_divide.json) passed both readers.
The interior needed 75 divisions in place of 2,780 product fits.
The edge needed two divisions in place of two fits.

The [timing test](product_time.py) ran eight paired batches in
alternating order. Each batch used three copies of one task.
Times are median child CPU milliseconds per input. They include
process startup, search, L0 replay and equality checks.

| Case | Fit products | Divide | Result |
|---|---:|---:|---|
| Interior | 112.657 | 25.490 | 4.42 times faster |
| Edge | 5.228 | 7.100 | 36 percent slower |

The full search for an equality point costs time on the easy case.
These timings cover two related inputs on a shared machine.
They give no estimate of general transfer.

## Study 504. Transfer the equality search to sums of products

The [new search](../../../../crates/discover/src/bin/residual_product/cone.rs)
uses the least binary ratio from study 503. It collects every
feasible binary point where the proposed inequality is tight.
These include points where both sides vanish. Each term of a
nonnegative sum must vanish there. Remove premise products that
fail this test. Solve for nonnegative rational weights by exact
linear programming. In the second run, find a basis for all affine
forms that vanish on these points. Include their squares.

The [19 public inputs](product_transfer.py) use interval data,
ordered sequences and nonnegative vertex weights. For an interval
[l,u], write V = n sum x_i² − (sum x_i)². The first goal bounds
4V by n²(u−l)². The second bounds V by the product of the two
sums of distances to the endpoints. The sorting goal compares
matching in order with matching in reverse. The graph goals bound
the sum of edge products by a multiple of the squared total weight.

| Source | Products only | Also square the basis |
|---|---:|---:|
| Interval width | 0/3 | 3/3 |
| Interval mean | 3/3 | 3/3 |
| Sorting | 1/1 | 1/1 |
| Cycles | 0/6 | 3/6 |
| Complete graphs | 0/6 | 0/6 |

The [14 successful records](product_transfer.json) passed both L0
and equality replay. All 28 changes failed. Only the even cycles
passed. A triangle appears in both graph lists up to a scale.
These are coverage counts. They do not represent 19 families or
independent inputs. The solver uses an exact positive rational
weight through the existing L0 constant rule.

## Study 505. Take differences before squaring

For a complete graph, all tight nonzero binary points have equal
coordinates. Subtracting two basis forms gives the difference of
two coordinates. Its square supplies a missing proof term. The
[extended search](product_pairs.json) proved 17 of the 19 inputs.
It recovered every complete graph and the equivalent triangle.
All 34 changes failed. Cycles of lengths five and seven remained
unknown. A tight point at each edge forces the coefficients of
a vanishing linear form to alternate in sign. On an odd cycle they
must all be zero. The zero vector also forces the constant to vanish.
Thus the method cannot learn a useful global affine square here.

## Study 506. Use a different square at each vertex

Write R for a quadratic difference and S for the sum of the
variables. At variable i, let d_i be the coefficient of its square.
For positive d_i the [search](../../../../crates/discover/src/bin/residual_product/cone.rs)
takes the derivative of R in that variable and divides by 2d_i.
Call the resulting linear form L_i. Subtract the sum of d_i x_i L_i²
from S R. The pure cubes cancel. A remainder with nonnegative
coefficients gives a proof on nonnegative inputs. The verifier checks
homogeneity, the origin and the identity on S=1.

The [five certificates](product_weighted.json) proved every cycle
from four to eight. Their remainders had 0, 5, 12, 21 and 32 terms.
All ten changes failed. Together with study 505 this settles all
19 public inputs. The weighted method alone missed every complete
graph and did not apply to the interval and sorting problems.

For a triangle-free graph take R = S² − 4 sum over edges x_i x_j.
The derivative gives L_i = S − 2 sum over neighbors of i of x_j.
In the remainder, each triple with exactly one edge contributes
4 times the product of its three variables. All other terms vanish.
This written argument covers all finite triangle-free graphs.
The replay above covers five cycles.

This construction has prior work. In the complement graph a largest
independent set has size two if the original graph has an edge and
no triangles. [Laurent and Vargas, Example 4.8](https://arxiv.org/pdf/2109.12876#page=11)
give the corresponding first-order certificate result and cite
earlier work. Their [Theorem 3.8](https://arxiv.org/pdf/2109.12876#page=9)
also characterizes diagonal rescaling of the five-cycle matrix
with the ordinary sum multiplier. No novelty claim is made.

    python3 -I tools/v9/evaluation/independent/product_transfer.py --search

## Study 507. Separate the scales of points and proofs

Replace each variable x_i by d_i x_i. Recover d_i from the
square coefficients of the first expression. The [four controls](product_scale.py)
use all choices of 1 or 3 and two consecutive orders on cycles
of length five and seven. This gives 34 and 130 inputs. They are
rescalings, so they receive no new formula credit.

The ordinary sum multiplier gave 17 and 30 proofs. The multiplier
sum d_i x_i gave 34 and 130. Scaling the binary points by a common
multiple divided by d_i made no difference. Even the consecutive
orders have a binary equality point. The largest weight equals the
sum of its two neighbors. All [422 successful records](product_scale.json.gz)
passed replay. All 422 incomplete scales failed.

In coordinates z_i=d_i x_i the ordinary sum uses weights w_i=1/d_i.
For a triple with just one edge ij and third vertex k, the residual
coefficient is 4(w_i+w_j−w_k). Other coefficients vanish. The sign
test predicted every result for this specific derivative proof.
It need not decide whether another proof works.

## Study 508. Force the equality search to change coordinates

Use weights 2^((s i) mod n) for steps s from 1 to (n−1)/2 on
the same two odd cycles. The binary points now have distinct
powers of two at all occupied vertices in the scaled coordinates.
At equality every occupied vertex has neighbors of half the total
weight, by the local square identity. This would give two disjoint
sets of equal positive weight, impossible by binary expansion.

The [five controls](product_powers.json.gz) all needed both changes.
Scaling just the proof, just the points or neither gave zero.
Using both gave five proofs with equality. All five incomplete
scales failed. These remain substitutions in one family.

[Laurent and Vargas, Example 6.2](https://arxiv.org/pdf/2109.12876#page=19)
also prove uniqueness for the complement of a maximal triangle-free
graph. Uniqueness for that class cannot be claimed here. Outside
that class the forced local square may have extra choices.

## Study 509. Change the signs of local forms

Fix the multiplier to the ordinary sum. Use scaled points in both
runs. In scaled coordinates, the derivative gives a linear form
with coefficients 1 and −1. Keep the diagonal positive and the
edges negative. Permit a positive off-diagonal entry to change
sign if the vertices have no common neighbor. A common neighbor
would make the coefficient of the corresponding path negative.
On a negative cubic term, branch on unused signs in that triple.
Limit the search to 20,000 patterns. Replay the full polynomial.

[Paired changes](product_signs.json.gz) gave 17/34 and 93/130.
Independent changes gave 17/34 and 107/130. The derivative alone
gave 17 and 30. Each successful proof used the ordinary sum. All
234 incomplete scales failed. This test does not establish why
the other attempts failed.

## Study 510. Exhaust both sign classes

An [independent counter](../../../../crates/verify/examples/cycle_signs.rs)
checks every assignment at distance three. Edge signs must be
negative by the coefficient with a repeated vertex. Signs at distance
two must be positive by the triple on the path of length two.
The diagonal is positive by convention. This leaves 14 directed
choices on a seven-cycle and none on a five-cycle. The counter
compares each cubic coefficient directly for all 16,384 assignments.
The [audit](sign_audit.py) matched every success and failure from
study 509. All four invalid domains failed.

The 14 extra cases reduce to two patterns under rotation and
reflection. With scales (1,1,1,1,1,3,3) there are 288 independent
sign patterns and no paired one. With (1,1,1,1,3,3,3) there are
96 and no paired one. This is a restriction on these signed
local squares. It does not exclude other positive matrix proofs.

## Study 511. A continuous boundary for two sign classes

Take scales 1 and t with t ≥ 1. For a triple i,j,k divide the
residual coefficient by 4 d_i d_j d_k and multiply by t.
Each of the three terms is now zero, ±1 or ±t. Its sum is at+b
with integer coefficients and |a|+|b| ≤ 3. The only possible
roots at or above one of a nonzero expression are 1 and 2.
The [reader](../../../../crates/verify/examples/cycle_signs.rs)
checks the endpoint and slope tests for all such pairs. It then
counts signs at 1, 3/2, 2 and 3. These four tests cover the two
endpoints and both open intervals. The identity of every permitted
sign pattern stays fixed within each open interval.

The [audit](sign_audit.py) checked 26 binary patterns up to
rotation and reflection on cycles of lengths five and seven.
Every pattern has paired signs for 1 ≤ t ≤ 2. For t > 2 exactly
two patterns admit independent signs and no paired ones.

| Scales on the seven-cycle | t=1 | 1<t<2 | t=2 | t>2 |
|---|---:|---:|---:|---:|
| 1,1,1,1,1,t,t | 6317 / 29 | 958 / 29 | 958 / 29 | 288 / 0 |
| 1,1,1,1,t,t,t | 6317 / 29 | 810 / 29 | 810 / 29 | 96 / 0 |

Each entry counts independent and paired sign matrices in that
order. These are representations of the same inequality. The
threshold applies to the prescribed signs with one square per
variable. Priority is open.

## Study 512. Use several squares in one row

The [search](../../../../crates/discover/src/bin/residual_product/cone.rs)
now lists the allowed signed forms for each variable. It fits
nonnegative rational weights by matching pure cubes and triples
containing an edge. Positive slack terms are allowed on triples.
It expands the full remainder before returning a proof.

Of the eight unsolved representatives, one gave a [certificate](sign_mix.json).
The seven-cycle with scales (1,3,3,3,3,3,3) uses three squares at
vertex zero. The other rows use one each. L0 replay used 122 steps.
The equality point passed and a changed multiplier failed. The
remaining seven cases are unknown for this search. The result
suggests looking at the path from vertex two to vertex five.
