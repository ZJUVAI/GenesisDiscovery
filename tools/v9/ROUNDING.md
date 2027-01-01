# Study 281. When a straight line predicts the best path

The accuracy comparison in [study 271](DIAGONAL.md#study-271-transfer-the-error-comparison-to-row-140)
uses two kinds of steps. Write N for the number of steps in the first
direction and B for the total. The error is the positive remainder.
At a tie choose the smaller N. Here x is the positive starting shift.

For row 136 the best N is the smaller of B and ceil((x+B)/3)−1.
For x=1 the same three steps repeat forever. For any fixed x the
optimal step sequence is eventually periodic with period three.

For row 140 the limiting fraction of first steps is 1/√2. A repeating
word would give a rational fraction. Thus no eventually repeating
path can be optimal for all budgets. A simpler question remains.
Can we round a straight line to predict every best endpoint?

## Exact rule

Put z=x+B. Take B≥1. The independently checked score for the nth
comparison has the sign of 2z²−2z−4n²+3n since z−1>0.
For x=p/q with positive integers p,q put Y=2p+(2B−1)q. Increasing
the first step count from n−1 to n improves the sum precisely when

    [q(8n−3)]² < 8Y² + q².

The score decreases through zero. Thus the least optimal count is

    min(B, floor((3q + isqrt(8Y²+q²−1))/(8q))).

Here isqrt means the integer part of the square root. Subtracting
one handles the strict inequality. For B=0 take N=0. Dividing the
formula by B gives the limiting fraction above.

The linear estimate uses isqrt(8Y²) instead. It is exact whenever
q=1. The square roots differ by less than q, so a miss always
undercounts by exactly one.

## A finite test for infinitely many misses

**Claim.** For each positive rational x the estimate either works at
all budgets or fails infinitely often. There is a finite test for the
two outcomes. The answer depends only on the fractional part of x.

A miss at budget B gives integers X=q(8n−3), Y=2p+(2B−1)q with

    0 < D = X²−8Y² < q²,   X ≡ 5q mod 8q,   Y ≡ 2p−q mod 2q.

Conversely such a pair gives a miss if 1≤n≤B. To deal with these
size constraints, use the integer map

    U(X,Y) = (3X+8Y, X+3Y).

It preserves D and has integer inverse (3X−8Y, 3Y−X). For X>0,
Y≥0 and D>0, the first inverse coordinate is positive. While
3Y≥X, the second is nonnegative and strictly smaller than Y.
This process stops at a unique reduced pair with X>3Y. Then
D>Y² and 9D>X². Hence 0≤Y<q and 1≤X<3q. Only finitely many
reduced pairs need examination.

Modulo 8q the map is a permutation. Each pair returns to its
starting residue in at most (8q)² steps. If a residue on a cycle
satisfies both congruences, the same residue occurs infinitely often
on the forward integer orbit. Its coordinates grow without bound.
Since D is fixed, X/Y tends to √8. Thus n/B tends to 1/√2.
Eventually 1≤n≤B and every such hit gives a miss. If no residue
qualifies there can be no miss. The residue test uses p modulo q.
This proves the claim for the whole domain.

## Checked examples

The [search](path_rounding.py) enumerates D and reduced Y, then
follows U forward. The [Rust checker](../../crates/verify/examples/path_rounding.rs)
replays the cubic parent and its score. It checks the scaled score
identity by polynomial interpolation. It enumerates reduced X,Y
and follows the inverse permutation instead. It checks every claimed
numerator set, including empty sets. The descent and growth arguments
above are written proofs.

Among 1,260 reduced shifts in (0,1] with q≤64, the [classification](path_rounding.json)
gives 426 with infinitely many misses and 834 with none. Scanning
budgets through 512 exposed only 114 of the 426. All 3,872 selected
endpoints passed independent replay. Six changed sets failed.

The first exceptional denominator is 8. Its two numerators are 3 and 5.
For x=1/9 the reduced pair (7,0) has D=49. After three steps it gives
(693,245). At B=14 the estimate gives 9 and the best count is 10.
Repeating 12 steps on this orbit gives further misses at budgets
20,918,045,624 and 32,146,785,618,455,651,234. This illustrates why
a long finite scan alone gives weak evidence. Priority is open.

    cargo build --release --offline -p verify --example path_rounding --example endpoint --example v8_replay
    python3 -I tools/v9/path_rounding.py --generate
    python3 -I tools/v9/path_rounding.py

## Study 282. Count the misses

Let λ=3+√8. For each reduced pair, count the qualifying residues in
one cycle modulo 8q. Divide the count by the cycle length. Add these
fractions across all reduced pairs to get c(p,q). For fixed p,q the
number of misses through budget H is

    c(p,q) log(H)/log(λ) + O(1).

The last term stays bounded as H increases. Each step multiplies
X+√8Y by λ and divides X−√8Y by λ. Thus Y grows as a positive
constant times λ to the step number. Each qualifying residue occurs
once per cycle. Only finitely many early hits can fall outside the
budget range. In fact for 0<p≤q and B≥1, a positive X=q(8n−3)
gives n≥1. If n≥B+1 then X≥q(8B+5) and Y≤q(2B+1), so D>q².
The descent gives a unique reduced pair. The two roots differ by
less than q and successive X values differ by 8q. Each budget is
therefore counted at most once.

For 0<p<q, replacing p by q−p preserves c. Reflection in Y reverses
the orbit and changes the required Y residue to its negative.
For a reduced pair with Y>0, one forward step after reflection gives
(3X−8Y,X−3Y). This is reduced since its first coordinate exceeds
three times the second by Y. For Y=0 the seed stays fixed.
These operations preserve cycle lengths and counts.

The [forward scan](path_frequency.py) and the Rust inverse scan
agreed on [all coefficients](path_frequency.json) through q=64.
The 426 positive values range from 1/62 to 1/4. For 1/9 the value
is 1/12. Six changed maps failed. We checked 15,325 misses through
10^512 with the exact endpoint formula. The latest first miss was
at B=995058882161988223896634876901005260641551768 for 38/61.
The [general Pell orbit method](https://math.stanford.edu/~conrad/154Page/handouts/genpell#page=1)
is classical. A limited search on rounding and Pell equations did
not settle priority for this application.

    python3 -I tools/v9/path_frequency.py
