# Transfer a search order for finite witnesses

## Development trial

Use only the four formal equations checked in study 213. Their common
proof mechanism gives one training source. Fix the leading coefficients
of P and Q at degree zero to the known constant and one. Search for
the remaining coefficients in the order 2P₁, 2P₂, Q₁, Q₂. Use integers
from −8 to 8 in the first two slots and −1 to 1 in the last two.
Each query gives a count of failed equations in degrees one through six
of Q G'/G = P. A zero count still needs independent formal replay.
This score has no authority to accept a proof.

Try four shuffles with seeds 1 through 4. Use one common shuffled
order for all policies in a paired trial. An attempted candidate costs
one. Charge 97 for failure within 96 attempts. Minimize total charged
cost across the 16 tasks. Break ties in the order below. Compare
a fixed learned policy with every fixed alternative on future cases.

1. Take the next untried item in shuffled order.
2. Minimize the sum of absolute entries.
3. Minimize the number of nonzero entries.
4. Minimize the number of changed entries from the best failed item.
5. Minimize total absolute change from that item.
6. Minimize the largest absolute change from that item.
7. Minimize the number of changes, then total absolute change.

For policies 4 through 7 use the first shuffled item to start. Keep
the first item at the best score so far. Break every candidate tie by
the original shuffled order. Repeat no index. Only the count of failed
conditions returns to the learner after an attempt. The learner must
work offline and see no evaluation files, operation names or solutions.

## Limits

Ordering finite candidates is the shared strategy. Record the cost
of constructing candidate sets separately from the search score.
This trial cannot measure speed of general proof search. No input
from the four training laws can serve as a transfer case. Freeze
the transfer tasks, controls, independent proof checks and scoring
before generating any evaluation data.

## Transfer protocol

Freeze Edit from the checked training record. Use four fresh instances
per row below. Draw a single new seed after locking all source digests.
Give each row and instance its own random stream. Keep all draws even
if a problem has no solution. Generate the candidate pool from the
public domain alone. Shuffle once per case with a separate stream.
Reuse this permutation in all seven policies. Never expose the target,
the source, operation names or known witnesses to the learner.

| Row | Required witness | Loss returned after a proposal |
|---|---|---|
| Reset | A binary input word sends every starting state to one state | Number of distinct final states minus one |
| Fractions | Four increasing unit denominators sum to a target rational | Gap in units of the common denominator |
| Queens | One queen per column and row, no attack or forbidden square | Attacking pairs plus forbidden placements |
| Difference | A set of residues realizes every nonzero directed difference | Missing residues |
| Norm | Positive integers x,y with x²−D y² equal to a specified integer | Absolute error |
| Dice | A sorted die meets two strict win quotas and a face sum | Win deficits plus absolute sum error |
| Change | Give exact change with fewer coins than descending greedy | Payment error plus excess above the allowed coin count |
| Matrix | An integer two by two matrix has a given characteristic polynomial | Sum of absolute coefficient errors |
| Coloring | A proper coloring with three colors | Edges with equal colors |
| Separator | An integer affine form separates two labeled point sets strictly | Violated point conditions |
| Diagram | A partition of a specified size equals its transpose | Area of the symmetric difference |
| Prefix | Binary prefix lengths have minimum weighted cost | Kraft excess in common units plus absolute cost gap |

Only zero loss stops a trial. Check each such witness against the
external task in Rust. Replay the full trace independently. Compare
every zero set with the checker on the full pool as a separate audit.
Keep failed searches at the original charge. An agreement on the
finite pool gives no result outside it. A successful witness proves
existence only. Never count an empty success set as a disproof.

Primary score is total charged attempts using the development budget.
Also give success counts, wins, ties and losses by row against Shuffled,
and all fixed policy totals. Compare Edit against Hamming to test the
extra tie rule. Do not select a new policy after opening the test.
Repeat the decision comparison with equal weight per dependency group
after auditing shared proofs. Count all cases in their original rows
even if groups merge. The learner uses a shared finite search interface.
Report transfer of search order only. Give no separate formula or
priority credit. Report generation and search CPU separately. The
batched CPU time cannot rank individual policies.

Check shared sources, proof methods, generating operations and repeated
inputs. In particular, examine Queens and Coloring for common conflict
checks and Norm and Matrix for common quadratic equations. Report
sensitivity to merging these pairs. Report reused candidate pools.
The 12 rows are proposed test groups. The audit determines which
ones can be kept separate.
