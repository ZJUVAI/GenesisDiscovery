# Fresh test of a learned witness order

Use the study 217 formal series pilot. Its winner is Edit. Keep all
seven policies, the same selection rule, 96 requests and failure
charge 97. Score by total charges and solved tasks. Compare Edit
against Shuffled, Hamming and all other fixed rules. Also replace
each positive score by one. This tests whether information in a
failure helps. No fitting on the new data is allowed.

Use five independent draws for each construction. Keep all cases.
Generate a separate random stream for each case and for its shuffle.
All seven methods see the same anonymous pool. Only the score of a
queried vector goes back to the isolated Rust learner. Check every
candidate with a separate Rust reader. A zero score must agree with
the reader on the entire pool. Check the complete trace, including
tie breaks and stopping times. Record exact duplicate tasks. Use a
fresh seed only after the sources and protocol are locked.

| Construction | Proof obligation | Feedback |
|---|---|---|
| Stable | No mutually preferred pair in a matching | Blocking pairs |
| Cut | Separate two terminals within a cost limit | Excess crossing capacity |
| Ball | Cover integer points by a disk of given squared radius | Worst squared excess |
| Action | Compose permutations to give a specified action | Inversions relative to the target |
| Bracket | Realize a legal nesting for given bracket types | Unmatched symbols after cancellation |
| Schedule | Meet a deadline on unrelated machines | Maximum overrun |
| Moments | Represent three finite moments on four nodes | First failed degree, scored in reverse |
| Volume | Select a tetrahedron with given unsigned volume | Gap in six times the volume |
| Subsequence | Contain all required words in order | Total unmatched suffix length |
| Factor | Divide a monic quartic by a monic quadratic | Maximum absolute remainder coefficient |
| Antichain | Select mutually incomparable points | Longest chain length minus one |
| Domino | Cover a board by dominoes | Number of uncovered white squares |

A generated bound can use exhaustive evaluation or a planted feasible
example. Success proves feasibility only. The goal and bound remain
outside the learner. The frozen sources specify all distributions.
Generation and full-pool verification are common costs. Report them
separately. Request charges do not measure CPU speed.

Report the twelve sources separately. Also group Ball and Schedule
by worst violation, and Bracket and Subsequence by string matching.
As a stress test combine all numerical residuals (Cut, Ball, Schedule,
Volume and Factor), all local order tests (Stable and Antichain) and
both string tests. Share weight equally within each merged group.
A result here concerns ordering of witnesses only. Discovery of new
laws and transfer of proof methods require separate evidence.
