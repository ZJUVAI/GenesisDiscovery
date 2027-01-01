# Feedback audit

Count one round when an earlier result or a specific failure changes
the next method and a check can reproduce the outcome. A negative
result can qualify. Give no extra credit for more inputs, repeated
timings, controls for the same change or checks of the same proof.
The decisions below are a manual review. The runner checks links,
unique identifiers and reproducible evidence. It cannot decide whether
a mathematical idea is independent. A round does not imply a new family.

The first column refers to the [study record](../../docs/HISTORY.md#v9-study-records).
The second gives the earlier study. Zero denotes the initial baseline.
The last column names the reader in this directory. For pilot, window,
series, boundary, modular, harmonic, tail, remainder and trace, use
`check_NAME_feedback.py`. Other readers use `replay_NAME.py`.
Use the workspace Rust toolchain and Python with SymPy on Linux.
Build the release binaries and examples. The audit runs several
searches and can take several minutes.

```sh
export PATH="$HOME/.cargo/bin:$PATH"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=8
cargo build --offline --release -p discover --bins -p verify --examples -j 8
python -I tools/v9/audit_feedback.py --workers 4
```

Readers check saved evidence. The runner also checks routing
(121), reversed input order (122), variable observation rows (141)
and a collapsed identity (146). The fresh search tests use isolated
discovery. They leave the saved data intact. Times do not affect the
round count.

## Review of the first 148 studies

The review counts 129 rounds. It excludes 17 baselines, timing runs
and controls. Two decisions are open. The old bounded search from
study 3 is missing. Study 31 has a written proof for all degrees.
The code checks each matrix separately. Counts are for research
iterations. Several changes required human analysis and design.

The [original trial records](pilot_legacy.json.gz) contain the six
public development batches for each of two policies from
`results/v9/study/ablation`. The checker binds each goal to fresh inputs
and replays the saved positive witnesses. It checks the original scores
of 36 for failure feedback and 55 for mixed feedback. The current
engine gets 37 and 57. The only changes occur at input 7 for 5/12
and 5/13. The accepted shape was in the old attempt list. Its inverse
factor uses p/q = 144/25 or 169/25. Both numerators exceed the old
limit of 128. The exact search recovers them. The archived attempts
record a failure to find a proof. They do not disprove an identity.

| Study | Prior | Decision | What changed and what happened | Reader |
|---|---|---|---|---|
| 1 | 0 | omit | Baseline pilot. Checked restart and corruption separately. | pilot |
| 2 | 1 | count | Separated success and failure feedback. Replayed the original 36 failure-only and 55 mixed successes. | pilot |
| 3 | 2 | defer | The original bounded factor scan is absent from the current search. | pilot |
| 4 | 3 | count | Replaced the bounded scan by exact root recovery. Structural ranking solved all 72 public cases. | pilot |
| 5 | 4 | count | Fitted a rational difference from partial sums. Recovered proofs through parent transport. | pilot |
| 6 | 5 | count | Added arctangent primitives for the remaining angle targets. Verified exact endpoints. | pilot |
| 7 | 6 | count | Checked sign changes on integer domains. Recovered six further rows. | pilot |
| 8 | 7 | count | Added the central binomial factor to the moment search. Recovered four rows. | pilot |
| 9 | 8 | count | Compensated a nonzero initial value. Four corrected transfers passed. | pilot |
| 10 | 9 | count | Used a differential equation for the squared integral. Verified the principal endpoint. | pilot |
| 11 | 10 | count | Extended the differential operator to higher powers. Recovered seven rows. | pilot |
| 12 | 11 | count | Raised seven verified powers in reverse. Replayed 42 outputs in 24 endpoint classes. | pilot |
| 13 | 10 | count | Recovered logarithm weights from two Taylor coefficients. Five binomial proofs passed. | pilot |
| 14 | 10 | count | Allowed squared integrals as parents for boundary transfer. Recovered five rows. | pilot |
| 15 | 14 | count | Used Cauchy products of verified parents. Recovered five further rows. | pilot |
| 16 | 15 | omit | Parent removal control. Removing one left two survivors. Removing the class left zero. | pilot |
| 17 | 11 | count | Inferred a recurrence from low powers. Matched 512 independently calculated coefficients. | pilot |
| 18 | 17 | omit | Timing comparison of the same coefficient calculation. | pilot |
| 19 | 17 | count | Transferred coefficient recovery to affine systems. All 30 public state proofs passed. | window |
| 20 | 19 | count | Lifted separate eliminations to a parameter law. Proved ten systems. | window |
| 21 | 20 | count | Removed common index factors. Verified 560 predictions with 16 singular cases left. | window |
| 22 | 20 | count | Composed a first difference with each parent. Replayed all six running sums. | window |
| 23 | 21 | count | Used a failed prediction to find two trajectories agreeing for four observations. The fifth differs by 12. | window |
| 24 | 23 | count | Added lower bounds and recovered missing initial rows. Proved six minimum lengths. | window |
| 25 | 24 | count | Split the parameter domain at roots of a pivot. Proved all ten classifications. | window |
| 26 | 25 | count | Freed two more transition coefficients. Three branches give lengths four, five and six. | window |
| 27 | 26 | count | Prescribed a hidden direction. Verified four delayed recovery examples. | window |
| 28 | 27 | count | Tracked the hidden direction after the delay. Matched 432 direct rank tests. | window |
| 29 | 28 | count | Used polynomial degree to bound the delay. Replayed four sharp three-variable examples. | window |
| 30 | 29 | count | Solved the remaining linear equations for four variables. Four examples reached the bound. | window |
| 31 | 30 | defer | A written existence proof covers all degrees. Current replay checks individual matrices only. | window |
| 32 | 31 | count | Solved two projection equations together. Degrees 14–16 fit the same size limit. | window |
| 33 | 32 | count | Used parity and angle changes to address the recorded harmonic gap. Ten series passed. | harmonic |
| 34 | 33 | count | Hid weights and retained only the index changes. Generated 14 proofs within the old span. | series |
| 35 | 34 | count | Used two-index cancellation on reciprocal squares. Recovered five catalog proofs. | boundary |
| 36 | 35 | count | Changed the path of summation to extract higher coefficients. Checked 180 intervals. | series |
| 37 | 36 | count | Learned ratios for the base error bounds. Matched 357 factorial scans. | series |
| 38 | 37 | omit | Timing control for the same endpoint choices. | series |
| 39 | 37 | count | The base rule missed a higher power. Added a stopping bound and matched 2499 choices. | series |
| 40 | 35 | omit | Removed methods to measure dependence. | boundary |
| 41 | 40 | omit | Grouped common proof steps. | boundary |
| 42 | 41 | count | Integrated the shared binomial generating function. Recovered rows 96 and 114. | boundary |
| 43 | 42 | count | Solved for weights in reverse. Replayed 72 goals after rescaling. | series |
| 44 | 42 | count | Compared pole offsets with beta integrals. Six of 28 pending inputs matched. | series |
| 45 | 44 | count | Allowed removable factors and limiting angles. Proved five of the matches. | boundary |
| 46 | 44 | count | Used dilogarithm cancellation on the squared target. Proved row 133. | boundary |
| 47 | 46 | count | Derived a polynomial condition for the logarithm relation. Only scale one survived. | boundary |
| 48 | 44 | count | Subtracted one factor before lookup. Seven remaining rows matched a pair of beta integrals. | series |
| 49 | 48 | count | Reduced equal factors to one integral. Two weight choices matched 120 terms each. No endpoint proof. | series |
| 50 | 49 | count | Added a shifted factorial proof for row 140. Verified the identity and boundary. | boundary |
| 51 | 50 | count | Extended the shifted proof to higher powers. Checked 162 intervals. | boundary |
| 52 | 51 | count | Bounded each omitted coefficient. Gained 5 to 14 decimal places. | boundary |
| 53 | 50 | count | Transferred cubic fitting to a second starting function. Proved row 131. | boundary |
| 54 | 52 | count | Tested poles for a faster product. Excluded the sole candidate for row 138. | boundary |
| 55 | 54 | count | Used offsets to test arbitrary polynomial numerators. Excluded 180 shifts. | boundary |
| 56 | 4 | count | Used exact differences before fitting. Reduced 2962 attempts to 53 while retaining 41 proofs. | boundary |
| 57 | 56 | omit | Repeated the comparison on released data. | boundary |
| 58 | 57 | count | Skipped disabled expansions before the budget cutoff. Checked all 371 monomial cases. | boundary |
| 59 | 58 | count | Predicted boundary shapes from a different parent. Saved 20 of 39 general calls. | boundary |
| 60 | 59 | count | Excluded inconsistent fits by rank. Recovered the same 30 proofs. | boundary |
| 61 | 60 | count | Added binomial corrections to the transfer rule. Found predictions in three orders. | boundary |
| 62 | 61 | count | Generated higher degrees and hid their construction. Degree inference recovered 40 cases. | boundary |
| 63 | 62 | omit | Compared with fixed corrections and removed examples as controls. | boundary |
| 64 | 63 | count | Derived corrections from parent recurrences. Recovered all 40 without examples. | boundary |
| 65 | 48 | count | Used product cancellation on two unresolved inverse pi goals. Recovered rows 65 and 68. | boundary |
| 66 | 65 | count | Replaced the positive limit argument with periodicity. Replayed rows 66 and 67. | boundary |
| 67 | 66 | count | Hid two rates. A determinant recovered both proofs. | boundary |
| 68 | 67 | count | Added a cubic flux after a quadratic failed. Recovered the convergent rate for row 63. | boundary |
| 69 | 68 | count | Applied rate elimination to four products. A separate pair of minors excluded row 72 in the tested bounds. | boundary |
| 70 | 69 | count | Fitted curves after the quarter product excluded row 72. The lower curve selected trace 322. | modular |
| 71 | 70 | count | Used a global identity and derivatives to infer both weights. Recovered rows 68 and 72. | modular |
| 72 | 71 | count | Excluded positive roots in the residual factor. Recovered rows 65 and 67. | modular |
| 73 | 72 | omit | Checked all six outputs against the catalog. No change in proof method. | modular |
| 74 | 70 | count | Removed the earlier curve. An independent bound recovered three failed proofs. | modular |
| 75 | 72 | count | Kept quadratic traces after integer recovery failed. Three proofs passed. | modular |
| 76 | 75 | count | Shifted the residual polynomial to exclude extra roots. Replayed three larger cases. | modular |
| 77 | 76 | count | Extended the search for large integer roots. Recovered one more curve. | modular |
| 78 | 76 | count | Removed double factors and used a cubic basis. Both cubic cases passed. | modular |
| 79 | 78 | count | Used earlier bounds to select cubic endpoints. Both cases failed with their parents removed. | modular |
| 80 | 78 | count | Chose a root method from one fit. Recovered all 15 statements from 24 inputs. | modular |
| 81 | 80 | count | Selected a fit rule by eliminating two alternatives. Predicted all 15 outcomes on the last batch. | modular |
| 82 | 81 | omit | Timing control for the fit rule. The fixed prime test tied on coverage. | modular |
| 83 | 81 | count | Added quartic root handling for the six larger fits. Replayed all six proofs. | trace |
| 84 | 83 | omit | Cross-check of arithmetic and cost. No additional search rule. | trace |
| 85 | 83 | count | Inferred factor counts from 30 pairs. All 63 fresh comparisons agreed. | trace |
| 86 | 85 | count | Added exact coefficient checks for the predictions. Rejected 63 changed counts and nine changed curves. | trace |
| 87 | 86 | count | Reused a small proof to check the global curve identity. All six larger cases passed. | trace |
| 88 | 85 | count | Removed earlier factors and checked simple roots. Replayed nine resulting series. | trace |
| 89 | 88 | count | Used integer remainders to compare factor policies. Predictions reduced tests from 63 to 14. | trace |
| 90 | 89 | count | Recovered statements directly from curve coefficients. Replayed all 27 nonseed cases. | trace |
| 91 | 90 | count | Compared statements at the selected root across unequal degrees. Found 27 duplicates in 1596 pairs. | trace |
| 92 | 91 | omit | Reviewed overlap of catalog groups. No new solver tested. | trace |
| 93 | 52 | count | Tested half-step products to change the convergence rate. No cubic or degree-six rule passed. | remainder |
| 94 | 93 | count | Added endpoint poles. All 103 variants failed on row 138. Two control fits preserved the old sum. | remainder |
| 95 | 94 | count | Recovered rational differences between the fits. Verified two and rejected 170 changes. | remainder |
| 96 | 95 | count | Added a limit check for the second product. Recovered all 16 admissible directions. | remainder |
| 97 | 96 | count | Allowed fractional corrections after reduction. Recovered two failures of integer elimination. | remainder |
| 98 | 52 | count | Bound the omitted sum by positive differences. Balanced factors won all 162 comparisons. | tail |
| 99 | 98 | count | Chose balanced paths by a transfer argument. Exact checks agreed on 1276 paths. | tail |
| 100 | 99 | count | Replaced calibration with a uniform bound. Replayed 115 targets. Thirteen exceeded the caps. | tail |
| 101 | 100 | count | Replaced alternating corrections with direct summation. Narrower intervals in 81 comparisons. | tail |
| 102 | 101 | count | Compared adjacent widths first. Matched all 128 full scans with 1584 complete width checks. | tail |
| 103 | 101 | omit | Matched the cost objective as a control. Rechecked all 115 shared targets. | tail |
| 104 | 33 | count | Extended harmonic sums to negative arguments. Rows 146 and 151 passed replay. | harmonic |
| 105 | 104 | count | Hid the weights and recovered both rows from a denominator limit. | harmonic |
| 106 | 105 | count | Reused rules from row 133. Adding duplication recovered a second row. | harmonic |
| 107 | 106 | count | Integrated the higher weight and recovered row 50 in reverse search. | harmonic |
| 108 | 107 | count | Inferred parameter equations. Six inputs gave equations and one second-order case passed the angle test. | harmonic |
| 109 | 108 | count | Used two equations to predict 100 more shifts. All matched. | harmonic |
| 110 | 109 | count | Used derivatives to recover three target weights. Only the finite coefficient test passed at this stage. | harmonic |
| 111 | 110 | count | Restored an omitted logarithm and proved a difference of two sums. | harmonic |
| 112 | 111 | count | Added harmonic corrections to a pair and recovered both sums separately. | harmonic |
| 113 | 112 | count | Used a cubic correction with a boundary identity. Recovered row 144. | harmonic |
| 114 | 113 | count | Let limits grow where a cubic proof used every available term. Recovered four missed outputs. | orders |
| 115 | 114 | count | Inferred a generating function from two degrees. Three higher degrees matched direct fits. | orders |
| 116 | 115 | count | Shifted a second index. Recovered five old outputs and checked six further series. | orders |
| 117 | 116 | omit | Measured cost on the same outputs. | orders |
| 118 | 116 | count | Applied the shift to three pairs. Checked 27 groups with 1080 finite comparisons. | pairs |
| 119 | 118 | count | Detected repeated columns and recovered weights. A shift raised coverage from five to eight rows. | pairs |
| 120 | 119 | count | Extracted short coefficient tests that excluded the two misses. | pairs |
| 121 | 120 | count | Used exclusions to route two cases to another solver. Verified all ten goals. | pairs |
| 122 | 121 | count | Shared expansions across goals. Matched individual witnesses after reversing the order. | pairs |
| 123 | 119 | omit | Audited dependence of public groups. No fresh search rule tested. | pairs |
| 124 | 42 | count | Inferred a recurrence from three primitive pairs. Checked 228 cases beyond the original shifts. | odd |
| 125 | 124 | count | Learned a missing term from varying shifts. Verified 110 nonzero corrections. | integer |
| 126 | 125 | count | Used missing-term fits to choose a sample order. Total used 82 queries. Lines used 64. | sampling |
| 127 | 126 | count | Froze the winning order before testing sharp bounds. Lines tied Total at 48 queries. | optima |
| 128 | 127 | count | Detected a cancelled denominator. Solved six ambiguous cases. | structured |
| 129 | 128 | count | Tried proofs at each rank to stop without a special denominator rule. Matched 162 queries. | sparse |
| 130 | 129 | count | Tried only previously useful ranks. Reduced state proof attempts from 210 to 36. | guided |
| 131 | 130 | count | Added a fallback rank after withholding simple cases lost six minima. Recovered all six. | fallback |
| 132 | 131 | count | Shared the training replay to reduce its cost. Fixed ranks still cost less on 12 batches. | batches |
| 133 | 132 | count | Reused polynomial terms in place of ranks. Proved 12 of 18 systems at six samples. | support |
| 134 | 133 | count | Generated input patterns from terms. All 67 one-step extensions needed the full fit. | patterns |
| 135 | 134 | count | Replaced example checks with symbolic inclusion and exclusion proofs. Confirmed 9 maximal sets and 30 exclusions. | state_families |
| 136 | 135 | count | Substituted into the symbolic proofs. Reproduced all 2488 fitted laws. | substitution |
| 137 | 136 | omit | Cost control for the same substitution. Both methods used 25437 active products. | skip |
| 138 | 136 | count | Composed a weighted sum with a parent proof. Required no child samples. | weighted |
| 139 | 138 | count | Removed parent links and recovered hidden sources. Sharing needed 18 fits. | recovery |
| 140 | 139 | count | Used an integer basis change for two sources. It handled 270 cases and missed 90. | mixing |
| 141 | 140 | count | Changing observation rows covered all 90 misses in a separate run with 18 transition builds. | mixing |
| 142 | 141 | count | Searched shorter prefixes for dependent observations. Solved 56 cases against 16. | shortest |
| 143 | 142 | count | Added a lower bound to saved laws. The origin failed in 198 cases. | strengthen |
| 144 | 143 | omit | Cost control for determinant evaluation with the same witnesses. | strengthen |
| 145 | 143 | count | Replaced a single point by all time coefficients. Found 123 drops on shuffled systems. | profiles |
| 146 | 145 | count | Removed common parameter factors after one valid law collapsed. The old law now fails the stronger check. | profiles |
| 147 | 145 | count | Derived all exceptional roots from smaller proofs. Matched all 270 classifications. | profiles |
| 148 | 147 | count | Reversed the rule to build systems with prescribed drops. Confirmed all 42 requests. | design |

An omitted or deferred study can supply evidence for a later round.
The review uses public cases only. It gives no unseen test credit.
