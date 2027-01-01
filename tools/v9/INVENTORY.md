# What the proof records count

## Study 215. Audit accepted inputs

The [catalog replay](replay.py) checks each source binding first. It
then groups exact copies of the proof method, normalized statement
and witness. The [bundle](proofs.json) has 174 entries for 154 proved
rows. It has 173 distinct proof records under this test. Two rows
can have different source expressions and the same normalized proof.
Other mathematical equivalences can remain after this check.

### Why rows 33 and 57 share one proof

In the [original catalog](../v7/auto_series/CATALOG.md) both sums
start at n = 1 and use z = −1/3. Write H_n for 1 + 1/2 + … + 1/n.
After normalization to the same right side, their weights are

    33    4 H_n − 8 H_(2n)
    57    3/n   − 8 H_(2n).

Their difference is 4 H_n − 3/n. Summing with weight z^n gives zero.
Indeed the series for H_n is the series for 1/n divided by 1−z.
At z = −1/3 this makes 4/(1−z) = 3. Absolute convergence permits
the exchange of sums. The [binding check](../../crates/verify/examples/v8_replay/source.rs)
splits the even and odd terms of H_(2n). Both rows reduce to the
same first term 2 and ratio −(2m+1)/(3(2m+3)) for m starting at zero.
Both retain their original row numbers and evidence levels.

### Scope of the inventory

The [runner](inventory.py) selects public replay scripts. It asks
the [batch checker](../../crates/verify/examples/v8_replay.rs) for a
record after the entire batch passes. A failed batch produces no
record. A missing witness contributes no input. Temporary files
contain the accepted goals. The runner sorts object keys and removes
exact copies within each combination of mode, goal type, proof type
and catalog binding. It saves a digest over the sorted set of input
digests. Repeated tests can change runtime without changing this set.

The [inventory](inventory.json) lists only these Rust batch calls.
It excludes direct calls inside other executables and the separate
checker for the ten finite operations. One mode can cover several
algorithms. Several modes can also use a single proof. Counts include
controls, classifications, exclusions and different parameter values.
They measure software coverage. They do not measure distinct formulas,
proof templates or independent test groups.

Thirty public readers exercised 63 modes in 70 combinations of mode,
types and source binding. They gave 4,649 distinct inputs when summed
within those combinations. That number includes 1,423 trace decisions,
693 checks of recurrence order and 495 exclusions by grouping.
The 155 checks of catalog term ratios do not establish any series sum.

Build the release binaries and examples as in the [feedback audit](FEEDBACK.md).
Run `python3 -I tools/v9/inventory.py` to compare all 30 readers with
the saved record. Use `--update` only to replace the inventory after
reviewing changes. Run `python3 tools/v9/test_inventory.py` to check
partial, empty and failed batches. The extra inventory output is off
by default.

## Study 216. Group the checks by proof step

This review groups modes when they change bounds, root degree, variables
or other inputs to the same main proof. It separates operations when
the verifier needs a different mathematical argument. A proof can
use another proof. For example, a series product needs a parent sum.
The table groups such cases by the last substantial step. Each row
lists the first mode to use for a repeat check. The other modes on the
row earn no extra credit. A repeat requires at least two different
input records in one interface. This is a screening test. Inputs can
still be equivalent or specializations of the same family.

| Main proof step | Modes in the inventory | Working group |
|---|---|---|
| Integrate a moment with an explicit primitive | search | series |
| Identify a squared integral by its coefficient ratio | square | series |
| Move a sum to a verified parent with a boundary correction | transport | series |
| Multiply two series by convolution | product | series |
| Combine logarithms by rational identities | reuse | series |
| Reduce binomial prefixes to elementary integrals | binomial | series |
| Integrate a binomial series after substitution | binomial_log central | series |
| Remove an exceptional term by partial fractions | integer_shift | series |
| Differentiate a shifted integral and fix the constant | odd | series |
| Recover powers by a coefficient recurrence | sample_power | series |
| Evaluate an angle by a recurrence in its exponent | ladder | series |
| Reduce harmonic sums using periodic or special function identities | harmonic dilog | series |
| Count words in an integral split | harmonic_path | series |
| Derive a differential equation for harmonic products | harmonic_ode harmonic_angle harmonic_law harmonic_square | series |
| Sum a two-index difference with boundary values | wz shifted_wz diagonal half_origin inverse_pi dougall pair_transfer pair_specialize pair_combine harmonic_generator harmonic_order remainder_change | series |
| Bound a shifted remainder by positive differences | tail_uniform tail_prefix | series |
| Verify a modular transformation and its root | modular_series cubic_modular quadratic_modular quartic_modular trace_polynomial cubic_transfer anchored_simple anchored_quadratic anchored_cubic anchored_quartic | series |
| Factor a rational ratio into a shifted product | series_product catalog_ratio | series |
| Enclose a sum by a geometric tail | catalog_tail catalog_match | series |
| Exclude grouping by orders and rates | grouping | series |
| Compare powers in a quadratic field by traces | trace_decide | series |
| Eliminate hidden state by signed minors | sample_state sample_family sample_exclusion weighted_shortest | state |
| Locate every exceptional parameter by common divisors and root counts | order_profile | state |
| Verify a global bound with attainment or approximation | sample_optimum | optimum |
| Recover a polynomial from relative values and an anchor | relative twin | probes |
| Certify a grid by spanning and independent rows | simplex relative_grid probe_partition probe_dual | probes |
| Prove a series equation by periodic coefficients | log_series log_counts | probes |

These broad groups follow known dependencies. The catalog component
links the series work. State proofs share transition products. The
optimum checks share a global bound and a witness. The counting work
comes from the probe proofs. A sample selection experiment can connect
several of these groups through a common learning step. None of the
public inputs is an unopened evaluation group.

The [earlier finite operations](evaluation/methods/PROTOCOL.md) have
separate proof steps, including a path bound, normal ordering of
operators and counting by rotation. Their frozen experiment measures
one interpolation strategy. Keep those proofs separate from this
inventory until the learning step and dependencies have been audited
for the specific transfer claim.

Run `python3 -I tools/v9/review_methods.py` after replay. It checks
that all 63 modes occur once and every lead mode has repeated inputs.
It finds 27 candidate steps in four broad groups. This count depends
on the mathematical review. The script cannot prove the steps are
distinct. For example, the harmonic checker can also call two-index
cancellation. The review cannot certify 30 separate reusable templates.
