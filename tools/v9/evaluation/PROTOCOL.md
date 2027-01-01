# Transfer diagnostic 1

Freeze transfer.json before changing the pilot ranker. Its SHA-256 is in
transfer.sha256. Regenerate with freeze.py. Two test cases per group
use a common pair of exponents and an integration stride. The ten groups
have total exponent 5 or 6. Pilot examples have totals at most 4.
The formulas remain related to the same two logarithm laws. This is
structural extrapolation within a known construction. It is not evidence
of independent discovery of ten theorem families.

Each policy gets the same pilot seed. For six development batches it
can train on its own previous results. Freeze the policy before opening
the test batch. Never train on test results. Measure proof replays at
24 attempts per input, full search coverage, and CPU including replay.
A shape attempt need not cost the same as another. Report these budgets
separately. Use Landlock to deny the discovery executable access to
fixtures and sources. Run a separate verifier for each arm.

For the first transfer run use fixed, mixed, structure and hybrid in
that order. For the equal CPU comparison allow 2 CPU seconds per policy
across the six development batches. Credit only complete batches whose
replay finished before the cumulative cutoff. Exclude shared seed preparation
and common input generation. Include history replay, child process overhead,
search and final verification. Also run each arm to completion to report
uncensored performance. Report transfer separately at both attempt budgets.
