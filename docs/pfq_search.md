# Hypergeometric matrix paths

A generalized hypergeometric function 3F2 has three numerator parameters and
two denominator parameters. The `pfq3` generator uses five compatible matrix
shifts in these parameters. The matrix construction comes from RamanujanTools.
The task audit records the source commit and each exact coefficient reduction.

Each start value is an exact rational number. Each direction has five integer
entries. Positive and negative entries select forward and reverse shifts.
The generator rejects paths with a positive integer pole, a singular transfer
matrix, or a zero off-diagonal coefficient at a positive integer step.
These rejected paths remain in the task audit.

The generator derives a scalar recurrence from right matrix products.
It then constructs independent polynomial continued fractions (PCFs) from that
recurrence. A recurrence does not by itself certify a map between its matrix
path value and the independent PCF value. Such a certificate is not supplied.
Each PCF relation must pass the standard numerical checks at 200 and 400 digits.

Known field membership records the origin. It does not exclude a formula from
novelty review under the user decision of 2026-11-03. A source match or a field
identity does not grant a relation evidence level.

Run a configuration with `OMP_NUM_THREADS=1 uv run genesis run CONFIG`.
The parent saves the audit. Workers do not write to the database.
