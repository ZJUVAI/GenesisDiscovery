# CMF constraint search

A conservative matrix field (CMF) is a set of compatible matrix shifts.
The constants domain can search conjugate polynomial pairs that define a CMF.

Use a CMF configuration in configs/ and run it with `uv run genesis run CONFIG`.
Set `OMP_NUM_THREADS=1`. Workers return data. The parent writes all records.

## Modes

- `mode: sample` samples distinct combinations of the exact nullspace basis.
- `mode: constraints` covers a complete finite box with exact constraint pruning.

`degree` is the maximum total polynomial degree. `coeff_range` bounds integer
nullspace coordinates. It does not bound the polynomial coefficients directly.
The integer nullspace basis spans the rational solution space. The search does
not claim to cover all integer polynomial pairs with bounded coefficients.

In constraint mode, `prefix_length` partitions the box into saved task blocks.
Each prefix follows the variable order saved in the constraint system. Exact
integer residual bounds reject impossible subtrees. Each accepted leaf must
pass exact conjugacy replay. A block is complete only when its covered assignment
count equals its assigned box size. Covered counts include rejected subtrees.

## Field filters

Constraint mode requires a mixed monomial in at least one polynomial. With
`exact_degree: true`, lower-degree pairs are retained in the audit and excluded
from PCF generation. Homogeneous pairs and bounded integer translates of such
pairs are excluded from research PCFs. Common scaling and bounded shifts remove
some duplicate fields. This is not a full CMF equivalence test.

The cubic matcher derives rational center shifts from degree-two coefficients.
It then checks every coefficient against the centered cubic family. Source
metadata and the parameter are retained. With `exclude_listed_fields: true`, a
rational transformation to a listed cubic member excludes that field from the
research PCF step. Controls are exempt from this filter.

Field identities do not establish continued-fraction limit values. They do not
change relation evidence levels.

## Fractions and checks

The generator constructs PCFs from rows and a diagonal recurrence. It records
their source fields, shifts and screening outcomes. The diagonal recurrence
does not have a certified map from its independent initial values to the matrix
path value. Each resulting PCF target relation uses the current numeric rule.

The parent saves a JSON audit artifact for each completed CMF task. Audits retain
fields, exact constraints, exclusions, PCFs without identified limits and filter
outcomes. Normal-form keys supply heuristic deduplication. They do not certify
formula equivalence. Candidates must pass the existing 200/400-digit checks.
