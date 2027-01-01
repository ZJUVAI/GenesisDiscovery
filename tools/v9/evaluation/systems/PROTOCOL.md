# Recurrence transfer

Freeze the task generator and both input files before development.
The input is an integer affine matrix M(n). A state column satisfies
X(n+1)=M(n)X(n). Find a nonzero polynomial recurrence for the first
component that holds for all n>=0 and arbitrary initial columns.
Require the leading shift coefficient to be a nonzero polynomial.
A zero at a particular index can prevent forward evaluation there.
The claim is an identity. It does not authorize division at that index.

Use dimension r and degree l of det M(n) to split whole groups.
An invertible rational change of state multiplies this determinant by
a ratio of shifted determinants of equal degree. Integer index shifts
also preserve degree. Each group has three matrices. The eight training
groups have l=0 or l=r. The ten transfer groups have 0<l<r. These
groups test separate state systems within one mathematical task.
Do not count the matrices as distinct theorem families or formulas.

Pass only the matrix to the isolated search. Use direct interpolation
at a safe degree bound as the fixed arm. Compare with a static degree
bound from matrix sparsity and a policy using degrees from replayed
development proofs. Also measure the full cost with no cutoff.
Freeze the policies before opening the transfer data. Use five paired
passes in rotating order. Each arm has 100 ms of child CPU per case.
Include process launch, prior validation, search and independent replay.
Credit an answer only when the entire replay completes within budget.
Report median CPU per case, within-budget coverage, all failures and
the number of groups with a gain. Exclude setup of the shared training
data. Give the fixed arms the same test inputs. Do not learn from
transfer outcomes. Keep the training and test outputs separate.

## Policy freeze after development

The first development run used 24 training matrices for both learning
and diagnostics. All policies passed all cases. Fixed search used 228
interpolation points. Static and reuse each used 126. Do not count
these training results as transfer. Select one full-order parent per
dimension by the greatest degree of the first coefficient. Break ties
by frozen development order. Replay it on each use. Clip its coefficient
degree drops to the number of nonconstant columns. If replay fails,
retry with the static bound. The static bound subtracts one for each
constant column and uses degree zero for constant matrices.

Report the sum of the 30 median child CPU times. Count within-budget
successes over the 150 repeats per arm. The sample count gives the
number of matrix observation points per pass. The gain count uses the
sum of the three case medians in each group. A degree reduction alone
does not establish a causal gain from memory. Compare with the direct
bound obtained by summing min(j, active columns) for j from 1 to r.
