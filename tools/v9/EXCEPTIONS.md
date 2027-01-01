# When does the order of a recurrence drop?

## Public protocol

Use the 56 chains from [the minimum order test](WEIGHTED.md), the 360
mixed systems and the 270 shuffled systems. These are related public
tests. Keep their results separate. Fit the order as a function of
the real parameter x. Time n still varies. Require a recurrence for
each reported exception, a proof that its order is minimal and a check
that the list of real exceptions is complete. Record any failures.

Compare with using only the initial time n = 0. This control can miss
independence at a later time. Also compare with checking only one
choice of columns when the generic order is less than the dimension.
Include examples with a rational noninteger root, a pair of irrational
roots, a repeated root and a polynomial with no real root. Test a
case where two different column choices are needed.

Keep the discovery process isolated. Pass only the transition matrices.
Use exact rational arithmetic and independent Rust replay. Report
search and replay times separately. These tests give no priority
claim and no credit for independent test groups.

## Studies 145 and 146

The order is the number of steps in the shortest linear recurrence
for the first entry. It must work for every starting state. We treat
the starting time n as a variable. A leading coefficient may be zero
at an individual time. The recurrence need not determine the next
value at that time.

Let R_j be the row that gives the output after j steps. For the
first k rows, form each determinant of k selected columns. Such a
determinant is a minor. Write each minor as a polynomial in n.
Let G_k be the monic greatest common divisor of all its coefficients
in x, across all column choices. Use zero if all minors are zero.
The rows are independent at fixed x exactly when G_k(x) is nonzero.
Expansion along the last row gives G_k dividing G_(k+1). A dependence
continues at later steps by shifting n and applying the next transition.
The last nonzero layer therefore gives the generic order r. The real
roots of G_r are the complete list of exceptions. At each root, the
last surviving layer gives the reduced order.

Discovery expands the minors symbolically. Replay starts from each
basis vector. It rebuilds minors at 1 + k(k−1)/2 different times.
This suffices because row j has time degree at most j. A Sturm sequence
counts distinct real roots in rational intervals. Replay checks the
total count and disjoint intervals. It checks the leading minor and
all residuals at each root by polynomial common divisors. This includes
irrational and repeated roots. The current limit is five state entries.

For example, let the next values of y, u and v be u + xv, 2v and u.
Then y three steps ahead equals twice y one step ahead. For x² = 2,
y two steps ahead equals x times y one step ahead. Both signs of
the square root give a shorter law. Replay rules out order one.

| Public set | Systems | With a drop | Distinct roots summed per system | Search CPU s | Replay CPU s |
|---|---:|---:|---:|---:|---:|
| Controls | 7 | 4 | 6 | 0.0183 | 0.0062 |
| Chains | 56 | 40 | 40 | 0.2194 | 0.4867 |
| Mixed | 360 | 59 | 59 | 0.3042 | 0.3031 |
| Shuffled | 270 | 117 | 123 | 1.3768 | 1.3250 |

Each time is from one run. The suites overlap. The reduced orders
in the shuffled set were 1, 2, 3 and 4 in 54, 41, 23 and 5 cases.
The mixed set had 54 of order one and five of order two.

At n = 0 alone, all maximal minors vanished for every x in 40 chains,
54 mixed systems and 108 shuffled systems. At x = 0 alone the same
time check gave 0, 108 and 198 false alarms, respectively. We used
integer elimination and the degree bound above for the first count.

The first version gave x times (y₂ − y₁) = 0 in the sixth control.
This identity loses all information at zero. Another column keeps
the same rank there. We now remove common parameter factors. Replay
requires a unit common divisor. Outside the exceptional set, independence
forces all coefficients to vanish if the leading one vanishes. The
unit divisor rules this out. Seven altered witnesses failed replay,
including the original identity with the extra factor x.

Run from the repository root after building the two release binaries.

```sh
python -I tools/v9/replay_profiles.py
python tools/v9/test_profiles.py
python tools/v9/profile_controls.py
python tools/v9/sample_profiles.py
```

The last command replaces the saved profiles and timing file.

## Transfer protocol

Compare fresh discovery with recursive reuse on the same shuffled
inputs. Include the cost of checking parent proofs before reuse. Check
every output independently against the original system. Require equal
layers, isolated roots and orders. Report failures and median CPU over
six paired runs in alternating order. Test a shared root of two weights.

## Why transfer works

Add one output y to a system with output u. Set

    y(n+1) = a(n,x) y(n) + b(n,x) u(n).

Let B(x) be the monic common divisor of the time coefficients of b.
Assume b is a nonzero polynomial. Then

    G_child(1) = 1
    G_child(k+1) = B(x)^k G_parent(k).

To see this, subtract a(n+j,x) times row j from row j+1, starting
with the last row. Expand along the first row. Each remaining parent
row j has a factor b(n+j,x). Translation in n preserves its common
parameter factors. After removing them, the remaining factors have
nonzero product as polynomials in time at every complex x. This proves
the formula including multiplicities. A hidden column permutation can
change the sign of a minor. We restore that sign in the proof.

Thus the new order is one if the link vanishes for all times.
Otherwise the old order increases by one. The first rule takes
precedence at shared roots. A Rust test checks this with links nx
and x. The highest layer is x cubed. There is one drop at zero.

The engine finds each link in the matrix and checks each smaller
profile before use. It derives the law by substituting the equation
above and clearing all weights. Independent replay still starts with
the original matrix. The algebra above explains the rule. The checker
certifies each resulting system separately.

## Study 147 results

All 270 profiles matched across the six pairs. The 123 exceptions
had the same intervals, orders and layer polynomials. Median CPU
seconds from [the paired runs](profile_transfer_cost.json) follow.

| Method | Search | Independent replay | Total |
|---|---:|---:|---:|
| Fresh | 1.380 | 1.333 | 2.607 |
| Reuse | 0.762 | 1.248 | 1.998 |

Each column uses its own median. Run `python tools/v9/transfer_profiles.py`
to repeat the timing. Use the independent replay command above to check
the saved results.

## Reverse test protocol

Use the seven control profiles as checked parents. Ask for two more
steps with specified rational drops at order one and two. Test separate
roots, shared roots, an absent root, a collision with the parent, and
a root close to another. Compare with fresh elimination. Check every
constructed matrix against the request before accepting the proof.
A bad parent, invalid denominator or excessive size must fail.

## Study 148 results

The engine took a checked parent and a list of optional rational
roots. For a root p/q it set the weight to (n+1)(qx−p). At a level
without a requested root it used n+1. It built the system from the
inside out. The first link that vanishes determines the order.
Every surviving parent exception gains two steps in this test.

All 42 requests passed independent replay. There were 81 drops across
39 outputs. Of these, 28 had order one, 21 had order two, 10 had order
three and 22 had order four. Direct elimination agreed on every layer,
interval and order. All seven parents passed with roots 1/2048 and
1/2049. Three invalid requests failed as required. These are tests of
one rule. The design is limited to one rational root per added level
and at most five total entries. A parent may supply irrational roots.

Run `python -I tools/v9/replay_design.py` to check saved outputs against
the original requests. Run `python tools/v9/sample_design.py` for fresh
construction, negative tests and a comparison with direct elimination.
