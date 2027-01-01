# How many observations determine the next terms?

Fix a real parameter x. Put a(n)=1+2n+(n−1)x. Two sequences follow
these equations for n>=0.

```text
u(n+1) = a(n) u(n) − (n+1) u(n−1)
v(n+1) = a(n) v(n) − (n+1) v(n−1) + (n−1) u(n)
```

The four initial values u(−1), u(0), v(−1) and v(0) are arbitrary.
Only v(0), v(1), ... are visible. The observer knows x.

**Exactly five consecutive observations starting at zero determine all
later observations.** This holds for every fixed real x.

## Why four are insufficient

One trajectory is zero. A second starts with u(−1)=3x−1, u(0)=−3,
v(−1)=3 and v(0)=0. Substituting these values gives the following table.

| n | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| u(n) | −3 | −2 | 0 | 6 | 6a(3) |
| v(n) | 0 | 0 | 0 | 0 | 12 |

The four initial observations agree. The fifth distinguishes the trajectories.

## Why five suffice

Let X(n) be the column (v(n),v(n−1),u(n),u(n−1)). Let M(n) be the
transition matrix in the two equations. Write R(0)=(1,0,0,0) and
R(j)=(1,0,0,0) M(n+j−1) ... M(n) for j>=1. Then v(n+j)=R(j) X(n).
The determinant of the four rows R(0) through R(3) is n(n+1)³(n+2). It is nonzero for
n>=1. The first four observations beginning at n=1 therefore give
X(1). The two equations give all later terms.

The machine proof takes a second route. It eliminates the state variables
and checks a polynomial recurrence of order four with leading coefficient
n(n+1). Starting at n=1 each step is valid. Its independent verifier
checks both the upper bound and the counterexample for every parameter.
The [study record](../../docs/HISTORY.md#study-23-a-failed-prediction-gives-a-counterexample)
explains how the engine found the initial values. Priority has not been reviewed.

## Other systems in the experiment

All rows refer to arbitrary initial state columns. The minimum is the
number of consecutive first-coordinate observations from index zero
that determine all subsequent observations for the specified x.

| State | Usual minimum | Exception |
|---|---:|---|
| H | 1 | None |
| Running sum of H | 2 | None |
| Parameter derivative of H | 2 | None |
| H with Fibonacci transition | 2 | 3 at x=0 |
| Running sum of that product | 3 | 4 at x=0 |
| M | 2 | None |
| Running sum of M | 3 | None |
| Parameter derivative of M | 5 | None |
| M with Fibonacci transition | 4 | 5 at x=−6 |
| Running sum of that product | 5 | 6 at x=−6 |

H has first row (x,−n). M has first row (a(n),−n−1).
Both have second row (1,0). A running sum adds a first coordinate
S(n+1)=S(n)+X_0(n). For a matrix B, the derivative construction has
block rows (B,dB/dx) and (0,B). The example above uses this construction
on M. A product uses the tensor product of B with the constant matrix
with rows (1,1) and (1,0). The result applies to arbitrary tensor state
columns, including products of two initial vectors.

## How to check minimality for every parameter

Each observation is a row acting on the initial column. Stack the
first k rows in O. Write T for the transition from zero to k. The
[certificate](profiles.json) identifies a nonzero minor of order p
in O. It gives the leading constant and all the roots of this minor.
The [verifier](../../crates/verify/src/observations.rs) checks three facts.

1. The minor equals the reported product of linear factors.
2. The first k−1 rows have rank less than p.
3. Appending T to O gives rank at most p.

Each entry has degree at most k in x. For a state of dimension r,
every minor has degree at most kr. Checking kr+1 distinct parameters
proves polynomial equality for the pivot and vanishing for larger minors.
Outside the listed roots, O has rank p. Thus the last observation adds
information. The row space already contains all rows of T, so the
observations determine the state at k and every later observation.
At each listed root the verifier repeats the two rank comparisons
directly with the reported exceptional count.

These are sufficient conditions. A hidden state that never affects
future outputs can make the search inconclusive. The search currently
factors pivots only when all their roots are integers in [−64,64].
A missing proof remains unknown. The ten examples share two base
transitions. No claim of mathematical priority follows.
