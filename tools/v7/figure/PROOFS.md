# Direct checks for the two Table 1 limits

These are analytic arguments for the reader. The search score stays
`numeric`. The offline verifier has its own trusted analysis boundary.
The arguments use ordinary integration by parts, the exponential derivative,
the elementary arcsine integral and continuity of inversion at a nonzero limit.

Write the continued fraction as A(0) + B(1)/(A(1) + ...). Use P[-1]=1,
Q[-1]=0, P[0]=A(0), Q[0]=1. For n≥1 both sequences satisfy
U[n]=A(n)U[n−1]+B(n)U[n−2]. The inverse convergent is Q[n]/P[n].

## π

Take A(n)=2n+1 and B(n)=n². Put r=√2−1 and D(t)=1−2t−t².
Let m[n] be the integral of t^n/√D from zero to r. The simple root at r
gives an integrable singularity. Substitution u=(t+1)/√2 gives m[0]=π/4.
Integrate the derivative of t^n√D up to r by a left limit. The upper
endpoint contributes zero. At n=0 this gives m[0]+m[1]=1. For n≥1,

    n m[n−1] = (2n+1)m[n] + (n+1)m[n+1].

Consequently P[n]m[0]−Q[n]=(-1)^(n+1)(n+1)! m[n+1].
The formula starts at n=−1,0 and follows by substitution in the recurrence.
Positivity gives P[n]≥(n+1)! by induction. Thus the inverse error is at
most r^(n+1)m[0]. Each Q[n] is positive. Inversion gives the limit 4/π.

## e

Take A(n)=n+3 and B(n)=−n. Let m[n] be the integral of
t^n(1−t)exp(−t) from zero to one. Integration of the derivative of
t exp(−t) gives m[0]=1/e. Integrate the derivative of
t^n(1−t)^2 exp(−t). The endpoint term is −1 for n=0 and zero for n≥1.
This gives 3m[0]−m[1]=1 and

    n m[n−1] = (n+3)m[n] − m[n+1].

Hence P[n]m[0]−Q[n]=m[n+1] by the same two initial conditions and induction.
Since P[0]>P[−1]>0, the recurrence gives P[n]≥3P[n−1] for n≥1.
The same bound applies to Q starting from Q[0]>Q[−1]=0.
The inverse error is at most m[0]/P[n]. Inversion gives e. Removing
the initial 3 leaves −1/(4−2/(5−...)), which is the shifted map at (4,−1).
