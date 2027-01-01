# When every weight is necessary

## Study 242. Recover the factors from equality points

Use t in [0,1]. For i from 1 to m, require the weight
wᵢ = u + iv + i²z to be nonnegative. Use m from 4 through 7
and d from m+1 through m+4. Form the polynomial

    F(t) = sum over i of i wᵢ times the product of (dt − j)² over j ≠ i.

At t = i/d all terms except the one with wᵢ vanish. Drop the
assumption wᵢ ≥ 0 and choose u = i² − 1, v = −2i, z = 1.
Then wⱼ = (j − i)² − 1. Only the missing weight is negative.
Thus every assumption is necessary even though the weights use
just three variables. No fixed choice of three from the list suffices.

**Reverse search.** Read the expanded coefficients of u,v,z as a
vector of polynomials P. Write each weight as a vector w. For an
index k where wₖ is nonzero, compute the common divisor of the
polynomials wₖPⱼ − wⱼPₖ. These vanish where P is parallel to w.
Repeated factors suggest a point where both the value and derivative
are parallel. The [search](../../../../crates/prover/src/exact/sections/contact.rs)
extracts a square from this divisor. For each weight multiply the
squares found for all other weights. Fit the remaining constant by
taking remainders modulo the selected square. The proof checks the
whole polynomial and all signs. A misleading common divisor can
make the search fail. It cannot certify a false identity.

The basis search solved zero of 16. The new search proved all 16.
Removing each weight in turn gave 88 verified counterexamples.
All 88 corresponding damaged proofs failed. This is one construction.
Run `cargo test --workspace --lib more_weights_than_dimensions -- --nocapture`.

The underlying interpolation products are related to the
[Lagrange basis](https://dlmf.nist.gov/3.3). The use of squared
basis functions and linear factors also occurs in Hermite interpolation.
Priority for the combined recovery method is open.

## Study 243. Include the slope at each contact

Take distinct interior nodes rᵢ and weights wᵢ on different extreme
rays. Here this means no weight can be written as a nonnegative
combination of the others. At each rᵢ assume the target coefficient
vector is a positive multiple of wᵢ. Look for a representation
as a sum of weights times polynomials pᵢ nonnegative on [0,1].
Only wᵢ can contribute at rᵢ. For the concrete weights (1,i,i²),
the linear functional (i²,−2i,1) gives (j−i)² on weight j and
forces each other coefficient to vanish. In general the stated
conclusion needs a pointed cone, meaning no line lies in it.

At an interior zero a nonnegative polynomial has zero derivative.
Consequently pᵢ contains the product Qᵢ of (t−rⱼ)² for all j ≠ i.
At degree up to 2m−1 the remaining factor hᵢ is at most linear.
The target value and derivative at rᵢ determine hᵢ uniquely, since
Qᵢ(rᵢ) is nonzero. This is [Hermite interpolation](https://math.berkeley.edu/~mgu/MA128AFall2017/MA128ALectureWeek9.pdf).
The search now divides modulo the squared factor. It can recover
both coefficients without an explicit root. Direct replay still
checks the whole identity.

For four weights from study 242, put s = (−1,3,−3,1), Dᵢ = dt−i
and use the target

    sum over i of wᵢ (cᵢ + sᵢ Dᵢ) times the product of Dⱼ² over j ≠ i.

The weighted sum of the sᵢ vanishes. Thus the degree in t is at most
six, although the summands can have degree seven. Let d run from
5 through 12. Set every cᵢ to 1,000 except the second. For c₂ = 12
all eight tests passed. The slopes require degree seven in any such
nonnegative representation. For c₂ = 1 all eight failed. The second
linear factor is negative at zero. By uniqueness no degree through
seven can work for these cases. This is a limit on that proof form.
It leaves the truth of the inequalities open at this step.

## Study 244. Repair the signs by a dependency

Allow degree 2m. The factor after removing Qᵢ can now be quadratic.
Its value and derivative at rᵢ are already fixed. The only freedom
is to add kᵢ(t−rᵢ)². The new terms all have the same product of
squares, so their sum vanishes exactly when the weighted sum of the
kᵢ is zero. For a one-dimensional space of dependencies, write
kᵢ = λsᵢ for a fixed dependence s.

Write the old factor as c + bz with z = t−rᵢ and c > 0. The
required lower bound on kᵢ is the maximum of −c/z² − b/z over the
shifted interval with zero omitted. This function tends to negative
infinity at zero. Its only possible interior maximum is at −2c/b
when b is nonzero. Evaluate both endpoints and any such critical
point. Each index now gives a lower or upper bound on λ, or a
constant check when sᵢ = 0. Intersect the bounds. This condition
is necessary and sufficient in the stated class. For this argument
the original linear factors must already give the polynomial identity.

The [search](../../../../crates/prover/src/exact/sections/contact.rs)
uses exact rationals. The L0 verifier checks the signs of the final
factors and their combined identity. For the second group in study
243 the correction in the Dᵢ coordinates can use λ = 3/4.
Then the problematic factor is (1 + 3D₂/2)². The other constants
of 1,000 are large enough for d through 12. All eight previous
failures now passed. The other eight still passed. Degree eight is
necessary and sufficient in this representation for the repaired
cases. The lower bound has a written proof. The search does not
cover general polynomial dependencies at higher degrees.

Run `cargo test --workspace --lib exact::sections::contact -- --nocapture`.
