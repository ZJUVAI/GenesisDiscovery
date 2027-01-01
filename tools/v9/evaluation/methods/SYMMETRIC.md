# Learn formulas from weights that can be permuted

## Study 253. Recover each degree separately

Two operations from [study 231](REUSE.md#study-231-search-for-a-denominator)
still lacked general edit rules. Both have answers unchanged by any
permutation of the weights. Both scale by the n-th power if all
weights are scaled together.

- Rotations. A word of length n has weight equal to the product of
  its letter weights. Count words up to cyclic rotation. Sum one
  weight per class.
- Signs. Give each weight an independent fair sign. Raise their
  signed sum to an even power n and take its average.

Let Pⱼ be the sum of the j-th powers of the weights. A partition of
n is a list of positive parts adding to n, in decreasing order with
ties allowed. For each partition take the product of the corresponding
Pⱼ. For example, [2,2,1] gives P₂²P₁. Adding one new weight z replaces
each Pⱼ by Pⱼ+zʲ. This gives the change without a new fit.

The isolated [learner](../../../../crates/discover/src/bin/symmetric_fit.rs)
receives n, vectors of integer weights and exact answers. It searches
all products above by rational elimination. It gets no operation name.
At n=12 the 12 lists of one to twelve unit weights give rank 12 for
77 columns. Using all 77 partitions as weight vectors gives rank 77.
This also gave full rank at every smaller degree tested.

The [driver](symmetric.py) counts words by their least period and
averages signs by direct enumeration. The [separate checker](../../../../crates/verify/examples/symmetric_replay.rs)
never sees those samples. It enumerates the possible exponent lists
of a single monomial. A degree n monomial uses at most n variables.
Symmetry makes one representative per list sufficient for any finite
number of weights. The checker counts assignments of labelled factors
to monomial variables. For rotations, it compares with the average
number of fixed words over all shifts, using cycle lengths and
multinomial coefficients. For signs, an odd exponent cancels and an
all-even list has the ordinary multinomial coefficient.

All 11 rotation laws for n=2 through 12 and six even sign laws passed.
Removing or negating each of 63 terms produced 126 rejected proposals.
The [saved laws](symmetric.json) belong to two classical families.
These specializations receive no separate formula credit.

## Study 254. Do lower degrees determine the next law?

The [second learner](../../../../crates/discover/src/bin/symmetric_predict.rs)
tries 108 rules. The candidate space was designed after study 253.
This is a public development experiment. Let mⱼ count the parts of
size j. Define F=n!/∏(j!)^mⱼ and R=∏mⱼ!. Try coefficients

    n^a F^b R^c × ∏ wⱼ^eⱼ

where a,b,c range over −1,0,1. Use either eⱼ=mⱼ or eⱼ=1 for each
present part. Allow either all partitions or only lists of equal parts.
The degree step restricts eligible parts to multiples of that step.
The rule assumes that one unit weight gives value one at every
degree. Thus coefficients sum to one. Compute the term [n] last
and solve for wₙ. This assumption supplies information about every
degree even when the corresponding values are not requested.

| Operation | Last training degree | Fitting models | Distinct forecasts before further queries |
|---|---:|---:|---:|
| Rotations | 4 | 2 | 2 |
| Rotations | 6 | 1 | 1 |
| Signs | 4 | 10 | 10 |
| Signs | 6 | 2 | 2 |

The initial expectation that degree six would suffice failed.
For signs the two rules differ on whether to repeat wⱼ when a part
repeats. They agree through six because w₂=1. Two copies of the
part four first occur at degree eight.

## Study 255. Ask where the surviving rules disagree

For each future degree consider two, three or four unit weights.
Group candidates by their exact answers. Minimize the largest group,
then the degree, then the number of weights. Ask only that question
and discard inconsistent models. The selection process sees only the
training laws and replies to its own requests. It finishes before
any forecasts are sent for independent replay.

With training through four, the rotation query used two letters at
length six. The answer 14 left one model. The sign query used the
eighth moment of two unit weights. The answer 128 left one model.
All eight higher rotation laws and all four higher sign laws passed.
Two of these twelve degrees supplied one value each. Ten supplied
no additional values. With training through six the rotation model
needed no question. The sign model needed the same eighth moment.

The separate fits cost 270 rotation and 159 sign observations.
The training-through-four run uses ten plus seven training values
and two extra replies. These 19 observations assume the model class
and the singleton normalization. This comparison gives no CPU
speedup. The separate fits were already available before model design.

### Why the selected patterns continue

For rotations the rule uses equal parts j with coefficient wⱼ/n.
Grouping shifts of a word of length n by cycle length j gives
exactly this expression. A shift of order j has n/j cycles. Each
cycle contributes Pⱼ. The number of such shifts is Euler's totient
of j. The counts sum to n over divisors of n. This is the same
recursion as the singleton normalization.

For signs the rule uses F/R and repeats wⱼ for every part. The
exponential generating function of the moments is the product of
cosh(t xᵢ) over all weights xᵢ, by independence. Write log cosh(t)
as the sum of wⱼ tʲ/j! over positive even j. The logarithm of the
product then has coefficients wⱼPⱼ/j!. Expanding its exponential
gives F/R times the product of the wⱼ with multiplicity. One unit
weight gives cosh(t), so the recursion fixes the same wⱼ.
These are written arguments. Machine replay covers degrees through 12.

### Replay

```sh
cargo build --offline --release -p discover --bin symmetric_fit --bin symmetric_predict
cargo build --offline --release -p verify --example symmetric_replay
python3 -I tools/v9/evaluation/methods/symmetric.py
```
