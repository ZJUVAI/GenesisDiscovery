# Scoped proofs and exact bounds

Build the search program and the independent replay program.

```sh
cargo build --release -p prover --example derive
cargo build --release -p verify --example replay
out=results/v6-examples
mkdir -p "$out"
for pair in "logic forall" "real forall" "eliminate eliminate" "identity identity" \
            "limit limit" "gram gram" "optimum positive" "cells positive"
do
  set -- $pair
  target/release/examples/derive "$1" "examples/v6/$2.json" > "$out/$1.json" || exit 1
  target/release/examples/replay "$1" "examples/v6/$2.json" "$out/$1.json" || exit 1
done
target/release/examples/derive optimum examples/v6/positive.json examples/v6/approach.json > "$out/explicit.json"
target/release/examples/replay optimum examples/v6/positive.json "$out/explicit.json"
```

Replay reads the expected statement from a separate file. Search writes the
certificate or formula to standard output. An unsuccessful search or an invalid
certificate returns an error. Neither result disproves a claim.

Replay writes the kernel profile to standard error. `minimal_l0` uses an
ordered-field proof for a real arithmetic statement. `scoped_logic` also
covers binders, restricted sorts and natural deduction. `real_closed_field`
uses a sign partition or real elimination. The profile describes the checks
that ran. It cannot replace replay.

Scoped certificates use version 2. Regenerate version 1 certificates from
the original statements. A strict bridge records which side is strict.
The real decision rule stores no sign tree. Replay computes it from the
expected goal. The separate L0, sign partition and PCF formats are unchanged.

| Mode | Input | Replay |
| --- | --- | --- |
| logic | Scoped formula with witnesses | proved |
| real | Real formula with quantifiers | proved |
| eliminate | Existence of a real square root of x | checked, equivalent to x >= 0 |
| identity | Coordinate identity | proved |
| limit | Scalar limit | proved |
| gram | Algebraic quadratic form | proved |
| optimum | Lower endpoint on the positive half-line, with or without a supplied family | Unattained |
| cells | Univariate order | proved |

## Statements and terms

The first example states that for every real x there is a real y equal to x.
In a formula, `#0` denotes the nearest binder. `#1` denotes the next outer
binder. Free names cannot start with `#`. An atom contains a postorder table
of shared expression nodes. Both sides refer to entries in this table.
Use `expr::logic::Statement::from(&problem)` and Serde to encode a real problem.
Keep the original variable and assumption order. The cells and optimum modes
use the existing `verify::Problem` format.

The supported scalar sorts form the chain Nat, Int, Rat, Real. Subtraction of
natural numbers has integer type. Division of integers has rational type.
The checker can use a proof over the reals for a restricted sort. Natural induction requires a base case and a successor
case. The arithmetic checker adds nonnegativity for natural variables. General
integer quantifier elimination is outside this fragment.

`Identity` maps complex numbers, real vectors and real matrices to coordinates.
Shapes must agree. Each object can have at most 256 coordinates. A scalar map
has one parameter, a domain and a body. Application preserves the domain
obligations of the argument even for a constant map. A limit uses a deleted
neighborhood or a tail and an arbitrary positive tolerance. Natural sequences
can use a proof on the corresponding real tail. This fragment has no quantifiers
over function spaces.

An atomic claim includes the definedness of its terms. A false or undefined
assumption excludes the point. An undefined conclusion on an admissible point
is a domain error. Do not count this result as a counterexample. Instantiation
requires explicit domain proofs even if the quantified body ignores the witness.
A symbolic exponent can occur in an input statement. A witness with a symbolic
exponent needs a domain rule that this version does not supply.

## Search and replay

A policy proposes ordered actions for an immutable goal. The search checks
all children of one action before it accepts that action. A failed action can
leave a reusable proof only for the exact same goal and context. Compilation
removes unreachable nodes. The last node is the root. Each child index must
be smaller than its parent index. Replay derives the context at every edge.
A shared child must have the same context and target on all incoming edges.

Use `prover::search::THEORIES` to register a group of arithmetic actions.
Use `prover::search::portfolio_names()` to enumerate individual actions.
`Action::Arithmetic` tries named actions. `Action::Transform` generates bounded
reductions. Both use the same traversal as `Action::Logic`. A bridge, a cut or
a sign split can use checked logic children. Reductions that compose L0 steps
require L0 children. The traversal tracks states, depth and cycles. Width
limits policy choices and generated reductions. The deterministic arithmetic
list has its own order. Time limits are cooperative.

To add a theory, implement `expr::logic::Lower` for the source statement and
`prover::engine::Theory` for the actions. Register it with `Registry`.
Call `engine::derive`, then call `Certificate::check_source` with the expected
source. The caller must control the meaning of the source type. A plugin cannot
add a trusted axiom. See [the example theory](../../crates/prover/tests/modules.rs).

Use `engine::evaluate` for proofs, counterexamples and sign partitions.
`engine::prove` returns only a proof. A negative result for one alternative
cannot refute a disjunction. A real counterexample cannot refute a statement
that restricts a variable to integers. See the
[policy tests](../../crates/prover/tests/execution.rs).

## Exact checks and limits

The cells mode takes one real variable. It constructs a product from all
nonconstant sign and domain polynomials. The current degree limit for this
product is 24. A Sturm chain counts distinct real roots, including repeated
roots counted once. The checker verifies the total count and one root per
disjoint open interval. It evaluates signs on every intervening open cell and
at each root. Cell zero is the leftmost open cell. Odd indices denote roots.
The two unbounded cells require no floating-point infinity.

The optimum mode takes an objective on the left and a closed endpoint on the
right. A point witness proves feasibility and equality. An approach witness
assigns each variable a term in one fresh positive tolerance. For a lower
bound, the objective minus the endpoint must be less than the tolerance.
For an upper bound, reverse the difference. A weak global proof gives
`Sharp`. A strict global proof gives `Unattained`. In the example the point
x = eps / 2 works for every eps > 0. A point certificate gives `Attained`.

The arithmetic library represents one real embedding by a defining
polynomial and an isolating interval. It checks zero at that root. Different
embeddings require an explicit conversion. Matrix factors are search data.
For supported quadratic goals, fraction-free elimination emits ordinary L0
steps. Each pivot requires a proof of strict positivity. An unavailable pivot,
unsupported coefficient or exhausted budget can leave the goal open.

The real mode uses a cylindrical decomposition. Each stack alternates open
sectors with sections at real roots. The checker recomputes the signs from
the input. The eliminate mode returns a formula for the free variables of
the sequent, including the implication from the assumptions. Replay recomputes
this formula. The real mode accepts polynomials, guarded rational terms and
explicit principal square roots. Each square root introduces a fresh real
variable r with r >= 0 and r^2 equal to the radicand. The domain checks also
apply under negation. The univariate cells mode uses a separate procedure.
The limits include 12 variables, 64 input polynomials and 250,000 work units.
These limits can stop a computation before the maximum dimension.

Without a supplied witness, optimum mode can prove the existence of a point
or a point for each positive tolerance by real elimination. This certificate
need not contain a formula for the coordinates.

The gram mode accepts a symmetric matrix of order at most 16. Coefficients
are polynomials in one selected real root. The prover computes an exact LDL
factorization. Scalar proofs check the pivot signs and residual equalities.
The final L0 proof sums weighted squares. The verifier has no matrix axiom.
Use `algebra::extension::Join` to embed two real extensions in a common field.
The product of the two square-free degrees must not exceed 24.
