# Bend initializer presence guard

The [initializer slice](../bend/initializer/model.bend) specializes the shared
[presence guard](spec.md#behavioral-structural-compatibility),
[partial arithmetic](spec.md#behavioral-mathematical-arithmetic) and
[integer coercion](spec.md#behavioral-integer-set-conversion) contracts to one
optional scalar reference in a fixed resolved context. This note records the
representation and proof/comparison limits of that fragment.

## Meaning and arithmetic

Presence identifies an empty or singleton head collection. A natural-number
target supplies the singleton target image when present; when absent the target
image is empty and this parameter is ignored. The independent `Model.Guarded`
meaning is trivial when absent and requires a defined singleton equal to the
target when present. It does not refer to the Boolean checker.

RHS expressions are finite trees of nonnegative literals, a defined empty
collection, and division. Observations distinguish undefined, defined empty,
and a natural-number singleton. Arithmetic operands use the adopted sum coercion:
a defined empty collection contributes zero. Undefined operands propagate;
division by zero, including `0/0`, is undefined. Positive-divisor division uses
unbounded `Nat.div`, whose floor result agrees with truncation toward zero in
this nonnegative fragment. No machine-integer or negative-integer semantics is
claimed. Nested division exercises undefinedness in either operand.

The partial evaluator defines this expression denotation. The proposition and
checker share it; the proof is not an independent verification of the standard
division algorithm. `LAWS.bend` and `PROOF.bend` prove both implications of
`check expr present target = true` iff `Guarded present target (eval expr)` for
every expression and target in the fragment. The proof first establishes
Boolean natural equality and guard correctness for arbitrary observations,
then composes with expression evaluation. Concrete kernel-checked witnesses
exercise actual arithmetic. There is no assumption that the RHS is defined.

The [accepted initializer contract](behavioral-initializers.md#guard-collection-and-inheritance-meanings)
and [candidate equations](behavioral-structure.md#candidate-initializer-equations)
own the rule `H.Nonempty → rhs = some T`. General Boolean implication remains
strict; this declaration guard is outside that evaluation. The partial guard
is the adopted [#169](https://github.com/gsdlab/clafer-semantics/issues/169)/
[#170](https://github.com/gsdlab/clafer-semantics/issues/170) extension, not a theorem
derived from the paper. Behavioral §5 Definitions 3–5 and §6.1 supply its context.
The [D3 arithmetic source decision](sources.md#behavioral-arithmetic-comparison)
owns coercion and partial division. Source name/type validity, multiplicities,
reference totality and other constraints remain separate obligations.

## Lean comparison and mutation

[BendInitializer](../Clafer/Examples/BendInitializer.lean) evaluates postfix
encodings of the same expression trees using standard list folds and the existing
`Arithmetic.Binary.eval`. Malformed encodings fail separately from undefined
arithmetic. Its observation
checker is proved equivalent to `Initializers.Candidate.Guarded` with the actual
empty/singleton head and target sets. It does not translate full Clafer syntax,
run a frontend, or establish a full expression-evaluator correspondence theorem.

The [runner](../bend/initializers.py) exhaustively pairs leaves
`empty, 0, 1, 2, 6, 7` for division, nests each division on both sides of a further
division by/into `2`, and includes both-sided nested zero-divisor witnesses.
Every expression is tested with both presence values and targets `0, 1, 2, 3, 6, 7`.
Lean, Bend and an independent Python oracle must agree on both the partial
observation and acceptance. This prevents an absent head from masking arithmetic
disagreement. It is bounded evidence, not a cross-language equivalence proof.

In an isolated copy, the mutant requires RHS definedness even for an absent head.
It is equivalent to conjoining definedness with the original guard. The runner
checks that the mutant is valid Bend, preserves every arithmetic observation,
and wrongly rejects absent `6/0`. It keeps all meaning, evaluator, law and proof
sources byte-identical and requires the unchanged proof to fail specifically at
`guarded_complete`, the completeness helper. It then rechecks the original proof.
Parse errors, missing tools, timeouts and unrelated failures are not detections.

## Scope and execution

The [pinned toolchain and assurance limits](bend-multiplicity.md#toolchain-and-assurance)
apply to this slice. Both named initializer laws must occur in the retained
kernel input. The evaluator uses parallel notation for independent operands,
with no performance claim. Proof rechecking uses the BendTT kernel.

Full repository validation runs both slices and retains their separate evidence.
Negative integers, multiple heads, general collections, navigation and context
transport, temporal clocks and compiler lowering are outside this slice.
