# Behavioral formulas, source signs and environments

The optional `Clafer.Behavioral` entry point supplies independent source formulas,
signed evaluation, normalization and lowering to ordinary infinite-time temporal
logic. The [trace foundation](behavioral-traces.md) supplies identities, presence,
structural validity and lifetime boundaries. This contract implements the signed
temporal part of the [behavioral profile](behavioral-profile.md), with the
[approved identity-observation decision](https://github.com/gsdlab/clafer-semantics/issues/125#issuecomment-6684850305).
Structural atom integration and surface reductions retain their separate owners.
The [finite verification contract](behavioral-verification.md) provides lasso
evaluation and its agreement with this independent meaning. No compiler, finite
checker or Alloy outcome defines truth here.
The recursive denotations and syntax translations are noncomputable mathematical
definitions, reducible and checked by Lean's kernel. The separate executable
lasso API consumes the normalized `Core`; its
composition theorem relates that evaluation to signed source meaning.

## Formula and observation domain

[`Formula`](../Clafer/Behavioral/Formula.lean) is indexed by lexical depth. Atoms
and set-valued binder domains are independently supplied families at that depth;
`Observation` interprets each over an environment and natural-number time.
Constructors include truth, atoms, source negation, conjunction, disjunction,
implication, equivalence, xor, Boolean conditionals, X/F/G/U/W, strong/weak
previous, once, historically, since, triggered, initial/final anchors,
all/some/no/one/lone, and set capture (`letSet`). The representation uses
resolved positions, not names or a parser. Multiple binders can be nested; a
frontend must retain source disjointness restrictions in its resolved domains.

The observation interface is **total**: atom values are propositions, and domains
are sets. The supplied `Observation.sets` implements independently defined total
set observations (nonemptiness, equality and inclusion) over `SetExpr`.
It has no finite-identity assumption and counts quantifier witnesses by identity.
`one` means a unique satisfying identity; `lone` means at most one. Infinite
domains are meaningful for both, without a finite-cardinality operation.

This total interface does not identify undefined values with false. The separate
[partial-atom contract](behavioral-structure.md#captured-static-atoms-and-partial-temporal-composition)
provides `StaticObservation` and primitive-expression adapters with explicit
captured-environment and definedness obligations. `Formula.Defined` requires all
operands/members and every active temporal observation defined; `Satisfies`
combines that domain with the signed denotation below. Past-domain clauses demand
the predecessor only when available, and all active history for the other past
operators; the [past contract](behavioral-past.md) states the exact intervals.
Completion independence
and exact total compatibility justify reuse. The current static `Expr.not` and
its partial denotation remain unchanged.

## Captured values and current navigation

[`Environment`](../Clafer/Behavioral/Environment.lean) retains an attachment
identity `this` and a `Fin n`-indexed map to captured sets. There is no lookup
for an unbound index. `push` retains `this`, binds the new value at zero and
shifts previous variables. A quantifier captures one identity as a singleton;
`letSet` captures the complete domain value at evaluation time. A temporal step
retains those values. It does not re-evaluate their defining paths, discard absent
captured identities, or replace them with a newer instance of the same class.

Navigation evaluates relations at the **current** time. The concrete set grammar
distinguishes these operations:

| Expression | Meaning at time t |
| --- | --- |
| standalone `this` | The context singleton intersected with current presence |
| bound variable | Its stored set, including identities now absent |
| `root` | The fixed synthetic-root singleton; legal traces keep it live |
| declaration extent | Current live objects whose direct types refine the declaration |
| parent step | The fixed actual parent, filtered by the parent's current presence; source presence is unnecessary |
| child step | Current declared containment, including live endpoints and inherited head views |
| dereference step | Current reference relation with live source and target endpoints |
| direct `this` navigation (`thisStep`) | Start at the fixed context identity, then apply the current step |

Further steps use ordinary relational image. Union, intersection, difference
and empty sets are ordinary set operations. A direct `this.parent` can reach a
surviving parent after the context disappears, whereas navigating from the
observed standalone `this` starts from the empty set. This distinction is explicit
in resolved syntax; it is not a theorem equating those expressions while absent.
Invalid raw dereferences still fail trace validity; filtering an observation does
not repair a malformed trace.

These are the adopted D1 semantics, a deliberate departure from the paper's
snapshot-tagged evaluator on pp. 2:26–28. `captured_set` and `captured_deref`
state capture and current-reference equations. The changing-reference witness
captures head 3 and observes target 6 at time 3, then target 5 at time 4 without
a new head lifetime. Capturing target set `{6}` instead retains `{6}`. No general
equivalence to the paper's historical snapshot-pair evaluator is claimed.

## Let capture and substitution

The accepted D1 meaning of `let x = e in b` at environment ρ and time t first
computes S = ⟦e⟧(ρ,t), then evaluates b in ρ extended with x ↦ S. Every temporal
use of x retains S and the original attachment. Dereferencing x later still
uses the current reference relation. Under D3 the binding expression must be
defined at t, even when b does not use x.

Capture-avoiding **syntactic substitution** instead replaces free occurrences
of x in b with the expression e, respecting shadowing and renaming intervening
binders to avoid changing e's free names. Each inserted expression is evaluated
where it occurs. Renaming prevents accidental lexical binding; it does not
retain a previously evaluated value. A defined, correctly resolved same-state
use can agree, but neither temporal movement nor erasure of an unused partial
expression is justified by lexical capture avoidance.

For example, with a persistent top-level reference and initial values 1 then 2:

```clafer
v -> integer
[ initially (v = 1 && X (v = 2)) ]
[ initially (let old = v.dref in X (old = 1)) ]
```

D1 retains `{1}`. Substitution asks for `v.dref = 1` at the next state, where
the first constraint requires `{2}`. Root attachment excludes parent cancellation.
Capturing `v` instead and dereferencing that retained head inside X intentionally
observes the later target; head identity and target value are different captures.

[LetCapture](../Clafer/Behavioral/LetCapture.lean) proves the precise reusable
law `letSet_next_of_stable`: for total observations, if the domain's values at t
and t+1 are equal in the original environment, `letSet d (next a)` and
`next (letSet d a)` agree for any body and either source sign. This is a sufficient
condition, not a necessary one or a general named-expression substitution theorem.
It does not license moving a partial binding past a cancelled next: the original
binding still has a definedness obligation at t. `letSet_truth_defined` and
`letSet_undefined_neither` retain that obligation even for an unused binding.

[LetCapture](../Clafer/Behavioral/LetCapture.lean) also formalizes sufficient
equivalence conditions, one-way compiler-soundness preservation, and strict-D3
definedness boundaries (together with separating counterexamples) for rewriting
equality-guarded primitive quantifiers (`all v : integer | x = v => body(v)`,
guarded conjunctions `(x = v && g) => body(v)`, and `Transitions.Chain` sugar
`x = v -[ g ]-> body(v)` / `x = v -[ g ]->> body(v)`) to value-capturing `let`.

What `x = v` means when `x` (such as `this.dref`) is absent or multi-valued
depends on which resolved equality mode the frontend chooses, since
[the behavioral integer-coercion contract](spec.md#behavioral-integer-set-conversion)
leaves choosing and inserting coercions to the caller. For compiler
implementers, the safe rewrite target per mode (modulo strict D3 body
definedness below) is:

| Mode | Absent `x` (`no x`) | Multi-valued `x` (`\|x\| ≥ 2`) | Safe rewrite target |
| --- | --- | --- | --- |
| Set equality (`relEqAtom`) | `x = v` is `False` (`all` vacuous) | `x = v` is `False` (`all` vacuous) | `let v = x`, only when `x` is a single integer (`some x => let v = x` for `0..1` integer if `body(∅)` is defined) |
| Coerce (`coerceEqAtom`) | `x` coerces to `0` (`v = 0` matches; not vacuous) | `x` coerces to sum (`v = ∑ x` matches) | `let v = .integer (.coerce x)` (any finite integer set), never `some x => let` |
| Extract (`extractEqAtom`) | `extract x` is undefined (`¬ Defined`) | `extract x` is undefined (`¬ Defined`) | Either `let v = .integer (.extract x)` or `some x => let v = .integer (.extract x)`; both are undefined unless `x` is a single integer |

- **Equality and extraction mode:** Under relational set equality
  (`relEqAtom`), both empty (`no x`) and multi-valued (`|x| ≥ 2`) LHS values
  make `x = v` defined and false (vacuously true `all`,
  `prim_relEq_nonSingleton_vacuous_denote`), so bare `let v = x` matches on a
  singleton integer when `body` is defined across `R.domain`
  (`prim_relEq_singleton_satisfies_iff_letSet`), while `some x => let v = x`
  matches on a subsingleton (`0..1`) integer when `body(∅)` is also defined
  (`prim_relEq_subsingleton_satisfies_iff_inhabited_letSet`, still diverging on
  multi-valued `x`). Under coerced integer equality (`coerceEqAtom`), empty `x`
  coerces to `0` (`prim_coerceEq_empty_binds_zero`, NOT vacuous) and finite
  multi-valued sets coerce to their sum, matching
  `let v = .integer (.coerce x)` across every finite integer subset
  (`prim_coerceEq_finite_satisfies_iff_letSet_coerce`). Under strict singleton
  extraction (`extractEqAtom`), singleton `x` matches `let v = x`,
  `let v = .integer (.extract x)`, and `some x => let v = .integer (.extract x)`
  (`prim_extractEq_singleton_satisfies_iff_letSet`,
  `prim_extractEq_singleton_satisfies_iff_inhabited_letSet`), while empty and
  multi-valued `x` make `all`, `let v = .integer (.extract x)`, and
  `some x => let v = .integer (.extract x)` all undefined
  (`prim_extractEq_nonSingleton_undefined`).
- **Transition sugar:** For immediate arrows (`-->` / `-[ g ]->`), `x = v`
  eliminates cleanly into `let v = lhs in X body(v)` or `let v = lhs in (g => X body(v))`
  (`quant_all_transition_immediate_iff_letSet`,
  `quant_all_transition_immediate_satisfies_iff_letSet`, and one-way
  `quant_all_transition_immediate_satisfies_implies_letSet`). For eventual arrows
  (`->>` / `-[ g ]->>`), the entry test eliminates while `x = v` must remain in
  the `strongUntil` persistence LHS `(ctx && x = v) U body(v)`
  (`quant_all_transition_eventual_iff_letSet`,
  `quant_all_transition_eventual_satisfies_iff_letSet`, and one-way
  `quant_all_transition_eventual_satisfies_implies_letSet`).
- **Strict `Defined` gap for bare `let` (one-way preservation):** Under strict
  D3 definedness, `all v : integer | x = v => body(v)` demands `body(v)` be
  defined for every `v ∈ R.domain`, whereas `let v = lhs in body(v)` demands
  definedness only at the captured value. Whenever `lhs` evaluates to a unique
  matching singleton `{w}` in `Dom`, `all` implies `let` in both source signs
  without assuming universal definedness of `body`
  (`quant_all_implies_defined_implies_letSet_defined`,
  `quant_all_implies_satisfies_implies_letSet`,
  `quant_all_implies_and_satisfies_implies_letSet`, and mode specializations
  `prim_relEq_singleton_satisfies_implies_letSet`,
  `prim_coerceEq_finite_satisfies_implies_letSet_coerce`,
  `prim_extractEq_singleton_satisfies_implies_letSet`): rewriting never changes a
  defined truth verdict, and can only turn an undefined quantifier into a
  defined `let` result (witnessed by `10 / v > 0` at `x = {5}`). Two-way
  `Satisfies` equivalence holds under the sufficient condition that `body` is
  defined across `Dom` (`quant_all_implies_satisfies_iff_letSet`,
  `quant_all_implies_and_satisfies_iff_letSet`). In the special case where the
  attachment's parent is absent at `t + 1` (T2 cancellation), `X body(v)` is
  trivially defined for every `v ∈ Dom`, so `all` and `let` agree under `next`
  without needing `body` defined elsewhere
  (`quant_all_implies_next_cancelled_satisfies_iff_letSet`); in the normal case
  where the parent survives at `t + 1`, the definedness gap remains.
- **Reverse strict `Defined` gap for `some x => let`:** In the opposite
  direction, strict D3 implication in `some x => let v = x in body(v)` still
  requires the consequent to be defined when `no x` (`x = ∅`), demanding
  `body(∅)` be defined even though `all v : integer | x = v => body(v)` only
  checks singleton members `v ∈ R.domain`.
  [LetCaptureExamples](../Clafer/Behavioral/LetCaptureExamples.lean) kernel-checks
  witnesses for all cases, including both definedness counterexamples
  (`10 / v > 0` at `x = {5}` and `extract(v) = extract(v)` at `x = ∅`).

[LetCaptureExamples](../Clafer/Behavioral/LetCaptureExamples.lean) uses the
independently admitted cycling trace to prove that target capture before X
succeeds while capture inside X fails, with a surviving parent and distinct
persistent targets. This is a finite-identity relational witness, not a literal
integer or Haskell-preservation theorem. It also checks same-state target capture,
current dereference of a stored head, changing extents, retained membership through
a gap/rebirth and strict unused-binding rejection. Existing `nested_capture`
checks lexical index extension/shadowing, while `capture_survives_absence`,
`current_reference_not_snapshot` and `captured_bag_heads` retain absence,
head/target and occurrence distinctions. A source binder's spelling is absent
from these resolved APIs; they do not prove frontend alpha-renaming correctness.
A new evaluation on rebirth may capture a new value, while an earlier environment
retains its old set; a parent gap still cancels its pending obligation permanently.

The [0.5.8 source disposition](sources.md#temporal-let-substitution) treats temporal
substitution and erased undefined bindings as explicit comparison exclusions.
It preserves the accepted source contract and does not adopt a new language
meaning from compiler output. The [comparison inputs](../tests/fixtures/temporal-let/README.md)
separate compiler observations, independent controls and kernel-checked source laws.

## Strict-definedness quantifier pruning and symmetric-pair folding

[QuantifierPruning](../Clafer/Behavioral/QuantifierPruning.lean) formalizes the
exact preconditions and soundness boundaries for dead-branch short-circuiting,
static singleton inequality pruning, and symmetric-pair folding over
`Formula.Defined`, `Formula.denote`, and `Formula.Satisfies` in both source
signs, without importing any compiler or solver backend.

- **Dead-branch short-circuiting and dead-pair pruning:** Under the adopted
  [strict partial definedness decision (D3)](behavioral-structure.md#captured-static-atoms-and-partial-temporal-composition),
  `Formula.Defined` requires both operands of `implies`, `and`, and `or` to be
  defined. When `a` is defined and false (`¬ a.denote true ∧ a.denote false`),
  short-circuiting `a => b` to `truth`
  (`implies_shortCircuit_satisfies_iff_defined`) or `a && b` to `!truth`
  (`and_shortCircuit_satisfies_iff_defined`) preserves `Formula.Satisfies` in
  both source signs **if and only if** `b.Defined` holds (the `implies` failure
  surfaces in positive polarity, whereas the `and` failure surfaces in negative
  polarity). Likewise, when `a` is defined and true, short-circuiting `a || b`
  to `truth` preserves both-sign `Satisfies` **if and only if** `b.Defined`
  holds (`or_shortCircuit_satisfies_iff_defined`). Lifting to quantifiers,
  pruning dead elements or statically false guarded pairs from `all`, `some`,
  or `no` preserves both-sign `Satisfies` when the pruned body is defined on
  every removed element/pair (`quant_all_prune_dead_satisfies`,
  `quant_all_prune_dead_implies_atom_false`, `quant_some_prune_dead_satisfies`,
  `quant_no_prune_dead_satisfies`). Without `b.Defined` on pruned pairs,
  preservation holds only one-way (`quant_all_prune_dead_implies_one_way`); any
  undefined pruned pair makes the unpruned quantifier fail `Satisfies` in both
  signs (`quant_all_prune_dead_undef_fails_both_signs`), so a solver model of
  the pruned formula is unsound for the unpruned constraint.
- **Static singleton and disjoint-bound inequality:** For any disjoint static
  upper bounds `lhs ⊆ A`, `rhs ⊆ B` with `Disjoint A B`—and in particular
  distinct static singletons `lhs ⊆ {x}`, `rhs ⊆ {y}` with `x ≠ y`—equality
  `lhs = rhs` holds **if and only if** both sets are empty
  (`static_disjoint_eq_iff_both_empty`, `static_singleton_eq_iff_both_empty`).
  Static inequality `lhs ≠ rhs` therefore holds whenever **at least one** of
  `lhs`, `rhs` is non-empty (`static_singleton_ne`,
  `prim_equal_false_of_singleton_nonempty`), composing directly with
  [D3](behavioral-structure.md#captured-static-atoms-and-partial-temporal-composition)
  implication short-circuiting (`prim_equal_implies_shortCircuit_satisfies_iff_defined`).
  When both optional singletons may be empty, `∅ = ∅` holds despite distinct
  static target constants (`static_singleton_optional_both_empty_eq`,
  `prim_equal_true_of_both_empty`), so pruning `lhs = rhs` as dead is unsound.
- **Symmetric-pair folding (`all`, `some`, `no`; `disj` and non-`disj`):**
  The pure propositional pair-folding laws (`disj_all_symm_iff_lt`,
  `nonDisj_all_symm_iff_le`, `disj_some_symm_iff_lt`,
  `nonDisj_some_symm_iff_le`, `disj_no_symm_iff_lt`, `nonDisj_no_symm_iff_le`)
  hold over arbitrary `[LinearOrder ι]`. Parameterized over finite
  `xs : Fin m → U` (with `Function.Injective xs` required for `disj`), folding
  disjoint quantification `i ≠ j` to `i < j` and non-disjoint quantification to
  `i ≤ j` preserves `Formula.Satisfies` in both source signs for `all`, `some`,
  and `no` (`quant_all_disj_symm_fold_satisfies`,
  `quant_all_nonDisj_symm_fold_satisfies`, `quant_some_disj_symm_fold_satisfies`,
  `quant_some_nonDisj_symm_fold_satisfies`, `quant_no_disj_symm_fold_satisfies`,
  `quant_no_nonDisj_symm_fold_satisfies`) whenever the body is **both**
  signed-truth-symmetric (`BodyDisjTruthSymm` / `BodyTruthSymm`) **and**
  definedness-symmetric (`BodyDisjDefinedSymm` / `BodyDefinedSymm`). Under the
  same finite injective `xs : Fin m → U` parameterization, folding also composes
  soundly with upper-triangular dead-pair pruning
  (`quant_all_disj_symm_fold_and_prune_satisfies`). Furthermore, under strict
  [D3](behavioral-structure.md#captured-static-atoms-and-partial-temporal-composition)
  semantics, rewriting guarded `all u; v | (u ≠ v => body)` into
  domain-restricted `disj` (`v ∈ S \ {u}`) requires `body` to be defined on
  diagonal pairs `(u, u)` (`quant_all_disj_guard_vs_domain_satisfies`).
- **Three kernel-checked soundness boundaries:**
  1. *Counting quantifiers (`one` / `lone`):* For any symmetric predicate `P`,
     satisfying distinct ordered pairs occur in distinct twins `(a, b)` and
     `(b, a)`, so `one disj u; v | P u v` is universally false
     (`one_disj_symm_always_false`) and `lone disj u; v | P u v` collapses to
     `no` (`lone_disj_symm_iff_no`). On a 2-element domain `{a, b}` with
     `P a b`, both `one` and `lone` (multi-variable pair counting and nested
     `Formula.quant`) flip from false to true under `i < j` folding
     (`one_and_lone_disj_pair_fold_unsound`, `formula_one_and_lone_disj_fold_unsound`).
  2. *Truth-symmetric, definedness-asymmetric bodies:* When `body` has equal
     canonical truth on `(a, b)` and `(b, a)` in both signs yet `Defined` holds
     on `(a, b)` and fails on `(b, a)`, `i < j` folding drops the undefined
     pair and flips `all` from undefined to satisfied
     (`truth_symm_defined_asymm_fold_unsound`).
  3. *Non-associative commutative operations:* While commutativity plus
     associativity implies 3-way swap symmetry `op (op u c) v = op (op v c) u`
     (`comm_assoc_swap_symm`), commutativity alone does not. Fixed-point
     1-decimal-digit half-up rounded multiplication
     `roundMul10 x y = (x * y + 5) / 10` is commutative (`roundMul10_comm`) yet
     non-associative (`roundMul10_not_assoc`), giving
     `(4 ⊗ 6) ⊗ 7 = 1 ≠ 2 = (7 ⊗ 6) ⊗ 4` (`roundMul10_swap_asymm`) and breaking
     `all disj` folding on `{4, 7}` (`roundMul10_disj_fold_unsound`).

[QuantifierPruningExamples](../Clafer/Behavioral/QuantifierPruningExamples.lean)
instantiates every positive theorem and counterexample on an independently
admitted infinite-integer trace (`pruningTrace`) using `PartialObservation.primitives`,
including `(10 / u = 10) || True` on `{1, 0}`, `roundMul10` encoded directly in
`PrimitiveExpression` on `{4, 7}`, optional empty singleton dereferences, and
the `10 / (u - v)` diagonal boundary. A parallel executable and BendTT-proved
companion slice lives in
[`bend/Clafer/Behavioral/QuantifierPruning/`](../bend/README.md).

## Attachment and cancellation

[`Trace.ParentPresent`](../Clafer/Behavioral/Environment.lean) looks up the fixed
actual parent of the **original attachment identity**, even when that identity
is absent. For the synthetic-root context it is always true. Top-level objects
have the synthetic root as their actual parent under the trace validity contract,
so their obligations also persist. A binder changes only variable lookup; it
does not attach the body to the quantified object. `context_parent_present`
derives parent presence when a context is live in a valid trace.

[`Formula.Attached`](../Clafer/Behavioral/Denotation.lean) requires the positive
body at every time for every live applicable context. Each such evaluation starts
an obligation. Loss of that context does not cancel its pending future; loss of
its parent does. Moving a constraint from a source state to its parent therefore
changes which lifetime bounds it, as required by T3. This defines attachment, not
the frontend reduction of declaration transitions or assertion/scenario meaning.

Write P for parent presence. `Lifetime.Through P t j` means uninterrupted parent
presence on the inclusive interval from t to j. The independent operator meanings
in [`Lifetime`](../Clafer/Behavioral/Lifetime.lean) are:

- X a: if the parent is live at t+1, a holds there.
- F a: the parent becomes absent at some future time, or a holds within the
  uninterrupted remaining parent lifetime, including t.
- G a: a holds at every point in that uninterrupted lifetime.
- a U b: some endpoint is either parent absence or b, and P and a hold at every
  preceding point from t to that endpoint.
- a W b: parent-bounded G a or parent-bounded a U b.

The left operand of U is still required before cancellation: parent termination
does not excuse an earlier violation. `always_before_end` and
`until_witness_before_end` bound the relevant interval/witness by any observed
absence; `not_through_after_end` excludes every later time even after reappearance.
`eventually_cancel` discharges F at the gap. A new live context can start a new
obligation later, but the earlier one never resumes. On an always-true P,
the five operators reduce to ordinary infinite-time semantics.

Initial/final anchors guard their body by `Trace.Starts` and `Trace.Ends` for the
**context**, not its parent. Starts includes time zero and every reappearance;
Ends is the last live state before absence. Both source signs retain the anchor
and change the body sign. A permanent root starts at zero and never ends. The
anchor atoms retain absolute trace history; no loop-periodicity assumption is
made for finite evaluation; the [lasso clock](behavioral-verification.md#initial-history-and-exact-temporal-evaluation)
retains that history explicitly.

## Absent references and value obligations

An absent instance has no reference tuples, including when it never appears.
The [accepted reading and A–F cases](https://github.com/gsdlab/clafer-semantics/issues/168#issuecomment-6812362878)
follow the existing live-endpoint and parent-lifetime definitions. No new
reference representation or temporal cancellation rule is needed.
[AbsentReference](../Clafer/Behavioral/AbsentReference.lean) exports their
consequences without importing a compiler or finite checker.

`raw_empty` requires state typedness, available from both validity interfaces;
it rejects hidden raw tuples. `inherited_empty` follows from the head restriction
in inherited lookup. `captured_empty` keeps a captured singleton identity and
returns an empty current dereference image. The latter observation law holds
even on raw inputs because navigation filters live endpoints; it does not make
an invalid input trace valid.

For `X (this.dref = 3)` issued by a live child `c` of `P`, equality compares
reference **sets**. The exact outcomes are:

| Next state | Outcome |
| --- | --- |
| A: same `c`, value 3, surviving `P` | Satisfies the obligation |
| B: `c` absent, surviving `P` | Violates the obligation |
| C: original `c` absent, replacement at value 3, surviving `P` | Violates the obligation on the original identity |
| D: both `P` and `c` absent | Parent absence cancels the obligation |
| E: `X (this.dref != 3)` with `c` absent | Satisfies it: empty differs from `{3}` |
| F: `c` disappears without a pending future obligation | Permitted, subject to the model's other constraints |

`next_equalValue_live` derives presence from a surviving parent and next-state
singleton equality. `next_disappearance_contradiction` combines that equality
with actual `X (no this)`; `next_distinct_values` excludes simultaneous 3/4
equalities whenever the parent survives. Neither theorem assumes child survival.
`forced_disappearance_unsat` quantifies over whole `Properties.Model` traces:
an attached equality and an issued, forced disappearing context in every
satisfying candidate imply no model trace exists. Without forced disappearance,
a surviving value-3 trace can satisfy the obligation. Rejection of one candidate
does not establish whole-model UNSAT.

Later same-identity rebirth cannot repair a failure at `t + 1`. Parent rebirth
does not restart an earlier obligation: `Lifetime.not_through_after_end` and
`always_before_end` exclude later states from the old interval. `next_cancel`
also removes the next operand's strict definedness requirement at a parent gap.
An absent child starts no new attached obligation, but its absence alone leaves
previously issued obligations active.

Arithmetic is separate. `absent_arithmetic` proves that the empty image coerces
to zero and fails strict extraction. `absent_zero_comparison` gives a defined,
true numeric comparison with zero; relational equality with `{0}` still fails.
`absent_divisor` rejects division by the coerced empty image, including `0/0`.
An active undefined atom has neither source polarity. Thus not every numeric
comparison forces existence.

[AbsentReferenceExamples](../Clafer/Behavioral/AbsentReferenceExamples.lean)
checks A–E and immediate transition outcomes at ordinary and last-to-loop edges
of structurally valid lassos, and transfers A–E to infinite source judgments.
Its finite target identities represent distinct singleton values; a separate
admitted fixture with the entire mathematical integer domain checks literal 3
success and literal 4 failure. F has a whole-model disappearance witness.
Child gaps, replacements, parent gaps, rebirth, hidden absent/never-live tuples,
strict extraction and coercion have separate witnesses. The
[counter contract](behavioral-surface.md#transitions-and-attachment)
states the additional hypotheses that make a value rule preserve existence.
Eliminating hidden tuples removes that source of duplicate displayed traces;
it makes no claim about other identity symmetries.

## Signed source meaning and normalization

`Formula.denote` directly defines positive and negative source judgments by
structural recursion. It does not refer to the normalizer or lowered core.
Source `not` flips the sign. Atoms and truth use classical polarity. Boolean
connectives compose signed operands: implication uses negative antecedent and
positive consequent, equivalence expands to two implications, xor to its two
opposite-sign cases, and a temporal conditional to its two guarded branches.
Temporal-free guards have classical signs by `temporalFree_polarity`.

Negative X retains X; negative F/G exchange G/F. Negative U becomes
`!b W (!a && !b)` and negative W becomes `!b U (!a && !b)`.
all/some exchange under negative polarity; positive no is all with a negative
body, and negative no is some with a positive body. Domain values are captured
at the quantifier time and body evaluation retains the attachment.

one/lone are **classical barriers**. Their result can be classically negated,
and their entire body is interpreted by `Formula.raw`: Boolean negations inside
that body are classical, with temporal nodes still parent-bounded. This preserves
the actual fallback in pinned `AlloyLtl.pushNegations`; it does not recursively
normalize a counting body. For example, after cancellation, `all x | !F error`
can hold while `one x | !F error` over a singleton fails. Nested all/some inside a
counting barrier likewise use raw Boolean meaning. `letSet` propagates the sign
to its body without changing its captured value or attachment.

[`normalize`](../Clafer/Behavioral/Normalization.lean) builds a formula with signs
pushed to literals or counting barriers. `normalize_normal` proves that shape;
`normalize_agrees` proves raw evaluation of the normalized result equivalent to
the independent source judgment, for every constructor, sign, environment and
time. `double_negation` is source double-negation elimination. Lean's own logic
remains classical throughout.

[`lower`](../Clafer/Behavioral/Lowering.lean) then constructs `Core`, whose temporal
operators are unbounded and whose negation is classical. It explicitly inserts
parent-presence guards and lifetime-anchor atoms. G lowers to ordinary
`(P && a) W !P`, which terminates at the first gap. `lower_agrees` proves agreement
with raw bounded interpretation; `normalize_lower_agrees` composes the two
independent proofs. `attached_lower_agrees` lifts the result to all attached
constraints. Lowering before normalization is not a semantics-preserving source
translation, as the `late_negation_rejected` countermodel demonstrates.

## General `X`-distribution, `extractCommonNext`, and polarity coverage

[`NextDistribution`](../Clafer/Behavioral/NextDistribution.lean) proves general
`X`-distribution equivalences across **all seven** Boolean connectives and
conditionals (`not`, `and`, `or`, `implies`, `iff`, `xor`, `ite`) for
**arbitrary** temporal subformulas (`G`, `F`, `U`, `W`, nested `X`, past
operators, `let`, quantifiers) under `Formula.Defined`, signed `Formula.denote`
(both `s = true` and `s = false`), and `Formula.Satisfies` (`not_next_satisfies_iff`,
`and_next_satisfies_iff`, `or_next_satisfies_iff`, `implies_next_satisfies_iff`,
`iff_next_satisfies_iff`, `xor_next_satisfies_iff`, `ite_next_satisfies_iff`).
In `Formula.denote`, every Boolean connective is a positive monotone combination
(`∧`/`∨` without classical `¬`) of signed subformulas, and T2 cancels both
`(.next x).denote true` and `(.next x).denote false` to `True` whenever
`¬ τ.ParentPresent ρ.this (t + 1)`, so all seven connectives commute with `X`
in both signs and preserve strict D3 definedness (`P (t + 1) → Da ∧ Db`).

- **Executable `extractCommonNext` and `extractNextDepth`:** `extractCommonNext`
  peels one shared outermost `.next` through those seven connectives and returns
  `none` on `.truth`, `.atom`, `.letSet`, `.quant`, anchors, past operators, and
  non-`X` future operators (`extractCommonNext_satisfies_iff`). Iterated
  `extractNextDepth` peels every extractable `X` layer to a fixpoint
  (`extractNextDepth_satisfies_iff`, `extractNextDepth_fixed`, `iterNext_satisfies_iff`).
- **Exact boundaries (kernel-checked in [`NextDistributionExamples`](../Clafer/Behavioral/NextDistributionExamples.lean)):**
  - *Counting barriers (`Formula.raw` inside `one`/`lone`):* when
    `¬ τ.ParentPresent ρ.this (t + 1)`, `!X a` evaluates to `False` while
    `X !a` evaluates to `True` (`not_next_raw_cancel_ne`,
    `quant_one_not_next_cancel_ne`), and `(X a) xor (X b)` evaluates to `False`
    while `X (a xor b)` evaluates to `True` (`xor_next_raw_cancel_ne`). Compilers
    must therefore not apply `extractCommonNext` inside the raw counting body of
    `one`/`lone`.
  - *Constant `.truth`:* under negative polarity `s = false` and parent death,
    `.truth` is `False` while `X .truth` cancels to `True`
    (`truth_next_denote_false_cancel_ne`), so `extractCommonNext` refuses `.truth`.
  - *Binders and non-`X` future operators:* mutable `letSet` and `quant` domains
    changing between `t` and `t + 1` break pulling `X` across the binder
    (`letSet_next_mutable_domain_ne`, `quant_next_mutable_domain_ne`), a missing
    `let` domain at `t` fails strict D3 definedness even when `X` cancels at
    `t + 1` (`letSet_next_partial_defined_boundary`), and mixed `F p || X q`
    diverges from `X (F p || q)` (`eventually_or_next_ne`).
- **Frame-constant always-defined `letSet` lifting and occurrence-bag (`occurrencesOf`) hygiene:**
  - When a `letSet` domain is **frame-constant and always-defined**
    (`FrameConstantDomain O d S`, i.e., `∀ ρ t, O.domain d ρ t = some S`, or
    pointwise `FrameConstantDomainAt O d ρ S`), `letSet d (X a)` ↔ `X (letSet d a)`,
    `letSet d (X^k a)` ↔ `X^k (letSet d a)`, `letSet d (G a)` ↔ `G (letSet d a)`,
    and `letSet d (F a)` ↔ `F (letSet d a)` hold identically in `Defined`,
    signed `denote` (both signs), and `Satisfies` even under T2 parent death
    (`frameConstant_letSet_next_defined_iff`, `frameConstant_letSet_next_denote_iff`,
    `frameConstant_letSet_next_satisfies_iff`,
    `frameConstant_letSet_iterNext_satisfies_iff`,
    `frameConstant_letSet_always_defined_iff`,
    `frameConstant_letSet_always_denote_iff`,
    `frameConstant_letSet_always_satisfies_iff`,
    `frameConstant_letSet_eventually_satisfies_iff`).
  - Under occurrence-sensitive multiset aggregates (`SUM_VALUES` / `PRODUCT_VALUES`,
    modeled via `OccBag := List Int`, `bagSum`/`bagProduct` matching canonical
    `Aggregate.Fold.eval` via `bagSum_eq_aggregate_fold` /
    `bagProduct_eq_aggregate_fold`, vs. deduplicated `dedupSum`/`dedupProduct`
    matching `Finset.sum`/`Finset.prod` via `dedupSum_eq_finset_sum` /
    `dedupProduct_eq_finset_prod`) and a 2-component named binding environment
    `OccEnv` `(valEnv, occEnv)` mirroring `ExpressionEncoder.let` vs.
    `SafetyAssertionCompiler.compileLet`/`compileQuant`:
    - *Preservation (`frameConstant_letOcc_sound`):* lifting a frame-constant,
      always-defined `let` across `X` or `G` preserves BOTH set queries and
      multiset aggregates (`SUM_VALUES`/`PRODUCT_VALUES`) in both source signs
      and strict D3 definedness when it binds BOTH `valEnv` and `occEnv` while
      hygienically shadowing any outer binding of the same name
      (`OccEnv.bind_shadow_eq`, `OccEnv.bind_shadow_clears_occ`).
    - *Dropped-occurrences boundary (`let_dropped_occurrences_sum_boundary`,
      `let_dropped_occurrences_product_boundary`):* for `let s = (1 ++ 1)`,
      preserving `occurrencesOf` yields `bagSum [1, 1] = 2`, whereas dropping
      `occurrencesOf` falls back to deduplicated `[1]` and yields `1 ≠ 2`
      (and `2 ++ 2` yields product `2 ≠ 4`), even while set membership (`1 ∈ s`)
      still matches.
    - *Leaked-shadowing boundary (`let_shadow_leaked_occurrences_boundary`):*
      under outer `let s = (1 ++ 1)` (`occ = some [1, 1]`) shadowed by inner
      `let s = 5` or `all s : {5}` (`val = [5], occ = none`), failing to clear
      outer `occurrencesOf("s")` leaves stale `some [1, 1]` and evaluates
      `sum s` to `2 ≠ 5` even while set membership observes `{5}`, whereas
      hygienic binding clears `occEnv("s")` and yields `5` (witnessed in
      `frameConstant_letSet_next_and_always_witness`,
      `letOcc_preservation_and_dropped_witness`, and
      `letOcc_shadow_hygiene_and_leak_witness`).
- **Past-disjunct factoring and signed polarity coverage:**
  `or_next_iff_implies_next` proves `(p || X a)` strictly `Satisfies`-equivalent
  to `(!p => X a)` in both signs while preserving strict definedness on both
  operands, and `ite_iff_and_implies_satisfies` equates `ite c a b` to
  `(c => a) && (!c => b)`. `denote_polarity_cover` proves `f⁺ ∨ f⁻` for every
  resolved `Formula` (specializing to `past_polarity_cover` for all `IsPastOnly`
  conditions, backing conditional branch-splitting). Extending
  `temporalFree_polarity`, `classicalPast_polarity_iff` and
  `classicalPast_polarity_disjoint` prove that `IsClassicalPast` formulas
  (past-only excluding `.initially`) are strictly classical (`c⁻ ↔ ¬ c⁺`), so
  positive `ite c a b` equals `(c⁺ ∧ a⁺) ∨ (c⁻ ∧ b⁺)` (`ite_classicalPast_denote_true_iff`).
  By contrast, `.initially` is the unique past-only construct whose `+` and `-`
  signs overlap when `¬ τ.Starts t ρ.this` (`initially_polarity_overlap`), making
  `ite (initially p) a b` positively `True` even when both branches are false
  (`ite_initially_overlap_true`, witnessed in `past_disjunct_and_initially_overlap_witness`).

## Checked boundaries and source correspondence

[`FormulaExamples`](../Clafer/Behavioral/FormulaExamples.lean) uses the valid
cycling trace, rather than assuming validity of an arbitrary signal sequence.
Its witnesses cover both F polarities after cancellation, nested negation,
persistent-parent rejection, source/parent/root attachments, context-only death,
no resumption, all/some/no and one/lone distinctions, Boolean expansions, U/W,
initial/final anchors, captured sets and changing references. The general
`persistent_eventually_consistent` theorem rules out both F polarities for any
total atom under persistent parent presence. It makes no general contradiction
claim for vacuous initial/final anchors.

The primary source is the behavioral paper §5 Definitions 4–5 (pp. 2:27–28) and
§6.1 (pp. 2:30–32), deliberately amended by pinned T2/T3/T7 and D1. The
[source ledger](sources.md#behavioral-profile-sources) retains immutable hashes,
licenses and candidate locators. SoSyM remains authoritative for the untouched
static constraint semantics. These total-core theorems do not prove compiler
preservation, surface-pattern correctness or finite-lasso completeness.
`Formula.satisfies_iff_lowered` in `PartialCompatibility` supplies
the separate partial bridge while retaining the original formula's definedness.
