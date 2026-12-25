# Behavioral structural prerequisites

`impl~behavioral-structural-audit~1`

The [behavioral profile](behavioral-profile.md) uses the independent richer
structural and expression interfaces below. They implement the S4 bridge owned
by [structural atom compatibility](https://github.com/kbak/clafer-semantics/issues/126),
while preserving the guarded [trace foundation](behavioral-traces.md) and all
historical static meanings. The [source ledger](sources.md#behavioral-profile-sources)
fixes the compiler candidate and document hashes. S1–S11 denote static errata;
T8/T10/T11 denote temporal errata.

## Reuse and admitted domains

| Prerequisite / profile rows | Delivered interface and exact boundary | Downstream responsibility |
| --- | --- | --- |
| Effective own/inherited groups; B05/B32; S1–S5, T10–T11 | `Structural.Groups` enforces `Semantics.Groups.Holds` on authored ordinary declarations, counting the union of child heads over super ancestry. `Structural.snapshot_groups` transports the complete predicate to live identities. | C6 supplies effective defaults/bounds and their provenance under the adopted default contract. |
| Abstractness and ordinary inherited fields; B01/B05 | `Structural.Core.authoredAbstract` distinguishes authored abstracts from ordinary inherited fields. `IdentitiesValid` permits ordinary direct instances; `Abstracts` covers authored abstract extents by their subtypes. | C6 preserves authored flags when elaborating effective declarations. |
| Nested abstractness/refined parents; B01; S6 | `Core.WellFormed.refined_parent` permits the same parent or a subtype of the super's parent. Nested abstract types can have concrete parents. State typing, fixed actual parents and `View` retain existing objects across contexts. | C6 resolves containment/type identities and checks these model obligations. |
| Concrete supers; B01; S10 | Source admission permits concrete inheritance, as SoSyM §5.5 and behavioral Definition 1.5 require. The concrete-inheritance fixture is admitted outside the old static support guard. | A comparison with the pinned compiler must retain its abstract-super-only limitation. |
| Inherited/refined references; B04/B06/B18; S8–S9/T8 | `InheritedReference.Owner` finds the nearest declared reference. `Structural.Valid.inherited_reference`, `target_typed`, `target_live` and `refined_reference_agrees` derive totality, endpoint validity and shared-head agreement. | S5 applies modifiers to these same heads/assignments/target images; C6 resolves reference target views. |
| Set/bag occurrences; B04; S4/T11 | `Structural.Keys` enforces set uniqueness within each declaration's containment fiber; bags retain separate heads. `StructuralBinding.Link` retains an intermediate head even in parent-to-target maps. | C8 must encode those occurrences, not only an existential relation reduct. |
| Root, actual parents and disappearance; B01/B06; S7 | `Valid` requires a permanent root, live parents and rooted live containment. `top_level_parent`, `view_parent_unique`, `view_covers` and direct parent navigation preserve actual ownership. Raw dangling links fail validity. | Mixed parent classes are resolved per context by C6; no invented parent class is attached to a parentless abstract declaration. |
| Resolved navigation; B06/B08 | `StructuralBinding.Resolution.ofRoles` derives endpoint typing from declaration roles and valid states. Every support vertex/map occurrence is retained. `coherent` compares full links for repeated identities. | C6 inserts implicit dref once and supplies endpoint roles; unresolved name-search order remains separate. |
| Captured variables, this and quantification; B07–B08 | `Structural.observed` supplies inherited current relations to the accepted D1 set evaluator. `CapturedStatic.agrees` covers every static constructor on singleton-compatible environments with live this. Quantifiers evaluate their domain before pushing singleton identities. | C6 supplies resolved lexical metadata and runtime typing. Stored sets/absent identities are not automatically static-admissible. |
| Primitive observations; B31 | `PrimitiveExpression` composes strict extraction, finite-set coercion, cardinality, scalar operations, extrema and indexed folds. `finite_reference_operand` derives definedness from finite captured heads and target-domain typing. | C8 proves bounded-backend correspondence with nonzero divisors and sufficient ranges for every intermediate value. |
| Finite-domain set-intersection lowering, clique covers and monotonic lookups; B31 | `FiniteSetIntersection` proves exact PB indicator lowering for `#(A ∩ B) op k` and `no`/`some`/`lone`/`one` under domain coverage, [D3](behavioral-profile.md#decisions-requiring-contract-review) strict `Option` definedness, exact disjoint clique-cover bounds (`∑ c_i ≤ |D|`, exact partition at `=`), and strictly monotonic/antitone lookup comparison rewrites vs. non-strict plateau obstructions. | Backend encoders must establish finite domain coverage (`allTermsInDomain`), operand definedness, pairwise disjointness and strict (not weak) table monotonicity before applying these rules. |
| Partial temporal atoms; B08/B31 | `PartialObservation`, `Formula.Defined` and `Satisfies` keep strict definedness separate from signed truth. `StaticObservation` embeds typed static expressions; the primitive adapter embeds the new arithmetic grammar. | Lasso/encoding tasks must preserve the original formula's definedness as well as signed truth. |
| Declaration initializers; B32 | The [initializer contract](behavioral-initializers.md) supplies every-live aggregate `=` and classified hard `:=`, preserving original RHS environments and independent declaration guards. | C6/C7 retain resolved provenance, admission certificates and static-first temporal classification; unsupported forms have explicit diagnostics. |

## Structural meaning and historical agreement

[`Structural`](../Clafer/Behavioral/Structural.lean) owns the richer model and
admission predicates. It keeps authored abstractness separately, requires finite
rank witnesses for declaration containment/inheritance, checks reference target
refinement and set/bag kind compatibility, and requires effective group bounds
to agree with the family annotations. `StateValid` enforces typed raw relations,
root uniqueness/separation, inheritance/abstract coverage, unique containment,
reference totality/coherence, set keys, individual multiplicities, inherited
groups, declaration disjointness and root reachability of every live identity.
Unused pool identities still have fixed well-typed direct types and parents.

State typedness also rules out every raw reference tuple from an absent or
never-live head. The [absent-reference consequences](behavioral-formulas.md#absent-references-and-value-obligations)
derive empty raw/inherited images and their interaction with captured identities,
pending next-state values and arithmetic. Live filtering in an observation does
not repair a malformed candidate. The static common-fragment bridge below is
unchanged.

Behavioral §5 Definition 2 has one partial link function per identity. Refined
reference declarations therefore constrain the same target on a shared head;
they do not introduce independent assignments. The static generator's
`genRefSubrelationConstriant` supplies corresponding subrelation constraints.
The pinned temporal generator's `genConstraints` lacks that corresponding clause.
This is a source/code comparison gap, not a reproduced end-to-end compiler
counterexample; backend agreement must establish the shared-link obligation.

[`StructuralCompatibility`](../Clafer/Behavioral/StructuralCompatibility.lean)
proves `valid_iff_common`: richer validity of `Core.ofEffective m` is equivalent
to old `Trace.Valid m` under old `WellFormed`, `Supported`, and agreement of the
two effective-group fields. Reachability, shared-reference coherence, inherited
keys and groups are derived on that domain. `ofEffective_wellFormed` preserves
model admission; `Structural.observed_common` preserves the complete observed
trace, and `eval_common` preserves every set expression. No historical guard is
removed. `Trace.admissible_projection`, `constant_admissible` and
`constant_snapshot` retain their exact statements and assumptions.

[`StructuralSnapshot`](../Clafer/Behavioral/StructuralSnapshot.lean) supplies a
separate richer live projection. Its `snapshot_groups`, `snapshot_heads`,
`snapshot_assignments` and `snapshot_targets` preserve full inherited child unions
and reference observations. It does not claim old `StructuralSatisfies` outside
the historical common domain. Behavioral public imports remain independent of
Compile and Verification; the owning `Semantics.Groups` predicate is shared.

## Aggregate abstract multiplicity extension

The separately composed **abstract-multiplicity/v1** profile uses
[`AbstractMultiplicity`](../Clafer/Behavioral/AbstractMultiplicity.lean) to add
source-authored global counts for parentless abstracts at every state. Its
source projection reuses existing nested multiplicity and retains ordinary
effective bounds, groups, keys and parent maps. The
[aggregate contract](abstract-multiplicity.md) states the static meaning,
cardinality/snapshot bridges and specialization limits. Historical `Core`,
`Valid`, `valid_iff_common` and importer admission remain unchanged.

## Distinguishing cases

The fully admitted [structural fixtures](../Clafer/Behavioral/StructuralExamples.lean)
cover nested abstract Port under concrete SubSystem, a refined-parent variant,
ordinary speed fields inherited under an abstract type, inherited and redeclared
bag references, two heads at one changing target, and inherited group count two.
They reject duplicate set targets, dead heads, dead targets, conflicting refined
assignments, a group bound of one for two children, and direct authored-abstract
instances. [Concrete inheritance](../Clafer/Behavioral/ConcreteInheritanceExamples.lean)
is separately admitted and shown outside the old static support guard.

The [resolved-binding fixtures](../Clafer/Behavioral/StructuralBindingExamples.lean)
exercise head, parent, dref, target and inclusion maps over an admitted model.
Two target-map links have identical endpoints but distinct intermediate heads;
repeated dref occurrences retain the same link carrier. Current dref observes a
changed target without changing the stored head identity.

The [primitive fixture](../Clafer/Behavioral/PrimitiveExpressionExamples.lean)
admits two reference heads alongside the entire infinite mathematical integer
domain and constructs an actual `IntegerBinding`. `complete_static_agreement`
instantiates the all-constructor theorem on that binding. Capturing a head observes
its new target later; capturing the earlier target set keeps that set. Explicit
sum over the two heads returns six at target three, while a whole-integer-extent
coercion is undefined. Empty minimum remains unequal to a present zero.

The existing guarded disappearance/reappearance and swapped-target witnesses
remain valid through the exact common-fragment bridge. The reference-modifier
interface continues to distinguish heads, head-to-target assignments and target
images: swapping targets can preserve the target set while changing assignments.
`Structural.current` exposes these observations with inherited reference lookup;
`finite_current_targets` requires only a finite observed head fiber.

## Captured static atoms and partial temporal composition

`CapturedStatic.capture` constructs a singleton-compatible captured environment
from any static environment. `agrees` and `defined_iff` prove equality with the
unchanged static evaluator for all constructors, including relations, joins,
widening, Boolean operations, quantifiers and strict extraction, assuming live
this. `admissible_push` keeps runtime membership obligations explicit.
`StructuralBinding.Resolution` supplies the current-time maps: declared roles
cover ordinary typed parent navigation, while heterogeneous abstract-parent
navigation uses the ambient `SetExpr.parent` relation or an explicitly justified
specialized resolution. Absence does not rebind stored values; standalone this
is live-filtered, while direct this-parent navigation starts at the retained
identity and requires only a live fixed parent.

The [reviewed partial-domain rule](https://github.com/kbak/clafer-semantics/issues/126#issuecomment-6687520296)
extends the accepted mathematical arithmetic. `PartialObservation` returns
`Option Prop` and `Option (Set U)`. `Formula.Defined` requires:

- Every Boolean operand, including both conditional branches, defined.
- A defined quantifier domain and a defined body for every member, for all five
  quantifier forms; a let body receives the whole evaluated set.
- For next, a defined body at the next state if its actual parent is present.
- For eventually/always/until/weak-until, defined operands at every state in the
  remaining uninterrupted parent lifetime. Until's left operand is checked before
  cancellation even if its right operand could have succeeded earlier.
- For initially/finally, a defined body only when the start/end anchor triggers.

`Satisfies` conjoins this domain with the already accepted signed denotation.
Missing observations may be completed arbitrarily internally;
`raw_extension_agrees` and `extension_agrees` prove both meanings independent of
that completion on the domain. `undefined_neither` prevents either polarity for
an undefined formula. This does not change T2's ability to satisfy both signs of
a defined temporal obligation after cancellation. `total_defined`/`total_agrees`
recover the entire old total-observation language.

`StaticObservation.signed_atom_agrees` gives exact partial static-atom agreement
under the captured-environment hypotheses. `satisfies_iff_lowered` reuses signed
normalization/lowering while retaining the *original* definedness judgment.
It does not assert that arbitrary normalization or Boolean simplification may
erase an undefined operand. The [partial witnesses](../Clafer/Behavioral/PartialExamples.lean)
cover strict branches, every quantified member, empty domains, cancellation,
reappearance, absent attachments, inactive anchors and undefined arithmetic.

## Integer-set conversion

The [reviewed D3 conversion](https://github.com/kbak/clafer-semantics/issues/126#issuecomment-6685233729)
uses the sum of a finite observed integer set for an arithmetic operand. An absent
optional numeric clafer contributes zero in arithmetic. Presence and relational
equality still operate on the original collection: the empty set is not `{0}`.
This convention is shared by the pinned Alloy generator's arithmetic functions
and Choco's `AstCompiler.asInt`. It sums distinct targets; explicit `sum`/`product`
over reference heads is a separate occurrence-sensitive operation.

[`IntegerObservation.coerce`](../Clafer/Behavioral/IntegerObservation.lean) is
defined exactly when its observation is finite and entirely in the supplied
`IntegerRealization.domain`. `coerce_empty` gives zero; `coerce_singleton` gives
the encoded integer. `agrees_with_extract` proves agreement on the entire defined
domain of historical singleton extraction. `operand` propagates a missing
expression result; it does not confuse that result with a defined empty set.
Infinite or noninteger observations remain undefined, and the arbitrary
off-domain decoder is never used. The
[witnesses](../Clafer/Behavioral/IntegerObservationExamples.lean) distinguish
absence from a present zero, check multiple distinct values and duplicate targets,
reject infinite/noninteger observations, and retain arbitrary mathematical `Int`.

The historical `IntegerRealization.extract`, `Expr.integerOf`, static denotation
and their requirements remain unchanged. The behavioral conversion is an explicit
additional interface. The resolved `PrimitiveExpression` grammar composes it with arithmetic,
extrema and occurrence-indexed folds; `PartialObservation.primitives` supplies
the guarded temporal adapter.

## Mathematical arithmetic

The [reviewed scalar rule](https://github.com/kbak/clafer-semantics/issues/126#issuecomment-6685442865)
uses mathematical integers, division truncating toward zero, and the corresponding
signed remainder. Both division and remainder are undefined at a zero divisor,
including `0/0` and `0%0`. Undefined operands propagate. Thus an absent optional
number can contribute zero to addition or as a numerator, but makes a denominator
zero and the resulting division undefined. No source operation wraps at a backend
bit width or at the machine integer limit.

[`Arithmetic`](../Clafer/Behavioral/Arithmetic.lean) defines `Binary.apply`,
strict `Binary.eval`, and `negate`. `defined_iff` gives the exact domain;
`division_remainder` proves `b*q+r=a` for defined quotient and remainder.
`static_arithmetic_agrees` preserves historical scalar addition/subtraction.
The [witnesses](../Clafer/Behavioral/ArithmeticExamples.lean) cover signed division
and remainder, all zero-divisor cases, absence in either operand position,
propagation through multiplication by zero, and values beyond 32-bit range.

The [backend audit](https://github.com/kbak/clafer-semantics/issues/126#issuecomment-6685412556)
shows why these are explicit source choices. Alloy 6.2.0 admits bitvector
wraparound and total zero-divisor results by default; its `--nooverflow` mode
rejects the tested zero-divisor and overflowing witnesses. The pinned Choco
backend rejects constant `5/0` but simplifies `0/0` to zero before checking the
divisor. It does not wrap at the modeled Alloy bit width, but some Java constant
calculations wrap at 32 bits. Neither behavior is forced by model checking.
Encoding correspondence must state finite-observation, nonzero-divisor
and sufficient-range assumptions, including intermediate expressions. These
probes compare specific pinned implementations; they are not a general
backend-correctness proof. Pins and source hashes are in the [source ledger](sources.md#behavioral-arithmetic-comparison).

## Aggregates and extrema

The [reviewed empty-extrema rule](https://github.com/kbak/clafer-semantics/issues/126#issuecomment-6685652746)
preserves a defined empty result for `min`/`max` of an empty integer collection.
Applying arithmetic conversion to that result gives zero; relational equality
with `{0}` remains false. A finite nonempty integer observation selects its unique
minimum/maximum object. Infinite or noninteger inputs are undefined.

[`Aggregate.Extreme.select`](../Clafer/Behavioral/Aggregate.lean) implements these
selectors; `select_defined_iff`, `select_subset`, `select_singleton`, `select_empty`
and `empty_extreme_operand` prove their domain, observed-object and conversion
properties. The same module supplies `Fold.eval` for explicit sums/products over
occurrence indices. It requires finitely many indices and a defined integer value
at each one, with empty identities zero and one respectively. Two heads pointing
to 3 sum to 6 and multiply to 9; implicit coercion of their distinct target set
`{3}` gives 3. `fold_defined_iff`, `fold_missing` and `fold_infinite` retain these
boundaries. The [examples](../Clafer/Behavioral/AggregateExamples.lean) check these
cases and positive/negative extrema, missing values and invalid observations.

The occurrence-indexed interface leaves frontend construction explicit. The pinned
compiler splits syntactic union operands before explicit aggregation; overlapping
operands can therefore contribute repeatedly. Agreement with a deduplicated union
requires disjointness, or the frontend must retain separate operand occurrences.
Neither the selector nor the fold makes the whole primitive domain finite.

### Filtered comprehension aggregates and lowering boundaries

[`FilteredAggregate`](../Clafer/Behavioral/FilteredAggregate.lean) extends
occurrence-indexed folds with filtered comprehension aggregates
`sum v : D where P(v) | e(v)` and `product v : D where P(v) | e(v)` via
`Aggregate.Fold.evalFiltered` without altering existing `IntegerExpr` inductives.
The [filtered-aggregate formalization issue](https://github.com/kbak/clafer-semantics/issues/441)
and the [ChocoSolver filtered-comprehension design](https://github.com/gsdlab/chocosolver/issues/198)
motivate these exact [D3](#captured-static-atoms-and-partial-temporal-composition)
definedness and lowering boundaries:

- **Domain and filter strictness:** `foldFiltered_defined_iff` requires a finite
  domain `S` (`S.Finite`) and a defined filter `pred x` on every `x ∈ S`
  ([D3](#captured-static-atoms-and-partial-temporal-composition) strict filter
  definedness). `filter_missing_invalidates_fold` shows that an undefined filter
  on any domain element invalidates the entire aggregate even when every body
  value is `some 0`; `foldFiltered_infinite` rejects an infinite domain even
  when the filter selects a finite subset.
- **Non-strict body on unselected elements:** body definedness `(value x).isSome`
  is required only on selected members (`pred x = some True`). Empty selected
  sets evaluate to `Fold.identity` (`0` for `sum`, `1` for `product`) via
  `foldFiltered_empty_selected`, even when unselected members have missing bodies.
- **Exact guarded-term lowering:** `foldFiltered_eq_guarded_sum` proves
  unconditional equality with `Fold.eval S (fun x => guardedTerm op (pred x) (value x))`
  across both `sum` and `product`, finite and infinite domains, undefined filters,
  and missing unselected bodies. `guardedTerm` is strict in the filter predicate
  and short-circuits to `some op.identity` without evaluating `v` when `¬ P`.
- **Naive [D3](#captured-static-atoms-and-partial-temporal-composition)-strict `ite` boundary:**
  `strictIteTerm` models lowering to Clafer's
  [D3](#captured-static-atoms-and-partial-temporal-composition)-strict conditional
  `if P then v else identity`, which requires both `P` and `v` defined.
  `foldFiltered_eq_strictIte_of_total` proves exact agreement when `value` is
  total on `S`; `strictIte_missing_of_any_none` and the VM-packing counterexample
  `strictIte_unsound_on_unselected_missing` in
  [`FilteredAggregateExamples`](../Clafer/Behavioral/FilteredAggregateExamples.lean)
  prove naive strict-`ite` lowering unsound whenever an unselected element's body
  yields `none`—for example, an absent optional attribute under strict singleton
  extraction (`IntegerExpr.extract`, as opposed to
  [D3](#captured-static-atoms-and-partial-temporal-composition) empty-to-zero
  `IntegerExpr.coerce`) or a partial expression such as division by zero.
- **Inverted set-reference equivalence:** `foldFiltered_eq_inverse_setRef` and
  `foldFiltered_eq_inverse_setRef_heads` prove exact equivalence with folding over
  an inverted set-reference `hosted -> VM *` whenever the target map is injective
  on the parent's head fiber (`Set.InjOn`) and covers `{v ∈ VM | host v = s}`.
  `structural_setRef_heads_injOn` derives injectivity directly from `Structural.Keys`
  for `.referenceSet`; `bag_reference_double_counts_witness` demonstrates why
  dropping set uniqueness (bag references `->>`) double-counts repeated targets.
- **Temporal `PrimitiveExpression` bridge and raw value-barrier filters:**
  `evalComprehension` lifts `Fold.evalFiltered` over `CollectionExpr` domains,
  `Formula` filters (via completion-independent `formulaObservation`), and
  `IntegerExpr` bodies at any trace state `t`. Comprehension filters evaluate raw
  value-barrier truth (`Formula.raw`) guarded by strict `Formula.Defined`,
  matching `Initializers.Transport.condition` and `one`/`lone` counting barriers:
  `formulaObservation_raw_not`, `foldFiltered_partition_add`, and
  `evalComprehension_partition_add` preserve classical filter complementation and
  partition additivity even under
  [T2 parent-lifetime cancellation](behavioral-formulas.md#attachment-and-cancellation),
  while `formulaObservation_temporalFree_satisfies_iff` recovers positive signed
  `Formula.Satisfies` on temporal-free filters. The bridge proves
  `evalComprehension_defined_iff`, `evalComprehension_eq_guarded_fold`,
  `evalComprehension_extension_agrees`, `evalComprehension_structural_finite_ref`,
  and `evalComprehension_structural_inverse_setRef`, alongside admitted-trace
  division-by-zero and cancellation-complementation witnesses in
  [`FilteredAggregateExamples`](../Clafer/Behavioral/FilteredAggregateExamples.lean).

## Finite-domain set-intersection lowering, clique covers and monotonic lookups

[`FiniteSetIntersection`](../Clafer/Behavioral/FiniteSetIntersection.lean) formalizes
three finite-domain lowering and search-pruning rules for set-intersection
cardinalities, disjoint set cliques and monotonic lookup tables, tracked in the
[finite-domain set-intersection formalization issue](https://github.com/kbak/clafer-semantics/issues/447)
for the [Choco solver finite-set encoding](https://github.com/gsdlab/chocosolver/issues/194):

- **Finite-domain set-intersection PB indicator lowering:** Given a finite domain
  `D : Finset U` covering `A ∩ B` (in particular `BothCoveredBy D A B`, i.e.,
  `A ⊆ D ∧ B ⊆ D`), Boolean membership indicators `inA`, `inB`, `both := inA && inB`
  (`IndicatorModel`) and their pseudo-Boolean sum `pbCount D (inInter A B)` equal
  `(A ∩ B).ncard`, `(A ∩ B).encard`, `Finset.card` and `Clafer.Constraints.finiteCard (A ∩ B)`.
  `cardOp_inter_iff_pbCount` and `cardOp_inter_iff_indicatorSum` prove exact agreement for
  all six operators `{≤, <, ≥, >, =, ≠}` across arbitrary `Int` thresholds `k` (including
  `k < 0`, `k = 0` and `k > D.card`). `no_inter_iff_pb` / `no_inter_iff_twoSat` lower
  `no (A ∩ B)` to 2-SAT exclusion clauses `!inA[i] ∨ !inB[i]`; under domain coverage,
  `some_inter_iff_pb` / `some_inter_iff_pbCount_ge_one`,
  `subsingleton_inter_iff_pbCount_le_one` (via domain-restricted `lone_inter_iff_pb`) and
  `unique_inter_iff_pbCount_eq_one` (via domain-restricted `one_inter_iff_pb`) lower
  `some`, `lone` and `one` to `pbCount ≥ 1`, pairwise at-most-one (`pbCount ≤ 1`) and
  unique membership (`pbCount = 1`).
  Lifting to `Option (Set U)` via `partialInterCard` and `guardedPbInterCard` preserves
  adopted [D3](behavioral-profile.md#decisions-requiring-contract-review) strict
  definedness (`partialInterCard_eq_guardedPb_of_covered`, bridged directly
  to `PartialObservation.primitives` by `prim_inter_le_satisfies_iff_pbCount` and
  `prim_inter_le_undefined_neither`): an undefined operand stays `none` (failing
  `Formula.Satisfies` in both polarities rather than yielding `True`), and for finite
  `A ∩ B` (whereas infinite `A ∩ B` leaves `finiteCard` undefined), any uncovered
  element `x₀ ∈ A ∩ B` with `x₀ ∉ D` strictly undercounts `#(A ∩ B)`
  (`pbCount_undercounts_of_uncovered`).
- **Exact disjoint clique-cover bounds:** For pairwise-disjoint finite subsets
  `S : Fin m → Finset U` inside `D` with exact cardinalities `c i` (or lower bounds
  `lo i ≤ (S i).card`), `disjoint_clique_sum_le_card` and
  `disjoint_clique_lower_sum_le_card` derive `∑ i, c i ≤ D.card` (making `∑ i, c i > D.card`
  unsatisfiable by `disjoint_clique_unsat_of_sum_gt`). At exact saturation
  `∑ i, c i = D.card`, `disjoint_clique_biUnion_eq_domain`, `disjoint_clique_exact_cover`
  and `disjoint_clique_exact_unique_cover` prove that every element of `D` belongs to a
  unique `S i`; under lower bounds `∑ i, lo i = D.card`, `disjoint_clique_lower_exact_tight`
  additionally pins every `(S i).card = lo i`. `pairwise_disjoint_of_pbCount_zero` bridges
  pairwise `no (S i ∩ S j)` PB clauses directly to the `Pairwise Disjoint` hypothesis.
- **Strictly monotonic lookup comparison rewrites:** On any linearly ordered key domain,
  `strictMonoOn_cardOp_iff` preserves all six comparisons `{<, ≤, =, ≠, >, ≥}` under
  `StrictMonoOn f D`, and `strictAntiOn_cardOp_iff` flips `< ↔ >` and `≤ ↔ ≥` while
  preserving `=` and `≠` under `StrictAntiOn f D`, with [D3](behavioral-profile.md#decisions-requiring-contract-review) partial lifting
  (`partial_strictMonoOn_cardOp_eq`, `partial_strictAntiOn_cardOp_eq`) and an exact
  adjacent-entry criterion on finite tables `Fin n → β` (`strictMono_fin_iff_adjacent`,
  `strictAnti_fin_iff_adjacent`). By contrast, `plateau_breaks_all_cardOps` proves that any
  plateau `a < b` with `f a = f b` inside a merely `MonotoneOn` table breaks all six
  comparison bi-implications.

The [finite-set-intersection witnesses](../Clafer/Behavioral/FiniteSetIntersectionExamples.lean)
and parallel [Bend 2 companion slice](../bend/README.md) check covered PB thresholds,
2-SAT `no`/`some`/`lone`/`one`, missing-coverage undercounting, [D3](behavioral-profile.md#decisions-requiring-contract-review) undefined `1 / 0`
operands, disjoint clique slack/exact-cover/over-capacity-UNSAT/overlapping-boundary
cases, strictly increasing/decreasing tables, and the non-strict monotonic plateau
counterexample `![5, 5, 10]`. Backend encoding soundness still requires discharging
domain coverage, operand definedness, clique disjointness and strict table monotonicity
on the concrete translated IR.

## Candidate initializer equations

The [presence-guard decision](https://github.com/kbak/clafer-semantics/issues/169)
and [collection extension](https://github.com/kbak/clafer-semantics/issues/170)
require an initializer RHS only when its head collection is nonempty. This
applies to the static equations for both `=` and `:=`, and to temporal collection
`:=` at each parent birth. Per-instance `:=` checks each reference head's own
birth. Later additions in the same parent lifetime receive no collection
initialization. A new parent lifetime checks the collection again. These rules
do not waive multiplicities, reference totality or other model constraints.

[`InitializerCandidate`](../Clafer/Behavioral/InitializerCandidate.lean) supplies
independent observation-level equations in `Initializers.Candidate`. For known
head and target sets `H` and `T`, and a partial RHS observation `r`, the equation is
`H.Nonempty → r = some T`. This is a declaration guard outside object-language
Boolean evaluation. `none` remains undefined; `some ∅` is a defined empty set.
Empty heads satisfy the guard with either observation. Nonempty valid reference
heads have a nonempty target image, so they satisfy neither an undefined RHS
nor equality with the empty target set.

`collection_constant_iff` equates the parent-birth rule and the every-live rule
with the static guarded equation. Its hypotheses separately fix live identities,
applicable contexts, head sets, target sets and partial RHS observations across
time. RHS stability permits `none`; it does not assume the desired definedness.
`single_constant_iff` gives the corresponding result for the singleton target of
each head. The clock argument is `starts_constant_live`: under constant live
membership, exactly the live identities are born, at time zero only. Unused
identities can remain absent. `structural_collection_iff` specializes the result
to the existing `StaticCorrespondence.constant` embedding, whose structural
validity retains the independent hypotheses of `constant_valid`.

`primitive_equation_iff` identifies the equation with existing strict primitive
equality when the left target observation is defined, without assuming RHS
definedness. `guarded_primitive_iff` places that equality inside the declaration
guard. `old_constant_rejects_undefined` shows why the existing Boolean presence
implication cannot implement this extension: its RHS must be defined even with
no heads. General Boolean implication keeps that strict domain.

The [candidate witnesses](../Clafer/Behavioral/InitializerCandidateExamples.lean)
check defined-empty versus undefined RHSs, matching and mismatching values,
undefinedness before a late birth and after a valid birth, and failure at a new
birth with a different target. A parent that survives while its initially empty
collection gains heads demonstrates the timing difference: collection `:=`
permits an undefined RHS throughout; every-live equality and per-instance birth
initialization reject the relevant nonempty observations. The snapshot witnesses
retain structural-validity proofs and exact head/target observations. A separate
expression-level counterexample evaluates actual division by zero and contrasts
the declaration guard with the historical strict implication.

The production [initializer contract](behavioral-initializers.md) composes these
equations with classification, original-context transport and structural/static
bridges. Primitive observations are stable on the canonical constant embedding;
full temporal value conditions retain their separate stability requirements.
Neither the candidate equations nor production semantic elaboration establish a
frontend name-resolution or Haskell/Alloy preservation theorem.

## Source dispositions and downstream obligations

| Source item | Disposition |
| --- | --- |
| S1/S2/T10 | Retain adopted numeric/keyword child defaults and inherited opt policy; effective elaboration remains C6. |
| S3/S4/T11 | Enforce the effective group on each authored ordinary declaration over own/inherited child heads; abstract group annotations are inherited templates. Bag heads count separately. |
| S5 | An unreachable lower group bound gives an empty source context. Any compiler rejection is a frontend restriction, not a changed source predicate. |
| S6 | Admit nested authored abstracts under concrete parents and parent refinement; preserve identity and actual parent in inherited views. |
| S7 | Root is a permanent source identity. Parent navigation follows fixed actual parents, including parentless abstract views. Pinned static backend restrictions on root expressions/mixed abstract variables stay explicit in C6 comparison. |
| S8/S9 | Frontends resolve names and insert implicit dref exactly once. Typed support maps and ambient current observations implement the resulting head/target views; name-search order remains with the separate resolution decision. |
| S10 | Keep source-permitted concrete supers. Do not import the pinned compiler's abstract-super-only restriction into source validity. |
| S11 | Use the adopted mathematical integer and partial arithmetic rules above. Other numeric types are outside the accepted profile; finite encoding ranges remain compiler obligations. |
| T8 | Supply inherited heads, assignments and target images; S5 owns final/finalref/finaltarget predicates. |
| B32/D4 | Adopt classified hard `:=` and every-live `=` with declaration-level presence guards; retain the strict historical API in `Legacy`. |

The [original initializer disposition](https://github.com/kbak/clafer-semantics/issues/126#issuecomment-6687520296)
is retained in `Initializers.Legacy`, including its strict Boolean implication
and rejection of `:=`. The [current contract](behavioral-initializers.md) adopts
the later reviewed guard and initialization rules. General Boolean implication
remains strict; empty declaration heads impose no RHS definedness obligation.
Defaults, structural validity, assertions and backend preservation remain separate.

The source interfaces above compose with the [surface contract](behavioral-surface.md)
for modifiers, transitions and patterns. The compiler owns parsing, name resolution, implicit
views, initializer diagnostics and elaboration preservation; C8 owns bounded
arithmetic/reference encoding correspondence. The [qualification contract](behavioral-qualification.md)
preserves the partial domain as well as signed truth in finite composition.
No backend correctness or complete behavioral implementation follows from structural
compatibility alone.

Covers:
- `req~behavioral-profile~1`
- `req~behavioral-structural-boundary~1`
- `req~behavioral-structural-compatibility~1`
- `req~behavioral-reference-atoms~1`
