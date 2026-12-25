# Unbounded behavioral verification and k-induction

This contract specifies the formal foundation for SMV-style k-induction over
Clafer's infinite-trace behavioral semantics. It lives alongside the
[finite lasso checker](behavioral-verification.md) under `Clafer/Behavioral`,
preserving the pure source entry point `Clafer.Behavioral` without importing
verification modules.

Existing source meanings—infinite traces ([behavioral-traces.md](behavioral-traces.md)),
signed normalization and T2 parent-lifetime cancellation ([behavioral-formulas.md](behavioral-formulas.md)),
past operators ([behavioral-past.md](behavioral-past.md)), strict partial
definedness ([behavioral-qualification.md](behavioral-qualification.md)) and
D1 `let`-capture—are unchanged. Nothing in this contract weakens or alters
current static or behavioral semantics.

## Scope and backwards-compatibility contract

Finite lasso checking searches ultimately periodic traces up to a trace-length
bound `tl`, so an absence of counterexamples holds only within that bound and
models with strictly diverging primitive data (such as an unbounded counter
`x := 0`, `x' = x + 1`) have no lasso of any length. Unbounded safety
verification replaces the trace-length bound with inductive proof over all
infinite traces (`Nat → State`) while keeping non-primitive identity scopes
explicit and primitive domains unbounded:

| Dimension | Contract |
| --- | --- |
| Time | Unbounded (`t : Nat`), including non-lasso infinite traces |
| Identity universe | Fixed identity pool `ids : Identities (Fin k) U` with optional per-declaration T1 trace-wide scopes (`Fin k → Option Nat`, `WithinScope`); non-primitive declarations finitely scoped (`some n`) |
| Primitive domains | Explicitly unbounded (`none` via `PrimitiveUnbounded` / `userScopes`), permitting arbitrary finite or infinite carriers (e.g. mathematical `Int`, `Real`, `Decimal`, `String`) |
| Primary target | Safety assertions (`SafetySpec`), strict definedness checks (`Formula.Defined`), unbounded scenario impossibility (`NoInitPath`), and finite-quotient full-LTL assertions via generalized Büchi `l2s` |
| Model base and constraints | `Structural.Valid`, effective shallow modifiers (`Modifiers.Holds`), T1 scopes (`WithinScope`), and state-local partial constraints compiled into 1-step Pnueli–Zaks temporal testers (`compileCore`, `compileModelSystem`); dropping Büchi fairness yields a sound over-approximation, and unfair runs are exact for `Core` formulas in `IsPositiveSafety` |

## Transition systems and k-induction

[`TransitionSystem.lean`](../Clafer/Behavioral/TransitionSystem.lean) defines
symbolic transition systems `System S` (`init : S → Prop`, `trans : S → S → Prop`)
over an arbitrary (possibly infinite) state type `S`:

- `IsRun` defines infinite executions `σ : Nat → S`; `Invariant P` holds on
  every state of every infinite run, whereas `ReachInvariant P` holds on every
  finitely reachable state (including dead ends).
- `BaseHolds P k` requires every initial path of length `< k` to satisfy `P`.
- `SimpleStepObs obs P k` is the inductive step at depth `k` with loop-free
  paths over `0 .. k` up to an observational congruence `obs : S → O`
  (`ObsCongruence`), with exact-state `SimpleStepHolds` (`obs = id`) and plain
  `StepHolds` as special cases. Observational congruence permits SMT backends
  to canonicalize unobservable state components—notably absent-slot reference
  values—without losing soundness or finite-quotient completeness.
- `shortest_violation_simple` and `kInduction_obs_sound` prove soundness on
  arbitrary (possibly infinite) state spaces: any shortest reachable path to
  `¬ P` is observationally loop-free, so passing `BaseHolds` and
  `SimpleStepObs` proves `ReachInvariant P` and `Invariant P`.
- `kInduction_strengthened` justifies simultaneous / lemma-strengthened
  k-induction; `Refines.invariant` justifies sound over-approximation.
- `kInduction_obs_complete` and `kInduction_complete` prove completeness
  whenever the observable quotient `O` (or `S`) is finite (`k ≤ Fintype.card O`).
- `extendDet` adds deterministic 1-step monitors or history latches while
  conservatively preserving runs, `HasSuffix` and `LeftTotal`.
- `NoInitPath k` states that no initial path of length `k` exists.
  `noRun_of_noInitPath` proves absence of infinite runs from `NoInitPath k`
  (even when `init` and shorter prefixes `< k` are satisfiable), and
  `finite_noRun_iff_noInitPath` proves completeness (`k ≤ Fintype.card S`) on
  finite state spaces.
- **Generalized Büchi `l2s` product:** `IsFairRun`, `FairObsCongruence`, and
  `HasFairViolatingLasso` lift Biere's liveness-to-safety reduction to arbitrary
  finite Büchi fairness families `Fin m → S → Prop` and observational quotients
  `obs : S → O`. `fair_lasso_certifies_fair_counterexample` proves that any
  observationally closed fair violating lasso unrolls into a genuine fair
  infinite run (valid on arbitrary, possibly infinite state spaces), while
  `finite_buchi_l2s_sound` proves that ruling out fair violating lassos proves
  fair safety whenever `[Fintype O]`. `L2SState`, `l2sSystem`, `l2sBad`, and
  `l2sObs` formalize the product machine (`saved`, `savedObs`, `seenViol`,
  `seenFair`), with exact reachability equivalence
  (`l2sSystem_reachable_bad_iff_fairLasso`), observational congruence
  (`l2sSystem_obsCongruence`), refutation soundness
  (`l2sSystem_bad_certifies_fair_counterexample`), finite-state proof soundness
  (`finite_l2sSystem_proves_fair_safety`), and direct k-induction proof
  soundness (`finite_l2sSystem_kInduction_proves_fair_safety`).
- **Invariant / lemma strengthening for generalized Büchi `l2s`:**
  `System.restrict`, `FairInvariant`, `l2sSavedOk`, and `l2sSystemStrengthened`
  strengthen `l2sSystem` by restricting both current states (`ts.restrict L`)
  and frozen loop-entry snapshots (`l2sSavedOk obs L`) to states satisfying a
  proved invariant or lemma `L` (e.g., Houdini/Spacer 1-inductive invariants,
  `ReachInvariant`, `Invariant`, or previously proved fair-safety assertions
  via `fairInvariant_of_finite_l2s`). `restrict_isFairRun_iff` proves exact
  fair-run preservation whenever `ts.FairInvariant fair L`;
  `restrict_obsCongruence`, `restrict_fairObsCongruence`, and
  `l2sSystemStrengthened_obsCongruence` prove that `obs`-respecting lemmas
  preserve observational congruence; `l2sSystemStrengthened_reachable_iff`
  proves `l2sSavedOk` preserves the exact reachable set of
  `(ts.restrict L).l2sSystem`; `finite_l2sSystem_strengthened_proves_fair_safety`
  and `finite_l2sSystem_strengthened_kInduction_proves_fair_safety` prove
  finite-quotient fair-safety soundness; and
  `l2sSystem_strengthened_bad_certifies_fair_counterexample` (plus
  `l2sSystem_strengthened_bad_certifies_restricted_fair_counterexample` when
  `L` respects `obs`) certifies genuine fair counterexamples on arbitrary
  state spaces without assuming `L` is an invariant.
- **Unbounded fair-run feasibility and `l2s` emptiness (`HAS_RUN` / `NO_RUN`):**
  `HasFairRun` and `HasFairLasso` formalize unbounded model feasibility.
  Setting `viol := fun _ => True` (matching `assertion == null` /
  `assert [ 1 = 0 ]`) yields exact lasso reachability
  (`l2sSystem_emptiness_reachable_bad_iff`,
  `l2sSystem_emptiness_reachable_bad_iff_hasFairLasso`,
  `l2sSystem_reachable_bad_iff_emptiness_of_always_viol`), arbitrary-state-space
  `HAS_RUN` certification (`l2sSystem_emptiness_certifies_hasFairRun`,
  `l2sSystem_strengthened_emptiness_certifies_hasFairRun`), finite-quotient
  `NO_RUN` soundness (`finite_l2sSystem_emptiness_proves_noFairRun`,
  `finite_l2sSystem_emptiness_kInduction_proves_noFairRun`,
  `finite_l2sSystem_strengthened_emptiness_proves_noFairRun`), and exact
  finite-quotient equivalence (`finite_l2sSystem_emptiness_iff_noFairRun`).
- **Captured-`previous` 1-step Markov history extension:** `PrevState O S`,
  `prevObs`, and `prevHistorySystem` extend a transition system with the
  observable predecessor state (`Option O`, representing `(hasPrev, prevObs)`).
  `prevHistorySystem_isRun_iff` and `prevHistorySystem_run_prev_eq` prove exact
  run equivalence; `prevHistorySystem_obsCongruence` and
  `prevHistorySystem_fairObsCongruence` prove that including `(hasPrev, prevObs)`
  in state equality restores `ObsCongruence` and `FairObsCongruence` (preventing
  unsound simple-path pruning when a constraint mixes `let`/quantifier captures
  with `previous`); `prevHistorySystem_lasso_loop_ge_one` proves that closing
  `prevObs` on an init-anchored lasso forces `loop ≥ 1` and predecessor
  agreement.
- **Captured-`next` registered 1-step edge latch:** `edgeLatchSystem` and
  `edgeLatchObs` add a Boolean 1-step latch `v = true ↔ edge s s'` with zero
  Büchi fairness (`edgeLatchSystem_isRun_iff`, `edgeLatchSystem_lift`),
  preserving `ObsCongruence` and `FairObsCongruence`
  (`edgeLatchSystem_obsCongruence`, `edgeLatchSystem_fairObsCongruence`).
  `edgeLatchSystem_lasso_boundary` and `edgeLatchSystem_nestedNext_lasso_boundary`
  prove that registering captured-`next` latches in the observable state fixes
  terminal boundary values across loop closure even when composed under outer
  `X`, `F`, `G`, or `historically`.

### Counterexample certification and dead ends

Unlike imperative SMV transition systems, declarative Clafer models can have
dead-end states (for example `[ c => X false ]`) or model-level liveness
constraints (`brewing -->> ready`, `[ F done ]`). A finite BMC prefix
`p 0, …, p k` violating `P` refutes `ReachInvariant P`, not automatically
`Invariant P`:

- `bmc_counterexample_of_suffix` certifies an actual infinite-run counterexample
  from a BMC prefix plus any infinite suffix `HasSuffix (p k)`.
- `bmc_refutes_of_reachLeftTotal` supplies that suffix automatically when every
  reachable state has a successor (`ReachLeftTotal`, including non-lasso
  infinite-state systems such as unbounded counters).
- `bmc_refutes_of_lassoSuffix` supplies a suffix from any finite lasso extension
  starting at `p k`.
- Without an established suffix (or exact abstraction of model liveness), a
  solver must treat a finite BMC hit as an unconfirmed prefix rather than a
  certified infinite-trace counterexample.

## Clafer traces, T1 scopes, and shallow modifiers

[`TraceSystem.lean`](../Clafer/Behavioral/TraceSystem.lean) connects Clafer's
infinite traces over a fixed identity pool `ids` to `System`:

- `TraceState C U` packs the time-varying `live` set and `deref` relation under
  fixed `Identities C U`, with bijections `toTrace` and `ofTrace`.
- `traceSystem_isRun_iff` and `structuralSystem_isRun_iff` prove run equivalence
  with `Trace.Valid` (guarded `EffectiveCore`) and `Structural.Valid`
  (`Structural.Core`), respectively.
- Under T1, a declaration scope bounds the **union of distinct identities ever
  live across the entire trace** (`WithinScope`, using `EverLive`), not only
  simultaneous population per state. Scopes have type `Fin k → Option Nat`:
  `some n` enforces `(EverLive m τ d).encard ≤ n`, while `none` leaves
  declaration `d` unbounded.
- `PrimitiveUnbounded` requires `scopes d = none` for every primitive
  declaration (`.primitive p`), and `userScopes` constructs a
  `PrimitiveUnbounded` scope map (`userScopes_primitiveUnbounded`) from finite
  bounds on non-primitive declarations. Bounding a primitive declaration finitely
  rejects structurally valid traces with the full mathematical integer extent
  (kernel-checked on [`PrimitiveExpressionExamples`](../Clafer/Behavioral/PrimitiveExpressionExamples.lean)
  via `primitive_int_fails_finite_scope` and `primitive_int_within_userScopes`).
- `scopedSystem` tracks finitely scoped declarations with a monotone `everAlive`
  history latch (`everAlive₀ = live₀`, `everAlive' = everAlive ∪ live'`,
  invariant `ScopeOk`). `encard_iUnion_le_of_monotone`,
  `scopedSystem_everAlive_eq`, `scopedSystem_projects`, and `scopedSystem_lift`
  prove exact equivalence between the infinitary T1 scope bound across `Nat`
  and the 1-step `everAlive` safety invariant.
- `behavioralSystem` extends `scopedSystem` with a 1-step predecessor `live`
  set (`BehavioralState.prevLive`) to encode effective shallow modifiers
  (`initial` at birth transitions, and `final`/`finalref`/`finaltarget` as
  adjacent 1-step stability checks via `Modifiers.stable_iff_adjacent`).
  `behavioralSystem_projects` and `behavioralSystem_lift` prove exact run
  equivalence with `m.WellFormed ∧ Structural.Valid m τ ∧ Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes`
  over the fixed identity pool `ids`.

### Temporal per-parent capacity bounds and slot-pool restriction under T1 scopes

Because T1 `WithinScope` bounds trace-wide identities (`EverLive`) rather than
simultaneous population per state, a naive per-parent slot allocator gives
every parent slot `scope(d)` candidate child slots (leading to $O(N^3)$ slot
explosion on multi-agent hierarchies). Three dedicated modules—keeping
[`TraceSystem.lean`](../Clafer/Behavioral/TraceSystem.lean) minimal—formalize
per-parent `EverLiveUnder` counting bounds, renaming-based slot-pool
restriction, and single-leaf quotienting:

1. **Per-parent cardinality bounds ([`CapacityBounds.lean`](../Clafer/Behavioral/CapacityBounds.lean)):**
   `EverLiveUnder m τ d p` tracks all `d`-identities ever live under parent `p`
   (pairwise disjoint across distinct parents under T1 fixed-parent identities
   via `everLiveUnder_disjoint`):
   - **Theorem 1 — static `final` under static parent chain:**
     `StaticFinalChain` characterizes declarations whose concrete subtypes have
     a `final` chain back to the permanent synthetic root
     (`staticFinalChain_always_live`). When `d` is effectively `final` under a
     `StaticFinalChain` parent `c`,
     `final_staticParent_everLiveUnder_eq_heads_zero` proves
     `EverLiveUnder d p = heads 0 d p` and `final_staticParent_capacity_le`
     proves `(EverLiveUnder d p).encard ≤ min(scope(d), card.high(d))` on every
     valid trace.
   - **Theorem 2 — pigeonhole bound for mandatory / `initial`-forced children:**
     General initial-parent extraction lemmas
     (`exists_initial_parents_of_lower`, `exists_initial_parents_of_root_lower`,
     `exists_initial_parents_of_staticFinalChain_lower`,
     `exists_initial_parents_of_parent_set`) construct a finite set `P₀` of
     `M` distinct parents live at `t = 0`, each owning at least `l ≥ 1` live
     `d`-children at `t = 0` (via `heads_encard_ge_lower` from `card.low ≥ l`
     or `heads_encard_ge_one_of_initial` from `initial` with `l = 1`).
     `pigeonhole_capacity_le` (and combined wrappers
     `pigeonhole_capacity_le_of_lower_parents`,
     `pigeonhole_capacity_le_of_initial_parents`) then bounds every parent `p`
     to `scope(d) - (M - 1) * l` (and `pigeonhole_capacity_outside_le` bounds
     `p ∉ P₀` to `scope(d) - M * l`), without requiring an extra `M * l ≤ S`
     side hypothesis. At exact saturation (`scope(d) = M`, `l = 1`),
     `pigeonhole_saturated_fixed` and
     `pigeonhole_saturated_fixed_of_lower_parents` prove every `p ∈ P₀` owns
     capacity `1`, every `p ∉ P₀` owns `∅`, and whenever `card.low ≥ 1`
     containment is statically fixed (`p ∈ τ.live t → heads t d p = heads 0 d p`,
     matching non-`var` in Alloy).
2. **Pool-restriction soundness via renaming invariance ([`CapacityPoolRestriction.lean`](../Clafer/Behavioral/CapacityPoolRestriction.lean)):**
   Counting bounds on `EverLiveUnder` alone do not yet show that a smaller
   identity pool yields the same verification results (a trace in a larger pool
   can satisfy the count bound while using identities outside the reduced slot
   allocation). `CapacityPoolRestriction.lean` bridges that gap directly:
   - `CarrierEmbedding (EverAlive τ) ids₁ ids₂` and `transportTrace` transport
     any trace `τ` along a type- and parent-preserving injection on its
     `EverAlive` carrier, preserving `Structural.Valid`, `Modifiers.Holds`,
     `WithinScope`, and any `EmbeddingEquivariantObs` /
     `EmbeddingEquivariantContext` formula (`transportTrace_structuralValid`,
     `transportTrace_modifiersHolds`, `transportTrace_withinScope`,
     `transportTrace_constraint_holds_iff`), instantiated concretely for
     `Observation.sets` (`transportTrace_sets_equivariantObs`,
     `transportTrace_root_context`, `transportTrace_nested_context`).
   - `exists_liveEmbedding_of_perParentCap` constructs a `CarrierEmbedding` from
     any valid trace satisfying per-parent capacity bounds `cap : Fin k → Option Nat`
     into any target pool supplying at least `cap d` slots per parent
     (`HasPerParentSlots`, with `HasUnboundedSlots` for uncapped declarations)
     by recursion on finite containment-tree depth (`HasDepth`).
   - `sets_pool_restriction_asserts_and_possible_iff` and
     `sets_any_pool_equivalence_iff` prove exact `Model.Asserts` and
     `Model.Possible` equivalence between an arbitrary full pool `ids₁` and a
     reduced slot pool `ids₂` for `Observation.sets` constraints, with direct
     corollaries `final_staticParent_pool_restriction_iff` (Theorem 1) and
     `pigeonhole_pool_restriction_iff` (Theorem 2). For
     `PartialObservation.primitives`, the generic transport theorem
     `transportTrace_constraint_holds_iff` applies whenever the embedding
     preserves `IntegerRealization.encode` on primitive declarations (which is
     automatic when primitive domains are left unreduced).
3. **Theorem 3 — single-leaf canonical quotient and syntactic observation bridges ([`LeafQuotient.lean`](../Clafer/Behavioral/LeafQuotient.lean)):**
   `SingleLeaf m d c` covers both `0..1` optional and `1..1` mandatory single
   concrete leaves (`card.high ≤ 1`, no subtypes, no children under any
   supertype, no outgoing or incoming references). Given a canonical
   1-slot-per-parent assignment `LeafCanon`, `collapseLeaf` collapses each
   parent's live `d`-child to `canon.slot p`. It preserves `Structural.Valid`
   including `xor`/`or` groups (`collapseLeaf_structuralValid`), preserves
   `Modifiers.Holds` (`collapseLeaf_modifiersHolds`), weakly shrinks `EverLive`
   on every declaration preserving `WithinScope` (`collapseLeaf_everLive_le`,
   `collapseLeaf_withinScope`), preserves presence, per-parent cardinality, and
   global `#d` (`collapseLeaf_heads_nonempty_iff`,
   `collapseLeaf_heads_encard_eq`, `collapseLeaf_extent_encard_eq`), and
   achieves `SingleSlotCap` (`≤ 1` per parent) and `CanonicalLeaf`.
   - **Positive answer to the shared-scope starvation question:** allocating
     **one canonical slot per parent *plus* retaining the global T1
     `WithinScope` check on `d` is always sound** for leaf-unobservable
     assertions and scenarios—even when `K > S`, where multiple parents contend
     for a smaller shared scope (`leaf_quotient_asserts_and_possible_iff_on`,
     `leaf_quotient_asserts_and_possible_iff`). Because collapsing never
     increases `EverLive d`, shared-scope starvation cannot break equivalence
     while the global scope check is kept. Moreover, whenever
     `scopes c = some K`, `scopes d = some S`, and `K ≤ S`,
     `canonicalLeaf_drop_leaf_scope_iff` proves that the global `everAlive`
     check on `d` is redundant and can be dropped.
   - **Syntactic observation bridges:** rather than stopping at the abstract
     semantic hypothesis `LeafUnobservableObs`, `LeafQuotient.lean` defines
     compiler-checkable syntactic predicates (`LeafFreeSetExpr`,
     `LeafCountableSetExpr`, `LeafUnobservableSetAtom`,
     `LeafUnobservableSetFormula`, `LeafFreeCollectionExpr`,
     `LeafUnobservableIntExpr`, `LeafFreeCollectionList`,
     `LeafUnobservablePrimAtom`, `LeafUnobservablePrimFormula`,
     `LeafFreeAttachment`) covering `some p.d`, `no p.d`, `one p.d`,
     `lone p.d`, `some d`, `no d`, `#(p.d)`, `#d`, arithmetic, and folds over
     leaf-free collections while forbidding `d`-identity equality/subset and
     quantifying/`letSet`-binding `d`. `leafUnobservableObsOn_sets`,
     `leafUnobservableObsOn_primitives`,
     `leaf_quotient_sets_asserts_and_possible_iff`, and
     `leaf_quotient_primitives_asserts_and_possible_iff` prove exact
     `Model.Asserts` and `Model.Possible` equivalence directly for real
     `Observation.sets` and `PartialObservation.primitives` formulas.
     Remaining syntactic gap: `LeafCountableSetExpr` admits direct `extent d`,
     `thisStep (.child d)`, and `nav e (.child d)` (for leaf-free `e`), but
     not compound set operations (`union`/`inter`/`diff`) over `d`-valued
     expressions.
   - **Exact soundness boundaries:** equivalence fails **only** when (A) leaf
     identities are observable or (B) the global `WithinScope` check on `d` is
     dropped with `K > S`. Both boundaries, plus ADS-5 reduced-pool
     equivalence (`ads5_reduced_pool_asserts_and_possible_iff`, collapsing
     306 slots in `Ads5Obj 5 5` to 66 slots in `Ads5Obj 1 1`) and syntactic
     `sets`/`primitives` leaf-quotient witnesses
     (`cap2_leaf_quotient_sets_and_primitives_witness`), are kernel-checked in
     [`CapacityBoundsExamples.lean`](../Clafer/Behavioral/CapacityBoundsExamples.lean):
     `cap2_leaf_collapse_and_identity_observability_boundary` (Boundary A,
     using the concrete identity-observing `Observation.sets` formula
     `obsTwoDistinctWaitsFormula` on `twoWaitTrace`, which holds on
     `twoWaitTrace` yet fails on every `SingleSlotCap` trace) and
     `cap2_drop_global_scope_unsound_when_K_gt_S` (Boundary B, showing
     `overScopeTrace` violates global `WithinScope` when `K = 2 > 1 = S`
     despite satisfying `CanonicalLeaf`).
4. **Static per-parent atom partitioning and temporal first-appearance sibling-slot
   symmetry breaking ([`SymmetryBreaking.lean`](../Clafer/Behavioral/SymmetryBreaking.lean)):**
   Shared `abstract` and `abstract final` child clafers introduce severe
   identity-assignment symmetry across parent blocks and sibling atom pools.
   Building directly on `CarrierEmbedding` / `transportTrace` /
   `EmbeddingEquivariantObs` in `CapacityPoolRestriction.lean`,
   `SymmetryBreaking.lean` proves soundness and completeness (`Asserts` and
   `Possible` equivalence) for two complementary mechanisms:
   - **Mechanism 1 — static per-parent disjoint slicing (`DisjointParentSlices`,
     `DisjointSlicePool`):** assigning disjoint contiguous slices of size
     `blockSize b * H` inside `Fin poolSize` to each static parent block when
     `∑ b, blockSize b * H ≤ poolSize` (`disjointParentSlices_pairwiseDisjoint`,
     `disjointParentSlices_encard`, canonicalizing singleton blocks at `H = 1`
     via `uniformParentSlices_singleton_canonical`, and flattening weighted
     blocks into uniform per-parent `H`-atom sub-slices via `flatBlockIndex`,
     `uniformParentSlices_flatBlockIndex_subset`, and
     `disjointParentSlices_eq_iUnion_uniform`). Whenever every valid trace's
     per-parent `EverLiveUnder` counts fit `≤ H` (discharged directly for
     `final` children under `StaticFinalChain` via
     `final_staticParent_everLiveUnder_eq_heads_zero` +
     `inRange_encard_le_upper`, without requiring a finite global scope
     `scopes d = some S`), `exists_disjointSlice_bijection_of_cap` constructs a
     type- and parent-preserving bijection `π : Equiv.Perm U` and
     `CarrierEmbedding` into the disjoint-slice pool, establishing exact
     `Model.Asserts` and `Model.Possible` equivalence for arbitrary
     `EmbeddingEquivariantObs` (`disjointSlice_equivariant_asserts_and_possible_iff`)
     and concrete `Observation.sets`
     (`disjointSlice_sets_asserts_and_possible_iff`,
     `final_disjointSlice_sets_asserts_and_possible_iff`). The direct
     `slotPerm`-based Mechanism 1 bijection (and its direct corollaries above)
     takes an explicit no-child hypothesis (`∀ x p, sp.idsPart.parent x = some p → p ∉ Set.range sp.atoms`)
     because `slotPerm` fixes all atoms outside `sp.atoms`; `DisjointSlicePool`
     itself imposes no leaf/no-child restriction, so non-leaf `d` with arbitrary
     descendants route through `disjointSlicePool_parent_slots_ge` into
     `HasPerParentSlots` and the containment-depth embedding in
     [`CapacityPoolRestriction.lean`](../Clafer/Behavioral/CapacityPoolRestriction.lean).
   - **Mechanism 2 — pure-future LTL `Releases` first-appearance ordering:**
     defining weak LTL `Releases φ ψ := ∀ t, (∀ j < t, ¬ φ j) → ψ t`
     (proved equivalent to standard disjunctive `Releases`, `Temporal.weakUntil`,
     and `¬ Temporal.strongUntil`, with non-strict absorption
     `releases_and_right_iff : Releases (φ ∧ ψ) ψ ↔ Releases φ ψ`) and
     `firstAppear : Signal → ENat` (`⊤` when never alive, handling reappearance
     after death seamlessly):
     - Single parent (`firstAppearRel_iff`):
       `Releases prevAlive (fun t => currAlive t → prevAlive t) ↔ firstAppear prevAlive ≤ firstAppear currAlive`.
     - Multiple ordered parents with time-invariant tie-breaker `ok`
       (`firstAppearOrderedRel_iff`):
       `Releases (fun t => prevAlive t ∧ (currAlive t → ok)) (fun t => currAlive t → prevAlive t ∧ ok)`
       `↔ (firstAppear prevAlive < firstAppear currAlive) ∨ (firstAppear prevAlive = firstAppear currAlive ∧ (firstAppear currAlive ≠ ⊤ → ok))`.
       By `releases_and_right_iff`, this is also equivalent to the simplified
       form `Releases prevAlive (fun t => currAlive t → prevAlive t ∧ ok)`
       (`firstAppearOrderedRel_iff_simple`), whereas strengthening the LHS to
       unconditional `prevAlive ∧ ok` is strictly stronger and unsound when a
       later-born sibling has a smaller parent (`unconditional_ok_forces_ok`).
       On any `Lasso` unfolding, `firstAppear` and `FirstAppearOrderedRel`
       reduce exactly to the finite `0 .. last` prefix
       (`lasso_firstAppear_eq_prefix`, `lasso_firstAppearOrderedRel_iff_prefix`).
     - Canonical representative existence and model equivalence:
       `exists_sorting_perm`, `exists_perm_firstAppear_1p`,
       `exists_perm_firstAppearOrdered_le` (arbitrary `card.high` with non-strict
       `≤`), and `exists_perm_firstAppearOrdered_lt` (strict `<` under
       `card.high ≤ 1`, bridged from `Structural.Valid` via
       `structuralValid_cardHigh_one_distinct_parents`) construct sorting
       permutations `π : Equiv.Perm (Fin m)` and lift via `permuteIdentities` /
       `slotPerm` / `transportTrace` to exact `Model.Asserts` and `Model.Possible`
       equivalence for arbitrary `EmbeddingEquivariantObs`
       (`symmetryBreaking_equivariant_asserts_and_possible_iff`) and concrete
       `Observation.sets`
       (`singleParent_symmetryBreaking_sets_asserts_and_possible_iff`,
       `multiParent_symmetryBreaking_sets_asserts_and_possible_iff`). As in
       Mechanism 1, single-parent fixed-pool
       `singleParent_symmetryBreaking_sets_asserts_and_possible_iff` assumes
       `slots` have no children in the fixed pool (`hno_child`) so `slotPerm`
       leaves `ids` unchanged (`permuteIdentities ids f = ids`), while arbitrary
       descendants under `d` route through `PermClosedPools` (as in
       `multiParent_symmetryBreaking_sets_asserts_and_possible_iff`), where
       `permuteIdentities` remaps descendant parent pointers along `slotPerm`.
   - **Exact soundness boundaries:** kernel-checked in
     [`SymmetryBreakingExamples.lean`](../Clafer/Behavioral/SymmetryBreakingExamples.lean):
     1. Non-equivariant constraint directly naming sibling `c1` at `t = 0`
        (`boundary1_nonEquivariant_false_unsat`) fails `EmbeddingEquivariantObs`
        and turns a satisfiable scenario into false UNSAT under `FirstAppearRel`;
     2. Cyclic mutual-reference symmetry breaking on a symmetric 2×2
        `Structural.Core` model (`A 2..2 -> B`, `B 2..2 -> A`, equivariant
        `Observation.sets` constraint `no (this.A.B & this)`,
        `boundary2_cyclic_mutual_ref_false_unsat`) is satisfiable unbroken and
        under either single-direction breaker (`A → B` or `B → A`), yet becomes
        false UNSAT when both are applied simultaneously (motivating cycle
        detection via `isBreakableRef`);
     3. `card.high = 2` with strict `<` parent tie-breaking
        (`boundary3_cardHigh2_strict_lt_unsat`) rejects simultaneous birth of
        two siblings under the same parent in every permutation, whereas
        non-strict `≤` stays sound.

## Compositional temporal testers, safety duality, and model verification

The temporal-tester compiler and end-to-end verification theorems are split
across [`TemporalTester.lean`](../Clafer/Behavioral/TemporalTester.lean) and
[`ModelVerification.lean`](../Clafer/Behavioral/ModelVerification.lean):

- **1-step temporal testers (`TemporalTester.lean`):**
  - Past testers (`Previous`, `Since`) are deterministic and exact (`previous_iff`,
    `since_iff`), avoiding bounded-lasso past-history unrolling blowup.
  - Safety future testers (`Next`, `Always`, `WeakUntil`) satisfy 1-step
    expansion laws, greatest-fixpoint soundness (`next_iff`, `always_sound`,
    `weakUntil_sound`), and Büchi-fair exactness (`always_iff_fair`,
    `weakUntil_iff_fair`).
  - Liveness testers (`Eventually`, `StrongUntil`) share the 1-step expansion
    laws, become exact under Büchi fairness `InfOften` (`eventually_iff_fair`,
    `strongUntil_iff_fair`), and soundly relax `StrongUntil` to `WeakUntil` when
    fairness is omitted (`strongUntil_relax_sound`).
- **Compositional `Core` compiler (`CoreTester`, `compileCore`):**
  - `compileCore` translates every constructor of `Core A D n` (atoms including
    `starts`/`ends`, Boolean connectives, `next`/`always`/`weakUntil`/
    `eventually`/`strongUntil`, `previous`/`since`, all five quantifiers
    `all`/`some`/`no`/`one`/`lone`, and `letSet`) over state-local observations
    (`StateLocalObs` / `StateLocalPartialObs`) into a composite 1-step tester
    with Büchi fairness set `fair`. Note that `CoreTester.letSet` indexes one
    sub-tester per subset `X : Set U`, which is finite-variable only when `U`
    is finite; it provides a semantic specification rather than a finite-variable
    encoding for unbounded data (see §3 below).
  - `compileCore_canonical` proves universal Pnueli–Zaks lifting for every
    `Core` formula: every trace admits a fair tester run whose `out` agrees with
    `Core.eval` at every step `t`. Dropping Büchi fairness while retaining all
    1-step tester equations therefore preserves every valid behavior, including
    through non-monotone operators (`not`, `no`, `one`, `lone`).
  - `compileCore_exact_fair` proves exact `↔` equivalence for every `Core`
    formula on fair runs.
  - `compileCore_fairnessFree_empty` and `compileCore_fairnessFree_exact` prove
    that `IsFairnessFree` `Core` formulas emit `fair = ∅` and are exact on every
    unfair 1-step run.
  - `compileCore_positiveSafety_sound` proves that `IsPositiveSafety` `Core`
    formulas (`always`/`weakUntil` positive above `IsPositiveSafety`;
    `not`/`no`/`one`/`lone` over `IsFairnessFree`; no `eventually`/`strongUntil`)
    satisfy `out → Core.eval` on every unfair 1-step run without Büchi fairness.
    Because this predicate is defined on lowered `Core` formulas, surface
    `Formula.weakUntil` (which lowers to a disjunction containing `strongUntil`
    in [`Lowering.lean`](../Clafer/Behavioral/Lowering.lean)) and
    `not`/`no`/`one`/`lone` over `always` (`G`) fall outside the fairness-free
    positive-safety fragment and require fairness for exactness.
- **Fairness dropping vs. syntactic liveness relaxation (`CoreFragments`):**
  - Syntactic replacement (`relaxLiveness`: `F a ↦ truth`, `a U b ↦ a W b`) is
    unsound in non-monotone contexts: on `one x : {a, b} | F p(x)` where only
    `a` ever satisfies `p`, replacing `F p(x)` with `True` changes the
    satisfying count from one to two and removes a valid behavior
    (`one_eventually_syntactic_relax_unsound`).
  - `relaxLiveness_sound_monotone` proves that syntactic relaxation is sound on
    the `IsPositiveMonotone` fragment (where `not`/`no`/`one`/`lone` appear
    only over `IsLivenessFree` subformulas). Outside that fragment, sound
    over-approximation keeps the full 1-step tester equations from `compileCore`
    and drops only the Büchi fairness obligations
    (`one_eventually_drop_fairness_sound`).
- **Past-future safety duality and deterministic assertion compiler (`ModelVerification.lean`):**
  - `SafetyDuality` proves exact equivalences over `Nat` turning safety
    assertion obligations into deterministic past invariants without
    right-boundary prophecy ambiguity: `X` ↔ `Y`, `G` ↔ `O`, `W` ↔ `S`,
    `finally` ↔ `Y`, and T2 parent-bounded `Lifetime.next`, `Lifetime.always` ↔
    `Lifetime.once`, `Lifetime.weakUntil` ↔ guarded `Temporal.since`, plus
    `forall_defined_eventually_iff` and `forall_defined_strongUntil_iff` for
    strict `Formula.Defined`.
  - `compilePastDet` and `compilePastDet_exact` compile every `IsPastOnly`
    `Core` formula into an exact deterministic `DetMonitor` (`extendDet`).
  - `SafetySpec.compile` and `SafetySpec.compile_exact` deterministically
    compile past, `lifetimeNext`, `lifetimeAlways`, `lifetimeWeakUntil`,
    `finallySpec`, `oneStep` (`DetMonitor.ofStep`), and conjunction assertions,
    with exact surface-formula bridges `ofPast_holds_iff`, `ofNext_holds_iff`,
    `ofAlways_holds_iff`, `ofWeakUntil_holds_iff`, `ofFinally_holds_iff`, and
    `ofOneStep_holds_iff` covering strict `Defined` and signed truth together.
  - **1-step relational guarded safety under `let` and quantifiers (`SafetyDuality.IsOneStep`, `CoreFragments.IsOneStep`):**
    `SafetyDuality.IsOneStep` / `IsStateLocal` (with computable `Bool` decision
    procedures `isOneStep` / `isStateLocal` and equivalences `isOneStep_iff` /
    `isStateLocal_iff`) cover arbitrary Boolean connectives (`!`, `&&`, `||`,
    `=>`, `iff`, `xor`, `ite`), nested state-local `let` bindings, and
    quantifiers (`all`, `some`, `no`, `one`, `lone`) over state-local
    subformulas at frame `t` and `X (stateLocal)` subformulas across `(t, t + 1)`
    under the same captured environment and T2 `parentPresent(t + 1)` guard.
    `checkedCore_isOneStep` lowers every `IsOneStep` surface formula into the
    syntactic `CoreFragments.IsOneStep` fragment (also carrying computable
    `isOneStep` / `isStateLocal` checkers). `SafetyDuality.evalCoreOneStep` and
    the direct surface evaluators `evalOneStepDefined`, `evalOneStepRaw`,
    `evalOneStepDenote`, and `evalOneStepSatisfies` (with `evalStateLocal*`
    specialized at `s' := s`) are proved exact by `evalCoreOneStep_iff`,
    `evalOneStepDefined_iff`, `evalOneStepRaw_iff`, `evalOneStepDenote_iff`,
    `evalOneStepSatisfies_iff`, `evalCoreOneStep_checkedCore_iff`, and
    `forall_oneStep_surface_iff_delayed`. Syntactic `SafetySpec.oneStep`
    compiles into `DetMonitor.ofStep` (whose auxiliary state is a `PropBox`
    initialized to `True` and updated to the adjacent-step verdict by `mStep`),
    and `SafetySpec.ofOneStep` + `compiled_behavioral_oneStep_kInduction_asserts`
    yield `Properties.Model.Asserts` on `scopedBehavioralModel` via
    `kInduction_obs_sound` over arbitrary (possibly infinite, e.g., unbounded
    `Int`) state spaces with no `[Fintype]` hypothesis (unlike
    `compiled_behavioral_l2s_asserts`, which requires `[Fintype O]`).
    `StateLocalPartialObs.primitives` (`primitives_toPartial`) connects
    `PartialObservation.primitives` directly to this state-local pipeline.
- **Composed model verification and fixed-pool `Properties.Model` bridges (`ModelVerification.lean`):**
  - `compileModel_soundAbstraction` derives `SoundAbstraction` for
    `compileModelSystem` on arbitrary Clafer model constraints;
    `compileModel_exactAbstraction` derives `ExactAbstraction` when every
    constraint's `checkedCore true` lies in `IsPositiveSafety`.
  - `structuralSystem_exactBase`, `scopedSystem_exactBase`, and
    `behavioralSystem_exactBase` supply concrete `ExactBase` instances directly
    from `TraceSystem` (`Structural.Valid`, `WithinScope`, and
    `Modifiers.Holds`) over a fixed identity pool `ids`.
  - `scopedBehavioralModel` packages the fixed-pool, T1-scoped restriction of
    `Properties.Model.behavioral`. Directly over `scopedBehavioralModel` (with
    no caller-supplied `SoundBase`, `ExactBase`, or `SoundAbstraction`
    hypotheses), `ModelVerification.lean` derives:
    - `compiled_behavioral_kInduction_asserts` yielding `Model.Asserts a`,
    - `compiled_behavioral_bmc_counterexample` yielding `∃ τ, Model.Counterexample a τ`,
    - `compiled_behavioral_scenario_not_possible` yielding `¬ Model.Possible scenario`
      from `NoInitPath depth`,
    - `compiled_behavioral_l2s_asserts` yielding `Model.Asserts a.toConstraint`
      on a finite observable quotient `[Fintype O]` for arbitrary Clafer LTL
      assertions (including liveness and strict `Defined`),
    - `compiled_behavioral_l2s_strengthened_asserts` and
      `compiled_behavioral_l2s_strengthened_by_assertion_asserts` (via
      `stateLocalPred` / `stateLocalPred_iff`) strengthening finite-quotient
      `l2s` with proved system invariants or previously proved state-local
      assertions, plus `compiled_behavioral_l2s_strengthened_counterexample`
      on arbitrary state spaces without requiring `L` to be invariant,
    - `compiled_behavioral_l2s_counterexample` yielding
      `∃ τ, Model.Counterexample a.toConstraint τ` on arbitrary (possibly
      infinite) state spaces,
    - `vacuous_asserts_all` (`¬ m.Possible ∅ → ∀ a, m.Asserts a`),
      `not_possible_empty_iff_asserts_false`,
      `scopedBehavioralModel_not_possible_iff_asserts_false`,
      `scopedBehavioralModel_not_possible_iff_asserts_one_eq_zero`, and
      `compileFairProduct_falseAssertion_reachable_bad_iff_emptiness` /
      `compileFairProduct_falseIntAssertion_reachable_bad_iff_emptiness`
      connecting `l2s` emptiness (`viol := fun _ => True`), model vacuity,
      vacuity transfer to all assertions (including unconfirmed/inconclusive
      ones), and `assert [ !true ]` / `assert [ 1 = 0 ]`,
    - `compiled_behavioral_l2s_emptiness_proves_not_possible` and
      `compiled_behavioral_l2s_strengthened_emptiness_proves_not_possible`
      proving `¬ Model.Possible ∅ ∧ ∀ a, Model.Asserts a` on `[Fintype O]`, and
    - `compiled_behavioral_l2s_feasibility_certifies_possible` certifying
      `Model.Possible ∅` (`HAS_RUN`) from a fair lasso on arbitrary (possibly
      infinite) state spaces.
  - Because `scopedBehavioralModel` fixes one identity pool `ids` and scope map
    `scopes`, these theorems establish properties for all infinite traces within
    that pool and scope assignment rather than quantifying over all possible
    identity pools.
  - Generic hooks (`compiled_kInduction_proves_safety`,
    `compiled_bmc_certifies_counterexample`, `compiled_scenario_impossible`,
    `compiled_l2s_proves_assertion`, `compiled_l2s_certifies_counterexample`,
    `kInduction_proves_assertion`, `kInduction_proves_assertion_split`, and
    `bmc_certifies_counterexample`) remain available for custom base systems
    and trace domains.

### Finite-state `l2s` for fixed-width bitvectors

Because fixed-width bitvectors (`BitVec w`, formalized in
[`BitVector.lean`](../Clafer/Behavioral/BitVector.lean)) carry the canonical
bijection `equivFin : BitVec w ≃ Fin (2 ^ w)` (`instFintypeBitVec`,
`card_bitVec : Fintype.card (BitVec w) = 2 ^ w`), any model whose observable
state combines finite structural/Boolean slots with a finite indexed family of
total or optional fixed-width bitvector registers is intrinsically finite-state.
[`BitVectorVerification.lean`](../Clafer/Behavioral/BitVectorVerification.lean)
formalizes this bridge without importing verification code into the pure
`Clafer.Behavioral` entry point:

- `BitVecObsState Slot widths` (`Slot × ((i : I) → Option (BitVec (widths i)))`)
  and `TotalBitVecObsState Slot widths` (`Slot × ((i : I) → BitVec (widths i))`)
  synthesize `Fintype` automatically (`card_bitVecObsState`,
  `card_totalBitVecObsState`) with no explicit `--minint`/`--maxint` integer
  bound assumptions.
- `bitVecObs_l2sSystem_proves_fair_safety`,
  `totalBitVecObs_l2sSystem_proves_fair_safety`,
  `bitVecObs_l2sSystem_kInduction_proves_fair_safety`, and
  `bitVecObs_compiled_behavioral_l2s_asserts` lift generalized Büchi `l2s` proof
  soundness (`finite_l2sSystem_proves_fair_safety`,
  `compiled_behavioral_l2s_asserts`) directly to bitvector-register observable
  projections.
- `bitVecObs_kInduction_complete`, `bitVecState_noRun_iff_noInitPath`, and
  `totalBitVecState_noRun_iff_noInitPath` lift simple-path k-induction
  completeness and bounded-horizon `NoInitPath` scenario completeness directly to
  finite bitvector state spaces.

## Java-to-Lean correspondence obligations

The Lean 4 modules kernel-check the mathematical soundness of k-induction,
T1 `everAlive` scoping, shallow modifier transitions, compositional temporal
testers, deterministic safety duality, generalized Büchi `l2s`,
captured-`previous` history extension, and captured-`next` registered edge
latches. The following correspondence obligations connect the `clafer-z3` Java
implementation (`chocosolver/z3`) to these theorems and remain outside the Lean
kernel (verified instead via unit, differential, and corpus tests):

| Component (`org.clafer.{z3,alloy}`) | Lean counterpart | Remaining implementation correspondence obligation |
| --- | --- | --- |
| `StructuralEncoder` + `TemporalTester` T1 `everAlive` latches | `structuralSystem_exactBase`, `scopedSystem_exactBase`, `behavioralSystem_exactBase` | Bit-exact lowering of Clafer IR structural rules, effective modifiers, slot allocation, inheritance/reference tables, and monotone `everAlive` cardinality bounds into Z3 formulas. |
| Per-parent temporal slot allocator (`SlotAllocator` / reduced pools) | `final_staticParent_pool_restriction_iff`, `pigeonhole_pool_restriction_iff`, `leaf_quotient_sets_asserts_and_possible_iff`, `leaf_quotient_primitives_asserts_and_possible_iff`, `canonicalLeaf_drop_leaf_scope_iff` | Checking `StaticFinalChain`, initial-parent lower multiplicity, `SingleLeaf`, and syntactic leaf-unobservability predicates on the IR before reducing per-parent slot counts or omitting the global `everAlive` latch when `K ≤ S`; retaining the global `everAlive` latch whenever `K > S` and preserving `IntegerRealization` encodings on primitive declarations. |
| Shared `abstract` / `abstract final` symmetry breaking (`AlloySymmetryBridge`) | `final_disjointSlice_sets_asserts_and_possible_iff`, `firstAppearRel_iff`, `firstAppearOrderedRel_iff`, `firstAppearOrderedRel_iff_simple`, `singleParent_symmetryBreaking_sets_asserts_and_possible_iff`, `multiParent_symmetryBreaking_sets_asserts_and_possible_iff` | Verifying equivariance of user/backend constraints, `StaticFinalChain` + `∑ |block| * cardHigh ≤ |childAtoms|` before Mechanism 1 slicing, `cardHigh ≤ 1` + canonical parent ordering before strict-`<` Mechanism 2 `Releases` predicates, and acyclic reference-graph gating (`isBreakableRef`) to prevent cyclic mutual-reference false UNSAT. |
| `TemporalTester` (`compileFormula`, `fairnessSignals`) | `compileCore_canonical`, `compileCore_exact_fair`, `compileCore_positiveSafety_sound` | Java AST traversal (`Ir.Expr` → Z3 `BoolExpr` latches and T2-guarded Büchi fairness signals) matches `Formula.checkedCore` and `compileCore` on the finite-variable fragment supported by `clafer-z3` (where `letSet` is restricted to finite-set expansion and 1-step captures, unlike Lean's semantic `Set U`-indexed `CoreTester.letSet`). |
| `TemporalTester.sameObservableState` (`hasPrev`, `prevFrame0`) | `prevHistorySystem_obsCongruence`, `prevHistorySystem_lasso_loop_ge_one` | Tracking `usesCapturedPrevious` whenever a non-state-local `previous` occurs and comparing every live observable slot, `everAlive` latch, registered tester latch, and predecessor observation in simple-path and loop-closure formulas. |
| `TemporalTester.compileStepLatch` | `edgeLatchSystem_isRun_iff`, `edgeLatchSystem_lasso_boundary`, `edgeLatchSystem_nestedNext_lasso_boundary` | Routing captured `X` expressions (`let`, symbolic/primitive quantifier, value-level `default`) through registered 1-step truth/definedness latches without unconstrained terminal boundary variables and rejecting unsupported multi-step captures as `INCONCLUSIVE`. |
| `SafetyAssertionCompiler` | `SafetySpec.compile_exact`, `SafetySpec.of*_holds_iff`, `SafetyDuality`, `Formula.extractCommonNext_satisfies_iff`, `Formula.extractNextDepth_satisfies_iff`, `Formula.or_next_iff_implies_next`, `Formula.past_polarity_cover`, `Formula.ite_denote_true_iff_neg_guards`, `Formula.ite_classicalPast_denote_true_iff`, `Formula.ite_initially_overlap_true`, `Formula.frameConstant_letSet_next_satisfies_iff`, `Formula.frameConstant_letSet_always_satisfies_iff`, `frameConstant_letOcc_sound`, `let_dropped_occurrences_sum_boundary`, `let_shadow_leaked_occurrences_boundary` | Deterministic past-monitor lowering for safety truth and strict definedness (`Defined`/`Truth` split, including `alive`-guarded `finally` death transitions), upfront `isStateLocal` gating, common-`X` extraction through Boolean connectives/conditionals only outside `one`/`lone` counting barriers and without crossing mutable `let`/quantifiers/constants, preserving and hygienically shadowing BOTH value bindings and `occurrencesOf` occurrence bags across frame-constant `compileLet` / `compileQuant` bindings, and honoring `initially` `+`/`-` overlap (exact guards `¬ cn → a` and `¬ cp → b`) in `compileConditional`. |
| `KInductionChecker` + `CandidateInvariantSynthesizer` | `kInduction_obs_sound`, `kInduction_strengthened`, `compiled_behavioral_scenario_not_possible`, `bmc_refutes_of_lassoSuffix` | Soundness of Z3 `Solver` `UNSAT` verdicts, Houdini 1-inductive subset filtering (each retained candidate verified 1-inductive before strengthening), simultaneous assertion shrinking, and lasso-certification model reconstruction. |
| `SpacerChcChecker` | `Invariant` / `ReachInvariant` inductive-invariant soundness (`Refines.invariant`) | Exact translation of the 1-step Markov transition system (`init`, `trans`, `bad`) into universally quantified CHC rules for Z3 `Fixedpoint` (`engine=spacer`, `spacer.global=true`), and soundness of Z3 Spacer `UNSAT` proofs. |
| `L2SChecker` (`L2SProduct`, `isProvablyFiniteState`, lemma strengthening, emptiness/feasibility) | `l2sSystem_reachable_bad_iff_fairLasso`, `compiled_behavioral_l2s_asserts`, `compiled_behavioral_l2s_strengthened_asserts`, `compiled_behavioral_l2s_strengthened_by_assertion_asserts`, `compiled_behavioral_l2s_counterexample`, `compiled_behavioral_l2s_emptiness_proves_not_possible`, `compiled_behavioral_l2s_feasibility_certifies_possible`, `vacuous_asserts_all`, `bitVecObs_l2sSystem_proves_fair_safety`, `bitVecObs_compiled_behavioral_l2s_asserts` | Exact encoding of `L2SProduct` (`saved`, `savedObs`, `seenViol`, `seenFair`), ensuring every strengthening lemma applied to `cur`/`saved` is a proved invariant respecting `sameObservableState` (observable quotient congruence), and gating `PROVED` / `NO_RUN` emptiness verdicts strictly by `isProvablyFiniteState()` (verifying that no unbounded `String`/`Real`/`Double` slot exists, every live `Int`/`Decimal` reference slot is bounded into a finite discrete box by a base-system 1-inductive invariant, and recognizing fixed-width `bv<w>` slots as intrinsically finite without `--minint`/`--maxint` bounds) while permitting `HAS_RUN` / counterexample certification on arbitrary state spaces. |
| `BitVec` + `NumericEncoding` + `ExpressionEncoder` (`bv<w>`) | `BitVector.Realization.extract`, `BitVector.Binary.apply`, `BitVector.Compare`, `BitVector.sliceChecked`/`concat`/`zextChecked`/`sextChecked`, `BitVector.Fold.evalBV`, `BitVector.Extreme.selectBV` | Enforcing positive widths `1 ≤ w ≤ 65536`, strict exact-singleton extraction matching [D3](behavioral-profile.md#decisions-requiring-contract-review) strict partiality and historical `IntegerRealization.extract` (without behavioral integer-set empty-to-0 coercion adopted under [D3](behavioral-profile.md#decisions-requiring-contract-review)/[S11](behavioral-structure.md#source-dispositions-and-downstream-obligations)), explicit `y ≠ 0#w` definedness guards on `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem` (rather than exposing SMT-LIB2 total zero-divisor values), `ValidSlice`/`ValidExtend` width checks, unsigned modulo-`w` rotate counts (accounting for the non-power-of-2 negative-count boundary), `literalFits` range checks, wrapping folds, and unsigned extrema. |

## Explicit boundaries and future work

1. **Liveness-to-safety (`l2s`) boundary:** `finite_buchi_l2s_sound` and
   `compiled_l2s_proves_assertion` prove that on a finite observable quotient
   `[Fintype O]`, ruling out fair violating lassos (or proving `¬ l2sBad`
   reach-invariant on `l2sSystem`) soundly proves arbitrary Clafer LTL
   assertions. Conversely, `fair_lasso_certifies_fair_counterexample` and
   `compiled_l2s_certifies_counterexample` certify genuine infinite-trace
   counterexamples on arbitrary (possibly infinite) state spaces. On infinite
   state spaces (unbounded `Int`/`Real`/`Decimal`/`String`), `l2s` remains
   **unsound for proving liveness**:
   [`KInductionExamples.lean`](../Clafer/Behavioral/KInductionExamples.lean)
   kernel-checks `l2s_unsound_on_infinite_state` (`x₀ = 0`, `x' = x + 1`,
   property `F (x < 0)`), where no bad lasso exists yet the property fails, and
   [`L2SStrengtheningExamples.lean`](../Clafer/Behavioral/L2SStrengtheningExamples.lean)
   kernel-checks `counter_l2s_emptiness_unsound_infinite` (`l2s` emptiness with
   `viol = True` finds no lasso on `counterTS` despite `HasFairRun`).
   Downstream backends must gate `l2s` proofs and `NO_RUN` emptiness verdicts
   strictly to finite-state models, and must ensure every `l2s` strengthening
   lemma `L` is both a fair-run invariant and `obs`-respecting (violating
   either breaks `FairObsCongruence` / `SimpleStepObs` or drops valid runs,
   kernel-checked by `hiddenInv_restrict_breaks_fairObsCongruence`,
   `nonObsRespecting_breaks_simpleStepObs`, and
   `nonInvariant_restrict_l2s_unsound`).
2. **Scenario impossibility on infinite state spaces (`NoInitPath` boundary):**
   While `noRun_of_noInitPath` is universally sound and
   `finite_noRun_iff_noInitPath` is complete on finite state spaces, an
   infinite-state system can have no infinite run while admitting arbitrarily
   long finite prefixes (well-founded countdown `x' = x - 1` over `Nat`,
   kernel-checked in `countdown_no_run_yet_all_prefixes`). Proving scenario
   impossibility for such infinite-state models requires ranking/termination
   arguments beyond bounded `NoInitPath k`.
3. **D1 `let`-capture across unbounded time:** Finite-set `let` bindings expand
   over the finite identity pool; unbounded primitive `let` bindings at
   `initially` or crossing bounded `Xᵈ`/`Yᵈ` depth compile to finite latches or
   shift registers; a `let` inside a negated `G` assertion needs one
   nondeterministic freeze register. General unbounded-data freeze-LTL in model
   constraints is outside the finite-variable transition-system fragment and
   must be rejected or deferred explicitly by downstream compilers.
4. **Invariant strengthening and solver backends:** Plain k-induction is
   incomplete on infinite state spaces when unreachable counterexamples to
   induction exist. Downstream Z3 adoption can layer simultaneous assertions,
   candidate invariant synthesis, or CHC/IC3 (`Spacer`) over the same
   transition-system contract without changing the soundness theorems here.

## Sources and verification

- Behavioral paper §5 Definitions 2–5 and §6.1–6.2, amended by pinned temporal
  errata T1, T2, T5, T7, T13 and D1–D3.
- Sheeran, Singh, Stålmarck (FMCAD 2000) and de Moura, Rueß, Sorea (CAV 2003)
  for k-induction with simple paths; Kesten–Pnueli / Pnueli–Zaks (TR2006-881)
  for compositional temporal testers; Biere, Artho, Schuppan (FMICS 2002) for
  the finite-state liveness-to-safety boundary.
- [`KInductionExamples.lean`](../Clafer/Behavioral/KInductionExamples.lean) and
  [`tests/behavioral_k_induction.lean`](../tests/behavioral_k_induction.lean)
  kernel-check witnesses for all contracts and boundaries: non-lasso infinite
  counters, `SimplePath` + absent-slot `ObsCongruence`, T1 replacement vs.
  reappearance, unbounded primitive `Int` scopes on `PrimitiveExpressionExamples`,
  declarative dead-end spurious BMC prefixes, `strongUntil` stuttering,
  unsoundness of syntactic `F → True` under `one x : {a,b} | F p(x)` vs.
  soundness of fairness-dropped `compileCore` and `IsPositiveMonotone`
  relaxation, finite vs. infinite `l2s`, end-to-end compiled `Properties.Model`
  safety proof (`G`), compiled T2 parent cancellation (`X`), compiled
  `IsPositiveSafety` certified lasso counterexample, multi-step compiled
  scenario impossibility (`NoInitPath 2` with satisfiable `k = 0, 1`), the
  infinite-state countdown boundary, generalized Büchi `l2s` fair-safety proof
  (`buchiTrap_l2s_proves_fair_safety`) and infinite-state fair-lasso
  certification (`buchiReturnInf_l2s_certifies_fair_counterexample`),
  captured-`previous` history congruence and lasso regressions
  (`prevRepro_*`, `prevDecrease_noInitPath2_and_no_lasso`), captured-`next`
  registered 1-step edge latch loop-boundary regressions
  (`capturedNext_registered_prevents_bogus_lasso`,
  `capturedNext_unregistered_admits_bogus_loop`), and end-to-end 1-step guarded
  safety witnesses over `scopedBehavioralModel` and `StateLocalPartialObs.primitives`
  (`compiled_adsDecel_oneStep_asserts`, `adsDecelTrace_satisfies_model`,
  `adsDecel_concrete_steps_and_absent_speed`, `oneStep_t2_cancellation_and_next_imp`,
  `oneStep_nested_all_let_ite_two_element`).
- [`L2SStrengtheningExamples.lean`](../Clafer/Behavioral/L2SStrengtheningExamples.lean)
  and [`tests/behavioral_k_induction.lean`](../tests/behavioral_k_induction.lean)
  kernel-check lemma-strengthened `l2s` proofs (`strengthenTS_strengthened_l2s_proves`,
  `savedOkTS_strengthened_l2s_k1_proves`) vs. plain `l2s` 1-induction failure
  (`strengthenTS_plain_l2s_step1_fails`), infinite-state strengthened
  counterexample certification without `L` invariance
  (`infBranchTS_strengthened_certifies_fair_counterexample`), the non-`obs`-respecting
  and non-invariant strengthening boundaries
  (`hiddenInv_restrict_breaks_fairObsCongruence`,
  `nonObsRespecting_breaks_simpleStepObs`, `nonInvariant_restrict_l2s_unsound`),
  unbounded `l2s` emptiness (`NO_RUN`) where all finite prefixes are satisfiable
  (`vacuousFairTS_no_fair_run_despite_all_prefixes`), infinite-state `HAS_RUN`
  feasibility (`feasibleInfTS_emptiness_certifies_hasFairRun`), the infinite-state
  emptiness boundary (`counter_l2s_emptiness_unsound_infinite`), and end-to-end
  compiled `scopedBehavioralModel` witnesses (`compiled_vacModel_emptiness_and_vacuity`,
  `compiled_feasibleModel_possible`, `compiled_feasibleModel_strengthened_l2s_proves_always_not_atom`,
  `compiled_ads_vacuity_iff_one_eq_zero`).
- [`CapacityBoundsExamples.lean`](../Clafer/Behavioral/CapacityBoundsExamples.lean)
  and [`tests/behavioral_capacity_bounds.lean`](../tests/behavioral_capacity_bounds.lean)
  kernel-check ADS-5 static `final`-chain capacity, saturated and slack
  pigeonhole bounds, reduced-pool `Asserts`/`Possible` equivalence
  (`ads5_reduced_pool_asserts_and_possible_iff`), syntactic `Observation.sets`
  and `PartialObservation.primitives` single-leaf quotient witnesses
  (`cap2_leaf_quotient_sets_and_primitives_witness`), Boundary A identity
  observability (`cap2_leaf_collapse_and_identity_observability_boundary`), and
  Boundary B `K > S` global-scope omission
  (`cap2_drop_global_scope_unsound_when_K_gt_S`).
- [`BitVectorExamples.lean`](../Clafer/Behavioral/BitVectorExamples.lean) and
  [`tests/behavioral_bitvector.lean`](../tests/behavioral_bitvector.lean)
  kernel-check finite-state `l2s` liveness over wrapping `BitVec w` counters
  (`bvWrapCounter_l2s_never_bad`, `bvWrapCounter_reaches_allOnes`,
  `bv4Counter_reaches_15_via_l2s`) and bounded-horizon `NoInitPath 16`
  termination over `BitVec 4` (`bv4StrictDec_noInitPath16`, `bv4StrictDec_noRun`)
  without requiring explicit integer bounds.
- [`SymmetryBreakingExamples.lean`](../Clafer/Behavioral/SymmetryBreakingExamples.lean)
  and [`tests/behavioral_symmetry_breaking.lean`](../tests/behavioral_symmetry_breaking.lean)
  kernel-check Mechanism 1 static `final` disjoint-slice partitioning and
  weighted block slicing (`mech1_final_disjointSlice_equivalence`,
  `mech1_weighted_blocks_disjoint_and_card`), Mechanism 2 multi-parent
  `Releases` canonicalization with simultaneous births, delayed smaller parents,
  reappearance, and never-alive shared-parent atoms
  (`mech2_multiParent_sibModel_asserts_and_possible_iff`,
  `mech2_sibModel_trace_witnesses`), and the three soundness boundaries:
  non-equivariant sibling naming (`boundary1_nonEquivariant_false_unsat`),
  cyclic 2×2 mutual-reference double symmetry breaking
  (`boundary2_cyclic_mutual_ref_false_unsat`), and `card.high = 2` strict-`<`
  simultaneous birth (`boundary3_cardHigh2_strict_lt_unsat`).
