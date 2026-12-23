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
      assertions (including liveness and strict `Defined`), and
    - `compiled_behavioral_l2s_counterexample` yielding
      `∃ τ, Model.Counterexample a.toConstraint τ` on arbitrary (possibly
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

## Java-to-Lean correspondence obligations

The Lean 4 modules kernel-check the mathematical soundness of k-induction,
T1 `everAlive` scoping, shallow modifier transitions, compositional temporal
testers, deterministic safety duality, generalized Büchi `l2s`,
captured-`previous` history extension, and captured-`next` registered edge
latches. The following correspondence obligations connect the `clafer-z3` Java
implementation (`chocosolver/z3`) to these theorems and remain outside the Lean
kernel (verified instead via unit, differential, and corpus tests):

| Component (`org.clafer.z3`) | Lean counterpart | Remaining implementation correspondence obligation |
| --- | --- | --- |
| `StructuralEncoder` + `TemporalTester` T1 `everAlive` latches | `structuralSystem_exactBase`, `scopedSystem_exactBase`, `behavioralSystem_exactBase` | Bit-exact lowering of Clafer IR structural rules, effective modifiers, slot allocation, inheritance/reference tables, and monotone `everAlive` cardinality bounds into Z3 formulas. |
| `TemporalTester` (`compileFormula`, `fairnessSignals`) | `compileCore_canonical`, `compileCore_exact_fair`, `compileCore_positiveSafety_sound` | Java AST traversal (`Ir.Expr` → Z3 `BoolExpr` latches and T2-guarded Büchi fairness signals) matches `Formula.checkedCore` and `compileCore` on the finite-variable fragment supported by `clafer-z3` (where `letSet` is restricted to finite-set expansion and 1-step captures, unlike Lean's semantic `Set U`-indexed `CoreTester.letSet`). |
| `TemporalTester.sameObservableState` (`hasPrev`, `prevFrame0`) | `prevHistorySystem_obsCongruence`, `prevHistorySystem_lasso_loop_ge_one` | Tracking `usesCapturedPrevious` whenever a non-state-local `previous` occurs and comparing every live observable slot, `everAlive` latch, registered tester latch, and predecessor observation in simple-path and loop-closure formulas. |
| `TemporalTester.compileStepLatch` | `edgeLatchSystem_isRun_iff`, `edgeLatchSystem_lasso_boundary`, `edgeLatchSystem_nestedNext_lasso_boundary` | Routing captured `X` expressions (`let`, symbolic/primitive quantifier, value-level `default`) through registered 1-step truth/definedness latches without unconstrained terminal boundary variables and rejecting unsupported multi-step captures as `INCONCLUSIVE`. |
| `SafetyAssertionCompiler` | `SafetySpec.compile_exact`, `SafetySpec.of*_holds_iff`, `SafetyDuality` | Deterministic past-monitor lowering for safety truth and strict definedness (`Defined`/`Truth` split, including `alive`-guarded `finally` death transitions) plus upfront `isStateLocal` gating before invoking callbacks. |
| `KInductionChecker` + `CandidateInvariantSynthesizer` | `kInduction_obs_sound`, `kInduction_strengthened`, `compiled_behavioral_scenario_not_possible`, `bmc_refutes_of_lassoSuffix` | Soundness of Z3 `Solver` `UNSAT` verdicts, Houdini 1-inductive subset filtering (each retained candidate verified 1-inductive before strengthening), simultaneous assertion shrinking, and lasso-certification model reconstruction. |
| `SpacerChcChecker` | `Invariant` / `ReachInvariant` inductive-invariant soundness (`Refines.invariant`) | Exact translation of the 1-step Markov transition system (`init`, `trans`, `bad`) into universally quantified CHC rules for Z3 `Fixedpoint` (`engine=spacer`, `spacer.global=true`), and soundness of Z3 Spacer `UNSAT` proofs. |
| `L2SChecker` (`L2SProduct`, `isProvablyFiniteState`) | `l2sSystem_reachable_bad_iff_fairLasso`, `compiled_behavioral_l2s_asserts`, `compiled_behavioral_l2s_counterexample` | Exact encoding of `L2SProduct` (`saved`, `savedObs`, `seenViol`, `seenFair`) and soundness of `isProvablyFiniteState()` (verifying that no unbounded `String`/`Real`/`Double` slot exists and every live `Int`/`Decimal` reference slot is bounded into a finite discrete box by a base-system 1-inductive invariant before allowing `PROVED` via `l2s`). |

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
   property `F (x < 0)`), where no bad lasso exists yet the property fails.
   Downstream backends must gate `l2s` proofs strictly to finite-state models.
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
