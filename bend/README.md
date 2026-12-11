# Bend

Parallel formalization on the `bend-v2` integration branch; Bend topic PRs target
`bend-v2`. Lean 4 on `main` owns the infinite-universe classical metatheory
(arbitrary carriers, `Prop`, `Set`, classical choice and colimits). Bend 2 on
`bend-v2` owns a clean, `Data`-first executable and algebraic formalization
organized by layer (`Common/`, then `DPGraph/`, `FormalCD/` and `Clafer/`),
verified by BendTT kernel proofs, single-site mutation gates and direct comparisons
against canonical Lean oracles — with zero `Bend*.lean` shadow correspondence files.

The [shared intent](../docs/intent.md), [requirements](../docs/spec.md) and
[source map](../docs/sources.md) own the semantics.

| Lean oracle / scope | Bend declarations | Delivered boundary |
| --- | --- | --- |
| [BendMultiplicity](../Clafer/Examples/BendMultiplicity.lean) (`Clafer.Verification.Finite`) | [model](model.bend), [checker](checker.bend), [LAWS](LAWS.bend), [PROOF](PROOF.bend), [examples](examples.bend) | [Local multiplicity representation and checks](../docs/bend-multiplicity.md): finite canonical containment forests, independent `Allowed`/`Every` meaning, soundness/completeness proofs, exhaustive Lean comparison and global-total mutation gate |
| [BendInitializer](../Clafer/Examples/BendInitializer.lean) (`Clafer.Behavioral.InitializerCandidate`) | [model](initializer/model.bend), [eval](initializer/eval.bend), [checker](initializer/checker.bend), [LAWS](initializer/LAWS.bend), [PROOF](initializer/PROOF.bend), [examples](initializer/examples.bend) | [Initializer representation and checks](../docs/bend-initializer.md): nonnegative partial division with empty-sum coercion, independent `Guarded` meaning, soundness/completeness proofs, Lean/oracle comparison and strict-definedness mutation gate |
| BendTT kernel safety & type-theory controls | [eta](kernel/eta.bend), [extensionality](kernel/extensionality/PROOF.bend), [kernel checks](kernel_checks.py), [runtime](runtime.py) | Constructor-field function eta regression, direct BendTT false-equation rejection, axiom/adequacy audit of the pinned eta-enabled kernel (`kernel-adequacy.patch`), and proved function-extensionality and erasure obstruction witnesses |
| Shared `Data`-first primitives (`Common/`) | `Common/` | Shared `Data`-first algebraic helpers, decidable equality, list/set operations and canonical witness utilities reused across `DPGraph/`, `FormalCD/` and `Clafer/` layers with BendTT proofs, mutation gates and direct Lean oracle comparisons |
| Canonical `DPGraph/` (`tests/bend_dpgraph_comparison.lean`) | `bend/DPGraph/*.bend` (`Graph`, `Span`, `Predicates`, `Examples`, `Candidate`, `Comparison`, `LAWS`, `PROOF`) | Finite graphs, morphisms, spans, built-in predicates, bag-sensitive functional keys and range counting with BendTT proofs, bag-key mutation gate and direct Lean oracle comparison; arbitrary infinite-universe pushouts and amalgamation remain canonical in Lean 4 |
| Canonical `FormalCD/` (`tests/bend_formalcd_comparison.lean`) | `bend/FormalCD/*.bend` (`Diagram`, `Disciplines`, `IntegerVC`, `Telematics`, `Candidate`, `Comparison`, `LAWS`, `PROOF`) | Finite class diagrams, morphisms, disciplines, guarded integer VC and Figure 21b telematics with BendTT proofs, VC Q7-direction mutation gate and direct Lean oracle comparison; arbitrary infinite-universe realizations and self-instantiation metatheory remain canonical in Lean 4 |
| Canonical `Clafer/{Syntax,MCS,Compile,Constraints}` (`tests/bend_clafer_core_comparison.lean`) | `bend/Clafer/Core/*.bend` (`Syntax`, `MCS`, `Groups`, `Constraints`, `Examples`, `Candidate`, `Comparison`, `LAWS`, `PROOF`) | Finite resolved Clafer syntax, MCS, effective groups (direct/inherited overlap union) and partial constraint denotation/integer extraction with BendTT proofs, group-overlap union mutation gate and direct Lean oracle comparison; arbitrary infinite-universe gluing and preservation bridges remain canonical in Lean 4 |
| Canonical `Clafer/{Semantics,Verification}` (`tests/bend_clafer_verification_comparison.lean`) | `bend/Clafer/Verification/*.bend` (`Semantics`, `Finite`, `Protocol`, `Import`, `Examples`, `Candidate`, `Comparison`, `LAWS`, `PROOF`) | Finite structural semantics, executable checker, deterministic table protocol, certified core admission and checked effective-IR import with BendTT proofs, reference-head collapse mutation gate and direct Lean oracle comparison; arbitrary infinite-universe realization/representation metatheory and external JSON/CLI I/O (`ImportMain.lean`) remain outside Bend's kernel boundary |
| Canonical `Clafer/Behavioral/{Trace,Snapshot,Lifetime,Past}` (`tests/bend_behavioral_traces_comparison.lean`) | `bend/Clafer/Behavioral/TracesLifetime/*.bend` (`Trace`, `Snapshot`, `Lifetime`, `Past`, `Examples`, `Candidate`, `Comparison`, `LAWS`, `PROOF`) | Finite-carrier behavioral identities, lasso traces, live snapshot projection, constant embedding, parent-bounded future lifetimes and past temporal logic with BendTT proofs, parent-gap cancellation mutation gate and direct Lean oracle comparison; arbitrary infinite carriers and non-periodic infinite traces remain canonical in Lean 4 |
| Canonical `Clafer/Behavioral/{Environment,Formula,Denotation,Normalization,Lowering,IntegerObservation,Arithmetic,Aggregate}` (`tests/bend_behavioral_formulas_comparison.lean`) | `bend/Clafer/Behavioral/FormulasIntegers/*.bend` (`Environment`, `Formula`, `NormLower`, `Integers`, `Examples`, `Candidate`, `Comparison`, `LAWS`, `PROOF`) | Finite-carrier behavioral environments, signed source/core formula denotation, D1 signed normalization and lowering, and unbounded mathematical integer coercion/arithmetic/aggregates with BendTT proofs, normalization-order mutation gate and direct Lean oracle comparison; infinite-domain coercion/extrema rejections and non-periodic infinite traces remain canonical in Lean 4 |
| Canonical `Clafer/Behavioral/{GroupObservation,ReferenceObservation,InheritedReference,Structural*,PrimitiveExpression,Partial*,LetCapture,Anchors}` (`tests/bend_behavioral_observation_comparison.lean`) | `bend/Clafer/Behavioral/Observation/*.bend` (`References`, `Structural`, `Primitives`, `Partial`, `Examples`, `Candidate`, `Comparison`, `LAWS`, `PROOF`) | Finite-carrier group/reference/inherited-reference observation, behavioral structural compatibility and support-link bindings, primitive expression evaluation over unbounded integers, strict partial definedness/lowering, `let`-set capture and birth/death anchors with BendTT proofs, strict-Boolean definedness mutation gate and direct Lean oracle comparison; arbitrary infinite carriers, infinite extents/completions and full `Quiver.Functor` bindings remain canonical in Lean 4 |
| Canonical `Clafer/Behavioral/{Modifiers,Properties,Transitions,Patterns,AbsentReference,AbstractMultiplicity}` (`tests/bend_behavioral_patterns_comparison.lean`) | `bend/Clafer/Behavioral/Patterns/*.bend` (`Modifiers`, `Transitions`, `Patterns`, `Properties`, `AbstractMult`, `Examples`, `Candidate`, `Comparison`, `LAWS`, `PROOF`) | Finite-carrier behavioral modifiers, transition chains, all 30 scoped LTL pattern cells (with accepted D2 corrections), finite-family assertions/scenarios, absent-reference value obligations and aggregate abstract multiplicity with BendTT proofs, D2 pattern-regression mutation gate and direct Lean oracle comparison; arbitrary infinite carriers, classical infinite-trace quantification and infinite-cardinality `InRange` embeddings remain canonical in Lean 4 |
| Canonical `Clafer/Behavioral/{Initializer*,ExplicitAnchors,ModifierLowering}` (`tests/bend_behavioral_initializers_comparison.lean`) | `bend/Clafer/Behavioral/Initializers/*.bend` (`Transport`, `Bounds`, `Classification`, `Lowering`, `Examples`, `Candidate`, `Comparison`, `LAWS`, `PROOF`) | Finite-carrier initializer transport frames, legacy vs guarded contracts, past birth tests, scalar bound admission, classification, explicit `instance`/`collection` clock selection, finality equivalence, anchor-free initializer/modifier lowering and static/constant-trace compatibility with BendTT proofs, explicit-clock-erasure mutation gate and direct Lean oracle comparison; arbitrary infinite carriers, classical choice in `Structure.target` and opaque function-space `Transport.Value` remain canonical in Lean 4 |

Every Bend slice preserves the accepted semantic contracts without duplicating
Lean's infinite-universe classical metatheory:
- **BendTT kernel proofs**: `LAWS.bend` states independent obligations and
  `PROOF.bend` proves them without proof holes, unsafe definitions or foreign
  assumptions, rechecked directly with the audited BendTT kernel.
- **Single-site mutation gates**: isolated mutations modify only the executable
  implementation/checker while keeping independent meanings, laws and proofs
  byte-identical, confirming semantic disagreement and proof failure at the exact
  intended obligation before rechecking originals.
- **Direct canonical Lean oracle comparisons**: executable harnesses compare Bend
  observations directly against canonical Lean definitions and independent oracles
  without introducing a `Bend*.lean` shadow codebase.

Bend artifacts link to the same semantic requirements in [spec.md](../docs/spec.md)
as Lean. This index and GitHub issues record delivered boundaries and gaps; a trace
link does not mean an entire requirement is delivered in each language, and bounded
comparison does not establish cross-language equivalence.

After the normal Lean build, run `python3 bend/check.py` from the repository root.
The [setup instructions](../CONTRIBUTING.md#bend-validation) and
[toolchain assurance notes](../docs/bend-multiplicity.md#toolchain-and-assurance)
apply to every slice. Tools and evidence stay outside source; `--cache`/`--out` or
`CLAFER_BEND_CACHE`/`CLAFER_BEND_EVIDENCE` select their locations.
