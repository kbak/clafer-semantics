# Intent

## A maintainable foundation for formal semantics

`intent~formalization-foundation~1`

Develop a maintainable Lean 4 formalization of structural and behavioral Clafer,
with reusable graph and class-diagram foundations. The published SoSyM paper
(online 2014; journal issue 2016) grounds the structural semantics; the behavioral
paper and adopted profile ground the temporal extension. The repository
`gsdlab/clafer-semantics` contains one Lake package, `clafer`, and sibling public roots
`DPGraph`, `FormalCD` and `Clafer`. Dependencies flow
`Clafer -> FormalCD -> DPGraph -> Mathlib`; `DPGraph` remains independently importable.
Reusable span/navigation laws and
referent graphs live in DPGraph; compatible metadata descent and explicit integer
realization live in FormalCD. Clafer supplies language-specific policies and
preservation bridges, retaining independent source meanings.

| Layer | Delivered scope | Boundary |
| --- | --- | --- |
| `DPGraph` | Link-preserving spans and indexed mappings (B.1–B.2), typed diagram predicates and their fixed-signature category (B.4), abstract model restriction (B.5), conditional model transport/pushout/amalgamation results, and selected Table 3/A.1 meanings over subsets and spans | Independent universes and shared object/link identities; no all-universes SetMap, inference closure or automatic set-valued defaults |
| `FormalCD` | Class diagrams with names, predefined identities, effective defaults and name-preserving morphisms; compatible signatures, Figure 21c naming/arity disciplines, restricted realization with exact reconstruction and bounded semantic self-instantiation; complete Figure 21b with twelve declarations and guarded integer VC models | Syntactic validity, fragment satisfaction and whole-model satisfaction are separate; no universal realizability or general primitive-domain realization |
| `Clafer` | Resolved syntax, typed constraint meanings, Shapes/MCS, structural Compile and gluing, selected preservation, and the complete telematics fixture | Resolved inputs and explicit model assumptions; no name resolution, default elaboration or unrestricted source-language preservation |

The [source edition and locator convention](sources.md#published-locators-and-legacy-aliases)
identifies the publisher e-offprint, its PDF pages and legacy subsection aliases.
The [paper companion](sosym-errata.md) explains the accepted corrections and
clarifications in reader-facing terms; the [source map](sources.md) retains their
exact locators, source identities and limits. These include link-preserving
composition, common-target disjointness, guarded version comparison, top-level
abstract heads and corrected ownership bounds. Full formula bindings, literal
bag keys and total arguments remain distinct. The selected language also adopts
[practical numeric-group child defaults](sources.md#current-child-default-policy)
so numeric choices can be optional without annotating every child. This is a
language evolution from Appendix 3, separate from the accepted paper corrections;
the historical SoSyM checkpoint preserves the original default convention.

The [aggregate abstract multiplicity extension](abstract-multiplicity.md) bounds
complete abstract head views globally for parentless declarations and per live
declared parent for nested declarations, at every temporal state. Authored
bounds remain separate from optimizer and solver limits; historical profiles
retain their admission boundaries.

Structural Compile derives MCS validity under its [resolved-input contract](compile.md).
Role identities, resolved referents and display names remain separate. Gluing
uses equal referents under incidence/metadata consistency, with complete effective
defaults required for `FormalCD` validity. The [group contract](group-compilation.md)
adds predicates over own and inherited child heads, including empty inventories;
the [inherited realization contract](inherited-realization.md) distinguishes
ordinary fields from explicit abstract types and restricts their shared maps.

The [constraint denotation](constraint-denotation.md) supplies independent core
meanings and explicit primitive/definedness obligations. The
[selected preservation bridge](constraint-preservation.md) connects these meanings
to generated/glued predicates under stated model assumptions. The
[complete telematics fixture](telematics.md) discharges those assumptions for one
concrete model with all twelve bodies and final selections. The
[representative models](representative-models.md) retain their narrower structural,
group and version-attachment claims.

The [finite structural checker](structural-checker.md) decides satisfaction for a
supplied candidate in the guarded [effective-core fragment](resolved-ir-comparison.md).
It distinguishes constraint violations from malformed or unsupported input.
Reference occurrences retain identity at repeated targets; declarations
incomparable through super edges have disjoint extents in satisfying models.
Overlapping raw candidates remain supported violations. This
[declaration-disjointness clarification](sources.md#declaration-disjointness-clarification)
leaves generic `DPGraph`/`FormalCD` subset/span models unrestricted.

The [pinned importer](resolved-import.md) preserves effective identities and bounds
without reconstructing authored/default provenance. The [bounded comparison
harness](bounded-comparison.md) tests exact supplied candidates against generated
static Alloy, with manual scopes, enumeration/seeded sampling and replayable
external evidence. It retains negative candidates and both discrepancy directions;
it supplies no universal compiler theorem.

The [roadmap and proof-status account](architecture.md#roadmap-and-validation-accounting)
records delivered results and deferred extensions. The bounded
[supporting-source assessment](sources.md#generalized-sketches-and-model-reduct-coherence)
leaves unread pages unaudited. Further acquisition is conditional on a named
necessary claim lacking adequate primary evidence, as stated in the
[source disposition](sources.md#project-critical-source-disposition). Stronger
representations or dependency-enriched signatures require separate authorization.

The [metamodel realization contract](metamodel-realization.md) gives a canonical
encoding that satisfies Figure 21c exactly when declared formulas have positive
arrow support and symbol-plus-argument bags separate their full bindings. The
encoding reconstructs the complete raw CD using explicit descriptor and mode
data. The particular metamodel meets both hypotheses and thus has a bounded,
context-dependent semantic self-instance. These results leave general
Compile/gluing preservation separate; the
[original Alloy translation, compiler and Diskin assessment](sources.md#metamodel-realization-and-translational-semantics)
retains their source differences and unresolved historical identities.

The [behavioral profile](behavioral-profile.md) supplies a separate
extension under `Clafer/Behavioral`: independent infinite-trace meaning, lifetime
and signed temporal obligations, surface reductions and justified lasso checking.
Its complete feature/disposition matrix and two-repository ownership contract
retain the reviewed immutable release source identity and explicit proof boundaries.
The [trace foundation](behavioral-traces.md) supplies
shared identities, lifetime boundaries and the guarded structural snapshot/constant
bridge. The [signed formula contract](behavioral-formulas.md) supplies independent
parent-bounded evaluation, identity-capturing environments and proved normalization
and lowering over total observations. The [structural and atom contract](behavioral-structure.md)
adds nested/refined structural admission, inherited references, full current-state
bindings, captured static expressions and strict partial temporal observations,
with exact common-fragment agreement. The
[absent-reference consequences](behavioral-formulas.md#absent-references-and-value-obligations)
derive same-identity value obligations and counter persistence with explicit
parent-lifetime and arithmetic boundaries. The independent
[initializer equations](behavioral-structure.md#candidate-initializer-equations)
ground production presence guards, classified initialization clocks and
constant-trace agreement. The accepted
[initializer contract](behavioral-initializers.md) specifies explicit clocks
independent of multiplicity, preserved shorthand and inherited clocks,
defaulting, bag target sets, global initialization, scalar admission and diagnostics,
with classification/bound proofs, original-environment transport, production
elaboration and conditional lifetime-finality agreement. The [finite behavioral checker](behavioral-verification.md)
adds history-aware lassos, executable normalized-core evaluation and agreement
with infinite meaning, including a proved total set-observation adapter. The
[unbounded k-induction foundation](behavioral-k-induction.md) adds symbolic
transition systems over arbitrary state spaces, T1 `everAlive` trace-wide scope
latches, 1-step temporal testers, past-future safety duality and end-to-end
assertion soundness and counterexample-certification proofs, keeping
`Clafer.Behavioral` source-independent. The
[surface contract](behavioral-surface.md) adds inherited lifetime modifiers,
anchors, guarded transition chains, all thirty signed pattern/scope cases and
separate model/assertion/scenario meanings, with explicit reviewed compiler
departures and normalization interfaces.
The [qualification contract](behavioral-qualification.md) composes full source
models, strict partial domains and finite core checking, with exact static
common-fragment agreement and a complete source/witness inventory. Its finite
observation restrictions and remaining acceptance gates stay explicit.
The [past-time contract](behavioral-past.md) adds parent-lifetime formulas, strict
history domains and ordinary previous/since core lowering. Finite machines retain
history across repeated lasso visits, and initializer lowering preserves separate
birth and RHS-domain guards. Compiler adoption remains a downstream obligation.
The optional `Clafer.Behavioral` entry point stays within the same Lake package.
The accepted extension is integrated into `main`; contributions use main-based
topic branches. The default structural importer uses the exact reviewed 0.5.8 release.
[Explicit 0.6.1](resolved-import.md#061-capture-and-replay) and
[0.6.0](resolved-import.md#060-capture-and-replay) capture and replay
support those releases and preserve replay of earlier candidate bundles.
The [source/profile disposition](sources.md#qualified-058-source-and-comparison-profile)
retains the independent behavioral meanings and explicit reference differences;
[build qualification](resolved-import.md#candidate-build-qualification) fixes the
compiler, exporter and JSON boundary identities.
Historical static evidence remains reproducible with its original
repository revision and tools, as specified in the [import contract](resolved-import.md).

Exclude production instance generation, general Alloy/SMT/SAT integration,
production runtime configuration management, Claferize, post-2014 extensions
beyond the adopted child-default policy,
[aggregate abstract multiplicity](abstract-multiplicity.md),
[empty-collection extension](constraint-denotation.md#empty-collections) and the
separately reviewed behavioral profile, a production parser and visualization.
Keep the foundation reproducible and
reviewable. The brief README introduces Clafer, the formalization's purpose and
maturity, a build and checked example, and contribution routes. This document
owns the detailed scope; [requirements](spec.md) state the precise promises.
The [key proved properties](proved-properties.md) explain the main guarantees,
why they matter and their essential assumptions, with exact declaration links.
The [Lean walkthrough](getting-started.md) connects one small model to checked
statements and shows pinned downstream use; language examples remain at
[clafer.org](https://www.clafer.org/p/examples.html). Software citations identify
the source revision separately from the paper. Research snapshots follow
[independent review](maintenance.md#research-snapshots) and retain the research/API limits.

Needs: req

## Parallel Bend formalization

`intent~parallel-bend-formalization~1`

Develop a parallel Bend 2 formalization of the accepted Clafer semantics alongside
Lean 4, with clear architectural separation. Lean 4 owns the infinite-universe
classical metatheory; Bend 2 lives alongside it on `main` and provides a clean,
`Data`-first executable and algebraic formalization across
`DPGraph -> FormalCD -> Clafer` (including adopted behavioral slices), verified by
BendTT kernel proofs, single-site mutation gates, and direct comparisons against
canonical Lean oracles rather than a `Bend*.lean` shadow codebase. The
[Bend index](../bend/README.md) records delivered boundaries, representation
choices, and proof limits.

Reuse the shared requirements, semantic documents, source citations and decision
history. Add Bend-specific notes only for representations, proof boundaries and
explicit differences. Native trace links identify declarations; shared IDs and
bounded comparisons do not themselves prove cross-language equivalence. Preserve
the accepted semantic contracts and independent meanings without silently weakening
checks or coverage.

Needs: req

## Consistent work by people and agents

`intent~traceable-contributions~1`

Use IntentBond to maintain the relationship between intended outcomes,
requirements, implementation, and verification evidence as the project evolves.
Use GitHub issues and a Project for planning and tracking, including IntentMade
work, so work and outstanding semantic decisions remain visible.
Public contributors and agents can use issues and forks without private Project
access; maintainers reconcile Project membership and status.
Follow the [contribution instructions](../CONTRIBUTING.md) and
[documentation policy](../AGENTS.md#documentation).

Needs: req

## Documentation map

Use each document for its specific role; link to authoritative detail when
updating summaries. Keep conditions needed to understand a claim beside it.
Write for readers who have not followed the issue tracker: name each capability
and explain its current contract before linking to its history. Use descriptive
link text that identifies an issue or pull request when one is relevant; bare
numbers and ticket chains must not substitute for an explanation.

| Read or maintain | Purpose |
| --- | --- |
| This intent | Product goals, delivered scope and exclusions |
| [Key proved properties](proved-properties.md) | Curated guarantees, significance, hypotheses and exact theorem links; distinguishes general results, concrete proofs and empirical evidence |
| [From structure to behavior](structure-and-behavior.md) | Conceptual bridge between the papers: configurations, shared identities, changing references, captured environments and lifetime-scoped temporal obligations |
| [Getting started](getting-started.md) | One Lean model walkthrough and a pinned downstream Lake example; language learning links to clafer.org |
| [Behavioral profile](behavioral-profile.md), [traces](behavioral-traces.md), [formulas](behavioral-formulas.md) and [finite verification](behavioral-verification.md) | Versioned behavioral contract, identity/snapshot foundation, signed temporal meaning, exact-lasso checking, remaining feature obligations and integration gates |
| [Unbounded k-induction](behavioral-k-induction.md) | Symbolic transition systems, k-induction with observational simple paths, T1 `everAlive` scope latches, 1-step temporal testers, past-future safety duality, assertion soundness and `l2s`/dead-end boundaries |
| [Behavioral surface](behavioral-surface.md) | Modifier/anchor, transition and pattern meaning, source decisions, property quantification and reduction APIs |
| [Behavioral qualification](behavioral-qualification.md) | Full model/core composition, strict finite observations, static common fragment, complete feature witnesses and source-profile acceptance boundary |
| [Behavioral structural prerequisites](behavioral-structure.md) | Richer structural/partial-atom APIs, exact agreement domains, source decisions and downstream obligations |
| [Initializer contract](behavioral-initializers.md) | Accepted collection clocks, defaulting, scalar bounds, diagnostics and candidate verification boundary |
| [Past-time contract](behavioral-past.md) | Parent-lifetime formulas, strict history domains, initializer lowering and exact finite history |
| [Requirements](spec.md) | Normative promises, acceptance obligations and stable OFT IDs |
| [Architecture](architecture.md) | Representation choices, module boundaries, roadmap and theorem status |
| [Source map](sources.md) | Paper correspondence, immutable source citations, decisions and audit limits |
| [Metamodel realization](metamodel-realization.md) | Exact restricted theorem, reconstruction, source-to-obligation comparison and bounded semantic self-instantiation |
| [Paper companion](sosym-errata.md) | Concise corrections and clarifications for SoSyM readers |
| [Source annotations and IntentBond evidence](traceability.md#lean-artifacts) | Requirement links beside actual definitions, proofs and tests; inspect the captured graph with IntentBond |
| [Constraint preservation](constraint-preservation.md) | Derived predicate meanings, exact binding/label transport and selected whole-model correspondence |
| [Constraint denotation](constraint-denotation.md) | Explicit environments, core equations and Appendix 6 elaboration |
| [Complete telematics model](telematics.md) | All twelve constraint bodies, final selections and concrete whole-model satisfaction |
| [Inherited realization](inherited-realization.md) | Authoritative declaration/constraint inventories, ordinary fields and explicit abstract families |
| [Aggregate abstract multiplicity](abstract-multiplicity.md) | Authored global/per-parent bounds, temporal invariance, cardinality bridges and specialization limits |
| [Group compilation](group-compilation.md) | Effective bounds, inherited child unions and augmented declarations |
| [Representative models](representative-models.md) | Checked integration, source/feature coverage and explicit Appendix 6 omissions |
| [Integer extraction](integer-extraction.md) | Primitive realization, partial extraction and Appendix 6 navigation assumptions |
| [MCS inventory](mcs-invariants.md) and [Compile contract](compile.md) | Detailed structural clauses and transformation assumptions |
| [IR comparison contract](resolved-ir-comparison.md) | Accepted comparison domain, compiler audit and external trust obligations |
| [Structural checker](structural-checker.md) | Finite candidates, independent satisfaction, protocol and correctness bridges |
| [Resolved import](resolved-import.md) | Pinned compiler capture, effective-core import and replay prerequisites |
| [Bounded comparison](bounded-comparison.md) | Exact candidate pins, Alloy search and discrepancy replay |
| [Contributing](../CONTRIBUTING.md), [trace convention](traceability.md) and [maintenance](maintenance.md) | Setup/checks, evidence links and repository administration |
| [Historical change records](https://github.com/gsdlab/clafer-semantics/tree/ee4c82835a67626b6eeb925033732e42b1c618c9/docs/changes) | Retained accepted scopes and plans at a revision preserving their relative link targets; not current architecture or status |

Internal labels identify [source questions Q1–Q9](sources.md#question-dispositions-and-validation-tasks),
[architectural choices A1–A9](architecture.md#nine-architectural-decision-areas), and
[compiler-comparison decisions D1–D8](resolved-ir-comparison.md#decisions-location-proposal-and-prerequisites).
These are project references, not paper section numbers. Explain a decision by
name and link to its definition when using its label outside the owning table.
Make each later reference clickable at the point of use, preferably to the
specific section or decision row rather than the top of a document.

Keep frozen change records unchanged until controller retention permits removal.
The historical link above reads the retained records in their original path
context. The local `changes/` copies retain historical filenames in references;
use the current map for maintained documents and the
[filename convention](../CONTRIBUTING.md#documentation-filenames) when adding or moving them.
Keep normative requirements separate from implementation and proof evidence;
do not treat historical proposals as current promises. Preserve continuing
requirement IDs, trace relationships and source citations when consolidating
living prose, and redirect incoming links to the authoritative contract or source.
