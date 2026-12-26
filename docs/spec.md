# Foundation, DP-graph, FormalCD and Clafer requirements

These requirements state the repository's infrastructure and mathematical
obligations. The [canonical intent](intent.md) summarizes delivered scope and
links the focused contracts, including constraint denotation, finite structural
verification and the complete Appendix 6 model. The [documentation map](intent.md#documentation-map)
also defines the project decision labels used below. A research or planning
requirement alone does not authorize semantic implementation.

Browse requirements by topic:

- **Project:** [validation](#reproducible-lean-validation),
  [contribution workflow](#intentbond-on-every-contribution),
  [documentation](#focused-public-project-documentation) and
  [source research](#source-audit-and-three-layer-roadmap).
- **DPGraph:** [graphs and models](#graphs-signatures-and-typed-declarations),
  [spans](#link-preserving-spans-and-isomorphisms),
  [predicates](#bounded-semantic-graph) and
  [conditional pushouts](#declaration-unions-on-carrier-cocones).
- **FormalCD:** [structure](#formalcd-structure-and-semantic-boundary),
  [metamodel](#figure-21c-metamodel-shape),
  [realization](#faithful-restricted-metamodel-realization) and
  [Figure 21b](#complete-figure-21b-example).
- **Clafer structure:** [syntax and Shapes](#resolved-2014-clafer-syntax),
  [MCS](#mcs-metamodel-and-ownership),
  [Compile and groups](#structural-compile-input-contract),
  [gluing](#mcs-gluing-identity-and-incidence) and
  [inherited realization](#selected-inherited-field-and-explicit-abstract-realization).
- **Constraints:** [typing](#resolved-core-constraint-typing),
  [integer extraction](#integer-extraction-from-primitive-navigation),
  [denotation](#explicit-constraint-model-environments) and
  [preservation](#derived-source-constraint-predicate-meanings).
- **Finite verification:** [comparison contract](#resolved-ir-comparison-contract-and-compatibility-audit),
  [checker](#effective-structural-core-and-supported-fragment),
  [importer](#pinned-resolved-compiler-import) and
  [bounded comparison](#exact-bounded-candidate-comparison).
- **Behavioral:** [profile](#behavioral-language-profile),
  [structural boundary](#behavioral-structural-and-repository-boundary),
  [formula meaning](#behavioral-formula-meaning-and-attachment),
  [signed normalization](#behavioral-signed-normalization) and
  [environments](#behavioral-time-spanning-environments),
  [modifiers](#behavioral-modifiers-and-anchors), [transitions](#behavioral-transition-sugar),
  [patterns](#behavioral-scoped-patterns), [properties](#behavioral-models-and-properties),
  [lassos](#behavioral-finite-lassos) and [evaluation](#behavioral-finite-evaluation).
- **Worked models:** [walkthrough](#small-lean-model-walkthrough),
  [representative integration](#representative-compilation-and-gluing) and
  [complete telematics model](#complete-resolved-appendix-6-integration).
- **Shared foundations:** [span/navigation laws](#reusable-span-and-navigation-laws),
  [exact declaration images](#exact-declaration-image-semantics),
  [referent graphs](#reusable-referent-graph-construction),
  [metadata descent](#reusable-formalcd-metadata-descent) and
  [integer realization](#reusable-explicit-integer-realization).

## Reproducible Lean validation

`req~lean-validation~1`

The project pins Lean 4 and builds every module in the sibling `DPGraph`,
`FormalCD` and `Clafer` libraries of the single `clafer` Lake package. It treats
warnings as errors and rechecks every compiled project module with Lean's bundled
`leanchecker`, including examples and helpers not imported by the entrypoints.

Enforce `Clafer -> FormalCD -> DPGraph -> Mathlib`, including transitive imports
through helpers and roots; exercise `import DPGraph` and its public names without
the upper layers. Reject uncovered project modules and reverse dependencies,
testing rejection as well as the permitted graph.
The shared check command must fail if any
validation stage fails. This includes the DP-graph definitions, proofs and examples.

Full validation also requires the [Bend proof, comparison and mutation gates](../CONTRIBUTING.md#bend-validation),
including the retained [multiplicity](bend-multiplicity.md#lean-comparison-and-mutation)
and [initializer](bend-initializer.md#lean-comparison-and-mutation) witnesses.
Pin and verify tool identities, recheck proofs with BendTT, and retain diagnostics
and elaborated kernel input outside source. Mutations must preserve the independent
meaning, laws and proofs, exhibit the intended semantic disagreement, and fail the
intended proof obligation; unrelated failures do not qualify. Recheck the originals.
No proof holes, unsafe dependencies or foreign assumptions may discharge these
obligations. Bounded comparisons do not establish cross-language equivalence.

Run module discovery and its Python regressions before toolchain/dependency setup;
make that preflight available separately for development feedback. Report elapsed
time for build, kernel-check and test stages, identifying every kernel-checked
module in the output. CI streams the retained validation log while the check
runs and includes completed stage timings in its job summary, preserving the
IntentBond exit status even if log streaming fails. Batch module builds and
deduplicate overlapping kernel-check targets while retaining the complete
discovered inventory. Preflight success does not satisfy
the full validation requirement for Lean, build, validation or other executable changes.

After building, run the declaration/axiom audit and Lean/Python regression tests
before the more expensive kernel replay. Any failed gate stops later stages;
successful full validation still requires the complete kernel check.

Python tests may run in at most four isolated worker processes; CI uses two.
Discover the complete suite before partitioning, assign every test exactly once,
and require matching execution receipts and successful exits from every worker.
Reject missing/duplicate execution, discovery/setup failures, skips and silent
worker exits. Preserve per-worker logs and the aggregate inventory/result outside
source. Each worker owns its writable Alloy runtime and comparison evidence;
compiler/solver executions, candidate enumeration and assertions remain unchanged.
Cancellation stops active workers. All workers finish successfully before the
kernel stage may run; the default local command remains sequential.

Local and CI validation may instead run source-inventory preflight, its Python
regressions, document filename/link checks and validation-selection regressions when a
complete file-content and mode comparison with a frozen Git baseline proves that
only `README.md` or Markdown beneath `docs/` changed. Include additions, deletions
and nonignored untracked source. Only regular, nonexecutable Markdown qualifies;
other changed paths or modes, an unavailable baseline, an empty diff or uncertain
classification require full validation. Validation scripts, workflows, dependencies,
agent instructions and `.intentbond/scope.json` therefore require the full check.

Prepare the selection outside captured source and recheck its complete candidate
manifest inside the IntentBond snapshot before taking the documentation path.
A missing, malformed or stale selection falls back to full validation. CI selects
before provisioning Lean, the Haskell exporter or Alloy. Keep an explicit full-check
option and preserve the baseline identity, source manifests, selection reason and
actual check in evidence. Documentation validation does not claim new Lean validation:
IntentBond tracing, source matching and independent read-only semantic review
remain required, including review of changed mathematical claims and requirements.

CI may reuse unchanged compiled project modules through Lake's native artifact
cache, keyed by source contents, compiler options and transitive import traces.
Changed inputs must rebuild affected modules and their dependents; invalid source
must fail even when an earlier valid build is cached. The project inherits the
validation environment's cache setting, allowing `LAKE_ARTIFACT_CACHE=false` to
force fresh compilation in isolated snapshots. The shared check defaults caching
to disabled outside an explicitly enabled environment. Restore all artifacts to
the snapshot build paths before running the complete fresh kernel replay, axiom
audit and regression gates; cache hits never substitute for these checks.

CI and deployment-managed caches may also reuse pinned dependency artifacts.
Derive the optional Mathlib prefetch from imports in every discovered project
module and Lean test, including unimported helpers/examples and the pushout-cocone
dependency. Fetch their transitive dependencies through Mathlib's cache; an empty
inventory must not trigger a whole-Mathlib download. Cache failure must retain
the complete pinned source-build fallback.

CI persists native Lake dependency
and project artifacts and Mathlib downloads outside captured source, passing
their paths into the isolated check. Separate caches by OS, architecture, toolchain and dependency
manifest; save populated caches after successful validation and permit later
commits with the same dependency identity to reuse them. Always invoke the full
discovered module build so Lake validates every module's inputs before reuse;
never substitute an unchecked copy of a prior checkout's build directory.

Keep Mathlib downloads separate from evolving Lake build artifacts. Key the
download cache by the discovered Mathlib import inventory as well as dependency
identity, so changed imports can populate a new cache without uploading unchanged
downloads on every commit. Cache Python package downloads and pinned OFT/Alloy
jars; still install the pinned packages and verify each jar before use.

CI first restores a small exporter cache containing its executable, build manifest
and build-recipe digest. Validate all compiler/dependency, exporter-source/binary
and recipe identities before omitting compiler setup. Only a valid cache may avoid
restoring the Haskell build dependencies and installing build prerequisites.
Missing, changed or corrupt cache entries require rebuilding or a failing check;
they never authorize stale execution. Recheck the prepared exporter before exporting
its paths into validation. Keep actual compiler/solver tests and evidence generation
fresh, including on cache hits.

Audit declarations by their originating project modules, including private and
generated declarations regardless of namespace, with complete `import all`
coverage. Check Lean’s generated native constructor indices against their registered
implementation, exact tag-read body and logical result on every constructor.
Reject all other unsafe/partial definitions, new axioms and transitive axiom
dependencies outside `propext`, `Classical.choice` and `Quot.sound`; report these
standard axioms separately. Reject an empty audit or one missing actual `DPGraph`
declarations. Zero declarations in a future root only indicate scaffolding.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, itest

## IntentBond on every contribution

`req~intentbond-workflow~1`

Agent instructions require the pinned IntentBond development skill. The repository
maintains intent and requirements with OFT links and a nonempty scope. CI checks
pull requests using the base branch's scope and retains evidence; first adoption
explicitly checks the candidate baseline and requires review. Exit 4 retains
semantic review as pending. Failed checks block the CI job.
Lean and Bend implementation, proof and test coverage tags are imported from actual source
comments with original paths and lines. Use those source annotations as the
authoritative coverage links, without a duplicate Markdown declaration index.
Preserve mathematical explanations, assumptions and source correspondence in
the existing topic contracts and source map. Documents that fulfill documentation
requirements retain their own annotations. Require the source-import regression
to reject tooling that drops either language's tags.
The explicitly approved public-root migration expands only baseline `inputs`
and `review_paths` to `["."]`, preserving every other policy field and the actual
baseline commit. CI recognizes the exact original and migrated scope identities,
derives the expansion from the baseline and rejects arbitrary candidate policy
changes. Retain both identities and the transformation for independent review.

Covers:
- `intent~traceable-contributions~1`

Needs: impl, itest

## GitHub planning and tracking

`req~github-tracking~1`

Agents plan work as public GitHub issues, tracked by maintainers in the configured
private Project. Contributors and agents without Project access use public issues
and forks. The helper's explicit `--no-project` option creates or closes only the
public issue, leaving Project reconciliation to a maintainer; it must make no
Project calls and must still fail on a public-operation error. The default mode
retains Project tracking and failure reporting. The ticket helper
creates issues from body files, adds them to the Project, sets their status, and
supports later edits, comments, and closure. GitHub operation failures must be
reported as failures; if issue creation succeeds before Project tracking fails,
the helper reports the created URL so tracking can be retried without recreation.
The helper accepts `track --status ready` using the Project's live Ready option
ID, and fails if that option is unavailable. It does not infer dependencies or
change other tickets automatically. Use Todo → Ready → In Progress → Done:
Ready is actionable work with accepted hard prerequisites across both repositories;
selection and actual work move it to In Progress. A maintainer's merge
of a PR delivering the acceptance criteria communicates approval and acceptance
unless the maintainer explicitly leaves it pending. Agents must record the merged SHA, close
the completed issue and mark Done without seeking a second confirmation or a
separate review submission, following the
[acceptance policy](maintenance.md#maintainer-acceptance). Retain automation and
review evidence with their original meanings. An unmerged closed PR or successful
automation alone is not acceptance. Closed-as-not-planned prerequisites
are not accepted completion. Roadmap containers do not enter Ready. Manually
reconcile affected unstarted tickets after accepted closure, reopening, dependency
edits or scope decisions, without silently resetting active work.
Planning tickets do not authorize starting semantic implementation.

Covers:
- `intent~traceable-contributions~1`

Needs: impl, utest

## Focused public project documentation

`req~public-foundation~1`

The repository keeps its MIT license and provides contribution and
private security-reporting guidance, issue/PR templates, a brief README, and links
to the structural SoSyM publication and behavioral Clafer paper, their free access
versions, and the maintained Haskell implementation.

The README explains Clafer and the formalization's purpose for new readers,
states the established results and their limits, and provides clone/build
instructions, a command for checking an existing example, and clear routes to
documentation, contribution guidance, issue tracking and security reporting.
Link the first mention of Lean to its [official site](https://lean-lang.org/).
Keep detailed mathematical inventories in the canonical documentation rather
than requiring familiarity with paper section numbers at the entry point.

Link a [conceptual guide from structure to behavior](structure-and-behavior.md)
from the README and documentation map. Explain configurations and histories,
identity, environments and lifetime-scoped obligations with diagrams, using the
current corrected contracts and retaining their structural correspondence limits.

Maintain one [key proved properties guide](proved-properties.md) for readers who
want to understand the guarantees without reading Lean. Curate the major results
across all three roots and the behavioral extension. For each, state its meaning,
significance, essential hypotheses and limits; give exact Lean declaration/source
links and a focused contract link. Separate general and conditional results from
concrete example proofs and empirical comparisons, and cross-link the compiler's
companion account without attributing downstream guarantees to upstream semantics.
Keep requirement-to-proof links beside source declarations rather than duplicate
the trace graph in the guide. Review every summary against its actual statement.

Keep onboarding concise and link to clafer.org for language examples. Document
cache-assisted pinned setup, distinguish a Lean build from full validation and
state the latter's platform/prerequisite limits. Provide a minimal downstream
Lake example with an immutable published commit and matching toolchain, and
software citation metadata distinct from the source paper. Do not invent a
software DOI, release date or stable-API promise. A research snapshot is tagged
only after validation and independent semantic review of the selected commit;
keep its review disposition and evidence outside living documentation.

It distinguishes repository `gsdlab/clafer-semantics` from its single Lake package
`clafer`, with sibling public `DPGraph`, `FormalCD` and `Clafer` roots and the
dependency direction above. It distinguishes the delivered B.1 Definitions 1–5,
Theorems 1–2 and B.2.1–2 span operations (with the adopted [Q1](sources.md#span-composition-q1-research-for-4) reduction law),
B.4 Definitions 6–10 foundation, abstract B.5 model reduct and selected
Table 3/A.1 predicates (including the [common-target disjointness correction (Q8)](sources.md#predicate-contracts-and-the-accepted-q8-correction)) over a bounded semantic
graph, and the first `FormalCD` structure/name-preserving morphisms, from future
predicates, all-universes SetMap, universal realizability and the remaining
Clafer interpretation/integration increments.

It documents the delivered resolved
AST, typed core constraints, constraint boundary, individual Shapes, MCS
structural discipline, structural Compile and resolved-referent gluing.

It keeps private deployment configuration and credentials outside the source repository. Keep
[intent](intent.md) as the canonical overview, linking current architecture,
mathematical explanations, source citations, requirements and source traceability.

Use its documentation map to identify the authoritative location for each kind
of detail. Consolidate repeated explanations through links while retaining intent
and continuing requirement IDs, trace relationships and source citations. Redirect
incoming links when consolidating redundant documents. Explain internal decision labels by name and link to their defining
table; readers must not need issue history to understand a correction or contract.
Name capabilities, dependencies and proof limits in the prose. Link to the current
contract or annotated source for technical detail. Historical references must use
descriptive link text identifying the issue or pull request; do not use bare
numbers, number-only links or chains of tickets as explanations. Internal decision
references must link at each point of use to the relevant explanation or table
row, even when an earlier paragraph has already introduced the label.

Maintain the [documentation filename convention](../CONTRIBUTING.md#documentation-filenames)
and check maintained topic filenames during documentation validation. Document
moves update maintained references while preserving heading anchors and
commit-pinned citations. Read frozen records at their linked historical revision
to resolve relative links to former paths.

Keep frozen change records unchanged under their retention policy.
Follow the [documentation policy](../AGENTS.md#documentation): change comparisons
belong in PR descriptions and acceptance/execution evidence in external factory
artifacts. Retain controller-required historical snapshots and a concise current
plan until the retention policy permits removal.

Covers:
- `intent~formalization-foundation~1`

Needs: impl

## Small Lean model walkthrough

`req~lean-walkthrough~1`

Provide one manually resolved phone/optional-camera model within the existing
effective-core fragment. Explain its declaration IDs, object identities,
containment and 0..1 camera bound. Kernel-checked witnesses accept zero and one
camera and reject two. Discharge input validity and supported-fragment conditions,
and derive semantic satisfaction/non-satisfaction through the existing checker
correctness theorem. The walkthrough must distinguish manual source elaboration,
native evaluation and kernel-checked proofs; it adds neither parser correctness
nor configuration generation. Use SoSyM §5.3–5.5 and §6.2.2–5 through the existing
effective-core contract, with links to the detailed checker and telematics results.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## SoSyM reader companion

`req~sosym-reader-companion~1`

Maintain [corrections and clarifications](sosym-errata.md) as a concise companion
for readers of the hash-pinned publisher e-offprint. Give exact section,
figure, table or definition locators and one-based PDF pages including its two
cover sheets. Use published Appendix 1–6 numbering; retain explicit mappings for
legacy subsection aliases and source-to-code correspondences; preserve existing
heading anchors and update maintained links when modules move. Explain each
corrected reading and its reason, linking the accepted decision or source analysis
and relevant delivered proof/implementation evidence.

Cover the accepted composition, common-target disjointness, guarded version
constraint, top-level abstract-head and seven-association ownership corrections.
Clarify link/bag multiplicity, full formula bindings versus literal key and total
args, bounded self-description, guarded Appendix 5 clauses, gluing identity and
defaults, and Appendix 4 notation. Distinguish accepted corrections, clarifications,
explicit formalization choices and unresolved proposals. Do not present these as
publisher-issued errata or add new semantic claims. Link the companion from the
README, canonical intent and source map. Review its claims against paper passages,
issue decisions, merged history and the actual referenced Lean declarations.

Covers:
- `intent~formalization-foundation~1`

Needs: impl

## Source audit and three-layer roadmap

`req~formalization-roadmap~1`

Maintain the three reusable layers and explicit exclusions in [intent](intent.md),
the source-to-construct mapping in the [source map](sources.md), and representation
alternatives, dependencies and validation tasks in [architecture](architecture.md).
SoSyM is the primary structural semantic authority; the separate
[behavioral profile](behavioral-profile.md) identifies its behavioral paper and
reviewed departures. Identify exact sections/definitions/figures,
the inspected publisher e-offprint hash, edition/page convention and Mathlib commit.
Retain the preprint identity for historical provenance and free access.
Compare edition differences before changing a source-based semantic claim; do not
rewrite frozen records or versioned comparison manifests as if they used a later
source. Distinguish inspected full texts
and recovered-page subsets from abstracts, snippets and unavailable sources.
Record disagreements before selecting meanings; the compiler is supplementary
context and any use as evidence requires an immutable revision and a license check.

Acceptance of the [formalization roadmap issue](https://github.com/gsdlab/clafer-semantics/issues/2)
requires all of the following:

- Three phase milestones and a dependency-ordered backlog in the existing Project,
  linked from the maintained architecture.
- A source map with exact locators and the Mathlib pin, without compiler-driven semantics.
- A cross-check of all nine architectural decision areas, with alternatives,
  delivered evidence and explicit remaining validation tasks assigned to live issues.
- Honest available-source audit limits and dispositions of source disagreements,
  including gaps in 2003/2000 source coverage; recording a limit does not
  complete the missing-source research.
- PR review of maintained documentation, this scoped requirement and trace links.
  Research progress alone is not acceptance. Close the roadmap issue only after
  its deliverables are accepted and the implementing PR is merged; preserve
  its earlier discussion.

Distinguish proposed, proved and deferred theorem statements. This research
requirement adds no Lean theorem or mathematical implementation obligation;
later semantic increments require their own authorized scope. The existing
validation, IntentBond and GitHub-tracking requirements continue to apply.
Project-critical source research and the conditional sketch-extension assessment
have a separate [supporting-source assessment issue](https://github.com/gsdlab/clafer-semantics/issues/41).

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl

## Behavioral language profile

`req~behavioral-profile~1`

Maintain the versioned [behavioral contract](behavioral-profile.md), grounded in
arXiv 1807.08576v1 §§5–6 and the reviewed immutable 0.5.8 source profile's
T1–T14 errata, retaining the historical 0.5.7 profile and adopted D1–D5 meanings,
with source hashes, licenses and public decision locators. Keep an exhaustive
disposition matrix for modifiers, transitions/guards/chains, X/F/G/U/W, anchors,
all patterns/scopes, assertions/scenarios and their static prerequisites. Every
required row needs an owner, proof obligation and positive/negative fixture plan.
Separate proposed obligations from delivered declarations and accepted results.

Explicitly record reappearance, parent identity across lifetimes, parent-bounded
obligations and signed source negation, group counts, reference views and partial
integer boundaries. Unresolved choices must have public dispositions before
choosing definitions; deferral or scope reduction needs explicit review. A later
release SHA needs a recorded delta review. Preserve historical SoSyM and static
oracle baselines. The initial slice does not reduce the completion scope.

After accepted integration and maintainer-selected retirement of `behavioral`,
feature PRs target `main`; downstream uses immutable accepted upstream pins.
Current CI follows the manifest-selected validation policy above. The completed
behavioral integration required full build, tests, kernel, layer/axiom and
traceability gates. Review actual branch-protection settings
without weakening main. Require independent semantic review before merge,
recognize [maintainer merge acceptance](maintenance.md#maintainer-acceptance),
explicitly close completed issues after non-default-branch integration, and retain
the ordered final S7/C10/S8/C11 gates. This requirement delivers a contract and workflow, not
behavioral implementation or authorization to merge main.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl

## Behavioral structural compatibility

`req~behavioral-structural-compatibility~1`

Supply an independent resolved behavioral structural core covering own/inherited
effective groups, authored abstractness, ordinary inherited fields, nested abstract
types under concrete parents, refined containment parents, and inherited/refined
references. Preserve source-permitted concrete supers; S10's backend restriction
does not narrow source admission. Require rooted live containment, fixed typed
actual parents, authored-abstract coverage, reference endpoint validity, multiplicity
and complete effective-group bounds. The separately composed
[aggregate abstract extension](abstract-multiplicity.md) adds authored global
bounds and reuses nested bounds through its source projection. Context views
restrict existing identities
and parents. Keep effective-default elaboration downstream and its adopted policy
unchanged. Prove an exact validity equivalence on the historical guarded common
fragment without relaxing its guards or changing its snapshot/constant theorems.

Classify every S1–S11/T8/T10/T11 prerequisite in the
[structural contract](behavioral-structure.md). B32 adopts the accepted hard
initializer extension: `=` is an aggregate equation at every live attachment
state; `:=` uses the classified instance-birth, parent-birth or global time-zero
clock, with optional explicit selection independent of multiplicity. The
[clock-selection contract](behavioral-initializers.md#explicit-clocks-and-static-agreement)
retains per-head static meaning for explicit plural concrete instance clocks;
aggregate agreement needs scalar-RHS or at-most-one-head premises. Both use a
declaration-level presence guard, imposing no RHS definedness
on empty heads. General Boolean evaluation remains strict. Preserve the
historical SoSyM checkpoint and explicit `Initializers.Legacy` strict API. Supply admitted richer structural models and negative
wrong-group, authored-abstract, reference-key and endpoint witnesses. No required
structural matrix row may be left without an implementation or a reviewed
disposition and named downstream obligation.

Reuse the independent
[initializer equations](behavioral-structure.md#candidate-initializer-equations)
in production elaboration.
Its declaration-level presence guard requires RHS definedness and target-image
equality only for nonempty heads, including collections at parent birth. Static
`=` and `:=` use the same guard. Single-reference temporal initialization checks
each head's birth; collection initialization checks each parent's birth and
imposes no later obligation within that parent lifetime. Keep general Boolean
definedness strict and cardinality/reference validity independent of the guard.
Prove exact static/constant-trace and every-live agreement under explicit stable
live/context/head/target/RHS observations, allowing a constantly undefined RHS
behind an empty guard. Retain the old strict-implication counterexample and
defined-empty, undefined, late-birth and rebirth witnesses. Prove production
elaboration agreement and derive original-context transport from resolved
ownership and capture-avoiding frames. Frontend provenance and backend
preservation remain independent downstream obligations.

Formalize the pre-resolution lowering contract for compile-time indexed finite
sequences (`T[N]`, multi-dimensional shapes, inclusive slices `a[lo..hi]`,
wildcards `a[*]`, partial trailing subscripts, static `for` loops and `if/else`)
and demand-driven parameterized abstraction monomorphization
([indexed-sequence contract](behavioral-structure.md#indexed-finite-sequences-and-demand-driven-monomorphization)):
prove the row-major flattening bijection, zero-dimension collapse, and
zero-length array non-instantiation (`MonoTable.requestIfNonEmpty` /
`zero_dim_no_request`, with an eager-monomorph UNSAT boundary witness showing
that emitting an unreferenced `abstract Word_0 1..2` with 0 subtypes leaves 0
admissible traces), exact agreement of `balancedUnion` with indexed unions,
relational join distribution, and empty-slice typed `.dref = ∅` semantics,
inclusive `forRange` unrolling, scope-qualified and canonicalized `ArgKey`
memoization (`C1.Local` vs. `C2.Local` separation and `n[1+1] = n[2]`
deduplication), bidirectional alpha-hygiene against immediate `ownNames`,
inherited `superNames`, AND descendant `subNames` (with both upward
`superScope` and reverse-order subtype collision counterexamples), the two-way
`AbstractMultiplicity.Valid` boundary between independent per-monomorph
multiplicities and a single shared abstract multiplicity, and temporal
preservation of additive T1 `EverLive`/`WithinScope` decomposition and per-slot
`initial`/`final`/`finalref`/`finaltarget` modifiers, with a parallel Bend 2
companion slice and mutation gate.

Covers:
- `intent~formalization-foundation~1`
- `intent~parallel-bend-formalization~1`

Needs: impl, proof, utest, itest

## Behavioral initializer contract and supported forms

`req~behavioral-initializer-contract~1`

Maintain the accepted [initializer contract](behavioral-initializers.md), including
authored/defaulted multiplicity provenance, inherited clocks and original collection
scope, global time-zero initialization for parentless abstracts with explicit
unrestricted bounds, bag target-set equality, and the independent presence guard,
head cardinality, reference totality and key obligations. Reuse ordinary child and
inherited group defaults; constraints on counts must not reclassify initializers.
Conjoin own and inherited obligations without replacement.

Supply an independent resolved classifier and explicit unsupported-form diagnostics.
Parentless abstract shorthand admits omitted or explicit unrestricted bounds only;
the explicit-clock extension below admits other valid authored bounds when
composed with aggregate abstract multiplicity.
Per-instance abstract initializers require a scalar RHS in static and temporal
models. Justify a conservative bound analysis against the existing partial evaluator,
with declaration/navigation leaf certificates independent of initializer satisfaction.
Admit duplicate literals and intersections with scalar operands; do not use arbitrary
constraints to prove scalarity or discard partial operand obligations. Preserve source
name/type/range errors independently of presence; well-formed constraint conflicts
remain model constraints, not unsupported forms.

Prove aggregate/per-instance static agreement in a shared original environment,
using scalar RHS observations for abstracts or at-most-one head bounds for concrete
singles, and root-context reduction to time zero. Keep the stable
observation assumptions of the existing constant-trace theorems explicit. Retain
the multi-target abstract counterexample and structurally admitted positive/negative
witnesses for late births, removal, exactly-one replacement, two clocks, global
cross-parent/late-parent initialization, bag repetition and cardinality conflicts.
Cover defaulting, rejection of bounded parentless shorthand without a clock,
scalar admission and diagnostic
distinctions. Do not equate an impossible nonempty birth with a permanently absent
declaration or an unsatisfiable whole model.

Integrate the classifier and equations into production elaboration. Its resolved
input retains authored multiplicity and original declaration identity; name/type
checking and sound leaf certificates precede semantic use. Preserve complete
partial RHS observations through a separate original-context frame, including
captured values, binder extension, direct navigation during absence, evaluation
time, and temporal operators/anchors in full formula value conditions. Value
conditions use raw truth and strict definedness of the condition and both branches.
Only generated outer initialization anchors change attachment. Prove agreement
with the chosen `initially` expansion and with static aggregate meaning on the
supported domain. Derive stable primitive observations on constant embeddings;
do not infer stability of temporal conditions from structural constancy alone.

Conjoin all obligations along resolved super edges without reclassification or
scope narrowing. Prove conditional per-lifetime `finalref`/`=` equivalence using
stable original RHS observations; keep changing and later-undefined RHS
counterexamples and the separate `final` head-stability requirement. Retain
source/elaboration witnesses for temporal attachment, inherited/root contexts,
parent replacement, simultaneous dependencies and mixed initializer conflicts.
Initializers remain backend-independent hard constraints. Frontend lookup,
authored provenance, backend preservation and temporal-let reference compatibility
remain separately owned; no default optimization or assignment execution is added.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Independent initializer clock selection

`req~initializer-clock-selection~1`

Implement the [explicit clock contract](behavioral-initializers.md) of #194.
An authored instance/collection choice takes precedence over multiplicity-based
shorthand for its own `:=` only. Instance checks every head birth, including late
birth and rebirth. Collection checks the complete declaration view at every
birth of the original declared parent, or globally at time zero for a parentless
abstract. Actual realization parents must not reclassify global obligations.
Support both choices across valid finite/unbounded bounds; retain authored
omission, explicit-bound provenance and every previously supported shorthand.
Keep `=` and ordinary strict Boolean meaning unchanged.

Compose bounded parentless abstract admission with the accepted aggregate count
contract, retaining every-state counts independently of initializer satisfaction.
Require an explicit choice for a parentless abstract `:=` carrying an authored
bound other than unrestricted, and provide a missing-choice diagnostic. Validate
ranges before clock choice and retain abstract per-instance scalar admission.
Admit plural concrete per-instance forms without an additional scalar restriction:
a multi-target RHS conflicts with each active singleton equation. On a constant
trace the explicit instance meaning is per-head; aggregate static agreement
requires an independently established scalar RHS or at-most-one head view.
Do not extend the old compatibility theorem without those premises or erase the
explicit choice during static-first elaboration.

Preserve inactive guards, defined-empty versus undefined, complete original RHS
frames, inherited collection scope and conjunctive own/inherited obligations.
Prove classification/bound independence, production elaboration and ordinary-core
truth/domain agreement. Keep old supported-form results and add both-clock
witnesses across finite/unbounded bounds, late births, head/parent rebirth,
cross-parent globals, inherited narrowing, duplicate bag targets and inactive
undefined RHSs. State the extension's source disposition against behavioral §5
Definitions 3–5 and §6.1, without claiming existing parser or backend agreement.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral references and partial atoms

`req~behavioral-reference-atoms~1`

Resolve the nearest declared reference while preserving head identity and one
current target per head across refined reference views. Require live typed
endpoints and set uniqueness in each declaration's containment fiber; preserve
bag occurrences, including repeated targets. Supply separate heads, assignments
and target-image observations for later modifiers. Resolved support bindings must
retain full link carriers and repeated map occurrences; target-map links retain
their intermediate heads. Prove endpoint typing from declaration roles and state
validity, with heterogeneous actual-parent navigation kept explicit.

Integrate captured identities/sets, current navigation, live-filtered standalone
this, direct actual-parent navigation and domain-before-binding quantification.
Prove all-constructor agreement with the static evaluator on singleton-compatible
environments and live this; keep runtime typing and strict extraction obligations
explicit. Provide resolved primitive expressions for finite-set coercion, strict
extraction, cardinality, mathematical arithmetic, extrema and occurrence-indexed
folds. Prove finite observed references give defined primitive coercion under
target-domain typing without assuming a finite integer universe.

Integrate partial atoms/domains with the accepted signed temporal meaning through
a separate strict definedness judgment. Require all Boolean operands and every
quantified member defined; temporal operands must be defined throughout the
remaining uninterrupted parent interval, next only at its next active state,
and lifetime-anchor bodies only when triggered. Undefined formulas have neither
polarity. Prove completion independence, exact total-observation compatibility,
static-atom agreement and guarded reuse of normalization/lowering. Include
structural/current-navigation, infinite-primitive/finite-observation, repeated-head
aggregation, zero-divisor, quantifier, cancellation and absent-context witnesses.
Backend agreement retains explicit nonzero-divisor and intermediate-range
obligations with the encoding owner; it is not a source wraparound rule.

Absent and never-live heads have no raw reference tuples under state typedness;
observation filtering must not repair a malformed candidate. Prove empty raw,
inherited and captured dereference images under their respective hypotheses.
Keep relational equality/inequality, empty-to-zero coercion, strict extraction
and undefined arithmetic distinct: empty differs from every singleton, coerces
to zero, fails strict extraction, and is a zero divisor after coercion. Undefined
atoms have neither source polarity at active observations. Do not infer presence
from every arithmetic comparison or promise elimination of unrelated trace
symmetries.

Extend primitive behavioral observations with fixed-width bitvectors (`bv<w>`,
`w ≥ 1`) in [`BitVector`](../Clafer/Behavioral/BitVector.lean) while keeping
unbounded mathematical integers unchanged: explicit finite bitvector realizations
(`BitVec w ≃ Fin (2 ^ w)`), strict exact-singleton scalar extraction matching
[D3](behavioral-profile.md#decisions-requiring-contract-review) strict
partiality and historical `IntegerRealization.extract` without empty-to-zero or
multi-element coercion (explicitly contrasted with behavioral integer-set
coercion `IntegerObservation.coerce` adopted under
[D3](behavioral-profile.md#decisions-requiring-contract-review)/[S11](behavioral-structure.md#source-dispositions-and-downstream-obligations)),
same-width modular wrapping arithmetic, bitwise operators, total SMT-LIB2
shifts (including sign-bit preservation `ashr_msb` and in-range/overshift
witnesses), modulo-`w` rotates (proving inverse/period laws and the
non-power-of-2 negative-count boundary on `bv6`),
[D3](behavioral-profile.md#decisions-requiring-contract-review) strict partial
`udiv`/`urem`/`sdiv`/`srem` returning undefined at divisor zero (contrasted
with SMT-LIB2 total `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem` and defined wrapping
`sdiv INT_MIN (-1)`, with truncated-division agreement `sdiv_eq_ofInt_tdiv` and
`sdiv_toInt`), unsigned/signed comparisons, width-changing
`slice`/`concat`/`zext`/`sext` with width-checked wrappers
(`ValidSlice`/`ValidExtend`, `sliceChecked`/`zextChecked`/`sextChecked`) and
strict `Option` evaluation helpers (`*Eval`), integer conversions (`toUInt`,
`toSInt`, `ofInt`, biconditional `literalFits_exact`), wrapping
occurrence-indexed folds (`sum`/`product`), and unsigned `min`/`max` extrema
whose empty result stays defined empty and fails strict extraction. Provide
kernel-checked Lean witnesses and a Bend 2 companion slice with BendTT proofs,
zero-divisor mutation gate, and direct Lean oracle comparison.

Formalize the [strict-definedness quantifier pruning and symmetric-pair folding contract](behavioral-formulas.md#strict-definedness-quantifier-pruning-and-symmetric-pair-folding):
prove both-sign `Satisfies` short-circuiting for `implies`, `and`, and `or` if
and only if the skipped branch is `Defined`, static singleton and disjoint-bound
inequality requiring at least one non-empty side (with the optional `∅ = ∅`
counterexample), definedness symmetry and diagonal definedness obligations for
pair folding and disjoint guards, and a concrete truth-symmetric yet
definedness-asymmetric folding counterexample.

For finite-domain set-intersection lowering, prove exact agreement between
`#(A ∩ B) op k` (and `no`/`some`/`lone`/`one`, including 2-SAT exclusion clauses
for `no`) and pseudo-Boolean indicator sums over a covering finite domain `D` across
all six comparison operators and arbitrary integer thresholds, while preserving
strict D3 `Option` definedness and rejecting uncovered-element undercounting or
undefined operands. Prove exact disjoint clique-cover bounds (`∑ c_i ≤ |D|` and
unique domain coverage at saturation `∑ c_i = |D|`), and prove strictly monotonic
and antitone lookup comparison rewrites alongside the non-strict monotonic plateau
obstruction, with executable witnesses and a parallel Bend 2 companion slice. See
the [finite-domain set-intersection contract](behavioral-structure.md#finite-domain-set-intersection-lowering-clique-covers-and-monotonic-lookups).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral inherited-reference observation

`req~behavioral-inherited-reference-observation~1`

Resolve the nearest declared reference along a super chain: a declaration's own
reference stops lookup, while a basic declaration follows its super. Keep this
lookup separate from name resolution, a preflattened effective-reference table,
and reference-target identity. Prove uniqueness and ancestry of the owner, with
an actual target at every successful owner. Raw cyclic/all-basic inputs must not
invent an owner; existence on admitted richer models remains a separate obligation.

Observe an inherited dereference by restricting the owner's current relation to
the subtype's existing head extent. Prove agreement between views sharing an
owner on shared head identities, own-reference agreement, functionality and live
target validity under the existing trace-validity hypotheses, and emptiness at
an absent head, including an empty target-image set. Check nearest ownership,
two bag heads at one target, changing targets and disappearance. These observations do not assert richer structural
admission or agreement between distinct redeclared reference owners; those are
separate structural compatibility obligations in the [audit](behavioral-structure.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral integer-set conversion

`req~behavioral-integer-coercion~1`

Provide the reviewed D3 arithmetic conversion of a finite observed set of
integer objects to the sum of its distinct values. Empty observations contribute
zero; singleton observations agree with the existing exact extraction. Preserve
all mathematical integers without introducing a backend bit width. Require
finiteness of the observed set and membership of every object in the explicit
integer realization; infinite or off-domain observations remain undefined.
An undefined expression is not a defined empty set and must not become zero.

Keep relational presence and equality unchanged, so an empty collection remains
different from a present zero. Keep `IntegerRealization.extract`, `Expr.integerOf`
and the historical static denotation unchanged. The new conversion is explicit
in the behavioral interface; source elaboration must choose the right operation.
Sum each distinct target once in this conversion. Aggregation over reference
heads retains occurrences and is a separate operation. Prove finite/domain
definedness, empty/singleton equations, and agreement on the entire defined
domain of strict extraction; check multiple values, repeated targets, arbitrary
integers and rejected observations. See the
[structural and arithmetic contract](behavioral-structure.md#integer-set-conversion).
Operator definedness, extrema and explicit occurrence-sensitive aggregates are
specified separately below.

Covers:
- `intent~formalization-foundation~1`
- `intent~parallel-bend-formalization~1`

Needs: impl, proof, utest, itest

## Behavioral mathematical arithmetic

`req~behavioral-integer-arithmetic~1`

Provide the reviewed D3 scalar operations on mathematical integers: addition,
subtraction, multiplication and unary negation, together with division truncating
toward zero and its matching signed remainder. Division and remainder are
undefined at a zero divisor, including zero divided by zero. Undefined operands
propagate through every operation, including multiplication by zero. A defined
empty collection contributes zero through the separate integer-set conversion;
it does not make division by that value defined.

Do not introduce bounded wraparound or machine overflow into source meaning.
Backend agreement needs separate domain and range hypotheses. Prove the exact
operator domain, the quotient/remainder identity, missing-operand propagation
and agreement with the unchanged historical scalar addition/subtraction.
Check signed operands, every zero-divisor case, empty numerator/denominator and
values beyond machine range. See the [arithmetic contract](behavioral-structure.md#mathematical-arithmetic).
This scalar interface does not itself provide a temporal expression grammar,
aggregate semantics or an Alloy/Choco encoding-correctness theorem.

Covers:
- `intent~formalization-foundation~1`
- `intent~parallel-bend-formalization~1`

Needs: impl, proof, utest, itest

## Behavioral finite integer aggregates

`req~behavioral-integer-aggregates~1`

Provide explicit sum and product over finite occurrence-indexed observations.
Separate reference heads contribute separately at equal integer targets; implicit
integer-set coercion retains its distinct-target meaning. Empty sum is zero and
empty product is one. Require every contributing value defined, and reject an
infinite occurrence collection even if its values coincide or contain zero.
Frontend expansion of aggregate operands must preserve the intended occurrences;
a syntactic union split into separate aggregates is not a deduplicated head union.
For compile-time indexed sequence slices lowered via `balancedUnion`, prove exact
cardinality and `Fold.eval` additivity across pairwise-disjoint slots alongside
an explicit aliasing counterexample showing the deduplication discrepancy when
indices overlap, plus empty-slice neutral fold laws (`hi < lo` or `n = 0` gives
`Fold.sum.eval = some 0`, `Fold.product.eval = some 1`) preserving typed empty
semantics.

Provide filtered comprehension aggregates (`sum`/`product` with `where` filter
predicates) with
[D3](behavioral-structure.md#captured-static-atoms-and-partial-temporal-composition)-strict
domain finiteness and filter definedness across the entire domain, while
requiring body definedness only on selected elements and returning `0`/`1` on
empty selected sets. Evaluate comprehension filters using raw value-barrier
truth (`Formula.raw`) guarded by strict `Formula.Defined`, matching
`Initializers.Transport.condition` and `one`/`lone` counting barriers, so
classical filter complementation and partition additivity hold even under
[T2 parent-lifetime cancellation](behavioral-formulas.md#attachment-and-cancellation)
and agree with positive signed `Formula.Satisfies` on temporal-free filters.
Prove exact unconditional equivalence with non-strict guarded-term lowering,
exact agreement with naive
[D3](behavioral-structure.md#captured-static-atoms-and-partial-temporal-composition)-strict
`ite` lowering when the body is total on the domain, and kernel-checked
counterexamples for missing unselected bodies (e.g., strict singleton extraction
`IntegerExpr.extract` as opposed to
[D3](behavioral-structure.md#captured-static-atoms-and-partial-temporal-composition)
empty-to-zero `IntegerExpr.coerce`, or partial expressions such as division by
zero), undefined filters, infinite domains, and bag-reference double-counting.
Prove inverted set-reference equivalence (`Structural.Keys` injectivity for
`.referenceSet`) and lift filtered comprehensions over finite `CollectionExpr`
domains, `Formula` filters and `IntegerExpr` bodies under `Structural.Valid`.

Provide minimum/maximum as selectors of integer objects in finite observations.
The empty observation yields a defined empty collection, so presence/equality
remain empty while arithmetic conversion gives zero. A nonempty finite integer
observation selects exactly one observed object with the extremal value. Reject
infinite or noninteger observations. Prove domain, selection, singleton and
empty-conversion laws, with positive/negative witnesses for repeated targets,
missing values, infinity, nonintegers and the empty-versus-zero distinction.

Prove the set-reference weighted membership-indicator sum equivalence from
`Structural.Keys` `.referenceSet` injectivity, retaining strict D3 partiality so
selected targets require defined attributes while unselected `none` attributes
contribute zero, alongside the bag-reference multiplicity decomposition and
duplicate-head undercounting boundary. Formalize functional-partition duality
between `one`/`lone` quantifier forms and live-scoped `owner : T → Option P`
assignments, proving per-bin indicator-load agreement, absent-parent zero load,
global bin-packing load and cardinality conservation (including the `Unused` bin
for `lone`), per-bin multiplicity bounds, and the shared-item counterexample
violating conservation. Formalize optional-parent constraint guarding, proving
vacuity of `Constraint.nested` when an optional parent is absent and showing that
dropping the parent-liveness guard to emit an unconditional global negation turns
a satisfiable model into false UNSAT. Provide matching Lean 4 witnesses and a
Bend 2 companion slice verified by BendTT proofs, a bag-reference indicator-sum
mutation gate and direct canonical Lean oracle comparison.
See the [aggregate contract](behavioral-structure.md#aggregates-and-extrema).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral structural and repository boundary

`req~behavioral-structural-boundary~1`

Specify the behavioral extension under `Clafer/Behavioral`, with an optional
`Clafer.Behavioral` entry point in the single `clafer` Lake package. Preserve
structural imports and `Clafer -> FormalCD -> DPGraph -> Mathlib`; no generic
temporal lower-layer framework is presumed. Keep independent source meaning,
source normalization and lasso correctness upstream; executable IR, frontend,
independent Alloy target meaning, encoding and compiler-specific proofs remain
downstream, with one-way dependencies.

Use infinite traces for meaning, finite lassos only through a separately justified
unfolding/evaluation contract. Specify stable identity/type/parent data, live
carriers, reference occurrence identity and loop-edge/lifetime obligations.
State snapshot agreement and constant-trace embedding only for their actual
common structural domain, with explicit environment/definedness hypotheses for
atom reuse. Do not identify pointwise structural correctness with temporal
preservation or bounded checking with unrestricted completeness. New meanings
must not silently change the existing structural checker/importer profiles.

The [contract](behavioral-profile.md) records interfaces and theorem obligations;
the [qualification inventory](behavioral-qualification.md) links the actual Lean
artifacts and their assumptions. This documentation requirement is separate from
the implementation and proof requirements below.

Covers:
- `intent~formalization-foundation~1`

Needs: impl

## Behavioral shared identities

`req~behavioral-identities~1`

Represent identities independently of time, names and dereferenced targets, with
one concrete direct type and actual parent per identity. The synthetic root has
its unique root type and no parent; every other identity has a typed actual
parent. Abstract declaration roles and actual parents remain distinct. Preserve
that parent across all lifetimes, including absence and reappearance, and derive
the synthetic-root parent for top-level instances. Preserve distinct reference
heads at equal targets through snapshot projection. Reject parent reassignment
and target-based occurrence collapse with kernel-checked witnesses.

Follow the [trace contract](behavioral-traces.md) and behavioral paper §5
Definitions 1–3/5, with pinned errata T1/T11. Keep these declarations in Clafer.
Under fixed-parent T1 identities, static per-parent disjoint-slice atom
partitioning (`DisjointParentSlices`) and pure-future LTL `Releases`
first-appearance sibling-slot symmetry breaking (`FirstAppearRel`,
`FirstAppearOrderedRel`) preserve equivariant `Model.Asserts` and
`Model.Possible` outcomes (including reappearance, simultaneous births under
ordered parents with `card.high ≤ 1`, never-alive atoms, and lasso unfoldings),
while respecting the explicit non-equivariance, cyclic mutual-reference, and
`card.high ≥ 2` strict-order soundness boundaries documented in the
[k-induction contract](behavioral-k-induction.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral infinite traces and lifetimes

`req~behavioral-traces~1`

Define infinite natural-time traces with fixed identity/type/parent information,
changing presence and changing reference relations. Do not require a finite
identity pool, forbid reappearance or silently filter invalid dereference data.
Validity requires an always-live synthetic root, parent presence for every live
child and the stated structural state obligations. Statewise satisfaction alone
does not permit changing the identity correspondence between times.

Define lifetime starts at time zero and every absent-to-live boundary, and ends
at the last live state before absence. Prove their boundary laws and the constant
trace laws. Supply nontrivial valid reappearance, parent replacement, repeated
identity and changing-reference witnesses, plus orphan rejection. Apply the
[trace contract](behavioral-traces.md) and paper §5 Definitions 2/5 with T1/T7/T13;
formula satisfaction, modifiers and finite-lasso justification remain separate.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral live-carrier structural bridge

`req~behavioral-snapshot-bridge~1`

Project each valid trace state to the existing structural semantics on its live
carrier, with an injective embedding into the shared identity carrier. Prove
`StructuralSatisfies`, including ambient coverage of that live carrier and exact
containment-fiber/group-union cardinality transport. Absent or unused pool atoms
must not be forced into live root objects. Retain complete reference occurrences.

For the common `EffectiveCore.WellFormed`/`Supported` fragment without temporal
modifiers or constraints, embed a satisfying structural configuration as a
constant trace given explicit valid static identities and exact direct-type,
head-closure and parent/containment correspondence. Retain the witness-existence
obligation; do not infer it from arbitrary overlapping extents. Recover every
configuration field through the live-carrier equivalence, and exhibit concrete
bag and inherited correspondence witnesses. Check unused atoms and occurrence
separation. Keep the [precise hypotheses](behavioral-traces.md#projection-and-constant-embedding),
source locators, actual Lean trace links and independent-import checks together.
Do not change existing static Compile/checker contracts or claim temporal
preservation from pointwise structural agreement. The separately composed
[aggregate abstract extension](abstract-multiplicity.md) transports complete
global heads and nested fibers to live snapshots under its richer validity.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral past-time foundation

`req~behavioral-past-foundation~1`

Define strong/weak previous, once, historically, since and triggered over
independent inclusive history intervals bounded by the original attachment's
parent's current lifetime. Prove agreement with guarded ordinary-past encodings,
the stated dualities and ordinary meanings under a permanently present parent.
Preserve time zero, current-state endpoints, parent gaps and rebirth; a late-born
child may observe earlier events in its parent's uninterrupted lifetime. State
absent-parent behavior explicitly. Check positive and negative boundary witnesses,
including the insufficiency of the existing predecessor-bearing lasso clock for
nested past. Follow the [past contract](behavioral-past.md); this foundation does
not extend the existing formula/core grammar or finite evaluator.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Initializer birth tests with past operators

`req~behavioral-initializer-birth-test~1`

Prove that a currently present head is born exactly when its captured identity
has no previous declaration membership, assuming stable declaration selection,
membership/liveness correspondence and enclosing guard presence. Lift this law
to the accepted independent per-instance initializer equations without changing
RHS values, original environments or inactive-birth definedness. Include time
zero and rebirth and state the insufficiency of changing filtered head sets.
Prove independence from the particular enclosing guard under those hypotheses.
Retain a checked counterexample to replacing the declaration guard with strict
source implication when the inactive RHS is undefined. Follow the
[birth-test contract](behavioral-past.md#initializer-birth-tests); complete syntax
elimination and compiler preservation remain separate integration obligations.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Past formulas, domains and core lowering

`req~behavioral-past-formulas~1`

Extend resolved formulas with strong/weak previous, once, historically, since and
triggered under the selected parent-lifetime policy. Specify both signs before
lifetime lowering, preserving existing future clauses and raw counting barriers.
Use ordinary previous and since as core primitives; derived past operations may
lower into those primitives and classical connectives. Prove normalization and
lowering for every constructor and preserve completion independence on the strict
partial domain. Previous requires a defined operand only at an available previous
state; other past operands require definedness throughout the active parent
history, including the current state. No missing observation becomes a Boolean
value. Lower initializer birth guards into separate truth and domain obligations,
so inactive births do not demand a defined RHS. Retain original attachment and
captured identities, including explicit initializer clocks and the independent
aggregate-count composition. Follow the [past contract](behavioral-past.md).

Expose modifier obligations at the same ordinary core boundary, eliminating
birth/end anchors as well as rich modifier operations. Finality may reuse
capture and next; availability of past does not require a past-based encoding.

For raw formulas with total observations, compare recursive surface anchor
expansion before lowering with expansion in the lowered core. Require an
anchor-free result at every binding depth, including evaluation outside the
context's lifetime. Retain the independent signed and partial source contracts.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Exact checking of mixed past and future

`req~behavioral-past-verification~1`

Compile mixed formulas into finite deterministic machines carrying sufficient
history for previous and since. Preserve captured quantifier identities and let
sets. Prove agreement with independent infinite core meaning at every absolute
time, including first and repeated loop visits. Future search must use a proved
finite-state bound and terminate on a repeated complete state; it must not
identify histories from equal base clocks or use an arbitrary unrolling horizon.
Avoid enumerating product state spaces merely to obtain their cardinality.
Compose the evaluator with source normalization, strict partial checking and
implicit always over attached constraints. Preserve malformed, unsupported,
undefined, violated and satisfied outcomes. Check nested mixed operators,
parent rebirth, changed captures and the established future regressions under the
[finite verification contract](behavioral-verification.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral formula meaning and attachment

`req~behavioral-formula-denotation~1`

Give independent infinite-time meanings to X/F/G/U/W over the accepted traces.
Each live applicable context starts its attached constraint at every time. Bound
each temporal obligation by that context's fixed actual parent's remaining
uninterrupted lifetime; use an always-present bound for synthetic-root context.
Context disappearance alone does not cancel an obligation. A parent gap cancels
it permanently, including when that identity later reappears; U still requires
its left operand before cancellation. Initial/final anchors refer to the context's
birth/last-live state, including zero and repeated lifetimes. State the exact
root/persistent-parent laws and attachment distinctions.

Under the [accepted absent-reference reading](behavioral-formulas.md#absent-references-and-value-obligations),
prove the same-identity next-state value obligation, its contradiction with
required child disappearance, and the contradiction between next-state values
3 and 4 while the parent survives. Distinguish a rejected candidate from
whole-model UNSAT: the latter requires an issued obligation and forced
disappearance in every candidate. Later child rebirth cannot repair a missed
next-state obligation; parent rebirth cannot resume a cancelled one. Retain
positive witnesses for survival, parent cancellation, empty-set inequality and
disappearance without a future obligation.

Follow the [formula contract](behavioral-formulas.md), behavioral paper §5
Definitions 4–5 and §6.1 as changed by T2/T3/T7. Prove operator lowering and
context/lifetime rules and provide valid-trace cancellation, reappearance,
source-versus-parent attachment, U/W and anchor witnesses. Prove both-sign
symmetric-pair folding for `all`, `some`, and `no` (`disj` and non-`disj`) and
retain kernel-checked soundness boundaries for `one`/`lone` pair counting and
non-associative commutative operations under [quantifier pruning and symmetric-pair folding](behavioral-formulas.md#strict-definedness-quantifier-pruning-and-symmetric-pair-folding).
Formalize general `X`-distribution equivalences across all Boolean connectives
and conditionals (`not`, `and`, `or`, `implies`, `iff`, `xor`, `ite`) for
arbitrary temporal subformulas under T2 parent cancellation and strict D3
definedness, executable common-`X` extraction (`extractCommonNext` and maximal
iterated `extractNextDepth`), past-disjunct factoring (`p || X a` ↔ `!p => X a`),
frame-constant always-defined `letSet` lifting across `X`, `X^k`, `G`, and `F`
(including occurrence-bag preservation and shadowing hygiene for
`SUM_VALUES`/`PRODUCT_VALUES`), and concrete negative boundary witnesses for
mutable `let`/quantifiers, non-`X` future combinations, dropped occurrences,
and leaked outer occurrences on shadowing.
Keep ordinary temporal logic separate from the source signs and from any finite
representation.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral signed normalization

`req~behavioral-signed-normalization~1`

Define positive and negative source judgments independently of a normalizer and
compiler output. Source negation flips polarity before lifetime bounds. Specify
X/F/G/U/W and anchor sign rules, Boolean implication/equivalence/xor/conditionals,
all/some/no propagation, and the classical one/lone barriers including their raw
counting bodies. Keep Lean meta-level negation and assertion failure classical.
Prove normalized shape, all-constructor agreement, lowering agreement and their
composition, including binders and attachment. Establish ordinary classical
polarity on total temporal-free observations without applying static `Expr.not`
to temporal source formulas.

Supply contrasting valid-trace witnesses where F error and its source negation
both hold after parent cancellation, where negating the lowered F fails, and a
theorem excluding both F polarities for a total atom under persistent-parent
assumptions. Include nested negation, Boolean combinations and quantifier/counting
boundaries. Prove universal signed polarity coverage (`f⁺ ∨ f⁻`), strict
classicality and `+`/`-` disjointness on `IsClassicalPast` (past-only without
`initially`) vs. `initially` polarity overlap inside conditionals, and the
`Formula.raw` (`one`/`lone` counting-barrier) and negative-`.truth` boundaries
for `X`-distribution under parent death. Apply the [signed formula contract](behavioral-formulas.md#signed-source-meaning-and-normalization)
and pinned temporal erratum T2; do not infer unrestricted classical contradiction
for source negation or claim compiler preservation from normalization alone.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral time-spanning environments

`req~behavioral-environments~1`

Implement the adopted [D1 identity/current-navigation contract](behavioral-formulas.md#captured-values-and-current-navigation).
Quantifiers capture singleton identities and let captures evaluated sets; later
times retain those values and the original attachment. Use lexically scoped
variables. Current navigation reads current extents, containment and references;
parent navigation can start at an absent identity but selects only a live fixed
parent. Standalone this is live-filtered, while resolved direct this navigation
starts at its fixed identity. Preserve bag-head identities and actual parent
identity independently of targets and declaration roles.

Prove capture, shadowing, absence and navigation equations, with changing-reference
and absent-context witnesses. A captured absent identity remains in its stored
singleton while its current dereference image is empty; a replacement identity
with the required value cannot discharge the original identity's obligation.
Distinguish lexical capture avoidance from retaining an evaluated value across
time. Preserve the [let comparison boundary](behavioral-formulas.md#let-capture-and-substitution):
prove a sufficient stable-domain law for moving total capture through next,
exact `Defined`/`denote`/`Satisfies` lifting laws for frame-constant
always-defined `letSet` bindings across `X`, `X^k`, `G`, and `F` alongside
2-component `(valEnv, occEnv)` occurrence-bag preservation and shadowing-hygiene
laws and counterexamples (dropped `occurrencesOf` and leaked outer `occurrencesOf`
under shadowing), and retain a valid-trace counterexample when the domain changes. Formalize
sufficient equivalence conditions, one-way `Satisfies` preservation, and
strict-D3 definedness boundaries for rewriting equality-guarded primitive
quantifiers (`all v : integer | x = v => ...`, guarded conjunctions, and
immediate/eventual transition sugar) to `let` capture across relational,
coerced, and strict-extraction equality modes, absent and multi-valued LHS
values, and partial bodies, with kernel-checked witnesses and counterexamples.
An unused partial binding still requires a defined RHS at its binding state;
erasing it cannot establish D3 agreement. Named-syntax substitution and
alpha-renaming correctness remain frontend obligations. Record the deliberate
departure from the paper's snapshot-tagged environment. Keep observations total
on the stated set domain.
Do not coerce undefined static/primitive values to Boolean results: any reuse of
the static evaluator requires a separate agreement theorem with discharged
environment and definedness conditions. The separate behavioral references and
partial-atoms requirement owns that integration under the adopted D3 rules.
Explicit initializer clocks preserve the original declaration context and partial
RHS frame; a concrete realization’s actual parent does not replace a parentless
abstract’s root frame.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral modifiers and anchors

`req~behavioral-modifiers~1`

Define effective inherited initial/final/finalref/finaltarget and dynamic enum
finality over admitted richer structural traces. Initial requires children at
every parent birth; final fixes heads and references shallowly. Finalref fixes
each head's reference during its uninterrupted life; finaltarget fixes the
parent's target image during its uninterrupted life. Preserve inherited owner
lookup, identity multiplicity and lifetime resets. Prove expansion into captured
sets and temporal formulas, including attachment and signed lowering. Characterize
initially at time zero and every context birth, finally at every last live state,
and vacuity of finally for a never-ending life. Follow the explicit reference
modifier completion in the [surface contract](behavioral-surface.md), not an
unattributed equation from the paper.

Provide admitted stable and changing inherited-reference witnesses, target swaps,
shallow finality, inherited initial presence, repeated births and lifetime gaps.
Conjoin all effective reference modifiers, whether supplied directly or inherited;
retain witnesses where each fails independently. Their conjunction permits head
replacement at an existing target, which final rejects. Finaltarget fixes a set
image, not a multiset: retain a bag changing {A,A,B} to {A,B,B} with the same
head identities and exact cardinality, alongside target-loss rejection. Test
head-only gaps separately from parent gaps, including inherited references.

Expose reusable lowered placement/core bundles with no `final`, `finaltarget`
or `finalref` operation, including the reference component generated by `final`.
Reuse the adjacent-stability and existing expansion proofs. Prove agreement with
the independent meanings under structural validity and the total inherited-set
adapter; preserve the strict expanded domain for arbitrary partial observations.
Connect the admitted boundary witnesses to generated obligations, and distinguish
mutations that omit target-loss prevention or use the wrong lifetime.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral transition sugar

`req~behavioral-transition-sugar~1`

Define guarded and unguarded immediate/eventual transitions and declaration
attachment under T2–T4 and behavioral §6.1 pp.2:31–32. The first link is
conditional; later sources/guards are required sequentially. Eventual links
require source/context persistence until target or parent cancellation; guards
are entry tests. Prove both signed meanings and reduction/normalization,
retaining the original strict partial domain. Supply the resolved presence
adapter and record the generic caller's attachment obligation. Check valid
chains and mutations with missing intermediate states/guards, context/source
loss, cancellation and reappearance. Prove that an enabled immediate relational
singleton-value transition keeps the same instance alive when its parent survives.
For a counter, retain explicit current singleton-integer observations, issued
transition rules and parent persistence as hypotheses; a disabled rule or absent
future obligation must still permit disappearance. Check ordinary and loop-edge
states. See the [surface contract](behavioral-surface.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral scoped patterns

`req~behavioral-patterns~1`

Define never, sometime, lonce, always, precedence and response in all five
scopes against independent signed interval meaning. Prove every expansion for
both polarities, including temporal scope premises and lifetime cancellation;
compose signed normalization/lowering while retaining partial definedness.
Adopt D2's corrected response throughout between intervals and first-opener
after-precedence. Identify the compiler revisions containing and correcting each
mismatch, retaining historical mutants and pins. Characterize implicit always
recurrence versus initially anchored existence; distinguish root attachment of
after-precedence from its initially anchored evaluation with repeated openers.
Check all thirty cells with positive/negative infinite-trace witnesses and both
signs, plus missing,
repeated and simultaneous boundaries, events at opening/closing, contiguous
versus separated episodes, context loss, parent gaps and reappearance. Follow
the [surface contract](behavioral-surface.md) and T2/T9, not compiler equality.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral models and properties

`req~behavioral-properties~1`

Define model satisfaction from structural admission, effective modifiers and
all attached constraints. Separate universal assertions from existential
model-plus-scenario feasibility, for root and nested attachments. Counterexamples
use classical failure of interpreted satisfaction, including definedness;
source negation is not its replacement. Prove counterexample/assertion duality,
scenario extension and normalization with the original partial domain. Check
multiple valid traces and multiple nested instances, cancellation's two source
polarities and the distinct negative-scenario conjunction/implication forms.
Exercise implicit root attachment versus initially through the assertion's
actual constraint-satisfaction API, including repeated pattern openers.
The [surface contract](behavioral-surface.md) fixes the scope of T5/T6/T9/T12
and the downstream parser/elaboration boundary.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral finite lassos

`req~behavioral-lassos~1`

Represent an exact finite identity inventory and a nonempty finite state sequence
with a checked loop index, shared direct types/actual parents, and changing live
and reference observations. Define its infinite unfolding independently of formula
evaluation. State finite well-formedness and prove equivalence with infinite trace
validity in the existing guarded structural fragment. Preserve reference occurrence
identities, root/parent presence, multiplicities and groups across the loop edge.
Reject malformed loops, empty input and inconsistent repeated type/parent metadata.

Preserve time-zero birth and first-entry history separately from later loop visits;
prove finite initial/final and parent-presence observations agree at every absolute
time. Permit reappearance with fixed identities and parents. Follow the
[verification contract](behavioral-verification.md), paper §5 Definitions 2–5 / §6.2
and T1/T7/T13. Exercise self-loops, nonzero prefixes, loop-edge births/deaths,
parent/type switches and duplicate-reference-target mutations.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral finite evaluation

`req~behavioral-finite-checker~1`

Implement every accepted normalized `Core` constructor over a supplied finite
lasso, retaining captured identity sets and original attachment through binders.
Justify temporal search by a proved finite-state bound, not an arbitrary prefix
cutoff. Prove all-constructor agreement with independent infinite `Core.eval` and
composition with signed normalization/lowering and attached constraint meaning.
Preserve parent cancellation without resumption after reappearance and the
one/lone classical barriers inherited from the core translation.

Require finite total atom/domain observations and explicit independent source
agreement over every environment and absolute time. Supply the accepted total
set-grammar adapter with an agreement proof. Separate malformed, unsupported,
violated and satisfied outcomes; missing finite observation/range evidence is
unsupported, and no undefined partial primitive value becomes a Boolean verdict.
The [verification contract](behavioral-verification.md) retains S4/D3 ownership of
partial atoms and the exact guarded structural boundary. Provide an API for
normalized surface reductions and downstream exact-candidate comparisons.

Kernel-check the correspondence and boundary fixtures; exhaustively compare small
lassos to an independent temporal oracle while preserving static checker regressions.
Claim only the admitted exact-lasso correspondence, never completeness over all
infinite traces or unrestricted consequences from bounded UNSAT.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral unbounded k-induction

`req~behavioral-k-induction~1`

Formalize symbolic transition systems, k-induction, compositional temporal
testers, and generalized Büchi liveness-to-safety (`l2s`) over Clafer's
infinite-trace behavioral semantics while keeping `Clafer.Behavioral`
source-independent and backwards compatible with existing static and behavioral
meanings:

- **Transition systems and k-induction:** prove soundness with plain and
  observationally-quotiented simple paths over arbitrary (possibly infinite)
  state spaces, strengthened k-induction, over-approximation monotonicity,
  finite-quotient completeness, bounded-prefix run impossibility (`NoInitPath`)
  with finite-state completeness, and suffix-certified infinite-run
  counterexamples (via left-totality or closed lassos) rather than unextended
  BMC prefixes.
- **Generalized Büchi `l2s`, strengthening, emptiness, and capture extensions:**
  formalize the Biere `l2s` product machine with fair-lasso certification on
  arbitrary state spaces and finite-quotient proof soundness; formalize
  invariant/lemma strengthening (`System.restrict`, `FairInvariant`,
  `l2sSavedOk`, `l2sSystemStrengthened`) preserving fair runs for fair-run
  invariants and `FairObsCongruence` / `ObsCongruence` for `obs`-respecting
  lemmas, certifying counterexamples without requiring `L` to be invariant, and
  lifting proved system invariants and state-local assertions to
  `scopedBehavioralModel`; formalize unbounded fair-run feasibility
  (`HasFairRun`, `HasFairLasso`), `l2s` emptiness (`viol := fun _ => True`,
  `HAS_RUN` on arbitrary state spaces and `NO_RUN` on `[Fintype O]`), vacuity
  transfer (`vacuous_asserts_all`: `¬ Possible ∅ → ∀ a, Asserts a`), and exact
  equivalence with `assert [ !true ]` / `assert [ 1 = 0 ]`; together with
  1-step observable predecessor history for captured `previous` and registered
  1-step edge latches for captured `next`.
- **Traces, T1 scopes, and modifiers:** bridge `Trace.Valid`,
  `Structural.Valid`, and `Modifiers.Holds` to transition-system runs over a
  fixed identity pool, proving exact equivalence between optional T1 trace-wide
  scopes (`Fin k → Option Nat`, leaving primitive declarations unbounded via
  `PrimitiveUnbounded` / `userScopes`) and a 1-step monotone `everAlive` latch
  invariant.
- **Compositional temporal testers and model verification:** compile `Core`
  formulas into 1-step Pnueli–Zaks testers (`compileCore`), proving universal
  canonical lifting when fairness is dropped, fair exactness, fairness-free
  exactness on `IsFairnessFree`, positive-safety soundness on
  `IsPositiveSafety`, and monotone syntactic relaxation on
  `IsPositiveMonotone`. Formalize past-future safety duality (including T2
  parent lifetimes, strict `Formula.Defined`, and 1-step relational safety
  assertions under `let`, quantifiers, and arbitrary Boolean connectives over
  state-local and `X (stateLocal)` subformulas, with computable `Bool` fragment
  checkers and `StateLocalPartialObs.primitives`), syntactic deterministic
  `SafetySpec` monitors (`oneStep` / `ofOneStep` / `DetMonitor.ofStep`), and
  end-to-end fixed-pool verification theorems yielding `Properties.Model.Asserts`,
  `Counterexample`, and `¬ Possible`.
- **Kernel-checked witnesses:** cover unbounded counters, simple-path and
  absent-slot congruence, T1 replacement vs. reappearance, unbounded primitive
  `Int` scopes, dead-end BMC prefixes, relaxed until stuttering, syntactic
  `F → True` unsoundness under `one`, finite vs. infinite `l2s`, strengthened
  `l2s` proofs and infinite-state counterexample certification, non-`obs`-respecting
  and non-invariant `l2s` strengthening boundaries, unbounded `l2s` emptiness
  (`NO_RUN`) with vacuity transfer and `assert [ 1 = 0 ]` equivalence,
  infinite-state `HAS_RUN` feasibility and the infinite-state emptiness
  boundary, captured `previous`/`next` regressions, multi-step scenario
  impossibility, compiled 1-step guarded safety over `scopedBehavioralModel`
  with strict `extract` definedness and T2 signed cancellation, and the
  infinite-state countdown boundary.
- **Temporal per-parent capacity bounds, slot-pool restriction, and single-leaf
  quotient:** formalize per-parent `EverLiveUnder` bounds under T1 `WithinScope`
  and fixed-parent `Identities`—static `final`-chain capacity
  (`StaticFinalChain`, `≤ min(scope, card.high)`) and pigeonhole bounds from
  initial parents (`card.low ≥ l` or `initial` with `l = 1`, `≤ S - (M - 1) * l`,
  exact saturation at `S = M` yielding statically fixed containment)—and prove
  renaming/carrier-embedding invariance lifting per-parent bounds to reduced
  slot-pool `Asserts`/`Possible` equivalence (`Observation.sets` and generic
  `EmbeddingEquivariantObs`). Formalize the `SingleLeaf` (`0..1` optional and
  `1..1` mandatory) canonical 1-slot quotient (`collapseLeaf`) preserving
  structural/group validity, modifiers, and T1 scopes, prove `Asserts`/`Possible`
  equivalence for syntactically leaf-unobservable `Observation.sets` and
  `PartialObservation.primitives` constraints while retaining the global
  `WithinScope` check (and proving that check redundant whenever `K ≤ S`), and
  witness the exact soundness boundaries for identity-observing formulas
  (Boundary A) and dropping the global check when `K > S` (Boundary B).
- **Finite-state `l2s` and bounded-prefix completeness for fixed-width bitvectors:**
  lift `BitVec w ≃ Fin (2 ^ w)` to observable projections combining finite
  structural/Boolean slots with finite indexed families of total or optional
  fixed-width bitvector registers (`BitVectorVerification`), proving that
  generalized Büchi `l2s` safety/liveness soundness, simple-path k-induction
  completeness, and `NoInitPath` scenario completeness apply soundly without
  requiring explicit `--minint`/`--maxint` integer bounds, with kernel-checked
  `BitVec w` / `BitVec 4` wrapping-counter `l2s` and `NoInitPath 16` witnesses.
- **Static per-parent atom partitioning and temporal first-appearance sibling-slot
  symmetry breaking:** formalize disjoint-slice per-parent atom allocation
  (`DisjointParentSlices`, `DisjointSlicePool`) for `card.high ≤ H` when
  `∑ |block| * H ≤ poolSize` (canonicalizing singleton blocks at `H = 1`) and
  lift via type- and parent-preserving bijections (`Equiv.Perm U`) and
  `CarrierEmbedding` to `Asserts`/`Possible` equivalence; prove exact iff
  between pure-future LTL `Releases` and `WithTop Nat` (`ENat`) `firstAppear`
  ordering for both single-parent (`prevAlive R (currAlive → prevAlive)`) and
  multi-parent ordered tie-breaking
  (`(prevAlive ∧ (currAlive → ok)) R (currAlive → prevAlive ∧ ok)` and its
  simplified equivalent `prevAlive R (currAlive → prevAlive ∧ ok)`), including
  reappearance, never-alive atoms, and finite-prefix lasso reduction; prove
  canonical sibling sorting permutation existence and equivariant
  `Asserts`/`Possible` preservation (`Observation.sets` and generic
  `EmbeddingEquivariantObs`); and kernel-check soundness boundaries for
  non-equivariant sibling naming, cyclic mutual-reference double symmetry
  breaking (`A ↔ B` false UNSAT), and `card.high = 2` strict-`<` simultaneous
  births.

Follow the [k-induction contract](behavioral-k-induction.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Behavioral semantic composition and qualification

`req~behavioral-qualification~1`

Compose the accepted structural, effective modifier and attached constraint
meanings into a full behavioral model, with an iff to ordinary temporal core
obligations. Translate strict definedness from the original source tree alongside
signed truth. Preserve every Boolean operand, every quantified member, the entire
active temporal domain and lifetime-anchor guards; normalization must not erase
undefinedness. Prove the exact unchanged static common-fragment bridge, retaining
well-formedness, support, group agreement and the converse's stable identity witness.

Connect surface transitions and all scoped patterns to finite core evaluation
through proved reductions. Finite partial observations must agree with source
values, missingness, domains and captured environments at every absolute time.
Keep undefined, defined false and satisfied distinct. Full finite model checking
must retain complete constraint/modifier inventories and context correspondence;
richer structural admission is an explicit prerequisite, while the historical
common fragment uses its existing executable structural check. Document the
finite-clock and finite-carrier restrictions without narrowing infinite meaning.

Exercise full representative models and mutations, including stable/replaced
machines, cancellation under both signs, repeated lifetimes, inherited final
references, group/bag identities, recurring/anchored patterns and properties.
Retain full source-matched validation, an immutable candidate and independent
semantic review before acceptance. The [qualification contract](behavioral-qualification.md)
records exact APIs and trust limits; this gate does not authorize main integration.

Compose the emitted modifier-free bundles with checked temporal constraints,
retaining all effective inherited annotations, placements and captures. Keep
the total-set observation proof separate from arbitrary partial-adapter claims;
a false source survival implication must not hide an undefined comparison.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl, proof, utest

## Behavioral source qualification inventory

`req~behavioral-source-correspondence~1`

Maintain a complete B01–B32 and T1–T14 qualification inventory against immutable
source locators. Identify actual source declarations, theorem assumptions,
positive/negative witnesses and exact downstream obligations for every row.
Preserve reviewed D1–D5 departures, the adopted initializer extension and its
explicit unsupported-form diagnostics. Record the separate
[aggregate abstract extension](abstract-multiplicity.md) and its profile boundary. Maintain the complete 0.5.8 delta and
comparison dispositions, including temporal-let capture/strict-definedness,
absent-reference tuples, initializer transport, concrete supers and retained
PR113 discrepancies. Pin the selected immutable source bytes without claiming general
Haskell agreement or completing downstream frontend/backend qualification.
Do not equate compiler observations, trace links or passing automation with
semantic acceptance. Reconcile each release against the adopted source pin and
require semantic review before accepting its profile.
Keep source hashes and current contracts in maintained documentation, and run
evidence and acceptance records externally or in the public issue/PR.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl

## Behavioral main integration

`req~behavioral-main-integration~1`

Integrate behavioral semantics into main only after the semantic and downstream
compiler qualification candidates have both been accepted. Reconcile current
main into behavioral and review the complete integration diff, current public
documentation, code duplication, import/API compatibility, source licenses and
profile disposition. Preserve the structural imports, historical SoSyM and static
oracle baselines and full validation gates. Any scope-policy change requires
explicit review; passing automation alone is not semantic acceptance.

Require full source-matched IntentBond, build, regression, layer/axiom and kernel
evidence on the exact candidate, independent semantic review and authorization
for the concrete `behavioral` to `main` PR. After the authorized merge, verify and
hand off the actual immutable main SHA, APIs, assumptions, fixtures and matching
evidence to the compiler repin gate. Close the integration issue only after that
handoff. Retain behavioral through downstream completion unless the maintainer
selects cleanup. The [integration contract](behavioral-profile.md#integration-and-acceptance)
owns the workflow; completion records remain in the issue/PR and external evidence.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl

## Resolved-IR comparison contract and compatibility audit

`req~resolved-ir-comparison-contract~1`

Maintain the documentation and source analysis specified in the
[compiler compatibility audit issue](https://github.com/gsdlab/clafer-semantics/issues/49), under
the [bounded semantic comparison project issue](https://github.com/gsdlab/clafer-semantics/issues/48), in
[the comparison contract](resolved-ir-comparison.md). Use SoSyM as the primary
semantic reference and pin the supplementary compiler to
`15adb2216909421bcb5022174d2d84ef2b42307c` for the original audit. Maintain the current
[0.5.4 comparison assessment](resolved-ir-comparison.md#compiler-054-compatibility)
separately, preserving immutable historical citations. Distinguish current Lean declarations,
proposed interfaces and unresolved source/version differences. This requirement
authorizes a specification and audit, not an executable comparison implementation
or a change to the current intent exclusions.

Acceptance requires:

- A cross-checked compatibility matrix with exact paper/compiler/Lean locators,
  proposed-supported, excluded and decision-pending forms/flags, including
  top-level abstract roles, inheritance, set/bag keys and multiplicity counts.
- A smallest useful structural fragment covering nesting, effective clafer/group
  bounds, abstractness, single inheritance and direct class-target set/bag
  references, with combination guards and a complete rejected-form/modifier
  inventory. Exclude user expressions, primitive values, temporal features,
  goals, backend escapes and reference-target expressions.
- A hashed same-IR/options JSON/Alloy boundary covering IDs, implicit registry,
  supers/bindings, unbounded limits, reference mode, keyword and global-card
  metadata, duplicate/dangling-ID rejection and backend state missing from JSON.
  Specify constrained options and any minimal additional export needed.
- An explicit disposition of lost authored/default provenance: an effective-core
  boundary with a justified, proposed semantics-preserving bridge, or a faithful
  minimal export. Invent neither provenance nor defaults/name-resolution proofs.
- Finite candidate object/link identity, exact same-candidate pinning/decoding,
  inheritance/root/unused-atom/renaming/auxiliary conventions, manual scopes,
  cardinality bitwidth/overflow conditions, pinned solver/options and an artifact
  schema. Keep scope-inference and optimization correctness outside the claim.
- Visible malformed, unsupported, unknown, timeout and error outcomes; proposed
  bounded soundness/reverse-comparison properties distinguishing random search,
  finite exhaustive checking and universal proof; positive and negative examples.
- A precise proposed companion-harness or separately bounded in-project location,
  with requirements/architecture amendments reviewed before implementation.
  Preserve policy and dependency layers during this planning increment.
- Whole-model interpretation and finite-checker bridge obligations explicitly
  allocated to the [structural-semantics issue](https://github.com/gsdlab/clafer-semantics/issues/50). Record a
  reviewed structural dependency disposition before any constraint-free shortcut;
  [Core typing](#resolved-core-constraint-typing), [structural Compile](compile.md)
  and [gluing](architecture.md#mcs-gluing) alone do not suffice. Preserve existing
  roadmap dependencies until that review, without requiring unrelated deferred
  language features to be completed first.
- Explicit source-decision records and review of the contract/matrix and
  documentation PR. Close the compatibility-audit issue only after review and
  acceptance/merge; automated
  validation or a proposed interface does not establish semantic implementation.

Keep the existing requirements `req~clafer-resolved-syntax~1`,
plus `req~clafer-input-wellformedness~1` and `req~clafer-individual-shapes~1`,
unchanged by this audit. Future executable
promises need separately reviewed implementing requirements. Existing source
audit, public documentation, tracking and IntentBond obligations remain in force.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl

## Supporting-source and coherence research

`req~supporting-source-research~1`

Maintain the bounded assessment authorized by the
[supporting-source assessment issue](https://github.com/gsdlab/clafer-semantics/issues/41), with SoSyM B.4 Definitions
7–10 and B.5 Theorem 3 as the semantic reference. Compare the inspected Diskin
& Wolter §4.1–3 signature dependencies, declaration closure, typed-instance
satisfaction and pullback coherence with the actual `Signature`, `Interpretation`
and reduct laws. Distinguish precomposition equalities from coherent
isomorphisms for chosen pullback reducts; assert no unproved equivalence of the
model representations and add no semantic or dependency change through this audit.

Record exact inspected statements, source/version identities and the limits of
browser excerpts, recovered-page subsets and acquired complete files. For partial
collections, record file/page hashes, page gaps and which claims are supported;
do not treat recovered passages as uninspected or missing passages as audited.

Bound acquisition by the claims required for an active increment. Use accessible
primary alternatives when they establish the exact needed statement, recording
its applicability limits. The unread 2003 keyed-sketch material and missing 2000
universal-arrow pages remain explicit audit limits; further acquisition is
deferred unless a named necessary claim lacks adequate primary evidence.

Review this disposition together with the [supporting-source assessment](sources.md#project-critical-source-disposition). Record hashes and locators for acquired
files, and retain failed-route evidence outside living documentation. Abstracts,
snippets and indexed PDF results do not establish a technical audit.
Assess accessible alternative Diskin sources by their exact statements and
applicability limits, without treating them as the missing full texts or as an
implicit choice of Clafer label identity.

Bound the Lean-library search by queries, inspected source trees and immutable
candidate revisions. Distinguish relevant foundations from a ready-made sketch
package, and static inspection from compatibility verified by building. Preserve
the adopted pins and separately review any future extension, adapter and license.
Keep source limits, architecture, canonical intent and trace links consistent.

Compare ordinary graph arities, marker-bearing arities and dependency-category
signatures; state the extra closure, preservation and semantic-consistency
obligations without importing them into the delivered API. Check proposed
dependencies against the actual bag-sensitive key and existing counterexamples.
This documentation requirement adds no Lean proof obligation. Acceptance requires
the bounded assessment and a reviewed disposition of remaining necessary claims;
a missing paper alone does not block an independently justified increment.

For the [metamodel realization investigation](https://github.com/gsdlab/clafer-semantics/issues/100),
distinguish the original Alloy translational semantics, the selected SoSyM
mathematics, versioned compiler behavior and generalized-sketch theory. State
which encoding, context, identity and satisfaction obligations each source
supports; record historical-version gaps and disagreements. Keep restricted
realization, particular self-instantiation and unrestricted compiler correctness
separate. Proposed theorem hypotheses and metamodel changes remain explicit
proposals until reviewed; this assessment does not alter the existing key,
argument-totality, universe or model-reduct contracts.
Maintain the [realization contract](metamodel-realization.md) with exact
encoded extents, external descriptor/metadata fields, source-only admissibility,
reconstruction and an exhaustive effective-declaration obligation table. Assess
the particular metamodel's declared formulas rather than imposing restrictions
on every symbol in its vocabulary. Record which conclusions are static source
assessments and which still need kernel-checked lemmas. Historical compiler
snapshots need their own license/version identity; generated examples and static
code observations must not be reported as executed compiler comparisons.
The separate realization requirements below own the authorized implementation
and proofs; this research requirement remains an assessment obligation.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl

## Graphs, signatures and typed declarations

`req~dpgraph-core~1`

Implement SoSyM Appendix B.4, Definitions 6–9, using Mathlib `Quiver`,
`Prefunctor` and bundled `CategoryTheory.Quiv`, with explicit independent symbol,
arity vertex/arrow and carrier vertex/arrow universe parameters. Pin Mathlib to
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and use Lean v4.36.0. A signature
maps symbols to arity graphs; a formula pairs a symbol with a graph morphism from
its arity to the carrier; a DP-graph has a carrier and a `Set` of typed formulas.
Retain repeated arguments and isolated arity vertices. Do not impose categorical
structure on carrier arrows, global finiteness, decidable equality or dependency
closure. Explain the total-edge/dependent-sum correspondence. Provide the
independently importable `DPGraph` with no `FormalCD`/`Clafer` dependencies.

Covers:
- `intent~formalization-foundation~1`

Needs: impl

## Formula translation laws

`req~formula-translation~1`

For a fixed signature, translate a formula by postcomposing its arity-to-carrier
map with a graph morphism (SoSyM B.4, Definition 10). Prove translation preserves
identity and composition for arbitrary well-typed formulas and graph maps.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Declaration-preserving morphisms

`req~dpgraph-morphisms~1`

A DP morphism is a graph morphism with a proof that translation maps every
source declaration to a target declaration (SoSyM B.4, Definition 10).
For a fixed signature, provide identity and composition, prove their declaration
preservation, associativity and both unit laws, and provide extensionality from
the underlying graph map and its vertex/arrow actions. Reuse `Prefunctor` laws.
There is no injectivity requirement and no inference-closure condition.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Finite witnesses and failed preservation

`req~dpgraph-examples~1`

Construct a finite arity with two distinct parallel arrows and an isolated vertex,
a nonempty source declaration set and an explicitly described target declaration.
Give a nonidentity DP morphism identifying those arrows; prove distinctness,
equal images and declaration preservation. Apply the translation-composition
theorem to explicit composable maps. Exercise the isolated vertex's binding.

Provide a graph map to a carrier whose required declaration is absent and prove
that it cannot be equipped with a DP preservation proof. All these examples must
compile independently of `FormalCD`/`Clafer`. Their syntax-only predicate names carry
no unproved meaning; they do not implement SetMap or Theorem 3. Finiteness is
local to these examples, not a restriction on the core.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Fixed-signature category

`req~dpgraph-category~1`

For each signature and fixed carrier vertex/arrow universes, provide a Mathlib
`Category` instance on DP-graphs using exactly the existing `Hom`, identity and
composition from B.4 Definitions 9–10. Reuse their associativity, unit laws and
extensionality. Keep carrier arrows as arbitrary quiver arrows; the category
structure concerns maps between DP-graphs. Expose it through `import DPGraph`.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Abstract interpretation and satisfaction

`req~dpgraph-interpretation~1`

An interpretation for a fixed signature and semantic graph assigns each symbol
a set of graph maps from its arity to that semantic graph. Derive satisfaction
of a formula under a carrier-to-semantic-graph map by composing the formula's
binding with that map and testing membership in the symbol's meaning. Derive
the model predicate by requiring every declaration to be satisfied.
Prove the satisfaction condition under translation: for any graph map `F : G → H`,
formula `φ` on `G` and map `m : H → Ω`, satisfaction of `translate φ F` by `m`
is equivalent to satisfaction of `φ` by `F ; m`.

Keep semantic vertex and arrow universes independent of signature and carrier
universes. This abstract interface does not select concrete span predicate
interpretations. No all-universes SetMap object, resizing axioms, solver or
executable instance generation are included.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Contravariant model reduct

`req~dpgraph-model-reduct~1`

For a fixed interpretation, a declaration-preserving DP morphism `F : S → T`
and a `T`-model `m`, prove that precomposition `F ; m` is an `S`-model, the
abstract form of SoSyM B.5 Theorem 3. Provide restriction on models retaining
their underlying maps, and prove identity and composition laws:
`reduct (id S) m = m` and `reduct (F ; J) m = reduct F (reduct J m)`.

State the exact assumptions: a semantic graph, meanings on arity diagrams,
declaration preservation by `F`, and satisfaction of the target declarations.
No additional closure/invariance properties of meanings are assumed. Do not
claim reflection of whole-model satisfaction or preservation by arbitrary graph
maps, nor concrete SetMap semantics before those interpretations are supplied.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Model reduct injectivity

`req~model-reduct-injective~1`

For any `I : Interpretation σ Ω`, `F : Hom S T` and `J : Hom T S`, prove
`Function.Injective (I.reduct F)` from `J.comp F = Hom.id T`, with independent
signature, source/target carrier and semantic universes. Expose
`Interpretation.reduct_injective_of_comp_eq_id` through `import DPGraph`.
This is a derived library consequence of the existing reduct laws, grounded in
SoSyM B.4 Definitions 9–10 and the abstract B.5 Theorem 3, not a verbatim paper
theorem or concrete Clafer/span semantics. Require no finiteness, decidable
equality, interpretation invariance or injectivity assumptions, and assert no
whole-model reflection for arbitrary DP morphisms.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Model reduct surjectivity

`req~model-reduct-surjective~1`

For any `I : Interpretation σ Ω`, `F : Hom S T` and `J : Hom T S`, prove
`Function.Surjective (I.reduct F)` from `F.comp J = Hom.id S`, with independent
signature, source/target carrier and semantic universes. Expose
`Interpretation.reduct_surjective_of_comp_eq_id` through `import DPGraph`.
This is a derived library consequence of the existing reduct laws, grounded in
SoSyM B.4 Definitions 9–10 and the abstract B.5 Theorem 3, not a verbatim paper
theorem or concrete Clafer/span semantics. Require no finiteness, decidable
equality, interpretation invariance or injectivity assumptions, and assert no
whole-model reflection for arbitrary DP morphisms.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Interpreted witnesses

`req~dpgraph-semantics-examples~1`

Exercise a nonempty signature and declaration set with an explicit predicate
meaning that has both satisfying and failing diagrams. Construct a target model
and its reduct along a nonidentity DP morphism; exercise reduct identity and
composition through category notation. Exhibit the failure of restriction by a
bare graph map and the failure of whole-model reflection. Include an example
with semantic vertex and arrow universes larger than the syntax universes.
Example meanings are illustrative and do not claim the paper's concrete span
predicates. Keep all assertions kernel checked.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Link-preserving spans and isomorphisms

`req~span-representation~1`

Implement SoSyM B.1 Definitions 1–5 within `DPGraph`: a span from `A : Type u`
to `B : Type v` has a head `L : Type w` and total source/target functions.
The three universes are independent; distinct links may have equal endpoints.
An isomorphism is a head equivalence commuting with both legs, including across
head universes. Supply identity, symmetry and transitivity operations.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Span and indexed-family correspondence

`req~span-family-correspondence~1`

Represent indexed mappings by `I : A → Type w` and evaluation `∀ a, I a → B`.
Equivalence is fiberwise index equivalence preserving evaluation. Convert spans
to source fibers and families to heads `Σ a, I a`, in `Type (max u w)`.
Prove both roundtrips up to their respective equivalences, permitting the raised
head/index universes. Establish B.1 Theorem 1 through endpoint-membership equality:
span reduction is existence of a link with the given endpoints, and family
reduction is existence of an index evaluating to the target. Neither representation
requires finite indices or decidable equality.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Set-valued spans and relation reduction

`req~span-set-valuedness~1`

For SoSyM B.1 Theorem 2, a relation span has head
`{p : A × B // R p.1 p.2}` in `Type (max u v)`. Prove joint endpoint injectivity
iff every source fiber's target evaluation is injective, and iff a span is
isomorphic to the relation span of its existential reduction. Supply the
relation roundtrip by endpoint membership, preserving empty relations/fibers.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Pullback span composition and laws

`req~span-composition~1`

Implement SoSyM B.2.1 source-to-target composition with head
`{p : Lq × Lr // tq p.1 = sr p.2}`, in the join of the link universes.
Preserve every composable link pair. Prove compatibility with indexed-family
composition, whose indices at `a` are `Σ i : I a, J (f a i)`.
The identity has head `A` and identity legs. Supply endpoint-preserving left/right
unit isomorphisms and the canonical associator `((l,m),n) ↔ (l,(m,n))`, with
explicit universe joins; no strict equality of differently represented heads
is required. No finiteness or decidable equality is assumed.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Span inversion

`req~span-inversion~1`

Implement SoSyM B.2.2 inversion by retaining the head and swapping the legs.
Prove involution and that reduction is relational converse. This operation
asserts no categorical invertibility of arbitrary spans.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

<a id="relation-composition-adopted-q1-correction"></a>

## Relation composition: adopted [span-composition correction (Q1)](sources.md#span-composition-q1-research-for-4)

`req~span-relation-composition~1`

Adopt the [Q1 correction](sources.md#span-composition-q1-research-for-4) to
SoSyM B.2.1: for arbitrary spans `red(q ⋆ r) = red(q) ; red(r)`, where `;`
is existential relational composition in source-to-target order. Require no
finiteness, decidable equality or injectivity. Prove the canonical map from
composite links to the right-hand relation span is surjective, and existence
of a span isomorphism to it iff the outer endpoint map is injective.

For relational inputs, characterize this injectivity by at most one intermediate
object per outer endpoint pair. Prove sufficient cases: the first relation is
single-valued, or the converse of the second is single-valued; neither requires
totality. Uniqueness of intermediate objects alone does not suffice for arbitrary
spans, nor does single-valuedness of the second relation for relational inputs.
This correction is selected semantics, not a verbatim paper theorem.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Span witnesses and universe boundaries

`req~span-examples~1`

Provide kernel-checked examples of parallel links with identical endpoints;
empty spans and fibers; and relational inputs with two intermediate objects,
two composite links and only one reduced endpoint pair. Prove that the latter
composite is not isomorphic to the reduced relation span, even though its second
relation is single-valued. Include a parallel-input-link example where uniqueness
of the intermediate object fails to imply the stronger isomorphism. Exercise
conversions, unit/associativity laws and relation criteria at differing universe
levels. Expose the generic API via independent `import DPGraph`; examples remain
separate modules covered by the full build, kernel and axiom audits.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Bounded semantic graph

`req~setmap-semantic-graph~1`

Provide a graph over an ambient `U : Type u` whose vertices are subsets `A : Set U`
and arrows are existing spans between subtype carriers. Links live in an explicit
universe containing u (chosen as `max u w`); state vertex universe u and arrow
universe `max u w + 1`. Shared underlying objects retain their identity across
subsets. Reuse Quiv/Prefunctor without a category on span arrows, resizing or an
all-universes SetMap. Preserve unrestricted Span and Interpretation universes.
Exercise a larger link universe through the concrete interpretation.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Separate typed predicate arities

`req~predicate-arities~1`

Declare the selected Table 3/A.1 symbols with real arity quivers, separately
from meanings. Inverse has opposite arrows, commutation a triangle, key an
n-member common-source family, and cover/disjointness an n-member common-target
family. Unary maps and multiplicities have one-arrow arities; multiplicity
symbols carry a natural lower bound and finite natural or unbounded upper bound.
Retain the isolated central vertex for n=0 and repeated graph-map argument
bindings. Impose no global finiteness, decidable equality or implicit set-valued
default. Catalogue VC, naming/arity disciplines, arbitrary path equations beyond
the triangle and later `FormalCD`/`Clafer`-specific predicates as outside this generic
built-in vocabulary. `FormalCD` extensions supply nd/ad and the selected VC.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Inverse predicate

`req~predicate-inverse~1`

Interpret Table 3 inverse using B.1 Definition 2 and B.2.2: for opposite spans
q and r, require inhabited `Span.Iso q.inverse r`. This is leg-swapping, not a
categorical inverse equation. Prove symmetry and invariance under independent
endpoint-preserving relabelings of both link types, including across universes.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Triangle commutation

`req~predicate-commutation~1`

Interpret Table 3 equality as inhabited `Span.Iso (q.comp r) s` for a typed
triangle. Preserve every composable link pair and the continuing [Q1](sources.md#span-composition-q1-research-for-4) reduction
law. Prove invariance under relabeling all three spans. Exhibit relabeled
satisfying triangles and a two-composite-link/one-direct-link triangle whose
reduced relations agree but which fails commutation.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Bag-sensitive finite-family keys

`req~predicate-key~1`

A common-source finite family is a key exactly when target-preserving
equivalences between every pair of corresponding source fibers imply equality
of the two source objects. Compare full bags, retaining repeated values, with
no implicit totality, single-valuedness or set-valuedness assumption (Figure 21c).
Prove endpoint-preserving link-isomorphism invariance. Prove zero-member key
is equivalent to a subsingleton source. Check a key distinguishing bags with
identical support but different multiplicities and a failing key with equal
complete bag tuples at distinct sources.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Ordinary-key correspondence and repeated marriages

`req~predicate-key-functional~1`

Derive an ordinary-function specialization of `req~predicate-key~1` without
changing its unrestricted `Key`/`BagEquiv` meaning. Represent each function
`f i : A → B i` by a span with exactly one outgoing link at every source.
For every finite arity `n`, prove both directions of
`Key (fun i => Span.ofFunction (f i)) ↔ Function.Injective (fun a i => f i a)`.
For arbitrary span families, assume `Total` and `SingleValued` componentwise,
define their unique target values and prove the corresponding tuple-injectivity
equivalence, with justified link-preserving functional-span isomorphisms.
Set-valuedness alone does not provide a unique total value. Preserve independent
source, target and link universes; impose no inhabitance, finiteness or decidable
equality on the source or targets. Include zero arity, consistently with
`key_zero`, and empty/subsingleton sources.

Check a finite witness with two distinct marriages sharing wife and husband
values but having different dates: the spouse pair fails `Key` and the
spouse/date triple satisfies it. This establishes only that finite predicate
witness, not an unrestricted real-world marriage identity rule. Preserve the
existing multiplicity-sensitive, identical-support and equal-bag counterexamples.
Keep results independently available through `import DPGraph`, with examples
built and kernel checked by the existing module-discovery runner.

Primary semantics: SoSyM B.1 Definitions 1–5 / Theorems 1–2, Table 3 key and
Figure 21c. Supporting comparison: Diskin, Kadish, Piessens & Johnson (2000),
*Universal Arrow Foundations for Visual Modeling*, DOI 10.1007/3-540-44590-0_30,
§2.1 p. 348 (separating family / injective tuple), §3.3 pp. 353–354 / Figure 1
and §3.5 p. 356 (marriage key). These are derived library results under explicit
hypotheses; the 2000 set-valued notation is not identified with all SoSyM spans.
See the [partial-source assessment](sources.md#universal-arrow-foundations-partial-source-assessment)
and the [ordinary-key correspondence issue](https://github.com/gsdlab/clafer-semantics/issues/44).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Covering common-target families

`req~predicate-cover~1`

Interpret Table 3 cover and §6.1.2 as every target object being reached by a
link in some family member. Permit bag-valued arrows. Prove invariance under
link isomorphisms and that zero-member cover is equivalent to an empty target.
Check positive and negative cover, repeated bindings and empty domains.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

<a id="disjoint-images-accepted-q8-correction"></a>

## Disjoint images: accepted [common-target disjointness correction (Q8)](sources.md#predicate-contracts-and-the-accepted-q8-correction)

`req~predicate-disjointness~1`

Use §6.1.2/Figure 21 common-target family maps: for distinct indices i and j,
no target value is reached by both maps. Table 3's common-source shape and
source-inequality condition are errors, not a second supported predicate.
Shared source objects do not exempt overlap. Permit bag-valued arguments and
prove link-isomorphism invariance and vacuity for zero-member families.
Check disjoint images, overlap, repeated nonempty inclusion bindings and empty
domains. Record the accepted interpretation and exact source locators.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Set-valued, total, single-valued and inclusion maps

`req~predicate-unary-maps~1`

Use B.1.4/Theorem 2 joint endpoint injectivity for set-valuedness; use A.1,
Table 2 and §6.1.1 source surjectivity for totality and source injectivity for
single-valuedness. Single-valuedness permits empty fibers and excludes duplicate
copies. Literal inclusion between subsets of U has a bijective source leg and
equal underlying source/target U values for every link. Prove each predicate
invariant under endpoint-preserving link isomorphism, the set-valued relation
characterization, total/nonempty-fiber and single-valued/subsingleton-fiber
characterizations, and inclusion's subset and identity consequences. Check a
literal and empty inclusion, a moving injective permutation and duplicate
identity links; existence of an injection alone does not imply inclusion.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Cardinal multiplicity bounds on links

`req~predicate-multiplicity~1`

Interpret Table 3 mult-trg/mult-src and B.1 indexed families by bounding each
outgoing/incoming link fiber, including repeated target/source values. Lower m
means an embedding from Fin m; finite upper n means an embedding into Fin n.
Unbounded upper * imposes no upper bound or local finiteness. Do not use a
natural cardinality that maps infinite types to zero. Prove isomorphism
invariance, source/target duality under inversion and agreement with distinct
reachable-value counts for set-valued spans. Check finite lower/upper boundaries,
empty fibers, repeated values, reversal and infinite fibers satisfying unbounded
ranges but failing every finite upper bound.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Concrete interpretation and generic model restriction

`req~predicate-interpretation~1`

Connect every symbol to its span meaning in the bounded semantic graph using
the existing Interpretation. Use delivered formula satisfaction, translation
and model reduct APIs. Demonstrate a satisfying concrete model, restriction
along a nonidentity declaration-preserving DP morphism, a rejected predicate
instance and explicit larger semantic link universes. Preserve the generic
interfaces and their lack of whole-model reflection.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Predicate acceptance witnesses

`req~predicate-examples~1`

Provide kernel-checked positive and negative witnesses for the complete selected
vocabulary: relabeled inverse/commutation; the [Q1](sources.md#span-composition-q1-research-for-4) two-path counterexample; one
versus two links with a repeated target; multiplicity-sensitive and failing
keys; cover/disjointness with repeated bindings, empty domains and zero-member
families whose central vertex survives; literal/empty inclusion and moving or
duplicated counterexamples; finite/empty/infinite ranges and reversal; concrete
formula translation and nonidentity model restriction; larger link universes.
Expose the reusable API through independent import `DPGraph` and keep examples
separate. The unchanged shared check must discover, build, kernel replay and
audit every added module; preserve warning enforcement, source export checks,
IntentBond coverage and independent semantic review. No solver is required.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Declaration unions on carrier cocones

`req~dpgraph-pushout-data~1`

For fixed-signature DP morphisms `F : Hom S T` and `J : Hom S U` at fixed
carrier vertex/arrow universes, a supplied carrier `PushoutCocone` determines a
DP-graph on its point. Declare exactly the union of the images of the left and
right declaration sets under formula translation by its two legs. Provide the
canonical declaration-preserving injections and their commuting DP-graph cocone.
Define compatible component models by equality of their reducts to `S`, keeping
semantic universes independent in that data type.

Expose `Pushout.CarrierCocone`, `obj`, `inl`, `inr`, `cocone` and `CompatibleModels` through
`import DPGraph`. These are derived constructions over SoSyM B.4 Definitions
9–10 and the abstract B.5 reduct, not concrete span, `FormalCD` or Clafer gluing.
Do not add finiteness, injectivity, inference closure or interpretation invariance.
The cocone data alone does not assert a universal property or model amalgamation.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, itest

## Pushout universal property

`req~dpgraph-pushout-universal~1`

For `σ : Signature.{s, va, ua}`, `S T U : DPGraph.{s, va, ua, v, u} σ`,
`F : Hom S T`, `J : Hom S U`, `c : Pushout.CarrierCocone F J` and a supplied
`hc : CategoryTheory.Limits.IsColimit c`, provide
`noncomputable def Pushout.isColimit F J c hc : IsColimit (Pushout.cocone F J c)`.
Construct the DP mediator from the carrier universal property, prove preservation
of the union of translated declarations, both factorization equations and
uniqueness. Keep the explicit argument order `F J c hc` and expose the result
through `import DPGraph`. Its module `DPGraph.Pushout.Universal` independently
imports `DPGraph.Pushout.Basic`.

This is a derived result over the representation from SoSyM B.4 Definitions 9–10
and the abstract B.5 Theorem 3, not a verbatim paper claim. Keep signature
universes independent and carrier universes fixed; add no finiteness,
injectivity, semantic invariance, global pushout existence or model amalgamation
assumption. This requirement does not deliver a model equivalence.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, itest

## Model amalgamation on a carrier pushout

`req~dpgraph-model-amalgamation~1`

For a signature in universes `s va ua`, fixed carrier universes `v u`,
`F : Hom S T`, `J : Hom S U`, `c : Pushout.CarrierCocone F J`,
`Ω : Quiv.{v,u}`, `I : Interpretation σ Ω` and `hc : IsColimit c`, provide
`Pushout.modelEquiv F J c I hc :
I.Model (Pushout.obj F J c) ≃ Pushout.CompatibleModels I F J`.

Its forward map must be exactly the pair of reducts along `Pushout.inl F J c`
and `Pushout.inr F J c`. Construct the inverse using the supplied carrier
colimit, prove that it satisfies the union of translated declarations, and
prove both inverse laws.

Prove `Pushout.modelEquiv_fst F J c I hc m` and
`Pushout.modelEquiv_snd F J c I hc m`, with exactly that explicit argument order,
stating respectively
`(modelEquiv F J c I hc m).val.1 = I.reduct (Pushout.inl F J c) m` and
`(modelEquiv F J c I hc m).val.2 = I.reduct (Pushout.inr F J c) m`.

Implement this in `DPGraph/Pushout/Models.lean` importing `Pushout.Basic`
independently of any DP-graph universal-property proof, and expose it through
`import DPGraph`. The semantic universe restriction is local to this result;
preserve all existing interpretation and reduct declarations. This is a derived
result over SoSyM B.4 Definitions 9–10 and abstract B.5 Theorem 3, not a verbatim
paper claim. Require no finiteness, injectivity, semantic invariance or separate
model amalgamation assumption, and assert no global pushout existence or concrete
`FormalCD`/`Clafer` gluing.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, itest

## FormalCD structure and semantic boundary

`req~formalcd-structure~1`

Expose reusable `FormalCD` modules through `import FormalCD`, depending on `DPGraph`
and never Clafer. Reuse Quiv/Prefunctor, `DPGraph.Formula` and a declaration Set
at a supported signature containing the built-in predicates, retaining
`DPGraph.Predicates.signature` as the original specialization.

Annotate existing vertices/arrows with class/map
names, optional predefined identifiers and ordinary/bag/inclusion map modes.
Keep raw data independently inspectable from a WellFormed proposition and bundle
valid CDs with its proof. A shared registry provides stable identifiers, canonical
names and singleton/primitive kinds; entries are optional in each diagram.
Graph identities remain vertices/arrows, independent of their names. Preserve
typed bindings, repeated arguments and isolated arity vertices. Add no second
graph API, untyped arguments, formula identity tokens, dependency closure or
global finite/decidable assumptions.

WellFormed expresses syntactic/structural validity, not model existence or
satisfaction. Registry entries record identity/naming, not concrete primitive
or singleton domains. Generic models concern declared predicates under an explicit
interpretation. The metamodel-specific nd/ad meanings are specified below;
the selected VC extension is specified below. A general constraint language and
full object-diagram semantics remain future work.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## FormalCD naming and predefined identity

`req~formalcd-naming~1`

Require predefined classes to use their registry's canonical name and user-defined
class names to lie outside all registry-reserved names. Each selected predefined
identifier has at most one vertex realization. Inclusion arrows are named isA;
distinct inclusion arrows may share that name. Impose no global classifier-name
injectivity, inheritance acyclicity, compulsory predefined entries or map identity
based on names. Ground these obligations in SoSyM §6.1.1–3/Figure 21, distinguishing
the selected library representation from verbatim paper statements.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## FormalCD effective declarations

`req~formalcd-declarations~1`

Every inclusion-marked arrow must have its corresponding built-in inclusion
formula in the underlying `DPGraph`'s effective declaration set. Every ordinary
map must have its corresponding setValued formula. Explicit bag mode adds no
implicit setValued obligation, but authors may explicitly declare it. Inclusion
is separate from bag mode and receives its semantic consequences from the existing
inclusion interpretation. Use the typed unary binding with the actual arrow and
its endpoints; do not replace typed formulas with a weaker arity predicate.
Preserve all authored declarations in one authoritative effective set. Membership
obligations in WellFormed suffice; generic `DPGraph` defaults/meanings are unchanged.
These are the accepted §6.1.1–3 defaults, with Figure 21c's bag exception.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## FormalCD name-preserving morphisms

`req~formalcd-morphisms~1`

At a shared registry and supported signature (including the original built-in
specialization), a morphism between independently
well-formed CDs is an existing declaration-preserving `DPGraph.Hom` together with
equality of class names, map names, optional predefined annotations and map modes
at mapped vertices/arrows. Preserve none versus some and ordinary versus bag versus
inclusion exactly. Require neither global carrier injectivity nor reflection of
extra target declarations. This is an adopted library specialization of B.4
Definition 10, not an extra theorem attributed verbatim to the paper.

Provide identity, composition, extensionality from the underlying DP map and graph
map, associativity and both units. Prove all metadata obligations close under
identity/composition and that forgetting to `DPGraph.Hom` respects both operations,
reusing `DPGraph` laws. Reuse the existing satisfaction/model reduct after forgetting,
with explicit interpretation, contravariant direction and its identity/composition
laws. Do not re-prove the general reduct or claim arbitrary DP maps preserve metadata.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## FormalCD acceptance witnesses

`req~formalcd-examples~1`

Keep examples separate from the public entrypoint and kernel check:

- A finite valid CD with two distinct isA inclusion arrows, their endpoints and
  required declarations; an ordinary map's set-valued default and an explicit bag
  without that default (also allowing an authored bag setValued declaration).
- Invalid reserved user naming, incorrect predefined naming, duplicate realization
  of a predefined identifier, missing inclusion/ordinary defaults and an invalid
  inclusion name.
- A nonidentity morphism, explicit composable maps and their laws; a declaration-
  preserving DP map between valid CDs that cannot lift because a name or mode changes.
- An actual concrete interpretation/model and restriction, plus failing satisfaction
  illustrating the separate semantic condition.

Preserve independent `DPGraph` import, module discovery, import-layer checks, warnings,
kernel replay, axiom audits and trace coverage. The Figure 21c acceptance
requirements below extend these witnesses, together with the complete Figure
21b and VC requirements. No sorry/admit, unchecked axioms, unsafe/partial mathematical declarations,
disabled warnings, skipped checks or weakened scope/coverage.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Compatible signature extension

`req~formalcd-signature-extension~1`

Provide an injective inclusion of the built-in symbols with inverse arity graph
maps. Reuse `DPGraph` signatures, formulas and interpretations. Formula inclusion
must be injective and commute with translation; extension of interpretations must
restrict to the original meanings. Support independently bounded symbol, arity,
carrier, registry and semantic universes without narrowing `DPGraph`. Preserve the
original Raw/CD/Hom API and acceptance examples, ordinary/inclusion defaults,
bag behavior, optional registry metadata, forgetting, identity/composition and
model reduct laws at every supported common signature.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Figure 21c metamodel shape

`req~formalcd-metamodel-shape~1`

Construct the eleven-node, thirteen-arrow inventory in the source map as a typed
CD over an extended vocabulary. Retain distinct arrow identities despite equal
names. Include seven inclusions, five ordinary setValued defaults, total and
singleValued name/so/ta/pred annotations, total bag-valued args, two cover/disjoint
pairs and nd/ad/literal key declarations. Prove inventory, incidence and effective
declaration facts and local syntactic well-formedness. Distinguish the SING
metaclass, modeled class Sing and its object. Document inferred nd/ad bindings;
these must use existing figure incidence justified by the stated constraints.
No construction proof asserts semantic satisfaction or self-description.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Metamodel discipline meanings

`req~formalcd-metamodel-disciplines~1`

Give nd/ad mathematical meanings connected to the extended interpretation and
typed declarations. Name discipline checks canonical names of realized predefined
identifiers, user names outside the reserved set, optional-entry identity and kind
rules, inclusion names and compatible name restriction through the displayed
predefined inclusions. Impose no global classifier-name injectivity.

Arity discipline validates arbitrary candidate data against the selected symbol's
arity graph: every vertex image, both endpoints of every arrow, and a bijective
indexing of the actual args fiber by all arity arrows. Repeated argument values
are allowed. Explicit context supplies the signature, represented graph, registry,
name/identity interpretation, vertex images and occurrence indexing that the bare
graph does not recover. Missing, malformed and duplicated-index data can fail.
Derive the correspondence with existing typed Formula values in both directions.
The total args annotation separately excludes empty fibers; generic zero-arrow
arities remain legal. State the interpretation's bounded domain and universe joins.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Full graph-formula identity and projection limits

`req~formalcd-formula-identity~1`

Formula identity is the existing symbol and full binding. Prove extensionality
and a correspondence with valid raw binding data, including all vertex images
and indexed arrow actions. Distinct symbols, argument positions or isolated
vertex images can distinguish formulas. Retain repeated arguments.

Figure 21c's literal key(args,pred) uses the unchanged generic Key/BagEquiv meaning.
Its satisfaction is an additional instance condition. Check that bag projection
can forget positions and arrow-only projection can forget isolated vertices;
never quotient formulas by these projections or assert their injectivity without
hypotheses. Full-binding identity and the printed metamodel do not imply universal
realizability. The requirements below add the explicitly typed, signature/registry/universe-bounded
self-description statement, Figure 21b example and VC semantics. Add no self-containing
universe, resizing, unchecked casts or escape axioms.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Metamodel acceptance witnesses

`req~formalcd-metamodel-examples~1`

Kernel check the complete inventory/defaults, valid and invalid predefined/user
names and name restriction, invalid incidence and argument indexing, repeated
arguments, nontrivial symbol/binding identity, both projection failures, and the
zero-arrow/total-args boundary. Include a concrete nonempty extended interpretation
model. State which finite witnesses satisfy literal key and totality and which
fail, distinguishing fragments from whole metamodel instances. Preserve existing
examples, supported-signature morphism/reduct laws and independent public imports.
Run the unchanged shared validation and trusted trace checks without weakening
coverage, warnings, proofs or scope.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Bounded syntactic self-description

`req~formalcd-bounded-self-description~1`

For SoSyM §6.1.3 / Figure 21c, provide a named checked representation and
well-formedness statement reusing Metamodel.diagram and wellFormed in
CDOver with its concrete built-in-plus-nd/ad vocabulary, SING registry and
explicit small syntax/registry universes. Reuse the inventory and full-binding
Candidate.formulaEquiv correspondence. Class, Map and Signature remain ordinary
data. Preserve indexed occurrences, isolated vertex images, zero-arrow formulas,
literal bag key and total-args limitations. This is a syntactic representation
result, not semantic self-instantiation or universal every-CD realizability;
it requires no new axiom or metamodel-instance assertion.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Faithful restricted metamodel realization

`req~formalcd-metamodel-realization~1`

Implement the [realization contract](metamodel-realization.md) for any compatible
vocabulary, registry and well-formed CDOver, retaining independent universes.
Construct tagged classes, maps, exactly the effective full formulas, all symbols
and all strings; subclass membership preserves ambient identity. Include all
reserved registry names, even for unrealized identifiers. Argument links retain
every indexed arity-arrow occurrence, including repeated images. Construct the
name/arity contexts and descriptor without a target validity or model assumption.

Prove that this encoding satisfies every existing Figure 21c declaration iff
all declared formulas have nonempty arrow support and equal symbol/argument bags
separate full formulas. Derive nd/ad and the other 26 unconditional declarations;
prove necessity as well as sufficiency for total args and the literal key. Do not
alter predicates, quotient bindings, add dummy arrows, or require support of
unused vocabulary symbols, finiteness or absence of isolated vertices.

Decode the exact raw source on its represented carrier from the encoding,
context and explicit mode side data, without taking the original CD as a decoder
argument. Recover the effective declaration set, full vertex/arrow bindings,
names, predefined identifiers and modes even when realization hypotheses fail.
Distinguish syntax reification from source satisfiability and primitive-domain
realization. Preserve existing full-binding and bounded-self-description promises.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Particular metamodel semantic self-instantiation

`req~formalcd-metamodel-self-instance~1`

Prove the restricted realization hypotheses for Metamodel.diagram's actual
effective declaration set. Establish declaration-value injectivity and complete
indexed arities, then construct a model satisfying all thirty declarations under
the canonical context. Check exactly thirty formula objects and forty-six args
links and specialize exact reconstruction. State the bounded, context-dependent
DP semantics explicitly; claim no universe fixed point, universal every-CD
realizability, general primitive-domain theorem or unrestricted compilation proof.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Canonical realization acceptance boundaries

`req~formalcd-realization-boundaries~1`

Kernel check whole-model acceptance for empty declarations and for a supported
singleton formula with repeated argument images and an isolated arity vertex.
Check preservation of repeated names, distinct parallel maps, and unrealized
reserved registry entries. Prove the repeated args span is not set-valued.
Reject a declared zero-arrow formula and two supported formulas with equal
symbol/argument bags but different isolated vertex assignments. Demonstrate
exact reconstruction even for a rejected encoding. Retain the existing ordered
binding, zero-arrow, literal-key and full-binding witnesses and independent
public imports. Run the full validation, kernel, axiom and layer checks.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Complete Figure 21b example

`req~formalcd-figure21-example~1`

Construct Figure 21b / §6.1.1–3 with exactly Comp, ECU, Display, Int and five
arrow identities: i1:ECU→Comp, i2:Display→Comp, server:Display→ECU,
display:ECU→Display, version:Comp→Int. Both inclusions are named isA.
Register Int as a primitive with canonical name Int; do not require Sing or
other optional predefined entries. Preserve existing naming and map modes.
Use the compatible vocabulary extension for VC and full graph bindings.

The effective declaration set has exactly the twelve distinct formulas on PDF p.21:
disjoint(i1,i2), cover(i1,i2), inverse(server,display), inclusion(i1), inclusion(i2),
0..5(display), 1..1(version), 0..1(server), VC(server,i1,i2,version), and
setValued(version), setValued(server), setValued(display). Multiplicities count
outgoing links. Explain total/single-valued notation via these bounds, retaining
[Q8](sources.md#predicate-contracts-and-the-accepted-q8-correction) common-target disjointness and existing span inverse meanings. Prove inventory,
incidence, declaration membership/distinctness, naming/default obligations and
syntactic well-formedness in the same CDOver family as the metamodel.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Corrected guarded VC semantics

`req~formalcd-vc-semantics~1`

Adopt [Q7](sources.md#figure-21b-and-the-accepted-q7-correction): display.version ≥ server.version, with equality allowed and an absent
server satisfying VC vacuously. Sources: Figure 8 line 9 and its accompanying
§4.2.3 discussion (PDF p.10; §4.3 supplies configuration context on PDF pp.10–11), Figure 21a
OCL / §6.1.2, and Appendix 6; retain the discrepancy with the adjacent reversed
prose in the source map.

VC's arity has exactly the
server, i1, i2 and version arrows and all endpoints. Interpret its actual typed
formula through `DPGraph.Interpretation` over the existing bounded subset/span
graph, with an explicit integer realization/decoding and universe parameters.
Keep built-in meanings unchanged. Under inclusion and version 1..1 declarations,
prove correspondence with the guarded integer comparison. No True placeholder,
unconnected Boolean test, server-totality assumption, global primitive framework,
finiteness restriction or change to the generic predicate catalogue is allowed.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Figure 21b semantic witnesses

`req~formalcd-vc-witnesses~1`

Provide a concrete nonempty model satisfying all twelve effective declarations,
including inverse, cover/disjointness, multiplicities, defaults and VC, with
all integers explicitly realized. Kernel-check actual interpreted VC satisfaction
for a served display with a strictly greater version, equal versions, a strictly
lower version (failure), and an unserved display (success). Prove the eleven
other declarations still hold in the lower-version counterexample, isolating VC.
Show the unserved case satisfies 0..1 without falsely requiring totality.
Keep examples separate from public imports and distinguish whole Figure 21b
satisfaction from syntactic well-formedness and metamodel-instance claims.
Preserve all existing validation, trace coverage and dependency/toolchain pins.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Resolved 2014 Clafer syntax

`req~clafer-resolved-syntax~1`

Implement directly constructible deep containment syntax for the selected 2014
constructs in §5.3.1–5, §5.4–5, §6.2.2/Figure 22 and Appendix 3/Figure 27.
Keep resolved declaration IDs separate from source/display names, preserving
identity when names repeat. Distinguish the synthetic root, selected predefined
primitive-domain declarations (int, string, bool), and user declarations. Include
basic/reference-set/reference-bag forms, optional super IDs, abstractness and
both clafer and group multiplicities, with natural lower bounds and finite or
unbounded upper bounds. Input is already resolved and defaulted: retain authored
values separately and validate explicit overrides. Under the adopted
[current child-default policy](sources.md#current-child-default-policy), omitted
children are 0..1 under keyword groups and numeric groups other than 0..*;
numeric 0..* or an absent unrestricted group gives 1..1. Omitted groups inherit
the super's complete effective group, otherwise 0..*. Retain inherited keyword
provenance, including the distinction between opt and numeric 0..*. This numeric
default policy deliberately evolves the paper's Appendix 3 convention. No parser, name resolver or elaboration
correctness theorem is promised.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Selected Clafer input well-formedness

`req~clafer-input-wellformedness~1`

State and check Clafer-local conditions from §5.3.4–5, §5.4–5 and §6.2.2:
unique resolved IDs, a distinguished parentless basic synthetic root with no
super, resolved parent/target/super edges, parentless non-root declarations
abstract, and nested abstractness confined to abstract containment. Primitive
domains are unique predefined basic declarations parented by the root, with
canonical names and no super. Require valid effective intervals and consistency
of authored/defaulted values. Enforce §5.5's kind restrictions and equal parents
when the super has a parent. Rule out containment and inheritance cycles using
the deep containment representation and explicit depth/rank conditions. These
conditions do not strengthen `FormalCD` or `DPGraph`. Supply a well-formed mixed
model with basic, set, bag, top-level abstract basic/reference and nested abstract
cases, plus rejected malformed or uninhabitable witnesses for important boundaries.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Constraint and binder input boundary

`req~clafer-constraint-boundary~1`

Expose a resolved declaration context and a finite indexed bag of referenced
scope occurrences for each constraint (§6.2.2/Figure 22). Preserve repeated
references in different positions; context is recorded separately. Provide
separate binder IDs, display names and resolved domain occurrences as the input
interface for [core constraint typing](spec.md#resolved-core-constraint-typing), validating known IDs and unique binder IDs per boundary.
Constraint bodies and expression typing are supplied by the separate core
constraint module below. Name resolution remains an upstream obligation; the separate
[denotation extension](constraint-denotation.md) supplies Appendix 4 equations. The context module must not depend on the expression
implementation. The behavioral extension retains a separate attachment and
time-spanning environment contract; this static boundary does not supply source
temporal negation or lifetime semantics. Check repeated-occurrence and dangling-reference examples.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Individual Clafer Shapes

`req~clafer-individual-shapes~1`

Represent Figure 16/Table 4 and §6.2.3's individual Shapes as typed role graphs
using the existing graph/CD foundations. The head class is always present;
source requires a parent and target requires a reference kind. Give head
(source→head), parent (head→source), dereference (head→target) and target
(source→target) maps exactly when their endpoints exist. Supply finite,
kind-indexed role inventories and incidence proofs. When a super is selected,
head inclusion is required and source/target inclusions exist exactly for shared
endpoints; absent supers supply no inclusion family.

Apply the accepted [top-level abstract correction](sources.md#resolved-2014-clafer-and-individual-shapes): §5.3.4 (PDF p.15) incorrectly excludes the
head of a top-level abstract clafer, contrary to §6.2.3 (PDF p.22) and Figure 23's
total head role. Retain the head and omit source/parent-dependent maps. An
abstract reference retains target and dereference. Read Table 7's basic-source
statement with this exception. Preserve publication and historical snapshots.

Use existing predicates for local inverse, triangle, effective multiplicities,
ordinary set defaults and the set-reference projection key when its endpoints
exist. Bag target maps have bag mode. Expose local diagrams as well-formed
FormalCDs without claiming model existence, full MCS invariants, global cojoining
or gluing. Include positive basic/set/bag/abstract examples and impossible
incidence/absent-role cases.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Finite syntax and compilation termination basis

`req~clafer-finite-traversal~1`

Keep finiteness local to the Clafer input and role presentation. Provide a finite
indexing of all traversed declarations and a structural fold on containment,
with a decreasing child measure and well-founded resolved parent traversal.
Reference IDs are not recursive children; cyclic references must not prevent
finite traversal. Prove finite class/map-role carriers. This is a basis for
the terminating structural Compile below; this traversal requirement alone
does not assert compiler correctness or a full MCS theorem. Preserve independent generic `DPGraph` imports.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## MCS metamodel and ownership

`req~clafer-mcs-metamodel~1`

Encode SoSyM §6.2.3/Figure 23 with the existing graph/formula and `FormalCD` APIs:
Role, ClassRole, MapRole, InclRole, String, PredefStr, Formula, Signature and the
Clafer owner; the cover/disjoint partition; labels, endpoints, slots and formulas.
Preserve the accepted correction from source `1` to `0..1` on the four ordinary-map
and three inclusion-role associations, meaning unique ownership within each
association's image. Shape guards require exactly the applicable slots. Retain
literal head-class source `1` and formula source `1`. Distinguish local slots,
role-graph identities, resolved class/map referents and displayed names. Do not
identify parent/dref/isA arrows by repeated strings. Keep the head of every clafer,
including top-level abstracts. The gluing requirements below use resolved
referent equality without changing role-level cojoining or ownership.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

<a id="complete-appendix-e-structural-discipline"></a>

## Complete Appendix 5 structural discipline

`req~clafer-mcs-disciplines~1`

Implement the complete applicable Tables 5–8 inventory and accepted [Q2](mcs-invariants.md#appendix-e-inventory) expansion
in [the MCS inventory](mcs-invariants.md). Use typed incidence and exact existing
Shape presence guards; express cojoining at role-graph vertex identity. Include
both endpoints of all four ordinary roles and three guarded super roles, root,
every supported primitive domain, basic/set/bag and parentless abstract cases.
Missing source/target endpoints forbid the corresponding inclusion slot.

Enforce
head/parent/dref/target and inclusion naming, both directions of Sing and all
primitive naming equivalences, and the target-name equation derived via the head
map. Bundle each discipline once as a proposition, without inconsistent duplicate
invariant fields. Preserve resolved hierarchy/kind restrictions at the structural
family boundary. Supply nonempty composed shapes with proved obligations,
including inherited roles, absent roles and distinct same-name arrows.
This is a structural MCS representation, not an AST compiler or model-existence
claim; [structural Compile](compile.md) provides conversion from the already resolved AST and formula generation.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## MCS formula bindings and literal constraints

`req~clafer-mcs-formulas~1`

Formula objects have one owner, a symbol and a complete well-typed graph binding,
retaining isolated vertices and repeated argument occurrences. Preserve the
literal bag key on `(args,pred)` separately from full binding identity and from
total args. Bag equality may permute occurrences; it is not indexed equality.
Zero-arrow arities remain legal in the generic formula API but cannot occur in
an MCS formula bank satisfying the printed total-args condition. Demonstrate
accepted repeated occurrences and rejection of duplicate-key formula objects.
Expose a DP-graph declaration set and transport existing local Shape declarations
without inventing a constraint language or asserting compiler completeness.
Keep those later obligations separate from structural validity.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Resolved core constraint typing

`req~clafer-core-typing~1`

Provide deep, intrinsically typed resolved expressions for the selected core of
SoSyM D.1/Figure 28 and D.3.1–2: Boolean conjunction/negation, same-sort equality,
integer comparison/addition/subtraction, collection cardinality, unary-set and
binary-relation union/difference/intersection and Boolean subsetting, unary–binary
image and binary–binary join. Both joins require matching middle classes. Include
Boolean/integer literals, typed empty unary/binary collections, and explicit
no/one/lone/some helpers for resolved input. Empty collection instantiation is
element-bottom typing: it requires no class instance or inheritance edge, retains
arity, and does not introduce Boolean/scalar integer coercions. The `noclafer`
source literal is unary; binary empties retain separate endpoint annotations.
Follow the [Q3 source disposition](sources.md#appendix-d-rule-dispositions-q3):
intersection is ordinary common-element intersection, already printed as ∩;
D.4.1 identifies E and S on set expressions. This increment supplies syntax and
typing, not semantic equations or interpretation theorems.

Support inheritance-compatible expressions through explicit widening of object
classes or either relation endpoint to a chosen common type. Widening must follow
equal resolved IDs or actual super edges; arbitrary unrelated type coercions are
not permitted. Name resolution and selection/insertion of coercions remain caller
obligations. Integer operations are the implemented primitive fragment; other
primitive operations, higher-arity relations, tuple quantification and full
surface syntax remain implementation limits, not restrictions attributed to the
paper. The separate integer-extraction extension below supplies the partial
primitive bridge; it is not an evaluator for this core. No solver or substitution
is required.
Include accepted/rejected operand and join examples, including successful inherited
navigation, composition and a relation union with an inherited endpoint.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Lexical scope and typed constraint input

`req~clafer-core-binding~1`

Keep source names, resolved declaration/binder IDs and occurrence positions
separate. Universal quantification has a unary collection domain and a Boolean
body under a fresh binder ID; a variable has its domain's element class and is
interpreted as a singleton by the separate denotation extension. Check the domain
outside the new binder's scope. Preserve nested name shadowing and reject
out-of-scope variables, repeated active IDs, relation domains and non-Boolean
bodies. Prove that a typed variable indexes an existing local of the stated class.

Tie `this` to the enclosing class. State compiler input assumptions explicitly:
existing AST well-formedness, resolved map incidence, resolved boundary context
and occurrence bags, matching external binder IDs/names, and domains typed in the
outer lexical environment. Boundary binders are outermost first; the typed context
is nearest first. Preserve repeated scope/domain occurrences by indexed mappings
into the support graph; do not assert automatic extraction of minimal support or
correctness of textual resolution. Provide a complete input witness over an
existing well-formed AST and positive/negative quantification examples.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Constraint graph support and semantic boundary

`req~clafer-core-support~1`

Provide a finite graph of class/map occurrences for a constraint (§6.2.2/Figure
22). Map roles include head, parent, dereference, target and inheritance inclusion;
validate their endpoints against resolved declarations. Graph arrows and navigation
paths retain endpoint evidence. Widening paths must imply the reflexive/transitive
closure of actual inheritance edges. Preserve isolated vertices and repeated
resolved identities, with source names as metadata. Expose a `DPGraph` signature
whose predicate arities are these complete support graphs, and accept full graph
bindings for later formula construction. Check endpoint rejection and preservation
of repeated occurrences and full bindings.

Keep source-to-predicate translation separate from the new independent
[denotation extension](constraint-denotation.md), which supplies environments,
finite cardinality and explicit relational reduction of spans. Integer singleton conversion is supplied by
the separate extension below; this structural requirement does not assert it.
An abstract symbol/arity is not a proof of any constraint's meaning. Neither
expression satisfaction nor compilation preservation is asserted; independent semantic review remains necessary.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Integer extraction from primitive navigation

`req~clafer-integer-extraction~1`

Provide the selected D.3–D.4 unary collection-to-integer bridge as an explicitly
typed operation. A support annotation identifies an integer vertex, and resolved
input checks that its exact declaration ID has primitive integer origin. Names,
reference object classes and inheritance widening do not substitute for this
check. Preserve the complete graph support, binder context and existing widening.
A semantic binding respects equal resolved IDs and actual inclusion edges, and
identifies the annotated object's domain with an explicit integer realization.

Reuse `FormalCD.IntegerRealization`, independently of the Figure 21 extension: its injective encoding and
left-inverse decoder give a correspondence between its domain and all mathematical
`Int` values. The partial extraction result is `some n` exactly when the navigation
set is the singleton containing the encoded `n`. Prove unique results and the
necessary and sufficient hypotheses: one object, and that object belongs to the
integer domain. Empty, multiple-object and noninteger results return `none`;
never select an arbitrary object or use the decoder's off-domain value. Typing
alone gives no runtime singleton guarantee. Relational navigation results are
sets of objects; equal targets of multiple links denote one set element, without
changing the underlying link-sensitive multiplicity predicates.

Supply named proofs of correspondence, successful extraction, rejection boundaries,
resolved-ID rejection and inheritance preservation. Preserve arbitrary negative
and positive integers without overflow or finite-bitwidth arithmetic. Document
that this is an operation interface consumed by the independent [expression denotation](constraint-denotation.md),
not a general primitive-domain framework, parser or a reuse of VC as an evaluator.
See [the conversion contract](integer-extraction.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, itest

<a id="appendix-f-version-operand-well-definedness"></a>

## Appendix 6 version operand well-definedness

`req~clafer-version-navigation~1`

Represent the actual Appendix 6 PDF p.34 fragment's `version >= server.version` in
the typed core, following comp inheritance, version/server reference objects,
head maps and dereferences to the resolved integer class. Retain accepted [Q7](sources.md#figure-21b-and-the-accepted-q7-correction)'s
display >= server direction. Derive both operands' singleton/domain hypotheses
from the selected default 1..1 version/server multiplicities, functional total
dereferences, and actual inheritance inclusions. Do not assume the final operands
are singletons or that the comparison holds. Supply a resolved well-formed AST
fragment and a complete typed constraint input witness.

Give a partial interpretation of this selected comparison and concrete navigation
examples for greater, equal and lower values, plus empty/multiple/wrong-domain
boundaries. Appendix 6 has a mandatory server and an unguarded comparison;
Figure 21's 0..1 server and nonempty-server guard remain a distinct contract.
The theorem is conditional on the selected structural semantics, not a proof
that structural Compile establishes those semantics or a whole Appendix 6 model.
The separate inherited realization and constraint denotation extensions supply
inherited structures and other expressions (including `server = parent`);
this fragment requirement does not assert their combined model result. Document [Q3](sources.md#appendix-d-rule-dispositions-q3) limits and
the full mathematical integer realization separately from finite object examples.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Structural Compile input contract

`req~clafer-compile-contract~1`

Define Compile on the finite resolved AST of §6.2.4 with an explicit input
contract. Require `AST.WellFormed`, canonical `Sing` naming, and rejection of
registry-reserved user names; primitive origins retain their canonical names.
Require a typed constraint body satisfying the existing `Constraint.Input`
interface for every attached boundary occurrence. Occurrences are indexed by
owner and position, so repeated boundary numbers or equal bodies do not omit
attachments. Require `0 < support.mapCount` for accepted constraints, solely
at the Compile boundary. Keep generic `Constraint.Input` and `DPGraph` formulas
unchanged, including their zero-arrow cases.

Resolution, default elaboration, binder environments, explicit inheritance
widening and nonminimal support remain caller obligations. Compile must not
assume an output MCS, output validity or a supplied graph binding. Unsupported
surface/primitive forms remain those of the typed core; this increment adds no
expression interpretation or full semantic-preservation claim. The separate
augmented group output below extends generated declarations without changing this
input contract or asserting general abstract/inherited-family realization. Follow the [Compile contract](compile.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Structural Compile construction and preservation

`req~clafer-compile-structure~1`

Implement a total Lean transformation from accepted resolved ASTs to MCS values,
following §6.2.4 and Tables 5–8 (see Appendix 5) with the accepted presence/ownership
corrections. Traverse finite containment and resolve edges by terminating finite
lookup; never recursively follow reference edges. Allocate class identities by
preorder occurrence and map identities by owner and role. Allocation must be
deterministic for the same ordered input and independent of display-name equality;
no stability across insertion or reordering is promised.

Derive all structural MCS obligations from the input contract: exact guarded
roles, incidence, parent/child and target cojoining, inheritance, effective bounds,
root/domain classification and naming. Preserve source DeclId referents separately
from generated identities and display names. Shared identity means repeated
references to one uniquely declared DeclId; no distinct-head aliasing is inferred.
Prove freshness and naming preservation. Check nested repeated names, inherited
and cyclic/repeated reference inputs, shared targets with distinct heads/dref
maps, and explicit predefined classification with reserved-user-name rejection.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Compile formula generation and full bindings

`req~clafer-compile-formulas~1`

Generate every existing local Shape declaration and every guarded inclusion
predicate, preserving the built-in signature via its existing disjoint-extension
interface. Attach every typed source constraint through the established
occurrence-indexed syntax-only signature. Construct its complete graph binding
from resolved class/map incidence, preserving isolated vertices and repeated
support occurrences. Prove context/owner and incidence preservation, local and
source declaration completeness, and well-formedness of the resulting MCS bank.

Prove positive argument support and the literal bag key, allowing occurrence
permutations rather than replacing bag equality with indexed equality. Local
formula identity is determined by its generating role and predicate; constraint
symbols retain their attached source occurrence, consistent with the existing
constraint signature. Check repeated occurrences of one resolved map and equal
source boundaries at distinct positions. These declarations provide syntax and
structural validity; neither typed bodies nor fresh predicate symbols establish
constraint meanings or semantic preservation.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Compile group data and direct-child maps

`req~clafer-compile-group-data~1`

Preserve each resolved declaration's complete `GroupMultiplicity` in the
compiled family, including authored/effective values and keyword provenance
(Appendix 3 PDF p.32). Derive validity of its effective bounds from the accepted
AST; do not run default elaboration again or change keyword child defaults.
Derive the direct-child inventory exactly from resolved parent identity. Each
entry supplies the typed head map from that parent's head to the child's head,
including reference children; different child entries retain different map
identities. This inventory is finite because the accepted AST is finite.

Retain empty inventories and abstract declarations as structural input. Check
preservation of an empty xor group's metadata and reference-child head incidence.
These data guarantees support the interpreted extension below; metadata
preservation alone does not establish group satisfaction.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Interpreted group compilation and augmented gluing

`req~clafer-compile-groups~1`

Generate one interpreted group declaration for every concrete context using its
resolved effective bound and the union of own and super-hierarchy child heads.
Abstract groups supply inheritable bounds without a separate original-child
invariant. Preserve Appendix 3 provenance/defaults/overrides and ordinary explicit
constraints on abstract contexts. Follow the accepted [group-inheritance contract](group-compilation.md)
and its pinned source citations, including the explicit discrepancy with the
compiler's empty-inventory skip.

Retain complete arities, context vertices, owner identities, head and inheritance
maps and incidence-preserving bindings. Count distinct ambient child-head objects
per parent object, including distinct reference occurrences sharing one target;
multiple paths to the same object count once. Empty inventories count zero:
zero-containing bounds pass, and positive lower bounds force empty context extents.
Do not replace this meaning with a declaration count, target count or sum of fibers.

Expose an augmented Compile result with a separate generated declaration component
for zero-arrow supports. Forgetting it must recover the existing structural MCS.
Keep the old bank's full bindings, literal bag key, nonempty args and user input
contract unchanged; do not claim the complete bank satisfies MCS total args.
The complete diagram must contain the exact union of both components, and gluing
must preserve its exact translated image, naming, incidence, metadata and complete
effective defaults. Prove that complete satisfaction accounts for both components
and that each generated group is equivalent to the selected child-count bounds
under explicit typed-relation and finite-count assumptions. Reuse the shared
DPGraph finite-range bridge and [structural representation APIs](structural-checker.md);
group mathematics must not import the finite checker or extend its guarded fragment.
Keep the [inherited field realization and map restriction](inherited-realization.md)
obligations explicit;
selection alone cannot establish those laws.

Check actual compiled/glued positive and negative xor (one passes, zero/two fail
while individual optional bounds hold), inherited extension and effective override,
numeric bounds, or/mux/opt, repeated reference targets, overlapping inherited
head visibility, multiple instances of one declaration, and empty-child bounds
in empty and inhabited contexts, including zero-arrow support.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, itest

## MCS gluing identity and incidence

`req~clafer-gluing-identity~1`

Construct the graph of used class/map referents from the delivered MCS roles
and labels (SoSyM §6.2.5), with the identity rule approved in the
[resolved-referent gluing issue](https://github.com/gsdlab/clafer-semantics/issues/23). Identify class roles if and
only if their classReferent values agree, and map roles if and only if their
mapReferent values agree. Equal map referents must have equal source and target
class referents. Require class/map names, optional predefined registry identities
(and hence kinds), and map modes to agree on identified roles. Conflicts are
invalid input; neither strings nor common endpoints generate identifications.
Prove incidence before transporting declarations. Preserve parallel maps with
different referents and allow intentional noninjective class/map labeling.
Use the existing Quiv/Prefunctor API and small MCS universes; no global pushout
existence or universal property is required.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Exact gluing declarations and DP labeling

`req~clafer-gluing-declarations~1`

The glued declaration set is exactly the image of the source formula bank under
postcomposition with labeling, at the same signature. Prove label is a graph
morphism and a declaration-preserving `DPGraph.Hom` (B.4 Definition 10). Preserve
the complete typed binding, including isolated vertices and repeated argument
occurrences. Do not add target defaults to this exact image. The source literal
bag key and total-args obligations remain separate: a valid source bank does not
imply that translated formulas are injective or that a target formula bank
satisfies that key. No constraint interpretation or compiler generation theorem
is asserted.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## FormalCD validity after gluing

`req~clafer-gluing-formalcd~1`

Descend class/map names, predefined annotations and map modes to used referents
with preservation theorems. Derive predefined classification from semantic
origins through a shared registry, using the existing Sing/int/string/bool names
and singleton/primitive kinds; spelling alone must not create a registry identity.
Prove `FormalCD.RawOver.WellFormed` separately from DP preservation, with explicit
naming, registry uniqueness, metadata consistency and effective-default
completeness hypotheses. For valid MCS values, derive canonical naming and
registry uniqueness from the structural disciplines and origin annotations.
Ordinary setValued and inclusion defaults must already be supplied by the source
bank under the vocabulary embedding. Bag mode imposes no additional default.
MCS.Valid alone is insufficient for this completeness condition. Support the
existing small compatible vocabularies, without a new interpretation or claim
of semantic satisfaction, model existence or metamodel self-instantiation.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Gluing acceptance witnesses

`req~clafer-gluing-examples~1`

Kernel check a nonempty valid MCS with distinct class and map roles intentionally
merged, plus parallel same-name maps with different referents that remain
distinct after gluing. Repeated parent and isA names at unrelated endpoints must
not identify maps. Reject source/target, class/map name, predefined identity/kind
and mode conflicts. Exercise canonical predefined naming and bag behavior,
complete binding transport with repeated arguments and isolated vertices, and
failure of translated-formula injectivity despite the source literal key.
Exhibit DP preservation together with failure of `FormalCD` validity when defaults
are missing, including a nonempty valid source bank; also prove a positive
`FormalCD` validity result with sufficient defaults. Keep examples separate from
public imports and preserve [guarded Appendix 5 clauses (Q2)](mcs-invariants.md#appendix-e-inventory) and [source ownership bounds (Q9)](mcs-invariants.md#figure-23-source-multiplicity-correction), the existing validation gates and OFT IDs.
[Compile-to-gluing integration](representative-models.md) and general constraint semantics remain
separate.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Effective structural core and supported fragment

`req~clafer-effective-core~1`

Provide the accepted [effective-core interface](structural-checker.md) in the Clafer layer, retaining
resolved identities, display names, parent/super/reference edges, root/origin,
abstractness and effective local/group bounds without fabricated authored/default
provenance. State well-formedness separately from the guarded S fragment in
[the comparison contract](resolved-ir-comparison.md). Preserve all existing syntax,
Compile, gluing, [span composition (Q1)](sources.md#span-composition-q1-research-for-4), [common-target disjointness (Q8)](sources.md#predicate-contracts-and-the-accepted-q8-correction) and top-level abstract corrections. Reject excluded and
pending combinations, including primitive values, user expressions, nested
abstract bodies, reference inheritance and nontrivial abstract groups. Abstract
inheritance chains remain available. Raw candidates may contain unrelated class
overlap; satisfying configurations must meet declaration disjointness.

Prove effective erasure correspondence for valid supported constraint-free ASTs
and the selected compiled structural interpretation, with complete declaration
and metadata hypotheses explicit. Equal erasure must give equal structural
satisfaction. The construction must not require importing a convenient authored
AST or assuming a caller-supplied equivalence theorem. Keep core data and independent
structural meanings importable without Compile or Verification; the erasure adapter
belongs to Compile.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, itest

## Whole-model structural satisfaction and interpretation

`req~clafer-structural-satisfaction~1`

Define independent global structural satisfaction for the accepted fragment from
SoSyM §§5.3–5.5, 6.1–6.2, B.1–B.5, Table 3/A.1 and Appendix 5. Cover singleton
fresh root, used-object coverage and containment reachability, per-declaration
parent ownership, shared-object inheritance, abstract cover and common-target
sibling disjointness, reference totality, set keys, local multiplicities and
concrete own-child group bounds. Groups count the union of child head objects;
references count occurrences, including distinct heads with equal parent/target.

Require an independent declaration-disjointness obligation: for distinct resolved
declarations d and e, their head extents are disjoint whenever neither is reachable
from the other through super edges. This applies to nested declarations and separate
inheritance trees. Containment ancestry, equal names and shared reference targets
do not establish comparability. Preserve the same object along its super chain;
inherited context views restrict existing field objects and links and are not
fresh declarations. This is the [declaration-disjointness clarification](sources.md#declaration-disjointness-clarification),
not a theorem that the paper uniquely determines the global rule.

Construct the subset/span interpretation and prove the correspondence to the
selected complete compiled/glued structural diagram, explicitly accounting for
global obligations absent from local Shapes. Prove the required ordinary-map
representation, link/fiber count and key correspondences, object/link renaming
invariance and completeness of the declared finite representation domain. Keep
`DPGraph` independently importable and unrestricted. Do not claim global SetMap,
user-expression semantics or full compiler/optimizer/source preservation. The
[aggregate abstract extension](abstract-multiplicity.md) supplies separate global
obligations without changing this guarded historical satisfaction relation.

Covers:
- `intent~formalization-foundation~1`
- `intent~parallel-bend-formalization~1`

Needs: impl, proof

## Aggregate abstract multiplicity

`req~abstract-multiplicity~1`

Implement the accepted [aggregate abstract contract](abstract-multiplicity.md)
over complete inherited head views. An authored parentless abstract interval
bounds its entire extent, including nested realizations across actual parents;
a nested abstract interval bounds each live declared-parent fiber. Count a
shared identity once along its super chain and distinct reference heads
separately even at equal targets. Omission is unrestricted. Cover zero, optional,
exact, finite and unbounded intervals and empty extents without requiring a
finite ambient universe. Require these independent static obligations at every
temporal state, with live-snapshot and constant-observation correspondence.

Prove numeric cardinality reductions under explicit finite head/fiber
representation premises. Retain both lower and upper bounds independently of
solver scopes. Preserve concrete/group bounds, inherited identity, keys and
parent-map contracts. Keep authored ranges separate from optimizer-derived
bounds and unused-abstract zeroing. Reuse nested local multiplicity; the global
parentless count extends D3 only in the selected abstract-multiplicity profile.
Preserve historical profiles and record the departure from SoSyM §5.2,
§5.3.4 and §5.5 and behavioral §5 Definitions 1, 3 and 5.

Aggregate bounds are not subtype-local interval refinement. Do not infer
aggregate feasibility from sums of local bounds without accounting for
ancestor presence/multiplicity, abstract chains and shared identities. Include
positive/negative structural and temporal witnesses for cross-parent counts,
optional ancestor absence, exact endpoints, repeated targets, inherited identity
and changes after time zero. Preserve independent semantic review as an
acceptance obligation.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Finite structural checker and input protocol

`req~clafer-finite-checker~1`

Provide finite shared-object carriers, class memberships, containment and
occurrence-preserving reference data and a terminating executable checker under
`Clafer/Verification/`. The deterministic protocol distinguishes malformed or
unsupported input from well-formed candidates that violate structural constraints.
Duplicate object/link/ordinary-tuple identities and dangling/ill-typed endpoints
are malformed; absent/multiple parents or dereference values are semantic
violations. Unrelated declaration overlap is also a semantic violation, never
malformed or unsupported solely because of the overlap. Keep empty classes and
failing candidates in the representation.

Prove both directions of `check m c = true ↔ StructuralSatisfies m (realize c)`
under explicit validity and fragment hypotheses, plus malformed-input rejection.
The specification must be independent of checker output. Count finite fibers
using the existing embedding-based cardinal predicates; unbounded upper limits
impose no finite cap. The checker theorem is kernel checked, while an ordinary
native run is not a fresh kernel proof of the individual verdict. No per-instance
certificate is claimed without a separate construction and verification theorem.

Covers:
- `intent~formalization-foundation~1`
- `intent~parallel-bend-formalization~1`

Needs: impl, proof, utest, itest

## Structural checker boundary and mutation witnesses

`req~clafer-checker-witnesses~1`

Supply positive and negative whole-model kernel-checked witnesses and executable
tests for empty classes, zero/optional/exact/bounded/unbounded finite counts,
groups, nesting, admitted inheritance and abstract cover/disjointness, malformed
identities/endpoints, and repeated-target set/bag behavior. Exercise reference
cycles without recursive target traversal. Reject unrelated declaration overlap,
including nested declarations and distinct inheritance trees, while accepting
distinct objects, same-object super chains and permitted shared reference targets.
Preserve typed overlap candidates, union counting and inherited-view identity.
Detect deliberate duplicate-collapse and omitted-bound mutations with the
corresponding assertions. Keep all existing validation and coverage policy;
record full pinned validation, theorem-axiom inspection, source-matched evidence
and independent semantic review before acceptance. Candidate enumeration,
production generation and solver integration remain outside this checker contract.

Covers:
- `intent~formalization-foundation~1`
- `intent~parallel-bend-formalization~1`
- `intent~traceable-contributions~1`

Needs: impl, proof, utest, itest

## Selected inherited field and explicit abstract realization

`req~clafer-inherited-realization~1`

Extend the Clafer whole-model interpretation for the accepted Appendix 6
nested-abstractness, inheritance and group combinations in
[the scoped source contract](inherited-realization.md).
Preserve the [finite checker](structural-checker.md)'s guarded fragment; enforce
the [declaration-disjointness rule](sources.md#declaration-disjointness-clarification) in both
the checker and this extended satisfaction relation. Read authored abstractness
from retained AST metadata; do not reconstruct it from the erased effective flag.
Keep the existing equal-parent declaration rule. Support the listed seven super
edges to parentless explicit basic abstracts and ordinary nested field templates;
general nested explicit abstract/refinement combinations remain unsupported.

Use the same ambient objects and existing containment/dereference links. A field
view at a context contains exactly its existing objects whose unique parent is in
that context. Prove restrictions, shared occurrence identity along super chains,
unique ownership, and context coverage derived from actual parent/type coverage.
Disjoint parent alternatives yield disjoint owned fibers; ancestor views may
intersect. Explicit abstract types are covered by direct explicit subtype heads
with common-target sibling disjointness, even when covering heads are field
templates. An explicit abstract leaf is empty; an ordinary effective-abstract
field is not emptied by absence of an explicit subtype. When both classifications
apply, enforce both. Exclude ungrounded recursive realization islands and derive
root reachability from the selected finite rank and whole-model conditions.

Count the [union of own and inherited child heads](group-compilation.md) once per
ambient object, retaining
distinct reference occurrences at equal targets. Enforce effective group bounds
at realized ordinary fields, particularly options.size; preserve the group contract's
explicit abstract-template override and empty-inventory policy. Transport ordinary owner
constraints to subtype and context-view objects parametrically, without claiming
a general expression evaluator. Preserve [Q1](sources.md#span-composition-q1-research-for-4), [Q8](sources.md#predicate-contracts-and-the-accepted-q8-correction), top-level abstract heads and the
absence of parentless local-fiber/global-cardinality inventions. Prove explicit
compatibility with [finite structural satisfaction](structural-checker.md) and therefore its supported checker results.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Generated inherited realization and structural correspondence

`req~clafer-compile-realization~1`

Generate or derive the structural obligations of `req~clafer-inherited-realization~1`
in the actual compiled/glued representation. Generate cover/disjointness for every
explicit abstract family, including empty families, and effective groups for
realized ordinary fields omitted by the effective-abstract guard. Preserve all [generated group
declarations](group-compilation.md) and source constraints. Construct full bindings and prove actual
declaration completeness and exact gluing images. Establish semantic correspondence
from the constructed interpretation, not a caller-supplied equivalence assumption.
Derive inherited map restrictions and link-preserving commutation from the same
interpreted maps. Keep ordinary constraint meaning an explicit parameter
for [constraint denotation](constraint-denotation.md) and
[preservation](constraint-preservation.md) and retain every occurrence's original binding.

Forgetting the extension recovers the existing augmented Compile and its valid
structural MCS. Preserve role/referent/name separation, incidence and metadata
compatibility, effective-default completeness, input positive support and the
original bank's total-args/key discipline. Do not assert that the larger raw bank
satisfies Figure 23 total args. Provide whole-model equivalence with explicit
root/typedness and declaration-disjointness conditions and structural scope
transport for later interpretation. Declaration disjointness is an explicit global
condition on the configuration; local Shapes and generated abstract-family predicates
alone do not establish it.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

<a id="appendix-f-inherited-structural-witnesses"></a>

## Appendix 6 inherited structural witnesses

`req~clafer-inherited-witnesses~1`

Provide kernel-checked positive witnesses for inherited comp.version across
ECU/plaECU/ECU1/ECU2 and display/plaDisplay, display.options and nested xor,
and plaECU.plaDisplay in both ECU1 and ECU2. Check compiled/generated and glued
predicates on the actual constructed structural fixture. Reject inconsistent
inherited containment/dereference values, uncovered explicit abstracts, forbidden
explicit sibling overlap and inheritance-incomparable declaration overlap, shared
owned occurrences at distinct parents and inappropriate duplicate occurrences. Reject an xor violation at realized
options.size. Retain the source-ID mapping and the separate twelve-conjunct scope
inventory; these structural witnesses do not establish the
[complete expression-bearing fixture or its satisfaction theorem](telematics.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Explicit constraint model environments

`req~clafer-constraint-environments~1`

Interpret the resolved typed core over explicit shared-object model environments
(Appendix D.1–D.4). Record `this`, resolved maps, singleton bound variables and
lexical scope. Preserve actual inheritance inclusions and shared object identity;
repeated resolved map occurrences preserve link identities and endpoints. Global
navigation can select parentless abstract extents. Keep local finiteness
obligations separate from the complete integer domain. Preserve the [guarded finite
checker](structural-checker.md) and the [inherited realization interface](inherited-realization.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Independent core denotation

`req~clafer-constraint-denotation~1`

Give independent mathematical meanings and constructor equations for all supported
Boolean, integer, unary-set and binary-relation constructors, both joins,
quantification, cardinality and no/one/lone/some helpers. Empty collections are
always defined (`Option.some ∅`), independent of class extents and map values.
Prove empty-set union/difference/intersection, subset, cardinality, multiplicity,
navigation and universal-quantifier laws, preserving strict undefined propagation
and undefined scalar extraction from emptiness. Apply [Q3](sources.md#appendix-d-rule-dispositions-q3) ordinary
intersection. Make span reduction explicit; retain original links and count
reference heads separately from dereferenced targets. Integrate the [partial singleton
extraction bridge](integer-extraction.md), deriving Appendix 6 numeric operand definedness from structural
map bounds, reference functionality and inheritance. Undefined is distinct from
false. Do not define truth by evaluator success or silently assume final operand
singletons. No executable evaluator is required; one would require a separate
agreement proof on its stated finite domain.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Constraint invariance and boundary witnesses

`req~clafer-constraint-semantic-laws~1`

Prove constructor equations and relevant environment, renaming and support
invariance. Exercise empty domains, nested shadowing, repeated map occurrences,
set versus link/reference-head counts, finite-cardinality boundaries and integer
extraction failure. Positive and negative witnesses must distinguish incorrect
intersection, join, comparison and quantifier interpretations. Keep original
span identities and all source typing/binding obligations.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

<a id="appendix-f-resolved-expression-inventory"></a>

## Appendix 6 resolved expression inventory

`req~clafer-appendix-f-expressions~1`

Supply all manual c01–c12 expansions from the accepted inherited inventory,
retaining implicit some, implication/equivalence, >=, repeated names,
relative/global/inherited navigation, no cache, server = parent and display-head
counts. Preserve [Q7](sources.md#figure-21b-and-the-accepted-q7-correction)'s display >= server direction without Figure 21's guard.
Exercise implication vacuity and actual operator combinations with positive and
negative witnesses. Check the resolved supports against the complete inherited
AST. General textual resolution remains separate. The extension requirement
for preservation, `req~clafer-constraint-preservation~1`, supplies the selected Compile/gluing bridge;
the complete combined fixture is specified separately by
requirement `req~clafer-appendix-f-complete~1`. See the
[denotation contract](constraint-denotation.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Derived source-constraint predicate meanings

`req~clafer-constraint-predicates~1`

For the resolved typed core of Appendix D.4, derive each source occurrence's
predicate meaning from its body, complete support graph, explicit external-binder
domains and a fixed integer realization. Evaluate at every object of its context
class. Introduce external binders in lexical order, checking each domain before
its binder enters scope; do not choose a domain from a mere existence proof.
Preserve empty-domain vacuity and distinguish undefined operations from defined
false bodies. Require shared resolved class identity, coherent original map links,
literal inheritance inclusions and actual integer-domain realization. Retain
local finiteness and singleton extraction obligations. Callers must not supply
arbitrary predicate meanings or assume the desired truth equivalence.

Prove correspondence between this meaning and independent source denotation on
admissible complete arity diagrams, including explicit closed-body specialization.
See the [preservation contract](constraint-preservation.md).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Selected Compile and gluing constraint correspondence

`req~clafer-constraint-preservation~1`

Prove the full arity-binding and source/formula satisfaction correspondence for
actual generated Compile bindings. Derive context ownership, repeated resolved
class and map identities, and preservation of original links; retain isolated
vertices and every support occurrence. A literal argument bag is not full binding
identity. Derive inclusion admissibility from generated local declarations while
keeping primitive-domain realization explicit.

Transport the interpreted source formula along the actual labeling morphism and
prove its membership in the exact declaration image. Compose with the generated
local/group/inheritance/abstract bank and its selected shared-object realization
to prove both directions of whole-model satisfaction correspondence. State
selected-core, primitive, typing/root, declaration-disjointness and
canonical-candidate assumptions
explicitly. Derive generation/completeness from actual construction; no client
supplies a complete semantic bridge. Generic model reduct does not imply
unrestricted reflection for arbitrary targets. Preserve effective-default
completeness, the original MCS total-args/key proof and positive-map input contract.
This extends the structural promises without reinterpreting them as earlier
expression-preservation results or claiming textual compiler correctness.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

<a id="constraint-preservation-sensitivity-and-appendix-f-support"></a>

## Constraint preservation sensitivity and Appendix 6 support

`req~clafer-constraint-preservation-witnesses~1`

Audit all twelve Appendix 6 bodies against positive-map Compile support and
preserve their complete resolved bindings. Check that each uses actual source
navigation; do not add dummy maps or weaken total args. Retain the full integer
domain and record any mismatch with finite primitive placeholders separately from
the actual `1..1` version/server operand bounds. The complete selected-model fixture is specified separately by
requirement `req~clafer-appendix-f-complete~1`; this interface supplies its semantic correspondence.

Provide predicate-satisfaction witnesses sensitive to version order, display-head
count, server/parent navigation, context/binding identity and changes to interpreted
bodies. Check explicit external domains and show that structural compilation
success does not discharge source truth. Preserve scalar-conversion failures and
the existing positive/negative core denotation examples.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Representative compilation and gluing

`req~clafer-representative-integration~1`

Apply the delivered Compile/gluing correctness interfaces to concrete resolved
models (SoSyM §6.2.4–5, selected Figures 16, 18, 21–23 and Appendix 6), proving
expected nesting, inheritance, shared-reference identity, multiplicity and typed
constraint-attachment relationships. Establish MCS validity, `FormalCD` validity
with complete effective defaults, and exact translated declaration preservation
for the selected concrete banks. Keep role identities, referents and names
separate; retain full support bindings and repeated constraint occurrences.

Check actual generated group predicates after both compilation and gluing. A
compiled/glued xor must accept one selected child object and reject zero and two,
with all individual optional child-head multiplicity formulas satisfied in each
case. Reuse the delivered group/structural semantics, including inherited fields;
AST group metadata alone does not meet this obligation. Reuse the complete
Appendix 6 declaration projection and its nonempty structural realization.

Compile and glue the selected Appendix 6 c02 typed attachment, preserving the
mandatory server and unguarded display-version >= server-version direction.
Derive the delivered integer-navigation bound/inclusion hypotheses from the
actual emitted local predicates under interpretation; keep the integer-domain
assumption explicit. Reuse the selected partial comparison and its defined
true/false and invalid-operand witnesses. Distinguish structural attachment,
operand definedness, interpreted predicate satisfaction and whole-model
satisfaction. Do not substitute Figure 21's optional guarded VC or assert general
expression preservation as part of this structural promise. The separate
denotation and preservation requirements state those semantic obligations.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Representative paper coverage accounting

`req~clafer-representative-coverage~1`

Maintain a concise [feature/source and completion matrix](representative-models.md)
linking every advertised feature to a checked example and actual theorem. Account
for all Appendix 6 d01–d26 declarations and c01–c12 conjuncts from the accepted
[inventory](inherited-realization.md), including every omission from each selected
fixture. Separate required results, proved statements, assumptions and unfinished
questions. Preserve the distinct source IDs of each representation; do not combine
separate fixtures into an unsupported full-model claim.

The structural projection includes all printed declarations; the separately
compiled c02 fragment is a supported subset, not full Appendix 6 completion.
Full interpretation of all printed constraints, final selections and a nonempty
satisfying full model have the separate contract `req~clafer-appendix-f-complete~1`. [Constraint preservation](constraint-preservation.md) depends on this structural milestone and
is not a prerequisite for its narrower result. Preserve independent public imports
for `DPGraph`, `FormalCD` and Clafer under the existing layer checks. Close the representative-integration issue only after its deliverables are
accepted and the implementing PR is merged.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl, proof

## Pinned resolved compiler import

`req~clafer-resolved-import~1`

Implement the authorized [resolved importer](resolved-import.md) under `Clafer/Verification/`, reusing the
accepted [effective core, candidate interface and guarded structural semantics](structural-checker.md). By default import
only analyzed JSON from the exact reviewed 0.5.8 release
`gsdlab/clafer@dbc06d37ef23eb9186d1016e3bf678858621e92d` under the versioned [import protocol](resolved-import.md). Preserve compiler UIDs
separately from display names, parent/super/reference identities, effective local
and group bounds, the exact `-1` unbounded sentinel and set/bag mode. Do not
fabricate authored/default provenance or enlarge the comparison fragment.
Validate nullable source spans as metadata, keeping the single-file library
capture distinct from CLI file-qualified JSON. Preserve apostrophe display names
and escaped, collision-distinct UIDs. Reject other compiler revisions, including
the previous 0.5.8 prerelease, 0.5.7 and 0.5.4, and mixed schemas. Historical
capture import and comparison replay use the original repository revision and
matching tools; preserve their evidence unchanged.
The explicitly selected [0.6.1](resolved-import.md#061-capture-and-replay) and
[0.6.0 release and candidate](resolved-import.md#060-capture-and-replay) profiles
may capture and replay the same guarded fragment. All three use generation schema
`clafer-generation/3`; `0.6.1` uses its own `generic-aeson-0.6.1/1` export schema
and `nightly-2026-12-04` lock, while the `0.6.0` pair share `generic-aeson-0.6.0/1`.
Each requires its own compiler and claferIG commits and archives, including when
two versions have identical source trees.
Require the enum flag to be false on user declarations and registry entries, check the lowering of unused abstracts and
the rebuilt backend map, and reject cross-profile bundles in every direction.
Check the modifier lists, decimal registry and exact default options
without adding temporal, inherited-reference or primitive-value support.

Use the [qualified 0.5.8 build](resolved-import.md#candidate-build-qualification)
for the exact compiler and matching claferIG JSON boundary. Validate source
archives, resolver/dependency lock, GHC/Stack versions and exporter/probe identities
together in current admission. Keep the historical 0.5.7 producer explicit and
separate for paired fixture checks; its build availability does not admit old
manifests or replace the original-revision replay requirement. Require deterministic
ascending UID-map exports, strict receipt validation on the common fixtures,
positive/negative captures, metadata/instance JSON order, escaping and schema
checks. Preserve decoded strings while documenting any differing escape bytes;
upstream byte-equivalence reports are not local execution evidence. A compiler
exception remains an execution error. Profile adoption preserves the guarded structural fragment and grants no
temporal, primitive or solver support. Require the selected compiler/version/
export-schema combination and reject mixed receipts. Check the group-layout
change through effective-bound captures and exact satisfying/violating candidates;
keep qualified type paths and initializer syntax outside the capture whitelist.
Exercise the release set-key helper with the actual consumed UID map. Preserve
direct set/bag comparisons and raw observations of inherited keys and the
parentless abstract exemption without admitting those richer forms to the
structural fragment.

Reject duplicate JSON keys, unknown fields/tags, duplicate/reserved/dangling IDs,
inconsistent nesting/bindings/type hierarchies, prohibited cycles, missing or
invalid cards, excluded modifiers and unsupported combinations. Preserve reference
cycles and repeated names. Reject expressions, assertions, objectives, primitives,
temporal forms, expression targets and backend escapes; no silent dropping.
Validate finite UID indexing, bounds, rank and unused-abstract certificates in Lean
before checking. Preserve candidate object/head occurrence identities and keep
malformed/unsupported input distinct from semantic violations.

State a fieldwise imported-data representation relation. Prove normalized identity,
edge/bound/mode preservation and structural-satisfaction correspondence for accepted
inputs, deriving well-formedness/support from admission. Compose with the existing
checker correctness and selected interpretation; roundtrips alone do not suffice.
Keep JSON/parser/capture and runtime assumptions explicit. Supply kernel/native
witnesses and actual pinned export tests, including repeated names, repeated-target
bag/set heads, inheritance, nesting/groups, unused abstracts and malformed versions.
Exercise the retained keyword/numeric defaults and unreachable concrete-group rejection
without adopting them as new Lean semantics; retain the documented differences.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof, utest

## Same-generation compiler capture

`req~clafer-compiler-capture~1`

Provide external capture/protocol scripts under `scripts/verification/` and
fixtures under `tests/`. Pin compiler source, resolver/dependencies, build tools,
export schema and effective options. Capture JSON and static Alloy in one analyzed
compiler invocation, retaining original bytes, common manifest and SHA-256 hashes,
pre/post-string-pass IR, empty string maps, the actual consumed UID map/fixed
registry and output symbol/field ownership with backend cardinality processing.
For 0.5.7 retain the pre-optimization source map, the renamed backend IR and the
total injective source-UID-to-Alloy-name map, including identity entries. Check
both branches of conditional consumed-map rebuilding, complete mapping coverage,
reserved/derived symbol collisions and exact identity transport. Retain and check
mandatory zero scopes for precisely the admitted unused abstract leaves under
strategy None; other inferred scopes remain excluded.
Reject absent/inconsistent receipts, unsupported options and source forms erased
by analysis, including enums/initializers/escapes/directives. Require no-string
input. Validate explicit bounds/root conventions; global cards and inferred scopes
are not source semantics. Do not claim independently generated outputs are paired.

Use deterministic error categories and replay, actual pinned-compiler execution
in validation, upstream MIT attribution where material is copied, source matching,
full pinned Lean/kernel/axiom/layer/import checks and IntentBond with independent
semantic review before acceptance. Parser/type/optimizer correctness upstream and
the separately scoped [bounded comparison harness](bounded-comparison.md) solver/search/pin/decode integration remain outside this claim.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl, utest

## Exact bounded candidate comparison

`req~clafer-bounded-comparison~1`

Implement the accepted [bounded comparison harness](bounded-comparison.md) under `scripts/verification/`, tests/fixtures
under `tests/` and any Lean additions under `Clafer/Verification/`. Reuse the [strict same-generation capture/import](resolved-import.md)
and [effective core, finite candidates, semantic bridges and verified checker](structural-checker.md). Preserve S/X/D guards, distinct
UIDs/names/referents, occurrence identities and raw unrelated-class overlap. Apply
the [declaration-disjointness rule](sources.md#declaration-disjointness-clarification) in satisfaction without filtering admission or
enumeration. Preserve existing public roots, package
and dependency directions and all checker/compile promises.

For each supported core, explicit manual bound vector and well-formed candidate,
compare the checker with the same candidate in actual pinned generated Alloy.
Report both discrepancy directions, agreement, unsupported/malformed input,
adapter/decoder failure and inconclusive execution separately. Typed missing or
multiple endpoints, root/cover/key/bound violations remain negative checker
inputs; malformed bytes/endpoints retain their diagnostics. Every SAT result must
decode faithfully before it can count as a match or semantic discrepancy. Support
the unpinned witness-to-checker direction without calling it reverse completeness.

Use the pinned compiler and accepted Alloy 6.2.0/SAT4J/Java 17 profile in
[the contract](resolved-ir-comparison.md). Preserve generated facts; record only
the generated command replacement and added pin/manual-bound predicate. Validate
resolved command AST, every signature bound/exactness flag (including abstract
bounds), fixed options, runtime/build and wall/heap/address-space limits. Justify
integer range independently over generated and added formulas, including relation
tuple counts/unions; inadequate arithmetic or execution failure cannot be UNSAT
agreement. No fallback, inferred-scope adequacy or optimizer correctness claim.

Acceptance of changes to this harness includes actual compiler/backend runs, the
complete pinned Lean/kernel/axiom/layer/import validation, IntentBond source matching and independent semantic
review of all eight [bounded comparison harness](bounded-comparison.md) criteria. Required CI must fail unresolved harness errors;
no missing-tool skips, scope weakening or substitution of documentation checks
for executable acceptance applies.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl, utest

## Candidate and Alloy representation fidelity

`req~clafer-alloy-representation~1`

Specify and independently review the [candidate/Alloy relation](bounded-comparison.md).
Equality-pin complete signature extents and every complete binary field, including
empty relations, using receipt-declared symbols/owners/arities and distinct
quantified variables rather than added subtype signatures. Transport manual bounds,
field endpoints, pins and decoded witnesses through the checked compiler profile's
UID-to-Alloy mapping; keep candidate UIDs unchanged and choose collision-free
auxiliary predicate/object-variable names. Preserve shared
inherited objects and each reference-head occurrence. Justify the virtual root,
top-level containment, used objects and every classified auxiliary; unknown
auxiliaries are unsupported. Decode under only reviewed object/link bijections
and validate witnesses against the original candidate, not endpoint-reduced data.
Keep the stable unrelated-overlap candidate and require `agree_violates` under the [declaration-disjointness clarification](sources.md#declaration-disjointness-clarification),
without changing its exact pin or representation. Distinguish intrinsic
generated-model restrictions from adapter/domain/bitwidth
failures before reporting a discrepancy. State the external trust assumptions;
serialization roundtrips and trace links alone do not establish this relation.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, utest

## Bounded search and deterministic counterexample replay

`req~clafer-comparison-replay~1`

Supply the contract's E1–E14 boundary cases, first repeated-target sets/bags, then
nesting, empty/zero/optional/exact/bounded/unbounded finite counts, groups and
selected inheritance/abstract cases. Run a small fully enumerated finite domain
and seeded candidates; document generator validity/distribution, precise domain,
renaming, coverage and shrinking. Exhaustiveness requires all specified membership
subsets/typed tables or a justified complete symmetry reduction and all cases
completed. Keep requested/admitted/completed denominators, interruptions, unsupported
inputs and execution failures. Neither SAT-witness enumeration nor sampled success
establishes both-direction completeness or unbounded correctness.

Detect three controlled injected defects: omitted set uniqueness, collapsed
duplicate bag occurrences and changed/dropped cardinality. Retain minimal
deterministic replays and identify these as mutations, not compiler allegations.

Use strict `clafer-structural-comparison/v1` artifacts with duplicate-key/version
rejection, raw source/IR/Alloy/core/candidate/pin/command/witness hashes, exact
bounds/options/versions/seeds, observed verdicts, null stages not run, diagnostics,
limits/completeness and replay commands. Manifest references are acyclic; results
and outputs cannot change input identity. Save execution evidence externally;
keep licensed stable regression fixtures in tests and no diaries in living docs.

Replay requires no LLM and validates its inputs/source and runtime identities.
Record the actual checkout commit in `lean_commit`, or `null` when the source
root has no `.git` metadata. Never substitute a parent repository's commit.
Absent Git metadata does not waive complete `source.json` byte hashes, manifest
input hashes or replay source/runtime checks; corrupt metadata and Git execution
failures remain execution errors. No automated upstream issue or comment posting
is part of the harness.

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl, utest

<a id="complete-resolved-appendix-f-integration"></a>

## Complete resolved Appendix 6 integration

`req~clafer-appendix-f-complete~1`

Represent every printed declaration and c01–c12 conjunct of SoSyM Appendix 6
PDF p.34 in one resolved/defaulted input, including the final dual, extraDisplay
and large selections. Organize the case study under `Clafer.Examples.Telematics`
with module names describing their roles. Distinguish the full model from its
structural projection, expression environments and `FormalCD.Telematics`'s
Figure 21 model; appendix numbering belongs in source citations.
Reconcile the visually checked source inventory with
actual owner/position attachments, repeated size identities, all seven super
edges, five abstract families and three xor groups. Reuse the accepted source
elaboration, accepted source corrections and inherited-field/group decisions
without replacing or omitting a body.
Prove the input contract, real positive-map support, generated structural MCS
validity, gluing incidence/metadata/default obligations and final `FormalCD` validity.
Keep the structural MCS distinct from the augmented zero-arrow bank.

Construct a concrete nonempty satisfying configuration with two ECUs and two
displays per ECU, correct server/parent and master relationships, no cache and
all final selections. Realize the primitive integer head as all mathematical
integers with unrestricted 0..* bounds and actual root containment; retain
mandatory 1..1 version/server fields and finite counted nonprimitive collections.
Derive numeric definedness from actual navigation and bounds. Discharge all
hypotheses of `Compile.ConstraintMeaning.whole_model` for this same configuration
and its canonical descent into the exact generated/glued diagram. Neither a
source-truth-only theorem nor an assumed correspondence meets this requirement.

Document remaining elaboration assumptions and finite-evaluation boundaries
in [the full-model contract](telematics.md). This requirement extends the selected
interfaces above; it does not rename representative/subset proofs into full-model
acceptance, claim a finite entire interpretation or broaden the [finite structural checker](structural-checker.md).

Covers:
- `intent~formalization-foundation~1`
- `intent~traceable-contributions~1`

Needs: impl, proof

<a id="complete-appendix-f-rejection-witnesses"></a>

## Complete Appendix 6 rejection witnesses

`req~clafer-appendix-f-rejections~1`

Supply focused negative witnesses for zero/two xor selections, wrong display
count, forbidden cache, wrong server/parent relationship and lower display
version. Identify the violated obligations of the complete resolved model and
connect failures to actual attachments/generated predicates. Coupled failures
are permitted; independent isolation requires its own proof. Preserve sensitive
operator witnesses for c01/c05/c07/c08/c09, including implication vacuity even
where the positive final selection makes a branch vacuous.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Reusable span and navigation laws

`req~reusable-span-laws~1`

Expose the span-only representation and navigation laws in DPGraph, independently
of FormalCD and Clafer. Derive exact-one link multiplicity from totality and
single-valuedness, identity-inclusion normalization, functional composite-fiber
multiplicity preservation and two-component functional keys. Retain arbitrary
object/link universes in the general span lemmas. Ambient navigation and join
must explicitly reduce original spans, preserving the underlying link carriers;
set images do not count parallel links twice. Singleton-image conclusions require
the stated link hypotheses. Finite count comparison must agree with embedding-based
InRange under a local Fintype assumption, including empty fibers and unbounded
upper limits, without imposing finite carriers on generic models.

These are derived laws of SoSyM Appendix 2 mappings/composition, Table 3 and
Appendix 1, reused by Appendix 4 constraint meanings.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Exact declaration-image semantics

`req~dpgraph-declaration-image~1`

Provide model-satisfaction equivalence when the target declarations are exactly
the translated image of the source declarations under a graph map. Support
indexed banks with repeated formulas and collisions after translation; retain full
graph bindings, including isolated vertices. The theorem must require the exact
image hypothesis, not merely declaration preservation. Reuse the general law in
Clafer group and inherited-realization gluing proofs. Keep independent semantic
universes and preserve the counterexample to reflection with extra target
obligations. This is a derived Appendix 2 satisfaction law (legacy B.5).

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Reusable referent graph construction

`req~dpgraph-referent-image~1`

Construct the graph of used vertex and arrow referents through Quiv/Prefunctor,
from endpoint-indexed occurrences with explicit referent assignments. Equal arrow
referents must have equal endpoint referents. Identification uses referent equality,
not names or common endpoints; permit noninjective vertex labeling and preserve
distinct parallel-arrow referents. Transport an indexed formula bank to its exact
declaration image and supply a declaration-preserving labeling morphism. Impose
no naming, finite-carrier or default policy and claim no global pushout existence.
Clafer MCS gluing must reuse this construction while retaining its own role and
resolved-identity obligations. Source: Appendix 2 Definitions 6–10 and §6.2.5.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Reusable FormalCD metadata descent

`req~formalcd-referent-descent~1`

Descend names, predefined annotations and map modes along a referent graph only
when they are constant on its identification fibers. Derive RawOver.WellFormed
from explicit naming, referent-level predefined uniqueness and source-bank
completeness of ordinary and inclusion defaults. Preserve the exact declaration
image: insert no defaults and derive no model-existence claim. Support the existing
small compatible vocabularies and registry without importing Clafer. Clafer must
supply its metadata/origin adapter and reuse the generic validity proof.
Source: SoSyM §§6.1.1–3 and 6.2.5.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof

## Reusable explicit integer realization

`req~formalcd-integer-realization~1`

Provide explicit integer interpretation data in FormalCD independently of the
Figure 21 example and Clafer syntax: an injective Int encoding into an ambient
object type, a decoder inverse on that encoding, and its image domain. Partial
extraction succeeds exactly for an encoded singleton; empty, multiple-object and
off-domain sets are undefined. Prove uniqueness, success/failure equivalences and
correspondence between the complete domain and mathematical Int. Reuse these
definitions in the guarded VC extension and Clafer IntegerBinding; preserve
compatibility names. Neither registry annotations nor extraction impose a finite
integer domain, and a general primitive-domain framework remains outside scope.
Source: SoSyM §6.1/Figure 21 and the selected Appendix 4 primitive bridge.

Covers:
- `intent~formalization-foundation~1`

Needs: impl, proof
