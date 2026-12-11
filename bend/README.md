# Bend

Parallel formalization on the `bend` integration branch; topic PRs target `bend`.
Lean remains the priority on `main`. The [shared intent](../docs/intent.md),
[requirements](../docs/spec.md) and [source map](../docs/sources.md) own the semantics.
The [roadmap](https://github.com/kbak/clafer-semantics/issues/220) orders the remaining
work through DPGraph, FormalCD and Clafer.

| Lean correspondence | Bend declarations | Delivered boundary |
| --- | --- | --- |
| `Quiver`, `Prefunctor` / [Signature](../DPGraph/Signature.lean) | [Graph](DPGraph/Graph.bend) | Unbundled vertex type and dependent edge family; arbitrary carriers, incidence-preserving maps, identity and composition |
| `Prefunctor` unit/associativity laws | [LAWS](DPGraph/LAWS.bend), [PROOF](DPGraph/PROOF.bend) | Whole-map left/right units and associativity; pointwise vertex/edge units |
| [Formula](../DPGraph/Formula.lean), `translate`, `translate_id`, `translate_comp` | [Formula](DPGraph/Formula.bend) and the same laws/proofs | Full bindings, including isolated vertices and parallel arrows; translation identity and composition |
| [Interpretation.Satisfies / satisfies_translate](../DPGraph/Semantics.lean) | [Semantics](DPGraph/Semantics.bend) and the same laws/proofs | Both directions for arbitrary predicates on full arity diagrams; no whole-model reduct or category packaging yet |
| [BendFoundation](../DPGraph/BendFoundation.lean) | [Examples](DPGraph/Examples.bend), [Fixture](DPGraph/Fixture.bend) | Concrete full-binding comparison; the parallel-arrow mutation challenges the supplied map's observation law |
| [Basic / Morphism / Category](../DPGraph/Morphism.lean) | [Semantic graphs](DPGraph/semantic/Graph.bend), [diagrams](DPGraph/semantic/Diagram.bend), [laws](DPGraph/semantic/LAWS.bend), [proofs](DPGraph/semantic/PROOF.bend) | Total edges, certified maps and declarations; pointwise semantic equality, proof-insensitive morphisms, identity, composition, congruence and category laws |
| [Interpretation.Satisfies](../DPGraph/Semantics.lean) | [Semantic satisfaction](DPGraph/semantic/Semantics.bend) | Certified bindings/models; both directions of translation and equality-respect, with arbitrary extensional meanings |
| [IsModel / Model / reduct](../DPGraph/Semantics.lean) | [Whole models](DPGraph/restriction/Model.bend), [laws](DPGraph/restriction/LAWS.bend), [proofs](DPGraph/restriction/PROOF.bend) | Universal declaration satisfaction; certified restriction by precomposition, identity/composition, certificate independence and semantic congruence |
| [ModelTransport](../DPGraph/ModelTransport.lean) | [Transport](DPGraph/transport/Transport.bend), [laws](DPGraph/transport/LAWS.bend), [proofs](DPGraph/transport/PROOF.bend) | Split-morphism injectivity and explicit model preimages under semantic equality; infinite-carrier witnesses refute both reversed directions |
| [Whole-model correspondence](../DPGraph/BendRestriction.lean) | [Interpreted witnesses](DPGraph/restriction/Fixture.bend) | Exact model correspondence and restriction in Lean; finite/infinite observations, failed bare-map restriction, failed reflection and reversed-precomposition rejection |
| [Mathematical correspondence](../DPGraph/BendMorphism.lean) | [Semantic witnesses](DPGraph/semantic/Fixture.bend), [finite arity](DPGraph/semantic/Finite.bend) | General graph/map correspondence and arbitrary set representation; infinite vertices, parallel arrows, isolated bindings, equivalent descriptions and missing-declaration rejection |
| [Span.Basic](../DPGraph/Span/Basic.lean), [mathematical correspondence](../DPGraph/BendSpan.lean) | [Spans](DPGraph/span/Span.bend), [isomorphisms](DPGraph/span/Iso.bend), [laws](DPGraph/span/LAWS.bend), [proofs](DPGraph/span/PROOF.bend) | Individually identified links, live endpoint maps, head isomorphisms, reduction and inversion; parallel/empty/infinite witnesses |
| [IndexedFamily](../DPGraph/Span/IndexedFamily.lean), [mathematical correspondence](../DPGraph/BendFamily.lean) | [Families](DPGraph/family/Family.bend), [equivalences](DPGraph/family/Equivalence.bend), [dependent sums](DPGraph/family/Dependent.bend), [laws](DPGraph/family/LAWS.bend) | Owned index carriers, certificate-insensitive fibers, span roundtrips, global/fiberwise bijections and exact admitted actions |
| [Span.Composition](../DPGraph/Span/Composition.lean), [mathematical correspondence](../DPGraph/BendComposition.lean) | [Admitted heads](DPGraph/admitted/Span.bend), [bijections](DPGraph/admitted/Bijection.bend), [composition](DPGraph/admitted/Composition.bend), [laws](DPGraph/admitted/LAWS.bend) | Certificate-insensitive link pairs, units, associativity, source-fiber compatibility and unconditional relational reduction |
| [Span.Relation](../DPGraph/Span/Relation.lean), [mathematical correspondence](../DPGraph/BendRelation.lean) | [Relations](DPGraph/relation/Relation.bend), [canonical reduction](DPGraph/relation/Reduction.bend), [fibers](DPGraph/relation/Fiber.bend), [laws](DPGraph/relation/LAWS.bend) | Joint and fiberwise injectivity; exact criterion for witness-independent inverse extraction and ordinary relation-isomorphism existence |
| [Composition criteria](../DPGraph/Span/Relation.lean), [mathematical correspondence](../DPGraph/BendSupport.lean) | [Support identities](DPGraph/support/Core.bend), [relations](DPGraph/support/Relational.bend), [laws](DPGraph/support/LAWS.bend) | Composite injectivity and unique intermediate objects; arbitrary supports with separate link keys, partial-relation sufficient cases and counterexamples |
| [Unary meanings](../DPGraph/Predicates/Meaning.lean), [mathematical correspondence](../DPGraph/BendUnary.lean) | [Unary predicates](DPGraph/predicates/Unary.bend), [laws](DPGraph/predicates/LAWS.bend), [proofs](DPGraph/predicates/PROOF.bend) | Set-valuedness, totality and link-sensitive single-valuedness; exact source-fiber characterizations |
| [Semantic span isomorphisms](../DPGraph/BendIsomorphism.lean) | [Isomorphisms](DPGraph/isomorphism/Iso.bend), [unary invariance](DPGraph/isomorphism/Unary.bend), [laws](DPGraph/isomorphism/LAWS.bend), [proofs](DPGraph/isomorphism/PROOF.bend) | Isomorphisms of represented link identities, identity/symmetry/composition, live actions and semantic roundtrips, reduction and unary invariance |
| [Literal inclusion](../DPGraph/BendInclusion.lean) | [Ambient carriers](DPGraph/inclusion/Ambient.bend), [inclusion](DPGraph/inclusion/Inclusion.bend), [laws](DPGraph/inclusion/LAWS.bend), [proofs](DPGraph/inclusion/PROOF.bend) | Exactly one semantic link per source fixing its ambient object; arbitrary subset presentations, isomorphism invariance, subset and identity consequences |
| [Inverse and commutation](../DPGraph/BendSpanPredicates.lean) | [Inverse](DPGraph/pathpredicates/Inverse.bend), [composition](DPGraph/pathpredicates/Composition.bend), [meanings](DPGraph/pathpredicates/Meaning.bend), [laws](DPGraph/pathpredicates/LAWS.bend) | Isomorphism lifting through inversion and full pullback composition; inverse symmetry and relabeling invariance of inverse and triangle commutation |
| [Typed predicate signatures](../DPGraph/BendPredicateSignature.lean) | [Vocabulary](DPGraph/signature/Vocabulary.bend), [arities](DPGraph/signature/Arity.bend), [bindings](DPGraph/signature/Binding.bend), [laws](DPGraph/signature/LAWS.bend) | Full vertex/edge bindings and typed formulas; all symbol payloads, repeated arguments and empty-family centers |
| [Cover and disjointness](../DPGraph/BendCoverage.lean) | [Families](DPGraph/coverage/Family.bend), [meanings](DPGraph/coverage/Meaning.bend), [transport](DPGraph/coverage/Transport.bend), [laws](DPGraph/coverage/LAWS.bend) | Actual cover witnesses and common-target disjointness; arbitrary member domains, bags, isomorphism invariance and zero-family laws |
| [Bag-sensitive keys](../DPGraph/BendBagKey.lean) | [Fibers](DPGraph/bagkeys/Fiber.bend), [bag equivalence](DPGraph/bagkeys/Bag.bend), [keys](DPGraph/bagkeys/Meaning.bend), [laws](DPGraph/bagkeys/LAWS.bend) | Original fiber identities and target-preserving bag equivalence; key invariance, actual fiber actions and zero-member/subsingleton correspondence |
| [Functional keys](../DPGraph/BendFunctionalKey.lean) | [Function spans](DPGraph/functionalkeys/Function.bend), [tuples](DPGraph/functionalkeys/Tuple.bend), [normalization](DPGraph/functionalkeys/Normalize.bend), [laws](DPGraph/functionalkeys/LAWS.bend) | Singleton bags and pointwise tuple injectivity; total/single-valued normalization with exact live-evidence packaging, zero arity and repeated marriages |
| [Cardinal multiplicity](../DPGraph/BendMultiplicityBounds.lean) | [Embeddings](DPGraph/multiplicity/Embedding.bend), [ranges](DPGraph/multiplicity/Range.bend), [meanings](DPGraph/multiplicity/Meaning.bend), [laws](DPGraph/multiplicity/LAWS.bend) | Source/target bounds on semantic link fibers; coherent batches, invariance, duality, set-valued specialization and constructive infinite-fiber obstruction |
| [Ambient semantic graph](../DPGraph/BendAmbientGraph.lean) | [Vertices](DPGraph/ambient/Vertex.bend), [arrows](DPGraph/ambient/Arrow.bend), [bindings](DPGraph/ambient/Binding.bend), [laws](DPGraph/ambient/LAWS.bend) | Equal subset extents with fixed ambient identity; full admission and precomposition, exact vertex observations and original-link-preserving diagram representations |
| [Fixed semantic span views](../DPGraph/BendSemanticViews.lean) | [Spans](DPGraph/semantic_views/Span.bend), [realization](DPGraph/semantic_views/Realization.bend), [bindings](DPGraph/semantic_views/Binding.bend), [laws](DPGraph/semantic_views/LAWS.bend) | Literal designated-head and full-binding equality, preserving original links with arbitrary duplicate support witnesses |
| [Concrete interpretation](../DPGraph/BendPredicateInterpretation.lean) | [Packets](DPGraph/interpretation/Packet.bend), [dispatch](DPGraph/interpretation/Dispatch.bend), [interpretation](DPGraph/interpretation/Concrete.bend), [laws](DPGraph/interpretation/LAWS.bend) | All built-in meanings on admitted full bindings, exact membership and ordinary-diagram completeness; generic satisfaction and whole-model restriction |
| [Declaration unions](../DPGraph/BendPushoutData.lean) | [Banks](DPGraph/pushout/Bank.bend), [union](DPGraph/pushout/Union.bend), [cocones](DPGraph/pushout/Cocone.bend), [models](DPGraph/pushout/Models.bend), [laws](DPGraph/pushout/LAWS.bend) | Arbitrary declaration sets, exact translated union, certified injections and full commuting square; compatible models retain their actual reducts |
| [Pushout universality](../DPGraph/BendPushoutUniversal.lean) | [Carrier property](DPGraph/pushoutuniversal/Carrier.bend), [mediator](DPGraph/pushoutuniversal/Lift.bend), [identity-leg construction](DPGraph/pushoutuniversal/Identity.bend), [laws](DPGraph/pushoutuniversal/LAWS.bend) | A supplied carrier universal property lifts to the exact declaration union; actual mediator, both full-map factors and uniqueness, with explicit universe bounds |
| [Model amalgamation](../DPGraph/BendModelAmalgamation.lean) | [Amalgamation](DPGraph/amalgamation/Amalgamation.bend), [restriction](DPGraph/amalgamation/Restriction.bend), [round trips](DPGraph/amalgamation/Roundtrip.bend), [laws](DPGraph/amalgamation/LAWS.bend) | Actual whole-model reducts and inverse from a supplied carrier mediator; arbitrary extensional meanings and both full-map inverse laws |
| [Used referents](../DPGraph/BendReferentImage.lean) | [Images](DPGraph/referent/Image.bend), [graph](DPGraph/referent/Graph.bend), [declarations](DPGraph/referent/Declarations.bend), [laws](DPGraph/referent/LAWS.bend) | Supplied exact image presentations preserve original referents; incidence-consistent labeling and exact declaration-image model reflection |
| [Navigation and relational laws](../DPGraph/BendNavigation.lean), [normalization](../DPGraph/BendRelationalNormalization.lean), [finite counts](../DPGraph/BendFiniteCount.lean) | [Navigation](DPGraph/navigation/Image.bend), [composition](DPGraph/navigation/CompositeFiber.bend), [finite counts](DPGraph/navigation/FiniteCount.bend), [laws](DPGraph/navigation/LAWS.bend) | Original-link composition and multiplicity, existential object navigation, exact-one and functional-key laws; finiteness only on the counted key image |
| [Compatible vocabularies](../FormalCD/BendVocabulary.lean) | [Vocabulary](FormalCD/vocabulary/Code.bend), [formula inclusion](FormalCD/vocabulary/Embed.bend), [laws](FormalCD/vocabulary/LAWS.bend) | Fixed full arity isomorphisms, coherent symbol equality reflection, arbitrary interpretation restriction and disjoint extension |
| [FormalCD metadata and validity](../FormalCD/BendStructure.lean), [names](../FormalCD/BendName.lean) | [Raw diagrams](FormalCD/structure/Raw.bend), [supported diagrams](FormalCD/structure/Supported.bend), [laws](FormalCD/structure/LAWS.bend) | Ordinary Unicode names, optional registry identities, full unary bindings and exact naming/default obligations |
| [FormalCD morphisms](../FormalCD/BendMorphism.lean) | [Metadata-preserving maps](FormalCD/morphisms/Hom.bend), [model reduct](FormalCD/morphisms/Reduct.bend), [laws](FormalCD/morphisms/LAWS.bend) | Shared supported vocabulary and registry, exact metadata preservation, full-map category and inherited reduct laws |
| [Metadata on referent graphs](../FormalCD/BendReferentDescent.lean) | [Metadata descent](FormalCD/descent/Metadata.bend), [defaults](FormalCD/descent/Defaults.bend), [supported target](FormalCD/descent/Raw.bend), [laws](FormalCD/descent/LAWS.bend) | Equal-referent consistency, source naming and complete defaults; exactly the translated declarations |
| [Figure 21c construction](../FormalCD/BendMetamodelShape.lean) | [Shape and bindings](FormalCD/metamodel/Shape.bend), [effective declarations](FormalCD/metamodel/Declarations.bend), [supported diagram](FormalCD/metamodel/Basic.bend), [laws](FormalCD/metamodel/LAWS.bend) | Exact source inventory and full formulas, naming/default validity; args is total and bag-valued |
| [Full candidate and formula identity](../FormalCD/BendFormulaIdentity.lean) | [Admission](FormalCD/binding/Admission.bend), [round trips](FormalCD/binding/Identity.bend), [projection limits](FormalCD/binding/Projection.bend), [laws](FormalCD/binding/LAWS.bend) | Every vertex and indexed arrow, exact incidence admission, full semantic equality; bag and arrow-only projections can lose identity |
| [Bounded syntactic self-description](../FormalCD/BendSelfDescription.lean) | [Representation](FormalCD/selfdescription/Description.bend), [laws](FormalCD/selfdescription/LAWS.bend) | Actual supported metamodel and full-formula round trips; syntactic well-formedness without a model assumption |
| [Explicit integer realization](../FormalCD/BendInteger.lean) | [Integer domain](FormalCD/integer/Realization.bend), [partial extraction](FormalCD/integer/Result.bend), [laws](FormalCD/integer/LAWS.bend) | All integers; exact singleton extraction relation with admitted context and collection, without a general set decision procedure |
| [Name and arity disciplines](../FormalCD/BendDisciplineInterpretation.lean) | [Name](FormalCD/disciplines/Name.bend), [arity](FormalCD/disciplines/Arity.bend), [fixed interpretation](FormalCD/disciplines/Interpretation.bend), [fragment](FormalCD/disciplines/Fragment.bend), [laws](FormalCD/disciplines/LAWS.bend) | Exact contexts, original-link indexing and literal keys; selected-descriptor correspondence per original binding and coherent family, with a three-declaration model |
| [Guarded VC](../FormalCD/BendVC.lean) | [Integer order](FormalCD/integer/Order.bend), [raw/guarded laws](FormalCD/vc/Equivalence.bend), [interpretation](FormalCD/vc/Interpretation.bend), [extraction](FormalCD/vc/Extraction.bend), [laws](FormalCD/vc/LAWS.bend) | Actual full formula, original inherited links and all integers; absent-server truth retains exact integer-domain equality |
| [Complete Figure 21b](../FormalCD/BendTelematicsShape.lean), [whole models](../FormalCD/BendTelematicsModels.lean) | [Construction](FormalCD/telematics/Basic.bend), [whole model](FormalCD/telematics/ModelsWhole.bend), [protocol](FormalCD/telematics/ModelsProtocol.bend), [laws](FormalCD/telematics/ModelsLAWS.bend) | Exact effective bank and metadata; every non-VC declaration for arbitrary versions, with whole-model existence exactly the guarded comparison |
| [Effective formula banks](../FormalCD/BendEffectiveSyntax.lean) | [Identities](FormalCD/realization/Bank.bend), [arguments](FormalCD/realization/Arguments.bend), [laws](FormalCD/realization/LAWS.bend) | Complete full-formula identities, original occurrence fibers and exact support/bag-separation conditions; empty, infinite and repeated-image witnesses |
| [Tagged syntax extents](../FormalCD/BendTaggedExtents.lean) | [Carriers](FormalCD/reification/Extents.bend), [membership](FormalCD/reification/Membership.bend), [reserved names](FormalCD/reification/Reserved.bend), [laws](FormalCD/reification/LAWS.bend) | Exact Figure 21c node extents; original subclass identities, all symbols and Unicode names, and duplicate/unrealized registry names |
| [Canonical realization spans](../FormalCD/BendRealizationArrows.lean) | [Arrows](FormalCD/encoding/Construct.bend), [full binding](FormalCD/encoding/Admission.bend), [laws](FormalCD/encoding/LAWS.bend) | Literal inclusions, source-indexed function links and original argument occurrences; exact endpoint correspondence to the canonical encoding |
| [Canonical name discipline](../FormalCD/BendCanonicalNames.lean) | [Context](FormalCD/canonical_names/Context.bend), [name square](FormalCD/canonical_names/Square.bend), [satisfaction](FormalCD/canonical_names/Construct.bend), [laws](FormalCD/canonical_names/LAWS.bend) | All name obligations for the actual full-binding restriction; original-link isomorphism, duplicate/unrealized names and both predefined kinds |
| [Canonical arity discipline](../FormalCD/BendCanonicalArities.lean), [selected-fiber correspondence](../FormalCD/BendFiberDescriptor.lean) | [Descriptor](FormalCD/canonical_arities/Descriptor.bend), [occurrence identities](DPGraph/family/Occurrence.bend), [satisfaction](FormalCD/canonical_arities/Construct.bend), [laws](FormalCD/canonical_arities/LAWS.bend) | Actual argument fibers, complete source bindings and exact targets; semantic occurrence equality with fixed descriptor selection |
| [Canonical support and separation](../FormalCD/BendCanonicalRestrictions.lean) | [Support](FormalCD/canonical_restrictions/Support.bend), [argument bags](FormalCD/canonical_restrictions/Arguments.bend), [literal key](FormalCD/canonical_restrictions/LiteralKey.bend), [laws](FormalCD/canonical_restrictions/LAWS.bend) | Total args iff source support; literal bag key iff complete-formula separation, preserving repeated occurrences and isolated-vertex distinctions |
| [Canonical satisfaction reflection](../FormalCD/BendCanonicalReflection.lean) | [Argument totality](FormalCD/canonical_reflection/Arguments.bend), [key reflection](FormalCD/canonical_reflection/KeyReflection.bend), [source separation](FormalCD/canonical_reflection/KeySatisfaction.bend), [laws](FormalCD/canonical_reflection/LAWS.bend) | Direct necessity and sufficiency on the actual full restrictions, consuming ordinary concrete witnesses without an extra extraction protocol |
| [Canonical whole model](../FormalCD/BendCanonicalModel.lean) | [Interpretation](FormalCD/disciplines/FiberInterpretation.bend), [declarations](FormalCD/canonical_model/Declarations.bend), [whole model](FormalCD/canonical_model/Whole.bend), [laws](FormalCD/canonical_model/LAWS.bend) | Full declaration equality closure and the actual encoded model; satisfaction exactly when support and separation hold, under fixed selector alignment |
| [Exact raw reconstruction](../FormalCD/BendReconstruction.lean) | [Retained data](FormalCD/reconstruction/Representation.bend), [decoder](FormalCD/reconstruction/Decode.bend), [roundtrip](FormalCD/reconstruction/Full.bend), [laws](FormalCD/reconstruction/LAWS.bend) | Every typed effective declaration and all metadata roundtrip from the encoding, locally aligned context and explicit modes, including rejected encodings |
| [Closed canonical interpretation](../FormalCD/BendClosedArity.lean) | [Fixed context](FormalCD/closed_arity/Context.bend), [meaning](FormalCD/closed_arity/Meaning.bend), [closed models](FormalCD/closed_arity/ClosedDefault.bend), [laws](FormalCD/closed_arity/LAWS.bend) | Canonical/missing alternatives over fixed semantic views; actual whole-model characterization without a supplied selector |
| [Metamodel source conditions](../FormalCD/BendMetamodelInventory.lean) | [Indexed arities](FormalCD/self_inventory/Arity.bend), [exact bank](FormalCD/self_inventory/Bank.bend), [separation](FormalCD/self_inventory/Separation.bend), [laws](FormalCD/self_inventory/LAWS.bend) | Complete original occurrences, exact effective identities and source support/separation for Figure 21c |
| [Local raw reconstruction](../FormalCD/BendLocalReconstruction.lean) | [Retained data](FormalCD/local_reconstruction/Representation.bend), [closed-context reconstruction](FormalCD/local_reconstruction/Closed.bend), [laws](FormalCD/local_reconstruction/LAWS.bend) | Exact decoder agreement and complete raw roundtrip from local fields, without selector or model premises |
| [Metamodel self-instance](../FormalCD/BendSelfInstance.lean) | [Closed model](FormalCD/self_instance/Construct.bend), [actual carriers](FormalCD/self_instance/Carriers.bend), [reconstruction](FormalCD/self_instance/Reconstruction.bend), [laws](FormalCD/self_instance/LAWS.bend) | The particular Figure 21c model with thirty formula identities and forty-six original argument links; exact local raw reconstruction |
| [Canonical builtin declarations](../FormalCD/BendCanonicalBuiltins.lean) | [Function spans](FormalCD/canonical_builtins/Unary.bend), [literal inclusions](FormalCD/canonical_builtins/Inclusions.bend), [partitions](FormalCD/canonical_builtins/Partitions.bend), [satisfaction](FormalCD/canonical_builtins/Extended.bend), [laws](FormalCD/canonical_builtins/LAWS.bend) | All unconditional declarations on the actual full encoding, with original link identities and common-target disjointness |
| [Resolved Clafer syntax](../Clafer/BendResolvedSyntax.lean) | [Fields](Clafer/syntax/Data.bend), [defaults](Clafer/syntax/Defaults.bend), [traversal](Clafer/syntax/Traversal.bend), [fold](Clafer/syntax/Fold.bend), [laws](Clafer/syntax/LAWS.bend) | Exact resolved fields, defaults, ordered occurrences and containment traversal with child-first folds |
| [Resolved input validity](../Clafer/BendInputValidity.lean) | [Conditions](Clafer/validity/WellFormed.bend), [rank evidence](Clafer/validity/Facts.bend), [accessibility](Clafer/validity/Access.bend), [induction](Clafer/validity/Induction.bend), [laws](Clafer/validity/LAWS.bend) | Exact full input contract, actual parent/super accessibility and type-valued induction |
| [Individual role graphs](../Clafer/BendShapeRoles.lean) | [Roles](Clafer/shape/Roles.bend), [inventory](Clafer/shape/Indexing.bend), [realization](Clafer/shape/Realization.bend), [inclusions](Clafer/shape/Inclusions.bend), [laws](Clafer/shape/LAWS.bend) | Exact optional roles, incidence and mode-preserving realizations, with certified shared-role inclusions |
| [Local Shape diagrams](../Clafer/BendShapeDiagrams.lean) | [Bindings](Clafer/shape_diagram/Bindings.bend), [declarations](Clafer/shape_diagram/Declarations.bend), [diagram](Clafer/shape_diagram/Basic.bend), [laws](Clafer/shape_diagram/LAWS.bend) | Complete local predicate bank, original metadata/defaults and identity realization |
| [MCS metamodel](../Clafer/BendMCSMetamodel.lean) | [Graph](Clafer/mcs_metamodel/Shape.bend), [declarations](Clafer/mcs_metamodel/Declarations.bend), [diagram](Clafer/mcs_metamodel/Basic.bend), [laws](Clafer/mcs_metamodel/LAWS.bend) | Figure 23 graph, complete declaration bank and corrected ownership bounds |
| [Resolved MCS families](../Clafer/BendMCSFamilies.lean) | [Family](Clafer/mcs_family/Family.bend), [validity](Clafer/mcs_family/WellFormed.bend), [roles](Clafer/mcs_family/Roles.bend), [cojoining](Clafer/mcs_family/Canonical.bend), [laws](Clafer/mcs_family/LAWS.bend) | Arbitrary owner carriers and ranks, exact occurrence roles and canonical cojoining |
| [MCS labels](../Clafer/BendMCSLabels.lean) | [Labels](Clafer/mcs_labels/Code.bend), [naming](Clafer/mcs_labels/Naming.bend), [laws](Clafer/mcs_labels/LAWS.bend) | Complete naming discipline with independent role, referent and name identities |
| [MCS formulas and validity](../Clafer/BendMCSFormulas.lean) | [Bank](Clafer/mcs_formulas/Bank.bend), [bags](Clafer/mcs_formulas/Bag.bend), [model](Clafer/mcs_formulas/Bundle.bend), [local image](Clafer/mcs_formulas/Local.bend), [laws](Clafer/mcs_formulas/LAWS.bend) | Full bindings, exact occurrence bags, separate totality/key and bundled structural validity |
| [MCS referent gluing](../Clafer/BendMCSGluing.lean) | [Used graph](Clafer/mcs_gluing/Code.bend), [identity](Clafer/mcs_gluing/Identity.bend), [declaration image](Clafer/mcs_gluing/Declarations.bend), [laws](Clafer/mcs_gluing/LAWS.bend) | Exact referent identification and complete declaration transport, including source-key-valid collisions |
| [MCS metadata/default descent](../Clafer/BendMCSDescent.lean) | [Compatibility](Clafer/mcs_descent/Metadata.bend), [defaults](Clafer/mcs_descent/Defaults.bend), [construction](Clafer/mcs_descent/Raw.bend), [laws](Clafer/mcs_descent/LAWS.bend) | Exact metadata preservation and FormalCD validity from explicit naming and complete source defaults; bag boundary and missing-default mutation |
| [MCS canonical origin annotations](../Clafer/BendMCSOrigins.lean) | [Registry](Clafer/mcs_origins/Registry.bend), [annotations](Clafer/mcs_origins/Annotations.bend), [naming](Clafer/mcs_origins/Naming.bend), [construction](Clafer/mcs_origins/Construct.bend), [laws](Clafer/mcs_origins/LAWS.bend) | Semantic Sing/primitive registry, cojoining owner inverse and derived gluing naming; compatibility and effective defaults stay explicit |
| [Generated local declarations](../Clafer/BendCompileLocal.lean) | [Identities](Clafer/compile_local/Id.bend), [bank](Clafer/compile_local/Bank.bend), [literal key](Clafer/compile_local/Key.bend), [inventory](Clafer/compile_local/Inventory.bend), [laws](Clafer/compile_local/LAWS.bend) | Exact six-form local declaration bank on canonical roles, constructive guard uniqueness, bidirectional local/inclusion inventory, and premise-free positive support and permutation-invariant literal keys |
| [Resolved constraint support](../Clafer/BendConstraintSupport.lean) | [Support](Clafer/constraint_support/Support.bend), [resolution](Clafer/constraint_support/Resolution.bend), [widening](Clafer/constraint_support/Widen.bend), [boundary](Clafer/constraint_support/Boundary.bend), [laws](Clafer/constraint_support/LAWS.bend) | Copyable finite occurrence graphs, declaration-checked map roles and integer origins, explicit inheritance/equal-ID widening and boundary occurrence mappings |
| [Typed resolved core constraints](../Clafer/BendConstraintTyping.lean) | [Scopes](Clafer/constraint_typing/Scope.bend), [expressions](Clafer/constraint_typing/Expr.bend), [paths](Clafer/constraint_typing/Path.bend), [constraints](Clafer/constraint_typing/Constraint.bend), [laws](Clafer/constraint_typing/LAWS.bend) | Copyable intrinsically typed expressions with empty collections, shadowed-name positional lexical bindings, map-path navigation, external domain chains and full-support DP-formula bindings |
| [Structural Compile family and labels](../Clafer/BendCompileStructure.lean) | [Lookup](Clafer/compile_structure/Lookup.bend), [input](Clafer/compile_structure/Input.bend), [family](Clafer/compile_structure/Family.bend), [labels](Clafer/compile_structure/Labels.bend), [laws](Clafer/compile_structure/LAWS.bend) | Terminating preorder lookup without recursive reference traversal, occurrence-indexed positive-support attachments, pure-`Data` resolved family and canonical roles/labels, group preservation, direct-child head maps and complete Table 8 naming |
| [Group compilation, gluing and semantics](../Clafer/BendCompileGroups.lean) | [Support](Clafer/compile_groups/Support.bend), [groups](Clafer/compile_groups/Groups.bend), [semantics](Clafer/compile_groups/Semantics.bend), [laws](Clafer/compile_groups/LAWS.bend) | Concrete-owner group arities and bindings, augmented Compile with forgetfulness, injective referent gluing with complete effective defaults, relational ambient-object union semantics and zero-arrow empty groups |
| [Selected inherited realization](../Clafer/BendInheritedRealization.lean) | [Core](Clafer/inherited_realization/Core.bend), [views](Clafer/inherited_realization/Views.bend), [local bank](Clafer/inherited_realization/Local.bend), [compatibility](Clafer/inherited_realization/Compatibility.bend), [laws](Clafer/inherited_realization/LAWS.bend) | Authored abstractness provenance, selected-fragment realization, contextual field views and restricted spans, grounded reachability, local-bank model equivalence beyond leaf supers and guarded-fragment compatibility |
| [Compiled inherited realization](../Clafer/BendCompileRealization.lean) | [Fan](Clafer/compile_realization/Fan.bend), [bank](Clafer/compile_realization/Bank.bend), [semantics](Clafer/compile_realization/Semantics.bend), [laws](Clafer/compile_realization/LAWS.bend) | Fan-in cover/disjointness formulas for explicit abstract families, realized-field group declarations, augmented bank with forgetfulness, injective referent gluing with complete effective defaults and whole-model correspondence |
| [Integer extraction and version navigation](../Clafer/BendConstraintInteger.lean) | [Binding](Clafer/constraint_integer/Binding.bend), [fragment](Clafer/constraint_integer/Fragment.bend), [navigation](Clafer/constraint_integer/Navigation.bend), [comparison](Clafer/constraint_integer/Compare.bend), [laws](Clafer/constraint_integer/LAWS.bend) | Support integer bindings with widening and singleton extraction, well-formed Appendix 6 navigation fragment with 1..1 defaults, derived operand/comparison definedness without Figure 21 VC guards and Q7 `display >= server` comparison |
| [Constraint environments and core denotation](../Clafer/BendConstraintDenotation.lean) | [Environment](Clafer/constraint_denotation/Environment.bend), [denotation](Clafer/constraint_denotation/Denotation.bend), [sugar](Clafer/constraint_denotation/Sugar.bend), [collections](Clafer/constraint_denotation/CollectionMeaning.bend), [empty](Clafer/constraint_denotation/Empty.bend), [definedness](Clafer/constraint_denotation/Defined.bend), [laws](Clafer/constraint_denotation/LAWS.bend) | Shared-object environments with lexical scope pushing, relational partial denotation over all Boolean, integer, unary-set and binary-relation constructors (with Q3 ordinary intersection, explicit span reduction and singleton extraction), derived sugar/collection/empty/definedness laws and Appendix 6 version denotation |
| [Constraint invariance and predicate meanings](../Clafer/BendConstraintPredicates.lean) | [Invariance](Clafer/constraint_predicates/Invariance.bend), [renaming](Clafer/constraint_predicates/Renaming.bend), [support](Clafer/constraint_predicates/Support.bend), [predicate](Clafer/constraint_predicates/Predicate.bend), [repeated](Clafer/constraint_predicates/Repeated.bend), [laws](Clafer/constraint_predicates/LAWS.bend) | Link-equivalence reduction, coherent repeated-map invariance, observable denotation/environment/support congruence, widening-path irrelevance, lexical alpha-renaming, explicit external-domain predicate closure and interpretation, and repeated-occurrence idempotence |
| [Compiled constraint meaning](../Clafer/BendCompileConstraintMeaning.lean) | [Admissible](Clafer/compile_constraint_meaning/Admissible.bend), [bridge](Clafer/compile_constraint_meaning/Bridge.bend), [source](Clafer/compile_constraint_meaning/Source.bend), [laws](Clafer/compile_constraint_meaning/LAWS.bend) | Actual support-binding admissibility and coherence, local-bank inclusion discharge with explicit primitive realization, formula and glued declaration-image satisfaction, compiled-bank equivalence and selected whole-model correspondence |
| [Finite structural checker and representation](../Clafer/BendVerificationFinite.lean) | [Candidate](Clafer/verification_finite/Candidate.bend), [count](Clafer/verification_finite/Count.bend), [checker](Clafer/verification_finite/Checker.bend), [correctness](Clafer/verification_finite/Correctness.bend), [representation](Clafer/verification_finite/Representation.bend), [laws](Clafer/verification_finite/LAWS.bend) | Finite shared-object candidates, exact fiber-counting bridge to cardinal bounds, terminating structural checker soundness/completeness, malformed-input rejection, failed-predicate diagnostics, guarded inherited-realization compatibility and finite-model representability |
| [Raw-table verification protocol and core admission](../Clafer/BendVerificationProtocol.lean) | [Protocol](Clafer/verification_protocol/Protocol.bend), [admission](Clafer/verification_protocol/Admission.bend), [laws](Clafer/verification_protocol/LAWS.bend), [proofs](Clafer/verification_protocol/PROOF.bend) | Raw finite-table protocol with deterministic error priority, lossless decoding and tuple-identity preservation, checked rank/unused core admission with certificate existence, public `verify`/`run` soundness and completeness, and overlap/malformed/core-rejection witnesses |
| [BendMultiplicity](../Clafer/Examples/BendMultiplicity.lean) | Root model/checker/laws/proofs | [Local multiplicity representation and checks](../docs/bend-multiplicity.md) |
| [BendInitializer](../Clafer/Examples/BendInitializer.lean) | [initializer](initializer/model.bend) | [Initializer representation and checks](../docs/bend-initializer.md) |

The original [graph presentation](DPGraph/Graph.bend) admits arbitrary native
`Type` carriers. Its maps contain affine functions; concrete observation code
reconstructs maps for repeated runtime use.
Bend's single universe and proof types are not a translation of Lean's independent
universe parameters and `Prop`. Whole-map units use the separately pinned,
proved eta kernel described in the [assurance notes](../docs/bend-multiplicity.md#toolchain-and-assurance).
The stock kernel rejects these proofs because it lacks function eta under
constructor fields; [#222](https://github.com/kbak/clafer-semantics/issues/222)
records the diagnosis and dependency change. No extensionality axiom is assumed.
Bend artifacts link to the same semantic requirements as Lean. The table and
issues record delivered clauses and remaining gaps; a trace link does not mean
that an entire requirement is delivered in each language. Bounded comparison
does not establish cross-language equivalence.

Native equality has a stronger limitation: the checked
[boundary example](kernel/extensionality/PROOF.bend) proves two functions equal
at every live input of an inhabited domain, but refutes their whole-function
equality and hence unrestricted function extensionality. Equality motives can
use dead inputs unavailable to the pointwise proof. Erased fields can also hold
dead `Empty` terms, so erasure does not supply Lean's proof-irrelevant certificates.
The [Lean comparison](../tests/bend_extensionality.lean) proves function equality
and certificate extensionality there.

The semantic presentation therefore uses pointwise equality of both vertex and
arrow actions, ignoring certificate differences. Its abstract `Data` carriers
represent copyable mathematical elements; they need not be finite, enumerable or
decidable. Function descriptions are reusable, but erased code supplies no
correctness evidence. Live realizers return actual images with equality and
incidence proofs. A declaration includes a valid full binding and membership
evidence; a morphism must preserve both. Signatures and graph objects also carry
live endpoint evidence.

Declarations and meanings carry live proofs that membership respects represented
equality. This makes mathematical set equality explicit, without adding inference
or isomorphism closure. Certified satisfaction requires valid binding and model
maps; the underlying description-level equations are also available separately.
The [Lean correspondence](../DPGraph/BendMorphism.lean) proves that every quiver
has the total-edge presentation, maps correspond bijectively, semantic equality
is ordinary mathematical map equality, and arbitrary declaration/meaning sets
are representable. This justifies the representation; it is not a verified
translation of Bend source into Lean. Native type theory and universe differences
remain, and full Clafer correspondence is still the roadmap's destination.

Whole-model restriction quantifies over every declared full binding. It constructs
the restricted map and its live satisfaction proof from the DP morphism's
preservation evidence and the target model. The native identity/composition and
congruence laws compare retained maps using semantic equality. The Lean
correspondence proves exact whole-model satisfaction, its invariance under
mathematical map equality, a bijection on models and agreement with the existing
restriction operation. It remains a mathematical model of the representation.
The interpreted witnesses use the existing finite collapse/swap graphs with a
pointwise “every arrow maps to True” meaning, plus an infinite carrier. This is an
illustrative interpretation, not the paper's concrete span semantics.
Split-morphism injectivity and surjectivity use the same equality and actual
restriction operation. Surjectivity returns a certified preimage. The explicit
true interpretation in its witnesses isolates the split laws; no such meaning
restriction is imposed on the abstract theorems. Exact declaration-image
reflection remains separate.

Spans retain their arbitrary head carrier separately from both endpoint maps.
Head isomorphisms return live images with inverse and endpoint equations; proofs
travel with each image so composition does not need to copy affine proof
functions. The Lean correspondence shows that this evidence describes exactly
ordinary head isomorphisms. Reduction preserves endpoint membership, while
inversion swaps legs and retains every link.

Indexed families use one total carrier of index identities with ownership and
evaluation maps. Every dependent family has this presentation via its dependent
sum; a source fiber retains its index and live ownership certificate. Equality
compares the index, so certificates add no identities and repeated values do not
collapse indices. Native conversions reuse that carrier, while the Lean
correspondence proves both ordinary dependent-sum/fiber roundtrips. Bend proves
both directions between global index isomorphisms and fiberwise bijections,
including preservation of the complete admitted actions.

Pullback heads use raw pairs with a separate admission predicate for membership
and matching endpoints. Semantic identity compares only the original indices.
This extends the fully admitted span presentation without making equality proofs
into extra links. Isomorphisms use witnessed bijective relations, with live
images in both directions, uniqueness and endpoint equations. Their mathematical
correspondence is exactly ordinary isomorphism on subtype heads; it requires no
choice function on inadmissible raw indices. Units, reassociation and family
composition retain each original index. Reduction uses a live endpoint realization
to produce the intermediate object and proves the adopted Q1 law in both directions.

Relation reduction retains a live original-link witness but compares only endpoint
pairs. The canonical backward action extracts that witness; joint injectivity is
exactly what makes extraction independent of its choice. Both actual index
roundtrips, the quotient/preimage actions and fiberwise equivalence are proved.
This canonical certificate corresponds mathematically to ordinary existence of a
span isomorphism, including its actions on every supplied witness. No opaque
membership proof is duplicated.

The composite-injectivity criteria use reusable support carriers with separate
identity keys. Equal keys must have equal endpoints; both endpoints and keys have
live realizations. Links are the represented keys, so repeated supports and
matching certificates add no identities or multiplicity. A composite retains the
pair of original keys. Bend proves both directions of the unique-intermediate
criterion for jointly injective inputs, and the two sufficient partial-relation
cases. The [correspondence](../DPGraph/BendSupport.lean) proves that every ordinary
span, arbitrary admitted subset and relation has this presentation, and that
composition agrees up to an endpoint-preserving isomorphism. It uses Lean's
existing classical choice for mathematical representatives; no new axiom is
introduced. This is a mathematical representation theorem, not a native converter
from arbitrary affine membership proofs or a verified translation between languages.

Unary map meanings use the same semantic link identities. Totality requires a
link at every source, single-valuedness at most one link per source, and
set-valuedness at most one link per endpoint pair. Their source-fiber laws ignore
support and ownership-certificate differences. In particular, two distinct links
to one target violate single-valuedness, even though the reduced relation has
only one target value. The correspondence identifies these meanings and fibers
with the existing ordinary span predicates for arbitrary carriers. A separate
two-support observation adapter has native soundness/completeness proofs; its
mutation compares target values instead of link keys. Its finite domain bounds
only the executable comparison, not the abstract predicates or fiber laws.

Isomorphisms between support presentations relate semantic link identities. A
fixed witnessed correspondence supplies live pairs of images and preimages,
preserves endpoints, and preserves and reflects key equality across any two
related pairs. Pairwise realization allows affine proof functions to supply the
two witnesses needed for injectivity arguments. Global coherence keeps these
queries tied to one semantic bijection. Neither a bijection of raw supports nor
an equivalence on unused ambient keys is required. The chosen relation witnesses
are copyable data: every ordinary isomorphism has an equality-graph presentation,
so this imposes no restriction on Clafer spans or their membership predicates.
The correspondence proves exactness on represented heads and actions; it does
not require the raw relation to contain every equivalent support pair.

Fixed semantic views retain a designated original link carrier and endpoints;
support witnesses realize those fixed identities. Their equality corresponds to
literal ordinary span and full-binding equality, including isolated vertices.
Every bounded ordinary binding has such a view. Constructing a view is separate
from normalizing an arbitrary raw descriptor or choosing a convenient isomorphic
replacement. Native relabeling regressions pin the reflexive head-identity path;
Lean proves the broader ordinary equality-versus-isomorphism distinction. No
native proof-irrelevance theorem for arbitrary type-equality paths is assumed.

Literal inclusion uses carriers embedded injectively into one ambient object
type. For each source it returns a live link and target fixing that object, with
pairwise uniqueness of the link key. This packages the existing inclusion meaning
so affine certificates can supply the witnesses together. The correspondence
identifies embedded carriers with their image subsets and covers arbitrary
subsets without decidable membership. A moving permutation fails ambient
identity even when its source map is bijective.

Guarded VC keeps the existing extensional interpretation. Its fixed-binding
extraction protocol retains one admitted packet, independent equality witnesses
about that same packet and binding, and live endpoint observations already
required by admission. Native constructors and eliminators connect this protocol
to raw VC, the guarded comparison and actual formula satisfaction. The
[mathematical correspondence](../FormalCD/BendVC.lean) proves that protocol
existence is exactly the existing satisfaction meaning for every admitted full
binding. This does not supply a native converter from an arbitrary single affine
satisfaction certificate. Literal inclusion and 1..1 version remain the only
navigation hypotheses; no server-totality or finite-domain condition is added.
The complete Figure 21b family constructs the actual whole model and retains
this protocol for its VC binding. Its native converse consumes that protocol;
mathematically, protocol existence is equivalent to ordinary whole-model
satisfaction, including the lower-version rejection and optional-server case.

Effective formula banks use explicit identities with a fixed full-formula decoder,
complete coverage and semantic uniqueness. Argument occurrences retain the original
arity-arrow indices and a target action certified against the binding. Every ordinary
effective bank admits this representation; support and bag separation are independent
conditions. Tagged carriers now represent every canonical node extent. Boolean
certificate uniqueness is proved constructively for metadata subsets and Unicode
admission; this adds no general proof-irrelevance axiom. Reserved strings use the
existing exact image presentation of all registry names, so duplicate names give
one object and unrealized identifiers remain included. Its mathematical existence
uses the existing ordinary image construction; no native generic quotient or choice
constructor is claimed. Canonical arrows now form an admitted full binding; each
original source object or argument occurrence remains a link identity. The
predefined-name action follows source naming and the registry image. The canonical
name context now satisfies all name obligations on the actual restricted binding.
Its commuting square preserves original links, and independent live resources
refer to the same fixed source metadata and image; their mathematical existence
is proved for every source CD.

Canonical arity descriptors index only the selected candidate's argument fiber.
Their output identities retain the formula object and original arity arrow;
coherence and both roundtrips preserve those identities without equating ownership
certificates. The mathematical correspondence proves that this relation is exactly
ordinary arrow identity at a fixed formula. This does not claim a native generic
proof-irrelevance theorem. Missing and malformed indices remain rejectable, and
candidate admission retains isolated vertices and the complete binding. The raw-packet
satisfaction constructor requires the fixed context to select this descriptor on
the actual packet; it derives the discipline from independent source observations.
The mathematical model constructs the canonical selector and proves per-binding
and coherent-family agreement with the existing interpretation. It does not supply
a native equality decision for arbitrary packets or a verified cross-language
compiler. Its whole-metamodel satisfaction theorem characterizes support and
separation under the same local selector-alignment premise. Exact raw reconstruction uses that same local
alignment, retains mode data explicitly, and holds even when support or separation
fails. Its decoder takes no original source diagram; equality compares all typed
effective declarations and metadata, ignoring proof certificates and malformed raw
predicate markings. See the existing [reconstruction contract](../docs/metamodel-realization.md#faithfulness-and-all-effective-declarations).

The closed interpretation uses fixed semantic views and canonical/missing proof
alternatives. Its native constructors build the full reference and model directly
from source observations and support/separation, without a supplied selector or
equality decision. Every admitted full query is compared to the exact designated
reference; duplicate support witnesses preserve a link, while distinct semantic
heads remain distinct. Builtin and name meanings retain their existing raw
payloads through the fixed support realization. Default native heads are the
original native support carriers. Correspondence with an ordinary source's
literal encoding instead retains that encoding's original heads and transports
the ambient source domain explicitly; an isomorphism alone is never used as
literal equality. Both choices are fixed before interpretation.

The canonical args span is total exactly when every effective formula has an
original arity-arrow occurrence. The literal `(args,pred)` key is equivalent to
source separation. Its native antecedent is an indexed conjunction, so an affine
callback is consumed in one selected branch; the mathematical correspondence
proves agreement with the ordinary conjunction. Argument bags retain original
formula/arrow identities and the fixed evaluator, whose agreement with decoded
bindings is the existing `Arguments.Exact` source contract. Equal bags do not
identify complete formulas: isolated vertex assignments remain significant.
Each source condition now follows directly from its corresponding concrete
satisfaction witness, including its retained packet and complete binding equality.

Canonical builtin declarations now have concrete and extended interpretation
witnesses on the actual restrictions. Independent admission and annotation
observations refer to the same fixed source descriptions; their mathematical
availability imposes no support, separation or descriptor-selection condition.
Literal inclusions retain ambient identity even when a target relabeling would
preserve all function-span properties.

Resolved syntax preserves ordered occurrences independently of identifier or name
equality. Its finite forest representation is equivalent to the original mutual
tree syntax; references and supers remain metadata. A child-first fold receives
one callable realization of its fixed algebra per actual containment node. Such
a supply exists for every ordinary algebra and finite tree, and the resulting
fold satisfies the original equations. This makes affine resource use explicit
without adding a semantic input restriction. Name equality remains equality of
Unicode text, independent of scalar-validity certificates.

Input validity retains every existing resolved-input condition. Finite rank
tables denote total natural-valued functions on declaration IDs, and concrete
order facts cover every actual parent/super edge. Every ordinary rank witness
supplies this representation. Accessibility follows the original decreasing
measures; induction consumes finite supplies of callable steps available for
every ordinary induction step, with arbitrary type-valued results.

Individual Shape role carriers use a unit value for a present slot and an empty
type for an absent slot. Their exact correspondence with the original guarded
roles preserves incidence without making admission certificates part of role
identity. Realizations and shared-role inclusions retain full graph maps into
arbitrary targets and use the target's existing metadata/default obligations.
The local diagram closes its indexed declarations under full formula equality;
index certificates do not identify formulas. Construction accepts every syntactic
interval, without assuming valid bounds or model existence.

MCS inclusion occurrences follow the selected super directly, keeping proof
certificates out of arrow identity. Families and rank functions have arbitrary
owner carriers. Executable endpoint evidence is derived from observations of the
same family and slot functions; the correspondence proves this evidence is
available for every ordinary assignment. Canonical cojoining needs no family
validity or finiteness premise.

MCS ordinary-name proofs use one guarded product of the four role cases per
owner, exactly equivalent to the original universal condition. This supplies
the head and target equations together without duplicating an affine callback.
Class and map referents remain independent of role identities and names.

MCS argument bags use a total relation with unique matches in both directions
and separate mapped-arrow preservation, exactly an occurrence bijection. This
lets full formula equality supply bag equivalence without duplicating an affine
proof callback. Formula observations and local-row observations are tied to
their fixed descriptions; their ordinary availability is proved separately.

Generated local declarations index the six applicable predicate forms over
arbitrary owner carriers without decidable equality, finiteness or family
validity premises. Constructive uniqueness of discrete Boolean and declaration-kind
guard paths keeps applicability certificates from duplicating formula identities,
and total projections from map-role occurrences recover the unique generating
identity under arbitrary argument-bag permutations.

Resolved constraint supports represent finite class-occurrence and map-reference
tables directly as copyable `Data`, preserving repeated resolved IDs, repeated
map references, isolated vertices and zero-arrow supports without deduplication.
Declaration-checked map endpoints, primitive-integer origin witnesses and
boundary occurrence mappings travel as copyable indexed tables, while explicit
widening paths translate to reflexive-transitive AST inheritance closure.

Typed resolved core constraints represent intrinsically typed expressions,
positional lexical variables with shadowed display names and fresh binder IDs,
multi-step map paths and external binder-domain chains directly as copyable
`Data`. Full-graph syntax-only DP-formula bindings retain the constraint's
entire support arity without silently dropping unused or duplicate occurrences.

Structural `Compile` scans finite preorder entries without following reference
cycles, certifies affine unique-ID, primitive-shape and reserved-name premises
into copyable Boolean equalities, and emits pure `Data` family, canonical-role
and label codes from one `Compile.Input`. Group metadata and direct-child head
maps (ending at each child's own head, including reference children) are
preserved directly, while occurrence-indexed attachments enforce `Compile`'s
positive-map-support boundary without restricting generic `Constraint.Input`.
Complete resolved constraint bindings map all five support map roles into the
canonical role graph while retaining isolated vertices and repeated class/map
occurrences; disjoint vocabulary extension over attached `ConstraintId`
occurrences combines embedded local shape/inclusion declarations and constraint
formulas into one certified `MCS.Model`.

Structural effective-core erasure strips declaration names, group metadata and
attached constraints into pure `Data` rows whose bounded step-count ancestry is
equivalent to reflexive-transitive AST inheritance closure. Whole-model
structural configurations embed set-valued extents, `contains` and `deref`
links into `semanticGraph U`, proving bidirectional equivalence between
relational satisfaction and typed global conditions paired with local MCS model
satisfaction (including constraint-free `Compile.compile` erasure
correspondence, aggregate abstract multiplicity bounds, root reachability,
ambient object renaming and `SpanModel` normalization from aligned span tables
with explicit `Copy` budgets for affine model and inverse-map premises).

Group compilation augments structural `Compile` with concrete-owner group
declarations (allowing zero-arrow empty inventories while keeping the original
MCS total-args bank unchanged and forgetting back to `Compile.compile`), glues
the complete declaration union injectively with complete effective defaults,
and bridges generated/glued group satisfaction to ambient child-object union
bounds over own and super-hierarchy heads. Explicit `BatchChildTyped` supplies
and satisfaction `Certificate` witnesses keep affine typedness and model
premises explicit without claiming cross-language equivalence or inherited
field realization.

Selected inherited realization retains authored `explicit_abstract` provenance
alongside the erased effective core (rather than reconstructing it from effective
abstractness), defines explicit-abstract coverage/disjointness and realized
ordinary-field groups, constructs contextual field views and link-preserving
restricted spans with grounded reachability, extends local-bank model
correspondence beyond the guarded leaf-super fragment to parentless basic supers
with bodies, and proves bidirectional compatibility with `Structural.Satisfies`
on guarded supported inputs. The Lean correspondence in
[BendInheritedRealization](../Clafer/BendInheritedRealization.lean) matches the
representation against `Clafer.Semantics.Realization` using explicit affine
rank/supply witnesses, without claiming cross-language equivalence or generated
compiled/glued realization declarations.

Compiled inherited realization extends the augmented group bank with built-in
fan-in cover and disjointness declarations for explicit abstract families
(including empty families) and group declarations for realized ordinary fields
omitted by effective abstractness, while forgetting back to the augmented
compile bank without claiming MCS total-args for the larger bank. Injective
referent gluing preserves the exact translated declaration image, naming,
metadata and complete effective defaults, and the constructed interpretation
establishes whole-model equivalence with `Realization.Satisfies` plus
parametric `AuthoredHolds` under explicit typedness, rootedness and
declaration-disjointness conditions. The Lean correspondence in
[BendCompileRealization](../Clafer/BendCompileRealization.lean) matches the
representation against `Clafer.Compile.Realization` using explicit affine
supply/certificate witnesses, keeping authored constraint body meaning
parametric and without claiming cross-language equivalence.

Constraint integer extraction and Appendix 6 version navigation combine an
explicit `IntegerRealization` with an ambient support graph binding, proving
inheritance widening preserves ambient membership and annotated primitive-integer
singletons extract uniquely without bounding integers to a finite range or
assuming Figure 21's VC extension. On the selected Appendix 6 fragment, both
version operands and the accepted Q7 `display >= server` comparison
(`not (less displayVersion serverVersion)`) are proved well-defined solely from
defaulted `1..1` version/server head multiplicities, functional dereferences and
actual inheritance inclusions, without inserting an absent-server guard or
assuming numeric satisfaction; partial comparison stays relational (with proved
result uniqueness) rather than asserting a decision procedure on arbitrary sets.
The Lean correspondence in [BendConstraintInteger](../Clafer/BendConstraintInteger.lean)
matches the representation against `Clafer.Constraints.Integer` and
`Clafer.Constraints.VersionNavigation`, covering the selected navigation
fragment rather than general constraint expression interpretation or
cross-language equivalence.

Constraint environments and core denotation interpret the typed resolved core
relationally over shared-object model environments with lexical scope pushing,
explicit span reduction, Q3 ordinary intersection, finite-cardinality boundaries,
empty-collection laws and Appendix 6 version denotation without assuming global
finiteness or decidable membership. Truth values use constructive `Maybe Bool`
so undefinedness remains distinct from falsehood without classical excluded
middle, while finite-subset filtering and cardinality rely on explicit local
`DecidableOn` witnesses rather than global carrier decidability. The Lean
correspondence in [BendConstraintDenotation](../Clafer/BendConstraintDenotation.lean)
matches the representation against `Clafer.Constraints.Denotation`,
`Clafer.Constraints.DenotationLaws`, `Clafer.Constraints.CollectionMeaning`,
`Clafer.Constraints.Empty` and `Clafer.Constraints.DenotationDefined`,
eliminating Bend's explicit affine `Copies` supply witnesses in Lean; neither
this mathematical correspondence nor the bounded Lean/Bend comparison and Q3
intersection mutation claims cross-language compiler equivalence.

Constraint invariance and predicate meanings establish link-equivalence
reduction, coherent repeated-map denotation, observable model/environment/support
congruence, widening-path irrelevance, display-name alpha-renaming, repeated
map-occurrence idempotence and derived source-constraint predicate interpretations
with explicit external-domain closure. Because Bend's native equality does not
provide Lean's function extensionality or proof irrelevance, congruence and
renaming state observable object/relation agreement explicitly and package
predicate admissibility with fixed primitive realizations and explicit affine
supplies, while keeping arbitrary carriers and undefinedness distinct from
falsehood. The Lean correspondence in
[BendConstraintPredicates](../Clafer/BendConstraintPredicates.lean) matches the
representation against `Clafer.Constraints.DenotationInvariance`,
`Clafer.Constraints.DenotationRenaming`, `Clafer.Constraints.DenotationSupport`,
`Clafer.Constraints.RepeatedDenotation` and `Clafer.Constraints.Predicate`;
neither this mathematical correspondence nor the bounded Lean/Bend comparison
and external-domain mutation claims cross-language compiler equivalence or
whole-compilation constraint-meaning preservation.

Compiled constraint meaning connects generated `Compile` support bindings,
referent gluing and selected inherited realization to derived source-constraint
predicate meanings. Repeated class and map occurrences resolve to identical
allocated roles with preserved original links and full-binding equality (keeping
isolated vertices and duplicate occurrences observable rather than reducing
bindings to argument bags). Generated local declarations discharge inclusion
admissibility while primitive-integer domain realization, external binder
domains, typing, rootedness and declaration disjointness remain explicit,
yielding bidirectional equivalence for compiled constraint formulas, glued
declaration-image members, authored constraint satisfaction and selected whole
models. Because Bend's native equality lacks Lean's function extensionality and
proof irrelevance, admissibility and whole-model correspondence package explicit
affine supplies and observable coherence without restricting carriers or
conflating undefinedness with falsehood. The Lean correspondence in
[BendCompileConstraintMeaning](../Clafer/BendCompileConstraintMeaning.lean)
matches the representation against `Clafer.Compile.ConstraintMeaning`; neither
this mathematical correspondence nor the bounded Lean/Bend comparison and
missing-item constraint mutation claims cross-language compiler equivalence or
reflection along arbitrary DP morphisms.

Finite structural verification keeps finite shared-object carriers local to the
checker boundary while connecting them to the general structural semantics and
[structural checker contract](../docs/structural-checker.md). Candidates retain
`Fin size` objects with Boolean membership, containment and dereference tables
preserving occurrence identity (never collapsing duplicate reference heads or
targets) alongside empty classes and failing configurations. Finite fiber counts
bridge bidirectionally to the embedding-based cardinal bounds (`InRange`),
yielding soundness and completeness of the terminating checker, malformed-input
rejection, exact failed-predicate diagnostics, guarded inherited-realization
compatibility and finite-model representability up to object bijection with
explicit affine supplies. The Lean correspondence in
[BendVerificationFinite](../Clafer/BendVerificationFinite.lean) matches the
representation against `Clafer.Verification.Finite`,
`Clafer.Verification.Representation` and
`Clafer.Semantics.RealizationCompatibility`; neither this mathematical
correspondence nor the bounded Lean/Bend comparison and duplicate-collapse
checker mutation claims cross-language compiler equivalence, candidate
generation, raw-protocol JSON import or per-instance proof certificates from
ordinary native runs.

Raw-table verification protocol and checked core admission connect arbitrary
finite object-label and declaration-ID tables with rank and unused-abstract
core certificates to the finite structural checker and
[structural checker contract](../docs/structural-checker.md). Deterministic error
priority rejects duplicate objects, missing roots, duplicate memberships or
links, unknown classes, dangling objects and ill-typed endpoints before issuing
`satisfies` or `violates`, while lossless decoding preserves accepted object
bijections, membership rows and tuple identities and checked certificates
establish well-formedness, supported-fragment admission and certificate
existence without reconstructing source syntax or issuing verdicts on
unsupported cores. The Lean correspondence in
[BendVerificationProtocol](../Clafer/BendVerificationProtocol.lean) matches the
representation against `Clafer.Verification.Protocol`,
`Clafer.Verification.ProtocolProofs` and `Clafer.Verification.Admission`;
neither this mathematical correspondence nor the bounded Lean/Bend comparison
and duplicate-link acceptance mutation claims cross-language compiler
equivalence, raw JSON/compiler import or per-instance proof certificates from
ordinary native runs.

After the normal Lean build, run `python3 bend/check.py` from the repository root.
The [setup instructions](../CONTRIBUTING.md#bend-validation) and existing
[toolchain assurance notes](../docs/bend-multiplicity.md#toolchain-and-assurance)
apply to every slice. The runner preserves `LAWS.bend`, rechecks with BendTT,
compares Lean observations, challenges isolated mutations and rechecks originals.
Tools and evidence stay outside source; `--cache`/`--out` or
`CLAFER_BEND_CACHE`/`CLAFER_BEND_EVIDENCE` select their locations.
