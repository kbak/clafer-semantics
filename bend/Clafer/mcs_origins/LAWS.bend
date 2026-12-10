import Base
import ./Registry.bend as ImplRegistry
import ./HeadInverse.bend as ImplHeadInverse
import ./Annotations.bend as ImplAnnotations
import ./Rules.bend as ImplRules
import ./Clauses.bend as ImplClauses
import ./Inclusion.bend as ImplInclusion
import ./Naming.bend as ImplNaming
import ./Construct.bend as ImplConstruct
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./RichFixture.bend as Rich
import ./SpellingFixture.bend as Spelling
import ./ThreeOwnerFixture.bend as ThreeOwner
import ../syntax/Data.bend as Syntax
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Cojoining.bend as Cojoining
import ../mcs_family/WellFormed.bend as WF
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Naming.bend as MCSNaming
import ../mcs_labels/NameFixture.bend as RichLabels
import ../mcs_labels/SourceFixture.bend as RichSource
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_formulas/FamilyValidFixture.bend as FamilyValid
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_gluing/LabelFixture.bend as ThreeLabels
import ../mcs_gluing/SourceFixture.bend as ThreeSource
import ../mcs_descent/Metadata.bend as MetadataDescent
import ../mcs_descent/Naming.bend as NamingDescent
import ../mcs_descent/Defaults.bend as Defaults
import ../mcs_descent/RichBankFixture.bend as RichBank
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Code.bend as Vocabulary
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image

# Canonical origin annotations and derived source naming.
# [proof->req~clafer-gluing-formalcd~1]
law registry_origin_roundtrip:
  for +value: Syntax.Origin
  ({ImplRegistry.origin(ImplRegistry.annotation(value)) == value : Syntax.Origin})

# [proof->req~clafer-gluing-formalcd~1]
law registry_annotation_roundtrip:
  for +value: Metadata.Annotation<ImplRegistry.Id>
  ({ImplRegistry.annotation(ImplRegistry.origin(value)) == value : Metadata.Annotation<ImplRegistry.Id>})

# [proof->req~clafer-gluing-formalcd~1]
law registry_injective:
  for +first: Syntax.Origin
  for +second: Syntax.Origin
  for equal: {ImplRegistry.annotation(first) == ImplRegistry.annotation(second) : Metadata.Annotation<ImplRegistry.Id>}
  ({first == second : Syntax.Origin})

# [proof->req~clafer-gluing-formalcd~1]
law registry_live:
  (Metadata.RegistryLive(ImplRegistry.Id,ImplRegistry.registry()))

# [proof->req~clafer-gluing-formalcd~1]
law headinverse_right:
  for -C: Data
  for -V: Data
  for +heads: Fn.Code<C,V>
  for given: @+v: V -> ImplHeadInverse.Choice(C,V,heads,v)
  (Fn.Same(V,V,Fn.compose(V,C,V,ImplHeadInverse.inverse(C,V,heads,given),heads),Fn.identity(V)))

# [proof->req~clafer-gluing-formalcd~1]
law headinverse_live:
  for -C: Data
  for -V: Data
  for +heads: Fn.Code<C,V>
  for given: @+v: V -> ImplHeadInverse.Choice(C,V,heads,v)
  (Fn.Realizes(V,C,ImplHeadInverse.inverse(C,V,heads,given)))

# [proof->req~clafer-gluing-formalcd~1]
law headinverse_independent:
  for -C: Data
  for -V: Data
  for +heads: Fn.Code<C,V>
  for injective: ImplHeadInverse.Injective(C,V,heads)
  for first: @+v: V -> ImplHeadInverse.Choice(C,V,heads,v)
  for second: @+v: V -> ImplHeadInverse.Choice(C,V,heads,v)
  (Fn.Same(V,C,ImplHeadInverse.inverse(C,V,heads,first),ImplHeadInverse.inverse(C,V,heads,second)))

# [proof->req~clafer-gluing-formalcd~1]
law headinverse_left:
  for -C: Data
  for -V: Data
  for +heads: Fn.Code<C,V>
  for injective: ImplHeadInverse.Injective(C,V,heads)
  for given: @+v: V -> ImplHeadInverse.Choice(C,V,heads,v)
  for heads_live: Fn.Realizes(C,V,heads)
  (Fn.Same(C,C,Fn.compose(C,V,C,heads,ImplHeadInverse.inverse(C,V,heads,given)),Fn.identity(C)))

# [proof->req~clafer-gluing-formalcd~1]
law annotations_canonical:
  for -C: Data
  for -V: Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for selected: @+v: V -> ImplHeadInverse.Choice(C,V,Roles.heads(C,V,family,roles),v)
  (Fn.Code<V,Metadata.Annotation<ImplRegistry.Id>>)

# [proof->req~clafer-gluing-formalcd~1]
law annotations_observe:
  for -C: Data
  for -V: Data
  for +heads: Fn.Code<C,V>
  for selected: @+v: V -> ImplHeadInverse.Choice(C,V,heads,v)
  for +v: V
  (ImplAnnotations.At(C,V,heads,ImplHeadInverse.inverse(C,V,heads,selected),v))

# [proof->req~clafer-gluing-formalcd~1]
law annotations_head:
  for -C: Data
  for -V: Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for injective: Cojoining.HeadInjective(C,V,family,roles)
  for selected: @+v: V -> ImplHeadInverse.Choice(C,V,Roles.heads(C,V,family,roles),v)
  for live: Fn.Realizes(C,V,Roles.heads(C,V,family,roles))
  (Fn.Same(C,Metadata.Annotation<ImplRegistry.Id>,Fn.compose(C,V,Metadata.Annotation<ImplRegistry.Id>,Roles.heads(C,V,family,roles),ImplAnnotations.canonical(C,V,family,roles,selected)),
      Fn.compose(C,Syntax.Origin,Metadata.Annotation<ImplRegistry.Id>,ImplAnnotations.origins(C,family),Fn.Code{ImplRegistry.annotation})))

# [proof->req~clafer-gluing-formalcd~1]
law annotations_independent:
  for -C: Data
  for -V: Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for injective: Cojoining.HeadInjective(C,V,family,roles)
  for first: @+v: V -> ImplHeadInverse.Choice(C,V,Roles.heads(C,V,family,roles),v)
  for second: @+v: V -> ImplHeadInverse.Choice(C,V,Roles.heads(C,V,family,roles),v)
  (Fn.Same(V,Metadata.Annotation<ImplRegistry.Id>,ImplAnnotations.canonical(C,V,family,roles,first),ImplAnnotations.canonical(C,V,family,roles,second)))

# [proof->req~clafer-gluing-formalcd~1]
law annotations_origins_live:
  for -C: Data
  for +family: Family.Code<C>
  for live: Family.Live(C,family)
  (Fn.Realizes(C,Syntax.Origin,ImplAnnotations.origins(C,family)))

# [proof->req~clafer-gluing-formalcd~1]
law rules_names:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for naming: MCSNaming.Naming<C,V,CR,MR,family,roles,labels>
  ((ImplRules.Canonical(C,V,CR,MR,family,roles,labels) & ImplRules.Inclusion(C,V,CR,MR,family,labels)))

# [proof->req~clafer-gluing-formalcd~1]
law rules_unique:
  for -C: Data
  for +family: Family.Code<C>
  for first: WF.WellFormed<C,family>
  for second: WF.WellFormed<C,family>
  (ImplRules.Unique(C,family))

# [proof->req~clafer-gluing-formalcd~1]
law clauses_predefined:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +owners: Fn.Code<V,C>
  for +v: V
  for +i: ImplRegistry.Id
  for observed: ImplAnnotations.At(C,V,Roles.heads(C,V,family,roles),owners,v)
  for origins: Fn.Realizes(C,Syntax.Origin,ImplAnnotations.origins(C,family))
  for rule: ImplRules.Canonical(C,V,CR,MR,family,roles,labels)
  for given: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,ImplRegistry.Id,MetadataDescent.code(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplAnnotations.code(C,V,family,owners)),v,i)
  (Metadata.CanonicalAt(V,Occurrence.MapId<C,family>,ImplRegistry.Id,ImplRegistry.registry(),MetadataDescent.code(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplAnnotations.code(C,V,family,owners)),v,i))

# [proof->req~clafer-gluing-formalcd~1]
law clauses_user:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +owners: Fn.Code<V,C>
  for +v: V
  for +i: ImplRegistry.Id
  for observed: ImplAnnotations.At(C,V,Roles.heads(C,V,family,roles),owners,v)
  for origins: Fn.Realizes(C,Syntax.Origin,ImplAnnotations.origins(C,family))
  for naming: MCSNaming.Naming<C,V,CR,MR,family,roles,labels>
  for given: Metadata.UserAt(V,Occurrence.MapId<C,family>,ImplRegistry.Id,MetadataDescent.code(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplAnnotations.code(C,V,family,owners)),v)
  for same: Metadata.UnreservedAt(V,Occurrence.MapId<C,family>,ImplRegistry.Id,ImplRegistry.registry(),MetadataDescent.code(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplAnnotations.code(C,V,family,owners)),v,i)
  (Empty)

# [proof->req~clafer-gluing-formalcd~1]
law clauses_unique:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +owners: Fn.Code<V,C>
  for +v: V
  for +w: V
  for +i: ImplRegistry.Id
  for first: ImplAnnotations.At(C,V,Roles.heads(C,V,family,roles),owners,v)
  for second: ImplAnnotations.At(C,V,Roles.heads(C,V,family,roles),owners,w)
  for first_origins: Fn.Realizes(C,Syntax.Origin,ImplAnnotations.origins(C,family))
  for second_origins: Fn.Realizes(C,Syntax.Origin,ImplAnnotations.origins(C,family))
  for rule: ImplRules.Unique(C,family)
  for a: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,ImplRegistry.Id,MetadataDescent.code(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplAnnotations.code(C,V,family,owners)),v,i)
  for b: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,ImplRegistry.Id,MetadataDescent.code(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplAnnotations.code(C,V,family,owners)),w,i)
  (Image.Same(V,CR,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),v,w))

# [proof->req~clafer-gluing-formalcd~1]
law inclusion_named:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: Family.Code<C>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +owners: Fn.Code<V,C>
  for +edge: Occurrence.MapId<C,family>
  for rule: ImplRules.Inclusion(C,V,CR,MR,family,labels)
  for live: Family.Live(C,family)
  for given: Metadata.ModeAt(V,Occurrence.MapId<C,family>,ImplRegistry.Id,MetadataDescent.code(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplAnnotations.code(C,V,family,owners)),edge,Metadata.Inclusion{})
  (Metadata.InclusionNameAt(V,Occurrence.MapId<C,family>,ImplRegistry.Id,MetadataDescent.code(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplAnnotations.code(C,V,family,owners)),edge))

# [proof->req~clafer-gluing-formalcd~1]
law naming_derive:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +owners: Fn.Code<V,C>
  for inputs: ImplNaming.Inputs<C,V,CR,MR,family,roles,labels,owners>
  for valid: WF.WellFormed<C,family>
  for naming: MCSNaming.Naming<C,V,CR,MR,family,roles,labels>
  (NamingDescent.Source(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplAnnotations.code(C,V,family,owners),ImplRegistry.registry()))

# [proof->req~clafer-gluing-formalcd~1]
law construct_owners:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>
  for valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>
  (Fn.Code<V,C>)

# [proof->req~clafer-gluing-formalcd~1]
law construct_annotations:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>
  for valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>
  (Fn.Code<V,Metadata.Annotation<ImplRegistry.Id>>)

# [proof->req~clafer-gluing-formalcd~1]
law construct_owner_at:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>
  for valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>
  for +v: V
  (ImplAnnotations.At(C,V,Roles.heads(C,V,family,roles),ImplConstruct.owners(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid),v))

# [proof->req~clafer-gluing-formalcd~1]
law construct_annotations_head:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>
  for valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>
  for live: Fn.Realizes(C,V,Roles.heads(C,V,family,roles))
  (Fn.Same(C,Metadata.Annotation<ImplRegistry.Id>,Fn.compose(C,V,Metadata.Annotation<ImplRegistry.Id>,Roles.heads(C,V,family,roles),ImplConstruct.annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)),
      Fn.compose(C,Syntax.Origin,Metadata.Annotation<ImplRegistry.Id>,ImplAnnotations.origins(C,family),Fn.Code{ImplRegistry.annotation})))

# [proof->req~clafer-gluing-formalcd~1]
law construct_naming_of_valid:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>
  for valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>
  for inputs: ImplNaming.Inputs<C,V,CR,MR,family,roles,labels,ImplConstruct.owners(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)>
  (NamingDescent.Source(C,V,CR,MR,ImplRegistry.Id,family,labels,ImplConstruct.annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid),ImplRegistry.registry()))

# [proof->req~clafer-gluing-formalcd~1]
law construct_of_valid:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +image: Gluing.Code<C,V,CR,MR,UV,UE,family>
  for +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>
  for +vocabulary: Vocabulary.Code<S,A,R,include>
  for valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>
  for naming_observations: ImplNaming.Inputs<C,V,CR,MR,family,roles,labels,ImplConstruct.owners(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)>
  for supported: Vocabulary.Valid<S,A,R,arity,include,vocabulary>
  for target_live: Graph.ShapeValid(UV,UE,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image))
  for compatible: MetadataDescent.Compatible<C,V,CR,MR,ImplRegistry.Id,family,roles,labels,ImplConstruct.annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)>
  for naming_inputs: NamingDescent.Inputs(C,V,CR,MR,UV,UE,family,labels,image)
  for default_inputs: Defaults.Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,ImplRegistry.Id,family,roles,labels,ImplConstruct.annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid),image,bank,vocabulary)
  for source_defaults: Defaults.Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,ImplRegistry.Id,family,roles,labels,ImplConstruct.annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid),image,bank,vocabulary)
  for signature: Diagram.Signature<S,A,R,arity>
  for graph_inputs: Gluing.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,image)
  for admitted: Bank.Admission(C,V,Occurrence.MapId<C,family>,F,S,A,R,arity,Roles.graph(C,V,family,roles),bank)
  (Supported.CD<S,A,R,arity,include,UV,UE,ImplRegistry.Id,ImplRegistry.registry(),vocabulary>)

# [proof->req~clafer-gluing-formalcd~1]
law construct_annotations_independent:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +family: Family.Code<C>
  for +roles: Roles.Code<C,V,family>
  for +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>
  for +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>
  for first: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>
  for second: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>
  (Fn.Same(V,Metadata.Annotation<ImplRegistry.Id>,ImplConstruct.annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,first),ImplConstruct.annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,second)))

# Concrete fixtures, reserved-spelling neutrality and candidate mutation law.
# [proof->req~clafer-gluing-examples~1]
law candidate_annotations:
  (Fn.Same(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Candidate.code(),Rich.annotations()))

# [proof->req~clafer-gluing-examples~1]
law candidate_live_at:
  for +keep: Bool
  (Fn.Realizes(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Candidate.code_at(keep)))

# [proof->req~clafer-gluing-examples~1]
law spellingfixture_ignores_name:
  for +name: Name.Name
  (Fn.Same(Unit,Metadata.Annotation<ImplRegistry.Id>,Spelling.code(name),Fn.Code{x => Metadata.NoPredefined{}}))

# [proof->req~clafer-gluing-examples~1]
law richfixture_valid:
  (Bundle.ValidParts<RichSource.Owner,RichSource.Owner,RichSource.Maps(),RichSource.ClassRef,RichSource.MapRef,Builtin.Symbol,Arity.vertices,Arity.edges,RichSource.family(),RichSource.roles(),RichLabels.code(),RichBank.code()>)

# [proof->req~clafer-gluing-examples~1]
law richfixture_owner_at:
  for +v: RichSource.Owner
  (ImplAnnotations.At(RichSource.Owner,RichSource.Owner,Roles.heads(RichSource.Owner,RichSource.Owner,RichSource.family(),RichSource.roles()),Rich.owners(),v))

# [proof->req~clafer-gluing-examples~1]
law richfixture_live:
  (Fn.Realizes(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Rich.annotations()))

# [proof->req~clafer-gluing-examples~1]
law richfixture_head_action:
  (Fn.Same(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,
      Fn.compose(RichSource.Owner,RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Roles.heads(RichSource.Owner,RichSource.Owner,RichSource.family(),RichSource.roles()),Rich.annotations()),
      Fn.compose(RichSource.Owner,Syntax.Origin,Metadata.Annotation<ImplRegistry.Id>,ImplAnnotations.origins(RichSource.Owner,RichSource.family()),Fn.Code{ImplRegistry.annotation})))

# [proof->req~clafer-gluing-examples~1]
law richfixture_naming:
  (NamingDescent.Source(RichSource.Owner,RichSource.Owner,RichSource.ClassRef,RichSource.MapRef,ImplRegistry.Id,RichSource.family(),RichLabels.code(),Rich.annotations(),ImplRegistry.registry()))

# [proof->req~clafer-gluing-examples~1]
law richfixture_root_annotation:
  (Fn.At(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Rich.annotations(),RichSource.Root{},Metadata.Predefined{ImplRegistry.Sing{}}))

# [proof->req~clafer-gluing-examples~1]
law richfixture_primitive_annotation:
  for +domain: Syntax.PrimitiveDomain
  (Fn.At(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Rich.annotations(),FamilyValid.primitive_owner(domain),Metadata.Predefined{ImplRegistry.Primitive{domain}}))

# [proof->req~clafer-gluing-examples~1]
law threeownerfixture_naming:
  (NamingDescent.Source(ThreeSource.Owner,ThreeSource.Owner,Bool,ThreeLabels.MapRef,ImplRegistry.Id,ThreeSource.family(),ThreeLabels.labels(),ThreeOwner.annotations(),ImplRegistry.registry()))

# [proof->req~clafer-gluing-examples~1]
law threeownerfixture_annotation_exact:
  for +v: ThreeSource.Owner
  (Fn.At(ThreeSource.Owner,Metadata.Annotation<ImplRegistry.Id>,ThreeOwner.annotations(),v,ThreeOwner.annotation(v)))

# [proof->req~clafer-gluing-examples~1]
law threeownerfixture_compatible:
  (MetadataDescent.Compatible<ThreeSource.Owner,ThreeSource.Owner,Bool,ThreeLabels.MapRef,ImplRegistry.Id,ThreeSource.family(),ThreeSource.roles(),ThreeLabels.labels(),ThreeOwner.annotations()>)

# [proof->req~clafer-gluing-examples~1]
law threeownerfixture_defaults:
  (ThreeOwner.SourceDefaults())

# [proof->req~clafer-gluing-examples~1]
law threeownerfixture_diagram:
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,ThreeLabels.MapRef,ImplRegistry.Id,ImplRegistry.registry(),Builtins.code()>)

# [proof->req~clafer-gluing-examples~1]
law fixture_original_exact:
  (Fn.Same(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Candidate.code_at(True{}),Rich.annotations()))

# [proof->req~clafer-gluing-examples~1]
law fixture_changed_user:
  (Fn.At(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Candidate.code_at(False{}),RichSource.BasicOwner{},Metadata.Predefined{ImplRegistry.Sing{}}))

# [proof->req~clafer-gluing-examples~1]
law fixture_canonical_user:
  (Fn.At(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Rich.annotations(),RichSource.BasicOwner{},Metadata.NoPredefined{}))

# [proof->req~clafer-gluing-examples~1]
law fixture_changed_origin_rejected:
  for same: Fn.Same(RichSource.Owner,Metadata.Annotation<ImplRegistry.Id>,Candidate.code_at(False{}),Rich.annotations())
  (Empty)

# [proof->req~clafer-gluing-examples~1]
law fixture_changed_naming_rejected:
  for naming: NamingDescent.Source(RichSource.Owner,RichSource.Owner,RichSource.ClassRef,RichSource.MapRef,ImplRegistry.Id,RichSource.family(),RichLabels.code(),Candidate.code_at(False{}),ImplRegistry.registry())
  (Empty)

# [proof->req~clafer-gluing-examples~1]
law observations:
  ({Comparison.main() == [1n,1n,1n,2n,3n,4n,0n,0n,0n,0n,0n,0n] : List<&2,Nat>})
