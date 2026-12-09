import Base
import ./Metadata.bend as ImplMetadata
import ../mcs_family/Family.bend as MetadataFamily
import ../mcs_family/Occurrence.bend as MetadataOccurrence
import ../mcs_family/Roles.bend as MetadataRoles
import ../mcs_labels/Code.bend as MetadataLabels
import ../mcs_gluing/Code.bend as MetadataGluing
import ../../DPGraph/semantic/Function.bend as MetadataFn
import ../../FormalCD/structure/Metadata.bend as MetadataMetadata
import ../../FormalCD/descent/Metadata.bend as MetadataDescend
import ../../FormalCD/descent/Value.bend as MetadataValue
import ./Naming.bend as ImplNaming
import ../../DPGraph/semantic/Graph.bend as DefaultImageGraph
import ../../DPGraph/semantic/Diagram.bend as DefaultImageDiagram
import ../mcs_formulas/Code.bend as DefaultImageBank
import ../mcs_gluing/Translate.bend as DefaultImageTranslate
import ../../FormalCD/descent/Defaults.bend as DefaultImageGeneric
import ../../DPGraph/referent/Image.bend as DefaultImageImage
import ../../DPGraph/referent/Graph.bend as DefaultImageReferent
import ../../DPGraph/signature/Arity.bend as DefaultImageArity
import ../../DPGraph/signature/Vocabulary.bend as DefaultImageBuiltin
import ../../FormalCD/vocabulary/Code.bend as DefaultImageVocabulary
import ../../FormalCD/structure/Arrow.bend as DefaultImageArrow
import ../../FormalCD/structure/Raw.bend as DefaultImageRaw
import ../../FormalCD/descent/Representative.bend as DefaultImageRepresentative
import ./Defaults.bend as ImplDefaults
import ../mcs_gluing/Declarations.bend as DefaultsDeclarations
import ./Raw.bend as ImplRaw
import ../../FormalCD/structure/Supported.bend as RawSupported
import ../mcs_formulas/Bank.bend as RawBank
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/descent/Naming.bend as Naming
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_formulas/WellFormed.bend as WF
import ../mcs_gluing/FamilyNamingFixture.bend as FamilyNaming
import ../mcs_gluing/ImageFixture.bend as Images
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_gluing/SourceFixture.bend as Source2
import ../mcs_labels/Fixture.bend as RolesFixture
import ../mcs_labels/NameFixture.bend as Names
import ../mcs_labels/SourceFixture.bend as Source
import ../shape/Slots.bend as Slots
import ./BankFixture.bend as BankFixture
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./ConflictFixture.bend as ConflictFixture
import ./Fixture.bend as Fixture
import ./MetadataFixture.bend as MetadataFixture
import ./NegativeFixture.bend as NegativeFixture
import ./PositiveFixture.bend as PositiveFixture
import ./RichBankFixture.bend as RichBankFixture
import ./SetObserverFixture.bend as SetObserverFixture
import ./UnaryBankFixture.bend as UnaryBankFixture


# Exact MCS metadata and existing effective-default descent.
# [proof->req~clafer-gluing-identity~1]
law metadata_incidence:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +roles: MetadataRoles.Code<C,V,family>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for valid: ImplMetadata.Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>
  (MetadataGluing.Incidence(C,V,CR,MR,family,roles,labels))

# [proof->req~clafer-gluing-identity~1]
law metadata_compatible:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +roles: MetadataRoles.Code<C,V,family>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for valid: ImplMetadata.Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>
  (MetadataDescend.Compatible<V,MetadataOccurrence.MapId<C,family>,CR,MR,Id,MetadataLabels.class_referents(V,MetadataOccurrence.MapId<C,family>,CR,MR,labels),MetadataLabels.map_referents(V,MetadataOccurrence.MapId<C,family>,CR,MR,labels),ImplMetadata.code(C,V,CR,MR,Id,family,labels,annotations)>)

# [proof->req~clafer-gluing-formalcd~1]
law metadata_labeling:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +roles: MetadataRoles.Code<C,V,family>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for +image: MetadataGluing.Code<C,V,CR,MR,UV,UE,family>
  for inputs: ImplMetadata.Inputs(C,V,CR,MR,UV,UE,family,labels,image)
  for valid: ImplMetadata.Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>
  (ImplMetadata.Preserved(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image))

# [proof->req~clafer-gluing-formalcd~1]
law metadata_kind_label:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for +image: MetadataGluing.Code<C,V,CR,MR,UV,UE,family>
  for +registry: MetadataMetadata.Registry<Id>
  for -v: V
  for same: MetadataValue.LabelAt(V,CR,UV,MetadataMetadata.Annotation<Id>,MetadataMetadata.Annotation<Id>,MetadataGluing.classes(C,V,CR,MR,UV,UE,family,image),MetadataMetadata.annotations(V,MetadataOccurrence.MapId<C,family>,Id,ImplMetadata.code(C,V,CR,MR,Id,family,labels,annotations)),MetadataFn.identity(MetadataMetadata.Annotation<Id>),v)
  (MetadataValue.LabelAt(V,CR,UV,MetadataMetadata.Annotation<Id>,MetadataMetadata.Annotation<MetadataMetadata.PredefinedKind>,MetadataGluing.classes(C,V,CR,MR,UV,UE,family,image),MetadataMetadata.annotations(V,MetadataOccurrence.MapId<C,family>,Id,ImplMetadata.code(C,V,CR,MR,Id,family,labels,annotations)),ImplMetadata.kinds(Id,registry),v))

# [proof->req~clafer-gluing-formalcd~1]
law naming_descend:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for +registry: MetadataMetadata.Registry<Id>
  for +image: MetadataGluing.Code<C,V,CR,MR,UV,UE,family>
  for inputs: ImplNaming.Inputs(C,V,CR,MR,UV,UE,family,labels,image)
  for naming: ImplNaming.Source(C,V,CR,MR,Id,family,labels,annotations,registry)
  (MetadataMetadata.Naming<UV,UE,Id,registry,ImplMetadata.descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image)>)

# [proof->req~clafer-gluing-formalcd~1]
law defaultimage_image_member:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -C: Data
  for -I: Data
  for +bank: DefaultImageBank.Code<C,V,E,I,S,A,R>
  for +map: DefaultImageGraph.Code<V,E,W,F>
  for -p: S
  for +b: DefaultImageGraph.Code<A(p),R(p),V,E>
  for +c: DefaultImageGraph.Code<A(p),R(p),W,F>
  for member: DefaultImageBank.Member(C,V,E,I,S,A,R,bank,p,b)
  for same: DefaultImageGraph.Same(A(p),R(p),W,F,DefaultImageGraph.compose(A(p),R(p),V,E,W,F,b,map),c)
  (DefaultImageBank.Member(C,W,F,I,S,A,R,DefaultImageTranslate.code(C,V,E,I,S,A,R,W,F,bank,map),p,c))

# [proof->req~clafer-gluing-formalcd~1]
law defaultimage_transfer:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -C: Data
  for -I: Data
  for +bank: DefaultImageBank.Code<C,V,E,I,S,A,R>
  for -p: S
  for +project: DefaultImageGraph.Code<A(p),R(p),DefaultImageArity.Unary,Unit>
  for +source: DefaultImageGraph.Shape<V,E>
  for +target: DefaultImageGraph.Shape<W,F>
  for +map: DefaultImageGraph.Code<V,E,W,F>
  for +edge: E
  for -h: F
  for image_eq: MetadataFn.At(E,F,DefaultImageGraph.edge_code(V,E,W,F,map),edge,h)
  for member: DefaultImageBank.Member(C,V,E,I,S,A,R,bank,p,DefaultImageGraph.compose(A(p),R(p),DefaultImageArity.Unary,Unit,V,E,project,DefaultImageArrow.binding(V,E,source,edge)))
  for project_live: DefaultImageGraph.Realizes(A(p),R(p),DefaultImageArity.Unary,Unit,project)
  for map_live: DefaultImageGraph.Valid(V,E,W,F,source,target,map)
  (DefaultImageBank.Member(C,W,F,I,S,A,R,DefaultImageTranslate.code(C,V,E,I,S,A,R,W,F,bank,map),p,
      DefaultImageGraph.compose(A(p),R(p),DefaultImageArity.Unary,Unit,W,F,project,DefaultImageArrow.binding(W,F,target,h))))

# [proof->req~clafer-gluing-formalcd~1]
law defaultimage_inclusion_at:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> DefaultImageGraph.Shape<A(p),R(p)>
  for -include: DefaultImageBuiltin.Symbol -> S
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -W: Data
  for -F: Data
  for -C: Data
  for -I: Data
  for -Id: Data
  for +vocabulary: DefaultImageVocabulary.Code<S,A,R,include>
  for +source: DefaultImageGraph.Shape<V,E>
  for +metadata: MetadataMetadata.Code<V,E,Id>
  for +vertices: DefaultImageImage.Code<V,CV,W>
  for +edges: DefaultImageImage.Code<E,CE,F>
  for +bank: DefaultImageBank.Code<C,V,E,I,S,A,R>
  for +h: F
  for selected: DefaultImageRepresentative.At<E,CE,F,edges,h>
  for source_rule: @+e: E -> MetadataMetadata.ModeAt(V,E,Id,metadata,e,MetadataMetadata.Inclusion{}) ->
                DefaultImageDiagram.Declared(S,A,R,arity,V,E,source,DefaultImageBank.Member(C,V,E,I,S,A,R,bank),include(DefaultImageBuiltin.Inclusion{}),DefaultImageArrow.inclusion(S,A,R,include,V,E,vocabulary,source,e))
  for project_at: DefaultImageVocabulary.At<S,A,R,arity,include,vocabulary,DefaultImageBuiltin.Inclusion{}>
  for target_at: DefaultImageVocabulary.At<S,A,R,arity,include,vocabulary,DefaultImageBuiltin.Inclusion{}>
  for target_live: DefaultImageGraph.ShapeValid(W,F,DefaultImageReferent.shape(V,E,CV,CE,W,F,source,vertices,edges))
  for map_live: DefaultImageGraph.Valid(V,E,W,F,source,DefaultImageReferent.shape(V,E,CV,CE,W,F,source,vertices,edges),DefaultImageReferent.label(V,E,CV,CE,W,F,vertices,edges))
  for given: MetadataMetadata.ModeAt(W,F,Id,MetadataDescend.descend(V,E,CV,CE,W,F,Id,vertices,edges,metadata),h,MetadataMetadata.Inclusion{})
  (DefaultImageDiagram.Declared(S,A,R,arity,W,F,DefaultImageReferent.shape(V,E,CV,CE,W,F,source,vertices,edges),
      DefaultImageBank.Member(C,W,F,I,S,A,R,DefaultImageTranslate.code(C,V,E,I,S,A,R,W,F,bank,DefaultImageReferent.label(V,E,CV,CE,W,F,vertices,edges))),
      include(DefaultImageBuiltin.Inclusion{}),DefaultImageArrow.inclusion(S,A,R,include,W,F,vocabulary,DefaultImageReferent.shape(V,E,CV,CE,W,F,source,vertices,edges),h)))

# [proof->req~clafer-gluing-formalcd~1]
law defaultimage_ordinary_at:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> DefaultImageGraph.Shape<A(p),R(p)>
  for -include: DefaultImageBuiltin.Symbol -> S
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -W: Data
  for -F: Data
  for -C: Data
  for -I: Data
  for -Id: Data
  for +vocabulary: DefaultImageVocabulary.Code<S,A,R,include>
  for +source: DefaultImageGraph.Shape<V,E>
  for +metadata: MetadataMetadata.Code<V,E,Id>
  for +vertices: DefaultImageImage.Code<V,CV,W>
  for +edges: DefaultImageImage.Code<E,CE,F>
  for +bank: DefaultImageBank.Code<C,V,E,I,S,A,R>
  for +h: F
  for selected: DefaultImageRepresentative.At<E,CE,F,edges,h>
  for source_rule: @+e: E -> MetadataMetadata.ModeAt(V,E,Id,metadata,e,MetadataMetadata.Ordinary{}) ->
                DefaultImageDiagram.Declared(S,A,R,arity,V,E,source,DefaultImageBank.Member(C,V,E,I,S,A,R,bank),include(DefaultImageBuiltin.SetValued{}),DefaultImageArrow.set_valued(S,A,R,include,V,E,vocabulary,source,e))
  for project_at: DefaultImageVocabulary.At<S,A,R,arity,include,vocabulary,DefaultImageBuiltin.SetValued{}>
  for target_at: DefaultImageVocabulary.At<S,A,R,arity,include,vocabulary,DefaultImageBuiltin.SetValued{}>
  for target_live: DefaultImageGraph.ShapeValid(W,F,DefaultImageReferent.shape(V,E,CV,CE,W,F,source,vertices,edges))
  for map_live: DefaultImageGraph.Valid(V,E,W,F,source,DefaultImageReferent.shape(V,E,CV,CE,W,F,source,vertices,edges),DefaultImageReferent.label(V,E,CV,CE,W,F,vertices,edges))
  for given: MetadataMetadata.ModeAt(W,F,Id,MetadataDescend.descend(V,E,CV,CE,W,F,Id,vertices,edges,metadata),h,MetadataMetadata.Ordinary{})
  (DefaultImageDiagram.Declared(S,A,R,arity,W,F,DefaultImageReferent.shape(V,E,CV,CE,W,F,source,vertices,edges),
      DefaultImageBank.Member(C,W,F,I,S,A,R,DefaultImageTranslate.code(C,V,E,I,S,A,R,W,F,bank,DefaultImageReferent.label(V,E,CV,CE,W,F,vertices,edges))),
      include(DefaultImageBuiltin.SetValued{}),DefaultImageArrow.set_valued(S,A,R,include,W,F,vocabulary,DefaultImageReferent.shape(V,E,CV,CE,W,F,source,vertices,edges),h)))

# [proof->req~clafer-gluing-formalcd~1]
law defaultimage_descend:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> DefaultImageGraph.Shape<A(p),R(p)>
  for -include: DefaultImageBuiltin.Symbol -> S
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -W: Data
  for -F: Data
  for -C: Data
  for -I: Data
  for -Id: Data
  for +vocabulary: DefaultImageVocabulary.Code<S,A,R,include>
  for +source: DefaultImageGraph.Shape<V,E>
  for +metadata: MetadataMetadata.Code<V,E,Id>
  for +fe: MetadataFn.Code<E,CE>
  for +vertices: DefaultImageImage.Code<V,CV,W>
  for +edges: DefaultImageImage.Code<E,CE,F>
  for +bank: DefaultImageBank.Code<C,V,E,I,S,A,R>
  for inputs: DefaultImageGeneric.Inputs<S,A,R,arity,include,V,E,CV,CE,W,F,vocabulary,source,fe,vertices,edges>
  for defaults: DefaultImageRaw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,source,DefaultImageBank.Member(C,V,E,I,S,A,R,bank),metadata>
  (DefaultImageRaw.Defaults<S,A,R,arity,include,W,F,Id,vocabulary,DefaultImageReferent.shape(V,E,CV,CE,W,F,source,vertices,edges),
      DefaultImageBank.Member(C,W,F,I,S,A,R,DefaultImageTranslate.code(C,V,E,I,S,A,R,W,F,bank,DefaultImageReferent.label(V,E,CV,CE,W,F,vertices,edges))),
      MetadataDescend.descend(V,E,CV,CE,W,F,Id,vertices,edges,metadata)>)

# [proof->req~clafer-gluing-formalcd~1]
law defaults_descend:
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
  for -arity: @p: S -> DefaultImageGraph.Shape<A(p),R(p)>
  for -include: DefaultImageBuiltin.Symbol -> S
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +roles: MetadataRoles.Code<C,V,family>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for +image: MetadataGluing.Code<C,V,CR,MR,UV,UE,family>
  for +bank: DefaultImageBank.Code<C,V,MetadataOccurrence.MapId<C,family>,F,S,A,R>
  for +vocabulary: DefaultImageVocabulary.Code<S,A,R,include>
  for inputs: ImplDefaults.Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)
  for defaults: ImplDefaults.Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)
  (DefaultImageRaw.Defaults<S,A,R,arity,include,UV,UE,Id,vocabulary,MetadataGluing.graph(C,V,CR,MR,UV,UE,family,roles,image),DefaultImageBank.Member(C,UV,UE,F,S,A,R,DefaultsDeclarations.bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,image,bank)),ImplMetadata.descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image)>)

# [proof->req~clafer-gluing-formalcd~1]
law raw_raw:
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
  for -arity: @p: S -> DefaultImageGraph.Shape<A(p),R(p)>
  for -include: DefaultImageBuiltin.Symbol -> S
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +roles: MetadataRoles.Code<C,V,family>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for +image: MetadataGluing.Code<C,V,CR,MR,UV,UE,family>
  for +bank: DefaultImageBank.Code<C,V,MetadataOccurrence.MapId<C,family>,F,S,A,R>
  for +vocabulary: DefaultImageVocabulary.Code<S,A,R,include>
  for target_live: DefaultImageGraph.ShapeValid(UV,UE,MetadataGluing.graph(C,V,CR,MR,UV,UE,family,roles,image))
  (DefaultImageRaw.Raw<S,A,R,UV,UE,Id>)

# [proof->req~clafer-gluing-formalcd~1]
law raw_well_formed:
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
  for -arity: @p: S -> DefaultImageGraph.Shape<A(p),R(p)>
  for -include: DefaultImageBuiltin.Symbol -> S
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +roles: MetadataRoles.Code<C,V,family>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for +image: MetadataGluing.Code<C,V,CR,MR,UV,UE,family>
  for +bank: DefaultImageBank.Code<C,V,MetadataOccurrence.MapId<C,family>,F,S,A,R>
  for +vocabulary: DefaultImageVocabulary.Code<S,A,R,include>
  for +registry: MetadataMetadata.Registry<Id>
  for supported: DefaultImageVocabulary.Valid<S,A,R,arity,include,vocabulary>
  for target_live: DefaultImageGraph.ShapeValid(UV,UE,MetadataGluing.graph(C,V,CR,MR,UV,UE,family,roles,image))
  for compatible: ImplMetadata.Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>
  for naming_inputs: ImplNaming.Inputs(C,V,CR,MR,UV,UE,family,labels,image)
  for source_naming: ImplNaming.Source(C,V,CR,MR,Id,family,labels,annotations,registry)
  for default_inputs: ImplDefaults.Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)
  for source_defaults: ImplDefaults.Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)
  (RawSupported.CD<S,A,R,arity,include,UV,UE,Id,registry,vocabulary>)

# [proof->req~clafer-gluing-formalcd~1]
law raw_complete:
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
  for -arity: @p: S -> DefaultImageGraph.Shape<A(p),R(p)>
  for -include: DefaultImageBuiltin.Symbol -> S
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +roles: MetadataRoles.Code<C,V,family>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for +image: MetadataGluing.Code<C,V,CR,MR,UV,UE,family>
  for +bank: DefaultImageBank.Code<C,V,MetadataOccurrence.MapId<C,family>,F,S,A,R>
  for +vocabulary: DefaultImageVocabulary.Code<S,A,R,include>
  for +registry: MetadataMetadata.Registry<Id>
  for supported: DefaultImageVocabulary.Valid<S,A,R,arity,include,vocabulary>
  for target_live: DefaultImageGraph.ShapeValid(UV,UE,MetadataGluing.graph(C,V,CR,MR,UV,UE,family,roles,image))
  for compatible: ImplMetadata.Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>
  for naming_inputs: ImplNaming.Inputs(C,V,CR,MR,UV,UE,family,labels,image)
  for source_naming: ImplNaming.Source(C,V,CR,MR,Id,family,labels,annotations,registry)
  for default_inputs: ImplDefaults.Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)
  for source_defaults: ImplDefaults.Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)
  for signature: DefaultImageDiagram.Signature<S,A,R,arity>
  for graph_inputs: MetadataGluing.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,image)
  for admitted: RawBank.Admission(C,V,MetadataOccurrence.MapId<C,family>,F,S,A,R,arity,MetadataRoles.graph(C,V,family,roles),bank)
  ((RawSupported.CD<S,A,R,arity,include,UV,UE,Id,registry,vocabulary> & RawBank.Admission(C,UV,UE,F,S,A,R,arity,MetadataGluing.graph(C,V,CR,MR,UV,UE,family,roles,image),DefaultsDeclarations.bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,image,bank))))

# [proof->req~clafer-gluing-formalcd~1]
law raw_build:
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
  for -arity: @p: S -> DefaultImageGraph.Shape<A(p),R(p)>
  for -include: DefaultImageBuiltin.Symbol -> S
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +roles: MetadataRoles.Code<C,V,family>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for +image: MetadataGluing.Code<C,V,CR,MR,UV,UE,family>
  for +bank: DefaultImageBank.Code<C,V,MetadataOccurrence.MapId<C,family>,F,S,A,R>
  for +vocabulary: DefaultImageVocabulary.Code<S,A,R,include>
  for +registry: MetadataMetadata.Registry<Id>
  for supported: DefaultImageVocabulary.Valid<S,A,R,arity,include,vocabulary>
  for target_live: DefaultImageGraph.ShapeValid(UV,UE,MetadataGluing.graph(C,V,CR,MR,UV,UE,family,roles,image))
  for compatible: ImplMetadata.Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>
  for naming_inputs: ImplNaming.Inputs(C,V,CR,MR,UV,UE,family,labels,image)
  for source_naming: ImplNaming.Source(C,V,CR,MR,Id,family,labels,annotations,registry)
  for default_inputs: ImplDefaults.Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)
  for source_defaults: ImplDefaults.Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)
  for signature: DefaultImageDiagram.Signature<S,A,R,arity>
  for graph_inputs: MetadataGluing.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,image)
  for admitted: RawBank.Admission(C,V,MetadataOccurrence.MapId<C,family>,F,S,A,R,arity,MetadataRoles.graph(C,V,family,roles),bank)
  (RawSupported.CD<S,A,R,arity,include,UV,UE,Id,registry,vocabulary>)

# [proof->req~clafer-gluing-formalcd~1]
law raw_raw_metadata:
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
  for -arity: @p: S -> DefaultImageGraph.Shape<A(p),R(p)>
  for -include: DefaultImageBuiltin.Symbol -> S
  for -Id: Data
  for +family: MetadataFamily.Code<C>
  for +roles: MetadataRoles.Code<C,V,family>
  for +labels: MetadataLabels.Code<V,MetadataOccurrence.MapId<C,family>,CR,MR>
  for +annotations: MetadataFn.Code<V,MetadataMetadata.Annotation<Id>>
  for +image: MetadataGluing.Code<C,V,CR,MR,UV,UE,family>
  for +bank: DefaultImageBank.Code<C,V,MetadataOccurrence.MapId<C,family>,F,S,A,R>
  for +vocabulary: DefaultImageVocabulary.Code<S,A,R,include>
  for target_live: DefaultImageGraph.ShapeValid(UV,UE,MetadataGluing.graph(C,V,CR,MR,UV,UE,family,roles,image))
  ({ImplRaw.metadata(S,A,R,UV,UE,Id,ImplRaw.raw(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,target_live)) == ImplMetadata.descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image) : MetadataMetadata.Code<UV,UE,Id>})



law candidate_defaults:
  (DefaultImageRaw.WellFormed(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,Builtins.include,Bool,Labels.MapRef,Unit,MetadataFixture.registry(),Builtins.code(),Candidate.raw()))

law richbankfixture_admission:
  (RawBank.Admission(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,RichBankFixture.graph(),RichBankFixture.code()))

law richbankfixture_valid:
  (WF.WellFormed<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,RichBankFixture.code()>)

law richbankfixture_source_defaults:
  (RichBankFixture.SourceDefaults())

law richbankfixture_inclusion_present:
  (DefaultImageBank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,RichBankFixture.code(),DefaultImageBuiltin.Inclusion{},DefaultImageArrow.inclusion(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),RichBankFixture.graph(),RolesFixture.head_inclusion())))

law richbankfixture_bag_symbol:
  ({Formula.symbol(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Source.Owner,Source.Maps(),RichBankFixture.formula(RichBankFixture.bag_target())) == DefaultImageBuiltin.Total{} : DefaultImageBuiltin.Symbol})

law richbankfixture_bag_set_rejected:
  for member: DefaultImageBank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,RichBankFixture.code(),DefaultImageBuiltin.SetValued{},DefaultImageArrow.set_valued(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),RichBankFixture.graph(),RichBankFixture.bag_target()))
  (Empty)

law unarybankfixture_valid:
  for -V: Data
  for -E: Data
  for +shape: DefaultImageGraph.Shape<V,E>
  for +tag: UnaryBankFixture.Tag
  for +edge: E
  for live: DefaultImageGraph.ShapeValid(V,E,shape)
  (Formula.Valid(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,V,E,shape,UnaryBankFixture.formula(V,E,shape,tag,edge)))

law unarybankfixture_key:
  for -V: Data
  for -E: Data
  for +shape: DefaultImageGraph.Shape<V,E>
  for +a: UnaryBankFixture.Tag
  for +b: UnaryBankFixture.Tag
  for +i: E
  for +j: E
  for bag: Arguments.SameBag(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,V,E,UnaryBankFixture.formula(V,E,shape,a,i),UnaryBankFixture.formula(V,E,shape,b,j))
  ({i == j : E})

law metadatafixture_ordinary:
  for +e: Source2.Maps()
  ({MetadataFixture.mode(e) == MetadataMetadata.Ordinary{} : MetadataMetadata.Mode})

law metadatafixture_compatible:
  (ImplMetadata.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Unit,Source2.family(),Source2.roles(),Labels.labels(),MetadataFixture.annotations()>)

law metadatafixture_source_naming:
  (Naming.SourceNaming<Source2.Owner,Source2.Maps(),Bool,Unit,MetadataFn.Code{Labels.class_ref},MetadataFixture.registry(),MetadataFixture.code()>)

law metadatafixture_preserved:
  (ImplMetadata.Preserved(Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Unit,Source2.family(),Labels.labels(),MetadataFixture.annotations(),Images.code()))

law bankfixture_admission:
  for +complete: Bool
  (RawBank.Admission(Source2.Owner,Source2.Owner,Source2.Maps(),Source2.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,Source2.graph(),BankFixture.code(complete)))

law bankfixture_key:
  for +complete: Bool
  for +i: Source2.Maps()
  for +j: Source2.Maps()
  for same: {Formula.symbol(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Source2.Owner,Source2.Maps(),BankFixture.formula(complete,i)) == Formula.symbol(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Source2.Owner,Source2.Maps(),BankFixture.formula(complete,j)) : DefaultImageBuiltin.Symbol}
  for bag: Arguments.SameBag(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Source2.Owner,Source2.Maps(),BankFixture.formula(complete,i),BankFixture.formula(complete,j))
  ({i == j : Source2.Maps()})

law bankfixture_valid:
  for +complete: Bool
  (WF.WellFormed<Source2.Owner,Source2.Owner,Source2.Maps(),Source2.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,BankFixture.code(complete)>)

law bankfixture_translated_admission:
  for +complete: Bool
  (RawBank.Admission(Source2.Owner,Bool,Labels.MapRef,Source2.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,Images.graph(),BankFixture.translated(complete)))

law bankfixture_translated_member:
  for +complete: Bool
  for +e: Source2.Maps()
  (DefaultImageBank.Member(Source2.Owner,Bool,Labels.MapRef,Source2.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,BankFixture.translated(complete), Formula.symbol(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Bool,Labels.MapRef,BankFixture.actual_formula(complete,e)),Formula.binding(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Bool,Labels.MapRef,BankFixture.actual_formula(complete,e))))

law bankfixture_hom:
  for +complete: Bool
  (DefaultImageDiagram.Hom<DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,Source2.Owner,Source2.Maps(),Bool,Labels.MapRef,Source2.graph(),Images.graph(),DefaultImageBank.Member(Source2.Owner,Source2.Owner,Source2.Maps(),Source2.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,BankFixture.code(complete)),DefaultImageBank.Member(Source2.Owner,Bool,Labels.MapRef,Source2.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,BankFixture.translated(complete))>)

law positivefixture_ordinary_declared:
  for +e: Source2.Maps()
  (DefaultImageDiagram.Declared(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,Source2.Owner,Source2.Maps(),Source2.graph(),DefaultImageBank.Member(Source2.Owner,Source2.Owner,Source2.Maps(),Source2.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,BankFixture.code(True{})),DefaultImageBuiltin.SetValued{},DefaultImageArrow.set_valued(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Builtins.include,Source2.Owner,Source2.Maps(),Builtins.code(),Source2.graph(),e)))

law positivefixture_source_defaults:
  (PositiveFixture.SourceDefaults(True{}))

law positivefixture_target_defaults:
  (PositiveFixture.TargetDefaults(True{}))

law positivefixture_model:
  for +complete: Bool
  (Bundle.Model<Source2.Owner,Source2.Owner,Source2.Maps(),Bool,Labels.MapRef,DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape>)

law positivefixture_diagram:
  (RawSupported.CD<DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,Builtins.include,Bool,Labels.MapRef,Unit,MetadataFixture.registry(),Builtins.code()>)

law positivefixture_raw_valid:
  (DefaultImageRaw.WellFormed(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,Builtins.include,Bool,Labels.MapRef,Unit,MetadataFixture.registry(),Builtins.code(),PositiveFixture.raw(True{})))

law setobserverfixture_respects:
  for -V: Data
  for -E: Data
  for -test: E -> Bool
  for +f: Formula.Code<DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,V,E>
  for +g: Formula.Code<DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,V,E>
  for same: Formula.Same(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,V,E,f,g)
  (MetadataFn.Same(Unit,Bool,SetObserverFixture.observe(V,E,test,f),SetObserverFixture.observe(V,E,test,g)))

law setobserverfixture_refute:
  for -V: Data
  for -E: Data
  for -test: E -> Bool
  for +f: Formula.Code<DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,V,E>
  for +g: Formula.Code<DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,V,E>
  for zero: SetObserverFixture.Value(SetObserverFixture.observe(V,E,test,f),False{})
  for one: SetObserverFixture.Value(SetObserverFixture.observe(V,E,test,g),True{})
  for same: Formula.Same(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,V,E,f,g)
  (Empty)

law negativefixture_missing_member:
  for member: DefaultImageBank.Member(Source2.Owner,Bool,Labels.MapRef,Source2.Maps(),DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,BankFixture.translated(False{}),DefaultImageBuiltin.SetValued{},DefaultImageArrow.set_valued(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Builtins.include,Bool,Labels.MapRef,Builtins.code(),Images.graph(),Labels.RightParent{}))
  (Empty)

law negativefixture_defaults_rejected:
  for defaults: PositiveFixture.TargetDefaults(False{})
  (Empty)

law negativefixture_raw_rejected:
  for valid: DefaultImageRaw.WellFormed(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,DefaultImageArity.shape,Builtins.include,Bool,Labels.MapRef,Unit,MetadataFixture.registry(),Builtins.code(),PositiveFixture.raw(False{}))
  (Empty)

law negativefixture_source_rejected:
  for source: PositiveFixture.SourceDefaults(False{})
  (Empty)

law conflictfixture_class_name_rejected:
  for valid: ImplMetadata.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Unit,Source2.family(),Source2.roles(),ConflictFixture.class_labels(),ConflictFixture.no_annotations()>
  (Empty)

law conflictfixture_map_name_rejected:
  for valid: ImplMetadata.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Unit,Source2.family(),Source2.roles(),ConflictFixture.map_labels(),ConflictFixture.no_annotations()>
  (Empty)

law conflictfixture_optional_annotation_rejected:
  for valid: ImplMetadata.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Unit,Source2.family(),Source2.roles(),Labels.labels(),MetadataFn.Code{ConflictFixture.optional_annotation}>
  (Empty)

law conflictfixture_registry_kinds_distinct:
  for same: {ConflictFixture.registry_kind(False{}) == ConflictFixture.registry_kind(True{}) : MetadataMetadata.PredefinedKind}
  (Empty)

law conflictfixture_predefined_identity_rejected:
  for valid: ImplMetadata.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Bool,Source2.family(),Source2.roles(),Labels.labels(),MetadataFn.Code{ConflictFixture.distinct_annotation}>
  (Empty)

law conflictfixture_mode_incidence:
  (MetadataGluing.Incidence(Source.Owner,Source.Owner,Unit,Unit,Source.family(),Source.roles(),ConflictFixture.mode_labels()))

law conflictfixture_mode_rejected:
  for valid: ImplMetadata.Compatible<Source.Owner,Source.Owner,Unit,Unit,Unit,Source.family(),Source.roles(),ConflictFixture.mode_labels(),ConflictFixture.mode_annotations()>
  (Empty)

law fixture_original_covered:
  for +e: Source2.Maps()
  ({Source2.actual(Source2.tag(e)) == e : Source2.Maps()})

law fixture_used_covered:
  for +e: Labels.MapRef
  (Either<&2,&2,{e == Labels.MergedHead{} : Labels.MapRef},Either<&2,&2,{e == Labels.LeftParent{} : Labels.MapRef},{e == Labels.RightParent{} : Labels.MapRef}>>)

law fixture_original_count:
  ({List.length(&2,Source2.Maps(),Fixture.originals()) == 4n : Nat})

law fixture_used_count:
  ({List.length(&2,Labels.MapRef,Fixture.used()) == 3n : Nat})

law fixture_metadata_exact:
  ({Fixture.metadata() == ImplMetadata.descend(Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Unit,Source2.family(),Labels.labels(),MetadataFixture.annotations(),Images.code()) : MetadataMetadata.Code<Bool,Labels.MapRef,Unit>})

law fixture_root_annotation:
  (MetadataFn.At(Bool,MetadataMetadata.Annotation<Unit>,MetadataMetadata.annotations(Bool,Labels.MapRef,Unit,Fixture.metadata()),False{},MetadataMetadata.Predefined{Unit{}}))

law fixture_user_annotation:
  (MetadataFn.At(Bool,MetadataMetadata.Annotation<Unit>,MetadataMetadata.annotations(Bool,Labels.MapRef,Unit,Fixture.metadata()),True{},MetadataMetadata.NoPredefined{}))

law fixture_root_kind:
  (MetadataFn.At(MetadataMetadata.Annotation<Unit>,MetadataMetadata.Annotation<MetadataMetadata.PredefinedKind>,ImplMetadata.kinds(Unit,MetadataFixture.registry()),MetadataMetadata.Predefined{Unit{}},MetadataMetadata.Predefined{MetadataMetadata.Singleton{}}))

law fixture_metadata_unchanged:
  for +complete: Bool
  ({ImplRaw.metadata(DefaultImageBuiltin.Symbol,DefaultImageArity.vertices,DefaultImageArity.edges,Bool,Labels.MapRef,Unit,PositiveFixture.raw(complete)) == Fixture.metadata() : MetadataMetadata.Code<Bool,Labels.MapRef,Unit>})

law observations:
  ({Comparison.main() == [1n,1n,4n,3n,0n,0n,0n,0n,0n,0n,1n,1n,2n,1n] : List<&2,Nat>})
