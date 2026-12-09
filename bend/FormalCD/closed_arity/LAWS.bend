import Base
import ./Projection.bend as ImplProjection
import ../../DPGraph/semantic/Graph.bend as ProjectionGraph
import ../../DPGraph/ambient/Vertex.bend as ProjectionVertex
import ../../DPGraph/ambient/Arrow.bend as ProjectionRawArrow
import ../../DPGraph/ambient/Binding.bend as ProjectionRawBinding
import ../../DPGraph/semantic_views/Arrow.bend as ProjectionArrow
import ../../DPGraph/semantic_views/Binding.bend as ProjectionBinding
import ./Lifted.bend as ImplLifted
import ../../DPGraph/semantic/Diagram.bend as LiftedDiagram
import ./Builtin.bend as ImplBuiltin
import ../../DPGraph/signature/Vocabulary.bend as BuiltinVocabulary
import ../../DPGraph/signature/Arity.bend as BuiltinArity
import ../../DPGraph/interpretation/Concrete.bend as BuiltinConcrete
import ./Name.bend as ImplName
import ../disciplines/NameContext.bend as NameContext
import ../disciplines/NameMeaning.bend as NameNames
import ../structure/Metadata.bend as NameMetadata
import ../metamodel/Shape.bend as NameShape
import ./Meaning.bend as ImplMeaning
import ./Context.bend as MeaningContext
import ../disciplines/ArityPacket.bend as MeaningPacket
import ../disciplines/FiberDescriptor.bend as MeaningDescriptor
import ../disciplines/FiberArity.bend as MeaningArity
import ../disciplines/ArityContext.bend as MissingContext
import ./Interpretation.bend as ImplInterpretation
import ../metamodel/Vocabulary.bend as InterpretationVocabulary
import ../vocabulary/Extension.bend as InterpretationExtension
import ./Default.bend as ImplDefault
import ../reification/Tags.bend as DefaultTags
import ../reification/Extents.bend as DefaultExtents
import ../structure/Name.bend as DefaultName
import ../vocabulary/Formula.bend as DefaultFormula
import ../../DPGraph/referent/Image.bend as DefaultImage
import ../encoding/Admission.bend as DefaultAdmission
import ../encoding/Construct.bend as DefaultEncoding
import ../reification/Reserved.bend as DefaultReserved
import ../canonical_arities/Construct.bend as ConstructArities
import ./Model.bend as ConstructClosed
import ./Reference.bend as ConstructReference
import ../metamodel/Declarations.bend as DeclarationsDeclarations
import ../canonical_model/Source.bend as DeclarationsSource
import ./Whole.bend as ImplWhole
import ../canonical_restrictions/LiteralKey.bend as WholeKey
import ../realization/Conditions.bend as WholeConditions
import ../../DPGraph/restriction/Model.bend as WholeModel
import ./ClosedDefault.bend as ImplClosedDefault
import ./Missing.bend as ImplMissing
import ./Construct.bend as ImplConstruct
import ./Declarations.bend as ImplDeclarations
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic_views/Equality.bend as Equality
import ../../DPGraph/semantic_views/Original.bend as Original2
import ../../DPGraph/semantic_views/Realization.bend as Realization
import ../../DPGraph/semantic_views/Span.bend as Span
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Fixture.bend as Support2
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Fiber.bend as Fiber
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Structural.bend as Structural
import ../canonical_model/Fixture.bend as Previous
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_names/Context.bend as NameContext2
import ../canonical_reflection/KeyFixture.bend as Original
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_restrictions/Support.bend as Support
import ../encoding/Arguments.bend as Arguments
import ../encoding/Functions.bend as Functions
import ../realization/Arguments.bend as Exact
import ../reification/Basic.bend as Basic
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./MinimalFixture.bend as MinimalFixture
import ./MinimalViewFixture.bend as MinimalViewFixture
import ./ReferenceFixture.bend as ReferenceFixture
import ./SupportFixture.bend as SupportFixture
import ./SupportViewFixture.bend as SupportViewFixture
import ./Comparison.bend as Comparison

# Closed interpretation, fixed reference, and complete model laws.
# [proof->req~dpgraph-morphisms~1]
law projection_valid:
  for -U: Data
  ProjectionGraph.Valid(ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>,ProjectionBinding.shape(U),ProjectionRawBinding.shape(U),ImplProjection.code(U))

# [proof->req~dpgraph-morphisms~1]
law projection_forget_admission:
  for -U: Data
  for -V: Data
  for -E: Data
  for +view: ProjectionGraph.Code<V,E,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for admitted: ProjectionBinding.Admission(U,V,E,view)
  ProjectionRawBinding.Admission(U,V,E,ImplProjection.binding(U,V,E,view))

# [proof->req~dpgraph-morphisms~1]
law projection_forget_valid:
  for -U: Data
  for -V: Data
  for -E: Data
  for +source: ProjectionGraph.Shape<V,E>
  for +view: ProjectionGraph.Code<V,E,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for admitted: ProjectionBinding.Valid(U,V,E,source,view)
  ProjectionRawBinding.Valid(U,V,E,source,ImplProjection.binding(U,V,E,view))

# [proof->req~dpgraph-morphisms~1]
law projection_same:
  for -U: Data
  for -V: Data
  for -E: Data
  for +first: ProjectionGraph.Code<V,E,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for +second: ProjectionGraph.Code<V,E,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for equal: ProjectionGraph.Same(V,E,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,first,second)
  ProjectionGraph.Same(V,E,ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>,ImplProjection.binding(U,V,E,first),ImplProjection.binding(U,V,E,second))

# [proof->req~dpgraph-morphisms~1]
law projection_restrict_exact:
  for -U: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +f: ProjectionGraph.Code<V,E,W,F>
  for +view: ProjectionGraph.Code<W,F,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for +raw: ProjectionGraph.Code<W,F,ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>>
  for live: ProjectionGraph.Realizes(V,E,W,F,f)
  for exact: ProjectionGraph.Same(W,F,ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>,ImplProjection.binding(U,W,F,view),raw)
  ProjectionGraph.Same(V,E,ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>,ImplProjection.binding(U,V,E,ProjectionGraph.compose(V,E,W,F,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,f,view)),ProjectionGraph.compose(V,E,W,F,ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>,f,raw))

# [proof->req~predicate-interpretation~1]
law lifted_introduce:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> ProjectionGraph.Shape<A(p),R(p)>
  for -P: @p: S -> @b: ProjectionGraph.Code<A(p),R(p),ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>> -> Type
  for +p: S
  for +binding: ProjectionGraph.Code<A(p),R(p),ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for admitted: ProjectionBinding.Valid(U,A(p),R(p),arity(p),binding)
  for proof: P(p,ImplProjection.binding(U,A(p),R(p),binding))
  ImplLifted.Meaning(U,S,A,R,arity,P,p,binding)

# [proof->req~predicate-interpretation~1]
law lifted_transport:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> ProjectionGraph.Shape<A(p),R(p)>
  for -P: @p: S -> @b: ProjectionGraph.Code<A(p),R(p),ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>> -> Type
  for +p: S
  for +binding: ProjectionGraph.Code<A(p),R(p),ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for +next: ProjectionGraph.Code<A(p),R(p),ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for same: ProjectionGraph.Same(A(p),R(p),ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,binding,next)
  for proof: ImplLifted.Meaning(U,S,A,R,arity,P,p,binding)
  ImplLifted.Meaning(U,S,A,R,arity,P,p,next)

# [proof->req~predicate-interpretation~1]
law lifted_respects:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> ProjectionGraph.Shape<A(p),R(p)>
  for -P: @p: S -> @b: ProjectionGraph.Code<A(p),R(p),ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>> -> Type
  LiftedDiagram.Extensional(S,A,R,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,ImplLifted.Meaning(U,S,A,R,arity,P))

# [proof->req~predicate-interpretation~1]
law lifted_raw:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> ProjectionGraph.Shape<A(p),R(p)>
  for -P: @p: S -> @b: ProjectionGraph.Code<A(p),R(p),ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>> -> Type
  for extensional: LiftedDiagram.Extensional(S,A,R,ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>,P)
  for +p: S
  for +binding: ProjectionGraph.Code<A(p),R(p),ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for proof: ImplLifted.Meaning(U,S,A,R,arity,P,p,binding)
  P(p,ImplProjection.binding(U,A(p),R(p),binding))

# [proof->req~predicate-interpretation~1]
law builtin_introduce:
  for -U: Data
  for +p: BuiltinVocabulary.Symbol
  for +binding: ProjectionGraph.Code<BuiltinArity.vertices(p),BuiltinArity.edges(p),ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for admitted: ProjectionBinding.Valid(U,BuiltinArity.vertices(p),BuiltinArity.edges(p),BuiltinArity.shape(p),binding)
  for proof: BuiltinConcrete.Meaning(U,p,ImplProjection.binding(U,BuiltinArity.vertices(p),BuiltinArity.edges(p),binding))
  ImplBuiltin.Meaning(U,p,binding)

# [proof->req~predicate-interpretation~1]
law builtin_raw:
  for -U: Data
  for +p: BuiltinVocabulary.Symbol
  for +binding: ProjectionGraph.Code<BuiltinArity.vertices(p),BuiltinArity.edges(p),ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for proof: ImplBuiltin.Meaning(U,p,binding)
  BuiltinConcrete.Meaning(U,p,ImplProjection.binding(U,BuiltinArity.vertices(p),BuiltinArity.edges(p),binding))

# [proof->req~predicate-interpretation~1]
law builtin_respects:
  for -U: Data
  LiftedDiagram.Extensional(BuiltinVocabulary.Symbol,BuiltinArity.vertices,BuiltinArity.edges,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,ImplBuiltin.Meaning(U))

# [proof->req~formalcd-metamodel-disciplines~1]
law name_introduce:
  for -U: Data
  for -Id: Data
  for +context: NameContext.Code<U,Id>
  for +registry: NameMetadata.Registry<Id>
  for +binding: ProjectionGraph.Code<NameShape.NameNode,NameShape.NameEdge,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for admitted: ProjectionBinding.Valid(U,NameShape.NameNode,NameShape.NameEdge,NameShape.name_shape(),binding)
  for proof: NameNames.Meaning(U,Id,context,registry,ImplProjection.binding(U,NameShape.NameNode,NameShape.NameEdge,binding))
  ImplName.Meaning(U,Id,context,registry,binding)

# [proof->req~formalcd-metamodel-disciplines~1]
law name_transport:
  for -U: Data
  for -Id: Data
  for +context: NameContext.Code<U,Id>
  for +registry: NameMetadata.Registry<Id>
  for +binding: ProjectionGraph.Code<NameShape.NameNode,NameShape.NameEdge,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for +next: ProjectionGraph.Code<NameShape.NameNode,NameShape.NameEdge,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for same: ProjectionGraph.Same(NameShape.NameNode,NameShape.NameEdge,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,binding,next)
  for proof: ImplName.Meaning(U,Id,context,registry,binding)
  ImplName.Meaning(U,Id,context,registry,next)

# [proof->req~formalcd-metamodel-disciplines~1]
law meaning_canonical:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +target: ProjectionGraph.Shape<V,E>
  for +c: MeaningContext.Code<U,Id,S,A,R,V,E>
  for +binding: ProjectionGraph.Code<NameShape.ArityNode,NameShape.ArityEdge,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for context: MeaningContext.Valid(U,Id,S,A,R,V,E,c)
  for admitted: ProjectionBinding.Valid(U,NameShape.ArityNode,NameShape.ArityEdge,NameShape.arity_shape(),binding)
  for same: ProjectionBinding.Same(U,NameShape.ArityNode,NameShape.ArityEdge,MeaningContext.reference(U,Id,S,A,R,V,E,c),binding)
  for proof: MeaningArity.Meaning<U,S,A,R,V,E,arity,target,MeaningContext.arities(U,Id,S,A,R,V,E,c),MeaningContext.packet(U,Id,S,A,R,V,E,c),MeaningContext.descriptor(U,Id,S,A,R,V,E,c)>
  ImplMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)

# [proof->req~formalcd-metamodel-disciplines~1]
law meaning_missing:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +target: ProjectionGraph.Shape<V,E>
  for +c: MeaningContext.Code<U,Id,S,A,R,V,E>
  for +binding: ProjectionGraph.Code<NameShape.ArityNode,NameShape.ArityEdge,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for +packet: MeaningPacket.Code<U>
  for context: MeaningContext.Valid(U,Id,S,A,R,V,E,c)
  for admitted: ProjectionBinding.Valid(U,NameShape.ArityNode,NameShape.ArityEdge,NameShape.arity_shape(),binding)
  for same: ProjectionGraph.Same(NameShape.ArityNode,NameShape.ArityEdge,ProjectionVertex.Code<U>,ProjectionRawArrow.Code<U>,ImplProjection.binding(U,NameShape.ArityNode,NameShape.ArityEdge,binding),MeaningPacket.binding(U,packet))
  for proof: MeaningArity.Meaning<U,S,A,R,V,E,arity,target,MeaningContext.arities(U,Id,S,A,R,V,E,c),packet,MeaningDescriptor.missing(U,S,A,R,V,E,packet)>
  ImplMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)

# [proof->req~formalcd-metamodel-disciplines~1]
law meaning_transport:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +target: ProjectionGraph.Shape<V,E>
  for +c: MeaningContext.Code<U,Id,S,A,R,V,E>
  for +binding: ProjectionGraph.Code<NameShape.ArityNode,NameShape.ArityEdge,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for +next: ProjectionGraph.Code<NameShape.ArityNode,NameShape.ArityEdge,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for same: ProjectionGraph.Same(NameShape.ArityNode,NameShape.ArityEdge,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,binding,next)
  for proof: ImplMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)
  ImplMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,next)

# [proof->req~formalcd-metamodel-disciplines~1]
law missing_no_formula:
  for -U: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +target: ProjectionGraph.Shape<V,E>
  for +context: MissingContext.Code<U,S,V,E>
  for +p: MeaningPacket.Code<U>
  for +f: MeaningPacket.Formulas(U,p)
  for proof: MeaningArity.Meaning<U,S,A,R,V,E,arity,target,context,p,MeaningDescriptor.missing(U,S,A,R,V,E,p)>
  Empty

# [proof->req~formalcd-metamodel-disciplines~1]
law missing_replace:
  for -U: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +target: ProjectionGraph.Shape<V,E>
  for +context: MissingContext.Code<U,S,V,E>
  for +p: MeaningPacket.Code<U>
  for +d: MeaningDescriptor.Code<U,S,A,R,V,E,p>
  for proof: MeaningArity.Meaning<U,S,A,R,V,E,arity,target,context,p,MeaningDescriptor.missing(U,S,A,R,V,E,p)>
  MeaningArity.Meaning<U,S,A,R,V,E,arity,target,context,p,d>

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_respects:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> ProjectionGraph.Shape<A(p),R(p)>
  for +target: ProjectionGraph.Shape<V,E>
  for +registry: NameMetadata.Registry<Id>
  for +context: MeaningContext.Code<U,Id,S,A,R,V,E>
  LiftedDiagram.Extensional(InterpretationVocabulary.Symbol(),InterpretationExtension.vertices(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices),InterpretationExtension.edges(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_edges),ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,ImplInterpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context))

# [proof->req~formalcd-metamodel-realization~1]
law reference_restrict_valid:
  for -U: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: ProjectionGraph.Shape<V,E>
  for +middle: ProjectionGraph.Shape<W,F>
  for +f: ProjectionGraph.Code<V,E,W,F>
  for +view: ProjectionGraph.Code<W,F,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for valid: ProjectionGraph.Valid(V,E,W,F,source,middle,f)
  for live: ProjectionGraph.Realizes(V,E,W,F,f)
  for admitted: ProjectionBinding.Valid(U,W,F,middle,view)
  ProjectionBinding.Valid(U,V,E,source,ProjectionGraph.compose(V,E,W,F,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>,f,view))

# [proof->req~formalcd-metamodel-realization~1]
law reference_observed_refl:
  for -U: Data
  for -V: Data
  for -E: Data
  for +source: ProjectionGraph.Shape<V,E>
  for +view: ProjectionGraph.Code<V,E,ProjectionVertex.Code<U>,ProjectionArrow.Code<U>>
  for admitted: ProjectionBinding.Valid(U,V,E,source,view)
  ProjectionBinding.Same(U,V,E,view,view)

# [proof->req~formalcd-metamodel-realization~1]
law default_source_exact:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for +edge: NameShape.Edge
  {ProjectionArrow.source(DefaultTags.Object<V,E,F,S>,ImplDefault.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)) == DefaultExtents.vertex(V,E,F,S,Id,H,registry,metadata,image,NameShape.source(edge)) : ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>}

# [proof->req~formalcd-metamodel-realization~1]
law default_target_exact:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for +edge: NameShape.Edge
  {ProjectionArrow.target(DefaultTags.Object<V,E,F,S>,ImplDefault.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)) == DefaultExtents.vertex(V,E,F,S,Id,H,registry,metadata,image,NameShape.target(edge)) : ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>}

# [proof->req~formalcd-metamodel-realization~1]
law default_incidence:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  ProjectionGraph.Valid(NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>,NameShape.shape(),ProjectionBinding.shape(DefaultTags.Object<V,E,F,S>),ImplDefault.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

# [proof->req~formalcd-metamodel-realization~1]
law default_projected:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for +edge: NameShape.Edge
  {ProjectionArrow.raw(DefaultTags.Object<V,E,F,S>,ImplDefault.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)) == DefaultEncoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge) : ProjectionRawArrow.Code<DefaultTags.Object<V,E,F,S>>}

# [proof->req~formalcd-metamodel-realization~1]
law default_exact:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  ProjectionGraph.Same(NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionRawArrow.Code<DefaultTags.Object<V,E,F,S>>,ImplProjection.binding(DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,ImplDefault.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

# [proof->req~formalcd-metamodel-realization~1]
law default_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for vertex_image: DefaultImage.Valid<Id,DefaultName.Name,H,DefaultReserved.names(Id,registry),image>
  for inputs: DefaultAdmission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  ProjectionBinding.Valid(DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),ImplDefault.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

# [proof->req~formalcd-metamodel-realization~1]
law construct_context_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for valid:ProjectionBinding.Valid(DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),view)
  for exact:ProjectionGraph.Same(NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionRawArrow.Code<DefaultTags.Object<V,E,F,S>>,ImplProjection.binding(DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,view),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
  MeaningContext.Valid(DefaultTags.Object<V,E,F,S>,Id,S,A,R,V,E,ConstructClosed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view))

# [proof->req~formalcd-metamodel-realization~1]
law construct_full_meaning:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for reference:ConstructReference.Inputs<DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>
  for inputs:ConstructArities.Inputs<V,E,F,S,A,R,arity,shape,decode,evaluate>
  ImplMeaning.Meaning(DefaultTags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,ConstructClosed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view),ProjectionGraph.compose(NameShape.ArityNode,NameShape.ArityEdge,NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>,NameShape.arity_binding(),view))

# [proof->req~formalcd-metamodel-realization~1]
law declarations_declaration:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for reference:ConstructReference.Inputs<DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>
  for inputs: DeclarationsSource.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  for +d: DeclarationsDeclarations.Declaration
  ConstructClosed.Holds(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,DeclarationsDeclarations.declaration(d))

# [proof->req~formalcd-metamodel-realization~1]
law whole_entry:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for reference:ConstructReference.Inputs<DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>
  for inputs: DeclarationsSource.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  for +p: InterpretationVocabulary.Symbol()
  for +binding: ProjectionGraph.Code<InterpretationExtension.vertices(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices)(p),InterpretationExtension.edges(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_edges)(p),NameShape.Node,NameShape.Edge>
  for member: DeclarationsDeclarations.Entry<DefaultFormula.Formula{p,binding}>
  ConstructClosed.Holds(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,DefaultFormula.Formula{p,binding})

# [proof->req~formalcd-metamodel-realization~1]
law whole_declared:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for reference:ConstructReference.Inputs<DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>
  for inputs: DeclarationsSource.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  for +p: InterpretationVocabulary.Symbol()
  for +binding: ProjectionGraph.Code<InterpretationExtension.vertices(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices)(p),InterpretationExtension.edges(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_edges)(p),NameShape.Node,NameShape.Edge>
  for proof: LiftedDiagram.Declared(InterpretationVocabulary.Symbol(),InterpretationExtension.vertices(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices),InterpretationExtension.edges(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_edges),InterpretationExtension.shape(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices,InterpretationVocabulary.extra_edges,InterpretationVocabulary.extra()),NameShape.Node,NameShape.Edge,NameShape.shape(),DeclarationsDeclarations.declarations,p,binding)
  ConstructClosed.Holds(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,DefaultFormula.Formula{p,binding})

# [proof->req~formalcd-metamodel-realization~1]
law whole_of_conditions:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for reference:ConstructReference.Inputs<DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>
  for inputs: DeclarationsSource.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  ConstructClosed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)

# [proof->req~formalcd-metamodel-realization~1]
law whole_model:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for map:ProjectionGraph.Valid(NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>,NameShape.shape(),ProjectionBinding.shape(DefaultTags.Object<V,E,F,S>),view)
  for reference:ConstructReference.Inputs<DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>
  for inputs: DeclarationsSource.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  WholeModel.Model<InterpretationVocabulary.Symbol(),InterpretationExtension.vertices(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices),InterpretationExtension.edges(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_edges),InterpretationExtension.shape(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices,InterpretationVocabulary.extra_edges,InterpretationVocabulary.extra()),NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>,NameShape.shape(),ProjectionBinding.shape(DefaultTags.Object<V,E,F,S>),DeclarationsDeclarations.declarations,ImplInterpretation.meaning(DefaultTags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,ConstructClosed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view))>

# [proof->req~formalcd-metamodel-realization~1]
law whole_supported:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for exact:ProjectionGraph.Same(NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionRawArrow.Code<DefaultTags.Object<V,E,F,S>>,ImplProjection.binding(DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,view),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
  for model: ConstructClosed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)
  WholeConditions.Supported(F,S,A,R,V,E,decode)

# [proof->req~formalcd-metamodel-realization~1]
law whole_separated:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for exact:ProjectionGraph.Same(NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionRawArrow.Code<DefaultTags.Object<V,E,F,S>>,ImplProjection.binding(DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,view),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
  for model: ConstructClosed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)
  WholeKey.Separated(V,E,F,S,A,R,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
law whole_conditions:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for exact:ProjectionGraph.Same(NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionRawArrow.Code<DefaultTags.Object<V,E,F,S>>,ImplProjection.binding(DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,view),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
  for model: ConstructClosed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)
  DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
law whole_model_code:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for +view:ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>
  for map:ProjectionGraph.Valid(NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>,NameShape.shape(),ProjectionBinding.shape(DefaultTags.Object<V,E,F,S>),view)
  for reference:ConstructReference.Inputs<DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>
  for inputs: DeclarationsSource.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  {WholeModel.underlying(InterpretationVocabulary.Symbol(),InterpretationExtension.vertices(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices),InterpretationExtension.edges(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_edges),InterpretationExtension.shape(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices,InterpretationVocabulary.extra_edges,InterpretationVocabulary.extra()),NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>,NameShape.shape(),ProjectionBinding.shape(DefaultTags.Object<V,E,F,S>),DeclarationsDeclarations.declarations,ImplInterpretation.meaning(DefaultTags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,ConstructClosed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)),ImplWhole.model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,map,reference,inputs,conditions)) == view : ProjectionGraph.Code<NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>>}

# [proof->req~formalcd-metamodel-realization~1]
law closeddefault_reference:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for inputs:ImplClosedDefault.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  ConstructReference.Inputs<DefaultTags.Object<V,E,F,S>,NameShape.Node,NameShape.Edge,NameShape.shape(),DefaultEncoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),ImplDefault.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)>

# [proof->req~formalcd-metamodel-realization~1]
law closeddefault_of_conditions:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for references:ImplClosedDefault.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for inputs:DeclarationsSource.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions:DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  ConstructClosed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,ImplDefault.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

# [proof->req~formalcd-metamodel-realization~1]
law closeddefault_model:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for references:ImplClosedDefault.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for inputs:DeclarationsSource.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions:DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  WholeModel.Model<InterpretationVocabulary.Symbol(),InterpretationExtension.vertices(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices),InterpretationExtension.edges(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_edges),InterpretationExtension.shape(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices,InterpretationVocabulary.extra_edges,InterpretationVocabulary.extra()),NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionArrow.Code<DefaultTags.Object<V,E,F,S>>,NameShape.shape(),ProjectionBinding.shape(DefaultTags.Object<V,E,F,S>),DeclarationsDeclarations.declarations,ImplInterpretation.meaning(DefaultTags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,ConstructClosed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,ImplDefault.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)))>

# [proof->req~formalcd-metamodel-realization~1]
law closeddefault_supported:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for model:ConstructClosed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,ImplDefault.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
  WholeConditions.Supported(F,S,A,R,V,E,decode)

# [proof->req~formalcd-metamodel-realization~1]
law closeddefault_separated:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for model:ConstructClosed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,ImplDefault.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
  WholeKey.Separated(V,E,F,S,A,R,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
law closeddefault_conditions:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: NameMetadata.Registry<Id>
  for +metadata: NameMetadata.Code<V,E,Id>
  for +image: DefaultImage.Code<Id,DefaultName.Name,H>
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> ProjectionGraph.Shape<A(s),R(s)>
  for model:ConstructClosed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,ImplDefault.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
  DeclarationsSource.SourceConditions(V,E,F,S,A,R,decode,evaluate)

# Actual whole-model satisfaction under the candidate fixed interpretation.
law candidate_model:
  (Candidate.IsModel())

law fixture_empty_admitted:
  (ProjectionBinding.Valid(DefaultTags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,NameShape.Node,NameShape.Edge,NameShape.shape(),Fixture.empty_binding()))

law fixture_empty_holds:
  (ConstructClosed.IsModel(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,Fixture.empty_binding()))

law fixture_empty_model:
  (WholeModel.Model<InterpretationVocabulary.Symbol(),InterpretationExtension.vertices(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices),InterpretationExtension.edges(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_edges),InterpretationExtension.shape(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices,InterpretationVocabulary.extra_edges,InterpretationVocabulary.extra()),NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>>,ProjectionArrow.Code<DefaultTags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>>,NameShape.shape(),ProjectionBinding.shape(DefaultTags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>),DeclarationsDeclarations.declarations,ImplInterpretation.meaning(DefaultTags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),Source.registry(),ConstructClosed.context(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,Fixture.empty_binding()))>)

law fixture_repeated_admitted:
  (ProjectionBinding.Valid(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,NameShape.Node,NameShape.Edge,NameShape.shape(),Fixture.repeated_binding()))

law fixture_repeated_holds:
  (ConstructClosed.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,Fixture.repeated_binding()))

law fixture_repeated_model:
  (WholeModel.Model<InterpretationVocabulary.Symbol(),InterpretationExtension.vertices(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices),InterpretationExtension.edges(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_edges),InterpretationExtension.shape(InterpretationVocabulary.Discipline,InterpretationVocabulary.extra_vertices,InterpretationVocabulary.extra_edges,InterpretationVocabulary.extra()),NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,ProjectionArrow.Code<DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,NameShape.shape(),ProjectionBinding.shape(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>),DeclarationsDeclarations.declarations,ImplInterpretation.meaning(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),Source.registry(),ConstructClosed.context(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,Fixture.repeated_binding()))>)

law fixture_zero_admitted:
  (ProjectionBinding.Valid(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,NameShape.Node,NameShape.Edge,NameShape.shape(),Fixture.zero_binding()))

law fixture_zero_rejected:
  for model: ConstructClosed.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,Fixture.zero_binding())
  (Empty)

law fixture_collision_admitted:
  (ProjectionBinding.Valid(DefaultTags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,NameShape.Node,NameShape.Edge,NameShape.shape(),Fixture.collision_binding()))

law fixture_collision_rejected:
  for model: ConstructClosed.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,Fixture.collision_binding())
  (Empty)

law candidate_names_valid:
  (NameContext.Valid<DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,MeaningContext.names(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Candidate.context())>)

law candidate_arities_valid:
  (MissingContext.Valid(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Bool,Syntax.Edge,MeaningContext.arities(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Candidate.context())))

law candidate_admitted:
  (ProjectionRawBinding.Valid(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,NameShape.Node,NameShape.Edge,NameShape.shape(),DefaultEncoding.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)))

law candidate_context_valid:
  (MeaningContext.Valid(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Candidate.context()))

law candidate_view_admitted:
  (ProjectionBinding.Valid(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,NameShape.ArityNode,NameShape.ArityEdge,NameShape.arity_shape(),ProjectionGraph.compose(NameShape.ArityNode,NameShape.ArityEdge,NameShape.Node,NameShape.Edge,ProjectionVertex.Code<DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,ProjectionArrow.Code<DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,NameShape.arity_binding(),Candidate.full_binding())))

law candidate_full_admitted:
  (ProjectionBinding.Valid(DefaultTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,NameShape.Node,NameShape.Edge,NameShape.shape(),Candidate.full_binding()))

law referencefixture_projected:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  (ProjectionGraph.Same(NameShape.ArityNode,NameShape.ArityEdge,ProjectionVertex.Code<DefaultTags.Object<V,E,F,S>>,ProjectionRawArrow.Code<DefaultTags.Object<V,E,F,S>>,ImplProjection.binding(DefaultTags.Object<V,E,F,S>,NameShape.ArityNode,NameShape.ArityEdge,ReferenceFixture.code(V,E,F,S,A,R,shape,decode,evaluate)),MeaningPacket.binding(DefaultTags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate))))

law referencefixture_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: ProjectionGraph.Shape<V,E>
  for -decode: F -> DefaultFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(DefaultFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for endpoints: ProjectionGraph.ShapeValid(V,E,shape)
  for formulas: Fn.Realizes(F,DefaultFormula.Code<S,A,R,V,E>,Fn.Code{decode})
  for arguments: Exact.Exact<F,S,A,R,V,E,decode,evaluate>
  (ProjectionBinding.Valid(DefaultTags.Object<V,E,F,S>,NameShape.ArityNode,NameShape.ArityEdge,NameShape.arity_shape(),ReferenceFixture.code(V,E,F,S,A,R,shape,decode,evaluate)))

law minimalfixture_duplicate_valid:
  (ProjectionRawArrow.Valid(MinimalFixture.Ambient(),MeaningPacket.edge(MinimalFixture.Ambient(),MinimalFixture.packet(),NameShape.ASo{})))

law minimalfixture_admitted:
  (MeaningPacket.Admitted(MinimalFixture.Ambient(),MinimalFixture.packet()))

law minimalfixture_missing:
  (MeaningArity.Meaning<MinimalFixture.Ambient(),Unit,MinimalFixture.vertices,MinimalFixture.edges,Unit,Unit,MinimalFixture.arity,MinimalFixture.shape(),ArityContext.code(Unit,Unit,Empty,Unit),MinimalFixture.packet(),MeaningDescriptor.missing(MinimalFixture.Ambient(),Unit,MinimalFixture.vertices,MinimalFixture.edges,Unit,Unit,MinimalFixture.packet())>)

law minimalviewfixture_context_valid:
  (MeaningContext.Valid(MinimalFixture.Ambient(),Empty,Unit,MinimalFixture.vertices,MinimalFixture.edges,Unit,Unit,MinimalViewFixture.context()))

law minimalviewfixture_admitted:
  (ProjectionBinding.Valid(MinimalFixture.Ambient(),NameShape.ArityNode,NameShape.ArityEdge,NameShape.arity_shape(),MinimalViewFixture.binding()))

law minimalviewfixture_projected:
  (ProjectionGraph.Same(NameShape.ArityNode,NameShape.ArityEdge,ProjectionVertex.Code<MinimalFixture.Ambient()>,ProjectionRawArrow.Code<MinimalFixture.Ambient()>,ImplProjection.binding(MinimalFixture.Ambient(),NameShape.ArityNode,NameShape.ArityEdge,MinimalViewFixture.binding()),MeaningPacket.binding(MinimalFixture.Ambient(),MinimalFixture.packet())))

law minimalviewfixture_meaning:
  (ImplMeaning.Meaning(MinimalFixture.Ambient(),Empty,Unit,MinimalFixture.vertices,MinimalFixture.edges,Unit,Unit,MinimalFixture.arity,MinimalFixture.shape(),MinimalViewFixture.context(),MinimalViewFixture.binding()))

law minimalviewfixture_noncanonical:
  for same: ProjectionBinding.Same(MinimalFixture.Ambient(),NameShape.ArityNode,NameShape.ArityEdge,MinimalViewFixture.reference(),MinimalViewFixture.binding())
  (Empty)

law supportfixture_duplicate_valid:
  (ProjectionRawArrow.Valid(SupportFixture.Ambient(),MeaningPacket.edge(SupportFixture.Ambient(),SupportFixture.packet(),NameShape.ASo{})))

law supportfixture_admitted:
  (MeaningPacket.Admitted(SupportFixture.Ambient(),SupportFixture.packet()))

law supportfixture_key_image_covered:
  for +k: ProjectionVertex.Box<Syntax.Edge>
  ({SupportFixture.source(SupportFixture.representative(k)) == k : ProjectionVertex.Box<Syntax.Edge>})

law supportfixture_key_image_preserved:
  for +x: SupportFixture.Duplicate
  ({SupportFixture.source(x) == ProjectionVertex.Box{SupportFixture.original(x)} : ProjectionVertex.Box<Syntax.Edge>})

law supportfixture_target_by_original_key:
  for +x: SupportFixture.Duplicate
  ({SupportFixture.target(x) == ProjectionVertex.Box{Syntax.edge_source(ProjectionVertex.unbox(Syntax.Edge,SupportFixture.source(x)))} : ProjectionVertex.Box<Bool>})

law supportfixture_distinct_supports:
  for +e: Syntax.Edge
  for same: {SupportFixture.Duplicate{e,False{}} == SupportFixture.Duplicate{e,True{}} : SupportFixture.Duplicate}
  (Empty)

law supportfixture_same_original_key:
  for +e: Syntax.Edge
  ({SupportFixture.source(SupportFixture.Duplicate{e,False{}}) == SupportFixture.source(SupportFixture.Duplicate{e,True{}}) : ProjectionVertex.Box<Syntax.Edge>})

law supportfixture_missing_rejected:
  for proof: MeaningArity.Meaning<SupportFixture.Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),SupportFixture.packet(),MeaningDescriptor.missing(SupportFixture.Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,SupportFixture.packet())>
  (Empty)

law supportfixture_discipline:
  (MeaningArity.Meaning<SupportFixture.Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),SupportFixture.packet(),SupportFixture.descriptor()>)

law supportfixture_single:
  (Unary.SingleValued(ProjectionVertex.Box<Syntax.Edge>,ProjectionVertex.Box<Bool>,SupportFixture.Duplicate,ProjectionVertex.Box<Syntax.Edge>,SupportFixture.span(),Fn.Code{SupportFixture.source}))

law supportviewfixture_context_valid:
  (MeaningContext.Valid(SupportFixture.Ambient(),Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,SupportViewFixture.context()))

law supportviewfixture_realized:
  (Realization.Valid<SupportFixture.Ambient(),SupportViewFixture.raw_so(),SupportViewFixture.semantic_so(),SupportViewFixture.realize()>)

law supportviewfixture_duplicate_valid:
  (ProjectionArrow.Valid(SupportFixture.Ambient(),SupportViewFixture.duplicate()))

law supportviewfixture_admitted:
  (ProjectionBinding.Valid(SupportFixture.Ambient(),NameShape.ArityNode,NameShape.ArityEdge,NameShape.arity_shape(),SupportViewFixture.binding()))

law supportviewfixture_projected:
  (ProjectionGraph.Same(NameShape.ArityNode,NameShape.ArityEdge,ProjectionVertex.Code<SupportFixture.Ambient()>,ProjectionRawArrow.Code<SupportFixture.Ambient()>,ImplProjection.binding(SupportFixture.Ambient(),NameShape.ArityNode,NameShape.ArityEdge,SupportViewFixture.binding()),MeaningPacket.binding(SupportFixture.Ambient(),SupportFixture.packet())))

law supportviewfixture_same:
  (ProjectionBinding.Same(SupportFixture.Ambient(),NameShape.ArityNode,NameShape.ArityEdge,SupportViewFixture.reference(),SupportViewFixture.binding()))

law supportviewfixture_meaning:
  (ImplMeaning.Meaning(SupportFixture.Ambient(),Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),SupportViewFixture.context(),SupportViewFixture.binding()))

law observations:
  ({Comparison.main() == [1n,1n,0n,0n,2n,1n,1n,1n,1n,1n] : List<&2,Nat>})
