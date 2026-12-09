import Base
import ./Representation.bend as ImplRepresentation
import ../disciplines/ArityPacket.bend as RepresentationPacket
import ../metamodel/Shape.bend as RepresentationShape
import ../../DPGraph/ambient/Vertex.bend as RepresentationVertex
import ../../DPGraph/ambient/Arrow.bend as RepresentationArrow
import ../../DPGraph/semantic/Graph.bend as RepresentationGraph
import ./Decode.bend as ImplDecode
import ../reconstruction/Representation.bend as DecodeOriginal
import ../structure/Metadata.bend as DecodeMetadata
import ../../DPGraph/semantic/Function.bend as DecodeFn
import ./Canonical.bend as ImplCanonical
import ../reconstruction/Fields.bend as CanonicalFields
import ../canonical_arities/Packet.bend as CanonicalPacket
import ../canonical_arities/Descriptor.bend as CanonicalDescriptor
import ../canonical_arities/Context.bend as CanonicalArityContext
import ../canonical_names/Context.bend as CanonicalNameContext
import ../disciplines/FiberDescriptor.bend as CanonicalFiberDescriptor
import ../structure/Name.bend as CanonicalName
import ../vocabulary/Formula.bend as CanonicalFormula
import ../reification/Tags.bend as CanonicalTags
import ../../DPGraph/referent/Image.bend as CanonicalImage
import ../reconstruction/Same.bend as FullSame
import ../realization/Bank.bend as FullBank
import ../structure/Raw.bend as FullRaw
import ../../DPGraph/semantic/Diagram.bend as FullDiagram
import ./Agreement.bend as ImplAgreement
import ../reconstruction/Decode.bend as AgreementOriginalDecode
import ./Closed.bend as ImplClosed
import ../closed_arity/Context.bend as ClosedContext
import ../../DPGraph/semantic_views/Arrow.bend as ClosedArrow
import ../reconstruction/Observe.bend as ObserveOriginal
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_reflection/KeyFixture.bend as Prior
import ../canonical_restrictions/Fixture.bend as Syntax
import ../closed_arity/Construct.bend as ViewConstruct
import ../closed_arity/Default.bend as Default
import ../closed_arity/Fixture.bend as ClosedFixture
import ../closed_arity/Model.bend as ClosedModel
import ../disciplines/Descriptor.bend as Slots
import ../encoding/Construct.bend as Encoding
import ../reconstruction/Canonical.bend as Canonical2
import ../reconstruction/FixtureBank.bend as Bank
import ../reconstruction/Membership.bend as Membership
import ./BridgeFixture.bend as BridgeFixture
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Full.bend as Full
import ./Observation.bend as Observation


# Local decoding, complete source reconstruction, and retained closed-context laws.
# [proof->req~formalcd-realization-boundaries~1]
law representation_restriction:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p:S -> Data
  for -R: @p:S -> Data
  for -V: Data
  for -E: Data
  for +c:ImplRepresentation.Code<U,Id,S,A,R,V,E>
  for valid:ImplRepresentation.Valid(U,Id,S,A,R,V,E,c)
  RepresentationGraph.Same(RepresentationShape.ArityNode,RepresentationShape.ArityEdge,RepresentationVertex.Code<U>,RepresentationArrow.Code<U>,RepresentationPacket.binding(U,ImplRepresentation.packet(U,Id,S,A,R,V,E,c)),RepresentationGraph.compose(RepresentationShape.ArityNode,RepresentationShape.ArityEdge,RepresentationShape.Node,RepresentationShape.Edge,RepresentationVertex.Code<U>,RepresentationArrow.Code<U>,RepresentationShape.arity_binding(),ImplRepresentation.encoded(U,Id,S,A,R,V,E,c)))

# [proof->req~formalcd-metamodel-realization~1]
law decode_mode_exact:
  for -U:Data
  for -Id:Data
  for -S:Data
  for -A:@p:S -> Data
  for -R:@p:S -> Data
  for -V:Data
  for -E:Data
  for +code:ImplRepresentation.Code<U,Id,S,A,R,V,E>
  DecodeFn.Same(E,DecodeMetadata.Mode,DecodeMetadata.modes(V,E,Id,ImplDecode.metadata(U,Id,S,A,R,V,E,code)),DecodeOriginal.modes(E,ImplRepresentation.mode(U,Id,S,A,R,V,E,code)))

# [proof->req~formalcd-metamodel-realization~1]
law canonical_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: DecodeMetadata.Registry<Id>
  for +metadata: DecodeMetadata.Code<V,E,Id>
  for +image: CanonicalImage.Code<Id,CanonicalName.Name,H>
  for +shape: RepresentationGraph.Shape<V,E>
  for -decode: F -> CanonicalFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(CanonicalFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for endpoints: RepresentationGraph.ShapeValid(V,E,shape)
  ImplRepresentation.Valid(CanonicalTags.Object<V,E,F,S>,Id,S,A,R,V,E,ImplCanonical.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

# [proof->req~formalcd-metamodel-realization~1]
law canonical_candidate_roundtrip:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: DecodeMetadata.Registry<Id>
  for +metadata: DecodeMetadata.Code<V,E,Id>
  for +image: CanonicalImage.Code<Id,CanonicalName.Name,H>
  for +shape: RepresentationGraph.Shape<V,E>
  for -decode: F -> CanonicalFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(CanonicalFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for +f: F
  CanonicalFiberDescriptor.Selected(CanonicalTags.Object<V,E,F,S>,S,A,R,V,E,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate),CanonicalDescriptor.code(V,E,F,S,A,R,shape,decode,evaluate),RepresentationVertex.Box{f},decode(f))

# [proof->req~formalcd-metamodel-realization~1]
law canonical_class_names:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: DecodeMetadata.Registry<Id>
  for +metadata: DecodeMetadata.Code<V,E,Id>
  for +image: CanonicalImage.Code<Id,CanonicalName.Name,H>
  for +shape: RepresentationGraph.Shape<V,E>
  for -decode: F -> CanonicalFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(CanonicalFormula.symbol(S,A,R,V,E,decode(f))) -> E
  DecodeFn.Same(V,CanonicalName.Name,DecodeMetadata.class_names(V,E,Id,CanonicalFields.metadata(CanonicalTags.Object<V,E,F,S>,Id,S,V,E,CanonicalNameContext.code(V,E,F,S,Id,metadata),CanonicalArityContext.code(V,E,F,S),DecodeOriginal.Modes{DecodeMetadata.modes(V,E,Id,metadata)})),DecodeMetadata.class_names(V,E,Id,metadata))

# [proof->req~formalcd-metamodel-realization~1]
law canonical_map_names:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: DecodeMetadata.Registry<Id>
  for +metadata: DecodeMetadata.Code<V,E,Id>
  for +image: CanonicalImage.Code<Id,CanonicalName.Name,H>
  for +shape: RepresentationGraph.Shape<V,E>
  for -decode: F -> CanonicalFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(CanonicalFormula.symbol(S,A,R,V,E,decode(f))) -> E
  DecodeFn.Same(E,CanonicalName.Name,DecodeMetadata.map_names(V,E,Id,CanonicalFields.metadata(CanonicalTags.Object<V,E,F,S>,Id,S,V,E,CanonicalNameContext.code(V,E,F,S,Id,metadata),CanonicalArityContext.code(V,E,F,S),DecodeOriginal.Modes{DecodeMetadata.modes(V,E,Id,metadata)})),DecodeMetadata.map_names(V,E,Id,metadata))

# [proof->req~formalcd-metamodel-realization~1]
law canonical_identifiers:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: DecodeMetadata.Registry<Id>
  for +metadata: DecodeMetadata.Code<V,E,Id>
  for +image: CanonicalImage.Code<Id,CanonicalName.Name,H>
  for +shape: RepresentationGraph.Shape<V,E>
  for -decode: F -> CanonicalFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(CanonicalFormula.symbol(S,A,R,V,E,decode(f))) -> E
  DecodeFn.Same(V,DecodeMetadata.Annotation<Id>,DecodeMetadata.annotations(V,E,Id,CanonicalFields.metadata(CanonicalTags.Object<V,E,F,S>,Id,S,V,E,CanonicalNameContext.code(V,E,F,S,Id,metadata),CanonicalArityContext.code(V,E,F,S),DecodeOriginal.Modes{DecodeMetadata.modes(V,E,Id,metadata)})),DecodeMetadata.annotations(V,E,Id,metadata))

# [proof->req~formalcd-metamodel-realization~1]
law canonical_modes:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: DecodeMetadata.Registry<Id>
  for +metadata: DecodeMetadata.Code<V,E,Id>
  for +image: CanonicalImage.Code<Id,CanonicalName.Name,H>
  for +shape: RepresentationGraph.Shape<V,E>
  for -decode: F -> CanonicalFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(CanonicalFormula.symbol(S,A,R,V,E,decode(f))) -> E
  DecodeFn.Same(E,DecodeMetadata.Mode,DecodeMetadata.modes(V,E,Id,CanonicalFields.metadata(CanonicalTags.Object<V,E,F,S>,Id,S,V,E,CanonicalNameContext.code(V,E,F,S,Id,metadata),CanonicalArityContext.code(V,E,F,S),DecodeOriginal.Modes{DecodeMetadata.modes(V,E,Id,metadata)})),DecodeMetadata.modes(V,E,Id,metadata))

# [proof->req~formalcd-metamodel-realization~1]
law full_roundtrip:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: DecodeMetadata.Registry<Id>
  for +metadata: DecodeMetadata.Code<V,E,Id>
  for +image: CanonicalImage.Code<Id,CanonicalName.Name,H>
  for +shape: RepresentationGraph.Shape<V,E>
  for -decode: F -> CanonicalFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(CanonicalFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @p: S -> RepresentationGraph.Shape<A(p),R(p)>
  for -P: @p: S -> @b: RepresentationGraph.Code<A(p),R(p),V,E> -> Type
  for endpoints: RepresentationGraph.ShapeValid(V,E,shape)
  for ext: FullDiagram.Extensional(S,A,R,V,E,P)
  for bank: FullBank.Exact<F,S,A,R,arity,V,E,shape,decode,P>
  FullSame.Same(S,A,R,arity,V,E,Id,
      ImplDecode.raw(CanonicalTags.Object<V,E,F,S>,Id,S,A,R,V,E,ImplCanonical.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),ImplCanonical.valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,endpoints)),
      FullRaw.Raw{FullDiagram.Object{shape,endpoints,P,ext},metadata})

# [proof->req~formalcd-realization-boundaries~1]
law agreement_valid:
  for -U:Data
  for -Id:Data
  for -S:Data
  for -A:@p:S -> Data
  for -R:@p:S -> Data
  for -V:Data
  for -E:Data
  for +original:DecodeOriginal.Code<U,Id,S,A,R,V,E>
  for proof:DecodeOriginal.Valid(U,Id,S,A,R,V,E,original)
  ImplRepresentation.Valid(U,Id,S,A,R,V,E,ImplAgreement.code(U,Id,S,A,R,V,E,original))

# [proof->req~formalcd-realization-boundaries~1]
law agreement_raw:
  for -U:Data
  for -Id:Data
  for -S:Data
  for -A:@p:S -> Data
  for -R:@p:S -> Data
  for -V:Data
  for -E:Data
  for -arity:@p:S -> RepresentationGraph.Shape<A(p),R(p)>
  for +original:DecodeOriginal.Code<U,Id,S,A,R,V,E>
  for proof:DecodeOriginal.Valid(U,Id,S,A,R,V,E,original)
  FullSame.Same(S,A,R,arity,V,E,Id,AgreementOriginalDecode.raw(U,Id,S,A,R,V,E,original,proof),ImplDecode.raw(U,Id,S,A,R,V,E,ImplAgreement.code(U,Id,S,A,R,V,E,original),ImplAgreement.valid(U,Id,S,A,R,V,E,original,proof)))

# [proof->req~formalcd-realization-boundaries~1]
law closed_valid:
  for -U:Data
  for -Id:Data
  for -S:Data
  for -A:@p:S -> Data
  for -R:@p:S -> Data
  for -V:Data
  for -E:Data
  for +carrier:RepresentationGraph.Shape<V,E>
  for +view:RepresentationGraph.Code<RepresentationShape.Node,RepresentationShape.Edge,RepresentationVertex.Code<U>,ClosedArrow.Code<U>>
  for +context:ClosedContext.Code<U,Id,S,A,R,V,E>
  for +mode:DecodeOriginal.Modes<E>
  for endpoints:RepresentationGraph.ShapeValid(V,E,carrier)
  for admitted:ClosedContext.Valid(U,Id,S,A,R,V,E,context)
  for consistent:RepresentationGraph.Same(RepresentationShape.ArityNode,RepresentationShape.ArityEdge,RepresentationVertex.Code<U>,ClosedArrow.Code<U>,ClosedContext.reference(U,Id,S,A,R,V,E,context),RepresentationGraph.compose(RepresentationShape.ArityNode,RepresentationShape.ArityEdge,RepresentationShape.Node,RepresentationShape.Edge,RepresentationVertex.Code<U>,ClosedArrow.Code<U>,RepresentationShape.arity_binding(),view))
  ImplRepresentation.Valid(U,Id,S,A,R,V,E,ImplClosed.code(U,Id,S,A,R,V,E,carrier,view,context,mode))

# [proof->req~formalcd-realization-boundaries~1]
law closed_descriptor_exact:
  for -U:Data
  for -Id:Data
  for -S:Data
  for -A:@p:S -> Data
  for -R:@p:S -> Data
  for -V:Data
  for -E:Data
  for +carrier:RepresentationGraph.Shape<V,E>
  for +view:RepresentationGraph.Code<RepresentationShape.Node,RepresentationShape.Edge,RepresentationVertex.Code<U>,ClosedArrow.Code<U>>
  for +context:ClosedContext.Code<U,Id,S,A,R,V,E>
  for +mode:DecodeOriginal.Modes<E>
  {ImplRepresentation.descriptor(U,Id,S,A,R,V,E,ImplClosed.code(U,Id,S,A,R,V,E,carrier,view,context,mode)) == ClosedContext.descriptor(U,Id,S,A,R,V,E,context) : CanonicalFiberDescriptor.Code<U,S,A,R,V,E,ClosedContext.packet(U,Id,S,A,R,V,E,context)>}

# [proof->req~formalcd-realization-boundaries~1]
law closed_canonical_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: DecodeMetadata.Registry<Id>
  for +metadata: DecodeMetadata.Code<V,E,Id>
  for +image: CanonicalImage.Code<Id,CanonicalName.Name,H>
  for +shape: RepresentationGraph.Shape<V,E>
  for -decode: F -> CanonicalFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(CanonicalFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> RepresentationGraph.Shape<A(s),R(s)>
  for endpoints:RepresentationGraph.ShapeValid(V,E,shape)
  ImplRepresentation.Valid(CanonicalTags.Object<V,E,F,S>,Id,S,A,R,V,E,ImplClosed.canonical(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity))

# [proof->req~formalcd-metamodel-realization~1]
law closed_roundtrip:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: DecodeMetadata.Registry<Id>
  for +metadata: DecodeMetadata.Code<V,E,Id>
  for +image: CanonicalImage.Code<Id,CanonicalName.Name,H>
  for +shape: RepresentationGraph.Shape<V,E>
  for -decode: F -> CanonicalFormula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(CanonicalFormula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> RepresentationGraph.Shape<A(s),R(s)>
  for -P:@p:S -> @b:RepresentationGraph.Code<A(p),R(p),V,E> -> Type
  for endpoints:RepresentationGraph.ShapeValid(V,E,shape)
  for ext:FullDiagram.Extensional(S,A,R,V,E,P)
  for bank:FullBank.Exact<F,S,A,R,arity,V,E,shape,decode,P>
  FullSame.Same(S,A,R,arity,V,E,Id,ImplDecode.raw(CanonicalTags.Object<V,E,F,S>,Id,S,A,R,V,E,ImplClosed.canonical(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity),ImplClosed.canonical_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,endpoints)),FullRaw.Raw{FullDiagram.Object{shape,endpoints,P,ext},metadata})

# [proof->req~formalcd-metamodel-realization~1]
law observe_shape_exact:
  for -U:Data
  for -Id:Data
  for -S:Data
  for -A:@p:S -> Data
  for -R:@p:S -> Data
  for -V:Data
  for -E:Data
  for +code:ImplRepresentation.Code<U,Id,S,A,R,V,E>
  for valid:ImplRepresentation.Valid(U,Id,S,A,R,V,E,code)
  {ObserveOriginal.shape(S,A,R,V,E,Id,ImplDecode.raw(U,Id,S,A,R,V,E,code,valid)) == ImplRepresentation.carrier(U,Id,S,A,R,V,E,code) : RepresentationGraph.Shape<V,E>}

# [proof->req~formalcd-metamodel-realization~1]
law observe_metadata_exact:
  for -U:Data
  for -Id:Data
  for -S:Data
  for -A:@p:S -> Data
  for -R:@p:S -> Data
  for -V:Data
  for -E:Data
  for +code:ImplRepresentation.Code<U,Id,S,A,R,V,E>
  for valid:ImplRepresentation.Valid(U,Id,S,A,R,V,E,code)
  {ObserveOriginal.metadata(S,A,R,V,E,Id,ImplDecode.raw(U,Id,S,A,R,V,E,code,valid)) == ImplDecode.metadata(U,Id,S,A,R,V,E,code) : DecodeMetadata.Code<V,E,Id>}



# Full raw equality includes both typed declaration directions, every endpoint
# and all metadata of the actual returned decoder value.
law candidate_roundtrip:
  (FullSame.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.candidate_raw(),Bank.raw(Unit,Syntax.positive_decode)))

law fixture_empty_valid:
  (ImplRepresentation.Valid(CanonicalTags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.empty_code()))

law fixture_empty_roundtrip:
  (FullSame.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.empty_raw(),Bank.raw(Empty,Syntax.empty_decode)))

law fixture_repeated_valid:
  (ImplRepresentation.Valid(CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.repeated_code()))

law fixture_repeated_roundtrip:
  (FullSame.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.repeated_raw(),Bank.raw(Unit,Syntax.positive_decode)))

law fixture_zero_valid:
  (ImplRepresentation.Valid(CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.zero_code()))

law fixture_zero_roundtrip:
  (FullSame.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.zero_raw(),Bank.raw(Unit,Syntax.zero_decode)))

law fixture_collision_valid:
  (ImplRepresentation.Valid(CanonicalTags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.collision_code()))

law fixture_collision_roundtrip:
  (FullSame.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.collision_raw(),Bank.raw(Bool,Syntax.collision_decode)))

law fixture_candidate_valid_at:
  for +flag: Bool
  (ImplRepresentation.Valid(CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.candidate_code_at(flag)))

law fixture_candidate_valid:
  (ImplRepresentation.Valid(CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.candidate_code()))

law fixture_missing_member:
  for +query: CanonicalFormula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>
  for member: Membership.Member<CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet(),Candidate.descriptor_at(False{}),query>
  (Empty)

law fixture_missing_roundtrip_rejected:
  for proof: FullSame.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.candidate_raw_at(False{}),Bank.raw(Unit,Syntax.positive_decode))
  (Empty)

law fixture_zero_not_model:
  for model: ClosedModel.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,ClosedFixture.zero_binding())
  (Empty)

law fixture_collision_not_model:
  for model: ClosedModel.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,ClosedFixture.collision_binding())
  (Empty)

law observation_local_candidate:
  for +f:Bool
  (CanonicalFiberDescriptor.Selected(CanonicalTags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.collision_packet(),ImplRepresentation.descriptor(CanonicalTags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.collision_code()),RepresentationVertex.Box{f},Syntax.collision_decode(f)))

law observation_chosen:
  for +f:Bool
  (Observation.Chosen<f>)

law observation_isolated_exact:
  for +f:Bool
  ({Observation.isolated(f) == f : Bool})

law observation_duplicate_class_names:
  ({String.eq(CanonicalName.text(Observation.class_name(False{})),CanonicalName.text(Observation.class_name(True{}))) == True{} : Bool})

law observation_duplicate_map_names:
  ({String.eq(CanonicalName.text(Observation.map_name(Syntax.Edge{False{},False{},False{}})),CanonicalName.text(Observation.map_name(Syntax.Edge{False{},False{},True{}}))) == True{} : Bool})

law observation_retained_mode:
  for +e:Syntax.Edge
  ({Observation.mode(e) == DecodeMetadata.Bag{} : DecodeMetadata.Mode})

law candidate_selected_at:
  for +flag: Bool
  for +f: RepresentationVertex.Box<Unit>
  (DecodeFn.RealizationAt(RepresentationVertex.Box<Unit>,Maybe<&2,CanonicalFormula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>,CanonicalFiberDescriptor.candidates(CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet(),Candidate.descriptor_at(flag)),f))

law bridgefixture_valid:
  (ImplRepresentation.Valid(CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,BridgeFixture.code()))

law bridgefixture_roundtrip:
  (FullSame.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,BridgeFixture.raw(),Bank.raw(Unit,Syntax.positive_decode)))

law bridgefixture_descriptor_exact:
  ({ImplRepresentation.descriptor(CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,BridgeFixture.code()) == ClosedContext.descriptor(CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,BridgeFixture.context()) : CanonicalFiberDescriptor.Code<CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,ClosedContext.packet(CanonicalTags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,BridgeFixture.context())>})
