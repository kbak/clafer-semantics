import Base
import ./Representation.bend as Representation
import ./Decode.bend as Decode
import ./Membership.bend as Membership
import ./Typed.bend as Typed
import ./Same.bend as Same
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_names/Context.bend as NameContext
import ../disciplines/FiberContext.bend as Context
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../disciplines/ArityPacket.bend as ArityPacket
import ../encoding/Construct.bend as Encoding
import ../realization/Bank.bend as Bank
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../structure/Raw.bend as Raw
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as Equality
import ../reification/Tags.bend as Tags
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image
import ./Canonical.bend as Canonical
import ./Roundtrip.bend as Roundtrip
import ./Full.bend as Full
import ./Observe.bend as Observe
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../canonical_model/Fixture.bend as Models
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_model/Source.bend as ModelSource
import ../canonical_reflection/KeyFixture.bend as Prior
import ../canonical_restrictions/Fixture.bend as Syntax
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./FixtureBank.bend as Bank2
import ./Observation.bend as Observation
import ./Comparison.bend as Comparison

# Whole-output and arbitrary-query reconstruction laws.
# [proof->req~formalcd-metamodel-realization~1]
law representation_restriction:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +g: Graph.Shape<V,E>
  for +m: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for +c: Context.Code<U,Id,S,A,R,V,E>
  for +p: ArityPacket.Code<U>
  for +d: FiberDescriptor.Code<U,S,A,R,V,E,p>
  for +mode: Representation.Modes<E>
  for valid: Representation.Valid(U,Id,S,A,R,V,E,Representation.Code{g,m,c,p,d,mode})
  (Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,ArityPacket.binding(U,p),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),m)))

# [proof->req~formalcd-metamodel-realization~1]
law membership_transport:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +packet: ArityPacket.Code<U>
  for +descriptor: FiberDescriptor.Code<U,S,A,R,V,E,packet>
  for +first: Formula.Code<S,A,R,V,E>
  for +second: Formula.Code<S,A,R,V,E>
  for same: Formula.Same(S,A,R,V,E,first,second)
  for member: Membership.Member<U,S,A,R,V,E,packet,descriptor,first>
  (Membership.Member<U,S,A,R,V,E,packet,descriptor,second>)

# [proof->req~formalcd-metamodel-realization~1]
law membership_respects:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +packet: ArityPacket.Code<U>
  for +descriptor: FiberDescriptor.Code<U,S,A,R,V,E,packet>
  (Diagram.Extensional(S,A,R,V,E,Membership.declarations(U,S,A,R,V,E,packet,descriptor)))

# [proof->req~formalcd-metamodel-realization~1]
law membership_selected:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +packet: ArityPacket.Code<U>
  for +descriptor: FiberDescriptor.Code<U,S,A,R,V,E,packet>
  for +object: ArityPacket.Formulas(U,packet)
  for +candidate: Formula.Code<S,A,R,V,E>
  for +selected: FiberDescriptor.Selected(U,S,A,R,V,E,packet,descriptor,object,candidate)
  (Membership.Member<U,S,A,R,V,E,packet,descriptor,candidate>)

# [proof->req~formalcd-metamodel-realization~1]
law typed_transport:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +first: Formula.Code<S,A,R,V,E>
  for +second: Formula.Code<S,A,R,V,E>
  for ext: Diagram.Extensional(S,A,R,V,E,P)
  for same: Formula.Same(S,A,R,V,E,first,second)
  for proof: Typed.Member(S,A,R,V,E,P,first)
  (Typed.Member(S,A,R,V,E,P,second))

# [proof->req~formalcd-metamodel-realization~1]
law decode_mode_exact:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +modes: Representation.Modes<E>
  (Fn.Same(E,Metadata.Mode,Metadata.modes(V,E,Id,Decode.metadata(U,Id,S,A,R,V,E,context,modes)),Representation.modes(E,modes)))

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
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for +selected: {Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)) : FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)>}
  for endpoints: Graph.ShapeValid(V,E,shape)
  (Representation.Valid(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Canonical.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe)))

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
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +f: F
  (FiberDescriptor.Selected(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),Vertex.Box{f},decode(f)))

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
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  (Fn.Same(V,Name.Name,Metadata.class_names(V,E,Id,Decode.metadata(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe},Representation.Modes{Metadata.modes(V,E,Id,metadata)})),Metadata.class_names(V,E,Id,metadata)))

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
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  (Fn.Same(E,Name.Name,Metadata.map_names(V,E,Id,Decode.metadata(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe},Representation.Modes{Metadata.modes(V,E,Id,metadata)})),Metadata.map_names(V,E,Id,metadata)))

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
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  (Fn.Same(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,Decode.metadata(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe},Representation.Modes{Metadata.modes(V,E,Id,metadata)})),Metadata.annotations(V,E,Id,metadata)))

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
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  (Fn.Same(E,Metadata.Mode,Metadata.modes(V,E,Id,Decode.metadata(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe},Representation.Modes{Metadata.modes(V,E,Id,metadata)})),Metadata.modes(V,E,Id,metadata)))

# [proof->req~formalcd-metamodel-realization~1]
law roundtrip_sound:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for registered: @+f: F -> (Formula.Valid(S,A,R,arity,V,E,shape,decode(f)) & P(Formula.symbol(S,A,R,V,E,decode(f)),Formula.binding(S,A,R,V,E,decode(f))))
  for ext: Diagram.Extensional(S,A,R,V,E,P)
  for +symbol: S
  for +binding: Graph.Code<A(symbol),R(symbol),V,E>
  for declared: Diagram.Declared(S,A,R,arity,V,E,shape,Membership.declarations(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate)),symbol,binding)
  (P(symbol,binding))

# [proof->req~formalcd-metamodel-realization~1]
law roundtrip_complete:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for live: @+f: F -> (&c: Formula.Code<S,A,R,V,E> -> {c == decode(f) : Formula.Code<S,A,R,V,E>})
  for covers: @+c: Formula.Code<S,A,R,V,E> -> Formula.Valid(S,A,R,arity,V,E,shape,c) -> P(Formula.symbol(S,A,R,V,E,c),Formula.binding(S,A,R,V,E,c)) -> (&f: F -> Formula.Same(S,A,R,V,E,decode(f),c))
  for +symbol: S
  for +binding: Graph.Code<A(symbol),R(symbol),V,E>
  for declared: Diagram.Declared(S,A,R,arity,V,E,shape,P,symbol,binding)
  (Membership.declarations(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),symbol,binding))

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
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +selected: {Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)) : FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)>}
  for endpoints: Graph.ShapeValid(V,E,shape)
  for ext: Diagram.Extensional(S,A,R,V,E,P)
  for bank: Bank.Exact<F,S,A,R,arity,V,E,shape,decode,P>
  (Same.Same(S,A,R,arity,V,E,Id, Decode.raw(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Canonical.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe),Canonical.valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe,selected,endpoints)), Raw.Raw{Diagram.Object{shape,endpoints,P,ext},metadata}))

# [proof->req~formalcd-metamodel-realization~1]
law observe_shape_exact:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +code: Representation.Code<U,Id,S,A,R,V,E>
  for valid: Representation.Valid(U,Id,S,A,R,V,E,code)
  ({Observe.shape(S,A,R,V,E,Id,Decode.raw(U,Id,S,A,R,V,E,code,valid)) == Representation.carrier(U,Id,S,A,R,V,E,code) : Graph.Shape<V,E>})

# [proof->req~formalcd-metamodel-realization~1]
law observe_metadata_exact:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +code: Representation.Code<U,Id,S,A,R,V,E>
  for valid: Representation.Valid(U,Id,S,A,R,V,E,code)
  ({Observe.metadata(S,A,R,V,E,Id,Decode.raw(U,Id,S,A,R,V,E,code,valid)) == Observe.decoded_metadata(U,Id,S,A,R,V,E,code) : Metadata.Code<V,E,Id>})

# The unchanged law compares the entire actual decoded raw source.
law candidate_roundtrip:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)>}
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.candidate_raw(describe,selected),Bank2.raw(Unit,Syntax.positive_decode)))

law fixturebank_respects:
  for -F: Data
  for -decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>
  (Diagram.Extensional(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Bank2.member(F,decode)))

law fixturebank_empty_exact:
  (Bank.Exact<Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.empty_decode,Bank2.member(Empty,Syntax.empty_decode)>)

law fixturebank_repeated_exact:
  (Bank.Exact<Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.positive_decode,Bank2.member(Unit,Syntax.positive_decode)>)

law fixturebank_zero_exact:
  (Bank.Exact<Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.zero_decode,Bank2.member(Unit,Syntax.zero_decode)>)

law fixturebank_collision_exact:
  (Bank.Exact<Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.collision_decode,Bank2.member(Bool,Syntax.collision_decode)>)

law observation_chosen:
  for +f: Bool
  (Observation.Chosen<f>)

law observation_isolated_exact:
  for +f: Bool
  ({Observation.chosen_isolated(f) == f : Bool})

law observation_occurrence_count_exact:
  ({Prior.occurrence_count() == 2n : Nat})

law observation_duplicate_class_names:
  ({String.eq(Name.text(Observation.class_name(False{})),Name.text(Observation.class_name(True{}))) == True{} : Bool})

law observation_duplicate_map_names:
  ({String.eq(Name.text(Observation.map_name(Syntax.Edge{False{},False{},False{}})),Name.text(Observation.map_name(Syntax.Edge{False{},False{},True{}}))) == True{} : Bool})

law observation_actual_mode:
  for +e: Syntax.Edge
  ({Observation.mode(e) == Candidate.retained() : Metadata.Mode})

law fixture_empty_roundtrip:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {Descriptor.code(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)>}
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.empty_raw(describe,selected),Bank2.raw(Empty,Syntax.empty_decode)))

law fixture_repeated_roundtrip:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)>}
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.repeated_raw(describe,selected),Bank2.raw(Unit,Syntax.positive_decode)))

law fixture_zero_roundtrip:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate)>}
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.zero_raw(describe,selected),Bank2.raw(Unit,Syntax.zero_decode)))

law fixture_collision_roundtrip:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {Descriptor.code(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate)>}
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.collision_raw(describe,selected),Bank2.raw(Bool,Syntax.collision_decode)))

law fixture_candidate_valid:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)>}
  (Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.candidate_code(describe)))

law fixture_candidate_metadata:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)>}
  ({Fixture.raw_metadata(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty,Fixture.candidate_raw(describe,selected)) == Observation.metadata() : Metadata.Code<Bool,Syntax.Edge,Empty>})

law fixture_zero_not_model:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for model: ModelSource.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,describe)
  (Empty)

law fixture_collision_not_model:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for model: ModelSource.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,describe)
  (Empty)

law observations:
  ({Comparison.main() == [1n,1n,1n,1n,1n,1n,2n,0n,1n,2n] : List<&2,Nat>})
