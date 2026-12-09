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

# A representation of the actual encoding; source arguments are used only by
# this encoder, never by Decode.raw.
# [impl->req~formalcd-metamodel-realization~1]
def code(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>) -> Representation.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>:
  Representation.Code{shape,Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe},Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),Representation.Modes{Metadata.modes(V,E,Id,metadata)}}

# Complete packet/encoded-map agreement is retained, including all vertices.
# [proof->req~formalcd-metamodel-realization~1]
def valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>, +selected: {Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)) : FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)>}, endpoints: Graph.ShapeValid(V,E,shape)) -> Representation.Valid(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe)):
  (endpoints,(selected,Packet.full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate)))

# [proof->req~formalcd-metamodel-realization~1]
def candidate_roundtrip(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: F) ->
    FiberDescriptor.Selected(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),Vertex.Box{f},decode(f)):
  Descriptor.selected(V,E,F,S,A,R,shape,decode,evaluate,Vertex.Box{f},decode(f),{==})

# Metadata pointwise equalities preserve the actual names and identifiers.
# [proof->req~formalcd-metamodel-realization~1]
def class_names(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>) -> Fn.Same(V,Name.Name,Metadata.class_names(V,E,Id,Decode.metadata(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe},Representation.Modes{Metadata.modes(V,E,Id,metadata)})),Metadata.class_names(V,E,Id,metadata)):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{id},modes}: x => {==}

# [proof->req~formalcd-metamodel-realization~1]
def map_names(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>) -> Fn.Same(E,Name.Name,Metadata.map_names(V,E,Id,Decode.metadata(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe},Representation.Modes{Metadata.modes(V,E,Id,metadata)})),Metadata.map_names(V,E,Id,metadata)):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{id},modes}: x => {==}

# [proof->req~formalcd-metamodel-realization~1]
def identifiers(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>) -> Fn.Same(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,Decode.metadata(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe},Representation.Modes{Metadata.modes(V,E,Id,metadata)})),Metadata.annotations(V,E,Id,metadata)):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{id},modes}: x => {==}

# [proof->req~formalcd-metamodel-realization~1]
def modes(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> FiberDescriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>) -> Fn.Same(E,Metadata.Mode,Metadata.modes(V,E,Id,Decode.metadata(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe},Representation.Modes{Metadata.modes(V,E,Id,metadata)})),Metadata.modes(V,E,Id,metadata)):
  Fn.refl(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata))
