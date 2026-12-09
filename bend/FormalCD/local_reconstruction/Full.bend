import Base
import ./Representation.bend as Representation
import ./Decode.bend as Decode
import ../reconstruction/Membership.bend as Membership
import ../reconstruction/Typed.bend as Typed
import ../reconstruction/Same.bend as Same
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
import ../reconstruction/Roundtrip.bend as Roundtrip

# Exact raw reconstruction compares all metadata and every typed declaration.
# Source: FormalCD.Metamodel.Realization.Reconstruction.decode_encode.
# No model, support, separation, or name-uniqueness premise occurs.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def roundtrip(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
    endpoints: Graph.ShapeValid(V,E,shape), ext: Diagram.Extensional(S,A,R,V,E,P), bank: Bank.Exact<F,S,A,R,arity,V,E,shape,decode,P>) ->
    Same.Same(S,A,R,arity,V,E,Id,
      Decode.raw(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Canonical.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Canonical.valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,endpoints)),
      Raw.Raw{Diagram.Object{shape,endpoints,P,ext},metadata}):
  match shape:
    case Graph.Shape{source,target}:
      match bank:
        case Bank.Exact{live,admitted,covers,unique}:
          ((Fn.refl(E,V,source),Fn.refl(E,V,target)),
           ((Canonical.class_names(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Canonical.map_names(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),
            (Canonical.identifiers(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Canonical.modes(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))),
           (symbol => binding => declared => Roundtrip.sound(V,E,F,S,A,R,shape,decode,evaluate,arity,P,admitted,ext,symbol,binding,declared),
            symbol => binding => declared => Roundtrip.complete(V,E,F,S,A,R,shape,decode,evaluate,arity,P,live,covers,symbol,binding,declared)))
