import Base
import ./Representation.bend as Local
import ./Decode.bend as Decode
import ./Full.bend as Full
import ../reconstruction/Representation.bend as Original
import ../reconstruction/Same.bend as Same
import ../closed_arity/Context.bend as Context
import ../closed_arity/Model.bend as Model
import ../closed_arity/Projection.bend as Projection
import ../closed_arity/Default.bend as Default
import ../encoding/Construct.bend as Encoding
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../canonical_arities/Packet.bend as CanonicalPacket
import ../metamodel/Shape.bend as Shape
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../vocabulary/Formula.bend as Formula
import ../reification/Tags.bend as Tags
import ../realization/Bank.bend as Bank
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow

# The full view map and context are fixed input data. The adapter retains the
# actual local descriptor and projects exactly that encoded graph.
# [impl->req~formalcd-realization-boundaries~1]
def code(-U:Data,-Id:Data,-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-V:Data,-E:Data,
    +carrier:Graph.Shape<V,E>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
    +context:Context.Code<U,Id,S,A,R,V,E>,+mode:Original.Modes<E>) -> Local.Code<U,Id,S,A,R,V,E>:
  Local.Code{carrier,Projection.binding(U,Shape.Node,Shape.Edge,view),Context.names(U,Id,S,A,R,V,E,context),Context.arities(U,Id,S,A,R,V,E,context),Context.packet(U,Id,S,A,R,V,E,context),Context.descriptor(U,Id,S,A,R,V,E,context),mode}

# Consistency links the context's exact reference to this full encoded map;
# no query-chosen reference or isomorphism is substituted for that equation.
# [proof->req~formalcd-realization-boundaries~1]
def valid(-U:Data,-Id:Data,-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-V:Data,-E:Data,
    +carrier:Graph.Shape<V,E>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
    +context:Context.Code<U,Id,S,A,R,V,E>,+mode:Original.Modes<E>,endpoints:Graph.ShapeValid(V,E,carrier),
    admitted:Context.Valid(U,Id,S,A,R,V,E,context),
    consistent:Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Context.reference(U,Id,S,A,R,V,E,context),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),view))) ->
    Local.Valid(U,Id,S,A,R,V,E,code(U,Id,S,A,R,V,E,carrier,view,context,mode)):
  match context:
    case Context.Code{names,arities,packet,descriptor,reference}:
      match admitted:
        case (arities_valid,(reference_valid,exact)):
          (endpoints,Graph.trans(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,RawArrow.Code<U>,Packet.binding(U,packet),Projection.binding(U,Shape.ArityNode,Shape.ArityEdge,reference),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,RawArrow.Code<U>,Shape.arity_binding(),Projection.binding(U,Shape.Node,Shape.Edge,view)),
            Graph.sym(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,Shape.ArityNode,Shape.ArityEdge,reference),Packet.binding(U,packet),exact),
            Graph.trans(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,Shape.ArityNode,Shape.ArityEdge,reference),Projection.binding(U,Shape.ArityNode,Shape.ArityEdge,Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),view)),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,RawArrow.Code<U>,Shape.arity_binding(),Projection.binding(U,Shape.Node,Shape.Edge,view)),
              Projection.same(U,Shape.ArityNode,Shape.ArityEdge,reference,Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),view),consistent),
              Graph.associative(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,RawArrow.Code<U>,Shape.arity_binding(),view,Projection.code(U)))))

# [proof->req~formalcd-realization-boundaries~1]
def descriptor_exact(-U:Data,-Id:Data,-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-V:Data,-E:Data,
    +carrier:Graph.Shape<V,E>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
    +context:Context.Code<U,Id,S,A,R,V,E>,+mode:Original.Modes<E>) ->
    {Local.descriptor(U,Id,S,A,R,V,E,code(U,Id,S,A,R,V,E,carrier,view,context,mode)) == Context.descriptor(U,Id,S,A,R,V,E,context) : Descriptor.Code<U,S,A,R,V,E,Context.packet(U,Id,S,A,R,V,E,context)>}:
  match context:
    case Context.Code{names,arities,packet,descriptor,reference}: {==}

# Actual #325 context and default encoding, with no supplied global selector or
# local alignment premise. This is representation data even for rejected models.
# [impl->req~formalcd-metamodel-realization~1]
def canonical(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>) -> Local.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>:
  code(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,shape,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Model.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Original.Modes{Metadata.modes(V,E,Id,metadata)})

# [proof->req~formalcd-realization-boundaries~1]
def canonical_valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,endpoints:Graph.ShapeValid(V,E,shape)) -> Local.Valid(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,canonical(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity)):
  (endpoints,Graph.trans(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Packet.binding(Tags.Object<V,E,F,S>,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Projection.binding(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))),
    CanonicalPacket.full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate),
    Graph.compose_cong(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Shape.arity_binding(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Projection.binding(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Graph.realizes(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Shape.arity_shape(),Shape.shape(),Shape.arity_binding(),Shape.arity_binding_valid()),Graph.refl(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Shape.arity_binding()),
      Graph.sym(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Projection.binding(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Default.exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)))))

# The same exact all-declaration roundtrip applies to the actual closed context.
# Source: FormalCD.Metamodel.Realization.Reconstruction.decode_encode.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def roundtrip(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,-P:@p:S -> @b:Graph.Code<A(p),R(p),V,E> -> Type,
    endpoints:Graph.ShapeValid(V,E,shape),ext:Diagram.Extensional(S,A,R,V,E,P),bank:Bank.Exact<F,S,A,R,arity,V,E,shape,decode,P>) ->
    Same.Same(S,A,R,arity,V,E,Id,Decode.raw(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,canonical(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity),canonical_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,endpoints)),Raw.Raw{Diagram.Object{shape,endpoints,P,ext},metadata}):
  Full.roundtrip(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,P,endpoints,ext,bank)
