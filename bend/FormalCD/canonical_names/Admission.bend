import Base
import ./Context.bend as Source
import ./Packet.bend as SourcePacket
import ../disciplines/NameContext.bend as Context
import ../disciplines/Name.bend as Law
import ../disciplines/NamePacket.bend as Packet
import ../reification/Tags.bend as Tags
import ../reification/Membership.bend as Membership
import ../reification/Classification.bend as Classification
import ../reification/Subset.bend as Subset
import ../reification/Reserved.bend as Reserved
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image
import ../metamodel/Shape.bend as Shape
import ../encoding/Construct.bend as Construct
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding

def observed(-A: Data, -B: Data, -f: A -> B, -g: A -> B, -P: B -> Type, -x: A,
    same: {f(x) == g(x) : B}, result: &y: B -> ({y == f(x) : B} & P(y))) -> &y: B -> ({y == g(x) : B} & P(y)):
  match result:
    case (y,(eq,proof)): (y,(Equal.trans(B,y,f(x),g(x),eq,same),proof))

# [proof->req~setmap-semantic-graph~1]
def transport(-U: Data, -V: Data, -E: Data,
    +first: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>, +second: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    same: Graph.Same(V,E,Vertex.Code<U>,Arrow.Code<U>,first,second), proof: Binding.Admission(U,V,E,first)) -> Binding.Admission(U,V,E,second):
  match first second:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case (vs,es):
          match proof:
            case (av,ae):
              (v => observed(V,Vertex.Code<U>,fv,gv,x => Vertex.Valid(U,x),v,vs(v),av(v)),
               e => observed(E,Arrow.Code<U>,fe,ge,x => Arrow.Valid(U,x),e,es(e),ae(e)))

# [proof->req~formalcd-metamodel-realization~1]
def restricted(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    full: Binding.Admission(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))) -> Binding.Valid(Tags.Object<V,E,F,S>,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image))):
  (Packet.valid(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)),
    transport(Tags.Object<V,E,F,S>,Shape.NameNode,Shape.NameEdge,Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.name_binding(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Packet.code(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)),
      Graph.sym(Shape.NameNode,Shape.NameEdge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.code(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)),Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.name_binding(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),
        SourcePacket.full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate)),
      Binding.restrict_admission(Tags.Object<V,E,F,S>,Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Shape.name_binding(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),
        (n => (Shape.name_vertex(n),{==}),e => (Shape.name_edge(e),{==})),full)))
