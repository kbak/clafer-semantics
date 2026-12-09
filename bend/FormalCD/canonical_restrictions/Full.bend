import Base
import ./KeyPacket.bend as KeyPacket
import ../canonical_arities/Packet.bend as Canonical
import ../disciplines/ArityPacket.bend as ArityPacket
import ../encoding/Construct.bend as Construct
import ../reification/Extents.bend as Extents
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Arrow.bend as SchemaArrow
import ../metamodel/Bindings.bend as Bindings
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

# Full binding agreement includes the isolated center and both original arrows.
# No semantic admission or model premise is needed for equality of these maps.
# [proof->req~formalcd-metamodel-realization~1]
def key_vertex(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +v: Arity.Fan<Index.At(2n)>) -> Fn.At(Arity.Fan<Index.At(2n)>,Vertex.Code<Tags.Object<V,E,F,S>>,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))),v,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Bindings.key_vertex(v))):
  match v:
    case Arity.Center{}: {==}
    case Arity.Member{i}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{k}: Index.absurd(Fn.At(Arity.Fan<Index.At(2n)>,Vertex.Code<Tags.Object<V,E,F,S>>,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))),v,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Bindings.key_vertex(v))),Index.empty(k))

# [proof->req~formalcd-metamodel-realization~1]
def key_edge(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +i: Index.At(2n)) -> Fn.At(Index.At(2n),Arrow.Code<Tags.Object<V,E,F,S>>,Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))),i,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Bindings.key_edge(i))):
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd(Fn.At(Index.At(2n),Arrow.Code<Tags.Object<V,E,F,S>>,Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))),i,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Bindings.key_edge(i))),Index.empty(k))

# SoSyM Figure 21c: this is the actual key declaration's whole translated map.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-formula-identity~1]
def key_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.key(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  Graph.sym(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.key(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))),
    (v => key_vertex(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,v),i => key_edge(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,i)))

# The args-total packet retains its complete unary binding and original edge.
def args_packet(-U: Data, p: ArityPacket.Code<U>) -> Packet.Unary<U>:
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,args,pred}:
      Packet.Unary{formulas,maps,args}

# [proof->req~formalcd-metamodel-realization~1]
def args_vertex(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +v: Arity.Unary) -> Fn.At(Arity.Unary,Vertex.Code<Tags.Object<V,E,F,S>>,Graph.vertex_code(Arity.Unary,Unit,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.unary_code(Tags.Object<V,E,F,S>,args_packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))),v,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,SchemaArrow.endpoint(Shape.Node,Shape.Edge,Shape.source,Shape.target,Shape.Args{},v))):
  match v:
    case Arity.Source{}: {==}
    case Arity.Target{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def args_edge(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +i: Unit) -> Fn.At(Unit,Arrow.Code<Tags.Object<V,E,F,S>>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.unary_code(Tags.Object<V,E,F,S>,args_packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))),i,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{})):
  match i:
    case Unit{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-formula-identity~1]
def args_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Graph.Same(Arity.Unary,Unit,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.unary_code(Tags.Object<V,E,F,S>,args_packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))),Graph.compose(Arity.Unary,Unit,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,SchemaArrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{}),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  Graph.sym(Arity.Unary,Unit,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Graph.compose(Arity.Unary,Unit,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,SchemaArrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{}),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Packet.unary_code(Tags.Object<V,E,F,S>,args_packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))),
    (v => args_vertex(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,v),i => args_edge(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,i)))
