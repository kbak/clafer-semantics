import Base
import ../canonical_restrictions/KeyPacket.bend as KeyPacket
import ../disciplines/ArityPacket.bend as ArityPacket
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

# Full fan-out observations retain the common center and both original arrows.
# [proof->req~predicate-interpretation~1]
def vertex_at(-U: Data, +p: ArityPacket.Code<U>, +v: Arity.Fan<Index.At(2n)>) ->
    Fn.At(Arity.Fan<Index.At(2n)>,Vertex.Code<U>,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,2n,KeyPacket.packet(U,p))),v,ArityPacket.vertex(U,p,KeyPacket.vertex(v))):
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,args,ak},Packet.Edge{K,J,pred,pk}}:
      Equal.sym(Vertex.Code<U>,KeyPacket.vertex_value(U,p,v),ArityPacket.vertex(U,p,KeyPacket.vertex(v)),KeyPacket.vertex_exact(U,p,v))

def edge_source(-U: Data, +formulas: Vertex.Code<U>, +symbols: Vertex.Code<U>, +maps: Vertex.Code<U>, +classes: Vertex.Code<U>,
    +so: Packet.Edge<U,maps,classes>, +ta: Packet.Edge<U,maps,classes>, -H: Data, -I: Data, -K: Data, -J: Data,
    -s: H -> Vertex.Carrier(U,formulas), -t: H -> Vertex.Carrier(U,maps), -k: H -> I,
    -u: K -> Vertex.Carrier(U,formulas), -v: K -> Vertex.Carrier(U,symbols), -l: K -> J, +i: Index.At(2n)) ->
    {Arrow.source(U,ArityPacket.edge(U,ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{k}},Packet.Edge{K,J,Raw.Code{Fn.Code{u},Fn.Code{v}},Fn.Code{l}}},KeyPacket.edge(i))) == KeyPacket.vertex_value(U,ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{k}},Packet.Edge{K,J,Raw.Code{Fn.Code{u},Fn.Code{v}},Fn.Code{l}}},Arity.Center{}) : Vertex.Code<U>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}: {==}

def edge_target(-U: Data, +formulas: Vertex.Code<U>, +symbols: Vertex.Code<U>, +maps: Vertex.Code<U>, +classes: Vertex.Code<U>,
    +so: Packet.Edge<U,maps,classes>, +ta: Packet.Edge<U,maps,classes>, -H: Data, -I: Data, -K: Data, -J: Data,
    -s: H -> Vertex.Carrier(U,formulas), -t: H -> Vertex.Carrier(U,maps), -k: H -> I,
    -u: K -> Vertex.Carrier(U,formulas), -v: K -> Vertex.Carrier(U,symbols), -l: K -> J, +i: Index.At(2n)) ->
    {Arrow.target(U,ArityPacket.edge(U,ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{k}},Packet.Edge{K,J,Raw.Code{Fn.Code{u},Fn.Code{v}},Fn.Code{l}}},KeyPacket.edge(i))) == KeyPacket.vertex_value(U,ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{k}},Packet.Edge{K,J,Raw.Code{Fn.Code{u},Fn.Code{v}},Fn.Code{l}}},Arity.Member{i}) : Vertex.Code<U>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}: {==}

# [proof->req~predicate-interpretation~1]
def map_valid(-U: Data, +p: ArityPacket.Code<U>) ->
    Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_out(2n),Ambient.shape(U),Packet.fan_out_code(U,2n,KeyPacket.packet(U,p))):
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{k}},Packet.Edge{K,J,Raw.Code{Fn.Code{u},Fn.Code{v}},Fn.Code{l}}}:
      (v => (ArityPacket.vertex(U,p,KeyPacket.vertex(v)),vertex_at(U,p,v)),i => (ArityPacket.edge(U,p,KeyPacket.edge(i)),(KeyPacket.edge_at(U,formulas,symbols,maps,classes,so,ta,H,I,K,J,s,t,k,u,v,l,i),(edge_source(U,formulas,symbols,maps,classes,so,ta,H,I,K,J,s,t,k,u,v,l,i),edge_target(U,formulas,symbols,maps,classes,so,ta,H,I,K,J,s,t,k,u,v,l,i)))))

# [proof->req~predicate-interpretation~1]
def admitted(-U: Data, +p: ArityPacket.Code<U>, admission: ArityPacket.Admitted(U,p)) ->
    Ambient.Valid(U,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_out(2n),Packet.fan_out_code(U,2n,KeyPacket.packet(U,p))):
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{k}},Packet.Edge{K,J,Raw.Code{Fn.Code{u},Fn.Code{v}},Fn.Code{l}}}:
      match admission:
        case (vertices,edges):
          (map_valid(U,p),(v => (ArityPacket.vertex(U,p,KeyPacket.vertex(v)),(vertex_at(U,p,v),vertices(KeyPacket.vertex(v)))),i => (ArityPacket.edge(U,p,KeyPacket.edge(i)),(KeyPacket.edge_at(U,formulas,symbols,maps,classes,so,ta,H,I,K,J,s,t,k,u,v,l,i),edges(KeyPacket.edge(i))))))
