import Base
import ./Pair.bend as Pair
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../disciplines/ArityPacket.bend as ArityPacket
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

# The literal key keeps args first and pred second, with their original support
# and identity maps. No descriptor-selection or admission premise changes it.
# [impl->req~predicate-key~1]
def packet(-U: Data, p: ArityPacket.Code<U>) -> Packet.FanOut<U,2n>:
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,args,ak},Packet.Edge{K,J,pred,pk}}:
      Pair.packet(U,formulas,maps,symbols,H,K,I,J,args,pred,ak,pk)

def member(i: Index.At(2n)) -> Shape.ArityNode:
  match i:
    case Index.ZeroIndex{}: Shape.AMap{}
    case Index.NextIndex{j}: Shape.ASignature{}

def vertex(v: Arity.Fan<Index.At(2n)>) -> Shape.ArityNode:
  match v:
    case Arity.Center{}: Shape.AFormula{}
    case Arity.Member{i}: member(i)

def edge(i: Index.At(2n)) -> Shape.ArityEdge:
  match i:
    case Index.ZeroIndex{}: Shape.AArgs{}
    case Index.NextIndex{j}: Shape.APred{}

def binding() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge>:
  Graph.Code{Fn.Code{vertex},Fn.Code{edge}}

def vertex_value(-U: Data, p: ArityPacket.Code<U>, v: Arity.Fan<Index.At(2n)>) -> Vertex.Code<U>:
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,args,pred}:
      Packet.fan_vertex(U,Index.At(2n),formulas,Pair.member(U,maps,symbols),v)

# [proof->req~formalcd-metamodel-realization~1]
def vertex_exact(-U: Data, +p: ArityPacket.Code<U>, +v: Arity.Fan<Index.At(2n)>) ->
    {vertex_value(U,p,v) == ArityPacket.vertex(U,p,vertex(v)) : Vertex.Code<U>}:
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,args,pred}:
      match v:
        case Arity.Center{}: {==}
        case Arity.Member{i}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: {==}

def edge_at(-U: Data, +formulas: Vertex.Code<U>, +symbols: Vertex.Code<U>, +maps: Vertex.Code<U>, +classes: Vertex.Code<U>,
    +so: Packet.Edge<U,maps,classes>, +ta: Packet.Edge<U,maps,classes>, -H: Data, -I: Data, -K: Data, -J: Data,
    -s: H -> Vertex.Carrier(U,formulas), -t: H -> Vertex.Carrier(U,maps), -k: H -> I,
    -u: K -> Vertex.Carrier(U,formulas), -v: K -> Vertex.Carrier(U,symbols), -l: K -> J, +i: Index.At(2n)) ->
    Fn.At(Index.At(2n),Arrow.Code<U>,
      Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,2n,Pair.packet(U,formulas,maps,symbols,H,K,I,J,Raw.Code{Fn.Code{s},Fn.Code{t}},Raw.Code{Fn.Code{u},Fn.Code{v}},Fn.Code{k},Fn.Code{l}))),i,
      ArityPacket.edge(U,ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{k}},Packet.Edge{K,J,Raw.Code{Fn.Code{u},Fn.Code{v}},Fn.Code{l}}},edge(i))):
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def edge_exact(-U: Data, +p: ArityPacket.Code<U>) ->
    Fn.Same(Index.At(2n),Arrow.Code<U>,Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,2n,packet(U,p))),
      Fn.compose(Index.At(2n),Shape.ArityEdge,Arrow.Code<U>,Fn.Code{edge},Graph.edge_code(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,ArityPacket.binding(U,p)))):
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{k}},Packet.Edge{K,J,Raw.Code{Fn.Code{u},Fn.Code{v}},Fn.Code{l}}}:
      Fn.sym(Index.At(2n),Arrow.Code<U>,
        Fn.compose(Index.At(2n),Shape.ArityEdge,Arrow.Code<U>,Fn.Code{edge},Graph.edge_code(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,ArityPacket.binding(U,p))),
        Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,2n,packet(U,p))),
        i => edge_at(U,formulas,symbols,maps,classes,so,ta,H,I,K,J,s,t,k,u,v,l,i))

# [proof->req~formalcd-metamodel-realization~1]
def binding_exact(-U: Data, +p: ArityPacket.Code<U>) ->
    Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,2n,packet(U,p)),
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,binding(),ArityPacket.binding(U,p))):
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,args,ak},Packet.Edge{K,J,pred,pk}}:
      (v => vertex_exact(U,p,v),edge_exact(U,p))

def Separated(-U: Data, p: ArityPacket.Code<U>) -> Type:
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,args,ak},Packet.Edge{K,J,pred,pk}}:
      Pair.Separated(U,formulas,maps,symbols,H,K,I,J,args,pred,ak,pk)

# This direction accepts separate witnesses of the two actual bag equalities.
# [proof->req~predicate-key~1]
def to_pair(-U: Data, +p: ArityPacket.Code<U>, key: Dispatch.key(U,2n,packet(U,p))) -> Separated(U,p):
  match p:
    case ArityPacket.Code{formulas,symbols,maps,classes,so,ta,Packet.Edge{H,I,args,ak},Packet.Edge{K,J,pred,pk}}:
      Pair.to_pair(U,formulas,maps,symbols,H,K,I,J,args,pred,ak,pk,key)
