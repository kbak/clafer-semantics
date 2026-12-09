import Base
import ./Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Edge

# Full endpoint-coherent descriptions retain original support and key carriers.
# [impl->req~formalcd-vc-semantics~1]
type Code<-U: Data> is Data:
  Code{+comp: Vertex.Code<U>, +ecu: Vertex.Code<U>, +display: Vertex.Code<U>, +integers: Vertex.Code<U>,
       +server: Edge.Edge<U,display,ecu>, +i1: Edge.Edge<U,ecu,comp>,
       +i2: Edge.Edge<U,display,comp>, +version: Edge.Edge<U,comp,integers>}

def vertex(-U: Data, p: Code<U>, n: Shape.Node) -> Vertex.Code<U>:
  match p:
    case Code{comp,ecu,display,integers,server,i1,i2,version}:
      match n:
        case Shape.Comp{}: comp
        case Shape.ECU{}: ecu
        case Shape.Display{}: display
        case Shape.Int{}: integers

def edge(-U: Data, p: Code<U>, e: Shape.Edge) -> Arrow.Code<U>:
  match p:
    case Code{comp,ecu,display,integers,server,i1,i2,version}:
      match e:
        case Shape.Server{}: Edge.edge(U,display,ecu,server)
        case Shape.I1{}: Edge.edge(U,ecu,comp,i1)
        case Shape.I2{}: Edge.edge(U,display,comp,i2)
        case Shape.Version{}: Edge.edge(U,comp,integers,version)

def binding(-U: Data, +p: Code<U>) -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>:
  Graph.Code{Fn.Code{vertex(U,p)},Fn.Code{edge(U,p)}}

def edge_source(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +e: Edge.Edge<U,s,t>) -> {Arrow.source(U,Edge.edge(U,s,t,e)) == s : Vertex.Code<U>}:
  match e:
    case Edge.Edge{H,I,q,key}: {==}

def edge_target(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +e: Edge.Edge<U,s,t>) -> {Arrow.target(U,Edge.edge(U,s,t,e)) == t : Vertex.Code<U>}:
  match e:
    case Edge.Edge{H,I,q,key}: {==}

def source_law(-U: Data, +p: Code<U>, +e: Shape.Edge) ->
  {Arrow.source(U,edge(U,p,e)) == vertex(U,p,Shape.source(e)) : Vertex.Code<U>}:
  match p:
    case Code{comp,ecu,display,integers,server,i1,i2,version}:
      match e:
        case Shape.Server{}: edge_source(U,display,ecu,server)
        case Shape.I1{}: edge_source(U,ecu,comp,i1)
        case Shape.I2{}: edge_source(U,display,comp,i2)
        case Shape.Version{}: edge_source(U,comp,integers,version)

def target_law(-U: Data, +p: Code<U>, +e: Shape.Edge) ->
  {Arrow.target(U,edge(U,p,e)) == vertex(U,p,Shape.target(e)) : Vertex.Code<U>}:
  match p:
    case Code{comp,ecu,display,integers,server,i1,i2,version}:
      match e:
        case Shape.Server{}: edge_target(U,display,ecu,server)
        case Shape.I1{}: edge_target(U,ecu,comp,i1)
        case Shape.I2{}: edge_target(U,display,comp,i2)
        case Shape.Version{}: edge_target(U,comp,integers,version)

# [proof->req~formalcd-vc-semantics~1]
def valid(-U: Data, +p: Code<U>) -> Graph.Valid(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.shape(),Ambient.shape(U),binding(U,p)):
  (n => (vertex(U,p,n),{==}),e => (edge(U,p,e),({==},(source_law(U,p,e),target_law(U,p,e)))))

def Admitted(-U: Data, +p: Code<U>) -> Type:
  (@+n: Shape.Node -> Vertex.Valid(U,vertex(U,p,n))) & (@+e: Shape.Edge -> Arrow.Valid(U,edge(U,p,e)))

# [proof->req~formalcd-vc-semantics~1]
def admitted(-U: Data, +p: Code<U>, proof: Admitted(U,p)) -> Ambient.Valid(U,Shape.Node,Shape.Edge,Shape.shape(),binding(U,p)):
  match proof:
    case (vertices,edges):
      (valid(U,p),(n => (vertex(U,p,n),({==},vertices(n))),e => (edge(U,p,e),({==},edges(e)))))
