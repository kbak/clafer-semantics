import Base
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/family/Family.bend as Family

# The inferred full arity subgraph in SoSyM Figure 21c. These descriptors
# retain original link keys, including distinct links with equal endpoints.
# [impl->req~formalcd-metamodel-disciplines~1]
type Code<-U: Data> is Data:
  Code{+formulas: Vertex.Code<U>, +symbols: Vertex.Code<U>, +maps: Vertex.Code<U>, +classes: Vertex.Code<U>,
       +so: Packet.Edge<U,maps,classes>, +ta: Packet.Edge<U,maps,classes>,
       +args: Packet.Edge<U,formulas,maps>, +pred: Packet.Edge<U,formulas,symbols>}

def vertex(-U: Data, p: Code<U>, n: Shape.ArityNode) -> Vertex.Code<U>:
  match p:
    case Code{f,s,m,c,so,ta,args,pred}:
      match n:
        case Shape.AFormula{}: f
        case Shape.ASignature{}: s
        case Shape.AMap{}: m
        case Shape.AClass{}: c

def edge(-U: Data, p: Code<U>, e: Shape.ArityEdge) -> Arrow.Code<U>:
  match p:
    case Code{f,s,m,c,so,ta,args,pred}:
      match e:
        case Shape.ASo{}: Packet.edge(U,m,c,so)
        case Shape.ATa{}: Packet.edge(U,m,c,ta)
        case Shape.AArgs{}: Packet.edge(U,f,m,args)
        case Shape.APred{}: Packet.edge(U,f,s,pred)

def binding(-U: Data, +p: Code<U>) -> Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>:
  Graph.Code{Fn.Code{vertex(U,p)},Fn.Code{edge(U,p)}}

def edge_source(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +e: Packet.Edge<U,s,t>) ->
    {Arrow.source(U,Packet.edge(U,s,t,e)) == s : Vertex.Code<U>}:
  match e:
    case Packet.Edge{H,I,q,key}: {==}

def edge_target(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +e: Packet.Edge<U,s,t>) ->
    {Arrow.target(U,Packet.edge(U,s,t,e)) == t : Vertex.Code<U>}:
  match e:
    case Packet.Edge{H,I,q,key}: {==}

def edge_span(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +e: Packet.Edge<U,s,t>) ->
    Raw.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t),Arrow.Head(U,Packet.edge(U,s,t,e))>:
  match e:
    case Packet.Edge{H,I,q,key}: Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q)

def source_law(-U: Data, +p: Code<U>, +e: Shape.ArityEdge) ->
    {Arrow.source(U,edge(U,p,e)) == vertex(U,p,Shape.arity_source(e)) : Vertex.Code<U>}:
  match p:
    case Code{f,s,m,c,so,ta,args,pred}:
      match e:
        case Shape.ASo{}: edge_source(U,m,c,so)
        case Shape.ATa{}: edge_source(U,m,c,ta)
        case Shape.AArgs{}: edge_source(U,f,m,args)
        case Shape.APred{}: edge_source(U,f,s,pred)

def target_law(-U: Data, +p: Code<U>, +e: Shape.ArityEdge) ->
    {Arrow.target(U,edge(U,p,e)) == vertex(U,p,Shape.arity_target(e)) : Vertex.Code<U>}:
  match p:
    case Code{f,s,m,c,so,ta,args,pred}:
      match e:
        case Shape.ASo{}: edge_target(U,m,c,so)
        case Shape.ATa{}: edge_target(U,m,c,ta)
        case Shape.AArgs{}: edge_target(U,f,m,args)
        case Shape.APred{}: edge_target(U,f,s,pred)

# [proof->req~formalcd-metamodel-disciplines~1]
def binding_valid(-U: Data, +p: Code<U>) -> Graph.Valid(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_shape(),AmbientBinding.shape(U),binding(U,p)):
  (n => (vertex(U,p,n),{==}),e => (edge(U,p,e),({==},(source_law(U,p,e),target_law(U,p,e)))))

# Admission checks every full vertex and arrow, separately from discipline rules.
def Admitted(-U: Data, +p: Code<U>) -> Type:
  (@+n: Shape.ArityNode -> Vertex.Valid(U,vertex(U,p,n))) & (@+e: Shape.ArityEdge -> Arrow.Valid(U,edge(U,p,e)))

# [proof->req~formalcd-metamodel-disciplines~1]
def admitted_binding(-U: Data, +p: Code<U>, admitted: Admitted(U,p)) -> AmbientBinding.Valid(U,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),binding(U,p)):
  match admitted:
    case (vertices,edges):
      (binding_valid(U,p),(n => (vertex(U,p,n),({==},vertices(n))),e => (edge(U,p,e),({==},edges(e)))))

def Formulas(-U: Data, +p: Code<U>) -> Data:
  Vertex.Carrier(U,vertex(U,p,Shape.AFormula{}))

def Symbols(-U: Data, +p: Code<U>) -> Data:
  Vertex.Carrier(U,vertex(U,p,Shape.ASignature{}))

def Maps(-U: Data, +p: Code<U>) -> Data:
  Vertex.Carrier(U,vertex(U,p,Shape.AMap{}))

def Classes(-U: Data, +p: Code<U>) -> Data:
  Vertex.Carrier(U,vertex(U,p,Shape.AClass{}))

def args_Head(-U: Data, +p: Code<U>) -> Data:
  Arrow.Head(U,edge(U,p,Shape.AArgs{}))

def args_Identity(-U: Data, +p: Code<U>) -> Data:
  Arrow.Identity(U,edge(U,p,Shape.AArgs{}))

def args_span(-U: Data, +p: Code<U>) -> Raw.Code<Formulas(U,p),Maps(U,p),args_Head(U,p)>:
  match p:
    case Code{f,s,m,c,so,ta,args,pred}:
      edge_span(U,f,m,args)

def args_key(-U: Data, +p: Code<U>) -> Fn.Code<args_Head(U,p),args_Identity(U,p)>:
  Arrow.key(U,edge(U,p,Shape.AArgs{}))

def pred_Head(-U: Data, +p: Code<U>) -> Data:
  Arrow.Head(U,edge(U,p,Shape.APred{}))

def pred_Identity(-U: Data, +p: Code<U>) -> Data:
  Arrow.Identity(U,edge(U,p,Shape.APred{}))

def pred_span(-U: Data, +p: Code<U>) -> Raw.Code<Formulas(U,p),Symbols(U,p),pred_Head(U,p)>:
  match p:
    case Code{f,s,m,c,so,ta,args,pred}:
      edge_span(U,f,s,pred)

def pred_key(-U: Data, +p: Code<U>) -> Fn.Code<pred_Head(U,p),pred_Identity(U,p)>:
  Arrow.key(U,edge(U,p,Shape.APred{}))

def so_Head(-U: Data, +p: Code<U>) -> Data:
  Arrow.Head(U,edge(U,p,Shape.ASo{}))

def so_Identity(-U: Data, +p: Code<U>) -> Data:
  Arrow.Identity(U,edge(U,p,Shape.ASo{}))

def so_span(-U: Data, +p: Code<U>) -> Raw.Code<Maps(U,p),Classes(U,p),so_Head(U,p)>:
  match p:
    case Code{f,s,m,c,so,ta,args,pred}:
      edge_span(U,m,c,so)

def so_key(-U: Data, +p: Code<U>) -> Fn.Code<so_Head(U,p),so_Identity(U,p)>:
  Arrow.key(U,edge(U,p,Shape.ASo{}))

def ta_Head(-U: Data, +p: Code<U>) -> Data:
  Arrow.Head(U,edge(U,p,Shape.ATa{}))

def ta_Identity(-U: Data, +p: Code<U>) -> Data:
  Arrow.Identity(U,edge(U,p,Shape.ATa{}))

def ta_span(-U: Data, +p: Code<U>) -> Raw.Code<Maps(U,p),Classes(U,p),ta_Head(U,p)>:
  match p:
    case Code{f,s,m,c,so,ta,args,pred}:
      edge_span(U,m,c,ta)

def ta_key(-U: Data, +p: Code<U>) -> Fn.Code<ta_Head(U,p),ta_Identity(U,p)>:
  Arrow.key(U,edge(U,p,Shape.ATa{}))

def args_Fiber(-U: Data, +p: Code<U>, -f: Formulas(U,p)) -> Data:
  Family.Fiber<Formulas(U,p),Maps(U,p),args_Head(U,p),args_span(U,p),f>

def pred_Fiber(-U: Data, +p: Code<U>, -f: Formulas(U,p)) -> Data:
  Family.Fiber<Formulas(U,p),Symbols(U,p),pred_Head(U,p),pred_span(U,p),f>

