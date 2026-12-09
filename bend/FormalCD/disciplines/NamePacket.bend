import Base
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/interpretation/Packet.bend as Packet

# The complete accepted name arity, with shared endpoint carriers and original links.
# [impl->req~formalcd-metamodel-disciplines~1]
type Code<-U: Data> is Data:
  Code{+classifier: Vertex.Code<U>,
       +classes: Vertex.Code<U>,
       +maps: Vertex.Code<U>,
       +inclusions: Vertex.Code<U>,
       +predefined: Vertex.Code<U>,
       +singletons: Vertex.Code<U>,
       +domains: Vertex.Code<U>,
       +strings: Vertex.Code<U>,
       +reserved: Vertex.Code<U>,
       +reserved_in: Packet.Edge<U,reserved,strings>,
       +class_in: Packet.Edge<U,classes,classifier>,
       +map_in: Packet.Edge<U,maps,classifier>,
       +predef_in: Packet.Edge<U,predefined,classes>,
       +sing_in: Packet.Edge<U,singletons,predefined>,
       +dom_in: Packet.Edge<U,domains,predefined>,
       +incl_in: Packet.Edge<U,inclusions,maps>,
       +names: Packet.Edge<U,classifier,strings>,
       +predef_names: Packet.Edge<U,predefined,reserved>}

def vertex(-U: Data, p: Code<U>, x: Shape.NameNode) -> Vertex.Code<U>:
  match p:
    case Code{classifier,classes,maps,inclusions,predefined,singletons,domains,strings,reserved,reserved_in,class_in,map_in,predef_in,sing_in,dom_in,incl_in,names,predef_names}:
      match x:
        case Shape.NClassifier{}: classifier
        case Shape.NClass{}: classes
        case Shape.NMap{}: maps
        case Shape.NIncl{}: inclusions
        case Shape.NPredef{}: predefined
        case Shape.NSing{}: singletons
        case Shape.NDom{}: domains
        case Shape.NStringClass{}: strings
        case Shape.NPredefStr{}: reserved

def edge(-U: Data, p: Code<U>, x: Shape.NameEdge) -> Arrow.Code<U>:
  match p:
    case Code{classifier,classes,maps,inclusions,predefined,singletons,domains,strings,reserved,reserved_in,class_in,map_in,predef_in,sing_in,dom_in,incl_in,names,predef_names}:
      match x:
        case Shape.NPredefStrIn{}: Packet.edge(U,reserved,strings,reserved_in)
        case Shape.NClassIn{}: Packet.edge(U,classes,classifier,class_in)
        case Shape.NMapIn{}: Packet.edge(U,maps,classifier,map_in)
        case Shape.NPredefIn{}: Packet.edge(U,predefined,classes,predef_in)
        case Shape.NSingIn{}: Packet.edge(U,singletons,predefined,sing_in)
        case Shape.NDomIn{}: Packet.edge(U,domains,predefined,dom_in)
        case Shape.NInclIn{}: Packet.edge(U,inclusions,maps,incl_in)
        case Shape.NName{}: Packet.edge(U,classifier,strings,names)
        case Shape.NPredefName{}: Packet.edge(U,predefined,reserved,predef_names)

def code(-U: Data, +p: Code<U>) -> Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>:
  Graph.Code{Fn.Code{vertex(U,p)},Fn.Code{edge(U,p)}}

def edge_source(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, e: Packet.Edge<U,s,t>) ->
    {Arrow.source(U,Packet.edge(U,s,t,e)) == s : Vertex.Code<U>}:
  match e:
    case Packet.Edge{H,I,q,k}: {==}

def edge_target(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, e: Packet.Edge<U,s,t>) ->
    {Arrow.target(U,Packet.edge(U,s,t,e)) == t : Vertex.Code<U>}:
  match e:
    case Packet.Edge{H,I,q,k}: {==}

def source_law(-U: Data, +p: Code<U>, +e: Shape.NameEdge) ->
    {Arrow.source(U,edge(U,p,e)) == vertex(U,p,Shape.name_source(e)) : Vertex.Code<U>}:
  match p:
    case Code{classifier,classes,maps,inclusions,predefined,singletons,domains,strings,reserved,reserved_in,class_in,map_in,predef_in,sing_in,dom_in,incl_in,names,predef_names}:
      match e:
        case Shape.NPredefStrIn{}:
          edge_source(U,reserved,strings,reserved_in)
        case Shape.NClassIn{}:
          edge_source(U,classes,classifier,class_in)
        case Shape.NMapIn{}:
          edge_source(U,maps,classifier,map_in)
        case Shape.NPredefIn{}:
          edge_source(U,predefined,classes,predef_in)
        case Shape.NSingIn{}:
          edge_source(U,singletons,predefined,sing_in)
        case Shape.NDomIn{}:
          edge_source(U,domains,predefined,dom_in)
        case Shape.NInclIn{}:
          edge_source(U,inclusions,maps,incl_in)
        case Shape.NName{}:
          edge_source(U,classifier,strings,names)
        case Shape.NPredefName{}:
          edge_source(U,predefined,reserved,predef_names)

def target_law(-U: Data, +p: Code<U>, +e: Shape.NameEdge) ->
    {Arrow.target(U,edge(U,p,e)) == vertex(U,p,Shape.name_target(e)) : Vertex.Code<U>}:
  match p:
    case Code{classifier,classes,maps,inclusions,predefined,singletons,domains,strings,reserved,reserved_in,class_in,map_in,predef_in,sing_in,dom_in,incl_in,names,predef_names}:
      match e:
        case Shape.NPredefStrIn{}:
          edge_target(U,reserved,strings,reserved_in)
        case Shape.NClassIn{}:
          edge_target(U,classes,classifier,class_in)
        case Shape.NMapIn{}:
          edge_target(U,maps,classifier,map_in)
        case Shape.NPredefIn{}:
          edge_target(U,predefined,classes,predef_in)
        case Shape.NSingIn{}:
          edge_target(U,singletons,predefined,sing_in)
        case Shape.NDomIn{}:
          edge_target(U,domains,predefined,dom_in)
        case Shape.NInclIn{}:
          edge_target(U,inclusions,maps,incl_in)
        case Shape.NName{}:
          edge_target(U,classifier,strings,names)
        case Shape.NPredefName{}:
          edge_target(U,predefined,reserved,predef_names)

# The full map includes every vertex, independently of incident edges.
# [proof->req~formalcd-metamodel-disciplines~1]
def valid(-U: Data, +p: Code<U>) ->
    Graph.Valid(Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>,Shape.name_shape(),
      Graph.Shape{Fn.Code{Arrow.source(U)},Fn.Code{Arrow.target(U)}},code(U,p)):
  (v => (vertex(U,p,v),{==}),e => (edge(U,p,e),({==},(source_law(U,p,e),target_law(U,p,e)))))
