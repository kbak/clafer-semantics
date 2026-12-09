import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../span/Span.bend as Raw
import ../ambient/Vertex.bend as Vertex
import ../ambient/Arrow.bend as Arrow
import ../signature/Arity.bend as Arity
import ../signature/Index.bend as Index
import ../bagkeys/Members.bend as Out
import ../coverage/Family.bend as In

# Typed packets retain the complete arity, including an isolated family center.
# An edge contains the original support/key presentation, not its reduction.
# [impl->req~predicate-interpretation~1]
type Edge<-U: Data, -s: Vertex.Code<U>, -t: Vertex.Code<U>> is Data:
  Edge{-H: Data, -I: Data, +span: Raw.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t),H>, +key: Fn.Code<H,I>}

def edge(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, e: Edge<U,s,t>) -> Arrow.Code<U>:
  match e:
    case Edge{H,I,q,k}:
      Arrow.Code{s,t,H,I,q,k}

type Unary<-U: Data> is Data:
  Unary{+source: Vertex.Code<U>, +target: Vertex.Code<U>, +arrow: Edge<U,source,target>}

def unary_vertex(-U: Data, p: Unary<U>, x: Arity.Unary) -> Vertex.Code<U>:
  match p:
    case Unary{s,t,e}:
      match x:
        case Arity.Source{}:
          s
        case Arity.Target{}:
          t

def unary_edge(-U: Data, p: Unary<U>, x: Unit) -> Arrow.Code<U>:
  match p:
    case Unary{s,t,e}:
      edge(U,s,t,e)

def unary_code(-U: Data, +p: Unary<U>) -> Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>:
  Graph.Code{Fn.Code{unary_vertex(U,p)},Fn.Code{unary_edge(U,p)}}

type Opposite<-U: Data> is Data:
  Opposite{+left: Vertex.Code<U>, +right: Vertex.Code<U>, +forward: Edge<U,left,right>, +backward: Edge<U,right,left>}

def opposite_vertex(-U: Data, p: Opposite<U>, x: Arity.Opposite) -> Vertex.Code<U>:
  match p:
    case Opposite{s,t,e,f}:
      match x:
        case Arity.Left{}:
          s
        case Arity.Right{}:
          t

def opposite_edge(-U: Data, p: Opposite<U>, x: Bool) -> Arrow.Code<U>:
  match p:
    case Opposite{s,t,e,f}:
      match x:
        case False{}:
          edge(U,s,t,e)
        case True{}:
          edge(U,t,s,f)

def opposite_code(-U: Data, +p: Opposite<U>) -> Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>:
  Graph.Code{Fn.Code{opposite_vertex(U,p)},Fn.Code{opposite_edge(U,p)}}

type Triangle<-U: Data> is Data:
  Triangle{+first: Vertex.Code<U>, +middle: Vertex.Code<U>, +last: Vertex.Code<U>, +left: Edge<U,first,middle>, +right: Edge<U,middle,last>, +direct: Edge<U,first,last>}

def triangle_vertex(-U: Data, p: Triangle<U>, x: Arity.Triangle) -> Vertex.Code<U>:
  match p:
    case Triangle{a,b,c,l,r,d}:
      match x:
        case Arity.First{}:
          a
        case Arity.Middle{}:
          b
        case Arity.Last{}:
          c

def triangle_edge(-U: Data, p: Triangle<U>, x: Arity.TriangleEdge) -> Arrow.Code<U>:
  match p:
    case Triangle{a,b,c,l,r,d}:
      match x:
        case Arity.FirstArrow{}:
          edge(U,a,b,l)
        case Arity.SecondArrow{}:
          edge(U,b,c,r)
        case Arity.DirectArrow{}:
          edge(U,a,c,d)

def triangle_code(-U: Data, +p: Triangle<U>) -> Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>:
  Graph.Code{Fn.Code{triangle_vertex(U,p)},Fn.Code{triangle_edge(U,p)}}

def Carriers(-U: Data, -N: Data, members: @i: N -> Vertex.Code<U>, i: N) -> Data:
  Vertex.Carrier(U,members(i))

type FanOut<-U: Data, -n: Nat> is Data:
  FanOut{+center: Vertex.Code<U>, -members: @i: Index.At(n) -> Vertex.Code<U>,
         -H: @i: Index.At(n) -> Data, -I: @i: Index.At(n) -> Data,
         +family: Out.Code<Index.At(n),Vertex.Carrier(U,center),Carriers(U,Index.At(n),members),H,I>}

type FanIn<-U: Data, -n: Nat> is Data:
  FanIn{+center: Vertex.Code<U>, -members: @i: Index.At(n) -> Vertex.Code<U>,
        -H: @i: Index.At(n) -> Data, -I: @i: Index.At(n) -> Data,
        +family: In.Code<Index.At(n),Vertex.Carrier(U,center),Carriers(U,Index.At(n),members),H,I>}

def fan_vertex(-U: Data, -N: Data, +center: Vertex.Code<U>, members: @i: N -> Vertex.Code<U>, x: Arity.Fan<N>) -> Vertex.Code<U>:
  match x:
    case Arity.Center{}:
      center
    case Arity.Member{i}:
      members(i)

def fan_out_code(-U: Data, -n: Nat, p: FanOut<U,n>) -> Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>:
  match p:
    case FanOut{center,members,H,I,family}:
      Graph.Code{Fn.Code{fan_vertex(U,Index.At(n),center,members)},
        Fn.Code{i => Arrow.Code{center,members(i),H(i),I(i),Out.member(Index.At(n),Vertex.Carrier(U,center),Carriers(U,Index.At(n),members),H,I,family,i),Out.key(Index.At(n),Vertex.Carrier(U,center),Carriers(U,Index.At(n),members),H,I,family,i)}}}

def fan_in_code(-U: Data, -n: Nat, p: FanIn<U,n>) -> Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>:
  match p:
    case FanIn{center,members,H,I,family}:
      Graph.Code{Fn.Code{fan_vertex(U,Index.At(n),center,members)},
        Fn.Code{i => Arrow.Code{members(i),center,H(i),I(i),In.member(Index.At(n),Vertex.Carrier(U,center),Carriers(U,Index.At(n),members),H,I,family,i),In.key(Index.At(n),Vertex.Carrier(U,center),Carriers(U,Index.At(n),members),H,I,family,i)}}}

# Wrapping hidden carriers is exactly the ambient arrow getter representation.
def Boxes(-N: Data, -H: @i: N -> Data, i: N) -> Data:
  Vertex.Box<H(i)>

def wrap_out(-N: Data, -A: Data, -B: @i: N -> Data, -H: @i: N -> Data, -I: @i: N -> Data,
              family: Out.Code<N,A,B,H,I>) -> Out.Code<N,A,B,Boxes(N,H),Boxes(N,I)>:
  match family:
    case Out.Code{s,t,k}:
      Out.Code{i => x => s(i,Vertex.unbox(H(i),x)),i => x => t(i,Vertex.unbox(H(i),x)),i => x => Vertex.Box{k(i,Vertex.unbox(H(i),x))}}

def wrap_in(-N: Data, -B: Data, -A: @i: N -> Data, -H: @i: N -> Data, -I: @i: N -> Data,
             family: In.Code<N,B,A,H,I>) -> In.Code<N,B,A,Boxes(N,H),Boxes(N,I)>:
  match family:
    case In.Code{s,t,k}:
      In.Code{i => x => s(i,Vertex.unbox(H(i),x)),i => x => t(i,Vertex.unbox(H(i),x)),i => x => Vertex.Box{k(i,Vertex.unbox(H(i),x))}}
