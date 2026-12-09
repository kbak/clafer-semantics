import Base
import ./Projection.bend as Projection
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding
import ../../DPGraph/interpretation/Witness.bend as Witness

# The admitted view is retained together with the unchanged meaning of its
# fixed raw projection. No arbitrary generic meaning is made iso-invariant.
def Primitive(-U: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),Vertex.Code<U>,RawArrow.Code<U>> -> Type,
    p: S,binding: Graph.Code<A(p),R(p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Binding.Valid(U,A(p),R(p),arity(p),binding) & P(p,Projection.binding(U,A(p),R(p),binding))

# [impl->req~formalcd-metamodel-disciplines~1]
def Meaning(-U: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),Vertex.Code<U>,RawArrow.Code<U>> -> Type,
    p: S,binding: Graph.Code<A(p),R(p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Witness.Evidence<S,A,R,Vertex.Code<U>,Arrow.Code<U>,Primitive(U,S,A,R,arity,P),p,binding>

# [proof->req~formalcd-metamodel-disciplines~1]
def introduce(-U: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),Vertex.Code<U>,RawArrow.Code<U>> -> Type,
    +p: S,+binding: Graph.Code<A(p),R(p),Vertex.Code<U>,Arrow.Code<U>>,
    admitted: Binding.Valid(U,A(p),R(p),arity(p),binding),proof: P(p,Projection.binding(U,A(p),R(p),binding))) -> Meaning(U,S,A,R,arity,P,p,binding):
  Witness.introduce(S,A,R,Vertex.Code<U>,Arrow.Code<U>,Primitive(U,S,A,R,arity,P),p,binding,(admitted,proof))

# [proof->req~dpgraph-interpretation~1]
def transport(-U: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),Vertex.Code<U>,RawArrow.Code<U>> -> Type,
    +p: S,+binding: Graph.Code<A(p),R(p),Vertex.Code<U>,Arrow.Code<U>>,+next: Graph.Code<A(p),R(p),Vertex.Code<U>,Arrow.Code<U>>,
    same: Graph.Same(A(p),R(p),Vertex.Code<U>,Arrow.Code<U>,binding,next),proof: Meaning(U,S,A,R,arity,P,p,binding)) -> Meaning(U,S,A,R,arity,P,p,next):
  Witness.transport(S,A,R,Vertex.Code<U>,Arrow.Code<U>,Primitive(U,S,A,R,arity,P),p,binding,next,same,proof)

# [proof->req~dpgraph-interpretation~1]
def respects(-U: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),Vertex.Code<U>,RawArrow.Code<U>> -> Type) ->
    Diagram.Extensional(S,A,R,Vertex.Code<U>,Arrow.Code<U>,Meaning(U,S,A,R,arity,P)):
  Witness.respects(S,A,R,Vertex.Code<U>,Arrow.Code<U>,Primitive(U,S,A,R,arity,P))

# Direct reflection retains exactly the actual projected query binding.
# [proof->req~formalcd-metamodel-disciplines~1]
def raw(-U: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),Vertex.Code<U>,RawArrow.Code<U>> -> Type,
    extensional: Diagram.Extensional(S,A,R,Vertex.Code<U>,RawArrow.Code<U>,P),
    +p: S,+binding: Graph.Code<A(p),R(p),Vertex.Code<U>,Arrow.Code<U>>,
    proof: Meaning(U,S,A,R,arity,P,p,binding)) -> P(p,Projection.binding(U,A(p),R(p),binding)):
  match proof:
    case Witness.Evidence{diagram,(admitted,primitive),same}:
      extensional(p,Projection.binding(U,A(p),R(p),diagram),Projection.binding(U,A(p),R(p),binding),Projection.same(U,A(p),R(p),diagram,binding,same),primitive)
