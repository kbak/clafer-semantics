import Base
import ./Lifted.bend as Lifted
import ./Projection.bend as Projection
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding

# The original concrete builtin payload is unchanged. Its view is fixed and
# explicitly admitted; correspondence uses only the established builtin laws.
# [impl->req~predicate-interpretation~1]
def Meaning(-U: Data,p: Vocabulary.Symbol,binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Lifted.Meaning(U,Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Concrete.Meaning(U),p,binding)

def introduce(-U: Data,+p: Vocabulary.Symbol,+binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
    admitted: Binding.Valid(U,Arity.vertices(p),Arity.edges(p),Arity.shape(p),binding),proof: Concrete.Meaning(U,p,Projection.binding(U,Arity.vertices(p),Arity.edges(p),binding))) -> Meaning(U,p,binding):
  Lifted.introduce(U,Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Concrete.Meaning(U),p,binding,admitted,proof)

# [proof->req~predicate-interpretation~1]
def raw(-U: Data,+p: Vocabulary.Symbol,+binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
    proof: Meaning(U,p,binding)) -> Concrete.Meaning(U,p,Projection.binding(U,Arity.vertices(p),Arity.edges(p),binding)):
  Lifted.raw(U,Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Concrete.Meaning(U),Concrete.respects(U),p,binding,proof)

def respects(-U: Data) -> Diagram.Extensional(Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,Meaning(U)):
  Lifted.respects(U,Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Concrete.Meaning(U))
