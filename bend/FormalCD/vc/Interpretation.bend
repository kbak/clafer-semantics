import Base
import ./Vocabulary.bend as Vocabulary
import ./Meaning.bend as Meaning
import ./Shape.bend as Shape
import ../integer/Realization.bend as Realization
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Meaning.bend as Restriction
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity

def extra(-U: Data, +r: Realization.Code<U>, p: Vocabulary.Extra,
  binding: Graph.Code<Vocabulary.vertices(p),Vocabulary.edges(p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Meaning.Meaning(U,r,binding)

def extra_respects(-U: Data, +r: Realization.Code<U>) -> Diagram.Extensional(Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vertex.Code<U>,Arrow.Code<U>,extra(U,r)):
  p => binding => next => same => proof => Meaning.transport(U,r,binding,next,same,proof)

# [impl->req~formalcd-vc-semantics~1]
def meaning(-U: Data, +r: Realization.Code<U>, p: Vocabulary.Symbol(),
  binding: Graph.Code<Extension.vertices(Vocabulary.Extra,Vocabulary.vertices,p),Extension.edges(Vocabulary.Extra,Vocabulary.edges,p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Extension.meaning(Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),extra(U,r),p,binding)

# The realization is admitted independently of the model and its VC truth.
# [impl->req~formalcd-vc-semantics~1]
def interpretation(-U: Data, +r: Realization.Code<U>, valid: Realization.Valid(U,r)) ->
  Semantics.Interpretation<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Vertex.Code<U>,Arrow.Code<U>>:
  Extension.interpretation(Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vertex.Code<U>,Arrow.Code<U>,Ambient.shape(U),Ambient.shape_valid(U),Concrete.Meaning(U),extra(U,r),Concrete.respects(U),extra_respects(U,r))

# [proof->req~formalcd-signature-extension~1]
def builtin_forward(-U: Data, +r: Realization.Code<U>, +p: Builtin.Symbol, +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
  proof: meaning(U,r,Inl{p},binding)) -> Concrete.Meaning(U,p,binding): proof

# [proof->req~formalcd-signature-extension~1]
def builtin_backward(-U: Data, +r: Realization.Code<U>, +p: Builtin.Symbol, +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
  proof: Concrete.Meaning(U,p,binding)) -> meaning(U,r,Inl{p},binding): proof

# [proof->req~formalcd-signature-extension~1]
def restricted_forward(-U: Data, +r: Realization.Code<U>, +p: Builtin.Symbol, +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
  proof: Restriction.Restricted<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Extension.include(Vocabulary.Extra),Vertex.Code<U>,Arrow.Code<U>,Vocabulary.code(),meaning(U,r),p,binding>) -> Concrete.Meaning(U,p,binding):
  match proof:
    case Restriction.Restricted{sat}:
      Concrete.respects(U)(p,
        Graph.compose(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,Graph.identity(Arity.vertices(p),Arity.edges(p)),binding),binding,
        Graph.identity_left(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,binding),sat)

# [proof->req~formalcd-signature-extension~1]
def restricted_backward(-U: Data, +r: Realization.Code<U>, +p: Builtin.Symbol, +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
  proof: Concrete.Meaning(U,p,binding)) -> Restriction.Restricted<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Extension.include(Vocabulary.Extra),Vertex.Code<U>,Arrow.Code<U>,Vocabulary.code(),meaning(U,r),p,binding>:
  Restriction.Restricted{Concrete.respects(U)(p,binding,
    Graph.compose(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,Graph.identity(Arity.vertices(p),Arity.edges(p)),binding),
    Graph.sym(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,
      Graph.compose(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,Graph.identity(Arity.vertices(p),Arity.edges(p)),binding),binding,
      Graph.identity_left(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,binding)),proof)}

# [proof->req~formalcd-vc-semantics~1]
def satisfies_forward(-U: Data, -V: Data, -E: Data, +r: Realization.Code<U>, +binding: Graph.Code<Shape.Node,Shape.Edge,V,E>, +model: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
  proof: Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),V,E,Vertex.Code<U>,Arrow.Code<U>,meaning(U,r),Inr{Vocabulary.VC{}},binding,model)) ->
  Meaning.Meaning(U,r,Graph.compose(Shape.Node,Shape.Edge,V,E,Vertex.Code<U>,Arrow.Code<U>,binding,model)): proof

# [proof->req~formalcd-vc-semantics~1]
def satisfies_backward(-U: Data, -V: Data, -E: Data, +r: Realization.Code<U>, +binding: Graph.Code<Shape.Node,Shape.Edge,V,E>, +model: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
  proof: Meaning.Meaning(U,r,Graph.compose(Shape.Node,Shape.Edge,V,E,Vertex.Code<U>,Arrow.Code<U>,binding,model))) ->
  Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),V,E,Vertex.Code<U>,Arrow.Code<U>,meaning(U,r),Inr{Vocabulary.VC{}},binding,model): proof
