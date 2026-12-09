import Base
import ./FiberContext.bend as Context
import ./NameMeaning.bend as NameMeaning
import ./FiberArityMeaning.bend as ArityMeaning
import ../structure/Metadata.bend as Registry
import ../metamodel/Shape.bend as Shape
import ../metamodel/Bindings.bend as Bindings
import ../../DPGraph/signature/Index.bend as Index
import ../metamodel/Vocabulary.bend as Vocabulary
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

# Only the two explicit disciplines extend the delivered concrete interpretation.
# Every ad witness retains the descriptor selected by this fixed context.
# [impl->req~formalcd-metamodel-disciplines~1]
def extra(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
          -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
          +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
          p: Vocabulary.Discipline, binding: Graph.Code<Vocabulary.extra_vertices(p),Vocabulary.extra_edges(p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  match p:
    case Vocabulary.Nd{}: NameMeaning.Meaning(U,Id,Context.names(U,Id,S,A,R,V,E,context),registry,binding)
    case Vocabulary.Ad{}: ArityMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,context,binding)

def extra_transport(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                    -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                    +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>, +p: Vocabulary.Discipline,
                    +binding: Graph.Code<Vocabulary.extra_vertices(p),Vocabulary.extra_edges(p),Vertex.Code<U>,Arrow.Code<U>>,
                    +next: Graph.Code<Vocabulary.extra_vertices(p),Vocabulary.extra_edges(p),Vertex.Code<U>,Arrow.Code<U>>,
                    same: Graph.Same(Vocabulary.extra_vertices(p),Vocabulary.extra_edges(p),Vertex.Code<U>,Arrow.Code<U>,binding,next),
                    proof: extra(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding)) -> extra(U,Id,S,A,R,V,E,arity,target,registry,context,p,next):
  match p:
    case Vocabulary.Nd{}: NameMeaning.transport(U,Id,Context.names(U,Id,S,A,R,V,E,context),registry,binding,next,same,proof)
    case Vocabulary.Ad{}: ArityMeaning.transport(U,Id,S,A,R,V,E,arity,target,context,binding,next,same,proof)

def extra_respects(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                   -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                   +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>) ->
    Diagram.Extensional(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vertex.Code<U>,Arrow.Code<U>,extra(U,Id,S,A,R,V,E,arity,target,registry,context)):
  p => binding => next => same => proof => extra_transport(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding,next,same,proof)

# [impl->req~formalcd-metamodel-disciplines~1]
def meaning(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
            +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
            p: Vocabulary.Symbol(), binding: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices,p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges,p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Extension.meaning(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),extra(U,Id,S,A,R,V,E,arity,target,registry,context),p,binding)

# Extensionality composes the unchanged meaning envelopes. It does not query
# the fixed selector globally or infer a live selector from local alignment.
# [impl->req~formalcd-metamodel-disciplines~1]
# [impl->req~dpgraph-interpretation~1]
def interpretation(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                   -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                   +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>) ->
    Semantics.Interpretation<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Vertex.Code<U>,Arrow.Code<U>>:
  Extension.interpretation(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vertex.Code<U>,Arrow.Code<U>,Ambient.shape(U),Ambient.shape_valid(U),
    Concrete.Meaning(U),extra(U,Id,S,A,R,V,E,arity,target,registry,context),Concrete.respects(U),extra_respects(U,Id,S,A,R,V,E,arity,target,registry,context))

# [proof->req~formalcd-signature-extension~1]
def builtin_forward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                    -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                    +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
                    +p: Builtin.Symbol, +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
                    proof: meaning(U,Id,S,A,R,V,E,arity,target,registry,context,Inl{p},binding)) -> Concrete.Meaning(U,p,binding):
  proof

# [proof->req~formalcd-signature-extension~1]
def builtin_backward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                     -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                     +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
                     +p: Builtin.Symbol, +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
                     proof: Concrete.Meaning(U,p,binding)) -> meaning(U,Id,S,A,R,V,E,arity,target,registry,context,Inl{p},binding):
  proof

# Restriction includes the actual vocabulary arity projection and its unit law.
# [proof->req~formalcd-signature-extension~1]
def restricted_forward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                       -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                       +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
                       +p: Builtin.Symbol, +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
                       proof: Restriction.Restricted<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.include(Vocabulary.Discipline),Vertex.Code<U>,Arrow.Code<U>,Vocabulary.code(),meaning(U,Id,S,A,R,V,E,arity,target,registry,context),p,binding>) ->
    Concrete.Meaning(U,p,binding):
  match proof:
    case Restriction.Restricted{sat}:
      Concrete.respects(U)(p,
        Graph.compose(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,Graph.identity(Arity.vertices(p),Arity.edges(p)),binding),binding,
        Graph.identity_left(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,binding),sat)

# [proof->req~formalcd-signature-extension~1]
def restricted_backward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                        -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                        +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
                        +p: Builtin.Symbol, +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>,
                        proof: Concrete.Meaning(U,p,binding)) ->
    Restriction.Restricted<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.include(Vocabulary.Discipline),Vertex.Code<U>,Arrow.Code<U>,Vocabulary.code(),meaning(U,Id,S,A,R,V,E,arity,target,registry,context),p,binding>:
  Restriction.Restricted{Concrete.respects(U)(p,binding,
    Graph.compose(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,Graph.identity(Arity.vertices(p),Arity.edges(p)),binding),
    Graph.sym(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,
      Graph.compose(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,Graph.identity(Arity.vertices(p),Arity.edges(p)),binding),binding,
      Graph.identity_left(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,binding)),proof)}

# [proof->req~formalcd-metamodel-disciplines~1]
def satisfies_nd_forward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
  -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
  +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
  +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  proof: Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inr{Vocabulary.Nd{}},Shape.name_binding(),model)) ->
  NameMeaning.Meaning(U,Id,Context.names(U,Id,S,A,R,V,E,context),registry,Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.name_binding(),model)):
  proof

# [proof->req~formalcd-metamodel-disciplines~1]
def satisfies_nd_backward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
  -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
  +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
  +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  proof: NameMeaning.Meaning(U,Id,Context.names(U,Id,S,A,R,V,E,context),registry,Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.name_binding(),model))) ->
  Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inr{Vocabulary.Nd{}},Shape.name_binding(),model):
  proof

# [proof->req~formalcd-metamodel-disciplines~1]
def satisfies_ad_forward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
  -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
  +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
  +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  proof: Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inr{Vocabulary.Ad{}},Shape.arity_binding(),model)) ->
  ArityMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,context,Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),model)):
  proof

# [proof->req~formalcd-metamodel-disciplines~1]
def satisfies_ad_backward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
  -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
  +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
  +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  proof: ArityMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,context,Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),model))) ->
  Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inr{Vocabulary.Ad{}},Shape.arity_binding(),model):
  proof

# [proof->req~formalcd-metamodel-disciplines~1]
def satisfies_literal_key_forward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
  -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
  +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
  +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  proof: Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inl{Builtin.KeyFamily{2n}},Bindings.key(),model)) ->
  Concrete.Meaning(U,Builtin.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Bindings.key(),model)):
  proof

# [proof->req~formalcd-metamodel-disciplines~1]
def satisfies_literal_key_backward(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
  -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
  +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>,
  +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  proof: Concrete.Meaning(U,Builtin.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Bindings.key(),model))) ->
  Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inl{Builtin.KeyFamily{2n}},Bindings.key(),model):
  proof

# [proof->req~dpgraph-interpretation~1]
def respects(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
             +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>) ->
    Diagram.Extensional(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Vertex.Code<U>,Arrow.Code<U>,meaning(U,Id,S,A,R,V,E,arity,target,registry,context)):
  Extension.meaning_respects(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),extra(U,Id,S,A,R,V,E,arity,target,registry,context),Concrete.respects(U),extra_respects(U,Id,S,A,R,V,E,arity,target,registry,context))
