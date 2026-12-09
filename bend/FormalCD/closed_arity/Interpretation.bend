import Base
import ./Context.bend as Context
import ./Name.bend as NameMeaning
import ./Meaning.bend as ArityMeaning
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
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Ambient
import ./Builtin.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity

# Only the two explicit disciplines extend the delivered concrete interpretation.
# Arity witnesses retain the fixed canonical descriptor or checked missing data.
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

# Extensionality composes the unchanged full-binding equality envelopes.
# [impl->req~formalcd-metamodel-disciplines~1]
# [impl->req~dpgraph-interpretation~1]
def interpretation(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                   -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                   +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>) ->
    Semantics.Interpretation<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Vertex.Code<U>,Arrow.Code<U>>:
  Extension.interpretation(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vertex.Code<U>,Arrow.Code<U>,Ambient.shape(U),Ambient.shape_valid(U),
    Concrete.Meaning(U),extra(U,Id,S,A,R,V,E,arity,target,registry,context),Concrete.respects(U),extra_respects(U,Id,S,A,R,V,E,arity,target,registry,context))

# [proof->req~dpgraph-interpretation~1]
def respects(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
             +registry: Registry.Registry<Id>, +context: Context.Code<U,Id,S,A,R,V,E>) ->
    Diagram.Extensional(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Vertex.Code<U>,Arrow.Code<U>,meaning(U,Id,S,A,R,V,E,arity,target,registry,context)):
  Extension.meaning_respects(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),extra(U,Id,S,A,R,V,E,arity,target,registry,context),Concrete.respects(U),extra_respects(U,Id,S,A,R,V,E,arity,target,registry,context))
