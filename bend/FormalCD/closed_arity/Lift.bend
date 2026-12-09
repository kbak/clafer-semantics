import Base
import ./Projection.bend as Projection
import ./Reference.bend as Reference
import ./Builtin.bend as Builtin
import ./Name.bend as Name
import ../disciplines/NameMeaning.bend as RawName
import ../disciplines/NameContext.bend as NameContext
import ../structure/Metadata.bend as Metadata
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/signature/Arity.bend as Arity

# Lift the unchanged concrete law at the complete projected binding.
# [proof->req~predicate-interpretation~1]
def builtin(-U: Data,-V: Data,-E: Data,+source: Graph.Shape<V,E>,+p: Vocabulary.Symbol,
    +f: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>,
    +view: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,+raw: Graph.Code<V,E,Vertex.Code<U>,RawArrow.Code<U>>,
    valid: Graph.Valid(Arity.vertices(p),Arity.edges(p),V,E,Arity.shape(p),source,f),
    live: Graph.Realizes(Arity.vertices(p),Arity.edges(p),V,E,f),observe: Graph.Realizes(Arity.vertices(p),Arity.edges(p),V,E,f),
    admitted: Binding.Valid(U,V,E,source,view),exact: Graph.Same(V,E,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,V,E,view),raw),
    proof: Concrete.Meaning(U,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,RawArrow.Code<U>,f,raw))) ->
    Builtin.Meaning(U,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,f,view)):
  Builtin.introduce(U,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,f,view),
    Reference.restrict_valid(U,Arity.vertices(p),Arity.edges(p),V,E,Arity.shape(p),source,f,view,valid,live,admitted),
    Concrete.respects(U)(p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,RawArrow.Code<U>,f,raw),Projection.binding(U,Arity.vertices(p),Arity.edges(p),Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,f,view)),
      Graph.sym(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,Arity.vertices(p),Arity.edges(p),Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,f,view)),Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,RawArrow.Code<U>,f,raw),Projection.restrict_exact(U,Arity.vertices(p),Arity.edges(p),V,E,f,view,raw,observe,exact)),proof))

# [proof->req~formalcd-metamodel-disciplines~1]
def name(-U: Data,-V: Data,-E: Data,-Id: Data,+source: Graph.Shape<V,E>,+context: NameContext.Code<U,Id>,+registry: Metadata.Registry<Id>,
    +f: Graph.Code<Shape.NameNode,Shape.NameEdge,V,E>,
    +view: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,+raw: Graph.Code<V,E,Vertex.Code<U>,RawArrow.Code<U>>,
    valid: Graph.Valid(Shape.NameNode,Shape.NameEdge,V,E,Shape.name_shape(),source,f),
    live: Graph.Realizes(Shape.NameNode,Shape.NameEdge,V,E,f),observe: Graph.Realizes(Shape.NameNode,Shape.NameEdge,V,E,f),
    admitted: Binding.Valid(U,V,E,source,view),exact: Graph.Same(V,E,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,V,E,view),raw),
    proof: RawName.Meaning(U,Id,context,registry,Graph.compose(Shape.NameNode,Shape.NameEdge,V,E,Vertex.Code<U>,RawArrow.Code<U>,f,raw))) ->
    Name.Meaning(U,Id,context,registry,Graph.compose(Shape.NameNode,Shape.NameEdge,V,E,Vertex.Code<U>,Arrow.Code<U>,f,view)):
  Name.introduce(U,Id,context,registry,Graph.compose(Shape.NameNode,Shape.NameEdge,V,E,Vertex.Code<U>,Arrow.Code<U>,f,view),
    Reference.restrict_valid(U,Shape.NameNode,Shape.NameEdge,V,E,Shape.name_shape(),source,f,view,valid,live,admitted),
    RawName.transport(U,Id,context,registry,Graph.compose(Shape.NameNode,Shape.NameEdge,V,E,Vertex.Code<U>,RawArrow.Code<U>,f,raw),Projection.binding(U,Shape.NameNode,Shape.NameEdge,Graph.compose(Shape.NameNode,Shape.NameEdge,V,E,Vertex.Code<U>,Arrow.Code<U>,f,view)),
      Graph.sym(Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,Shape.NameNode,Shape.NameEdge,Graph.compose(Shape.NameNode,Shape.NameEdge,V,E,Vertex.Code<U>,Arrow.Code<U>,f,view)),Graph.compose(Shape.NameNode,Shape.NameEdge,V,E,Vertex.Code<U>,RawArrow.Code<U>,f,raw),Projection.restrict_exact(U,Shape.NameNode,Shape.NameEdge,V,E,f,view,raw,observe,exact)),proof))

# Direct elimination of one existing satisfaction witness. The fixed raw
# projection certificate is representation data, not a second model premise.
# [proof->req~predicate-interpretation~1]
def reflect(-U: Data,-V: Data,-E: Data,+p: Vocabulary.Symbol,
    +f: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>,
    +view: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,+raw: Graph.Code<V,E,Vertex.Code<U>,RawArrow.Code<U>>,
    observe: Graph.Realizes(Arity.vertices(p),Arity.edges(p),V,E,f),
    exact: Graph.Same(V,E,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,V,E,view),raw),
    proof: Builtin.Meaning(U,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,f,view))) ->
    Concrete.Meaning(U,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,RawArrow.Code<U>,f,raw)):
  Concrete.respects(U)(p,Projection.binding(U,Arity.vertices(p),Arity.edges(p),Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,f,view)),Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,RawArrow.Code<U>,f,raw),Projection.restrict_exact(U,Arity.vertices(p),Arity.edges(p),V,E,f,view,raw,observe,exact),Builtin.raw(U,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,f,view),proof))
