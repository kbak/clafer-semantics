import Base
import ./Lifted.bend as Lifted
import ./Projection.bend as Projection
import ../disciplines/NameContext.bend as Context
import ../disciplines/NameMeaning.bend as Names
import ../structure/Metadata.bend as Metadata
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding

def vertices(p: Unit) -> Data: Shape.NameNode

def edges(p: Unit) -> Data: Shape.NameEdge

def arity(p: Unit) -> Graph.Shape<Shape.NameNode,Shape.NameEdge>: Shape.name_shape()

def primitive(-U: Data,-Id: Data,+context: Context.Code<U,Id>,+registry: Metadata.Registry<Id>,p: Unit,
    binding: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,RawArrow.Code<U>>) -> Type:
  Names.Meaning(U,Id,context,registry,binding)

# [impl->req~formalcd-metamodel-disciplines~1]
def Meaning(-U: Data,-Id: Data,+context: Context.Code<U,Id>,+registry: Metadata.Registry<Id>,binding: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Lifted.Meaning(U,Unit,vertices,edges,arity,primitive(U,Id,context,registry),Unit{},binding)

def introduce(-U: Data,-Id: Data,+context: Context.Code<U,Id>,+registry: Metadata.Registry<Id>,+binding: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>,
    admitted: Binding.Valid(U,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),binding),proof: Names.Meaning(U,Id,context,registry,Projection.binding(U,Shape.NameNode,Shape.NameEdge,binding))) -> Meaning(U,Id,context,registry,binding):
  Lifted.introduce(U,Unit,vertices,edges,arity,primitive(U,Id,context,registry),Unit{},binding,admitted,proof)

def transport(-U: Data,-Id: Data,+context: Context.Code<U,Id>,+registry: Metadata.Registry<Id>,+binding: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>,+next: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>,
    same: Graph.Same(Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>,binding,next),proof: Meaning(U,Id,context,registry,binding)) -> Meaning(U,Id,context,registry,next):
  Lifted.transport(U,Unit,vertices,edges,arity,primitive(U,Id,context,registry),Unit{},binding,next,same,proof)
