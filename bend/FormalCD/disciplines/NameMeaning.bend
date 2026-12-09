import Base
import ./NameContext.bend as Context
import ./NamePacket.bend as Packet
import ./Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../structure/Metadata.bend as Registry
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Witness.bend as Witness

# The context, complete admitted packet and ten obligations stay connected.
# Context admission is supplied once by the interpretation context; no affine proof is copied.
# [impl->req~formalcd-metamodel-disciplines~1]
type Primitive<-U: Data, -Id: Data, -c: Context.Code<U,Id>, -r: Registry.Registry<Id>,
               -binding: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Primitive{+packet: Packet.Code<U>,
    +same: {Packet.code(U,packet) == binding : Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>},
    admission: Ambient.Valid(U,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(U,packet)),
    proof: Name.Discipline<U,Id,c,r,packet>}

def vertices(p: Unit) -> Data: Shape.NameNode

def edges(p: Unit) -> Data: Shape.NameEdge

def primitive(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, p: Unit,
              binding: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Primitive<U,Id,c,r,binding>

def Meaning(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>,
            binding: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Witness.Evidence<Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,c,r),Unit{},binding>

# [proof->req~formalcd-metamodel-disciplines~1]
def introduce(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +packet: Packet.Code<U>,
                        admission: Ambient.Valid(U,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(U,packet)),
              proof: Name.Discipline<U,Id,c,r,packet>) -> Meaning(U,Id,c,r,Packet.code(U,packet)):
  Witness.introduce(Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,c,r),Unit{},Packet.code(U,packet),
    Primitive{packet,{==},admission,proof})

# Full-map equality only; no extra invariance under arbitrary graph isomorphisms.
# [proof->req~formalcd-metamodel-disciplines~1]
def transport(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>,
              +binding: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>,
              +next: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>,
              same: Graph.Same(Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>,binding,next),
              proof: Meaning(U,Id,c,r,binding)) -> Meaning(U,Id,c,r,next):
  Witness.transport(Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,c,r),Unit{},binding,next,same,proof)
