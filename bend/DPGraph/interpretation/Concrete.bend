import Base
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../ambient/Vertex.bend as Vertex
import ../ambient/Arrow.bend as Arrow
import ../ambient/Binding.bend as Ambient
import ../signature/Vocabulary.bend as Vocabulary
import ../signature/Arity.bend as Arity
import ./Dispatch.bend as Dispatch
import ./Witness.bend as Witness

# Admission is full: every vertex, every arrow and all incidence equations.
# The packet has directly shared endpoint types and keeps every argument occurrence.
# [impl->req~predicate-interpretation~1]
type Primitive<-U: Data, -p: Vocabulary.Symbol,
               -binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Primitive{+packet: Dispatch.PacketFor(U,p),
            +same: {Dispatch.code(U,p,packet) == binding : Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>},
            admission: Ambient.Valid(U,Arity.vertices(p),Arity.edges(p),Arity.shape(p),Dispatch.code(U,p,packet)),
            proof: Dispatch.Meaning(U,p,packet)}

def primitive(-U: Data, p: Vocabulary.Symbol,
              binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Primitive<U,p,binding>

# Full-map equality is carried by the established generic witness envelope.
# No primitive callback is copied or assumed invariant under arbitrary span iso.
# [impl->req~predicate-interpretation~1]
def Meaning(-U: Data, p: Vocabulary.Symbol,
            binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Witness.Evidence<Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U),p,binding>

# [proof->req~predicate-interpretation~1]
def introduce(-U: Data, +p: Vocabulary.Symbol, +packet: Dispatch.PacketFor(U,p),
              admission: Ambient.Valid(U,Arity.vertices(p),Arity.edges(p),Arity.shape(p),Dispatch.code(U,p,packet)),
              proof: Dispatch.Meaning(U,p,packet)) -> Meaning(U,p,Dispatch.code(U,p,packet)):
  Witness.introduce(Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U),p,Dispatch.code(U,p,packet),
    Primitive{packet,{==},admission,proof})

# [proof->req~predicate-interpretation~1]
def respects(-U: Data) -> Diagram.Extensional(Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,Meaning(U)):
  Witness.respects(Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U))

# This concrete interpretation plugs into existing satisfaction and model reduct.
# [impl->req~dpgraph-interpretation~1]
def interpretation(-U: Data) -> Semantics.Interpretation<Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>>:
  Witness.interpretation(Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,Ambient.shape(U),Ambient.shape_valid(U),primitive(U))
