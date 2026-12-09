import Base
import ./Packet.bend as Packet
import ./Shape.bend as Shape
import ./Vocabulary.bend as Vocabulary
import ./Raw.bend as Raw
import ../integer/Realization.bend as Realization
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Witness.bend as Witness

# Full admission and the literal packet are retained behind full-map equality.
# [impl->req~formalcd-vc-semantics~1]
type Primitive<-U: Data, -r: Realization.Code<U>, -binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Primitive{+packet: Packet.Code<U>,
    +same: {Packet.binding(U,packet) == binding : Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>},
    admission: Packet.Admitted(U,packet), proof: Raw.Meaning(U,r,packet)}

def primitive(-U: Data, +r: Realization.Code<U>, p: Vocabulary.Extra,
  binding: Graph.Code<Vocabulary.vertices(p),Vocabulary.edges(p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Primitive<U,r,binding>

def Meaning(-U: Data, +r: Realization.Code<U>, binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Witness.Evidence<Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,r),Vocabulary.VC{},binding>

# [proof->req~formalcd-vc-semantics~1]
def introduce(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>, admission: Packet.Admitted(U,p), proof: Raw.Meaning(U,r,p)) -> Meaning(U,r,Packet.binding(U,p)):
  Witness.introduce(Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,r),Vocabulary.VC{},Packet.binding(U,p),Primitive{p,{==},admission,proof})

# [proof->req~formalcd-vc-semantics~1]
def transport(-U: Data, +r: Realization.Code<U>, +binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  +next: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  same: Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,binding,next), proof: Meaning(U,r,binding)) -> Meaning(U,r,next):
  Witness.transport(Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,r),Vocabulary.VC{},binding,next,same,proof)

type Retained<-U: Data, -r: Realization.Code<U>, -binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Retained{+packet: Packet.Code<U>, admission: Packet.Admitted(U,packet), proof: Raw.Meaning(U,r,packet),
    equal: Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,packet),binding)}

def compose_equality(-U: Data, +p: Packet.Code<U>, -diagram: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  -binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  same: {Packet.binding(U,p) == diagram : Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>}) ->
  Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,diagram,binding) -> Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,p),binding):
  %same : Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,_,binding) -> Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,p),binding)
  equal => equal

def retain_primitive(-U: Data, +r: Realization.Code<U>, +binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
  +diagram: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>, primitive: Primitive<U,r,diagram>,
  equal: Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,diagram,binding)) -> Retained<U,r,binding>:
  match primitive:
    case Primitive{p,same,admission,proof}: Retained{p,admission,proof,compose_equality(U,p,diagram,binding,same,equal)}

def fold(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
  -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, -T: Type, -p: S, -binding: Graph.Code<A(p),R(p),V,E>,
  finish: @+diagram: Graph.Code<A(p),R(p),V,E> -> P(p,diagram) -> Graph.Same(A(p),R(p),V,E,diagram,binding) -> T,
  proof: Witness.Evidence<S,A,R,V,E,P,p,binding>) -> T:
  match proof:
    case Witness.Evidence{diagram,primitive,equal}: finish(diagram,primitive,equal)

# [proof->req~formalcd-vc-semantics~1]
def retain(-U: Data, +r: Realization.Code<U>, +binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>, proof: Meaning(U,r,binding)) -> Retained<U,r,binding>:
  fold(Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,r),Retained<U,r,binding>,Vocabulary.VC{},binding,
    diagram => primitive => equal => retain_primitive(U,r,binding,diagram,primitive,equal),proof)
