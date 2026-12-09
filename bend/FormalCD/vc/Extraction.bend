import Base
import ./Shape.bend as Shape
import ./Packet.bend as Packet
import ./Raw.bend as VC
import ./Observation.bend as Observation
import ./ObservationMeaning.bend as Observed
import ./Meaning.bend as Meaning
import ./Equivalence.bend as Equivalence
import ./Interpretation.bend as Interpretation
import ./Vocabulary.bend as Vocabulary
import ../vocabulary/Extension.bend as Extension
import ../integer/Realization.bend as Realization
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/span/Span.bend as Raw

# A separate resource protocol for the same ordinary satisfaction fact.
# The usual single-callback Meaning/Extensional interface remains unchanged.
# [impl->req~formalcd-vc-semantics~1]
type Certificate<-U: Data, -r: Realization.Code<U>, -binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Certificate{+packet: Packet.Code<U>, admission: Packet.Admitted(U,packet),
    reflection: Observed.Reflection(U,packet), proof: VC.Meaning(U,r,packet),
    equal: Observation.Copies<U,Packet.binding(U,packet),binding>}

# [proof->req~formalcd-vc-semantics~1]
def fixed(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>, admission: Packet.Admitted(U,p), reflection: Observed.Reflection(U,p), proof: VC.Meaning(U,r,p)) -> Certificate<U,r,Packet.binding(U,p)>:
  Certificate{p,admission,reflection,proof,Observation.refl(U,Packet.binding(U,p))}

# [proof->req~formalcd-vc-semantics~1]
def meaning(-U: Data, +r: Realization.Code<U>, +binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>, certificate: Certificate<U,r,binding>) -> Meaning.Meaning(U,r,binding):
  match certificate:
    case Certificate{p,admission,reflection,proof,Observation.Copies{first,second,third,fourth}}:
      Meaning.transport(U,r,Packet.binding(U,p),binding,first,Meaning.introduce(U,r,p,admission,proof))

# Construct observation equality, then transport ambient link witnesses back to
# the requested fixed packet. No equality of dependent packet records is assumed.
# [proof->req~formalcd-vc-semantics~1]
def raw(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>, certificate: Certificate<U,r,Packet.binding(U,p)>) -> VC.Meaning(U,r,p):
  match certificate:
    case Certificate{q,admission,reflection,proof,equal}:
      Observed.backward(U,r,p,Observed.transport(U,r,Observation.packet(U,q),Observation.packet(U,p),Observation.packets(U,q,p,equal),Observed.forward(U,r,q,reflection,proof)))

# The semantic hypotheses refer to the requested fixed packet, not its witness.
# [proof->req~formalcd-vc-semantics~1]
def guarded(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>, inputs: Equivalence.Inputs(U,r,p), certificate: Certificate<U,r,Packet.binding(U,p)>) -> Equivalence.Guarded(U,r,p):
  Equivalence.forward(U,r,p,inputs,raw(U,r,p,certificate))

# [proof->req~formalcd-vc-semantics~1]
def of_guarded(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>, admission: Packet.Admitted(U,p), reflection: Observed.Reflection(U,p),
  server: Raw.Valid(VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Head(U,p,Shape.Server{}),VC.span(U,p,Shape.Server{})), proof: Equivalence.Guarded(U,r,p)) -> Certificate<U,r,Packet.binding(U,p)>:
  fixed(U,r,p,admission,reflection,Equivalence.backward(U,r,p,server,proof))

# [proof->req~formalcd-vc-semantics~1]
def satisfies(-U: Data, -V: Data, -E: Data, +r: Realization.Code<U>, +binding: Graph.Code<Shape.Node,Shape.Edge,V,E>, +model: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
  certificate: Certificate<U,r,Graph.compose(Shape.Node,Shape.Edge,V,E,Vertex.Code<U>,Arrow.Code<U>,binding,model)>) ->
  Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),V,E,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,r),Inr{Vocabulary.VC{}},binding,model):
  Interpretation.satisfies_backward(U,V,E,r,binding,model,meaning(U,r,Graph.compose(Shape.Node,Shape.Edge,V,E,Vertex.Code<U>,Arrow.Code<U>,binding,model),certificate))
