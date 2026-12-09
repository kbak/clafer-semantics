import Base
import ./Shape.bend as Shape
import ./Packet.bend as Packet
import ./Raw.bend as VC
import ./Guarded.bend as Guarded
import ./Value.bend as Value
import ./Inherited.bend as Inherited
import ../integer/Realization.bend as Realization
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/span/Span.bend as Raw

def Inputs(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>) -> Type:
  Value.Inputs<U,VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.I2{}),VC.Head(U,p,Shape.Version{}),VC.Identity(U,p,Shape.I2{}),VC.Identity(U,p,Shape.Version{}),VC.display(U,r,p),VC.key(U,p,Shape.I2{}),VC.key(U,p,Shape.Version{}),Vertex.embedding(U,Packet.vertex(U,p,Shape.Display{})),Vertex.embedding(U,Packet.vertex(U,p,Shape.Comp{}))> & Value.Inputs<U,VC.Carrier(U,p,Shape.ECU{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.I1{}),VC.Head(U,p,Shape.Version{}),VC.Identity(U,p,Shape.I1{}),VC.Identity(U,p,Shape.Version{}),VC.ecu(U,r,p),VC.key(U,p,Shape.I1{}),VC.key(U,p,Shape.Version{}),Vertex.embedding(U,Packet.vertex(U,p,Shape.ECU{})),Vertex.embedding(U,Packet.vertex(U,p,Shape.Comp{}))>

# [impl->req~formalcd-vc-semantics~1]
def Guarded(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>) -> Type:
  Vertex.SameExtent(U,Packet.vertex(U,p,Shape.Int{}),Realization.domain(U,r)) & Guarded.Comparison(VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.Server{}),VC.Head(U,p,Shape.I2{}),VC.Head(U,p,Shape.I1{}),VC.Head(U,p,Shape.Version{}),VC.span(U,p,Shape.Server{}),VC.display(U,r,p),VC.ecu(U,r,p))

# The two input packets concern the same fixed version map and exact-one range.
# [proof->req~formalcd-vc-semantics~1]
def forward(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>, inputs: Inputs(U,r,p), proof: VC.Meaning(U,r,p)) -> Guarded(U,r,p):
  match inputs:
    case (display,ecu):
      match proof:
        case (domain,comparison):
          (domain,Guarded.forward(VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.Server{}),VC.Head(U,p,Shape.I2{}),VC.Head(U,p,Shape.I1{}),VC.Head(U,p,Shape.Version{}),VC.span(U,p,Shape.Server{}),VC.display(U,r,p),VC.ecu(U,r,p),Value.values(U,VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.I2{}),VC.Head(U,p,Shape.Version{}),VC.Identity(U,p,Shape.I2{}),VC.Identity(U,p,Shape.Version{}),VC.display(U,r,p),VC.key(U,p,Shape.I2{}),VC.key(U,p,Shape.Version{}),Vertex.embedding(U,Packet.vertex(U,p,Shape.Display{})),Vertex.embedding(U,Packet.vertex(U,p,Shape.Comp{})),display),Value.values(U,VC.Carrier(U,p,Shape.ECU{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.I1{}),VC.Head(U,p,Shape.Version{}),VC.Identity(U,p,Shape.I1{}),VC.Identity(U,p,Shape.Version{}),VC.ecu(U,r,p),VC.key(U,p,Shape.I1{}),VC.key(U,p,Shape.Version{}),Vertex.embedding(U,Packet.vertex(U,p,Shape.ECU{})),Vertex.embedding(U,Packet.vertex(U,p,Shape.Comp{})),ecu),comparison))

# No server totality, inverse, cover, or finiteness premise occurs.
# [proof->req~formalcd-vc-semantics~1]
def backward(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>, valid: Raw.Valid(VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Head(U,p,Shape.Server{}),VC.span(U,p,Shape.Server{})), proof: Guarded(U,r,p)) -> VC.Meaning(U,r,p):
  match proof:
    case (domain,comparison): (domain,Guarded.backward(VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.Server{}),VC.Head(U,p,Shape.I2{}),VC.Head(U,p,Shape.I1{}),VC.Head(U,p,Shape.Version{}),VC.span(U,p,Shape.Server{}),VC.display(U,r,p),VC.ecu(U,r,p),valid,comparison))
