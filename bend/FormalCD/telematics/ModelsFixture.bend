import Base
import ../../DPGraph/family/Family.bend as Family
import ./ModelsProtocol.bend as Protocol
import ./ModelsPackets.bend as Packets
import ./ModelsWhole.bend as Whole
import ../vc/Candidate.bend as Candidate
import ../vc/FixtureBase.bend as BaseFixture
import ../vc/FixtureModel.bend as ModelMap
import ../vc/FixtureNavigation.bend as Navigation
import ../vc/Graph.bend as Carrier
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch

# Checker soundness builds the complete model and its VC extraction protocol.
# [proof->req~formalcd-vc-witnesses~1]
def sound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +yes: {Candidate.check(served,display,ecu) == True{} : Bool}) -> Protocol.Code<served,display,ecu>:
  match served:
    case False{}: Protocol.construct(False{},display,ecu,yes)
    case True{}: Protocol.construct(True{},display,ecu,yes)

# [proof->req~formalcd-vc-witnesses~1]
def complete(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, proof: Protocol.Code<served,display,ecu>) -> {Candidate.check(served,display,ecu) == True{} : Bool}:
  match served:
    case False{}: Protocol.complete(False{},display,ecu,proof)
    case True{}: Protocol.complete(True{},display,ecu,proof)

# These lists contain the actual original server supports in the model.
def links(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> List<&2,Arrow.Head(Integer.Object,ModelMap.edge(served,display,ecu,Carrier.Server{}))>:
  match served:
    case False{}: []
    case True{}: [Vertex.Box{Unit{}}]

def count(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Nat:
  List.length(&2,Arrow.Head(Integer.Object,ModelMap.edge(served,display,ecu,Carrier.Server{})),links(served,display,ecu))

# [proof->req~formalcd-vc-witnesses~1]
def no_link(+display: Z.Integer, +ecu: Z.Integer, h: Arrow.Head(Integer.Object,ModelMap.edge(False{},display,ecu,Carrier.Server{}))) -> Empty:
  match h:
    case Vertex.Box{empty}:
      match empty:

# [proof->req~formalcd-vc-witnesses~1]
def sole_link(+display: Z.Integer, +ecu: Z.Integer, +h: Arrow.Head(Integer.Object,ModelMap.edge(True{},display,ecu,Carrier.Server{}))) -> {h == Vertex.Box{Unit{}} : Vertex.Box<Unit>}:
  Navigation.unit_equal(h,Vertex.Box{Unit{}})

def no_fiber(+display: Z.Integer, +ecu: Z.Integer,
    result: &h: Arrow.Head(Integer.Object,ModelMap.edge(False{},display,ecu,Carrier.Server{})) ->
      Family.Member(Vertex.Box<Unit>,Vertex.Box<Unit>,Arrow.Head(Integer.Object,ModelMap.edge(False{},display,ecu,Carrier.Server{})),Arrow.span(Integer.Object,ModelMap.edge(False{},display,ecu,Carrier.Server{})),Vertex.Box{Unit{}},h)) -> Empty:
  match result:
    case (h,member): no_link(display,ecu,h)

# [proof->req~formalcd-vc-witnesses~1]
def unserved_not_total(+display: Z.Integer, +ecu: Z.Integer, total: Dispatch.total(Integer.Object,Packets.unary(False{},display,ecu,Carrier.Server{}))) -> Empty:
  no_fiber(display,ecu,total(Vertex.Box{Unit{}}))

# [proof->req~formalcd-vc-witnesses~1]
def inhabited() -> Whole.IsModel(True{},Z.Nonnegative{9n},Z.Nonnegative{7n}):
  Protocol.whole(True{},Z.Nonnegative{9n},Z.Nonnegative{7n},Protocol.greater())

def main() -> List<&2,Nat>:
  [Candidate.bit(Candidate.check(True{},Z.Nonnegative{9n},Z.Nonnegative{7n})),
   Candidate.bit(Candidate.check(True{},Z.Nonnegative{7n},Z.Nonnegative{7n})),
   Candidate.bit(Candidate.check(True{},Z.Nonnegative{7n},Z.Nonnegative{9n})),
   Candidate.bit(Candidate.check(True{},Z.Negative{1n},Z.Negative{4n})),
   Candidate.bit(Candidate.check(True{},Z.Negative{4n},Z.Negative{1n})),
   Candidate.bit(Candidate.check(True{},Z.Nonnegative{0n},Z.Negative{0n})),
   Candidate.bit(Candidate.check(True{},Z.Negative{0n},Z.Nonnegative{0n})),
   Candidate.bit(Candidate.check(False{},Z.Nonnegative{7n},Z.Nonnegative{9n})),
   count(False{},Z.Nonnegative{7n},Z.Nonnegative{9n}),count(True{},Z.Nonnegative{9n},Z.Nonnegative{7n})]
