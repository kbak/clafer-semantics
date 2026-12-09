import Base
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_arities/Descriptor.bend as Canonical
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../reification/Tags.bend as Tags
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex

# This chooses actual local descriptor data. Both alternatives keep the carrier,
# represented binding, packet and mode data fixed and syntactically valid.
# [impl->req~formalcd-metamodel-realization~1]
def canonical() -> Bool:
  True{}

def descriptor_at(flag: Bool) -> Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet()>:
  match flag:
    case False{}: Descriptor.missing(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet())
    case True{}: Canonical.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)

def descriptor() -> Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet()>:
  descriptor_at(canonical())

# A live query observes whichever candidate the actual local descriptor returns.
def selected_at(+flag: Bool,+f: Vertex.Box<Unit>) -> Fn.RealizationAt(Vertex.Box<Unit>,Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>,Descriptor.candidates(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet(),descriptor_at(flag)),f):
  match flag:
    case False{}: (None{},{==})
    case True{}: (Some{Syntax.full(True{})},{==})
