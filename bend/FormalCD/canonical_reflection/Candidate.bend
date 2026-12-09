import Base
import ../reification/Basic.bend as Basic
import ../reification/Tags.bend as Tags
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Only the actual source action changes; the two original keys remain distinct.
# [impl->req~predicate-unary-maps~1]
def source(h: Bool) -> Bool:
  h

def Ambient() -> Data:
  Tags.Object<Empty,Unit,Bool,Builtin.Symbol>

def span() -> Raw.Code<Vertex.Box<Bool>,Vertex.Box<Unit>,Bool>:
  Raw.Code{Fn.Code{h => Vertex.Box{source(h)}},Fn.Code{h => Vertex.Box{Unit{}}}}

def packet() -> Packet.Unary<Ambient()>:
  Packet.Unary{Basic.formulas(Empty,Unit,Bool,Builtin.Symbol),Basic.maps(Empty,Unit,Bool,Builtin.Symbol),Packet.Edge{Bool,Bool,span(),Fn.identity(Bool)}}

def arrow() -> Arrow.Code<Ambient()>:
  Packet.unary_edge(Ambient(),packet(),Unit{})

def equal(a: Bool,b: Bool) -> Bool:
  match a:
    case False{}: Bool.not(b)
    case True{}: b

def number(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def count(+f: Bool) -> Nat:
  Nat.add(number(equal(source(False{}),f)),number(equal(source(True{}),f)))
