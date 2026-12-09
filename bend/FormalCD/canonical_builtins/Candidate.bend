import Base
import ../reification/Basic.bend as Basic
import ../reification/Tags.bend as Tags
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Vocabulary.bend as Symbol

# The candidate changes only the target action of the actual class inclusion.
# [impl->req~predicate-unary-maps~1]
def value(v: Bool) -> Bool:
  v

def action(x: Vertex.Box<Bool>) -> Vertex.Box<Basic.Classifier<Bool,Empty>>:
  Vertex.Box{Basic.Class{value(Vertex.unbox(Bool,x))}}

def Ambient() -> Data:
  Tags.Object<Bool,Empty,Empty,Symbol.Symbol>

def packet() -> Packet.Unary<Ambient()>:
  Packet.Unary{Basic.classes(Bool,Empty,Empty,Symbol.Symbol),Basic.classifiers(Bool,Empty,Empty,Symbol.Symbol),
    Packet.Edge{Vertex.Box<Bool>,Vertex.Box<Bool>,Raw.Code{Fn.identity(Vertex.Box<Bool>),Fn.Code{action}},Fn.identity(Vertex.Box<Bool>)}}

def class_value(c: Vertex.Box<Basic.Classifier<Bool,Empty>>) -> Bool:
  match c:
    case Vertex.Box{x}:
      match x:
        case Basic.Class{v}: v
        case Basic.Map{e}:
          match e:

def observed(v: Bool) -> Bool:
  class_value(action(Vertex.Box{v}))
