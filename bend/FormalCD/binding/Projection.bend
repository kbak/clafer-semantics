import Base
import ./Fixture.bend as Fixture
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/span/Fixture.bend as Old
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/isomorphism/Fixture.bend as Rename
import ../../DPGraph/bagkeys/Bag.bend as Bag
import ../../DPGraph/bagkeys/Lift.bend as Lift

# A formula's argument bag keeps one original key for each arity arrow.
# Its target-preserving isomorphism can forget positions, unlike full identity.
def arguments(+move: Bool) -> Raw.Code<Unit,Bool,Bool>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.Code{Fixture.ordered_value(move)}}

# [proof->req~formalcd-formula-identity~1]
def argument_projection(+move: Bool) ->
    Fn.Same(Bool,Bool,Graph.edge_code(Unit,Bool,Unit,Bool,Formula.binding(Bool,Fixture.Vertices,Fixture.Edges,Unit,Bool,Fixture.ordered(False{},move))),
      Fn.Code{Fixture.ordered_value(move)}):
  Fn.refl(Bool,Bool,Fn.Code{Fixture.ordered_value(move)})

def relation() -> Iso.Code<Bool,Bool>:
  Iso.Code{x => y => {Bool.not(x) == y : Bool}}

def related(+x: Bool, +y: Bool, +same: {Bool.not(x) == y : Bool}) ->
    Iso.Rel<Unit,Bool,Bool,Bool,arguments(False{}),arguments(True{}),relation(),x,y>:
  Iso.Rel{Iso.Witness{same},Ends.Ends{{==},
    Equal.sym(Bool,Bool.not(y),x,Equal.trans(Bool,Bool.not(y),Bool.not(Bool.not(x)),x,
      Equal.cong(Bool,Bool,Bool.not,y,Bool.not(x),Equal.sym(Bool,Bool.not(x),y,same)),Old.bool_involution(x)))}}

def forward_keys(+x: Bool, +x2: Bool, +y: Bool, +y2: Bool, same: {x == x2 : Bool},
                 first: Iso.Rel<Unit,Bool,Bool,Bool,arguments(False{}),arguments(True{}),relation(),x,y>,
                 second: Iso.Rel<Unit,Bool,Bool,Bool,arguments(False{}),arguments(True{}),relation(),x2,y2>) -> {y == y2 : Bool}:
  match first second:
    case Iso.Rel{Iso.Witness{left},ends} Iso.Rel{Iso.Witness{right},ends2}:
      Equal.trans(Bool,y,Bool.not(x),y2,Equal.sym(Bool,Bool.not(x),y,left),
        Equal.trans(Bool,Bool.not(x),Bool.not(x2),y2,Equal.cong(Bool,Bool,Bool.not,x,x2,same),right))

def backward_keys(+x: Bool, +x2: Bool, +y: Bool, +y2: Bool, same: {y == y2 : Bool},
                  first: Iso.Rel<Unit,Bool,Bool,Bool,arguments(False{}),arguments(True{}),relation(),x,y>,
                  second: Iso.Rel<Unit,Bool,Bool,Bool,arguments(False{}),arguments(True{}),relation(),x2,y2>) -> {x == x2 : Bool}:
  match first second:
    case Iso.Rel{Iso.Witness{left},ends} Iso.Rel{Iso.Witness{right},ends2}:
      Rename.not_reflect(x,x2,Equal.trans(Bool,Bool.not(x),y,Bool.not(x2),left,
        Equal.trans(Bool,y,y2,Bool.not(x2),same,Equal.sym(Bool,Bool.not(x2),y2,right))))

# [proof->req~formalcd-formula-identity~1]
def argument_iso() -> Iso.Iso<Unit,Bool,Bool,Bool,Bool,Bool,arguments(False{}),arguments(True{}),Fn.identity(Bool),Fn.identity(Bool)>:
  Iso.Iso{relation(),
    x => x2 => (Bool.not(x),(Bool.not(x2),(related(x,Bool.not(x),{==}),related(x2,Bool.not(x2),{==})))),
    y => y2 => (Bool.not(y),(Bool.not(y2),(related(Bool.not(y),y,Old.bool_involution(y)),related(Bool.not(y2),y2,Old.bool_involution(y2))))),
    forward_keys,backward_keys}

# This is the unchanged generic BagEquiv, not equality of reduced target sets.
# [proof->req~formalcd-formula-identity~1]
def equal_bags() -> Bag.BagEquiv(Unit,Bool,Bool,Bool,Bool,Bool,arguments(False{}),arguments(True{}),Fn.identity(Bool),Fn.identity(Bool),Unit{},Unit{}):
  Lift.lift(Unit,Bool,Bool,Bool,Bool,Bool,arguments(False{}),arguments(True{}),Fn.identity(Bool),Fn.identity(Bool),Unit{},argument_iso())

# [proof->req~formalcd-formula-identity~1]
def bag_does_not_identify() ->
    Bag.BagEquiv(Unit,Bool,Bool,Bool,Bool,Bool,arguments(False{}),arguments(True{}),Fn.identity(Bool),Fn.identity(Bool),Unit{},Unit{}) &
    (Formula.Same(Bool,Fixture.Vertices,Fixture.Edges,Unit,Bool,Fixture.ordered(False{},False{}),Fixture.ordered(False{},True{})) -> Empty):
  (equal_bags(),Fixture.changed_position)
