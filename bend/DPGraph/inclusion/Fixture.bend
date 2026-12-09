import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Composition.bend as Comp
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ./Ambient.bend as Ambient
import ./Inclusion.bend as Inclusion

# SoSyM A.1/Table 2: an injective permutation still moves ambient objects.
def select(+move: Bool, x: Bool) -> Bool:
  match move:
    case False{}:
      x
    case True{}:
      Bool.not(x)

def selected(+move: Bool) -> Raw.Code<Bool,Bool,Bool>:
  Raw.Code{Fn.identity(Bool),Fn.Code{x => select(move,x)}}

def same_source(-A: Data, +a: A, +x: A, +y: A, sx: {x == a : A}, sy: {y == a : A}) -> {x == y : A}:
  Equal.trans(A,x,a,y,sx,Equal.sym(A,y,a,sy))

# The identity witness works for every carrier, including Nat and Empty.
# [proof->req~predicate-examples~1]
def identity(-A: Data) -> Inclusion.Inclusion(A,A,A,A,A,Comp.identity(A),Fn.identity(A),Fn.identity(A),Fn.identity(A)):
  a => Inclusion.At{a,a,{==},{==},{==},x => y => sx => sy => same_source(A,a,x,y,sx,sy)}

def literal() -> Inclusion.Inclusion(Bool,Bool,Bool,Bool,Bool,selected(False{}),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool)):
  identity(Bool)

def selected_respects(+move: Bool, +x: Bool, +y: Bool, +eq: {x == y : Bool}) -> Ends.Ends<Bool,Bool,Bool,Bool,selected(move),selected(move),x,y>:
  Ends.Ends{eq,Equal.cong(Bool,Bool,z => select(move,z),x,y,eq)}

def selected_valid(+move: Bool) -> Key.Valid(Bool,Bool,Bool,Bool,selected(move),Fn.identity(Bool)):
  ((Fn.realize_identity(Bool),x => (select(move,x),{==})),
   (Fn.realize_identity(Bool),x => y => eq => selected_respects(move,x,y,eq)))

# [proof->req~predicate-examples~1]
def moving_rejected(inclusion: Inclusion.Inclusion(Bool,Bool,Bool,Bool,Bool,selected(True{}),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool))) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},
    Inclusion.to_literal(Bool,Bool,Bool,Bool,Bool,selected(True{}),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool),
      Fn.realize_identity(Bool),x => y => eq => selected_respects(True{},x,y,eq),inclusion)(False{})))

# Keep the proof helper independent of the executable mutation target.
def checker_sound(+move: Bool, accepted: {Bool.not(move) == True{} : Bool}) ->
    Inclusion.Inclusion(Bool,Bool,Bool,Bool,Bool,selected(move),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool)):
  match move:
    case False{}:
      literal()
    case True{}:
      Logic.absurd(Inclusion.Inclusion(Bool,Bool,Bool,Bool,Bool,selected(True{}),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool)),Logic.false_true(accepted))

def checker_complete(+move: Bool,
                      inclusion: Inclusion.Inclusion(Bool,Bool,Bool,Bool,Bool,selected(move),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool))) ->
    {Bool.not(move) == True{} : Bool}:
  match move:
    case False{}:
      {==}
    case True{}:
      Logic.absurd({False{} == True{} : Bool},moving_rejected(inclusion))

def duplicate_span() -> Raw.Code<Unit,Unit,Bool>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def duplicate_key() -> Fn.Code<Bool,Unit>:
  Fn.Code{x => Unit{}}

def duplicate_at(+a: Unit) -> Inclusion.At<Unit,Unit,Unit,Bool,Unit,duplicate_span(),duplicate_key(),Fn.identity(Unit),Fn.identity(Unit),a>:
  match a:
    case Unit{}:
      Inclusion.At{False{},Unit{},{==},{==},{==},x => y => sx => sy => {==}}

# [proof->req~predicate-examples~1]
def duplicate() -> Inclusion.Inclusion(Unit,Unit,Unit,Bool,Unit,duplicate_span(),duplicate_key(),Fn.identity(Unit),Fn.identity(Unit)):
  duplicate_at

def duplicate_valid() -> Key.Valid(Unit,Unit,Bool,Unit,duplicate_span(),duplicate_key()):
  Support.duplicate_valid()

# [proof->req~predicate-examples~1]
def distinct_rejected(inclusion: Inclusion.Inclusion(Unit,Unit,Unit,Bool,Bool,duplicate_span(),Fn.identity(Bool),Fn.identity(Unit),Fn.identity(Unit))) -> Empty:
  Logic.false_true(Inclusion.to_single(Unit,Unit,Unit,Bool,Bool,duplicate_span(),Fn.identity(Bool),Fn.identity(Unit),Fn.identity(Unit),
    x => (Unit{},{==}),inclusion)(False{},True{},{==}))

def void_bool(x: Empty) -> Bool:
  match x:

def empty_span() -> Raw.Code<Empty,Bool,Empty>:
  Raw.Code{Fn.identity(Empty),Fn.Code{void_bool}}

# [proof->req~predicate-examples~1]
def empty() -> Inclusion.Inclusion(Bool,Empty,Bool,Empty,Empty,empty_span(),Fn.identity(Empty),Fn.Code{void_bool},Fn.identity(Bool)):
  x => Logic.absurd(Inclusion.At<Bool,Empty,Bool,Empty,Empty,empty_span(),Fn.identity(Empty),Fn.Code{void_bool},Fn.identity(Bool),x>,x)

def proper_source() -> Fn.Code<Unit,Bool>:
  Fn.Code{x => False{}}

def proper_span() -> Raw.Code<Unit,Bool,Unit>:
  Raw.Code{Fn.identity(Unit),proper_source()}

def proper_source_valid() -> Ambient.Valid(Unit,Bool,proper_source()):
  (x => (False{},{==}),x => y => eq => Support.unit_equal(x,y))

def proper_at(+a: Unit) -> Inclusion.At<Bool,Unit,Bool,Unit,Unit,proper_span(),Fn.identity(Unit),proper_source(),Fn.identity(Bool),a>:
  Inclusion.At{a,False{},{==},{==},{==},x => y => sx => sy => same_source(Unit,a,x,y,sx,sy)}

# [proof->req~predicate-examples~1]
def proper() -> Inclusion.Inclusion(Bool,Unit,Bool,Unit,Unit,proper_span(),Fn.identity(Unit),proper_source(),Fn.identity(Bool)):
  proper_at

def proper_valid() -> Key.Valid(Unit,Bool,Unit,Unit,proper_span(),Fn.identity(Unit)):
  ((Fn.realize_identity(Unit),x => (False{},{==})),
   (Fn.realize_identity(Unit),x => y => eq => Ends.Ends{eq,{==}}))

def read_target(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                -q: Raw.Code<A,B,H>, -key: Fn.Code<H,I>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -a: A,
                at: Inclusion.At<U,A,B,H,I,q,key,fa,fb,a>) -> B:
  match at:
    case Inclusion.At{h,b,source,target,literal,unique}:
      b

def literal_target(+x: Bool) -> Bool:
  read_target(Bool,Bool,Bool,Bool,Bool,selected(False{}),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool),x,literal()(x))

def infinite_target(+n: Nat) -> Nat:
  read_target(Nat,Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat),Fn.identity(Nat),Fn.identity(Nat),n,identity(Nat)(n))

def duplicate_target() -> Unit:
  read_target(Unit,Unit,Unit,Bool,Unit,duplicate_span(),duplicate_key(),Fn.identity(Unit),Fn.identity(Unit),Unit{},duplicate()(Unit{}))

def read_subset(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, -a: A,
                result: &b: B -> Ambient.Equal(B,A,U,fb,fa,b,a)) -> B:
  match result:
    case (b,literal):
      b

def proper_target() -> Bool:
  read_subset(Bool,Unit,Bool,proper_source(),Fn.identity(Bool),Unit{},
    Inclusion.subset(Bool,Unit,Bool,Unit,Unit,proper_span(),Fn.identity(Unit),proper_source(),Fn.identity(Bool),proper())(Unit{}))

# The mutation accepts a moving injection; its type remains unchanged.
def candidate(move: Bool) -> Bool:
  Bool.not(move)

def unit_tag(u: Unit) -> Nat:
  match u:
    case Unit{}:
      1n

def main() -> List<&2,Nat>:
  [Logic.bool_tag(candidate(False{})),Logic.bool_tag(candidate(True{})),
   Logic.bool_tag(literal_target(False{})),Logic.bool_tag(literal_target(True{})),
   infinite_target(5n),unit_tag(duplicate_target()),Logic.bool_tag(proper_target())]
