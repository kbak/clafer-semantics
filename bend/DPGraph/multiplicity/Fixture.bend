import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ../bagkeys/Fiber.bend as Fiber
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ./Finite.bend as Finite
import ./Batch.bend as Batch
import ./Embedding.bend as Embedding
import ./Range.bend as Range
import ./Meaning.bend as Meaning
import ./ConstantFiber.bend as Constant
import ./Natural.bend as Natural
import ./TwoSupport.bend as Two

def upper_one() -> Vocabulary.Range:
  Vocabulary.Range{0n,Vocabulary.Finite{1n}}

def unit_target(-H: Data) -> Fn.Code<H,Unit>:
  Fn.Code{x => Unit{}}

def key_value(two: Bool, x: Bool) -> Bool:
  Two.key_value(two,x)

def key(+two: Bool) -> Fn.Code<Bool,Bool>:
  Two.key(two)

def constant_valid(-B: Data, -H: Data, -I: Data, +target: Fn.Code<H,B>, +identity: Fn.Code<H,I>,
                     target_live: Fn.Realizes(H,B,target), identity_live: Fn.Realizes(H,I,identity),
                     respect: Key.Respect(Unit,B,H,I,Constant.span(B,H,target),identity)) -> Key.Valid(Unit,B,H,I,Constant.span(B,H,target),identity):
  ((x => (Unit{},{==}),target_live),(identity_live,respect))

# [proof->req~predicate-examples~1]
def parallel_valid(+two: Bool) -> Key.Valid(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,unit_target(Bool)),key(two)):
  constant_valid(Unit,Bool,Bool,unit_target(Bool),key(two),x => (Unit{},{==}),x => (key_value(two,x),{==}),x => y => same => Ends.Ends{{==},{==}})

def ones(+n: Nat) -> Finite.Vec(Index.At(1n),n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Finite.Cell{Index.zero(0n),ones(p)}

def one_relation(-H: Data) -> Iso.Code<H,Index.At(1n)>:
  Iso.Code{x => y => {y == Index.zero(0n) : Index.At(1n)}}

def one_related(-H: Data, +n: Nat, +xs: Finite.Vec(H,n)) ->
    Batch.Related(Unit,Unit,H,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),one_relation(H),n,xs,ones(n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}},one_related(H,p,xt)}

def one_out(-H: Data, -x: H, -x2: H, -y: Index.At(1n), -y2: Index.At(1n),
              first: Iso.Rel<Unit,Unit,H,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),one_relation(H),x,y>,
              second: Iso.Rel<Unit,Unit,H,Index.At(1n),Embedding.point(H),Embedding.point(Index.At(1n)),one_relation(H),x2,y2>) -> {y == y2 : Index.At(1n)}:
  match first second:
    case Iso.Rel{Iso.Witness{one},ends} Iso.Rel{Iso.Witness{two},ends2}:
      Equal.trans(Index.At(1n),y,Index.zero(0n),y2,one,Equal.sym(Index.At(1n),y2,Index.zero(0n),two))

def collapse(-H: Data, -I: Data, +identity: Fn.Code<H,I>, single: @+x: H -> @+x2: H -> Key.Same(H,I,identity,x,x2)) ->
    Embedding.Embedding<H,Index.At(1n),I,Index.At(1n),identity,Fn.identity(Index.At(1n))>:
  Embedding.Embedding{one_relation(H),n => xs => (ones(n),one_related(H,n,xs)),
    x => x2 => y => y2 => same => first => second => one_out(H,x,x2,y,y2,first,second),
    x => x2 => y => y2 => same => first => second => single(x,x2)}

# [proof->req~predicate-examples~1]
def one_raw() -> Range.InRange(Bool,Bool,key(False{}),upper_one()):
  (Embedding.empty(Bool,Bool,key(False{})),collapse(Bool,Bool,key(False{}),x => x2 => {==}))

def to_fiber(-B: Data, -H: Data, -I: Data, +target: Fn.Code<H,B>, +identity: Fn.Code<H,I>, +range: Vocabulary.Range,
               bounds: Range.InRange(H,I,identity,range)) ->
    Range.InRange(Family.Fiber<Unit,B,H,Constant.span(B,H,target),Unit{}>,I,Fiber.key(Unit,B,H,I,Constant.span(B,H,target),identity,Unit{}),range):
  Range.iso_forward(Unit,B,H,Family.Fiber<Unit,B,H,Constant.span(B,H,target),Unit{}>,I,I,Constant.span(B,H,target),Fiber.span(Unit,B,H,Constant.span(B,H,target),Unit{}),identity,
    Fiber.key(Unit,B,H,I,Constant.span(B,H,target),identity,Unit{}),range,Constant.iso(B,H,I,target,identity),Constant.iso(B,H,I,target,identity),bounds)

def from_fiber(-B: Data, -H: Data, -I: Data, +target: Fn.Code<H,B>, +identity: Fn.Code<H,I>, +range: Vocabulary.Range,
                 bounds: Range.InRange(Family.Fiber<Unit,B,H,Constant.span(B,H,target),Unit{}>,I,Fiber.key(Unit,B,H,I,Constant.span(B,H,target),identity,Unit{}),range)) -> Range.InRange(H,I,identity,range):
  Range.iso_backward(Unit,B,H,Family.Fiber<Unit,B,H,Constant.span(B,H,target),Unit{}>,I,I,Constant.span(B,H,target),Fiber.span(Unit,B,H,Constant.span(B,H,target),Unit{}),identity,
    Fiber.key(Unit,B,H,I,Constant.span(B,H,target),identity,Unit{}),range,Constant.iso(B,H,I,target,identity),Constant.iso(B,H,I,target,identity),bounds)

def one_at(+a: Unit) -> Range.InRange(Family.Fiber<Unit,Unit,Bool,Constant.span(Unit,Bool,unit_target(Bool)),a>,Bool,Fiber.key(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,unit_target(Bool)),key(False{}),a),upper_one()):
  match a:
    case Unit{}:
      to_fiber(Unit,Bool,Bool,unit_target(Bool),key(False{}),upper_one(),one_raw())

# [proof->req~predicate-examples~1]
def one_multiplicity() -> Meaning.TargetMultiplicity(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,unit_target(Bool)),key(False{}),upper_one()):
  a => one_at(a)

def one_equal(+x: Index.At(1n), +y: Index.At(1n)) -> {x == y : Index.At(1n)}:
  match x y:
    case Index.ZeroIndex{} Index.ZeroIndex{}:
      {==}
    case Index.ZeroIndex{} Index.NextIndex{impossible}:
      Logic.absurd({x == y : Index.At(1n)},impossible)
    case Index.NextIndex{impossible} Index.ZeroIndex{}:
      Logic.absurd({x == y : Index.At(1n)},impossible)
    case Index.NextIndex{impossible} Index.NextIndex{other}:
      Logic.absurd({x == y : Index.At(1n)},impossible)

def two_reject_pair(-code: Iso.Code<Bool,Index.At(1n)>,
                     into: Iso.Into(Unit,Unit,Bool,Index.At(1n),Bool,Index.At(1n),Embedding.point(Bool),Embedding.point(Index.At(1n)),key(True{}),Fn.identity(Index.At(1n)),code),
                     result: Iso.PairAt(Unit,Unit,Bool,Index.At(1n),Embedding.point(Bool),Embedding.point(Index.At(1n)),code,False{},True{})) -> Empty:
  match result:
    case (+y,(+y2,(first,second))):
      Logic.false_true(into(False{},True{},y,y2,one_equal(y,y2),first,second))

def two_no_upper(e: Embedding.Embedding<Bool,Index.At(1n),Bool,Index.At(1n),key(True{}),Fn.identity(Index.At(1n))>) -> Empty:
  match e:
    case Embedding.Embedding{code,forth,out,into}:
      two_reject_pair(code,into,Batch.forth_pair(Unit,Unit,Bool,Index.At(1n),Embedding.point(Bool),Embedding.point(Index.At(1n)),code,forth,False{},True{}))

def two_no_raw(bounds: Range.InRange(Bool,Bool,key(True{}),upper_one())) -> Empty:
  match bounds:
    case (lower,upper):
      two_no_upper(upper)

# [proof->req~predicate-examples~1]
def two_no_multiplicity(multiplicity: Meaning.TargetMultiplicity(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,unit_target(Bool)),key(True{}),upper_one())) -> Empty:
  two_no_raw(from_fiber(Unit,Bool,Bool,unit_target(Bool),key(True{}),upper_one(),multiplicity(Unit{})))

# [proof->req~predicate-examples~1]
def condition_sound(+two: Bool, accepted: {Bool.not(two) == True{} : Bool}) ->
    Meaning.TargetMultiplicity(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,unit_target(Bool)),key(two),upper_one()):
  match two:
    case False{}:
      one_multiplicity()
    case True{}:
      Logic.absurd(Meaning.TargetMultiplicity(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,unit_target(Bool)),key(True{}),upper_one()),Logic.false_true(accepted))

# [proof->req~predicate-examples~1]
def condition_complete(+two: Bool, multiplicity: Meaning.TargetMultiplicity(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,unit_target(Bool)),key(two),upper_one())) -> {Bool.not(two) == True{} : Bool}:
  match two:
    case False{}:
      {==}
    case True{}:
      Logic.absurd({Bool.not(True{}) == True{} : Bool},two_no_multiplicity(multiplicity))

def exact_at(+n: Nat, +a: Unit) -> Range.InRange(Family.Fiber<Unit,Unit,Index.At(n),Constant.span(Unit,Index.At(n),unit_target(Index.At(n))),a>,Index.At(n),Fiber.key(Unit,Unit,Index.At(n),Index.At(n),Constant.span(Unit,Index.At(n),unit_target(Index.At(n))),Fn.identity(Index.At(n)),a),Vocabulary.Range{n,Vocabulary.Finite{n}}):
  match a:
    case Unit{}:
      to_fiber(Unit,Index.At(n),Index.At(n),unit_target(Index.At(n)),Fn.identity(Index.At(n)),Vocabulary.Range{n,Vocabulary.Finite{n}},Range.exact_finite(n))

# Includes the empty fiber at n=0, without omitting its source object.
# [proof->req~predicate-examples~1]
def exact_finite(+n: Nat) -> Meaning.TargetMultiplicity(Unit,Unit,Index.At(n),Index.At(n),Constant.span(Unit,Index.At(n),unit_target(Index.At(n))),Fn.identity(Index.At(n)),Vocabulary.Range{n,Vocabulary.Finite{n}}):
  a => exact_at(n,a)

def reversal() -> Raw.Code<Bool,Unit,Bool>:
  Raw.Code{Fn.identity(Bool),unit_target(Bool)}

def reversal_single(-a: Bool, x: Family.Fiber<Bool,Unit,Bool,reversal(),a>, y: Family.Fiber<Bool,Unit,Bool,reversal(),a>) ->
    Key.Same(Family.Fiber<Bool,Unit,Bool,reversal(),a>,Bool,Fiber.key(Bool,Unit,Bool,Bool,reversal(),Fn.identity(Bool),a),x,y):
  match x y:
    case Family.Fiber{h,owned} Family.Fiber{k,owned2}:
      Equal.trans(Bool,h,a,k,owned,Equal.sym(Bool,k,a,owned2))

# [proof->req~predicate-examples~1]
def reversal_target() -> Meaning.TargetMultiplicity(Bool,Unit,Bool,Bool,reversal(),Fn.identity(Bool),upper_one()):
  a => (Embedding.empty(Family.Fiber<Bool,Unit,Bool,reversal(),a>,Bool,Fiber.key(Bool,Unit,Bool,Bool,reversal(),Fn.identity(Bool),a)),
    collapse(Family.Fiber<Bool,Unit,Bool,reversal(),a>,Bool,Fiber.key(Bool,Unit,Bool,Bool,reversal(),Fn.identity(Bool),a),x => y => reversal_single(a,x,y)))

# [proof->req~predicate-examples~1]
def reversal_no_source(multiplicity: Meaning.SourceMultiplicity(Bool,Unit,Bool,Bool,reversal(),Fn.identity(Bool),upper_one())) -> Empty:
  two_no_raw(from_fiber(Bool,Bool,Bool,Fn.identity(Bool),Fn.identity(Bool),upper_one(),multiplicity(Unit{})))

def infinite_at(+lower: Nat, +a: Unit) -> Range.InRange(Family.Fiber<Unit,Unit,Nat,Constant.span(Unit,Nat,unit_target(Nat)),a>,Nat,Fiber.key(Unit,Unit,Nat,Nat,Constant.span(Unit,Nat,unit_target(Nat)),Fn.identity(Nat),a),Vocabulary.Range{lower,Vocabulary.Unbounded{}}):
  match a:
    case Unit{}:
      to_fiber(Unit,Nat,Nat,unit_target(Nat),Fn.identity(Nat),Vocabulary.Range{lower,Vocabulary.Unbounded{}},Natural.unbounded(lower))

# [proof->req~predicate-examples~1]
def infinite_unbounded(+lower: Nat) -> Meaning.TargetMultiplicity(Unit,Unit,Nat,Nat,Constant.span(Unit,Nat,unit_target(Nat)),Fn.identity(Nat),Vocabulary.Range{lower,Vocabulary.Unbounded{}}):
  a => infinite_at(lower,a)

# [proof->req~predicate-examples~1]
def infinite_no_finite(+lower: Nat, +upper: Nat, multiplicity: Meaning.TargetMultiplicity(Unit,Unit,Nat,Nat,Constant.span(Unit,Nat,unit_target(Nat)),Fn.identity(Nat),Vocabulary.Range{lower,Vocabulary.Finite{upper}})) -> Empty:
  Natural.no_finite(lower,upper,from_fiber(Unit,Nat,Nat,unit_target(Nat),Fn.identity(Nat),Vocabulary.Range{lower,Vocabulary.Finite{upper}},multiplicity(Unit{})))

def bool_tag(b: Bool) -> Nat:
  match b:
    case False{}:
      0n
    case True{}:
      1n

def read_index(-H: Data, +n: Nat, -code: Iso.Code<H,Index.At(n)>, -x: H,
                 result: Iso.ForwardAt(Unit,Unit,H,Index.At(n),Embedding.point(H),Embedding.point(Index.At(n)),code,x)) -> Nat:
  match result:
    case (y,rel):
      Index.value(n,y)

def observe_one(e: Embedding.Embedding<Bool,Index.At(1n),Bool,Index.At(1n),key(False{}),Fn.identity(Index.At(1n))>) -> Nat:
  read_index(Bool,1n,Embedding.code(Bool,Index.At(1n),Bool,Index.At(1n),key(False{}),Fn.identity(Index.At(1n)),e),True{},Embedding.forward(Bool,Index.At(1n),Bool,Index.At(1n),key(False{}),Fn.identity(Index.At(1n)),e,True{}))

def one_observation(bounds: Range.InRange(Bool,Bool,key(False{}),upper_one())) -> Nat:
  match bounds:
    case (lower,upper):
      observe_one(upper)

def finite_observation(e: Embedding.Embedding<Index.At(2n),Index.At(2n),Index.At(2n),Index.At(2n),Fn.identity(Index.At(2n)),Fn.identity(Index.At(2n))>) -> Nat:
  read_index(Index.At(2n),2n,Embedding.code(Index.At(2n),Index.At(2n),Index.At(2n),Index.At(2n),Fn.identity(Index.At(2n)),Fn.identity(Index.At(2n)),e),Index.next(1n,Index.zero(0n)),
    Embedding.forward(Index.At(2n),Index.At(2n),Index.At(2n),Index.At(2n),Fn.identity(Index.At(2n)),Fn.identity(Index.At(2n)),e,Index.next(1n,Index.zero(0n))))

def sixth() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def read_nat(-code: Iso.Code<Index.At(6n),Nat>, result: Iso.ForwardAt(Unit,Unit,Index.At(6n),Nat,Embedding.point(Index.At(6n)),Embedding.point(Nat),code,sixth())) -> Nat:
  match result:
    case (y,rel):
      y

def infinite_observation(e: Embedding.Embedding<Index.At(6n),Nat,Index.At(6n),Nat,Fn.identity(Index.At(6n)),Fn.identity(Nat)>) -> Nat:
  read_nat(Embedding.code(Index.At(6n),Nat,Index.At(6n),Nat,Fn.identity(Index.At(6n)),Fn.identity(Nat),e),Embedding.forward(Index.At(6n),Nat,Index.At(6n),Nat,Fn.identity(Index.At(6n)),Fn.identity(Nat),e,sixth()))

def main() -> List<&2,Nat>:
  [bool_tag(Two.candidate(False{})),bool_tag(Two.candidate(True{})),bool_tag(key_value(False{},True{})),bool_tag(key_value(True{},True{})),
   one_observation(one_raw()),finite_observation(Embedding.refl(Index.At(2n),Index.At(2n),Fn.identity(Index.At(2n)))),infinite_observation(Natural.lower(6n))]
