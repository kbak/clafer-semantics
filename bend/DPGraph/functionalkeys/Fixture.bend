import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ../bagkeys/Members.bend as Members
import ../bagkeys/Meaning.bend as Meaning
import ./Function.bend as Function
import ./Tuple.bend as Tuple
import ./Selection.bend as Selection
import ./Normalize.bend as Normalize

# Finite remarriage witness from the existing functional-key requirement.
type Person is Data:
  Wife{}
  Husband{}

type DateValue is Data:
  Earlier{}
  Later{}

type Field is Data:
  WifeField{}
  HusbandField{}
  DateField{}

def Target(field: Field) -> Data:
  match field:
    case WifeField{}:
      Person
    case HusbandField{}:
      Person
    case DateField{}:
      DateValue

def date(b: Bool) -> DateValue:
  match b:
    case False{}:
      Earlier{}
    case True{}:
      Later{}

def date_tag(d: DateValue) -> Bool:
  match d:
    case Earlier{}:
      False{}
    case Later{}:
      True{}

def date_roundtrip(+b: Bool) -> {date_tag(date(b)) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def date_injective(+a: Bool, +b: Bool, same: {date(a) == date(b) : DateValue}) -> {a == b : Bool}:
  Equal.trans(Bool,a,date_tag(date(a)),b,Equal.sym(Bool,date_tag(date(a)),a,date_roundtrip(a)),
    Equal.trans(Bool,date_tag(date(a)),date_tag(date(b)),b,Equal.cong(DateValue,Bool,date_tag,date(a),date(b),same),date_roundtrip(b)))

# The mutation erases the distinguishing date while preserving the full binding.
def candidate_date(b: Bool) -> DateValue:
  date(b)

def triple_value(field: Field, b: Bool) -> Target(field):
  match field:
    case WifeField{}:
      Wife{}
    case HusbandField{}:
      Husband{}
    case DateField{}:
      candidate_date(b)

def faithful_value(field: Field, b: Bool) -> Target(field):
  match field:
    case WifeField{}:
      Wife{}
    case HusbandField{}:
      Husband{}
    case DateField{}:
      date(b)

def triple() -> Tuple.Code<Field,Bool,Target>:
  Tuple.Code{triple_value}

def faithful() -> Tuple.Code<Field,Bool,Target>:
  Tuple.Code{faithful_value}

def faithful_injective() -> Tuple.Injective(Field,Bool,Target,faithful()):
  a => b => same => date_injective(a,b,same(DateField{}))

# [proof->req~predicate-key-functional~1]
def faithful_key() -> Meaning.KeyLaw(Field,Bool,Target,Tuple.Sources(Field,Bool),Tuple.Sources(Field,Bool),Tuple.members(Field,Bool,Target,faithful())):
  Tuple.key_of_injective(Field,Bool,Target,faithful(),faithful_injective())

def triple_valid() -> Members.Valid(Field,Bool,Target,Tuple.Sources(Field,Bool),Tuple.Sources(Field,Bool),Tuple.members(Field,Bool,Target,triple())):
  field => Function.valid(Bool,Target(field),Tuple.component(Field,Bool,Target,triple(),field),b => (triple_value(field,b),{==}))

def Persons(field: Bool) -> Data:
  Person

def spouse_value(field: Bool, b: Bool) -> Person:
  match field:
    case False{}:
      Wife{}
    case True{}:
      Husband{}

def spouses() -> Tuple.Code<Bool,Bool,Persons>:
  Tuple.Code{spouse_value}

def spouse_same(+field: Bool) -> Function.ValueSame(Bool,Person,Tuple.component(Bool,Bool,Persons,spouses(),field),False{},True{}):
  match field:
    case False{}:
      {==}
    case True{}:
      {==}

# [proof->req~predicate-key-functional~1]
def spouses_rejected(key: Meaning.KeyLaw(Bool,Bool,Persons,Tuple.Sources(Bool,Bool),Tuple.Sources(Bool,Bool),Tuple.members(Bool,Bool,Persons,spouses()))) -> Empty:
  Logic.false_true(Tuple.key_to_injective(Bool,Bool,Persons,spouses(),key)(False{},True{},spouse_same))

def collapsed_value(field: Field, b: Bool) -> Target(field):
  match field:
    case WifeField{}:
      Wife{}
    case HusbandField{}:
      Husband{}
    case DateField{}:
      Earlier{}

def collapsed() -> Tuple.Code<Field,Bool,Target>:
  Tuple.Code{collapsed_value}

def collapsed_same(+field: Field) -> Function.ValueSame(Bool,Target(field),Tuple.component(Field,Bool,Target,collapsed(),field),False{},True{}):
  match field:
    case WifeField{}:
      {==}
    case HusbandField{}:
      {==}
    case DateField{}:
      {==}

# [proof->req~predicate-key-functional~1]
def collapsed_rejected(key: Meaning.KeyLaw(Field,Bool,Target,Tuple.Sources(Field,Bool),Tuple.Sources(Field,Bool),Tuple.members(Field,Bool,Target,collapsed()))) -> Empty:
  Logic.false_true(Tuple.key_to_injective(Field,Bool,Target,collapsed(),key)(False{},True{},collapsed_same))

# Raw supports need not be bijective: each source has two support certificates
# for its one semantic link, retaining a separately represented target value.
def Head() -> Data:
  Pair.LinkPair<Bool,Bool>

def duplicate_span(+f: Fn.Code<Bool,DateValue>) -> Raw.Code<Bool,DateValue,Head()>:
  Raw.Code{Fn.Code{Pair.left(Bool,Bool)},Fn.compose(Head(),Bool,DateValue,Fn.Code{Pair.left(Bool,Bool)},f)}

def duplicate_key() -> Fn.Code<Head(),Bool>:
  Fn.Code{Pair.left(Bool,Bool)}

def duplicate_source() -> Fn.Realizes(Head(),Bool,duplicate_key()):
  h => (Pair.left(Bool,Bool,h),{==})

def duplicate_total(+f: Fn.Code<Bool,DateValue>) -> Unary.Total(Bool,DateValue,Head(),duplicate_span(f)):
  a => (Pair.LinkPair{a,False{}},{==})

def duplicate_single(+f: Fn.Code<Bool,DateValue>) -> Unary.SingleValued(Bool,DateValue,Head(),Bool,duplicate_span(f),duplicate_key()):
  x => y => same => same

def duplicate_respect(+f: Fn.Code<Bool,DateValue>, +x: Head(), +y: Head(), +same: Key.Same(Head(),Bool,duplicate_key(),x,y)) -> Ends.Ends<Bool,DateValue,Head(),Head(),duplicate_span(f),duplicate_span(f),x,y>:
  match f:
    case Fn.Code{ff}:
      Ends.Ends{same,Equal.cong(Bool,DateValue,ff,Pair.left(Bool,Bool,x),Pair.left(Bool,Bool,y),same)}

def duplicate_valid(+f: Fn.Code<Bool,DateValue>, live: Fn.Realizes(Bool,DateValue,f)) -> Key.Valid(Bool,DateValue,Head(),Bool,duplicate_span(f),duplicate_key()):
  ((duplicate_source(),Fn.realize_compose(Head(),Bool,DateValue,duplicate_key(),f,duplicate_source(),live)),
    (duplicate_source(),x => y => same => duplicate_respect(f,x,y,same)))

def duplicate_certificate(+f: Fn.Code<Bool,DateValue>) -> Normalize.Certificate<Bool,DateValue,Head(),duplicate_span(f),f>:
  match f:
    case Fn.Code{ff}:
      Normalize.Certificate{
        x => y => ((Pair.left(Bool,Bool,x),Ends.Ends{{==},{==}}),(Pair.left(Bool,Bool,y),Ends.Ends{{==},{==}})),
        a => b => ((Pair.LinkPair{a,False{}},Ends.Ends{{==},{==}}),(Pair.LinkPair{b,True{}},Ends.Ends{{==},{==}}))}

def duplicate_iso(+f: Fn.Code<Bool,DateValue>) -> Iso.Iso<Bool,DateValue,Head(),Bool,Bool,Bool,duplicate_span(f),Function.span(Bool,DateValue,f),duplicate_key(),Fn.identity(Bool)>:
  Normalize.iso(Bool,DateValue,Head(),Bool,duplicate_span(f),duplicate_key(),f,duplicate_certificate(f),
    x => y => same => duplicate_respect(f,x,y,same),duplicate_single(f))

def selected(+a: Bool) -> Selection.At<Bool,DateValue,Head(),duplicate_span(Fn.Code{candidate_date}),a>:
  Selection.choose(Bool,DateValue,Head(),duplicate_span(Fn.Code{candidate_date}),duplicate_total(Fn.Code{candidate_date}),
    Fn.realize_compose(Head(),Bool,DateValue,duplicate_key(),Fn.Code{candidate_date},duplicate_source(),b => (candidate_date(b),{==})))(a)

def selected_value(+a: Bool) -> DateValue:
  Selection.value(Bool,DateValue,Head(),duplicate_span(Fn.Code{candidate_date}),a,selected(a))

def normalized_value(+a: Bool) -> DateValue:
  Fn.observe(Bool,DateValue,Fn.Code{candidate_date},a,
    Normalize.realize(Bool,DateValue,Head(),duplicate_span(Fn.Code{candidate_date}),Fn.Code{candidate_date},duplicate_certificate(Fn.Code{candidate_date}),
      Fn.realize_compose(Head(),Bool,DateValue,duplicate_key(),Fn.Code{candidate_date},duplicate_source(),b => (candidate_date(b),{==}))))

def read_image(-f: Fn.Code<Bool,DateValue>, -relation: Iso.Code<Head(),Bool>, -x: Head(),
    result: Iso.ForwardAt(Bool,DateValue,Head(),Bool,duplicate_span(f),Function.span(Bool,DateValue,f),relation,x)) -> Bool:
  match result:
    case (a,related):
      a

def duplicate_image(+x: Head()) -> Bool:
  read_image(Fn.Code{candidate_date},Normalize.relation(Head(),Bool),x,
    Iso.forward(Bool,DateValue,Head(),Bool,Bool,Bool,duplicate_span(Fn.Code{candidate_date}),Function.span(Bool,DateValue,Fn.Code{candidate_date}),duplicate_key(),Fn.identity(Bool),duplicate_iso(Fn.Code{candidate_date}),x))

# Empty and singleton source cases do not require an inhabited target domain.
def empty_injective(-N: Data, -B: N -> Data, +f: Tuple.Code<N,Empty,B>) -> Tuple.Injective(N,Empty,B,f):
  a => b => same => Logic.absurd({a == b : Empty},a)

def unit_injective(-N: Data, -B: N -> Data, +f: Tuple.Code<N,Unit,B>) -> Tuple.Injective(N,Unit,B,f):
  Tuple.of_subsingleton(N,Unit,B,f,Support.unit_equal)

def NoTargets(i: Empty) -> Data:
  Empty

def zero(-A: Data) -> Tuple.Code<Empty,A,NoTargets>:
  Tuple.Code{i => a => i}

def zero_unit() -> Tuple.Injective(Empty,Unit,NoTargets,zero(Unit)):
  unit_injective(Empty,NoTargets,zero(Unit))

def zero_bool_rejected(injective: Tuple.Injective(Empty,Bool,NoTargets,zero(Bool))) -> Empty:
  Logic.false_true(Tuple.zero_to_subsingleton(Bool,NoTargets,zero(Bool),injective)(False{},True{}))

def Nats(i: Unit) -> Data:
  Nat

def natural() -> Tuple.Code<Unit,Nat,Nats>:
  Tuple.Code{i => n => n}

def natural_injective() -> Tuple.Injective(Unit,Nat,Nats,natural()):
  a => b => same => same(Unit{})

def natural_key() -> Meaning.KeyLaw(Unit,Nat,Nats,Tuple.Sources(Unit,Nat),Tuple.Sources(Unit,Nat),Tuple.members(Unit,Nat,Nats,natural())):
  Tuple.key_of_injective(Unit,Nat,Nats,natural(),natural_injective())

def natural_value(+n: Nat) -> Nat:
  Fn.observe(Nat,Nat,Tuple.component(Unit,Nat,Nats,natural(),Unit{}),n,Fn.realize_identity(Nat))

def person_tag(p: Person) -> Nat:
  match p:
    case Wife{}:
      0n
    case Husband{}:
      1n

def main() -> List<&2,Nat>:
  [person_tag(triple_value(WifeField{},False{})),person_tag(triple_value(WifeField{},True{})),
   person_tag(triple_value(HusbandField{},False{})),person_tag(triple_value(HusbandField{},True{})),
   Logic.bool_tag(date_tag(normalized_value(False{}))),Logic.bool_tag(date_tag(selected_value(True{}))),
   Logic.bool_tag(duplicate_image(Pair.LinkPair{True{},True{}})),natural_value(5n)]
