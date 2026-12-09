import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../family/Family.bend as Family
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ../bagkeys/Fiber.bend as Fiber
import ../bagkeys/Bag.bend as Bag
import ../bagkeys/Members.bend as Members
import ../bagkeys/Meaning.bend as Meaning
import ../bagkeys/Transport.bend as Transport
import ../signature/Index.bend as Index
import ./Function.bend as Function
import ./Tuple.bend as Tuple
import ./Selection.bend as Selection
import ./Normalize.bend as Normalize
import ./Family.bend as FunctionalFamily
import ./Fixture.bend as Fixture

law function_total:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  Unary.Total(A,B,A,Function.span(A,B,f))

law function_single:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  Unary.SingleValued(A,B,A,A,Function.span(A,B,f),Fn.identity(A))

law function_valid:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  for live: Fn.Realizes(A,B,f)
  Key.Valid(A,B,A,A,Function.span(A,B,f),Fn.identity(A))

law function_bag_to_value:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  for +a: A
  for +b: A
  for e: Bag.BagEquiv(A,B,A,A,A,A,Function.span(A,B,f),Function.span(A,B,f),Fn.identity(A),Fn.identity(A),a,b)
  Function.ValueSame(A,B,f,a,b)

law function_bag_of_value:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  for +a: A
  for +b: A
  for +same: Function.ValueSame(A,B,f,a,b)
  Bag.BagEquiv(A,B,A,A,A,A,Function.span(A,B,f),Function.span(A,B,f),Fn.identity(A),Fn.identity(A),a,b)

law tuple_key_to_injective:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for +f: Tuple.Code<N,A,B>
  for key: Meaning.KeyLaw(N,A,B,Tuple.Sources(N,A),Tuple.Sources(N,A),Tuple.members(N,A,B,f))
  Tuple.Injective(N,A,B,f)

law tuple_key_of_injective:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for +f: Tuple.Code<N,A,B>
  for injective: Tuple.Injective(N,A,B,f)
  Meaning.KeyLaw(N,A,B,Tuple.Sources(N,A),Tuple.Sources(N,A),Tuple.members(N,A,B,f))

law tuple_of_subsingleton:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for +f: Tuple.Code<N,A,B>
  for single: Meaning.SourceSubsingleton(A)
  Tuple.Injective(N,A,B,f)

law tuple_zero_to_subsingleton:
  for -A: Data
  for -B: Index.At(0n) -> Data
  for +f: Tuple.Code<Index.At(0n),A,B>
  for injective: Tuple.Injective(Index.At(0n),A,B,f)
  Meaning.SourceSubsingleton(A)

law selection_choose:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for total: Unary.Total(A,B,H,q)
  for target: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  (@+a: A -> Selection.At<A,B,H,q,a>)

law selection_realize:
  for -A: Data
  for -B: Data
  for -H: Data
  for -q: Raw.Code<A,B,H>
  for selected: @+a: A -> Selection.At<A,B,H,q,a>
  Fn.Realizes(A,B,Selection.code(A,B,H,q,selected))

law selection_unique:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for -a: A
  for single: Unary.SingleValued(A,B,H,I,q,key)
  for respect: Key.Respect(A,B,H,I,q,key)
  for +selected: Selection.At<A,B,H,q,a>
  for +x: H
  for source: Family.Member(A,B,H,q,a,x)
  Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),x,Selection.value(A,B,H,q,a,selected))

law selection_selection_same:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for -a: A
  for single: Unary.SingleValued(A,B,H,I,q,key)
  for respect: Key.Respect(A,B,H,I,q,key)
  for +left: Selection.At<A,B,H,q,a>
  for +right: Selection.At<A,B,H,q,a>
  {Selection.value(A,B,H,q,a,left) == Selection.value(A,B,H,q,a,right) : B}

law normalize_iso:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +f: Fn.Code<A,B>
  for cert: Normalize.Certificate<A,B,H,q,f>
  for respect: Key.Respect(A,B,H,I,q,key)
  for single: Unary.SingleValued(A,B,H,I,q,key)
  Iso.Iso<A,B,H,A,I,A,q,Function.span(A,B,f),key,Fn.identity(A)>

law normalize_total:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for +f: Fn.Code<A,B>
  for cert: Normalize.Certificate<A,B,H,q,f>
  Unary.Total(A,B,H,q)

law normalize_red_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for +f: Fn.Code<A,B>
  for -a: A
  for -b: B
  for cert: Normalize.Certificate<A,B,H,q,f>
  for red: Raw.Red(A,B,H,q,a,b)
  Normalize.ValueAt(A,B,f,a,b)

law normalize_red_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for +f: Fn.Code<A,B>
  for +a: A
  for -b: B
  for cert: Normalize.Certificate<A,B,H,q,f>
  for value: Normalize.ValueAt(A,B,f,a,b)
  Raw.Red(A,B,H,q,a,b)

law normalize_realize:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for +f: Fn.Code<A,B>
  for cert: Normalize.Certificate<A,B,H,q,f>
  for target: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  Fn.Realizes(A,B,f)

law family_key_to_tuple:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for -H: N -> Data
  for -I: N -> Data
  for +q: Members.Code<N,A,B,H,I>
  for +f: Tuple.Code<N,A,B>
  for isos: FunctionalFamily.Isos(N,A,B,H,I,q,f)
  for key: Meaning.KeyLaw(N,A,B,H,I,q)
  Tuple.Injective(N,A,B,f)

law family_key_of_tuple:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for -H: N -> Data
  for -I: N -> Data
  for +q: Members.Code<N,A,B,H,I>
  for +f: Tuple.Code<N,A,B>
  for isos: FunctionalFamily.Isos(N,A,B,H,I,q,f)
  for injective: Tuple.Injective(N,A,B,f)
  Meaning.KeyLaw(N,A,B,H,I,q)

law family_normalizations:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for -H: N -> Data
  for -I: N -> Data
  for +q: Members.Code<N,A,B,H,I>
  for +f: Tuple.Code<N,A,B>
  for inputs: @+i: N -> (FunctionalFamily.Input(N,A,B,H,I,q,f,i) & FunctionalFamily.Input(N,A,B,H,I,q,f,i))
  FunctionalFamily.Isos(N,A,B,H,I,q,f)

law faithful_key:
  Meaning.KeyLaw(Fixture.Field,Bool,Fixture.Target,Tuple.Sources(Fixture.Field,Bool),Tuple.Sources(Fixture.Field,Bool),Tuple.members(Fixture.Field,Bool,Fixture.Target,Fixture.faithful()))

law spouses_rejected:
  for key: Meaning.KeyLaw(Bool,Bool,Fixture.Persons,Tuple.Sources(Bool,Bool),Tuple.Sources(Bool,Bool),Tuple.members(Bool,Bool,Fixture.Persons,Fixture.spouses()))
  Empty

law collapsed_rejected:
  for key: Meaning.KeyLaw(Fixture.Field,Bool,Fixture.Target,Tuple.Sources(Fixture.Field,Bool),Tuple.Sources(Fixture.Field,Bool),Tuple.members(Fixture.Field,Bool,Fixture.Target,Fixture.collapsed()))
  Empty

law duplicate_total:
  for +f: Fn.Code<Bool,Fixture.DateValue>
  Unary.Total(Bool,Fixture.DateValue,Fixture.Head(),Fixture.duplicate_span(f))

law duplicate_single:
  for +f: Fn.Code<Bool,Fixture.DateValue>
  Unary.SingleValued(Bool,Fixture.DateValue,Fixture.Head(),Bool,Fixture.duplicate_span(f),Fixture.duplicate_key())

law duplicate_valid:
  for +f: Fn.Code<Bool,Fixture.DateValue>
  for live: Fn.Realizes(Bool,Fixture.DateValue,f)
  Key.Valid(Bool,Fixture.DateValue,Fixture.Head(),Bool,Fixture.duplicate_span(f),Fixture.duplicate_key())

law duplicate_certificate:
  for +f: Fn.Code<Bool,Fixture.DateValue>
  Normalize.Certificate<Bool,Fixture.DateValue,Fixture.Head(),Fixture.duplicate_span(f),f>

law duplicate_iso:
  for +f: Fn.Code<Bool,Fixture.DateValue>
  Iso.Iso<Bool,Fixture.DateValue,Fixture.Head(),Bool,Bool,Bool,Fixture.duplicate_span(f),Function.span(Bool,Fixture.DateValue,f),Fixture.duplicate_key(),Fn.identity(Bool)>

law empty_injective:
  for -N: Data
  for -B: N -> Data
  for +f: Tuple.Code<N,Empty,B>
  Tuple.Injective(N,Empty,B,f)

law unit_injective:
  for -N: Data
  for -B: N -> Data
  for +f: Tuple.Code<N,Unit,B>
  Tuple.Injective(N,Unit,B,f)

law zero_unit:
  Tuple.Injective(Empty,Unit,Fixture.NoTargets,Fixture.zero(Unit))

law zero_bool_rejected:
  for injective: Tuple.Injective(Empty,Bool,Fixture.NoTargets,Fixture.zero(Bool))
  Empty

law natural_injective:
  Tuple.Injective(Unit,Nat,Fixture.Nats,Fixture.natural())

law natural_key:
  Meaning.KeyLaw(Unit,Nat,Fixture.Nats,Tuple.Sources(Unit,Nat),Tuple.Sources(Unit,Nat),Tuple.members(Unit,Nat,Fixture.Nats,Fixture.natural()))

law candidate_key:
  Meaning.KeyLaw(Fixture.Field,Bool,Fixture.Target,Tuple.Sources(Fixture.Field,Bool),Tuple.Sources(Fixture.Field,Bool),Tuple.members(Fixture.Field,Bool,Fixture.Target,Fixture.triple()))

law triple_valid:
  Members.Valid(Fixture.Field,Bool,Fixture.Target,Tuple.Sources(Fixture.Field,Bool),Tuple.Sources(Fixture.Field,Bool),Tuple.members(Fixture.Field,Bool,Fixture.Target,Fixture.triple()))

law selected:
  for +a: Bool
  Selection.At<Bool,Fixture.DateValue,Fixture.Head(),Fixture.duplicate_span(Fn.Code{Fixture.candidate_date}),a>

law selected_value:
  for +a: Bool
  {Fixture.selected_value(a) == Fixture.date(a) : Fixture.DateValue}

law normalized_value:
  for +a: Bool
  {Fixture.normalized_value(a) == Fixture.date(a) : Fixture.DateValue}

law duplicate_image:
  for +x: Fixture.Head()
  {Fixture.duplicate_image(x) == Pair.left(Bool,Bool,x) : Bool}

law natural_value:
  for +n: Nat
  {Fixture.natural_value(n) == n : Nat}

law observations:
  {Fixture.main() == [0n,0n,1n,1n,0n,1n,1n,5n] : List<&2,Nat>}
