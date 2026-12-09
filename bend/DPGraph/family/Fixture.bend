import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as GraphFixture
import ../span/Span.bend as Span
import ../span/Iso.bend as Iso
import ../span/Fixture.bend as SpanFixture
import ./Family.bend as Family
import ./Equivalence.bend as Equivalence
import ./Dependent.bend as Dependent

# Two distinct indices in one source fiber evaluate to the same value.
def parallel() -> Family.Family<Bool,Bool,Bool>:
  Family.from_span(Bool,Bool,Bool,SpanFixture.parallel_span(Bool))

def parallel_member(+x: Bool) -> Family.Fiber<Bool,Bool,Bool,SpanFixture.parallel(Bool),False{}>:
  Family.Fiber{x,{==}}

# [proof->req~span-examples~1]
def parallel_distinct(eq: Family.SameIndex(Bool,Bool,Bool,SpanFixture.parallel(Bool),False{},parallel_member(False{}),parallel_member(True{}))) -> Empty:
  GraphFixture.false_true(eq)

def fiber_swap() -> Equivalence.Equivalence<Bool,Bool,Bool,Bool,SpanFixture.parallel(Bool),SpanFixture.parallel(Bool)>:
  Equivalence.fibers(Bool,Bool,Bool,Bool,SpanFixture.parallel(Bool),SpanFixture.parallel(Bool),SpanFixture.swap())

def assembled() -> Iso.Iso<Bool,Bool,Bool,Bool,SpanFixture.parallel(Bool),SpanFixture.parallel(Bool)>:
  Equivalence.assemble_families(Bool,Bool,Bool,Bool,parallel(),parallel(),fiber_swap())

# Ownership-dependent descriptions are intentionally unspecified off their fiber.
# Here each source owns one index; selecting the wrong owner changes the map.
def owned() -> Span.Code<Bool,Bool,Bool>:
  Span.Code{Fn.Code{x => x},Fn.Code{x => False{}}}

def owned_family() -> Family.Family<Bool,Bool,Bool>:
  Family.Family{owned(),(x => (x,{==}),x => (False{},{==}))}

def routing() -> Equivalence.Equivalence<Bool,Bool,Bool,Bool,owned(),owned()>:
  Equivalence.Equivalence{Equivalence.Code{a => x => a},Equivalence.Code{a => x => a},
    a => x => member => (a,({==},(Equal.sym(Bool,x,a,member),({==},{==})))),
    a => x => member => (a,({==},(Equal.sym(Bool,x,a,member),({==},{==}))))}

def routed() -> Iso.Iso<Bool,Bool,Bool,Bool,owned(),owned()>:
  Equivalence.assemble_families(Bool,Bool,Bool,Bool,owned_family(),owned_family(),routing())

type Mapping is Type:
  Mapping{+code: Fn.Code<Bool,Bool>, realizes: Fn.Realizes(Bool,Bool,code)}

def image(+q: Span.Code<Bool,Bool,Bool>, +r: Span.Code<Bool,Bool,Bool>, +f: Fn.Code<Bool,Bool>, +g: Fn.Code<Bool,Bool>, -x: Bool,
          point: Iso.Point(Bool,Bool,Bool,Bool,q,r,f,g,x)) ->
    Fn.RealizationAt(Bool,Bool,f,x):
  match q r f g:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{ff} Fn.Code{gg}:
      match point:
        case (y,(hy,rest)):
          (y,hy)

def mapping(+q: Span.Code<Bool,Bool,Bool>, +r: Span.Code<Bool,Bool,Bool>, e: Iso.Iso<Bool,Bool,Bool,Bool,q,r>) -> Mapping:
  match e:
    case Iso.Iso{f,g,forth,back}:
      Mapping{f,x => image(q,r,f,g,x,forth(x))}

# The candidate uses the actual fiberwise-to-global construction.
def candidate() -> Mapping:
  mapping(owned(),owned(),routed())

def mapping_code(m: Mapping) -> Fn.Code<Bool,Bool>:
  match m:
    case Mapping{code,realizes}:
      code

def candidate_code() -> Fn.Code<Bool,Bool>:
  mapping_code(candidate())

def observe(m: Mapping, +x: Bool) -> Bool:
  match m:
    case Mapping{code,realizes}:
      Fn.observe(Bool,Bool,code,x,realizes)

# A nonconstant dependent family: one Unit index at False, Nat indices at True.
def Index(a: Bool) -> Data:
  match a:
    case False{}:
      Unit
    case True{}:
      Nat

def eval(a: Bool, i: Index(a)) -> Nat:
  match a:
    case False{}:
      0n
    case True{}:
      i

def evaluation() -> Dependent.Realizes(Bool,Nat,Index,Dependent.Code{eval}):
  a => i => (eval(a,i),{==})

def dependent() -> Family.Family<Bool,Nat,Dependent.Head<Bool,Index>>:
  Dependent.embed(Bool,Nat,Index,Dependent.Code{eval},evaluation())

def dependent_map() -> Span.Code<Bool,Nat,Dependent.Head<Bool,Index>>:
  Span.underlying(Bool,Nat,Dependent.Head<Bool,Index>,Family.to_span(Bool,Nat,Dependent.Head<Bool,Index>,dependent()))

def dependent_value(+a: Bool, +i: Index(a)) -> Nat:
  Fn.read_value(Nat,eval(a,i),Dependent.target_realizer(Bool,Nat,Index,Dependent.Code{eval},evaluation(),Dependent.Head{a,i}))

def infinite() -> Family.Family<Bool,Nat,Nat>:
  Family.Family{Span.Code{Fn.Code{x => True{}},Fn.Code{x => x}},(x => (True{},{==}),x => (x,{==}))}

def no_false_fiber(i: Family.Fiber<Bool,Nat,Nat,Span.Code{Fn.Code{x => True{}},Fn.Code{x => x}},False{}>) -> Empty:
  match i:
    case Family.Fiber{x,member}:
      GraphFixture.false_true(Equal.sym(Bool,True{},False{},member))

def main() -> List<&2,Nat>:
  [GraphFixture.bool_tag(observe(candidate(),False{})),GraphFixture.bool_tag(observe(candidate(),True{})),
   dependent_value(False{},Unit{}),dependent_value(True{},5n),
   GraphFixture.bool_tag(SpanFixture.observe(Bool,Bool,assembled(),False{}))]
