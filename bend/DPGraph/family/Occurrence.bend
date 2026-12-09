import Base
import ./Dependent.bend as Dependent
import ./Family.bend as Family

# SoSyM B.1 Definitions 3–5 and Theorem 1: a fiber's semantic identity is
# its original dependent-sum occurrence. Ownership proofs add no occurrences.
# Packed equality is explicit: this module does not assert generic UIP or that
# equality of packed dependent indices implies native equality in one fiber.

def transport(-A: Data, -I: @a: A -> Data, -a: A, -b: A, same: {a == b : A}, i: I(a)) -> I(b):
  %same : I(_)
  i

# [impl->req~span-family-correspondence~1]
def packed(-A: Data, -I: @a: A -> Data, +a: A, i: I(a)) -> Dependent.Head<A,I>:
  Dependent.Head{a,i}

# The identity relation is fixed independently of any indexing implementation.
# [impl->req~span-representation~1]
def Same(-A: Data, -I: @a: A -> Data, -a: A, -i: I(a), -j: I(a)) -> Data:
  {Dependent.Head{a,i} == Dependent.Head{a,j} : Dependent.Head<A,I>}

# [proof->req~span-family-correspondence~1]
def cast_packed(-A: Data, -I: @a: A -> Data, +a: A, -b: A, +same: {a == b : A}, +i: I(a)) ->
    {Dependent.Head{a,i} == Dependent.Head{b,transport(A,I,a,b,same,i)} : Dependent.Head<A,I>}:
  %p@same : {Dependent.Head{a,i} == Dependent.Head{_,transport(A,I,a,_,p,i)} : Dependent.Head<A,I>}
  {==}

def index_at(-A: Data, -I: @a: A -> Data, -a: A, +h: Dependent.Head<A,I>,
    owned: {Dependent.source(A,I,h) == a : A}) -> I(a):
  match h:
    case Dependent.Head{b,i}: transport(A,I,b,a,owned,i)

# [impl->req~span-family-correspondence~1]
def index(-A: Data, -B: Data, -I: @a: A -> Data, +code: Dependent.Code<A,B,I>, -a: A,
    fiber: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>) -> I(a):
  match code:
    case Dependent.Code{eval}:
      match fiber:
        case Family.Fiber{h,owned}: index_at(A,I,a,h,owned)

def key(-A: Data, -B: Data, -I: @a: A -> Data, +code: Dependent.Code<A,B,I>, +a: A,
    fiber: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>) -> Dependent.Head<A,I>:
  packed(A,I,a,index(A,B,I,code,a,fiber))

def occurrence_at(-A: Data, -I: @a: A -> Data, +a: A, +h: Dependent.Head<A,I>,
    +owned: {Dependent.source(A,I,h) == a : A}) ->
    {h == packed(A,I,a,index_at(A,I,a,h,owned)) : Dependent.Head<A,I>}:
  match h:
    case Dependent.Head{b,i}: cast_packed(A,I,b,a,owned,i)

# Transport preserves the complete original occurrence, including repeated targets.
# [proof->req~span-family-correspondence~1]
# [proof->req~span-representation~1]
def occurrence(-A: Data, -B: Data, -I: @a: A -> Data, +code: Dependent.Code<A,B,I>, +a: A,
    +fiber: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>) ->
    {Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,fiber) == key(A,B,I,code,a,fiber) : Dependent.Head<A,I>}:
  match code:
    case Dependent.Code{eval}:
      match fiber:
        case Family.Fiber{h,owned}: occurrence_at(A,I,a,h,owned)

# Different ownership certificates for the same original key give the same
# semantic output key. No equality of those certificates is required.
# [proof->req~span-representation~1]
def coherent(-A: Data, -B: Data, -I: @a: A -> Data, +code: Dependent.Code<A,B,I>, +a: A,
    +f: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>,
    +g: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>,
    same: Family.SameIndex(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,f,g)) ->
    Same(A,I,a,index(A,B,I,code,a,f),index(A,B,I,code,a,g)):
  Equal.trans(Dependent.Head<A,I>,key(A,B,I,code,a,f),Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,f),key(A,B,I,code,a,g),
    Equal.sym(Dependent.Head<A,I>,Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,f),key(A,B,I,code,a,f),occurrence(A,B,I,code,a,f)),
    Equal.trans(Dependent.Head<A,I>,Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,f),Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,g),key(A,B,I,code,a,g),same,occurrence(A,B,I,code,a,g)))

# [proof->req~span-representation~1]
def injective(-A: Data, -B: Data, -I: @a: A -> Data, +code: Dependent.Code<A,B,I>, +a: A,
    +f: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>,
    +g: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>,
    same: Same(A,I,a,index(A,B,I,code,a,f),index(A,B,I,code,a,g))) ->
    Family.SameIndex(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,f,g):
  Equal.trans(Dependent.Head<A,I>,Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,f),key(A,B,I,code,a,f),Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,g),occurrence(A,B,I,code,a,f),
    Equal.trans(Dependent.Head<A,I>,key(A,B,I,code,a,f),key(A,B,I,code,a,g),Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,g),same,
      Equal.sym(Dependent.Head<A,I>,Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,g),key(A,B,I,code,a,g),occurrence(A,B,I,code,a,g))))

# [impl->req~span-family-correspondence~1]
def backward(-A: Data, -B: Data, -I: @a: A -> Data, +code: Dependent.Code<A,B,I>, +a: A, +i: I(a)) ->
    Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>:
  Dependent.member(A,B,I,code,a,i)

# This particular round trip gives native equality of the original fiber index.
# [proof->req~span-family-correspondence~1]
def backward_index(-A: Data, -B: Data, -I: @a: A -> Data, +code: Dependent.Code<A,B,I>, +a: A, +i: I(a)) ->
    {index(A,B,I,code,a,backward(A,B,I,code,a,i)) == i : I(a)}:
  match code:
    case Dependent.Code{eval}: {==}

# The other round trip compares original semantic keys, not proof certificates.
# [proof->req~span-family-correspondence~1]
def roundtrip(-A: Data, -B: Data, -I: @a: A -> Data, +code: Dependent.Code<A,B,I>, +a: A,
    +fiber: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>) ->
    Family.SameIndex(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,
      backward(A,B,I,code,a,index(A,B,I,code,a,fiber)),fiber):
  match code:
    case Dependent.Code{eval}:
      Equal.sym(Dependent.Head<A,I>,Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,fiber),key(A,B,I,code,a,fiber),occurrence(A,B,I,code,a,fiber))

# [proof->req~span-family-correspondence~1]
def target_action(-A: Data, -B: Data, -I: @a: A -> Data, -eval: @a: A -> I(a) -> B, +a: A,
    +fiber: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,Dependent.Code{eval}),a>) ->
    {eval(a,index(A,B,I,Dependent.Code{eval},a,fiber)) == Dependent.apply(A,B,I,eval,Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,Dependent.Code{eval}),a,fiber)) : B}:
  Equal.cong(Dependent.Head<A,I>,B,Dependent.apply(A,B,I,eval),
    key(A,B,I,Dependent.Code{eval},a,fiber),Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,Dependent.Code{eval}),a,fiber),
    Equal.sym(Dependent.Head<A,I>,Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,Dependent.Code{eval}),a,fiber),key(A,B,I,Dependent.Code{eval},a,fiber),occurrence(A,B,I,Dependent.Code{eval},a,fiber)))
