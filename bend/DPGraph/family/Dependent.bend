import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Span
import ./Family.bend as Family

# Any native dependent index family supplies a total index carrier by a sum.
# No bound or uniform index type is required.
type Head<-A: Data, -I: @a: A -> Data> is Data:
  Head{+source: A, +index: I(source)}

type Code<-A: Data, -B: Data, -I: @a: A -> Data> is Data:
  Code{-eval: @a: A -> I(a) -> B}

def Realizes(-A: Data, -B: Data, -I: @a: A -> Data, f: Code<A,B,I>) -> Type:
  match f:
    case Code{eval}:
      @+a: A -> @+i: I(a) -> (&b: B -> {b == eval(a,i) : B})

def source(-A: Data, -I: @a: A -> Data, h: Head<A,I>) -> A:
  match h:
    case Head{a,i}:
      a

def apply(-A: Data, -B: Data, -I: @a: A -> Data, f: @a: A -> I(a) -> B, h: Head<A,I>) -> B:
  match h:
    case Head{a,i}:
      f(a,i)

def sum(-A: Data, -B: Data, -I: @a: A -> Data, f: Code<A,B,I>) -> Span.Code<A,B,Head<A,I>>:
  match f:
    case Code{eval}:
      Span.Code{Fn.Code{x => source(A,I,x)},Fn.Code{x => apply(A,B,I,eval,x)}}

def source_realizer(-A: Data, -I: @a: A -> Data, h: Head<A,I>) ->
    &a: A -> {a == source(A,I,h) : A}:
  match h:
    case Head{a,i}:
      (a,{==})

def target_realizer(-A: Data, -B: Data, -I: @a: A -> Data, +f: Code<A,B,I>, rf: Realizes(A,B,I,f), +h: Head<A,I>) ->
    Fn.RealizationAt(Head<A,I>,B,Span.target(A,B,Head<A,I>,sum(A,B,I,f)),h):
  match f:
    case Code{eval}:
      match h:
        case Head{a,i}:
          rf(a,i)

# [impl->req~span-family-correspondence~1]
def embed(-A: Data, -B: Data, -I: @a: A -> Data, +f: Code<A,B,I>, rf: Realizes(A,B,I,f)) -> Family.Family<A,B,Head<A,I>>:
  match f:
    case Code{eval}:
      Family.Family{sum(A,B,I,Code{eval}),(x => source_realizer(A,I,x),x => target_realizer(A,B,I,Code{eval},rf,x))}

# Membership evidence does not change the underlying dependent-sum index.
# [proof->req~span-family-correspondence~1]
def member(-A: Data, -B: Data, -I: @a: A -> Data, +f: Code<A,B,I>, +a: A, +i: I(a)) ->
    Family.Fiber<A,B,Head<A,I>,sum(A,B,I,f),a>:
  match f:
    case Code{eval}:
      Family.Fiber{Head{a,i},{==}}
