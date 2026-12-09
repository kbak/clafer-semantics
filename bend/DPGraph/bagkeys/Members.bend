import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../support/Core.bend as Key

# SoSyM Table 3: a key family has one source and independent target domains.
# [impl->req~predicate-key~1]
type Code<-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data> is Data:
  Code{-source: @i: N -> H(i) -> A,
       -target: @i: N -> H(i) -> B(i),
       -identity: @i: N -> H(i) -> I(i)}

def member(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
             family: Code<N,A,B,H,I>, -i: N) -> Raw.Code<A,B(i),H(i)>:
  match family:
    case Code{s,t,k}:
      Raw.Code{Fn.Code{h => s(i,h)},Fn.Code{h => t(i,h)}}

def key(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
          family: Code<N,A,B,H,I>, -i: N) -> Fn.Code<H(i),I(i)>:
  match family:
    case Code{s,t,k}:
      Fn.Code{h => k(i,h)}

# [impl->req~span-representation~1]
def Valid(-N: Data, -A: Data, -B: N -> Data, -H: N -> Data, -I: N -> Data,
            +family: Code<N,A,B,H,I>) -> Type:
  @+i: N -> Key.Valid(A,B(i),H(i),I(i),member(N,A,B,H,I,family,i),key(N,A,B,H,I,family,i))
