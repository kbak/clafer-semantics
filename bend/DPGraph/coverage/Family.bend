import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../support/Core.bend as Key

# SoSyM Table 3 and B.1: members may have independent arbitrary domains.
# Indexed descriptions retain all link identities, including parallel links.
# [impl->req~span-representation~1]
type Code<-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data> is Data:
  Code{-source: @i: N -> H(i) -> A(i),
       -target: @i: N -> H(i) -> B,
       -identity: @i: N -> H(i) -> I(i)}

def member(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data,
             family: Code<N,B,A,H,I>, -i: N) -> Raw.Code<A(i),B,H(i)>:
  match family:
    case Code{s,t,k}:
      Raw.Code{Fn.Code{h => s(i,h)},Fn.Code{h => t(i,h)}}

def key(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data,
          family: Code<N,B,A,H,I>, -i: N) -> Fn.Code<H(i),I(i)>:
  match family:
    case Code{s,t,k}:
      Fn.Code{h => k(i,h)}

def TargetAt(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data,
               family: Code<N,B,A,H,I>, -i: N, -h: H(i), -b: B) -> Data:
  match family:
    case Code{s,t,k}:
      {t(i,h) == b : B}

def TargetSame(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data,
                 family: Code<N,B,A,H,I>, -i: N, -j: N, -h: H(i), -k: H(j)) -> Data:
  match family:
    case Code{s,t,key}:
      {t(i,h) == t(j,k) : B}

# Validity is checked independently for every represented member.
# [impl->req~span-representation~1]
def Valid(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -I: N -> Data,
            +family: Code<N,B,A,H,I>) -> Type:
  @+i: N -> Key.Valid(A(i),B,H(i),I(i),member(N,B,A,H,I,family,i),key(N,B,A,H,I,family,i))

# Target equality can compare different members of different presentations.
def Between(-N: Data, -B: Data, -A: N -> Data, -H: N -> Data, -K: N -> Data, -I: N -> Data, -J: N -> Data,
              first: Code<N,B,A,H,I>, second: Code<N,B,A,K,J>, -i: N, -j: N, -h: H(i), -k: K(j)) -> Data:
  match first second:
    case Code{fs,ft,fk} Code{gs,gt,gk}:
      {ft(i,h) == gt(j,k) : B}
