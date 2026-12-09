import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Span
import ./Relation.bend as Relation

# Equal evaluations identify original indices inside each admitted source fiber.
def Injective(-A: Data, -B: Data, -L: Data, -P: L -> Type, q: Raw.Code<A,B,L>) -> Type:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      @+a: A -> @+x: L -> P(x) -> {s(x) == a : A} ->
      @+y: L -> P(y) -> {s(y) == a : A} -> {t(x) == t(y) : B} -> {x == y : L}

# [proof->req~span-family-correspondence~1]
def of_joint(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
             inj: Relation.Injective(A,B,L,P,q)) -> Injective(A,B,L,P,q):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      a => x => px => sx => y => py => sy => eq =>
        inj(x,px,y,py,Span.Ends{Equal.trans(A,s(x),a,s(y),sx,Equal.sym(A,s(y),a,sy)),eq})

def at(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
       inj: Injective(A,B,L,P,q), +x: L, px: P(x), +y: L, py: P(y),
       ends: Span.Ends<A,B,L,L,q,q,x,y>, image: Fn.RealizationAt(L,A,Raw.source(A,B,L,q),x)) -> {x == y : L}:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match ends:
        case Span.Ends{es,et}:
          match image:
            case (a,eq):
              +hs: {s(x) == a : A} = Equal.sym(A,a,s(x),eq)
              inj(a,x,px,hs,y,py,Equal.trans(A,s(y),s(x),a,Equal.sym(A,s(x),s(y),es),hs),et)

# [proof->req~span-family-correspondence~1]
def to_joint(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>,
             live: Fn.Realizes(L,A,Raw.source(A,B,L,q)), inj: Injective(A,B,L,P,q)) -> Relation.Injective(A,B,L,P,q):
  x => px => y => py => ends => at(A,B,L,P,q,inj,x,px,y,py,ends,live(x))
