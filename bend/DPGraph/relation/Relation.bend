import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Span
import ../admitted/Pair.bend as Pair

type Evidence<-P: Type> is Type:
  Evidence{proof: P}

# SoSyM B.1 Theorem 2: endpoint pairs are the raw identities of a relation span.
def code(-A: Data, -B: Data) -> Raw.Code<A,B,Pair.LinkPair<A,B>>:
  Raw.Code{Fn.Code{Pair.left(A,B)},Fn.Code{Pair.right(A,B)}}

def Member(-A: Data, -B: Data, -R: A -> B -> Type, p: Pair.LinkPair<A,B>) -> Type:
  match p:
    case Pair.LinkPair{a,b}:
      Evidence<R(a,b)>

def realize_source(-A: Data, -B: Data, p: Pair.LinkPair<A,B>) -> Fn.RealizationAt(Pair.LinkPair<A,B>,A,Raw.source(A,B,Pair.LinkPair<A,B>,code(A,B)),p):
  match p:
    case Pair.LinkPair{a,b}:
      (a,{==})

def realize_target(-A: Data, -B: Data, p: Pair.LinkPair<A,B>) -> Fn.RealizationAt(Pair.LinkPair<A,B>,B,Raw.target(A,B,Pair.LinkPair<A,B>,code(A,B)),p):
  match p:
    case Pair.LinkPair{a,b}:
      (b,{==})

# [impl->req~span-set-valuedness~1]
def of_relation(-A: Data, -B: Data, -R: A -> B -> Type) -> Span.Span<A,B,Pair.LinkPair<A,B>,p => Member(A,B,R,p)>:
  Span.Span{code(A,B),(p => realize_source(A,B,p),p => realize_target(A,B,p))}

# [proof->req~span-set-valuedness~1]
def red_forward(-A: Data, -B: Data, -R: A -> B -> Type, -a: A, -b: B,
                red: Span.Red(A,B,Pair.LinkPair<A,B>,p => Member(A,B,R,p),code(A,B),a,b)) -> R(a,b):
  match red:
    case (Pair.LinkPair{x,y},(Evidence{member},(hs,ht))):
      %hs : R(_,b)
      %ht : R(x,_)
      member

# [proof->req~span-set-valuedness~1]
def red_backward(-A: Data, -B: Data, -R: A -> B -> Type, +a: A, +b: B, member: R(a,b)) ->
    Span.Red(A,B,Pair.LinkPair<A,B>,p => Member(A,B,R,p),code(A,B),a,b):
  (Pair.LinkPair{a,b},(Evidence{member},({==},{==})))

def Injective(-A: Data, -B: Data, -L: Data, -P: L -> Type, -q: Raw.Code<A,B,L>) -> Type:
  @+x: L -> P(x) -> @+y: L -> P(y) -> Span.Ends<A,B,L,L,q,q,x,y> -> {x == y : L}

def pair_ext(-A: Data, -B: Data, +x: Pair.LinkPair<A,B>, +y: Pair.LinkPair<A,B>,
             es: {Pair.left(A,B,x) == Pair.left(A,B,y) : A}, et: {Pair.right(A,B,x) == Pair.right(A,B,y) : B}) -> {x == y : Pair.LinkPair<A,B>}:
  match x y:
    case Pair.LinkPair{a,b} Pair.LinkPair{a2,b2}:
      Pair.ext(A,B,a,a2,b,b2,es,et)

# [proof->req~span-set-valuedness~1]
def injective(-A: Data, -B: Data, -R: A -> B -> Type, +x: Pair.LinkPair<A,B>, xm: Member(A,B,R,x),
              +y: Pair.LinkPair<A,B>, ym: Member(A,B,R,y), ends: Span.Ends<A,B,Pair.LinkPair<A,B>,Pair.LinkPair<A,B>,code(A,B),code(A,B),x,y>) -> {x == y : Pair.LinkPair<A,B>}:
  match ends:
    case Span.Ends{es,et}:
      pair_ext(A,B,x,y,es,et)
