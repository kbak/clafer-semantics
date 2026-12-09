import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ./Span.bend as Span
import ./Bijection.bend as Bij
import ./Functional.bend as Fun
import ./Pair.bend as Pair
import ./Composition.bend as Comp

def drop_left(-A: Data, -L: Data) -> Fn.Code<Pair.LinkPair<A,L>,L>:
  Fn.Code{p => Pair.right(A,L,p)}

def attach_left(-A: Data, -B: Data, -L: Data, q: Raw.Code<A,B,L>) -> Fn.Code<L,Pair.LinkPair<A,L>>:
  match q:
    case Raw.Code{Fn.Code{s},t}:
      Fn.Code{l => Pair.LinkPair{s(l),l}}

def left_forth(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, +p: Pair.LinkPair<A,L>,
               member: Comp.Member(A,A,B,A,L,x => Unit,P,Comp.identity(A),q,p)) ->
    &l: L -> (P(l) & Bij.Rel(A,B,Pair.LinkPair<A,L>,L,Comp.code(A,A,B,A,L,Comp.identity(A),q),q,
      Fun.graph(Pair.LinkPair<A,L>,L,drop_left(A,L),attach_left(A,B,L,q)),p,l)):
  match q p:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Pair.LinkPair{a,l}:
      match member:
        case (unit,(pl,eq)):
          +e: {a == s(l) : A} = eq
          (l,(pl,(Bij.Witness{({==},Pair.ext(A,L,a,s(l),l,l,e,{==}))},Span.Ends{e,{==}})))

def left_back(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, +l: L,
              member: P(l), image: Fn.RealizationAt(L,A,Raw.source(A,B,L,q),l)) ->
    &p: Pair.LinkPair<A,L> -> (Comp.Member(A,A,B,A,L,x => Unit,P,Comp.identity(A),q,p) &
      Bij.Rel(A,B,Pair.LinkPair<A,L>,L,Comp.code(A,A,B,A,L,Comp.identity(A),q),q,
        Fun.graph(Pair.LinkPair<A,L>,L,drop_left(A,L),attach_left(A,B,L,q)),p,l)):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match image:
        case (a,eq):
          +e: {a == s(l) : A} = eq
          (Pair.LinkPair{a,l},((Unit{},(member,e)),
            (Bij.Witness{({==},Pair.ext(A,L,a,s(l),l,l,e,{==}))},Span.Ends{e,{==}})))

# Units preserve the original index; the new object index is its actual endpoint.
# [proof->req~span-composition~1]
def left_unit(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, live: Fn.Realizes(L,A,Raw.source(A,B,L,q))) ->
    Bij.Bijection<A,B,Pair.LinkPair<A,L>,L,Comp.code(A,A,B,A,L,Comp.identity(A),q),q,
      p => Comp.Member(A,A,B,A,L,x => Unit,P,Comp.identity(A),q,p),P>:
  Fun.build(A,B,Pair.LinkPair<A,L>,L,Comp.code(A,A,B,A,L,Comp.identity(A),q),q,
    p => Comp.Member(A,A,B,A,L,x => Unit,P,Comp.identity(A),q,p),P,drop_left(A,L),attach_left(A,B,L,q),
    p => member => left_forth(A,B,L,P,q,p,member),
    l => member => left_back(A,B,L,P,q,l,member,live(l)))

def drop_right(-B: Data, -L: Data) -> Fn.Code<Pair.LinkPair<L,B>,L>:
  Fn.Code{p => Pair.left(L,B,p)}

def attach_right(-A: Data, -B: Data, -L: Data, q: Raw.Code<A,B,L>) -> Fn.Code<L,Pair.LinkPair<L,B>>:
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      Fn.Code{l => Pair.LinkPair{l,t(l)}}

def right_forth(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, +p: Pair.LinkPair<L,B>,
                member: Comp.Member(A,B,B,L,B,P,x => Unit,q,Comp.identity(B),p)) ->
    &l: L -> (P(l) & Bij.Rel(A,B,Pair.LinkPair<L,B>,L,Comp.code(A,B,B,L,B,q,Comp.identity(B)),q,
      Fun.graph(Pair.LinkPair<L,B>,L,drop_right(B,L),attach_right(A,B,L,q)),p,l)):
  match q p:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Pair.LinkPair{l,b}:
      match member:
        case (pl,(unit,eq)):
          +e: {b == t(l) : B} = Equal.sym(B,t(l),b,eq)
          (l,(pl,(Bij.Witness{({==},Pair.ext(L,B,l,l,b,t(l),{==},e))},Span.Ends{{==},e})))

def right_back(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, +l: L,
               member: P(l), image: Fn.RealizationAt(L,B,Raw.target(A,B,L,q),l)) ->
    &p: Pair.LinkPair<L,B> -> (Comp.Member(A,B,B,L,B,P,x => Unit,q,Comp.identity(B),p) &
      Bij.Rel(A,B,Pair.LinkPair<L,B>,L,Comp.code(A,B,B,L,B,q,Comp.identity(B)),q,
        Fun.graph(Pair.LinkPair<L,B>,L,drop_right(B,L),attach_right(A,B,L,q)),p,l)):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match image:
        case (b,eq):
          +e: {b == t(l) : B} = eq
          (Pair.LinkPair{l,b},((member,(Unit{},Equal.sym(B,b,t(l),e))),
            (Bij.Witness{({==},Pair.ext(L,B,l,l,b,t(l),{==},e))},Span.Ends{{==},e})))

# [proof->req~span-composition~1]
def right_unit(-A: Data, -B: Data, -L: Data, -P: L -> Type, +q: Raw.Code<A,B,L>, live: Fn.Realizes(L,B,Raw.target(A,B,L,q))) ->
    Bij.Bijection<A,B,Pair.LinkPair<L,B>,L,Comp.code(A,B,B,L,B,q,Comp.identity(B)),q,
      p => Comp.Member(A,B,B,L,B,P,x => Unit,q,Comp.identity(B),p),P>:
  Fun.build(A,B,Pair.LinkPair<L,B>,L,Comp.code(A,B,B,L,B,q,Comp.identity(B)),q,
    p => Comp.Member(A,B,B,L,B,P,x => Unit,q,Comp.identity(B),p),P,drop_right(B,L),attach_right(A,B,L,q),
    p => member => right_forth(A,B,L,P,q,p,member),
    l => member => right_back(A,B,L,P,q,l,member,live(l)))
