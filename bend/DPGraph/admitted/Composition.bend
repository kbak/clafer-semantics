import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ./Span.bend as Span
import ./Pair.bend as Pair

# SoSyM B.2.1: every composable pair survives, including parallel links.
# [impl->req~span-composition~1]
def code(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
         q: Raw.Code<A,B,L>, r: Raw.Code<B,C,K>) -> Raw.Code<A,C,Pair.LinkPair<L,K>>:
  match q r:
    case Raw.Code{Fn.Code{qs},qt} Raw.Code{rs,Fn.Code{rt}}:
      Raw.Code{Fn.Code{p => qs(Pair.left(L,K,p))},Fn.Code{p => rt(Pair.right(L,K,p))}}

def Member(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
           -P: L -> Type, -Q: K -> Type, q: Raw.Code<A,B,L>, r: Raw.Code<B,C,K>, p: Pair.LinkPair<L,K>) -> Type:
  match q r p:
    case Raw.Code{qs,Fn.Code{qt}} Raw.Code{Fn.Code{rs},rt} Pair.LinkPair{l,k}:
      P(l) & (Q(k) & {qt(l) == rs(k) : B})

def realize_left(-L: Data, -K: Data, -A: Data, +f: Fn.Code<L,A>, real: Fn.Realizes(L,A,f), +p: Pair.LinkPair<L,K>) ->
    Fn.RealizationAt(Pair.LinkPair<L,K>,A,Fn.compose(Pair.LinkPair<L,K>,L,A,Fn.Code{x => Pair.left(L,K,x)},f),p):
  match f p:
    case Fn.Code{ff} Pair.LinkPair{l,k}:
      real(l)

def realize_right(-L: Data, -K: Data, -B: Data, +f: Fn.Code<K,B>, real: Fn.Realizes(K,B,f), +p: Pair.LinkPair<L,K>) ->
    Fn.RealizationAt(Pair.LinkPair<L,K>,B,Fn.compose(Pair.LinkPair<L,K>,K,B,Fn.Code{x => Pair.right(L,K,x)},f),p):
  match f p:
    case Fn.Code{ff} Pair.LinkPair{l,k}:
      real(k)

def valid(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
          +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, qv: Raw.Valid(A,B,L,q), rv: Raw.Valid(B,C,K,r)) ->
    Raw.Valid(A,C,Pair.LinkPair<L,K>,code(A,B,C,L,K,q,r)):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match qv:
        case (qsv,qtv):
          match rv:
            case (rsv,rtv):
              (p => realize_left(L,K,A,Fn.Code{qs},qsv,p),p => realize_right(L,K,C,Fn.Code{rt},rtv,p))

def identity(-A: Data) -> Raw.Code<A,A,A>:
  Raw.Code{Fn.identity(A),Fn.identity(A)}

def identity_span(-A: Data) -> Span.Span<A,A,A,x => Unit>:
  Span.Span{identity(A),(Fn.realize_identity(A),Fn.realize_identity(A))}

# [impl->req~span-relation-composition~1]
def RelComp(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
            -P: L -> Type, -Q: K -> Type, -q: Raw.Code<A,B,L>, -r: Raw.Code<B,C,K>, -a: A, -c: C) -> Type:
  &b: B -> (Span.Red(A,B,L,P,q,a,b) & Span.Red(B,C,K,Q,r,b,c))

def red_finish(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
               -P: L -> Type, -Q: K -> Type, -qs: L -> A, -qt: L -> B, -rs: K -> B, -rt: K -> C,
               +l: L, +k: K, -a: A, -c: C, pl: P(l), qk: Q(k),
               eq: {qt(l) == rs(k) : B}, hs: {qs(l) == a : A}, ht: {rt(k) == c : C},
               image: &b: B -> {b == qt(l) : B}) ->
    RelComp(A,B,C,L,K,P,Q,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Raw.Code{Fn.Code{rs},Fn.Code{rt}},a,c):
  match image:
    case (b,hb):
      +e: {b == qt(l) : B} = hb
      (b,((l,(pl,(hs,Equal.sym(B,b,qt(l),e)))),
          (k,(qk,(Equal.trans(B,rs(k),qt(l),b,Equal.sym(B,qt(l),rs(k),eq),Equal.sym(B,b,qt(l),e)),ht)))))

# Adopted Q1 correction: reduction is existential composition, unconditionally.
# [proof->req~span-relation-composition~1]
def red_forward(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
                -P: L -> Type, -Q: K -> Type, +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>,
                qt_live: Fn.Realizes(L,B,Raw.target(A,B,L,q)), -a: A, -c: C,
                red: Span.Red(A,C,Pair.LinkPair<L,K>,p => Member(A,B,C,L,K,P,Q,q,r,p),code(A,B,C,L,K,q,r),a,c)) ->
    RelComp(A,B,C,L,K,P,Q,q,r,a,c):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match red:
        case (Pair.LinkPair{l,k},((pl,(qk,eq)),(hs,ht))):
          red_finish(A,B,C,L,K,P,Q,qs,qt,rs,rt,l,k,a,c,pl,qk,eq,hs,ht,qt_live(l))

# [proof->req~span-relation-composition~1]
def red_backward(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
                 -P: L -> Type, -Q: K -> Type, +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, -a: A, -c: C,
                 red: RelComp(A,B,C,L,K,P,Q,q,r,a,c)) ->
    Span.Red(A,C,Pair.LinkPair<L,K>,p => Member(A,B,C,L,K,P,Q,q,r,p),code(A,B,C,L,K,q,r),a,c):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match red:
        case (b,((l,(pl,(hs,ht))),(k,(qk,(hs2,ht2))))):
          (Pair.LinkPair{l,k},((pl,(qk,Equal.trans(B,qt(l),b,rs(k),ht,Equal.sym(B,rs(k),b,hs2)))),(hs,ht2)))

# [impl->req~span-composition~1]
def compose(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
            -P: L -> Type, -Q: K -> Type, +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>,
            qv: Raw.Valid(A,B,L,q), rv: Raw.Valid(B,C,K,r)) ->
    Span.Span<A,C,Pair.LinkPair<L,K>,p => Member(A,B,C,L,K,P,Q,q,r,p)>:
  Span.Span{code(A,B,C,L,K,q,r),valid(A,B,C,L,K,q,r,qv,rv)}

# [proof->req~span-composition~1]
def certificate_independent(-L: Data, -K: Data, -P: Pair.LinkPair<L,K> -> Type,
                            +p: Pair.LinkPair<L,K>, h: P(p), h2: P(p)) ->
    Span.Same(Pair.LinkPair<L,K>,P,Span.Element{p,h},Span.Element{p,h2}):
  {==}

# The constructor retains the supplied indices, with live admission evidence.
def join(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
         -P: L -> Type, -Q: K -> Type, +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>,
         +l: L, +k: K, member: Member(A,B,C,L,K,P,Q,q,r,Pair.LinkPair{l,k})) ->
    Span.Element<Pair.LinkPair<L,K>,p => Member(A,B,C,L,K,P,Q,q,r,p)>:
  Span.Element{Pair.LinkPair{l,k},member}
