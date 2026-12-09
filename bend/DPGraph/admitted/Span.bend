import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw

# Head membership is separate from identity: admitted links compare raw indices,
# never their membership certificates. The old presentation is the Unit case.
# [impl->req~span-representation~1]
type Span<-A: Data, -B: Data, -L: Data, -P: L -> Type> is Type:
  Span{+code: Raw.Code<A,B,L>, endpoints: Raw.Valid(A,B,L,code)}

type Element<-L: Data, -P: L -> Type> is Type:
  Element{+index: L, member: P(index)}

def Same(-L: Data, -P: L -> Type, x: Element<L,P>, y: Element<L,P>) -> Data:
  match x y:
    case Element{xi,xp} Element{yi,yp}:
      {xi == yi : L}

def full(-A: Data, -B: Data, -L: Data, q: Raw.Span<A,B,L>) -> Span<A,B,L,x => Unit>:
  match q:
    case Raw.Span{code,endpoints}:
      Span{code,endpoints}

def EqAt(-L: Data, -K: Data, -A: Data, f: Fn.Code<L,A>, g: Fn.Code<K,A>, -x: L, -y: K) -> Data:
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      {ff(x) == gg(y) : A}

type Ends<-A: Data, -B: Data, -L: Data, -K: Data,
          -q: Raw.Code<A,B,L>, -r: Raw.Code<A,B,K>, -x: L, -y: K> is Data:
  Ends{+source: EqAt(L,K,A,Raw.source(A,B,L,q),Raw.source(A,B,K,r),x,y),
       +target: EqAt(L,K,B,Raw.target(A,B,L,q),Raw.target(A,B,K,r),x,y)}

def ends_refl(-A: Data, -B: Data, -L: Data, +q: Raw.Code<A,B,L>, -x: L) -> Ends<A,B,L,L,q,q,x,x>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      Ends{{==},{==}}

def ends_sym(-A: Data, -B: Data, -L: Data, -K: Data,
             +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, -x: L, -y: K, e: Ends<A,B,L,K,q,r,x,y>) -> Ends<A,B,K,L,r,q,y,x>:
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match e:
        case Ends{s,t}:
          Ends{Equal.sym(A,qs(x),rs(y),s),Equal.sym(B,qt(x),rt(y),t)}

def ends_trans(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
               +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, -x: L, -y: K, -z: M,
               e: Ends<A,B,L,K,q,r,x,y>, f: Ends<A,B,K,M,r,s,y,z>) -> Ends<A,B,L,M,q,s,x,z>:
  match q r s:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Raw.Code{Fn.Code{ss},Fn.Code{st}}:
      match e f:
        case Ends{es,et} Ends{fs,ft}:
          Ends{Equal.trans(A,qs(x),rs(y),ss(z),es,fs),Equal.trans(B,qt(x),rt(y),st(z),et,ft)}

def Red(-A: Data, -B: Data, -L: Data, -P: L -> Type, q: Raw.Code<A,B,L>, -a: A, -b: B) -> Type:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      &x: L -> (P(x) & ({s(x) == a : A} & {t(x) == b : B}))

def underlying(-A: Data, -B: Data, -L: Data, -P: L -> Type, q: Span<A,B,L,P>) -> Raw.Code<A,B,L>:
  match q:
    case Span{code,endpoints}:
      code
