import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Span
import ../span/Iso.bend as Iso
import ./Family.bend as Family

# Source-indexed actions are descriptions, not live correctness certificates.
type Code<-A: Data, -L: Data, -K: Data> is Data:
  Code{-run: A -> L -> K}

# A certified bijection in one source fiber. Its inverse law compares original
# index identities, so ownership-certificate differences are immaterial.
def Point(-A: Data, -B: Data, -L: Data, -K: Data,
          q: Span.Code<A,B,L>, r: Span.Code<A,B,K>,
          f: Code<A,L,K>, g: Code<A,K,L>, -a: A, -x: L) -> Type:
  match q r f g:
    case Span.Code{qs,Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Code{ff} Code{gg}:
      &y: K -> ({y == ff(a,x) : K} & ({gg(a,y) == x : L} &
        ({rs(y) == a : A} & {rt(y) == qt(x) : B})))

# [impl->req~span-family-correspondence~1]
type Equivalence<-A: Data, -B: Data, -L: Data, -K: Data,
                 -q: Span.Code<A,B,L>, -r: Span.Code<A,B,K>> is Type:
  Equivalence{+forward: Code<A,L,K>, +backward: Code<A,K,L>,
    forth: @+a: A -> @+x: L -> Family.Member(A,B,L,q,a,x) -> Point(A,B,L,K,q,r,forward,backward,a,x),
    back: @+a: A -> @+y: K -> Family.Member(A,B,K,r,a,y) -> Point(A,B,K,L,r,q,backward,forward,a,y)}

def indexed(-A: Data, -L: Data, -K: Data, f: Fn.Code<L,K>) -> Code<A,L,K>:
  match f:
    case Fn.Code{ff}:
      Code{a => x => ff(x)}

def fiber_point(-A: Data, -B: Data, -L: Data, -K: Data,
                +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>,
                +f: Fn.Code<L,K>, +g: Fn.Code<K,L>, -a: A, -x: L,
                member: Family.Member(A,B,L,q,a,x), image: Iso.Point(A,B,L,K,q,r,f,g,x)) ->
    Point(A,B,L,K,q,r,indexed(A,L,K,f),indexed(A,K,L,g),a,x):
  match q r f g:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{ff} Fn.Code{gg}:
      match image:
        case (y,(hy,(iy,(sy,ty)))):
          (y,(hy,(iy,(Equal.trans(A,rs(y),qs(x),a,sy,member),ty))))

# [proof->req~span-family-correspondence~1]
def fibers(-A: Data, -B: Data, -L: Data, -K: Data,
           +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>, e: Iso.Iso<A,B,L,K,q,r>) -> Equivalence<A,B,L,K,q,r>:
  match e:
    case Iso.Iso{f,g,forth,back}:
      Equivalence{indexed(A,L,K,f),indexed(A,K,L,g),
        a => x => member => fiber_point(A,B,L,K,q,r,f,g,a,x,member,forth(x)),
        a => y => member => fiber_point(A,B,K,L,r,q,g,f,a,y,member,back(y))}

def global(-A: Data, -B: Data, -L: Data, -K: Data, q: Span.Code<A,B,L>, f: Code<A,L,K>) -> Fn.Code<L,K>:
  match q f:
    case Span.Code{Fn.Code{s},t} Code{ff}:
      Fn.Code{x => ff(s(x),x)}

def assemble_finish(-A: Data, -B: Data, -L: Data, -K: Data,
                    -qs: L -> A, -qt: L -> B, -rs: K -> A, -rt: K -> B,
                    -f: A -> L -> K, -g: A -> K -> L, -a: A, -x: L,
                    +owner: {a == qs(x) : A},
                    image: &y: K -> ({y == f(a,x) : K} & ({g(a,y) == x : L} &
                      ({rs(y) == a : A} & {rt(y) == qt(x) : B})))) ->
    &y: K -> ({y == f(qs(x),x) : K} & ({g(rs(y),y) == x : L} &
      ({rs(y) == qs(x) : A} & {rt(y) == qt(x) : B}))):
  match image:
    case (y,(hy,(iy,(sy,ty)))):
      +member: {rs(y) == a : A} = sy
      (y,(Equal.trans(K,y,f(a,x),f(qs(x),x),hy,Equal.cong(A,K,a => f(a,x),a,qs(x),owner)),
        (Equal.trans(L,g(rs(y),y),g(a,y),x,Equal.cong(A,L,a => g(a,y),rs(y),a,member),iy),
          (Equal.trans(A,rs(y),a,qs(x),member,owner),ty))))

def assemble_step(-A: Data, -B: Data, -L: Data, -K: Data,
                  +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>, +f: Code<A,L,K>, +g: Code<A,K,L>, +x: L,
                  forth: @+a: A -> @+l: L -> Family.Member(A,B,L,q,a,l) -> Point(A,B,L,K,q,r,f,g,a,l),
                  owner: Fn.RealizationAt(L,A,Span.source(A,B,L,q),x)) ->
    Iso.Point(A,B,L,K,q,r,global(A,B,L,K,q,f),global(A,B,K,L,r,g),x):
  match q r f g:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Code{ff} Code{gg}:
      match owner:
        case (a,ha):
          +eq: {a == qs(x) : A} = ha
          assemble_finish(A,B,L,K,qs,qt,rs,rt,ff,gg,a,x,eq,forth(a,x,Equal.sym(A,a,qs(x),eq)))

# The ownership maps are evaluated live, never by promoting their descriptions.
# [proof->req~span-family-correspondence~1]
def assemble(-A: Data, -B: Data, -L: Data, -K: Data,
             +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>,
             ownerq: Fn.Realizes(L,A,Span.source(A,B,L,q)),
             ownerr: Fn.Realizes(K,A,Span.source(A,B,K,r)), e: Equivalence<A,B,L,K,q,r>) -> Iso.Iso<A,B,L,K,q,r>:
  match e:
    case Equivalence{f,g,forth,back}:
      Iso.Iso{global(A,B,L,K,q,f),global(A,B,K,L,r,g),
        x => assemble_step(A,B,L,K,q,r,f,g,x,forth,ownerq(x)),
        y => assemble_step(A,B,K,L,r,q,g,f,y,back,ownerr(y))}

def Between(-A: Data, -B: Data, -L: Data, -K: Data,
            q: Family.Family<A,B,L>, r: Family.Family<A,B,K>) -> Type:
  match q r:
    case Family.Family{qc,qv} Family.Family{rc,rv}:
      Equivalence<A,B,L,K,qc,rc>

# [proof->req~span-family-correspondence~1]
def assemble_families(-A: Data, -B: Data, -L: Data, -K: Data,
                      q: Family.Family<A,B,L>, r: Family.Family<A,B,K>, e: Between(A,B,L,K,q,r)) ->
    Iso.Between(A,B,L,K,Family.to_span(A,B,L,q),Family.to_span(A,B,K,r)):
  match q r:
    case Family.Family{Span.Code{qs,qt},(qowner,qeval)} Family.Family{Span.Code{rs,rt},(rowner,reval)}:
      assemble(A,B,L,K,Span.Code{qs,qt},Span.Code{rs,rt},qowner,rowner,e)

# [proof->req~span-family-correspondence~1]
def span_roundtrip(-A: Data, -B: Data, -L: Data, q: Span.Span<A,B,L>) ->
    Iso.Between(A,B,L,L,Family.to_span(A,B,L,Family.from_span(A,B,L,q)),q):
  match q:
    case Span.Span{code,valid}:
      Iso.refl(A,B,L,code)

# [proof->req~span-family-correspondence~1]
def family_roundtrip(-A: Data, -B: Data, -L: Data, q: Family.Family<A,B,L>) ->
    Between(A,B,L,L,Family.from_span(A,B,L,Family.to_span(A,B,L,q)),q):
  match q:
    case Family.Family{code,valid}:
      fibers(A,B,L,L,code,code,Iso.refl(A,B,L,code))

def iso_forward(-A: Data, -B: Data, -L: Data, -K: Data, -q: Span.Code<A,B,L>, -r: Span.Code<A,B,K>, e: Iso.Iso<A,B,L,K,q,r>) -> Fn.Code<L,K>:
  match e:
    case Iso.Iso{f,g,forth,back}:
      f

def iso_backward(-A: Data, -B: Data, -L: Data, -K: Data, -q: Span.Code<A,B,L>, -r: Span.Code<A,B,K>, e: Iso.Iso<A,B,L,K,q,r>) -> Fn.Code<K,L>:
  match e:
    case Iso.Iso{f,g,forth,back}:
      g

def forward(-A: Data, -B: Data, -L: Data, -K: Data, -q: Span.Code<A,B,L>, -r: Span.Code<A,B,K>, e: Equivalence<A,B,L,K,q,r>) -> Code<A,L,K>:
  match e:
    case Equivalence{f,g,forth,back}:
      f

def backward(-A: Data, -B: Data, -L: Data, -K: Data, -q: Span.Code<A,B,L>, -r: Span.Code<A,B,K>, e: Equivalence<A,B,L,K,q,r>) -> Code<A,K,L>:
  match e:
    case Equivalence{f,g,forth,back}:
      g

def SameAt(-A: Data, -L: Data, -K: Data, f: Code<A,L,K>, g: Code<A,L,K>, -a: A, -x: L) -> Data:
  match f g:
    case Code{ff} Code{gg}:
      {ff(a,x) == gg(a,x) : K}
