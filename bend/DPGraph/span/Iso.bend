import Base
import ../semantic/Function.bend as Fn
import ./Span.bend as Span

# A live image, roundtrip identity, and both endpoint equations are returned
# together. This allows composition without copying affine proof functions.
def Point(-A: Data, -B: Data, -L: Data, -K: Data,
          q: Span.Code<A,B,L>, r: Span.Code<A,B,K>,
          f: Fn.Code<L,K>, g: Fn.Code<K,L>, -x: L) -> Type:
  match q r f g:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{ff} Fn.Code{gg}:
      &y: K -> ({y == ff(x) : K} & ({gg(y) == x : L} &
        ({rs(y) == qs(x) : A} & {rt(y) == qt(x) : B})))

# [impl->req~span-representation~1]
type Iso<-A: Data, -B: Data, -L: Data, -K: Data,
         -q: Span.Code<A,B,L>, -r: Span.Code<A,B,K>> is Type:
  Iso{+forward: Fn.Code<L,K>, +backward: Fn.Code<K,L>,
      forth: @+x: L -> Point(A,B,L,K,q,r,forward,backward,x),
      back: @+y: K -> Point(A,B,K,L,r,q,backward,forward,y)}

# [proof->req~span-representation~1]
def refl(-A: Data, -B: Data, -L: Data, +q: Span.Code<A,B,L>) -> Iso<A,B,L,L,q,q>:
  match q:
    case Span.Code{Fn.Code{s},Fn.Code{t}}:
      Iso{Fn.identity(L),Fn.identity(L),
        x => (x,({==},({==},({==},{==})))),
        x => (x,({==},({==},({==},{==}))))}

# [proof->req~span-representation~1]
def symm(-A: Data, -B: Data, -L: Data, -K: Data,
         +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>, e: Iso<A,B,L,K,q,r>) -> Iso<A,B,K,L,r,q>:
  match e:
    case Iso{f,g,forth,back}:
      Iso{g,f,back,forth}

def finish(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
           -qs: L -> A, -qt: L -> B, -rs: K -> A, -rt: K -> B, -ss: M -> A, -st: M -> B,
           -f: L -> K, -fi: K -> L, -g: K -> M, -gi: M -> K, -x: L, -y: K,
           hy: {y == f(x) : K}, iy: {fi(y) == x : L}, sy: {rs(y) == qs(x) : A}, ty: {rt(y) == qt(x) : B},
           image: &z: M -> ({z == g(y) : M} & ({gi(z) == y : K} &
             ({ss(z) == rs(y) : A} & {st(z) == rt(y) : B})))) ->
    &z: M -> ({z == g(f(x)) : M} & ({fi(gi(z)) == x : L} &
      ({ss(z) == qs(x) : A} & {st(z) == qt(x) : B}))):
  match image:
    case (z,(hz,(iz,(sz,tz)))):
      (z,(Equal.trans(M,z,g(y),g(f(x)),hz,Equal.cong(K,M,g,y,f(x),hy)),
        (Equal.trans(L,fi(gi(z)),fi(y),x,Equal.cong(K,L,fi,gi(z),y,iz),iy),
          (Equal.trans(A,ss(z),rs(y),qs(x),sz,sy),Equal.trans(B,st(z),rt(y),qt(x),tz,ty)))))

def step(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
         +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>, +s: Span.Code<A,B,M>,
         +f: Fn.Code<L,K>, +fi: Fn.Code<K,L>, +g: Fn.Code<K,M>, +gi: Fn.Code<M,K>, -x: L,
         image: Point(A,B,L,K,q,r,f,fi,x), next: @+y: K -> Point(A,B,K,M,r,s,g,gi,y)) ->
    Point(A,B,L,M,q,s,Fn.compose(L,K,M,f,g),Fn.compose(M,K,L,gi,fi),x):
  match q r s f fi g gi:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Span.Code{Fn.Code{ss},Fn.Code{st}} Fn.Code{ff} Fn.Code{ffi} Fn.Code{gg} Fn.Code{ggi}:
      match image:
        case (y,(hy,(iy,(sy,ty)))):
          finish(A,B,L,K,M,qs,qt,rs,rt,ss,st,ff,ffi,gg,ggi,x,y,hy,iy,sy,ty,next(y))

# [proof->req~span-representation~1]
def trans(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
          +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>, +s: Span.Code<A,B,M>,
          e: Iso<A,B,L,K,q,r>, h: Iso<A,B,K,M,r,s>) -> Iso<A,B,L,M,q,s>:
  match e h:
    case Iso{f,fi,ef,eb} Iso{g,gi,hf,hb}:
      Iso{Fn.compose(L,K,M,f,g),Fn.compose(M,K,L,gi,fi),
        x => step(A,B,L,K,M,q,r,s,f,fi,g,gi,x,ef(x),hf),
        x => step(A,B,M,K,L,s,r,q,gi,g,fi,f,x,hb(x),eb)}

def red_step(-A: Data, -B: Data, -L: Data, -K: Data,
             +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>,
             +f: Fn.Code<L,K>, +g: Fn.Code<K,L>, -x: L, -a: A, -b: B,
             hs: Fn.At(L,A,Span.source(A,B,L,q),x,a), ht: Fn.At(L,B,Span.target(A,B,L,q),x,b),
             image: Point(A,B,L,K,q,r,f,g,x)) -> Span.Red(A,B,K,r,a,b):
  match q r f g:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{ff} Fn.Code{gg}:
      match image:
        case (y,(hy,(iy,(sy,ty)))):
          (y,(Equal.trans(A,rs(y),qs(x),a,sy,Equal.sym(A,a,qs(x),hs)),
              Equal.trans(B,rt(y),qt(x),b,ty,Equal.sym(B,b,qt(x),ht))))

# [proof->req~span-representation~1]
def red_forward(-A: Data, -B: Data, -L: Data, -K: Data,
                +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>, -a: A, -b: B,
                e: Iso<A,B,L,K,q,r>, red: Span.Red(A,B,L,q,a,b)) -> Span.Red(A,B,K,r,a,b):
  match q:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}}:
      match e:
        case Iso{f,g,forth,back}:
          match red:
            case (x,(hs,ht)):
              red_step(A,B,L,K,q,r,f,g,x,a,b,Equal.sym(A,qs(x),a,hs),Equal.sym(B,qt(x),b,ht),forth(x))

# [proof->req~span-representation~1]
def red_backward(-A: Data, -B: Data, -L: Data, -K: Data,
                 +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>, -a: A, -b: B,
                 e: Iso<A,B,L,K,q,r>, red: Span.Red(A,B,K,r,a,b)) -> Span.Red(A,B,L,q,a,b):
  red_forward(A,B,K,L,r,q,a,b,symm(A,B,L,K,q,r,e),red)

def inverse_point(-A: Data, -B: Data, -L: Data, -K: Data,
                  +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>,
                  +f: Fn.Code<L,K>, +g: Fn.Code<K,L>, -x: L,
                  image: Point(A,B,L,K,q,r,f,g,x)) ->
    Point(B,A,L,K,Span.inverse(A,B,L,q),Span.inverse(A,B,K,r),f,g,x):
  match q r f g:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{ff} Fn.Code{gg}:
      match image:
        case (y,(hy,(iy,(sy,ty)))):
          (y,(hy,(iy,(ty,sy))))

# [proof->req~span-inversion~1]
def inverse(-A: Data, -B: Data, -L: Data, -K: Data,
            +q: Span.Code<A,B,L>, +r: Span.Code<A,B,K>, e: Iso<A,B,L,K,q,r>) ->
    Iso<B,A,L,K,Span.inverse(A,B,L,q),Span.inverse(A,B,K,r)>:
  match e:
    case Iso{f,g,forth,back}:
      Iso{f,g,x => inverse_point(A,B,L,K,q,r,f,g,x,forth(x)),
              x => inverse_point(A,B,K,L,r,q,g,f,x,back(x))}

# Certified spans supply totality of both endpoint maps. Their certificates
# do not distinguish the head isomorphisms.
def Between(-A: Data, -B: Data, -L: Data, -K: Data,
            q: Span.Span<A,B,L>, r: Span.Span<A,B,K>) -> Type:
  match q r:
    case Span.Span{qc,qv} Span.Span{rc,rv}:
      Iso<A,B,L,K,qc,rc>

# [proof->req~span-representation~1]
def certified_refl(-A: Data, -B: Data, -L: Data, q: Span.Span<A,B,L>) -> Between(A,B,L,L,q,q):
  match q:
    case Span.Span{code,valid}:
      refl(A,B,L,code)
