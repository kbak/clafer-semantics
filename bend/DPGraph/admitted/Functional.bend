import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../span/Iso.bend as Iso
import ./Span.bend as Span
import ./Bijection.bend as Bij

# Both equations make the graph unique even outside the admitted domain.
def graph(-L: Data, -K: Data, f: Fn.Code<L,K>, g: Fn.Code<K,L>) -> Bij.Code<L,K>:
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      Bij.Code{x => y => ({y == ff(x) : K} & {x == gg(y) : L})}

def out(-A: Data, -B: Data, -L: Data, -K: Data, -q: Raw.Code<A,B,L>, -r: Raw.Code<A,B,K>,
        +f: Fn.Code<L,K>, +g: Fn.Code<K,L>, -x: L, -y: K, -z: K,
        xy: Bij.Rel(A,B,L,K,q,r,graph(L,K,f,g),x,y), xz: Bij.Rel(A,B,L,K,q,r,graph(L,K,f,g),x,z)) -> {y == z : K}:
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      match xy:
        case (Bij.Witness{(ey,iy)},ends):
          match xz:
            case (Bij.Witness{(ez,iz)},ends2):
              Equal.trans(K,y,ff(x),z,ey,Equal.sym(K,z,ff(x),ez))

def into(-A: Data, -B: Data, -L: Data, -K: Data, -q: Raw.Code<A,B,L>, -r: Raw.Code<A,B,K>,
         +f: Fn.Code<L,K>, +g: Fn.Code<K,L>, -x: L, -y: L, -z: K,
         xz: Bij.Rel(A,B,L,K,q,r,graph(L,K,f,g),x,z), yz: Bij.Rel(A,B,L,K,q,r,graph(L,K,f,g),y,z)) -> {x == y : L}:
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      match xz:
        case (Bij.Witness{(ez,ix)},ends):
          match yz:
            case (Bij.Witness{(ez2,iy)},ends2):
              Equal.trans(L,x,gg(z),y,ix,Equal.sym(L,y,gg(z),iy))

def build(-A: Data, -B: Data, -L: Data, -K: Data, +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>,
          -P: L -> Type, -Q: K -> Type, +f: Fn.Code<L,K>, +g: Fn.Code<K,L>,
          forth: @+x: L -> P(x) -> (&y: K -> (Q(y) & Bij.Rel(A,B,L,K,q,r,graph(L,K,f,g),x,y))),
          back: @+y: K -> Q(y) -> (&x: L -> (P(x) & Bij.Rel(A,B,L,K,q,r,graph(L,K,f,g),x,y)))) -> Bij.Bijection<A,B,L,K,q,r,P,Q>:
  Bij.Bijection{graph(L,K,f,g),forth,back,
    x => y => z => xy => xz => out(A,B,L,K,q,r,f,g,x,y,z,xy,xz),
    x => y => z => xz => yz => into(A,B,L,K,q,r,f,g,x,y,z,xz,yz)}

def old_forth(-A: Data, -B: Data, -L: Data, -K: Data, +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>,
              +f: Fn.Code<L,K>, +g: Fn.Code<K,L>, -x: L, point: Iso.Point(A,B,L,K,q,r,f,g,x)) ->
    &y: K -> (Unit & Bij.Rel(A,B,L,K,q,r,graph(L,K,f,g),x,y)):
  match q r f g:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{ff} Fn.Code{gg}:
      match point:
        case (y,(ef,(eg,(es,et)))):
          (y,(Unit{},(Bij.Witness{(ef,Equal.sym(L,gg(y),x,eg))},
            Span.Ends{Equal.sym(A,rs(y),qs(x),es),Equal.sym(B,rt(y),qt(x),et)})))

def old_back(-A: Data, -B: Data, -L: Data, -K: Data, +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>,
             +f: Fn.Code<L,K>, +g: Fn.Code<K,L>, -y: K, point: Iso.Point(A,B,K,L,r,q,g,f,y)) ->
    &x: L -> (Unit & Bij.Rel(A,B,L,K,q,r,graph(L,K,f,g),x,y)):
  match q r f g:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{ff} Fn.Code{gg}:
      match point:
        case (x,(eg,(ef,(es,et)))):
          (x,(Unit{},(Bij.Witness{(Equal.sym(K,ff(x),y,ef),eg)},Span.Ends{es,et})))

# The fully admitted case retains every old head isomorphism.
# [proof->req~span-representation~1]
def of_iso(-A: Data, -B: Data, -L: Data, -K: Data, +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, e: Iso.Iso<A,B,L,K,q,r>) ->
    Bij.Bijection<A,B,L,K,q,r,x => Unit,y => Unit>:
  match e:
    case Iso.Iso{f,g,forth,back}:
      build(A,B,L,K,q,r,x => Unit,y => Unit,f,g,
        x => member => old_forth(A,B,L,K,q,r,f,g,x,forth(x)),
        y => member => old_back(A,B,L,K,q,r,f,g,y,back(y)))
