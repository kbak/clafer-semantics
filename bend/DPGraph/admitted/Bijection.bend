import Base
import ../span/Span.bend as Raw
import ./Span.bend as Span

type Code<-L: Data, -K: Data> is Data:
  Code{-rel: L -> K -> Type}

type Witness<-P: Type> is Type:
  Witness{proof: P}

def Core(-L: Data, -K: Data, code: Code<L,K>, -x: L, -y: K) -> Type:
  match code:
    case Code{rel}:
      Witness<rel(x,y)>

def Rel(-A: Data, -B: Data, -L: Data, -K: Data,
        -q: Raw.Code<A,B,L>, -r: Raw.Code<A,B,K>, code: Code<L,K>, -x: L, -y: K) -> Type:
  Core(L,K,code,x,y) & Span.Ends<A,B,L,K,q,r,x,y>

# Global uniqueness of the relation, plus totality on admitted elements,
# presents a bijection without choosing an image outside the admitted domain.
# [impl->req~span-representation~1]
type Bijection<-A: Data, -B: Data, -L: Data, -K: Data,
               -q: Raw.Code<A,B,L>, -r: Raw.Code<A,B,K>, -P: L -> Type, -Q: K -> Type> is Type:
  Bijection{+code: Code<L,K>,
    forth: @+x: L -> P(x) -> (&y: K -> (Q(y) & Rel(A,B,L,K,q,r,code,x,y))),
    back: @+y: K -> Q(y) -> (&x: L -> (P(x) & Rel(A,B,L,K,q,r,code,x,y))),
    unique_out: @+x: L -> @+y: K -> @+z: K -> Rel(A,B,L,K,q,r,code,x,y) -> Rel(A,B,L,K,q,r,code,x,z) -> {y == z : K},
    unique_in: @+x: L -> @+y: L -> @+z: K -> Rel(A,B,L,K,q,r,code,x,z) -> Rel(A,B,L,K,q,r,code,y,z) -> {x == y : L}}

def identity_code(-L: Data) -> Code<L,L>:
  Code{x => y => {x == y : L}}

def identity_out(-A: Data, -B: Data, -L: Data, -q: Raw.Code<A,B,L>, -x: L, -y: L, -z: L,
                 xy: Rel(A,B,L,L,q,q,identity_code(L),x,y), xz: Rel(A,B,L,L,q,q,identity_code(L),x,z)) -> {y == z : L}:
  match xy:
    case (Witness{eqxy},endsxy):
      match xz:
        case (Witness{eqxz},endsxz):
          Equal.trans(L,y,x,z,Equal.sym(L,x,y,eqxy),eqxz)

def identity_in(-A: Data, -B: Data, -L: Data, -q: Raw.Code<A,B,L>, -x: L, -y: L, -z: L,
                xz: Rel(A,B,L,L,q,q,identity_code(L),x,z), yz: Rel(A,B,L,L,q,q,identity_code(L),y,z)) -> {x == y : L}:
  match xz:
    case (Witness{eqxz},endsxz):
      match yz:
        case (Witness{eqyz},endsyz):
          Equal.trans(L,x,z,y,eqxz,Equal.sym(L,y,z,eqyz))

# [proof->req~span-representation~1]
def identity(-A: Data, -B: Data, -L: Data, +q: Raw.Code<A,B,L>, -P: L -> Type) -> Bijection<A,B,L,L,q,q,P,P>:
  Bijection{identity_code(L),
    x => member => (x,(member,(Witness{{==}},Span.ends_refl(A,B,L,q,x)))),
    x => member => (x,(member,(Witness{{==}},Span.ends_refl(A,B,L,q,x)))),
    x => y => z => xy => xz => identity_out(A,B,L,q,x,y,z,xy,xz),
    x => y => z => xz => yz => identity_in(A,B,L,q,x,y,z,xz,yz)}

def flip(-A: Data, -B: Data, -L: Data, -K: Data, +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, code: Code<L,K>) -> Code<K,L>:
  Code{y => x => Rel(A,B,L,K,q,r,code,x,y)}

def flipped(-A: Data, -B: Data, -L: Data, -K: Data, +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +code: Code<L,K>,
            -x: L, -y: K, rel: Rel(A,B,L,K,q,r,code,x,y)) -> Rel(A,B,K,L,r,q,flip(A,B,L,K,q,r,code),y,x):
  match rel:
    case (core,ends):
      +eq: Span.Ends<A,B,L,K,q,r,x,y> = ends
      (Witness{(core,eq)},Span.ends_sym(A,B,L,K,q,r,x,y,eq))

def flip_result(-A: Data, -B: Data, -L: Data, -K: Data, +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +code: Code<L,K>,
                -Q: K -> Type, -x: L, result: &y: K -> (Q(y) & Rel(A,B,L,K,q,r,code,x,y))) ->
    &y: K -> (Q(y) & Rel(A,B,K,L,r,q,flip(A,B,L,K,q,r,code),y,x)):
  match result:
    case (y,(member,rel)):
      (y,(member,flipped(A,B,L,K,q,r,code,x,y,rel)))

def flip_back_result(-A: Data, -B: Data, -L: Data, -K: Data, +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +code: Code<L,K>,
                     -P: L -> Type, -y: K, result: &x: L -> (P(x) & Rel(A,B,L,K,q,r,code,x,y))) ->
    &x: L -> (P(x) & Rel(A,B,K,L,r,q,flip(A,B,L,K,q,r,code),y,x)):
  match result:
    case (x,(member,rel)):
      (x,(member,flipped(A,B,L,K,q,r,code,x,y,rel)))

def unflip(-A: Data, -B: Data, -L: Data, -K: Data, -q: Raw.Code<A,B,L>, -r: Raw.Code<A,B,K>, +code: Code<L,K>,
           -x: L, -y: K, rel: Rel(A,B,K,L,r,q,flip(A,B,L,K,q,r,code),y,x)) -> Rel(A,B,L,K,q,r,code,x,y):
  match rel:
    case (Witness{core},ends):
      core

# [proof->req~span-representation~1]
def symm(-A: Data, -B: Data, -L: Data, -K: Data, +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>,
         -P: L -> Type, -Q: K -> Type, e: Bijection<A,B,L,K,q,r,P,Q>) -> Bijection<A,B,K,L,r,q,Q,P>:
  match e:
    case Bijection{code,forth,back,out,into}:
      Bijection{flip(A,B,L,K,q,r,code),
        y => member => flip_back_result(A,B,L,K,q,r,code,P,y,back(y,member)),
        x => member => flip_result(A,B,L,K,q,r,code,Q,x,forth(x,member)),
        z => x => y => zx => zy => into(x,y,z,unflip(A,B,L,K,q,r,code,x,z,zx),unflip(A,B,L,K,q,r,code,y,z,zy)),
        y => z => x => yx => zx => out(x,y,z,unflip(A,B,L,K,q,r,code,x,y,yx),unflip(A,B,L,K,q,r,code,x,z,zx))}

def compose_code(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
                 +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
                 +f: Code<L,K>, +g: Code<K,M>) -> Code<L,M>:
  Code{x => z => (&y: K -> (Rel(A,B,L,K,q,r,f,x,y) & Rel(A,B,K,M,r,s,g,y,z)))}

def joined(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
           +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
           +f: Code<L,K>, +g: Code<K,M>, -x: L, +y: K, -z: M,
           first: Rel(A,B,L,K,q,r,f,x,y), second: Rel(A,B,K,M,r,s,g,y,z)) ->
    Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z):
  match first:
    case (fc,fe):
      match second:
        case (gc,ge):
          +ef: Span.Ends<A,B,L,K,q,r,x,y> = fe
          +eg: Span.Ends<A,B,K,M,r,s,y,z> = ge
          (Witness{(y,((fc,ef),(gc,eg)))},Span.ends_trans(A,B,L,K,M,q,r,s,x,y,z,ef,eg))

def forth_finish(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
                 +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
                 +f: Code<L,K>, +g: Code<K,M>, -T: M -> Type, -x: L, +y: K,
                 first: Rel(A,B,L,K,q,r,f,x,y), result: &z: M -> (T(z) & Rel(A,B,K,M,r,s,g,y,z))) ->
    &z: M -> (T(z) & Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z)):
  match result:
    case (z,(member,second)):
      (z,(member,joined(A,B,L,K,M,q,r,s,f,g,x,y,z,first,second)))

def forth_at(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
             +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
             +f: Code<L,K>, +g: Code<K,M>, -Q: K -> Type, -T: M -> Type, -x: L, +y: K,
             member: Q(y), first: Rel(A,B,L,K,q,r,f,x,y),
             next: @+y: K -> Q(y) -> (&z: M -> (T(z) & Rel(A,B,K,M,r,s,g,y,z)))) ->
    &z: M -> (T(z) & Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z)):
  forth_finish(A,B,L,K,M,q,r,s,f,g,T,x,y,first,next(y,member))

def forth_step(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
               +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
               +f: Code<L,K>, +g: Code<K,M>, -Q: K -> Type, -T: M -> Type, -x: L,
               next: @+y: K -> Q(y) -> (&z: M -> (T(z) & Rel(A,B,K,M,r,s,g,y,z))),
               result: &y: K -> (Q(y) & Rel(A,B,L,K,q,r,f,x,y))) ->
    &z: M -> (T(z) & Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z)):
  match result:
    case (y,(member,first)):
      forth_at(A,B,L,K,M,q,r,s,f,g,Q,T,x,y,member,first,next)

def back_finish(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
                +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
                +f: Code<L,K>, +g: Code<K,M>, -P: L -> Type, +y: K, -z: M,
                second: Rel(A,B,K,M,r,s,g,y,z), result: &x: L -> (P(x) & Rel(A,B,L,K,q,r,f,x,y))) ->
    &x: L -> (P(x) & Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z)):
  match result:
    case (x,(member,first)):
      (x,(member,joined(A,B,L,K,M,q,r,s,f,g,x,y,z,first,second)))

def back_at(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
            +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
            +f: Code<L,K>, +g: Code<K,M>, -P: L -> Type, -Q: K -> Type, +y: K, -z: M,
            member: Q(y), second: Rel(A,B,K,M,r,s,g,y,z),
            next: @+y: K -> Q(y) -> (&x: L -> (P(x) & Rel(A,B,L,K,q,r,f,x,y)))) ->
    &x: L -> (P(x) & Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z)):
  back_finish(A,B,L,K,M,q,r,s,f,g,P,y,z,second,next(y,member))

def back_step(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
              +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
              +f: Code<L,K>, +g: Code<K,M>, -P: L -> Type, -Q: K -> Type, -z: M,
              next: @+y: K -> Q(y) -> (&x: L -> (P(x) & Rel(A,B,L,K,q,r,f,x,y))),
              result: &y: K -> (Q(y) & Rel(A,B,K,M,r,s,g,y,z))) ->
    &x: L -> (P(x) & Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z)):
  match result:
    case (y,(member,second)):
      back_at(A,B,L,K,M,q,r,s,f,g,P,Q,y,z,member,second,next)

def move_source(-A: Data, -B: Data, -L: Data, -K: Data,
                -q: Raw.Code<A,B,L>, -r: Raw.Code<A,B,K>, +f: Code<L,K>,
                -x: L, -y: L, -z: K, eq: {x == y : L}, rel: Rel(A,B,L,K,q,r,f,y,z)) -> Rel(A,B,L,K,q,r,f,x,z):
  %Equal.sym(L,x,y,eq) : Rel(A,B,L,K,q,r,f,_,z)
  rel

def move_target(-A: Data, -B: Data, -L: Data, -K: Data,
                -q: Raw.Code<A,B,L>, -r: Raw.Code<A,B,K>, +f: Code<L,K>,
                -x: L, -y: K, -z: K, eq: {y == z : K}, rel: Rel(A,B,L,K,q,r,f,x,z)) -> Rel(A,B,L,K,q,r,f,x,y):
  %Equal.sym(K,y,z,eq) : Rel(A,B,L,K,q,r,f,x,_)
  rel

def composed_out(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
                 +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
                 +f: Code<L,K>, +g: Code<K,M>, +x: L, +z: M, +z2: M,
                 uf: @+x: L -> @+y: K -> @+y2: K -> Rel(A,B,L,K,q,r,f,x,y) -> Rel(A,B,L,K,q,r,f,x,y2) -> {y == y2 : K},
                 ug: @+y: K -> @+z: M -> @+z2: M -> Rel(A,B,K,M,r,s,g,y,z) -> Rel(A,B,K,M,r,s,g,y,z2) -> {z == z2 : M},
                 first: Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z),
                 second: Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z2)) -> {z == z2 : M}:
  match first:
    case (Witness{(y,(fy,gy))},ends):
      match second:
        case (Witness{(y2,(fy2,gy2))},ends2):
          +mid: K = y
          +mid2: K = y2
          ug(mid,z,z2,gy,move_source(A,B,K,M,r,s,g,mid,mid2,z2,uf(x,mid,mid2,fy,fy2),gy2))

def composed_in(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
                +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
                +f: Code<L,K>, +g: Code<K,M>, +x: L, +x2: L, +z: M,
                uf: @+x: L -> @+x2: L -> @+y: K -> Rel(A,B,L,K,q,r,f,x,y) -> Rel(A,B,L,K,q,r,f,x2,y) -> {x == x2 : L},
                ug: @+y: K -> @+y2: K -> @+z: M -> Rel(A,B,K,M,r,s,g,y,z) -> Rel(A,B,K,M,r,s,g,y2,z) -> {y == y2 : K},
                first: Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x,z),
                second: Rel(A,B,L,M,q,s,compose_code(A,B,L,K,M,q,r,s,f,g),x2,z)) -> {x == x2 : L}:
  match first:
    case (Witness{(y,(fy,gy))},ends):
      match second:
        case (Witness{(y2,(fy2,gy2))},ends2):
          +mid: K = y
          +mid2: K = y2
          uf(x,x2,mid,fy,move_target(A,B,L,K,q,r,f,x2,mid,mid2,ug(mid,mid2,z,gy,gy2),fy2))

# [proof->req~span-representation~1]
def trans(-A: Data, -B: Data, -L: Data, -K: Data, -M: Data,
          +q: Raw.Code<A,B,L>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>,
          -P: L -> Type, -Q: K -> Type, -T: M -> Type,
          e: Bijection<A,B,L,K,q,r,P,Q>, h: Bijection<A,B,K,M,r,s,Q,T>) -> Bijection<A,B,L,M,q,s,P,T>:
  match e h:
    case Bijection{f,ef,eb,eo,ei} Bijection{g,hf,hb,ho,hi}:
      Bijection{compose_code(A,B,L,K,M,q,r,s,f,g),
        x => member => forth_step(A,B,L,K,M,q,r,s,f,g,Q,T,x,hf,ef(x,member)),
        z => member => back_step(A,B,L,K,M,q,r,s,f,g,P,Q,z,eb,hb(z,member)),
        x => z => z2 => first => second => composed_out(A,B,L,K,M,q,r,s,f,g,x,z,z2,eo,ho,first,second),
        x => x2 => z => first => second => composed_in(A,B,L,K,M,q,r,s,f,g,x,x2,z,ei,hi,first,second)}
