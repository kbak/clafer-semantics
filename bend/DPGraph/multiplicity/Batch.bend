import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ../signature/Index.bend as Index
import ./Finite.bend as Finite

# Every finite batch uses one fixed global relation; domains may be infinite.
def Related(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>,
              n: Nat, xs: Finite.Vec(H,n), ys: Finite.Vec(K,n)) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          Finite.Cell<Iso.Rel<A,B,H,K,q,r,code,x,y>,Related(A,B,H,K,q,r,code,p,xt,yt)>

def ForwardAt(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>, -n: Nat, -xs: Finite.Vec(H,n)) -> Type:
  &ys: Finite.Vec(K,n) -> Related(A,B,H,K,q,r,code,n,xs,ys)

def BackwardAt(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>, -n: Nat, -ys: Finite.Vec(K,n)) -> Type:
  &xs: Finite.Vec(H,n) -> Related(A,B,H,K,q,r,code,n,xs,ys)

def Forth(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>) -> Type:
  @+n: Nat -> @+xs: Finite.Vec(H,n) -> ForwardAt(A,B,H,K,q,r,code,n,xs)

def Back(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>) -> Type:
  @+n: Nat -> @+ys: Finite.Vec(K,n) -> BackwardAt(A,B,H,K,q,r,code,n,ys)

def forth_pair_result(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>, -x: H, -x2: H,
                        result: ForwardAt(A,B,H,K,q,r,code,2n,Finite.Cell{x,Finite.Cell{x2,Unit{}}})) -> Iso.PairAt(A,B,H,K,q,r,code,x,x2):
  match result:
    case (Finite.Cell{y,Finite.Cell{y2,Unit{}}},Finite.Cell{rel,Finite.Cell{rel2,Unit{}}}):
      (y,(y2,(rel,rel2)))

def back_pair_result(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>, -y: K, -y2: K,
                       result: BackwardAt(A,B,H,K,q,r,code,2n,Finite.Cell{y,Finite.Cell{y2,Unit{}}})) -> Iso.BackAt(A,B,H,K,q,r,code,y,y2):
  match result:
    case (Finite.Cell{x,Finite.Cell{x2,Unit{}}},Finite.Cell{rel,Finite.Cell{rel2,Unit{}}}):
      (x,(x2,(rel,rel2)))

def forth_pair(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>,
                 forth: Forth(A,B,H,K,q,r,code), +x: H, +x2: H) -> Iso.PairAt(A,B,H,K,q,r,code,x,x2):
  forth_pair_result(A,B,H,K,q,r,code,x,x2,forth(2n,Finite.Cell{x,Finite.Cell{x2,Unit{}}}))

def back_pair(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>,
                back: Back(A,B,H,K,q,r,code), +y: K, +y2: K) -> Iso.BackAt(A,B,H,K,q,r,code,y,y2):
  back_pair_result(A,B,H,K,q,r,code,y,y2,back(2n,Finite.Cell{y,Finite.Cell{y2,Unit{}}}))

def identity(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +n: Nat, +xs: Finite.Vec(H,n)) ->
    Related(A,B,H,H,q,q,Iso.identity_code(H,I,key),n,xs,xs):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Iso.Rel{Iso.Witness{Key.same_refl(H,I,key,x)},Ends.ends_refl(A,B,H,q,x)},identity(A,B,H,I,q,key,p,xt)}

def joined(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
             +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Iso.Code<H,K>, +g: Iso.Code<K,M>,
             +n: Nat, +xs: Finite.Vec(H,n), +ys: Finite.Vec(K,n), +zs: Finite.Vec(M,n),
             first: Related(A,B,H,K,q,r,f,n,xs,ys), second: Related(A,B,K,M,r,s,g,n,ys,zs)) ->
    Related(A,B,H,M,q,s,Iso.compose_code(A,B,H,K,M,q,r,s,f,g),n,xs,zs):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs ys zs:
        case Finite.Cell{x,xt} Finite.Cell{y,yt} Finite.Cell{z,zt}:
          match first second:
            case Finite.Cell{rel,rest} Finite.Cell{rel2,rest2}:
              Finite.Cell{Iso.joined(A,B,H,K,M,q,r,s,f,g,x,y,z,rel,rel2),joined(A,B,H,K,M,q,r,s,f,g,p,xt,yt,zt,rest,rest2)}

def compose_forth_finish(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
                          +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Iso.Code<H,K>, +g: Iso.Code<K,M>,
                          +n: Nat, +xs: Finite.Vec(H,n), +ys: Finite.Vec(K,n), first: Related(A,B,H,K,q,r,f,n,xs,ys),
                          result: ForwardAt(A,B,K,M,r,s,g,n,ys)) -> ForwardAt(A,B,H,M,q,s,Iso.compose_code(A,B,H,K,M,q,r,s,f,g),n,xs):
  match result:
    case (+zs,second):
      (zs,joined(A,B,H,K,M,q,r,s,f,g,n,xs,ys,zs,first,second))

def compose_forth_at(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Iso.Code<H,K>, +g: Iso.Code<K,M>,
                      +n: Nat, +xs: Finite.Vec(H,n), +ys: Finite.Vec(K,n), first: Related(A,B,H,K,q,r,f,n,xs,ys),
                      next: Forth(A,B,K,M,r,s,g)) -> ForwardAt(A,B,H,M,q,s,Iso.compose_code(A,B,H,K,M,q,r,s,f,g),n,xs):
  compose_forth_finish(A,B,H,K,M,q,r,s,f,g,n,xs,ys,first,next(n,ys))

def compose_forth(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +f: Iso.Code<H,K>, +g: Iso.Code<K,M>,
                   +n: Nat, +xs: Finite.Vec(H,n), next: Forth(A,B,K,M,r,s,g), result: ForwardAt(A,B,H,K,q,r,f,n,xs)) ->
    ForwardAt(A,B,H,M,q,s,Iso.compose_code(A,B,H,K,M,q,r,s,f,g),n,xs):
  match result:
    case (ys,first):
      compose_forth_at(A,B,H,K,M,q,r,s,f,g,n,xs,ys,first,next)

# Swapping a relation retains every live witness in the returned batch.
def flipped(-A: Data, -B: Data, -H: Data, -K: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +f: Iso.Code<H,K>,
              +n: Nat, +xs: Finite.Vec(H,n), +ys: Finite.Vec(K,n), rels: Related(A,B,H,K,q,r,f,n,xs,ys)) ->
    Related(A,B,K,H,r,q,Iso.flip(A,B,H,K,q,r,f),n,ys,xs):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          match rels:
            case Finite.Cell{rel,rest}:
              Finite.Cell{Iso.flip_rel(A,B,H,K,q,r,f,x,y,rel),flipped(A,B,H,K,q,r,f,p,xt,yt,rest)}

def flip_forth(-A: Data, -B: Data, -H: Data, -K: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +f: Iso.Code<H,K>, +n: Nat, +ys: Finite.Vec(K,n),
                 result: BackwardAt(A,B,H,K,q,r,f,n,ys)) -> ForwardAt(A,B,K,H,r,q,Iso.flip(A,B,H,K,q,r,f),n,ys):
  match result:
    case (+xs,rels):
      (xs,flipped(A,B,H,K,q,r,f,n,xs,ys,rels))

def flip_back(-A: Data, -B: Data, -H: Data, -K: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +f: Iso.Code<H,K>, +n: Nat, +xs: Finite.Vec(H,n),
                result: ForwardAt(A,B,H,K,q,r,f,n,xs)) -> BackwardAt(A,B,K,H,r,q,Iso.flip(A,B,H,K,q,r,f),n,xs):
  match result:
    case (+ys,rels):
      (ys,flipped(A,B,H,K,q,r,f,n,xs,ys,rels))

# A selected output carries the original fixed-relation action witness.
# [proof->req~predicate-multiplicity~1]
def get(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>,
          +n: Nat, +xs: Finite.Vec(H,n), +ys: Finite.Vec(K,n), +rels: Related(A,B,H,K,q,r,code,n,xs,ys), +i: Index.At(n)) ->
    Iso.Rel<A,B,H,K,q,r,code,Finite.get(H,n,xs,i),Finite.get(K,n,ys,i)>:
  match n:
    case 0n:
      Index.absurd(Iso.Rel<A,B,H,K,q,r,code,Finite.get(H,0n,xs,i),Finite.get(K,0n,ys,i)>,i)
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          match rels:
            case Finite.Cell{rel,rest}:
              match i:
                case Index.ZeroIndex{}:
                  rel
                case Index.NextIndex{j}:
                  get(A,B,H,K,q,r,code,p,xt,yt,rest,j)
